module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.FreeTree
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.PowersStormer
public import Mathlib.Data.Finset.NoncommProd

/-!
# Tensor SOT Approximation and Haagerup Radial Multipliers on $L(\mathbb{F}_2)$

This module establishes:

- `tensorLeftOp_sot_approx` and `finite_sandwich_mem_groupVonNeumannAlgebra`: Kaplansky SOT
  approximation lifted to $T \mapsto T \otimes 1_E$ and preservation of $L(G)$ under finite
  operator sandwiches;
- `haagIso` and `haagMap`: the Cayley-tree spin-flip isometric dilation
  $V_r : \ell^2(\mathbb{F}_2) \to \ell^2(\mathbb{F}_2 \times \mathcal{P}_{\mathrm{fin}}(E))$
  and completely positive radial multiplier $\varphi_r(T) = V_r^*(T \otimes 1) V_r$ satisfying
  $\varphi_r(\lambda_g) = r^{|g|} \lambda_g$;
- `exists_haagMap_delta_one_close` and `injective_haagMap_bilinear_bound`: pointwise
  $L^2$-continuity as $r \to 1^-$ and the Hilbert–Schmidt bilinear tensor bound for injective
  $Q \le L(\mathbb{F}_2)$.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal

namespace VonNeumannAlgebra

open FreeTree

section TensorSOTApprox

/-- Equality of bounded linear operators on $\ell^2(\iota)$ checked on basis vectors
$\delta_i$. -/
theorem clm_eq_of_apply_groupDelta {ι : Type*}
    {T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ i : ι, T (groupDelta i) = S (groupDelta i)) : T = S := by
  classical
  ext1 ξ
  have hT :=
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map T.toLinearMap T.continuous
  have hS :=
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map S.toLinearMap S.continuous
  refine (hT.congr_fun fun i ↦ ?_).unique hS
  have hsi : lp.single (E := fun _ : ι ↦ ℂ) 2 i (ξ i) = ξ i • groupDelta i := by
    rw [groupDelta_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
  change S (lp.single (E := fun _ : ι ↦ ℂ) 2 i (ξ i)) =
    T (lp.single (E := fun _ : ι ↦ ℂ) 2 i (ξ i))
  rw [hsi, map_smul, map_smul, h i]

/-- Equality of bounded linear operators on $\ell^2(\iota)$ checked on matrix coefficients
$\langle \delta_a, T \delta_b \rangle$. -/
theorem clm_eq_of_inner_groupDelta {ι : Type*}
    {T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ a b : ι,
      ⟪groupDelta a, T (groupDelta b)⟫_ℂ = ⟪groupDelta a, S (groupDelta b)⟫_ℂ) :
    T = S :=
  clm_eq_of_apply_groupDelta fun b ↦ by
    ext a
    rw [← inner_groupDelta_left, ← inner_groupDelta_left]
    exact h a b

theorem lp_norm_sq_eq_tsum {ι : Type*} {K : Type*} [NormedAddCommGroup K]
    (f : lp (fun _ : ι ↦ K) 2) :
    ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  rw [h2] at h
  simpa [Real.rpow_two] using h

theorem lp_summable_norm_sq {ι : Type*} {K : Type*} [NormedAddCommGroup K]
    (f : lp (fun _ : ι ↦ K) 2) :
    Summable (fun i : ι ↦ ‖f i‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at h
  simpa [Real.rpow_two] using h

theorem exists_finset_tail_lt {ι : Type*} {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : Summable g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ι, (∑' i : ι, g i) - ∑ i ∈ F, g i < δ := by
  obtain ⟨F, hdist⟩ := (Metric.tendsto_nhds.mp hg.hasSum δ hδ).exists
  refine ⟨F, ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hdist
  have hle : ∑ i ∈ F, g i ≤ ∑' i : ι, g i := hg.sum_le_tsum F (fun i _ ↦ hg0 i)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  exact hdist

theorem tsum_split_finset {ι : Type*} [DecidableEq ι] {g : ι → ℝ} (hg : Summable g)
    (F : Finset ι) :
    ∑' i : ι, g i = (∑ i ∈ F, g i) + ∑' i : ι, if i ∈ F then 0 else g i := by
  have hfin : Summable (fun i : ι ↦ if i ∈ F then g i else 0) :=
    summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
  have htail : Summable (fun i : ι ↦ if i ∈ F then 0 else g i) := by
    have heq : (fun i : ι ↦ if i ∈ F then 0 else g i) =
        fun i : ι ↦ g i - (if i ∈ F then g i else 0) := by
      funext i; split_ifs <;> ring
    rw [heq]
    exact hg.sub hfin
  have hadd : g = fun i : ι ↦ (if i ∈ F then g i else 0) + (if i ∈ F then 0 else g i) := by
    funext i; split_ifs <;> ring
  conv_lhs => rw [hadd]
  rw [hfin.tsum_add htail]
  congr 1
  rw [tsum_eq_sum (s := F) (fun i hi ↦ by simp [hi])]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- **Kaplansky SOT approximation lifted to $T \mapsto T \otimes 1_E$:** if $T \in S''$ with
$\|T\| \le 1$, then $T \otimes 1_E$ is strongly approximated on any finite family of vectors in
$\ell^2(G \times E)$ by contractions $A \otimes 1_E$ with $A \in S$. -/
theorem tensorLeftOp_sot_approx {G E : Type*}
    (S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hT : T ∈ (S : Set _).centralizer.centralizer) (hT_norm : ‖T‖ ≤ 1)
    {k : ℕ} (v : Fin k → lp (fun _ : G × E ↦ ℂ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ S, ‖A‖ ≤ 1 ∧
      ∀ i : Fin k, ‖tensorLeftOp E A (v i) - tensorLeftOp E T (v i)‖ < ε := by
  classical
  let f : Fin k → lp (fun _ : E ↦ lp (fun _ : G ↦ ℂ) 2) 2 :=
    fun i ↦ (lpProdEquivLeft G E).symm (v i)
  have hδ : 0 < (ε / 6) ^ 2 := by positivity
  choose Fi hFi using fun i : Fin k ↦
    exists_finset_tail_lt (fun e ↦ sq_nonneg ‖f i e‖) (lp_summable_norm_sq (f i)) hδ
  let F : Finset E := Finset.univ.biUnion Fi
  have hF_tail : ∀ i : Fin k,
      (∑' e : E, if e ∈ F then 0 else ‖f i e‖ ^ 2) < (ε / 6) ^ 2 := fun i ↦ by
    have hsub : Fi i ⊆ F := Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i)
    have hsum_le : ∑ e ∈ Fi i, ‖f i e‖ ^ 2 ≤ ∑ e ∈ F, ‖f i e‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hsplit := tsum_split_finset (lp_summable_norm_sq (f i)) F
    linarith [hFi i]
  let eIdx : Fin k × F ≃ Fin (Fintype.card (Fin k × F)) := Fintype.equivFin (Fin k × F)
  let η : ℝ := ε / (2 * Real.sqrt ((F.card : ℝ) + 1))
  have hη : 0 < η := div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨A, hAS, hAnorm, hAapprox⟩ :=
    kaplansky_sot_approx S hT hT_norm
      (fun j ↦ f (eIdx.symm j).1 (eIdx.symm j).2.1) hη
  refine ⟨A, hAS, hAnorm, fun i ↦ ?_⟩
  have hdiff_op : tensorLeftOp E A (v i) - tensorLeftOp E T (v i) =
      lpProdEquivLeft G E (diagLpOp (ι := E) (A - T) (f i)) := by
    have hsub : tensorLeftOp E A - tensorLeftOp E T = tensorLeftOp E (A - T) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ T, tensorLeftOp_add,
        tensorLeftOp_smul, neg_one_smul]
    rw [← sub_apply, hsub]
    rfl
  have hnorm_sq :
      ‖tensorLeftOp E A (v i) - tensorLeftOp E T (v i)‖ ^ 2 =
        ∑' e : E, ‖(A - T) (f i e)‖ ^ 2 := by
    rw [hdiff_op, LinearIsometryEquiv.norm_map, lp_norm_sq_eq_tsum]
    rfl
  have hsum_diff : Summable (fun e : E ↦ ‖(A - T) (f i e)‖ ^ 2) :=
    lp_summable_norm_sq (diagLpOp (ι := E) (A - T) (f i))
  have hsplit := tsum_split_finset hsum_diff F
  have hfin_lt : ∑ e ∈ F, ‖(A - T) (f i e)‖ ^ 2 ≤ ε ^ 2 / 4 := by
    have hterm : ∀ e ∈ F, ‖(A - T) (f i e)‖ ^ 2 ≤ η ^ 2 := fun e he ↦ by
      have h1 := hAapprox (eIdx (i, ⟨e, he⟩))
      rw [eIdx.symm_apply_apply] at h1
      change ‖A (f i e) - T (f i e)‖ < η at h1
      rw [sub_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    calc ∑ e ∈ F, ‖(A - T) (f i e)‖ ^ 2
        ≤ ∑ _e ∈ F, η ^ 2 := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * η ^ 2 := by simp
      _ = (F.card : ℝ) * (ε ^ 2 / (4 * ((F.card : ℝ) + 1))) := by
          dsimp [η]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ ((F.card : ℝ) + 1) * (ε ^ 2 / (4 * ((F.card : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε ^ 2 / 4 := by field_simp [show (F.card : ℝ) + 1 ≠ 0 by positivity]
  have hAT_norm : ‖A - T‖ ≤ 2 := by
    calc ‖A - T‖ ≤ ‖A‖ + ‖T‖ := norm_sub_le A T
      _ ≤ 1 + 1 := add_le_add hAnorm hT_norm
      _ = 2 := by norm_num
  have htail_lt :
      (∑' e : E, if e ∈ F then 0 else ‖(A - T) (f i e)‖ ^ 2) < 4 * (ε / 6) ^ 2 := by
    have htail_s1 : Summable (fun e : E ↦ if e ∈ F then 0 else ‖(A - T) (f i e)‖ ^ 2) := by
      have heq : (fun e : E ↦ if e ∈ F then 0 else ‖(A - T) (f i e)‖ ^ 2) =
          fun e ↦ ‖(A - T) (f i e)‖ ^ 2 -
            (if e ∈ F then ‖(A - T) (f i e)‖ ^ 2 else 0) := by
        funext e; split_ifs <;> ring
      rw [heq]
      exact hsum_diff.sub (summable_of_ne_finset_zero (s := F) fun _ he ↦ by simp [he])
    have htail_s2 : Summable (fun e : E ↦ 4 * (if e ∈ F then 0 else ‖f i e‖ ^ 2)) := by
      have h0 : Summable (fun e : E ↦ if e ∈ F then 0 else ‖f i e‖ ^ 2) := by
        have heq : (fun e : E ↦ if e ∈ F then 0 else ‖f i e‖ ^ 2) =
            fun e ↦ ‖f i e‖ ^ 2 - (if e ∈ F then ‖f i e‖ ^ 2 else 0) := by
          funext e; split_ifs <;> ring
        rw [heq]
        exact (lp_summable_norm_sq (f i)).sub
          (summable_of_ne_finset_zero (s := F) fun _ he ↦ by simp [he])
      exact h0.mul_left 4
    have hle : (∑' e : E, if e ∈ F then 0 else ‖(A - T) (f i e)‖ ^ 2) ≤
        ∑' e : E, 4 * (if e ∈ F then 0 else ‖f i e‖ ^ 2) := by
      refine Summable.tsum_le_tsum (fun e ↦ ?_) htail_s1 htail_s2
      split_ifs
      · simp
      · have h1 : ‖(A - T) (f i e)‖ ≤ 2 * ‖f i e‖ :=
          ((A - T).le_opNorm _).trans (mul_le_mul_of_nonneg_right hAT_norm (norm_nonneg _))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith
    rw [tsum_mul_left] at hle
    exact hle.trans_lt (mul_lt_mul_of_pos_left (hF_tail i) (by norm_num))
  have hsq_lt : ‖tensorLeftOp E A (v i) - tensorLeftOp E T (v i)‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq, hsplit]
    nlinarith
  nlinarith [norm_nonneg (tensorLeftOp E A (v i) - tensorLeftOp E T (v i))]

/-- The unital `⋆`-subalgebra of finite linear combinations of left regular unitaries
$\lambda_g \in \mathcal{B}(\ell^2(G))$. -/
noncomputable def leftRegularStarSubalgebra (G : Type*) [Group G] :
    StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) where
  carrier := (Submodule.span ℂ (Set.range (leftRegularCLM G)) : Set _)
  one_mem' := by
    rw [SetLike.mem_coe, ← leftRegularCLM_one G]
    exact Submodule.subset_span ⟨1, rfl⟩
  add_mem' hx hy := (Submodule.span ℂ (Set.range (leftRegularCLM G))).add_mem hx hy
  mul_mem' {x y} hx hy := by
    let W := Submodule.span ℂ (Set.range (leftRegularCLM G))
    change x ∈ W at hx
    change y ∈ W at hy
    change x * y ∈ W
    refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ W, x * y ∈ W) ?_ ?_ ?_ ?_ hx y hy
    · rintro _ ⟨g, rfl⟩ y hy
      refine Submodule.span_induction (p := fun y _ ↦ leftRegularCLM G g * y ∈ W) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨h, rfl⟩
        rw [← leftRegularCLM_mul]
        exact Submodule.subset_span ⟨g * h, rfl⟩
      · rw [mul_zero]; exact W.zero_mem
      · intro u v _ _ hu hv; rw [mul_add]; exact W.add_mem hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact W.smul_mem c hu
    · intro y _; rw [zero_mul]; exact W.zero_mem
    · intro u v _ _ hu hv y hy; rw [add_mul]; exact W.add_mem (hu y hy) (hv y hy)
    · intro c u _ hu y hy; rw [smul_mul_assoc]; exact W.smul_mem c (hu y hy)
  algebraMap_mem' c := by
    rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one, ← leftRegularCLM_one G]
    exact (Submodule.span ℂ (Set.range (leftRegularCLM G))).smul_mem c
      (Submodule.subset_span ⟨1, rfl⟩)
  star_mem' {x} hx := by
    let W := Submodule.span ℂ (Set.range (leftRegularCLM G))
    change x ∈ W at hx
    change star x ∈ W
    refine Submodule.span_induction (p := fun x _ ↦ star x ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      rw [star_leftRegularCLM]
      exact Submodule.subset_span ⟨g⁻¹, rfl⟩
    · rw [star_zero]; exact W.zero_mem
    · intro u v _ _ hu hv; rw [star_add]; exact W.add_mem hu hv
    · intro c u _ hu; rw [star_smul]; exact W.smul_mem (star c) hu

open scoped Pointwise in
/-- Every element of $L(G)$ lies in the bicommutant of `leftRegularStarSubalgebra G`. -/
theorem groupVonNeumannAlgebra_subset_bicommutant_leftRegular (G : Type*) [Group G] :
    (groupVonNeumannAlgebra G : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) ⊆
      (leftRegularStarSubalgebra G :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)).centralizer.centralizer := by
  let S := leftRegularStarSubalgebra G
  have hsub :
      Set.range (leftRegularCLM G) ∪ star (Set.range (leftRegularCLM G)) ⊆ (S : Set _) := by
    rintro T (hT | hT)
    · exact Submodule.subset_span hT
    · rw [Set.mem_star] at hT
      have hmem : star T ∈ S := Submodule.subset_span hT
      simpa using star_mem hmem
  have hcent : ∀ Y ∈ (S : Set _).centralizer, Y ∈ (groupVonNeumannAlgebra G).commutant := by
    intro Y hY
    rw [groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    intro X hX
    exact hY X (hsub hX)
  intro T hT Y hY
  exact (mem_commutant_iff.mp (hcent Y hY) T hT).symm

/-- **Preservation of $L(G)$ under finite tensor sandwiches:** if a finite linear combination
$\Phi(T) = \sum_{i \in s} c_i A_i^* (T \otimes 1_E) B_i$ maps every generator $\lambda_g$ into
$L(G)$, then $\Phi$ maps every $T \in L(G)$ into $L(G)$. -/
theorem finite_sandwich_mem_groupVonNeumannAlgebra {G E ι : Type*} [Group G]
    (s : Finset ι) (c : ι → ℂ)
    (A B : ι → (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2))
    (hgen : ∀ g : G,
      (∑ i ∈ s, c i • (A i).adjoint.comp
        ((tensorLeftOp E (leftRegularCLM G g)).comp (B i))) ∈
        groupVonNeumannAlgebra G)
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hT : T ∈ groupVonNeumannAlgebra G) :
    (∑ i ∈ s, c i • (A i).adjoint.comp ((tensorLeftOp E T).comp (B i))) ∈
      groupVonNeumannAlgebra G := by
  let Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →
      (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    fun X ↦ ∑ i ∈ s, c i • (A i).adjoint.comp ((tensorLeftOp E X).comp (B i))
  have hΦ_add : ∀ X Y, Φ (X + Y) = Φ X + Φ Y := fun X Y ↦ by
    dsimp only [Φ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorLeftOp_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
  have hΦ_smul : ∀ (z : ℂ) X, Φ (z • X) = z • Φ X := fun z X ↦ by
    dsimp only [Φ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorLeftOp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_comm]
  have hΦ_zero : Φ 0 = 0 := by
    have := hΦ_smul 0 0; simpa using this
  let S := leftRegularStarSubalgebra G
  have hΦ_S : ∀ X ∈ S, Φ X ∈ groupVonNeumannAlgebra G := fun X hX ↦ by
    have hsp : X ∈ Submodule.span ℂ (Set.range (leftRegularCLM G)) := hX
    refine Submodule.span_induction
      (p := fun X _ ↦ Φ X ∈ groupVonNeumannAlgebra G) ?_ ?_ ?_ ?_ hsp
    · rintro _ ⟨g, rfl⟩; exact hgen g
    · rw [hΦ_zero]; exact zero_mem _
    · intro u v _ _ hu hv; rw [hΦ_add]; exact add_mem hu hv
    · intro z u _ hu; rw [hΦ_smul]; exact SMulMemClass.smul_mem z hu
  let r : ℝ := ‖T‖ + 1
  have hr_pos : 0 < r := by positivity
  let T₀ : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    ((r⁻¹ : ℝ) : ℂ) • T
  have hT₀_mem : T₀ ∈ groupVonNeumannAlgebra G := SMulMemClass.smul_mem _ hT
  have hT₀_norm : ‖T₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc r⁻¹ * ‖T‖ ≤ r⁻¹ * r :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  have hΦT₀ : Φ T₀ ∈ groupVonNeumannAlgebra G := by
    rw [← (groupVonNeumannAlgebra G).commutant_commutant, mem_commutant_iff]
    intro Y hY
    ext1 ξ
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    apply eq_of_forall_dist_le
    intro ε hε
    rw [dist_eq_norm]
    set C : ℝ := ∑ i ∈ s, ‖c i‖ * ‖(A i).adjoint‖
    have hC0 : 0 ≤ C :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    set M : ℝ := (‖Y‖ + 1) * (C + 1)
    have hM_pos : 0 < M := by positivity
    set δ : ℝ := ε / (2 * M)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM_pos)
    let eIdx : Bool × s ≃ Fin (Fintype.card (Bool × s)) := Fintype.equivFin (Bool × s)
    let vecs : Fin (Fintype.card (Bool × s)) → lp (fun _ : G × E ↦ ℂ) 2 := fun j ↦
      if (eIdx.symm j).1 then B (eIdx.symm j).2.1 (Y ξ) else B (eIdx.symm j).2.1 ξ
    obtain ⟨X, hXS, _, hXapprox⟩ :=
      tensorLeftOp_sot_approx S (groupVonNeumannAlgebra_subset_bicommutant_leftRegular G hT₀_mem)
        hT₀_norm vecs hδ
    have hcommX : Y (Φ X ξ) = Φ X (Y ξ) :=
      (DFunLike.congr_fun (mem_commutant_iff.mp hY (Φ X) (hΦ_S X hXS)) ξ).symm
    have hdiff_bound : ∀ (η : lp (fun _ : G ↦ ℂ) 2),
        (∀ i : s, ‖tensorLeftOp E X (B i.1 η) - tensorLeftOp E T₀ (B i.1 η)‖ < δ) →
        ‖Φ X η - Φ T₀ η‖ ≤ C * δ := fun η hη ↦ by
      have hsub_eq : Φ X η - Φ T₀ η =
          ∑ i ∈ s, c i • (A i).adjoint
            (tensorLeftOp E X (B i η) - tensorLeftOp E T₀ (B i η)) := by
        simp only [Φ, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ← Finset.sum_sub_distrib, ← smul_sub, ← map_sub]
      rw [hsub_eq]
      calc ‖∑ i ∈ s, c i • (A i).adjoint
              (tensorLeftOp E X (B i η) - tensorLeftOp E T₀ (B i η))‖
          ≤ ∑ i ∈ s, ‖c i • (A i).adjoint
              (tensorLeftOp E X (B i η) - tensorLeftOp E T₀ (B i η))‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ s, ‖c i‖ * ‖(A i).adjoint‖ * δ := by
            rw [← Finset.sum_attach s, ← Finset.sum_attach s]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact ((A i.1).adjoint.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hη i).le (norm_nonneg _))
        _ = C * δ := (Finset.sum_mul _ _ _).symm
    have h1 : ‖Φ X ξ - Φ T₀ ξ‖ ≤ C * δ :=
      hdiff_bound ξ fun i ↦ by
        have h := hXapprox (eIdx (false, i))
        simpa [vecs] using h
    have h2 : ‖Φ X (Y ξ) - Φ T₀ (Y ξ)‖ ≤ C * δ :=
      hdiff_bound (Y ξ) fun i ↦ by
        have h := hXapprox (eIdx (true, i))
        simpa [vecs] using h
    have hsum_le_M : (‖Y‖ + 1) * C ≤ M :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hMd : M * δ = ε / 2 := by
      rw [show δ = ε / (2 * M) from rfl, mul_div_assoc', mul_comm 2 M,
        mul_div_mul_left _ _ hM_pos.ne']
    have hsplit : Y (Φ T₀ ξ) - Φ T₀ (Y ξ) =
        Y (Φ T₀ ξ - Φ X ξ) + (Φ X (Y ξ) - Φ T₀ (Y ξ)) := by
      rw [map_sub, hcommX]; abel
    have htri := norm_add_le (Y (Φ T₀ ξ - Φ X ξ)) (Φ X (Y ξ) - Φ T₀ (Y ξ))
    have hYop := Y.le_opNorm (Φ T₀ ξ - Φ X ξ)
    have hrev : ‖Φ T₀ ξ - Φ X ξ‖ = ‖Φ X ξ - Φ T₀ ξ‖ := norm_sub_rev _ _
    have hmulY : ‖Y‖ * ‖Φ X ξ - Φ T₀ ξ‖ ≤ ‖Y‖ * (C * δ) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg Y)
    have hMC : (‖Y‖ + 1) * C * δ ≤ M * δ := mul_le_mul_of_nonneg_right hsum_le_M hδ.le
    have halg : ‖Y‖ * (C * δ) + C * δ = (‖Y‖ + 1) * C * δ := by ring
    rw [hrev] at hYop
    rw [hsplit]
    linarith
  have hT_eq : T = ((r : ℝ) : ℂ) • T₀ := by
    rw [show T₀ = ((r⁻¹ : ℝ) : ℂ) • T from rfl, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
  change Φ T ∈ groupVonNeumannAlgebra G
  rw [hT_eq, hΦ_smul]
  exact SMulMemClass.smul_mem _ hΦT₀

end TensorSOTApprox

section HaagerupSemigroup

/-- Type of finite sets of undirected edges in the Cayley tree of $\mathbb{F}_2$. -/
abbrev EdgeSetF2 : Type := Finset (Sym2 (FreeGroup Bool))

/-- Vacuum vector $\delta_\emptyset \in \ell^2(\mathcal{P}_{\mathrm{fin}}(E(\mathbb{F}_2)))$. -/
noncomputable def haagVacuum : lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  lp.single 2 (∅ : EdgeSetF2) (1 : ℂ)

private lemma haagVacuum_apply (F : EdgeSetF2) :
    haagVacuum F = if F = ∅ then 1 else 0 := by
  change (lp.single (E := fun _ : EdgeSetF2 ↦ ℂ) 2 ∅ (1 : ℂ)) F = _
  by_cases h : F = ∅
  · subst h; simp
  · simp [lp.single_apply, h]

private lemma inner_haagVacuum_left (v : lp (fun _ : EdgeSetF2 ↦ ℂ) 2) :
    ⟪haagVacuum, v⟫_ℂ = v ∅ := by
  rw [haagVacuum, lp.inner_single_left]; simp

lemma memℓp_diagFlip (e : Sym2 (FreeGroup Bool))
    (f : lp (fun _ : EdgeSetF2 ↦ ℂ) 2) :
    Memℓp (fun F : EdgeSetF2 ↦ if e ∈ F then -f F else f F) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  refine hf.congr fun F ↦ ?_
  by_cases he : e ∈ F <;> simp [he]

/-- Diagonal sign-flip operator on $\ell^2(\mathcal{P}_{\mathrm{fin}}(E))$ negating subsets
containing the edge `e`. -/
noncomputable def diagFlip (e : Sym2 (FreeGroup Bool)) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 →L[ℂ] lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun F ↦ if e ∈ F then -f F else f F, memℓp_diagFlip e f⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun F ↦ by
        change (if e ∈ F then -(f F + g F) else f F + g F) =
          (if e ∈ F then -f F else f F) + (if e ∈ F then -g F else g F)
        split_ifs <;> ring)
      map_smul' := fun c f ↦ Subtype.ext (funext fun F ↦ by
        change (if e ∈ F then -(c * f F) else c * f F) =
          c * (if e ∈ F then -f F else f F)
        split_ifs <;> ring) }
    1 fun f ↦ by
      rw [one_mul]
      have hsq : ‖(⟨fun F ↦ if e ∈ F then -f F else f F, memℓp_diagFlip e f⟩ :
          lp (fun _ : EdgeSetF2 ↦ ℂ) 2)‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        refine tsum_congr fun F ↦ ?_
        change ‖if e ∈ F then -f F else f F‖ ^ 2 = ‖f F‖ ^ 2
        by_cases he : e ∈ F <;> simp [he]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

private lemma diagFlip_apply (e : Sym2 (FreeGroup Bool))
    (f : lp (fun _ : EdgeSetF2 ↦ ℂ) 2) (F : EdgeSetF2) :
    diagFlip e f F = if e ∈ F then -f F else f F := rfl

private lemma star_diagFlip (e : Sym2 (FreeGroup Bool)) :
    star (diagFlip e) = diagFlip e := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun F ↦ ?_
  rw [diagFlip_apply, diagFlip_apply]
  by_cases he : e ∈ F <;> simp [he, RCLike.inner_apply]

/-- Involution on finite edge sets toggling membership of the edge `e`. -/
def swapFlipEquiv (e : Sym2 (FreeGroup Bool)) : EdgeSetF2 ≃ EdgeSetF2 where
  toFun F := symmDiff F {e}
  invFun F := symmDiff F {e}
  left_inv F := by ext x; simp
  right_inv F := by ext x; simp

/-- Unitary swap operator on $\ell^2(\mathcal{P}_{\mathrm{fin}}(E))$ induced by `swapFlipEquiv`.
-/
noncomputable def swapFlip (e : Sym2 (FreeGroup Bool)) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 →L[ℂ] lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  (lpCongrEquiv (swapFlipEquiv e)).toLinearIsometry.toContinuousLinearMap

private lemma swapFlip_apply (e : Sym2 (FreeGroup Bool))
    (f : lp (fun _ : EdgeSetF2 ↦ ℂ) 2) (F : EdgeSetF2) :
    swapFlip e f F = f (symmDiff F {e}) := rfl

private lemma star_swapFlip (e : Sym2 (FreeGroup Bool)) :
    star (swapFlip e) = swapFlip e := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (swapFlipEquiv e).tsum_eq (fun F ↦ ⟪u F, swapFlip e v F⟫_ℂ)]
  refine tsum_congr fun F ↦ ?_
  have hinv : symmDiff (symmDiff F {e}) {e} = F := by ext x; simp
  change ⟪swapFlip e u F, v F⟫_ℂ =
    ⟪u (symmDiff F {e}), swapFlip e v (symmDiff F {e})⟫_ℂ
  rw [swapFlip_apply, swapFlip_apply, hinv]

/-- Single-edge orthogonal reflection
$r \cdot \mathrm{diagFlip}(e) + \sqrt{1-r^2}\,\mathrm{swapFlip}(e)$ on
$\ell^2(\mathcal{P}_{\mathrm{fin}}(E))$. -/
noncomputable def edgeFlip (r : ℝ) (e : Sym2 (FreeGroup Bool)) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 →L[ℂ] lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  (r : ℂ) • diagFlip e + (Real.sqrt (1 - r ^ 2) : ℂ) • swapFlip e

private lemma edgeFlip_apply (r : ℝ) (e : Sym2 (FreeGroup Bool))
    (f : lp (fun _ : EdgeSetF2 ↦ ℂ) 2) (F : EdgeSetF2) :
    edgeFlip r e f F =
      (r : ℂ) * (if e ∈ F then -f F else f F) +
      (Real.sqrt (1 - r ^ 2) : ℂ) * f (symmDiff F {e}) := by
  rw [edgeFlip, add_apply, smul_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    diagFlip_apply, swapFlip_apply]

private lemma star_edgeFlip (r : ℝ) (e : Sym2 (FreeGroup Bool)) :
    star (edgeFlip r e) = edgeFlip r e := by
  simp only [edgeFlip, star_add, star_smul, star_diagFlip, star_swapFlip, Complex.star_def,
    Complex.conj_ofReal]

private lemma edgeFlip_mul_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (e : Sym2 (FreeGroup Bool)) :
    edgeFlip r e * edgeFlip r e = 1 := by
  have hsq : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1 : (r : ℂ) * (r : ℂ) +
      (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.sqrt (1 - r ^ 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt hsq]
    norm_cast; ring
  ext1 f; ext F
  rw [mul_apply_eq_comp, one_apply_eq_self, edgeFlip_apply, edgeFlip_apply, edgeFlip_apply]
  have hinv : symmDiff (symmDiff F {e}) {e} = F := by ext x; simp
  rw [hinv]
  by_cases he : e ∈ F
  · have hnot : e ∉ symmDiff F {e} := by simp [Finset.mem_symmDiff, he]
    simp only [he, hnot, ↓reduceIte]
    calc (r : ℂ) * -((r : ℂ) * -f F + (Real.sqrt (1 - r ^ 2) : ℂ) * f (symmDiff F {e})) +
          (Real.sqrt (1 - r ^ 2) : ℂ) *
            ((r : ℂ) * f (symmDiff F {e}) + (Real.sqrt (1 - r ^ 2) : ℂ) * f F)
        = ((r : ℂ) * (r : ℂ) +
            (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.sqrt (1 - r ^ 2) : ℂ)) * f F := by ring
      _ = f F := by rw [h1, one_mul]
  · have hmem : e ∈ symmDiff F {e} := by simp [Finset.mem_symmDiff, he]
    simp only [he, hmem, ↓reduceIte]
    calc (r : ℂ) * ((r : ℂ) * f F + (Real.sqrt (1 - r ^ 2) : ℂ) * f (symmDiff F {e})) +
          (Real.sqrt (1 - r ^ 2) : ℂ) *
            ((r : ℂ) * -f (symmDiff F {e}) + (Real.sqrt (1 - r ^ 2) : ℂ) * f F)
        = ((r : ℂ) * (r : ℂ) +
            (Real.sqrt (1 - r ^ 2) : ℂ) * (Real.sqrt (1 - r ^ 2) : ℂ)) * f F := by ring
      _ = f F := by rw [h1, one_mul]

lemma commute_edgeFlip (r : ℝ) (e₁ e₂ : Sym2 (FreeGroup Bool)) :
    Commute (edgeFlip r e₁) (edgeFlip r e₂) := by
  by_cases he : e₁ = e₂
  · subst he; exact Commute.refl _
  · rw [commute_iff_eq]; ext1 f; ext F
    simp only [mul_apply_eq_comp, edgeFlip_apply]
    have hcomm : symmDiff (symmDiff F {e₁}) {e₂} = symmDiff (symmDiff F {e₂}) {e₁} := by
      ext x; simp [Finset.mem_symmDiff]; tauto
    have h12 : e₁ ∈ symmDiff F {e₂} ↔ e₁ ∈ F := by simp [Finset.mem_symmDiff, he]
    have h21 : e₂ ∈ symmDiff F {e₁} ↔ e₂ ∈ F := by
      simp [Finset.mem_symmDiff, Ne.symm he]
    rw [hcomm]
    by_cases h1 : e₁ ∈ F <;> by_cases h2 : e₂ ∈ F
    · have h1' : e₁ ∈ symmDiff F {e₂} := h12.mpr h1
      have h2' : e₂ ∈ symmDiff F {e₁} := h21.mpr h2
      simp only [h1, h2, h1', h2', ↓reduceIte]; ring
    · have h1' : e₁ ∈ symmDiff F {e₂} := h12.mpr h1
      have h2' : e₂ ∉ symmDiff F {e₁} := fun h ↦ h2 (h21.mp h)
      simp only [h1, h2, h1', h2', ↓reduceIte]; ring
    · have h1' : e₁ ∉ symmDiff F {e₂} := fun h ↦ h1 (h12.mp h)
      have h2' : e₂ ∈ symmDiff F {e₁} := h21.mpr h2
      simp only [h1, h2, h1', h2', ↓reduceIte]; ring
    · have h1' : e₁ ∉ symmDiff F {e₂} := fun h ↦ h1 (h12.mp h)
      have h2' : e₂ ∉ symmDiff F {e₁} := fun h ↦ h2 (h21.mp h)
      simp only [h1, h2, h1', h2', ↓reduceIte]; ring

/-- Commuting product of `edgeFlip r e` over a finite set `S` of tree edges. -/
noncomputable def edgeFlipProd (r : ℝ) (S : EdgeSetF2) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 →L[ℂ] lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  S.noncommProd (edgeFlip r) fun _ _ _ _ _ ↦ commute_edgeFlip r _ _

private lemma edgeFlipProd_empty (r : ℝ) : edgeFlipProd r ∅ = 1 :=
  Finset.noncommProd_empty _ _

private lemma edgeFlipProd_insert (r : ℝ) {e : Sym2 (FreeGroup Bool)} {S : EdgeSetF2}
    (he : e ∉ S) :
    edgeFlipProd r (insert e S) = edgeFlip r e * edgeFlipProd r S :=
  Finset.noncommProd_insert_of_notMem S e (edgeFlip r) _ he

private lemma commute_edgeFlipProd_edgeFlip (r : ℝ) (S : EdgeSetF2)
    (e : Sym2 (FreeGroup Bool)) :
    Commute (edgeFlip r e) (edgeFlipProd r S) :=
  Finset.noncommProd_commute S (edgeFlip r) _ (edgeFlip r e) fun _ _ ↦ commute_edgeFlip r _ _

private lemma star_edgeFlipProd (r : ℝ) (S : EdgeSetF2) :
    star (edgeFlipProd r S) = edgeFlipProd r S := by
  induction S using Finset.induction_on with
  | empty => rw [edgeFlipProd_empty, star_one]
  | insert e S he ih =>
    rw [edgeFlipProd_insert r he, star_mul, ih, star_edgeFlip,
      ← (commute_edgeFlipProd_edgeFlip r S e).eq]

private lemma edgeFlipProd_mul_edgeFlip {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (S : EdgeSetF2) (e : Sym2 (FreeGroup Bool)) :
    edgeFlipProd r S * edgeFlip r e = edgeFlipProd r (symmDiff S {e}) := by
  by_cases he : e ∈ S
  · have hS : S = insert e (S.erase e) := (Finset.insert_erase he).symm
    have hdiff : symmDiff S {e} = S.erase e := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [hdiff]
    conv_lhs => rw [hS]
    rw [edgeFlipProd_insert r (Finset.notMem_erase e S),
      (commute_edgeFlipProd_edgeFlip r (S.erase e) e).eq, mul_assoc,
      edgeFlip_mul_self hr0 hr1 e, mul_one]
  · have hdiff : symmDiff S {e} = insert e S := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [hdiff, edgeFlipProd_insert r he, (commute_edgeFlipProd_edgeFlip r S e).eq]

private lemma edgeFlipProd_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (S₁ S₂ : EdgeSetF2) :
    edgeFlipProd r S₁ * edgeFlipProd r S₂ = edgeFlipProd r (symmDiff S₁ S₂) := by
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty =>
    rw [edgeFlipProd_empty, mul_one]
    have hbot : symmDiff S₁ (∅ : EdgeSetF2) = S₁ := by
      ext x; simp [Finset.mem_symmDiff]
    rw [hbot]
  | insert e S₂ he ih =>
    have hsd : symmDiff (symmDiff S₁ {e}) S₂ = symmDiff S₁ (insert e S₂) := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [edgeFlipProd_insert r he, ← mul_assoc, edgeFlipProd_mul_edgeFlip hr0 hr1 S₁ e,
      ih (symmDiff S₁ {e}), hsd]

private lemma edgeFlipProd_apply_vacuum (r : ℝ) (S F : EdgeSetF2) :
    edgeFlipProd r S haagVacuum F =
      if F ⊆ S then
        ((r ^ (S.card - F.card) * (Real.sqrt (1 - r ^ 2)) ^ F.card : ℝ) : ℂ)
      else 0 := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    rw [edgeFlipProd_empty, one_apply_eq_self, haagVacuum_apply]
    by_cases hF : F = ∅
    · subst hF; simp
    · have hnot : ¬ F ⊆ (∅ : EdgeSetF2) := fun h ↦ hF (Finset.subset_empty.mp h)
      simp [hF, hnot]
  | insert e S he ih =>
    rw [edgeFlipProd_insert r he, mul_apply_eq_comp, edgeFlip_apply, ih F, ih (symmDiff F {e})]
    by_cases heF : e ∈ F
    · have hnotS : ¬ F ⊆ S := fun h ↦ he (h heF)
      have hsd : symmDiff F {e} = F.erase e := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hx : x = e
        · subst hx; simp [heF]
        · simp [hx]
      have hsub_iff : F.erase e ⊆ S ↔ F ⊆ insert e S := by
        constructor
        · intro h x hx
          by_cases hxe : x = e
          · subst hxe; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hxe, hx⟩))
        · intro h x hx
          rcases Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hx)) with rfl | hxS
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hxS
      simp only [heF, hnotS, ↓reduceIte, neg_zero, mul_zero, zero_add, hsd]
      by_cases hsub : F ⊆ insert e S
      · have hsub' : F.erase e ⊆ S := hsub_iff.mpr hsub
        simp only [hsub', hsub, ↓reduceIte]
        have hcardF : (F.erase e).card + 1 = F.card := Finset.card_erase_add_one heF
        have hcardS : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem he
        have hsub_card : S.card - (F.erase e).card = (insert e S).card - F.card := by omega
        have hpow : (Real.sqrt (1 - r ^ 2)) ^ F.card =
            (Real.sqrt (1 - r ^ 2)) ^ (F.erase e).card * Real.sqrt (1 - r ^ 2) := by
          rw [← hcardF, pow_succ]
        rw [← Complex.ofReal_mul]
        congr 1
        rw [hsub_card, hpow]
        ring
      · have hnot' : ¬ F.erase e ⊆ S := fun h ↦ hsub (hsub_iff.mp h)
        simp only [hnot', hsub, ↓reduceIte, mul_zero]
    · have hesd : e ∈ symmDiff F {e} := by simp [Finset.mem_symmDiff, heF]
      have hnot_sd : ¬ symmDiff F {e} ⊆ S := fun h ↦ he (h hesd)
      have hsub_iff : F ⊆ S ↔ F ⊆ insert e S := by
        constructor
        · intro h; exact h.trans (Finset.subset_insert e S)
        · intro h x hx
          rcases Finset.mem_insert.mp (h hx) with rfl | hxS
          · exact absurd hx heF
          · exact hxS
      simp only [heF, hnot_sd, ↓reduceIte, mul_zero, add_zero]
      by_cases hsub : F ⊆ S
      · have hsub' : F ⊆ insert e S := hsub_iff.mp hsub
        simp only [hsub, hsub', ↓reduceIte]
        have hcardS : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem he
        have hle : F.card ≤ S.card := Finset.card_le_card hsub
        have hsub_card : (insert e S).card - F.card = (S.card - F.card) + 1 := by omega
        rw [← Complex.ofReal_mul]
        congr 1
        rw [hsub_card, pow_succ]
        ring
      · have hnot' : ¬ F ⊆ insert e S := fun h ↦ hsub (hsub_iff.mpr h)
        simp only [hsub, hnot', ↓reduceIte, mul_zero]

private lemma inner_haagVacuum_edgeFlipProd (r : ℝ) (S : EdgeSetF2) :
    ⟪haagVacuum, edgeFlipProd r S haagVacuum⟫_ℂ = ((r ^ S.card : ℝ) : ℂ) := by
  rw [inner_haagVacuum_left, edgeFlipProd_apply_vacuum]
  simp

/-- Left translation of unoriented Cayley-tree edges by `g : FreeGroup Bool`. -/
def shiftEdge (g : FreeGroup Bool) :
    Sym2 (FreeGroup Bool) ≃ Sym2 (FreeGroup Bool) where
  toFun := Sym2.map (g * ·)
  invFun := Sym2.map (g⁻¹ * ·)
  left_inv e := by
    rw [Sym2.map_map]
    have h : ((g⁻¹ * ·) ∘ (g * ·)) = id := funext fun x ↦ by simp
    rw [h, Sym2.map_id]; rfl
  right_inv e := by
    rw [Sym2.map_map]
    have h : ((g * ·) ∘ (g⁻¹ * ·)) = id := funext fun x ↦ by simp
    rw [h, Sym2.map_id]; rfl

/-- Induced action of `g : FreeGroup Bool` on finite sets of Cayley-tree edges. -/
def shiftEdgeSetEquiv (g : FreeGroup Bool) : EdgeSetF2 ≃ EdgeSetF2 where
  toFun S := S.map (shiftEdge g).toEmbedding
  invFun S := S.map (shiftEdge g⁻¹).toEmbedding
  left_inv S := by
    ext e
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, shiftEdge, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [Sym2.map_map]
      have h : ((g⁻¹ * ·) ∘ (g * ·)) = id := funext fun x ↦ by simp
      rw [h, Sym2.map_id]; exact ha
    · intro he
      refine ⟨Sym2.map (g * ·) e, ⟨e, he, rfl⟩, ?_⟩
      rw [Sym2.map_map]
      have h : ((g⁻¹ * ·) ∘ (g * ·)) = id := funext fun x ↦ by simp
      rw [h, Sym2.map_id]; rfl
  right_inv S := by
    ext e
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, shiftEdge, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [Sym2.map_map]
      have h : ((g * ·) ∘ (g⁻¹ * ·)) = id := funext fun x ↦ by simp
      rw [h, Sym2.map_id]; exact ha
    · intro he
      refine ⟨Sym2.map (g⁻¹ * ·) e, ⟨e, he, rfl⟩, ?_⟩
      rw [Sym2.map_map]
      have h : ((g * ·) ∘ (g⁻¹ * ·)) = id := funext fun x ↦ by simp
      rw [h, Sym2.map_id]; rfl

private lemma shiftEdgeSetEquiv_one (S : EdgeSetF2) : shiftEdgeSetEquiv 1 S = S := by
  ext e
  simp only [shiftEdgeSetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
    shiftEdge]
  have h : ((1 : FreeGroup Bool) * ·) = id := funext fun x ↦ one_mul x
  rw [h, Sym2.map_id]
  simp

private lemma shiftEdgeSetEquiv_mul (g h : FreeGroup Bool) (S : EdgeSetF2) :
    shiftEdgeSetEquiv (g * h) S = shiftEdgeSetEquiv g (shiftEdgeSetEquiv h S) := by
  ext e
  simp only [shiftEdgeSetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
    shiftEdge]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Sym2.map (h * ·) a, ⟨a, ha, rfl⟩, ?_⟩
    rw [Sym2.map_map]; congr 1; funext x; simp [mul_assoc]
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [Sym2.map_map]; congr 1; funext x; simp [mul_assoc]

private lemma mem_shiftEdgeSetEquiv_iff (g : FreeGroup Bool) (e : Sym2 (FreeGroup Bool))
    (S : EdgeSetF2) :
    e ∈ shiftEdgeSetEquiv g⁻¹ S ↔ shiftEdge g e ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp h
    have : shiftEdge g e = a := by
      rw [← hEq]; exact (shiftEdge g).apply_symm_apply a
    rwa [this]
  · intro h
    exact Finset.mem_map.mpr ⟨shiftEdge g e, h, (shiftEdge g).symm_apply_apply e⟩

private lemma shiftEdgeSetEquiv_symmDiff (g : FreeGroup Bool) (S₁ S₂ : EdgeSetF2) :
    shiftEdgeSetEquiv g (symmDiff S₁ S₂) =
      symmDiff (shiftEdgeSetEquiv g S₁) (shiftEdgeSetEquiv g S₂) := by
  ext e
  have h1 : ∀ S : EdgeSetF2,
      e ∈ shiftEdgeSetEquiv g S ↔ shiftEdge g⁻¹ e ∈ S := fun S ↦ by
    simpa using mem_shiftEdgeSetEquiv_iff g⁻¹ e S
  rw [Finset.mem_symmDiff, h1, h1, h1, Finset.mem_symmDiff]

/-- Unitary left-translation operator on $\ell^2(\mathcal{P}_{\mathrm{fin}}(E))$ induced by
`shiftEdgeSetEquiv`. -/
noncomputable def edgeShift (g : FreeGroup Bool) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 →L[ℂ] lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  (lpCongrEquiv (shiftEdgeSetEquiv g)).toLinearIsometry.toContinuousLinearMap

private lemma edgeShift_apply (g : FreeGroup Bool)
    (f : lp (fun _ : EdgeSetF2 ↦ ℂ) 2) (F : EdgeSetF2) :
    edgeShift g f F = f (shiftEdgeSetEquiv g⁻¹ F) := rfl

private lemma edgeShift_one : edgeShift 1 = 1 := by
  ext1 f; ext F
  rw [edgeShift_apply, one_apply_eq_self, inv_one, shiftEdgeSetEquiv_one]

private lemma edgeShift_mul (g h : FreeGroup Bool) :
    edgeShift (g * h) = edgeShift g * edgeShift h := by
  ext1 f; ext F
  rw [mul_apply_eq_comp, edgeShift_apply, edgeShift_apply, edgeShift_apply,
    mul_inv_rev, shiftEdgeSetEquiv_mul]

private lemma star_edgeShift (g : FreeGroup Bool) :
    star (edgeShift g) = edgeShift g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (shiftEdgeSetEquiv g).tsum_eq (fun F ↦ ⟪u F, edgeShift g v F⟫_ℂ)]
  refine tsum_congr fun F ↦ ?_
  rw [edgeShift_apply, edgeShift_apply, inv_inv]
  have h1 : shiftEdgeSetEquiv g⁻¹ (shiftEdgeSetEquiv g F) = F := by
    rw [← shiftEdgeSetEquiv_mul, inv_mul_cancel, shiftEdgeSetEquiv_one]
  rw [h1]

private lemma edgeShift_haagVacuum (g : FreeGroup Bool) :
    edgeShift g haagVacuum = haagVacuum := by
  ext F
  rw [edgeShift_apply, haagVacuum_apply, haagVacuum_apply]
  have hiff : shiftEdgeSetEquiv g⁻¹ F = ∅ ↔ F = ∅ := by
    simp [shiftEdgeSetEquiv]
  simp [hiff]

private lemma edgeShift_mul_edgeFlip (r : ℝ) (g : FreeGroup Bool) (e : Sym2 (FreeGroup Bool)) :
    edgeShift g * edgeFlip r e = edgeFlip r (shiftEdge g e) * edgeShift g := by
  ext1 f; ext F
  rw [mul_apply_eq_comp, mul_apply_eq_comp, edgeShift_apply, edgeFlip_apply,
    edgeFlip_apply, edgeShift_apply, edgeShift_apply]
  have hmem : e ∈ shiftEdgeSetEquiv g⁻¹ F ↔ shiftEdge g e ∈ F :=
    mem_shiftEdgeSetEquiv_iff g e F
  have hsd : symmDiff (shiftEdgeSetEquiv g⁻¹ F) {e} =
      shiftEdgeSetEquiv g⁻¹ (symmDiff F {shiftEdge g e}) := by
    rw [shiftEdgeSetEquiv_symmDiff]
    congr 1
    ext a
    simp only [shiftEdgeSetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_singleton,
      Equiv.toEmbedding_apply]
    constructor
    · intro ha
      rw [ha]
      refine ⟨shiftEdge g e, rfl, ?_⟩
      change (shiftEdge g).symm (shiftEdge g e) = e
      exact (shiftEdge g).symm_apply_apply e
    · rintro ⟨_, rfl, rfl⟩
      change ((shiftEdge g).symm (shiftEdge g e)) = e
      exact (shiftEdge g).symm_apply_apply e
  rw [hsd]
  simp only [hmem]

private lemma edgeShift_mul_edgeFlipProd (r : ℝ) (g : FreeGroup Bool) (S : EdgeSetF2) :
    edgeShift g * edgeFlipProd r S = edgeFlipProd r (shiftEdgeSetEquiv g S) * edgeShift g := by
  induction S using Finset.induction_on with
  | empty =>
    have hempty : shiftEdgeSetEquiv g ∅ = ∅ := by simp [shiftEdgeSetEquiv]
    rw [hempty, edgeFlipProd_empty, mul_one, one_mul]
  | insert e S he ih =>
    have hins : shiftEdgeSetEquiv g (insert e S) =
        insert (shiftEdge g e) (shiftEdgeSetEquiv g S) := by
      simp [shiftEdgeSetEquiv]
    have hnot : shiftEdge g e ∉ shiftEdgeSetEquiv g S := by
      intro hmem
      obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp hmem
      exact he ((shiftEdge g).injective hEq ▸ ha)
    rw [hins, edgeFlipProd_insert r he, edgeFlipProd_insert r hnot, ← mul_assoc,
      edgeShift_mul_edgeFlip, mul_assoc, ih, ← mul_assoc]

/-- Unitary Haagerup representation $\pi_r(g)$ on $\ell^2(\mathcal{P}_{\mathrm{fin}}(E))$ with
vacuum matrix coefficient $r^{|g|}$. -/
noncomputable def haagRep (r : ℝ) (g : FreeGroup Bool) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 →L[ℂ] lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  edgeFlipProd r (geodesicEdges g) * edgeShift g

private lemma haagRep_one (r : ℝ) : haagRep r 1 = 1 := by
  have hge : geodesicEdges (1 : FreeGroup Bool) = ∅ := by
    have h := card_geodesicEdges (1 : FreeGroup Bool)
    rw [wordLen_eq_zero_iff.mpr rfl] at h
    exact Finset.card_eq_zero.mp h
  rw [haagRep, hge, edgeFlipProd_empty, edgeShift_one, mul_one]

private lemma haagRep_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (g h : FreeGroup Bool) :
    haagRep r (g * h) = haagRep r g * haagRep r h := by
  have hshift : shiftEdgeSetEquiv g (geodesicEdges h) =
      (geodesicEdges h).map
        ⟨Sym2.map (g * ·), Sym2.map.injective (mul_right_injective g)⟩ := rfl
  rw [haagRep, geodesicEdges_mul, ← hshift, ← edgeFlipProd_mul hr0 hr1, edgeShift_mul]
  calc edgeFlipProd r (geodesicEdges g) * edgeFlipProd r (shiftEdgeSetEquiv g (geodesicEdges h)) *
          (edgeShift g * edgeShift h)
      = edgeFlipProd r (geodesicEdges g) *
          (edgeFlipProd r (shiftEdgeSetEquiv g (geodesicEdges h)) * edgeShift g) *
          edgeShift h := by simp only [mul_assoc]
    _ = edgeFlipProd r (geodesicEdges g) * (edgeShift g * edgeFlipProd r (geodesicEdges h)) *
          edgeShift h := by rw [← edgeShift_mul_edgeFlipProd]
    _ = haagRep r g * haagRep r h := by dsimp [haagRep]; simp only [mul_assoc]

private lemma star_haagRep {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (g : FreeGroup Bool) :
    star (haagRep r g) = haagRep r g⁻¹ := by
  have hunit : star (haagRep r g) * haagRep r g = 1 := by
    calc star (haagRep r g) * haagRep r g
        = edgeShift g⁻¹ * edgeFlipProd r (geodesicEdges g) *
            (edgeFlipProd r (geodesicEdges g) * edgeShift g) := by
            dsimp [haagRep]; rw [star_mul, star_edgeShift, star_edgeFlipProd]
      _ = edgeShift g⁻¹ * (edgeFlipProd r (geodesicEdges g) *
            edgeFlipProd r (geodesicEdges g)) * edgeShift g := by simp only [mul_assoc]
      _ = edgeShift g⁻¹ * edgeShift g := by
            rw [edgeFlipProd_mul hr0 hr1, symmDiff_self, Finset.bot_eq_empty,
              edgeFlipProd_empty, mul_one]
      _ = 1 := by rw [← edgeShift_mul, inv_mul_cancel, edgeShift_one]
  calc star (haagRep r g) = star (haagRep r g) * 1 := (mul_one _).symm
    _ = star (haagRep r g) * (haagRep r g * haagRep r g⁻¹) := by
          rw [← haagRep_mul hr0 hr1, mul_inv_cancel, haagRep_one]
    _ = (star (haagRep r g) * haagRep r g) * haagRep r g⁻¹ := (mul_assoc _ _ _).symm
    _ = haagRep r g⁻¹ := by rw [hunit, one_mul]

private lemma norm_haagRep_vacuum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (g : FreeGroup Bool) :
    ‖haagRep r g haagVacuum‖ = 1 := by
  have hin : ⟪haagRep r g haagVacuum, haagRep r g haagVacuum⟫_ℂ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, star_haagRep hr0 hr1, ← haagRep_mul hr0 hr1, inv_mul_cancel,
      haagRep_one, one_apply_eq_self, inner_haagVacuum_left, haagVacuum_apply]
    simp
  have hsq : ‖haagRep r g haagVacuum‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hin
    have hnorm : ⟪haagRep r g haagVacuum, haagRep r g haagVacuum⟫_ℂ =
        ((‖haagRep r g haagVacuum‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    rw [hnorm, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (haagRep r g haagVacuum)]

private lemma inner_haagVacuum_haagRep (r : ℝ) (g : FreeGroup Bool) :
    ⟪haagVacuum, haagRep r g haagVacuum⟫_ℂ = ((r ^ wordLen g : ℝ) : ℂ) := by
  rw [haagRep, mul_apply_eq_comp, edgeShift_haagVacuum, inner_haagVacuum_edgeFlipProd,
    card_geodesicEdges]

/-- Projection of a real parameter onto the unit interval $[0, 1]$. -/
def clamp01 (r : ℝ) : ℝ := max 0 (min r 1)

@[simp] theorem clamp01_zero : clamp01 0 = 0 := by simp [clamp01]

private lemma clamp01_nonneg (r : ℝ) : 0 ≤ clamp01 r := le_max_left _ _

private lemma clamp01_le_one (r : ℝ) : clamp01 r ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

private lemma clamp01_eq_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : clamp01 r = r := by
  rw [clamp01, min_eq_left hr1, max_eq_right hr0]

/-- Unit vector $\pi_{\mathrm{clamp}(r)}(g^{-1})\delta_\emptyset$ in
$\ell^2(\mathcal{P}_{\mathrm{fin}}(E))$. -/
noncomputable def haagVec (r : ℝ) (g : FreeGroup Bool) :
    lp (fun _ : EdgeSetF2 ↦ ℂ) 2 :=
  haagRep (clamp01 r) g⁻¹ haagVacuum

private lemma norm_haagVec (r : ℝ) (g : FreeGroup Bool) : ‖haagVec r g‖ = 1 :=
  norm_haagRep_vacuum (clamp01_nonneg r) (clamp01_le_one r) g⁻¹

private lemma inner_haagVec {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a b : FreeGroup Bool) :
    ⟪haagVec r a, haagVec r b⟫_ℂ = ((r ^ wordLen (a * b⁻¹) : ℝ) : ℂ) := by
  dsimp [haagVec]
  rw [clamp01_eq_self hr0 hr1, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
    star_haagRep hr0 hr1, inv_inv, ← haagRep_mul hr0 hr1, inner_haagVacuum_haagRep]

lemma memℓp_haagIso_inner (r : ℝ) (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    Memℓp (fun g : FreeGroup Bool ↦ ξ g • haagVec r g) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hξ
  refine hξ.congr fun g ↦ ?_
  rw [norm_smul, norm_haagVec, mul_one]

/-- Canonical Haagerup isometric dilation
$V_r : \ell^2(\mathbb{F}_2) \to \ell^2(\mathbb{F}_2 \times \mathcal{P}_{\mathrm{fin}}(E))$
sending $\delta_g \mapsto \delta_g \otimes \pi_r(g^{-1})\delta_\emptyset$. -/
noncomputable def haagIso (r : ℝ) :
    lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : FreeGroup Bool × EdgeSetF2 ↦ ℂ) 2 :=
  (lpProdEquivRight (FreeGroup Bool) EdgeSetF2).toLinearIsometry.toContinuousLinearMap.comp
    (LinearMap.mkContinuous
      ({ toFun := fun ξ ↦ ⟨fun g ↦ ξ g • haagVec r g, memℓp_haagIso_inner r ξ⟩
         map_add' := fun ξ η ↦ Subtype.ext (funext fun g ↦ by
           change (ξ g + η g) • haagVec r g = ξ g • haagVec r g + η g • haagVec r g
           rw [add_smul])
         map_smul' := fun c ξ ↦ Subtype.ext (funext fun g ↦ by
           change (c * ξ g) • haagVec r g = c • (ξ g • haagVec r g)
           rw [mul_smul]) } :
        lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →ₗ[ℂ]
          lp (fun _ : FreeGroup Bool ↦ lp (fun _ : EdgeSetF2 ↦ ℂ) 2) 2)
      1 fun ξ ↦ by
        rw [one_mul]
        have hsq : ‖(⟨fun g ↦ ξ g • haagVec r g, memℓp_haagIso_inner r ξ⟩ :
            lp (fun _ : FreeGroup Bool ↦ lp (fun _ : EdgeSetF2 ↦ ℂ) 2) 2)‖ ^ 2 =
            ‖ξ‖ ^ 2 := by
          rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
          refine tsum_congr fun g ↦ ?_
          change ‖ξ g • haagVec r g‖ ^ 2 = ‖ξ g‖ ^ 2
          rw [norm_smul, norm_haagVec, mul_one]
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)

theorem haagIso_groupDelta (r : ℝ) (g : FreeGroup Bool) :
    haagIso r (groupDelta g) = lpTensorVec (groupDelta g) (haagVec r g) := by
  ext ⟨a, F⟩
  change ((groupDelta g a) • haagVec r a) F = groupDelta g a * haagVec r g F
  rw [groupDelta_eq_single]
  by_cases h : a = g
  · subst h; simp
  · simp [lp.single_apply, h]

theorem norm_haagIso_apply (r : ℝ) (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    ‖haagIso r ξ‖ = ‖ξ‖ := by
  change ‖lpProdEquivRight (FreeGroup Bool) EdgeSetF2
      ⟨fun g ↦ ξ g • haagVec r g, memℓp_haagIso_inner r ξ⟩‖ = ‖ξ‖
  rw [LinearIsometryEquiv.norm_map]
  have hsq : ‖(⟨fun g ↦ ξ g • haagVec r g, memℓp_haagIso_inner r ξ⟩ :
      lp (fun _ : FreeGroup Bool ↦ lp (fun _ : EdgeSetF2 ↦ ℂ) 2) 2)‖ ^ 2 =
      ‖ξ‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine tsum_congr fun g ↦ ?_
    change ‖ξ g • haagVec r g‖ ^ 2 = ‖ξ g‖ ^ 2
    rw [norm_smul, norm_haagVec, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem haagIso_adjoint_comp_self (r : ℝ) : (haagIso r).adjoint.comp (haagIso r) = 1 := by
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    haagIso_groupDelta, haagIso_groupDelta, inner_lpTensorVec, one_apply_eq_self]
  by_cases h : a = b
  · subst h
    have hv : ⟪haagVec r a, haagVec r a⟫_ℂ = 1 := by
      have h1 := norm_haagVec r a
      have h2 : ⟪haagVec r a, haagVec r a⟫_ℂ = ((‖haagVec r a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      rw [h2, h1]; simp
    rw [hv, mul_one]
  · have h0 : ⟪groupDelta a, groupDelta b⟫_ℂ = 0 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]
      simp [lp.single_apply, h]
    rw [h0, zero_mul]

/-- The radial Haagerup multiplier $\varphi_r(T) = V_r^*(T \otimes 1) V_r$ on
$\mathcal{B}(\ell^2(\mathbb{F}_2))$. -/
noncomputable def haagMap (r : ℝ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
  (haagIso r).adjoint.comp ((tensorLeftOp EdgeSetF2 T).comp (haagIso r))

theorem haagMap_def (r : ℝ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    haagMap r T = (haagIso r).adjoint.comp ((tensorLeftOp EdgeSetF2 T).comp (haagIso r)) := rfl

theorem haagMap_inner_delta {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    (a b : FreeGroup Bool) :
    ⟪groupDelta a, haagMap r T (groupDelta b)⟫_ℂ =
      ((r ^ wordLen (a * b⁻¹) : ℝ) : ℂ) * ⟪groupDelta a, T (groupDelta b)⟫_ℂ := by
  rw [haagMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, haagIso_groupDelta, haagIso_groupDelta,
    tensorLeftOp_lpTensorVec, inner_lpTensorVec, inner_haagVec hr0 hr1, mul_comm]

theorem haagMap_leftRegularCLM {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (g : FreeGroup Bool) :
    haagMap r (leftRegularCLM (FreeGroup Bool) g) =
      ((r ^ wordLen g : ℝ) : ℂ) • leftRegularCLM (FreeGroup Bool) g := by
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [haagMap_inner_delta hr0 hr1, smul_apply, inner_smul_right, leftRegularCLM_groupDelta]
  by_cases h : a = g * b
  · subst h
    have hmul : g * b * b⁻¹ = g := by group
    rw [hmul]
  · have h0 : ⟪groupDelta a, groupDelta (g * b)⟫_ℂ = 0 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]
      simp [lp.single_apply, h]
    rw [h0, mul_zero, mul_zero]

theorem haagMap_mem_groupVonNeumannAlgebra {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2}
    (hT : T ∈ groupVonNeumannAlgebra (FreeGroup Bool)) :
    haagMap r T ∈ groupVonNeumannAlgebra (FreeGroup Bool) := by
  have h := finite_sandwich_mem_groupVonNeumannAlgebra
    (G := FreeGroup Bool) (E := EdgeSetF2) ({()} : Finset Unit) (fun _ ↦ 1)
    (fun _ ↦ haagIso r) (fun _ ↦ haagIso r)
    (fun g ↦ by
      simp only [Finset.sum_singleton, one_smul]
      change haagMap r (leftRegularCLM (FreeGroup Bool) g) ∈ _
      rw [haagMap_leftRegularCLM hr0 hr1]
      exact SMulMemClass.smul_mem _ (leftRegularCLM_mem_groupVonNeumannAlgebra g))
    hT
  simpa [haagMap] using h

theorem haagMap_apply_delta_coeff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    (g : FreeGroup Bool) :
    (haagMap r T (groupDelta (1 : FreeGroup Bool))) g =
      ((r ^ wordLen g : ℝ) : ℂ) * (T (groupDelta (1 : FreeGroup Bool))) g := by
  rw [← inner_groupDelta_left, ← inner_groupDelta_left, haagMap_inner_delta hr0 hr1,
    inv_one, mul_one]

theorem norm_haagMap_le (r : ℝ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    ‖haagMap r T‖ ≤ ‖T‖ := by
  have hiso : ‖haagIso r‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
      rw [norm_haagIso_apply, one_mul]
  have hadj : ‖(haagIso r).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hiso
  calc ‖haagMap r T‖
      ≤ ‖(haagIso r).adjoint‖ * ‖(tensorLeftOp EdgeSetF2 T).comp (haagIso r)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖tensorLeftOp EdgeSetF2 T‖ * ‖haagIso r‖) :=
        mul_le_mul hadj (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖T‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_tensorLeftOp_le EdgeSetF2 T) hiso (norm_nonneg _) (norm_nonneg _))
          zero_le_one
    _ = ‖T‖ := by ring

/-- Pointwise $L^2$-continuity of the Haagerup semigroup on $\delta_1$ as $r \to 1^-$. -/
theorem exists_haagMap_delta_one_close
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ r : ℝ, r₀ ≤ r → r ≤ 1 →
      ‖haagMap r T (groupDelta (1 : FreeGroup Bool)) - T (groupDelta (1 : FreeGroup Bool))‖ <
        ε := by
  let v := T (groupDelta (1 : FreeGroup Bool))
  obtain ⟨F, hF⟩ := exists_finset_tail_lt (fun g ↦ sq_nonneg ‖v g‖)
    (lp_summable_norm_sq v) (show 0 < ε ^ 2 / 2 by positivity)
  let M : ℕ := F.sup wordLen
  have hM_le : ∀ g ∈ F, wordLen g ≤ M := fun g hg ↦ Finset.le_sup (f := wordLen) hg
  let η : ℝ := ε / (2 * (‖v‖ + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have htend : Filter.Tendsto (fun r : ℝ ↦ (1 : ℝ) - r ^ M) (nhds (1 : ℝ)) (nhds 0) := by
    have hcont : Continuous (fun r : ℝ ↦ (1 : ℝ) - r ^ M) :=
      continuous_const.sub (continuous_pow M)
    have h1 : Filter.Tendsto (fun r : ℝ ↦ (1 : ℝ) - r ^ M)
        (nhds (1 : ℝ)) (nhds ((1 : ℝ) - (1 : ℝ) ^ M)) :=
      hcont.continuousAt.tendsto
    simpa using h1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend η hη_pos
  let r₀ : ℝ := max 0 (1 - δ / 2)
  have hr₀_nonneg : 0 ≤ r₀ := le_max_left _ _
  have hr₀_lt : r₀ < 1 := max_lt zero_lt_one (by linarith)
  refine ⟨r₀, hr₀_nonneg, hr₀_lt, fun r hr₀ hr1 ↦ ?_⟩
  have hr_nonneg : 0 ≤ r := hr₀_nonneg.trans hr₀
  have hpow_lt : 1 - r ^ M < η := by
    have hdist : dist r 1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr1)]
      have : 1 - δ / 2 ≤ r := (le_max_right _ _).trans hr₀
      linarith
    have h := hδ hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr1))] at h
    exact h
  have hcoeff : ∀ g : FreeGroup Bool,
      (haagMap r T (groupDelta (1 : FreeGroup Bool)) - v) g =
        (((r ^ wordLen g - 1 : ℝ) : ℂ)) * v g := fun g ↦ by
    change haagMap r T (groupDelta (1 : FreeGroup Bool)) g - v g = _
    rw [haagMap_apply_delta_coeff hr_nonneg hr1]
    push_cast; ring
  have hsq_eq :
      ‖haagMap r T (groupDelta (1 : FreeGroup Bool)) - v‖ ^ 2 =
        ∑' g : FreeGroup Bool, (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    refine tsum_congr fun g ↦ ?_
    rw [hcoeff g, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      show (r ^ wordLen g - 1) ^ 2 = (1 - r ^ wordLen g) ^ 2 by ring]
  have hs_diff : Summable (fun g : FreeGroup Bool ↦ (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun g ↦ ?_)
      (lp_summable_norm_sq v)
    have h1 : 0 ≤ 1 - r ^ wordLen g := sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr1)
    have h2 : 1 - r ^ wordLen g ≤ 1 := by linarith [pow_nonneg hr_nonneg (wordLen g)]
    have h3 : (1 - r ^ wordLen g) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (one_mul _)
  have hsplit := tsum_split_finset hs_diff F
  have hfin_le : ∑ g ∈ F, (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2 ≤ ε ^ 2 / 4 := by
    have hterm : ∀ g ∈ F,
        (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2 ≤ η ^ 2 * ‖v g‖ ^ 2 := fun g hg ↦ by
      have hpow_ge : r ^ M ≤ r ^ wordLen g := pow_le_pow_of_le_one hr_nonneg hr1 (hM_le g hg)
      have h0 : 0 ≤ 1 - r ^ wordLen g := sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr1)
      have hle : 1 - r ^ wordLen g ≤ η := by linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) (sq_nonneg _)
    calc ∑ g ∈ F, (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2
        ≤ ∑ g ∈ F, η ^ 2 * ‖v g‖ ^ 2 := Finset.sum_le_sum hterm
      _ = η ^ 2 * ∑ g ∈ F, ‖v g‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ η ^ 2 * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
          rw [lp_norm_sq_eq_tsum]
          exact (lp_summable_norm_sq v).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
      _ ≤ η ^ 2 * (‖v‖ + 1) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
          nlinarith [norm_nonneg v]
      _ = ε ^ 2 / 4 := by
          dsimp [η]
          field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
          ring
  have htail_lt :
      (∑' g : FreeGroup Bool,
        if g ∈ F then 0 else (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2) < ε ^ 2 / 2 := by
    have hs1 : Summable (fun g : FreeGroup Bool ↦
        if g ∈ F then 0 else (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2) := by
      have heq : (fun g : FreeGroup Bool ↦
          if g ∈ F then 0 else (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2) =
          fun g ↦ (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2 -
            (if g ∈ F then (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2 else 0) := by
        funext g; split_ifs <;> ring
      rw [heq]
      exact hs_diff.sub (summable_of_ne_finset_zero (s := F) fun _ hg ↦ by simp [hg])
    have hs2 : Summable (fun g : FreeGroup Bool ↦ if g ∈ F then 0 else ‖v g‖ ^ 2) := by
      have heq : (fun g : FreeGroup Bool ↦ if g ∈ F then 0 else ‖v g‖ ^ 2) =
          fun g ↦ ‖v g‖ ^ 2 - (if g ∈ F then ‖v g‖ ^ 2 else 0) := by
        funext g; split_ifs <;> ring
      rw [heq]
      exact (lp_summable_norm_sq v).sub
        (summable_of_ne_finset_zero (s := F) fun _ hg ↦ by simp [hg])
    have hle :
        (∑' g : FreeGroup Bool,
          if g ∈ F then 0 else (1 - r ^ wordLen g) ^ 2 * ‖v g‖ ^ 2) ≤
        ∑' g : FreeGroup Bool, if g ∈ F then 0 else ‖v g‖ ^ 2 := by
      refine Summable.tsum_le_tsum (fun g ↦ ?_) hs1 hs2
      split_ifs
      · rfl
      · have h1 : 0 ≤ 1 - r ^ wordLen g := sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr1)
        have h2 : 1 - r ^ wordLen g ≤ 1 := by linarith [pow_nonneg hr_nonneg (wordLen g)]
        have h3 : (1 - r ^ wordLen g) ^ 2 ≤ 1 := by nlinarith
        exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (one_mul _)
    have hv_split := tsum_split_finset (lp_summable_norm_sq v) F
    linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hsq_lt : ‖haagMap r T (groupDelta (1 : FreeGroup Bool)) - v‖ ^ 2 < ε ^ 2 := by
    rw [hsq_eq, hsplit]; linarith
  nlinarith [norm_nonneg (haagMap r T (groupDelta (1 : FreeGroup Bool)) - v)]

/-- **Haagerup multiplier bilinear tensor bound for injective $Q \le L(\mathbb{F}_2)$.** -/
theorem injective_haagMap_bilinear_bound
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool)) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ι : Type*} (s : Finset ι)
    (x : ι → groupVonNeumannAlgebra (FreeGroup Bool)) (b : ι → Q) :
    ‖∑ i ∈ s, groupTrace (FreeGroup Bool)
        ⟨haagMap r (x i).1 * (b i).1,
          mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 (x i).2) (hQM (b i).2)⟩‖ ≤
      ‖∑ i ∈ s, tensorLeftOp (FreeGroup Bool) (x i).1 *
          tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ := by
  have hA_mem :
      (haagIso r).adjoint.comp (haagIso r) ∈ groupVonNeumannAlgebra (FreeGroup Bool) := by
    rw [haagIso_adjoint_comp_self]; exact one_mem _
  have hAB_mem : ∀ i ∈ s,
      (haagIso r).adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp
        ((haagIso r).comp (b i).1)) ∈ groupVonNeumannAlgebra (FreeGroup Bool) := fun i _ ↦ by
    have heq : (haagIso r).adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp
        ((haagIso r).comp (b i).1)) = haagMap r (x i).1 * (b i).1 := by
      ext1 ξ; rfl
    rw [heq]
    exact mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 (x i).2) (hQM (b i).2)
  have hbound := injective_bilinear_tensor_bound hQM hQinj s (haagIso r) (haagIso r)
    (fun i ↦ (x i).1) b hAB_mem hA_mem hA_mem
  have htr1 : (groupTrace (FreeGroup Bool) ⟨(haagIso r).adjoint.comp (haagIso r), hA_mem⟩).re =
      1 := by
    have h1 : (⟨(haagIso r).adjoint.comp (haagIso r), hA_mem⟩ :
        groupVonNeumannAlgebra (FreeGroup Bool)) = 1 :=
      Subtype.ext (haagIso_adjoint_comp_self r)
    rw [h1, groupTrace_apply]
    change (⟪groupDelta (1 : FreeGroup Bool), groupDelta (1 : FreeGroup Bool)⟫_ℂ).re = 1
    rw [inner_groupDelta_left, groupDelta_eq_single]
    simp
  have hsum :
      (∑ i ∈ s.attach, groupTrace (FreeGroup Bool)
          ⟨(haagIso r).adjoint.comp ((tensorLeftOp EdgeSetF2 (x i.1).1).comp
            ((haagIso r).comp (b i.1).1)), hAB_mem i.1 i.2⟩) =
        ∑ i ∈ s, groupTrace (FreeGroup Bool)
          ⟨haagMap r (x i).1 * (b i).1,
            mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 (x i).2) (hQM (b i).2)⟩ := by
    rw [← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hsum, htr1, Real.sqrt_one, mul_one, mul_one] at hbound
  exact hbound

end HaagerupSemigroup

end VonNeumannAlgebra
