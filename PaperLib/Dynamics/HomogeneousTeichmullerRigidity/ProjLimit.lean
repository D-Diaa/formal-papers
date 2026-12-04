module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjStationary
public import Mathlib.Probability.Martingale.Convergence

/-!
# Projective Limit Geometry and Word-Sequence Markov Martingales

This module proves the Guivarc'h–Raugi / Bougerol–Lacroix projective martingale convergence
theorem for countable-branch Markov cocycles on a finite-dimensional real inner product space `E`:

1. **Projective limit geometry (`ProjectiveLimitOps`)**: algebraic characterizations of rank-one
   projections in `Proj1 E`, joint continuity of `projActOpt` off `ker L`, contraction under
   powers of a strictly proximal operator, finite spanning word families from strong
   irreducibility, norm decay on the orthogonal complement of the limit line, and equivariance
   under one-step left shifts.
2. **Word-sequence Markov martingales (`WordSeqMarkov`)**: adaptedness, the martingale property
   for projective pushforwards along a stationary projective family `μ` (both scalar and paired
   with an `ℱ 0`-measurable reference direction `P_ref`), the multi-step block-word expectation
   identity, and deterministic `L¹`-to-a.e. diagonal subsequence extraction.
3. **Random Dirac limit and transversality (`ProjMartingaleConvergence`)**: existence of a
   measurable limit direction `P_lim : Ω → Proj1 E` such that `(M_n ω)_* (μ (X_n ω)) → δ_{P_lim ω}`
   and `‖M_n(ω)^* ∘ (id - P_lim ω)‖ / ‖M_n(ω)^*‖ → 0` almost surely, together with almost-sure
   transversality `(P_lim ω).1 ∘L (P_ref ω).1 ≠ 0` against any `ℱ 0`-measurable `P_ref`. -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 1. Projective Limit Geometry and Strictly Proximal Contraction -/

section ProjectiveLimitOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma proj1_adjoint_eq [CompleteSpace E] (P : Proj1 E) : P.1.adjoint = P.1 := by
  rcases P.2 with ⟨u, -, hP⟩
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left, hP, rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm x u, mul_comm]

lemma proj1_eq_of_range_eq {P₁ P₂ : Proj1 E}
    (h : LinearMap.range P₁.1.toLinearMap = LinearMap.range P₂.1.toLinearMap) : P₁ = P₂ := by
  rcases P₁.2 with ⟨u₁, hu₁, hP₁⟩
  rcases P₂.2 with ⟨u₂, hu₂, hP₂⟩
  have hu₁0 : u₁ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂
  have hmem : u₁ ∈ LinearMap.range P₂.1.toLinearMap := by
    rw [← h]
    refine ⟨u₁, ?_⟩
    change P₁.1 u₁ = u₁
    rw [hP₁, rankOne_apply, real_inner_self_eq_norm_sq, hu₁, one_pow, one_smul]
  rcases hmem with ⟨x, hx⟩
  change P₂.1 x = u₁ at hx
  rw [hP₂, rankOne_apply] at hx
  have hc0 : ⟪u₂, x⟫_ℝ ≠ 0 := fun h0 ↦ hu₁0 (by rw [← hx, h0, zero_smul])
  rw [proj1_eq_projOfVec hu₁ hP₁, proj1_eq_projOfVec hu₂ hP₂]
  have h1 : fvProjVec u₁ hu₁0 = fvProjVec (⟪u₂, x⟫_ℝ • u₂) (smul_ne_zero hc0 hu₂0) := by
    apply Subtype.ext; simp [fvProjVec_val, hx]
  rw [h1]
  exact projOfVec_smul hc0 hu₂0

lemma proj1_comp_eq_self_of_range_eq {L : E →L[ℝ] E} {P : Proj1 E}
    (h : LinearMap.range L.toLinearMap = LinearMap.range P.1.toLinearMap) :
    P.1 ∘L L = L := by
  ext x
  have hmem : L x ∈ LinearMap.range P.1.toLinearMap := by
    rw [← h]; exact ⟨x, rfl⟩
  rcases hmem with ⟨y, hy⟩
  change P.1 y = L x at hy
  rw [ContinuousLinearMap.comp_apply, ← hy]
  change (P.1 ∘L P.1) y = P.1 y
  rw [proj1_idem]

lemma continuousAt_projActOpt_pair [CompleteSpace E] {L₀ : E →L[ℝ] E} {Q₀ : Proj1 E}
    (hne : L₀ ∘L Q₀.1 ≠ 0) :
    ContinuousAt (fun p : (E →L[ℝ] E) × Proj1 E ↦ projActOpt p.1 p.2) (L₀, Q₀) := by
  have hpair_comp : Continuous (fun p : (E →L[ℝ] E) × Proj1 E ↦ p.1 ∘L p.2.1 ∘L p.1.adjoint) := by
    have hadj : Continuous (fun L : E →L[ℝ] E ↦ L.adjoint) :=
      ContinuousLinearMap.adjoint.continuous
    have h1 : Continuous (fun p : (E →L[ℝ] E) × Proj1 E ↦ p.2.1 ∘L p.1.adjoint) :=
      (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp₂
        (continuous_subtype_val.comp continuous_snd) (hadj.comp continuous_fst)
    exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp₂ continuous_fst h1
  have hnorm_ne : ‖L₀ ∘L Q₀.1 ∘L L₀.adjoint‖ ≠ 0 := by
    rwa [ne_eq, norm_eq_zero, comp_proj1_comp_adjoint_eq_zero_iff]
  have hca : ContinuousAt (fun p : (E →L[ℝ] E) × Proj1 E ↦
      ‖p.1 ∘L p.2.1 ∘L p.1.adjoint‖⁻¹ • (p.1 ∘L p.2.1 ∘L p.1.adjoint)) (L₀, Q₀) :=
    (hpair_comp.norm.continuousAt.inv₀ hnorm_ne).smul hpair_comp.continuousAt
  have hev : ∀ᶠ p : (E →L[ℝ] E) × Proj1 E in 𝓝 (L₀, Q₀),
      (projActOpt p.1 p.2).1 = ‖p.1 ∘L p.2.1 ∘L p.1.adjoint‖⁻¹ • (p.1 ∘L p.2.1 ∘L p.1.adjoint) := by
    have hopen : IsOpen { p : (E →L[ℝ] E) × Proj1 E | ‖p.1 ∘L p.2.1 ∘L p.1.adjoint‖ ≠ 0 } :=
      isOpen_ne.preimage hpair_comp.norm
    filter_upwards [hopen.mem_nhds hnorm_ne] with p hp
    have hp' : p.1 ∘L p.2.1 ≠ 0 := by
      intro h0
      exact hp (by rw [norm_eq_zero, comp_proj1_comp_adjoint_eq_zero_iff]; exact h0)
    exact projActOpt_val_of_ne_zero hp'
  rw [ContinuousAt, tendsto_subtype_rng, projActOpt_val_of_ne_zero hne]
  exact hca.tendsto.congr' (hev.mono fun _ h ↦ h.symm)

lemma projAct_eq_projActOpt_norm_inv_smul [CompleteSpace E] {M : E →L[ℝ] E}
    (hM : Function.Injective M) [Nontrivial E] (P : Proj1 E) :
    projAct M hM P = projActOpt (‖M‖⁻¹ • M) P := by
  have hM0 : M ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (hM (by simp [h0]))
  have hinv_ne : ‖M‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hM0)
  have hsmul_inj : Function.Injective (‖M‖⁻¹ • M) := fun x y hxy ↦ by
    simp only [smul_apply] at hxy
    exact hM (smul_right_injective E hinv_ne hxy)
  rw [← projAct_smul hinv_ne M hM hsmul_inj]
  exact (congrFun (projActOpt_eq_projAct (‖M‖⁻¹ • M) hsmul_inj) P).symm

lemma pow_injective_clm {B : E →L[ℝ] E} (hB : Function.Injective B) :
    ∀ k : ℕ, Function.Injective (B ^ k)
  | 0 => Function.injective_id
  | k + 1 => fun x y hxy ↦ by
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at hxy
      exact pow_injective_clm hB k (hB hxy)

/-- Powers of a strictly proximal operator contract every projective point outside the repelling
hyperplane `(span {w})ᗮ` to the attracting line `fvProjVec u`. -/
lemma tendsto_projAct_strictlyProximal [CompleteSpace E]
    {B : E →L[ℝ] E} (hB : Function.Injective B) {μ₀ : ℝ} {u w : E}
    (hμ₀ : 0 < μ₀) (hu : ‖u‖ = 1) (hwu : ⟪w, u⟫_ℝ = 1)
    (hBu : B u = μ₀ • u) (hBw : B.adjoint w = μ₀ • w)
    (hBc : ∀ x : E, ⟪w, x⟫_ℝ = 0 → ‖B x‖ ≤ (1 / 2) * μ₀ * ‖x‖)
    {P : Proj1 E} (hP : P ∉ fvProjSub (Submodule.span ℝ {w})ᗮ) :
    Tendsto (fun k : ℕ ↦ projAct (B ^ k) (pow_injective_clm hB k) P) atTop
      (𝓝 (fvProjVec u (fun h ↦ by simp [h] at hu))) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rcases P.2 with ⟨v, hv, hPv⟩
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hPeq : P = fvProjVec v hv0 := proj1_eq_projOfVec hv hPv
  have hinner_ne : ⟪w, v⟫_ℝ ≠ 0 := by
    intro h0
    apply hP
    rw [hPeq, fvProjVec_mem_sub_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h0
  set c : ℝ := ⟪w, v⟫_ℝ
  set v₀ : E := v - c • u
  have hv₀_orth : ⟪w, v₀⟫_ℝ = 0 := by
    simp only [v₀, inner_sub_right, inner_smul_right, hwu, mul_one, c, sub_self]
  have hpow_u : ∀ k : ℕ, (B ^ k) u = μ₀ ^ k • u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hBu, smul_smul, pow_succ', mul_comm]
  have hpow_v₀ : ∀ k : ℕ, ⟪w, (B ^ k) v₀⟫_ℝ = 0 ∧ ‖(B ^ k) v₀‖ ≤ ((1 / 2) * μ₀) ^ k * ‖v₀‖ := by
    intro k
    induction k with
    | zero => simp [hv₀_orth]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have horth : ⟪w, B ((B ^ k) v₀)⟫_ℝ = 0 := by
        rw [← adjoint_inner_left, hBw, inner_smul_left, RCLike.conj_to_real, ih.1, mul_zero]
      refine ⟨horth, ?_⟩
      calc ‖B ((B ^ k) v₀)‖ ≤ (1 / 2) * μ₀ * ‖(B ^ k) v₀‖ := hBc _ ih.1
        _ ≤ (1 / 2) * μ₀ * (((1 / 2) * μ₀) ^ k * ‖v₀‖) :=
            mul_le_mul_of_nonneg_left ih.2 (by positivity)
        _ = ((1 / 2) * μ₀) ^ (k + 1) * ‖v₀‖ := by rw [pow_succ']; ring
  let vec : ℕ → E := fun k ↦ u + (c * μ₀ ^ k)⁻¹ • (B ^ k) v₀
  have hvec_lim : Tendsto vec atTop (𝓝 u) := by
    have hrem : Tendsto (fun k : ℕ ↦ (c * μ₀ ^ k)⁻¹ • (B ^ k) v₀) atTop (𝓝 (0 : E)) := by
      refine squeeze_zero_norm (a := fun k ↦ |c|⁻¹ * ‖v₀‖ * (1 / 2 : ℝ) ^ k) (fun k ↦ ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos (pow_pos hμ₀ k)]
        have h1 := (hpow_v₀ k).2
        calc (|c| * μ₀ ^ k)⁻¹ * ‖(B ^ k) v₀‖
            ≤ (|c| * μ₀ ^ k)⁻¹ * (((1 / 2) * μ₀) ^ k * ‖v₀‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = |c|⁻¹ * ‖v₀‖ * (1 / 2 : ℝ) ^ k := by
              rw [mul_pow, mul_inv]
              have hμk : μ₀ ^ k ≠ 0 := (pow_pos hμ₀ k).ne'
              field_simp [hμk, abs_ne_zero.mpr hinner_ne]
      · have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using hhalf.const_mul (|c|⁻¹ * ‖v₀‖)
    simpa [vec] using tendsto_const_nhds.add hrem
  have hvec_eq : ∀ k : ℕ, (B ^ k) v = (c * μ₀ ^ k) • vec k := by
    intro k
    have hdecomp : v = c • u + v₀ := by simp [v₀]
    have hcμ : c * μ₀ ^ k ≠ 0 := mul_ne_zero hinner_ne (pow_pos hμ₀ k).ne'
    calc (B ^ k) v = (B ^ k) (c • u + v₀) := by rw [← hdecomp]
      _ = c • (B ^ k) u + (B ^ k) v₀ := by rw [map_add, map_smul]
      _ = (c * μ₀ ^ k) • u + (B ^ k) v₀ := by rw [hpow_u k, smul_smul]
      _ = (c * μ₀ ^ k) • vec k := by
          simp only [vec, smul_add, smul_smul, mul_inv_cancel₀ hcμ, one_smul]
  have hproj_cont : ContinuousAt (fun x : E ↦ ‖x‖⁻¹ ^ 2 • rankOne ℝ x x) u := by
    have h1 : ContinuousAt (fun x : E ↦ ‖x‖⁻¹ ^ 2) u :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hu0)).pow 2
    exact h1.smul continuous_rankOne_self.continuousAt
  rw [tendsto_subtype_rng, projOfVec_unit u hu]
  have hlim_op : Tendsto (fun k : ℕ ↦ ‖vec k‖⁻¹ ^ 2 • rankOne ℝ (vec k) (vec k))
      atTop (𝓝 (rankOne ℝ u u)) := by
    have h := hproj_cont.tendsto.comp hvec_lim
    rw [hu, inv_one, one_pow, one_smul] at h
    exact h
  refine hlim_op.congr fun k ↦ ?_
  have hBk_inj : Function.Injective (B ^ k) := pow_injective_clm hB k
  have hcμ : c * μ₀ ^ k ≠ 0 := mul_ne_zero hinner_ne (pow_pos hμ₀ k).ne'
  have hBkv_ne : (B ^ k) v ≠ 0 := fun h0 ↦ hv0 (hBk_inj (h0.trans (map_zero _).symm))
  have hveck_ne : vec k ≠ 0 := fun h0 ↦ hBkv_ne (by rw [hvec_eq k, h0, smul_zero])
  have hact : (projAct (B ^ k) hBk_inj P).1 = (fvProjVec (vec k) hveck_ne).1 := by
    rw [hPeq, projAct_projOfVec (B ^ k) hBk_inj hv0]
    congr 1
    have h1 : fvProjVec ((B ^ k) v) hBkv_ne =
        fvProjVec ((c * μ₀ ^ k) • vec k) (smul_ne_zero hcμ hveck_ne) := by
      apply Subtype.ext; simp [fvProjVec_val, hvec_eq k]
    rw [h1, projOfVec_smul hcμ hveck_ne]
  rw [hact, fvProjVec_val, inv_pow]

/-- Strong irreducibility produces a finite set of words whose images of any nonzero vector `u`
span the entire space `E`. -/
lemma exists_finset_words_span_top [FiniteDimensional ℝ E] {I : Type*}
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    (hIrred : ∀ s : Finset (Submodule ℝ E), (∀ U ∈ s, U ≠ ⊤) →
      (∀ i, ∀ U ∈ s, Submodule.map (G i).toLinearMap U ∈ s) → ∀ U ∈ s, U = ⊥)
    {u : E} (hu : u ≠ 0) :
    ∃ F : Finset (List I), ∀ L : E →L[ℝ] E, L ≠ 0 → ∃ l ∈ F, L (wordOp G l u) ≠ 0 := by
  classical
  let S : Set E := Set.range (fun l : List I ↦ wordOp G l u)
  let W : Submodule ℝ E := Submodule.span ℝ S
  have huW : u ∈ W := Submodule.subset_span ⟨[], by simp⟩
  have hW_ne_bot : W ≠ ⊥ := fun h ↦ hu (by rw [h] at huW; exact huW)
  have hW_inv : ∀ i : I, Submodule.map (G i).toLinearMap W = W := by
    intro i
    have hle : Submodule.map (G i).toLinearMap W ≤ W := by
      rw [Submodule.map_span_le]
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨i :: l, by simp⟩
    have hdom_inj : Function.Injective ((G i).toLinearMap.domRestrict W) := fun x y hxy ↦
      Subtype.ext (hG i hxy)
    have hrange_eq : LinearMap.range ((G i).toLinearMap.domRestrict W) =
        Submodule.map (G i).toLinearMap W := by
      ext x
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists,
        LinearMap.domRestrict_apply, exists_prop]
    have hfin : Module.finrank ℝ (Submodule.map (G i).toLinearMap W) = Module.finrank ℝ W := by
      rw [← hrange_eq]
      exact LinearMap.finrank_range_of_inj hdom_inj
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  have hW_top : W = ⊤ := by
    by_contra hne
    have hbot := hIrred {W} (fun U hU ↦ by rw [Finset.mem_singleton.mp hU]; exact hne)
      (fun i U hU ↦ by rw [Finset.mem_singleton.mp hU, hW_inv i]; exact Finset.mem_singleton_self W)
      W (Finset.mem_singleton_self W)
    exact hW_ne_bot hbot
  let b := Module.finBasis ℝ E
  have hmem_span : ∀ k : Fin (Module.finrank ℝ E), b k ∈ Submodule.span ℝ S := by
    intro k; rw [show Submodule.span ℝ S = ⊤ from hW_top]; trivial
  have hfin_k : ∀ k : Fin (Module.finrank ℝ E),
      ∃ Fk : Finset (List I),
        b k ∈ Submodule.span ℝ ((fun l : List I ↦ wordOp G l u) '' (Fk : Set (List I))) := by
    intro k
    obtain ⟨T, hTS, hbk⟩ := Submodule.mem_span_finite_of_mem_span (hmem_span k)
    choose word hword using fun x : T ↦ hTS x.2
    refine ⟨Finset.univ.image word, Submodule.span_mono ?_ hbk⟩
    intro x hx
    exact ⟨word ⟨x, hx⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem word (Finset.mem_univ _)),
      hword ⟨x, hx⟩⟩
  choose Fk hFk using hfin_k
  refine ⟨Finset.univ.biUnion Fk, fun L hL ↦ ?_⟩
  by_contra hall
  push Not at hall
  apply hL
  have hker : ∀ k : Fin (Module.finrank ℝ E), L (b k) = 0 := by
    intro k
    have hsub : Submodule.span ℝ ((fun l : List I ↦ wordOp G l u) '' (Fk k : Set (List I))) ≤
        LinearMap.ker L.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact hall l (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hl⟩)
    exact hsub (hFk k)
  ext x
  rw [← b.sum_repr x, map_sum]
  simp [hker]

/-- If every cluster point `L'` of `‖M n‖⁻¹ • M n` has range equal to `range P`, then
`(id - P) ∘ (‖M n‖⁻¹ • M n) → 0`, its adjoint `M_n^* ∘ (id - P)` has vanishing relative norm,
and `‖M_n^* v‖ / ‖M_n^*‖ → ‖P v‖` for every `v : E`. -/
lemma tendsto_sub_proj1_of_cluster_range_eq [FiniteDimensional ℝ E]
    {M : ℕ → E →L[ℝ] E} (hM_ne : ∀ n, M n ≠ 0) {P : Proj1 E}
    (hcluster : ∀ (φ : ℕ → ℕ) (L' : E →L[ℝ] E), StrictMono φ →
      Tendsto (fun k ↦ ‖M (φ k)‖⁻¹ • M (φ k)) atTop (𝓝 L') →
      LinearMap.range L'.toLinearMap = LinearMap.range P.1.toLinearMap) :
    Tendsto (fun n ↦ ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M n‖⁻¹ • M n)‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ /
      ‖(M n).adjoint‖) atTop (𝓝 0) ∧
    (∀ v : E, Tendsto (fun n ↦ ‖(M n).adjoint v‖ / ‖(M n).adjoint‖) atTop (𝓝 ‖P.1 v‖)) := by
  have h1 : Tendsto (fun n ↦ ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M n‖⁻¹ • M n)‖)
      atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hex : ∀ k : ℕ, ∃ n ≥ k,
        ε ≤ ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M n‖⁻¹ • M n)‖ := by
      intro k
      obtain ⟨n, hnk, hn⟩ := hfreq k
      refine ⟨n, hnk, ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
    let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
    have hφ_ge : ∀ k : ℕ, ε ≤ ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M (φ k)‖⁻¹ • M (φ k))‖ := by
      intro k
      cases k with
      | zero => exact (hex 0).choose_spec.2
      | succ k => exact (hex (φ k + 1)).choose_spec.2
    have hsphere : ∀ k, ‖M (φ k)‖⁻¹ • M (φ k) ∈ Metric.sphere (0 : E →L[ℝ] E) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hM_ne (φ k)))]
    obtain ⟨L', -, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_sphere (0 : E →L[ℝ] E) 1).tendsto_subseq hsphere
    have hrange := hcluster (φ ∘ ψ) L' (hφ_mono.comp hψ_mono) hψ_lim
    have hPL' : P.1 ∘L L' = L' := proj1_comp_eq_self_of_range_eq hrange
    have hzero : (ContinuousLinearMap.id ℝ E - P.1) ∘L L' = 0 := by
      rw [sub_comp, ContinuousLinearMap.id_comp, hPL', sub_self]
    have hcont : Continuous (fun L : E →L[ℝ] E ↦ ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L L‖) :=
      ((compL ℝ E E E (ContinuousLinearMap.id ℝ E - P.1)).continuous).norm
    have hlim0 : Tendsto (fun k ↦ ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L
        (‖M (φ (ψ k))‖⁻¹ • M (φ (ψ k)))‖) atTop (𝓝 0) := by
      have h := hcont.continuousAt.tendsto.comp hψ_lim
      rw [hzero, norm_zero] at h
      exact h
    have hle : ε ≤ 0 := ge_of_tendsto' hlim0 fun k ↦ hφ_ge (ψ k)
    linarith
  have hadj_eq : ∀ n : ℕ,
      ‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ / ‖(M n).adjoint‖ =
      ‖(ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M n‖⁻¹ • M n)‖ := by
    intro n
    have hMn_pos : 0 < ‖M n‖ := norm_pos_iff.mpr (hM_ne n)
    have hnorm_adj : ‖(M n).adjoint‖ = ‖M n‖ := ContinuousLinearMap.adjoint.norm_map (M n)
    have hsub_adj : (ContinuousLinearMap.id ℝ E - P.1).adjoint =
        ContinuousLinearMap.id ℝ E - P.1 := by
      rw [map_sub, adjoint_id, proj1_adjoint_eq]
    have hcomp_adj : ((ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M n‖⁻¹ • M n)).adjoint =
        ‖M n‖⁻¹ • ((M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)) := by
      rw [adjoint_comp, hsub_adj, map_smul, smul_comp]
    rw [← ContinuousLinearMap.adjoint.norm_map
        ((ContinuousLinearMap.id ℝ E - P.1) ∘L (‖M n‖⁻¹ • M n)),
      hcomp_adj, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMn_pos),
      hnorm_adj, div_eq_inv_mul]
  have h2 : Tendsto (fun n ↦ ‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ /
      ‖(M n).adjoint‖) atTop (𝓝 0) :=
    h1.congr fun n ↦ (hadj_eq n).symm
  refine ⟨h1, h2, fun v ↦ ?_⟩
  rcases P.2 with ⟨w, hw, hPw⟩
  have hnorm_P : ∀ n : ℕ, ‖(M n).adjoint ∘L P.1‖ = ‖(M n).adjoint w‖ := fun n ↦ by
    rw [hPw, comp_rankOne, norm_rankOne, hw, mul_one]
  have hnorm_w_lim : Tendsto (fun n ↦ ‖(M n).adjoint w‖ / ‖(M n).adjoint‖) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h2 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hMn_pos : 0 < ‖(M n).adjoint‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_pos_iff.mpr (hM_ne n)
    have hsmall : ‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ / ‖(M n).adjoint‖ < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hsplit : (M n).adjoint - (M n).adjoint ∘L P.1 =
        (M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1) := by
      rw [comp_sub, ContinuousLinearMap.comp_id]
    rw [Real.dist_eq, ← hnorm_P n]
    have habs : |‖(M n).adjoint ∘L P.1‖ / ‖(M n).adjoint‖ - 1| =
        |‖(M n).adjoint ∘L P.1‖ - ‖(M n).adjoint‖| / ‖(M n).adjoint‖ := by
      calc |‖(M n).adjoint ∘L P.1‖ / ‖(M n).adjoint‖ - 1|
          = |(‖(M n).adjoint ∘L P.1‖ - ‖(M n).adjoint‖) / ‖(M n).adjoint‖| := by
            rw [sub_div, div_self hMn_pos.ne']
        _ = |‖(M n).adjoint ∘L P.1‖ - ‖(M n).adjoint‖| / ‖(M n).adjoint‖ := by
            rw [abs_div, abs_of_pos hMn_pos]
    rw [habs]
    calc |‖(M n).adjoint ∘L P.1‖ - ‖(M n).adjoint‖| / ‖(M n).adjoint‖
        ≤ ‖(M n).adjoint - (M n).adjoint ∘L P.1‖ / ‖(M n).adjoint‖ := by
          rw [abs_sub_comm]
          exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hMn_pos.le
      _ = ‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ / ‖(M n).adjoint‖ := by
          rw [hsplit]
      _ < ε := hsmall
  have hPv_norm : ‖P.1 v‖ = |⟪w, v⟫_ℝ| := by
    rw [hPw, rankOne_apply, norm_smul, Real.norm_eq_abs, hw, mul_one]
  have hmain : Tendsto (fun n ↦ ‖(M n).adjoint (P.1 v)‖ / ‖(M n).adjoint‖) atTop (𝓝 ‖P.1 v‖) := by
    have heq : ∀ n, ‖(M n).adjoint (P.1 v)‖ / ‖(M n).adjoint‖ =
        |⟪w, v⟫_ℝ| * (‖(M n).adjoint w‖ / ‖(M n).adjoint‖) := fun n ↦ by
      rw [hPw, rankOne_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    simp_rw [heq, hPv_norm]
    simpa using hnorm_w_lim.const_mul |⟪w, v⟫_ℝ|
  have hrem : Tendsto (fun n ↦ ‖(M n).adjoint v‖ / ‖(M n).adjoint‖ -
      ‖(M n).adjoint (P.1 v)‖ / ‖(M n).adjoint‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun n ↦ (‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ / ‖(M n).adjoint‖) * ‖v‖)
      (fun n ↦ ?_) (by simpa using h2.mul_const ‖v‖)
    have hMn_pos : 0 < ‖(M n).adjoint‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_pos_iff.mpr (hM_ne n)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hMn_pos]
    have hsub : (M n).adjoint v - (M n).adjoint (P.1 v) =
        ((M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)) v := by
      simp [ContinuousLinearMap.comp_apply]
    calc |‖(M n).adjoint v‖ - ‖(M n).adjoint (P.1 v)‖| / ‖(M n).adjoint‖
        ≤ ‖(M n).adjoint v - (M n).adjoint (P.1 v)‖ / ‖(M n).adjoint‖ :=
          div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hMn_pos.le
      _ = ‖((M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)) v‖ / ‖(M n).adjoint‖ := by
          rw [hsub]
      _ ≤ (‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ * ‖v‖) / ‖(M n).adjoint‖ :=
          div_le_div_of_nonneg_right (le_opNorm _ v) hMn_pos.le
      _ = (‖(M n).adjoint ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ / ‖(M n).adjoint‖) * ‖v‖ := by
          ring
  simpa using hrem.add hmain

/-- Algebraic equivariance of rank-one projective limits under a one-step left shift
`M (n + 1) = g ∘L N n`. -/
lemma projLim_eq_projAct_of_left_shift [FiniteDimensional ℝ E]
    {g : E →L[ℝ] E} (hg : Function.Injective g)
    {M N : ℕ → E →L[ℝ] E} (hN_ne : ∀ n, N n ≠ 0) (hshift : ∀ n, M (n + 1) = g ∘L N n)
    {P_M P_N : Proj1 E}
    (hM_cl : ∀ (φ : ℕ → ℕ) (L' : E →L[ℝ] E), StrictMono φ →
      Tendsto (fun k ↦ ‖M (φ k)‖⁻¹ • M (φ k)) atTop (𝓝 L') →
      LinearMap.range L'.toLinearMap = LinearMap.range P_M.1.toLinearMap)
    (hN_cl : ∀ (φ : ℕ → ℕ) (L' : E →L[ℝ] E), StrictMono φ →
      Tendsto (fun k ↦ ‖N (φ k)‖⁻¹ • N (φ k)) atTop (𝓝 L') →
      LinearMap.range L'.toLinearMap = LinearMap.range P_N.1.toLinearMap) :
    P_M = projAct g hg P_N := by
  have hsphere : ∀ n, ‖N n‖⁻¹ • N n ∈ Metric.sphere (0 : E →L[ℝ] E) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hN_ne n))]
  obtain ⟨L₁, hL₁_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E →L[ℝ] E) 1).tendsto_subseq hsphere
  have hL₁_norm : ‖L₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hL₁_mem
  have hL₁_ne : L₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hL₁_norm; exact zero_ne_one hL₁_norm
  have hgL₁_ne : g ∘L L₁ ≠ 0 := by
    intro h0
    apply hL₁_ne
    ext x
    have hx : g (L₁ x) = 0 := congrArg (fun T : E →L[ℝ] E ↦ T x) h0
    exact hg (hx.trans (map_zero g).symm)
  have hrange₁ := hN_cl φ L₁ hφ_mono hφ_lim
  have hg_lim : Tendsto (fun k ↦ g ∘L (‖N (φ k)‖⁻¹ • N (φ k))) atTop (𝓝 (g ∘L L₁)) :=
    (compL ℝ E E E g).continuous.continuousAt.tendsto.comp hφ_lim
  have hnorm_lim : Tendsto (fun k ↦ ‖g ∘L (‖N (φ k)‖⁻¹ • N (φ k))‖⁻¹ •
      (g ∘L (‖N (φ k)‖⁻¹ • N (φ k)))) atTop (𝓝 (‖g ∘L L₁‖⁻¹ • (g ∘L L₁))) :=
    (hg_lim.norm.inv₀ (norm_ne_zero_iff.mpr hgL₁_ne)).smul hg_lim
  have hnorm_eq : ∀ k, ‖g ∘L (‖N (φ k)‖⁻¹ • N (φ k))‖⁻¹ • (g ∘L (‖N (φ k)‖⁻¹ • N (φ k))) =
      ‖M (φ k + 1)‖⁻¹ • M (φ k + 1) := fun k ↦ by
    rw [hshift (φ k), comp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hN_ne (φ k)))), mul_inv, inv_inv, smul_smul]
    congr 1
    have hNk : ‖N (φ k)‖ ≠ 0 := norm_ne_zero_iff.mpr (hN_ne (φ k))
    field_simp [hNk]
  simp_rw [hnorm_eq] at hnorm_lim
  have hφ1_mono : StrictMono (fun k ↦ φ k + 1) := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
  have hrange₂ := hM_cl (fun k ↦ φ k + 1) (‖g ∘L L₁‖⁻¹ • (g ∘L L₁)) hφ1_mono hnorm_lim
  have hrange_smul : LinearMap.range (‖g ∘L L₁‖⁻¹ • (g ∘L L₁)).toLinearMap =
      LinearMap.range (g ∘L L₁).toLinearMap := by
    have hc : ‖g ∘L L₁‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hgL₁_ne)
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨‖g ∘L L₁‖⁻¹ • x, by simp [map_smul]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨‖g ∘L L₁‖ • x, by
        change ‖g ∘L L₁‖⁻¹ • (g ∘L L₁) (‖g ∘L L₁‖ • x) = (g ∘L L₁) x
        rw [map_smul, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgL₁_ne), one_smul]⟩
  have hrange_act : LinearMap.range (projAct g hg P_N).1.toLinearMap =
      Submodule.map g.toLinearMap (LinearMap.range P_N.1.toLinearMap) := by
    rcases P_N.2 with ⟨u, hu, hPu⟩
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hgu0 : g u ≠ 0 := fun h ↦ hu0 (hg (h.trans (map_zero g).symm))
    have hPN_eq : P_N = fvProjVec u hu0 := proj1_eq_projOfVec hu hPu
    have hrange_u : LinearMap.range P_N.1.toLinearMap = Submodule.span ℝ {u} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change P_N.1 x ∈ Submodule.span ℝ {u}
        rw [hPu, rankOne_apply]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨u, by change P_N.1 u = u; rw [hPu, rankOne_apply, real_inner_self_eq_norm_sq, hu,
          one_pow, one_smul]⟩
    have hrange_gu : LinearMap.range (projAct g hg P_N).1.toLinearMap = Submodule.span ℝ {g u} := by
      rw [hPN_eq, projAct_projOfVec g hg hu0]
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change (fvProjVec (g u) hgu0).1 x ∈ Submodule.span ℝ {g u}
        rw [fvProjVec_val, smul_apply, rankOne_apply]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨g u, ?_⟩
        change (fvProjVec (g u) hgu0).1 (g u) = g u
        rw [fvProjVec_val, smul_apply, rankOne_apply, real_inner_self_eq_norm_sq, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgu0)), one_smul]
    rw [hrange_gu, hrange_u, Submodule.map_span, Set.image_singleton]
    rfl
  refine proj1_eq_of_range_eq ?_
  rw [← hrange₂, hrange_smul, hrange_act, ← hrange₁]
  exact LinearMap.range_comp L₁.toLinearMap g.toLinearMap

end ProjectiveLimitOps

/-! ### 2. Word-Sequence Markov Processes and Projective Martingales -/

section WordSeqMarkov

variable {Ω X I E : Type*}

/-- Prefix word `[η 0 ω, ..., η (n - 1) ω]` of length `n`. -/
def prefixWord (η : ℕ → Ω → I) : ℕ → Ω → List I
  | 0, _ => []
  | n + 1, ω => prefixWord η n ω ++ [η n ω]

@[simp] lemma prefixWord_zero (η : ℕ → Ω → I) (ω : Ω) : prefixWord η 0 ω = [] := rfl

@[simp] lemma prefixWord_succ (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    prefixWord η (n + 1) ω = prefixWord η n ω ++ [η n ω] := rfl

/-- Block word `[η n ω, ..., η (n + m - 1) ω]` of length `m` starting at time `n`. -/
def blockWord (η : ℕ → Ω → I) (n : ℕ) : ℕ → Ω → List I
  | 0, _ => []
  | m + 1, ω => blockWord η n m ω ++ [η (n + m) ω]

@[simp] lemma blockWord_zero (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) : blockWord η n 0 ω = [] := rfl

@[simp] lemma blockWord_succ (η : ℕ → Ω → I) (n m : ℕ) (ω : Ω) :
    blockWord η n (m + 1) ω = blockWord η n m ω ++ [η (n + m) ω] := rfl

lemma prefixWord_add (η : ℕ → Ω → I) (n m : ℕ) (ω : Ω) :
    prefixWord η (n + m) ω = prefixWord η n ω ++ blockWord η n m ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, prefixWord_succ, ih, blockWord_succ, List.append_assoc]

/-- Base state sequence `X_n(ω) = wordMap T (prefixWord η n ω) (X₀ ω)`. -/
def stateSeq (T : I → X → X) (X₀ : Ω → X) (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) : X :=
  wordMap T (prefixWord η n ω) (X₀ ω)

@[simp] lemma stateSeq_zero (T : I → X → X) (X₀ : Ω → X) (η : ℕ → Ω → I) (ω : Ω) :
    stateSeq T X₀ η 0 ω = X₀ ω := rfl

lemma stateSeq_succ (T : I → X → X) (X₀ : Ω → X) (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    stateSeq T X₀ η (n + 1) ω = T (η n ω) (stateSeq T X₀ η n ω) := by
  simp [stateSeq, wordMap_append]

lemma stateSeq_add (T : I → X → X) (X₀ : Ω → X) (η : ℕ → Ω → I) (n m : ℕ) (ω : Ω) :
    stateSeq T X₀ η (n + m) ω = wordMap T (blockWord η n m ω) (stateSeq T X₀ η n ω) := by
  simp [stateSeq, prefixWord_add, wordMap_append]

/-- Cocycle product `M_n(ω) = wordOp G (prefixWord η n ω) = G(η 0 ω) ∘ ... ∘ G(η (n - 1) ω)`. -/
def cocycleOp [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : I → E →L[ℝ] E) (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) : E →L[ℝ] E :=
  wordOp G (prefixWord η n ω)

lemma cocycleOp_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : I → E →L[ℝ] E) (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    cocycleOp G η n ω = wordOp G (prefixWord η n ω) := rfl

@[simp] lemma cocycleOp_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : I → E →L[ℝ] E) (η : ℕ → Ω → I) (ω : Ω) :
    cocycleOp G η 0 ω = ContinuousLinearMap.id ℝ E := rfl

lemma cocycleOp_succ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : I → E →L[ℝ] E) (η : ℕ → Ω → I) (n : ℕ) (ω : Ω) :
    cocycleOp G η (n + 1) ω = cocycleOp G η n ω ∘L G (η n ω) := by
  simp [cocycleOp, wordOp_append]

lemma cocycleOp_add [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : I → E →L[ℝ] E) (η : ℕ → Ω → I) (n m : ℕ) (ω : Ω) :
    cocycleOp G η (n + m) ω = cocycleOp G η n ω ∘L wordOp G (blockWord η n m ω) := by
  simp [cocycleOp, prefixWord_add, wordOp_append]

lemma projAct_congr [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M₁ M₂ : E →L[ℝ] E} (h : M₁ = M₂) (h₁ : Function.Injective M₁) (h₂ : Function.Injective M₂)
    (P : Proj1 E) : projAct M₁ h₁ P = projAct M₂ h₂ P := by
  subst h; rfl

/-- Scalar projective martingale process
`Z_n(f)(ω) = ∫ P, f (projAct (M_n ω) P) ∂(μ (X_n ω))`. -/
noncomputable def projMartEval [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (f : Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ P, f (projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)
    ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E))

lemma projMartEval_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (f : Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω) :
    projMartEval T G hG μ X₀ η f n ω =
      ∫ P, f (projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)
        ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) := rfl

/-- Paired projective martingale process
`Z_n(F, P_ref)(ω) = ∫ P, F (P_ref ω, projAct (M_n ω) P) ∂(μ (X_n ω))`. -/
noncomputable def projMartEvalPair [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (P_ref : Ω → Proj1 E) (F : Proj1 E × Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ P, F (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)
    ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E))

lemma projMartEvalPair_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (P_ref : Ω → Proj1 E) (F : Proj1 E × Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω) :
    projMartEvalPair T G hG μ X₀ η P_ref F n ω =
      ∫ P, F (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)
        ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) := rfl

/-- Shifted projective evaluation along a fixed future word `v : List I` from time `n`:
`ω ↦ ∫ P, f (projAct (M_n ω ∘L wordOp G v) P) ∂(μ (wordMap T v (X_n ω)))`. -/
noncomputable def projMartEvalShift [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (v : List I) (f : Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ P, f (projAct (cocycleOp G η n ω ∘L wordOp G v)
      ((wordOp_injective hG _).comp (wordOp_injective hG v)) P)
    ∂(μ (wordMap T v (stateSeq T X₀ η n ω)) : Measure (Proj1 E))

lemma projMartEvalShift_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (v : List I) (f : Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω) :
    projMartEvalShift T G hG μ X₀ η v f n ω =
      ∫ P, f (projAct (cocycleOp G η n ω ∘L wordOp G v)
          ((wordOp_injective hG _).comp (wordOp_injective hG v)) P)
        ∂(μ (wordMap T v (stateSeq T X₀ η n ω)) : Measure (Proj1 E)) := rfl

lemma projMartEvalShift_eq_add [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : I → X → X) (G : I → E →L[ℝ] E) (hG : ∀ i, Function.Injective (G i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (X₀ : Ω → X) (η : ℕ → Ω → I)
    (v : List I) (f : Proj1 E →ᵇ ℝ) (n : ℕ) {ω : Ω}
    (hblock : blockWord η n v.length ω = v) :
    projMartEvalShift T G hG μ X₀ η v f n ω = projMartEval T G hG μ X₀ η f (n + v.length) ω := by
  rw [projMartEvalShift_def, projMartEval_def, stateSeq_add, hblock]
  congr 1
  ext P
  congr 1
  exact projAct_congr (by rw [cocycleOp_add, hblock]) _ _ P

private lemma append_singleton_eq_iff {α : Type*} {l₁ l₂ : List α} {a b : α} :
    l₁ ++ [a] = l₂ ++ [b] ↔ l₁ = l₂ ∧ a = b := by
  constructor
  · intro h
    have hr := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons.injEq] at hr
    exact ⟨List.reverse_injective hr.2, hr.1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma measurableSet_prefixWord_eq {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i }) :
    ∀ (n : ℕ) (l : List I), MeasurableSet[ℱ n] { ω | prefixWord η n ω = l } := by
  intro n
  induction n with
  | zero =>
    intro l
    by_cases hl : l = []
    · subst hl; simp [MeasurableSet.univ]
    · have : { ω : Ω | prefixWord η 0 ω = l } = ∅ := by ext ω; simp [Ne.symm hl]
      rw [this]; exact @MeasurableSet.empty Ω (ℱ 0)
  | succ n ih =>
    intro l
    cases hrev : l.reverse with
    | nil =>
      have hl : l = [] := List.reverse_eq_nil_iff.mp hrev
      have he : { ω : Ω | prefixWord η (n + 1) ω = l } = ∅ := by
        ext ω; simp [hl]
      rw [he]; exact @MeasurableSet.empty Ω (ℱ (n + 1))
    | cons a revRest =>
      have hl : l = revRest.reverse ++ [a] := by
        have := congrArg List.reverse hrev
        simpa using this
      have heq : { ω : Ω | prefixWord η (n + 1) ω = l } =
          { ω | prefixWord η n ω = revRest.reverse } ∩ { ω | η n ω = a } := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, prefixWord_succ, hl]
        exact append_singleton_eq_iff
      rw [heq]
      exact (ℱ.mono (Nat.le_succ n) _ (ih revRest.reverse)).inter (hη n a)

lemma measurableSet_blockWord_eq {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (n : ℕ) :
    ∀ (m : ℕ) (v : List I), MeasurableSet[ℱ (n + m)] { ω | blockWord η n m ω = v } := by
  intro m
  induction m with
  | zero =>
    intro v
    by_cases hv : v = []
    · subst hv; simp [MeasurableSet.univ]
    · have : { ω : Ω | blockWord η n 0 ω = v } = ∅ := by ext ω; simp [Ne.symm hv]
      rw [this]; exact @MeasurableSet.empty Ω (ℱ (n + 0))
  | succ m ih =>
    intro v
    cases hrev : v.reverse with
    | nil =>
      have hv : v = [] := List.reverse_eq_nil_iff.mp hrev
      have he : { ω : Ω | blockWord η n (m + 1) ω = v } = ∅ := by
        ext ω; simp [hv]
      rw [he]; exact @MeasurableSet.empty Ω (ℱ (n + (m + 1)))
    | cons a revRest =>
      have hv : v = revRest.reverse ++ [a] := by
        have := congrArg List.reverse hrev
        simpa using this
      have heq : { ω : Ω | blockWord η n (m + 1) ω = v } =
          { ω | blockWord η n m ω = revRest.reverse } ∩ { ω | η (n + m) ω = a } := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, blockWord_succ, hv]
        exact append_singleton_eq_iff
      rw [heq]
      exact (ℱ.mono (Nat.le_succ (n + m)) _ (ih revRest.reverse)).inter (hη (n + m) a)

private lemma measurable_of_countable_partition {mΩ : MeasurableSpace Ω}
    {α β : Type*} [Countable α] [MeasurableSpace β]
    {p : Ω → α} (hp : ∀ a, MeasurableSet[mΩ] { ω | p ω = a })
    {f : Ω → β} {g : α → Ω → β} (hg : ∀ a, Measurable[mΩ] (g a))
    (hfg : ∀ ω, f ω = g (p ω) ω) :
    Measurable[mΩ] f := by
  intro S hS
  have hsplit : f ⁻¹' S = ⋃ a : α, { ω | p ω = a } ∩ (g a ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω; exact ⟨p ω, rfl, by rwa [← hfg ω]⟩
    · rintro ⟨a, ha, hga⟩; rwa [hfg ω, ha]
  rw [hsplit]
  exact MeasurableSet.iUnion fun a ↦ (hp a).inter (hg a hS)

private lemma measurable_stateSeq [Countable I] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (n : ℕ) :
    Measurable[ℱ n] (stateSeq T X₀ η n) := by
  have hword_cont : ∀ l : List I, Continuous (wordMap T l) := by
    intro l
    induction l with
    | nil => exact continuous_id
    | cons i rest ih => exact ih.comp (hT i)
  exact measurable_of_countable_partition (p := prefixWord η n)
    (measurableSet_prefixWord_eq hη n)
    (g := fun l ω ↦ wordMap T l (X₀ ω))
    (fun l ↦ (hword_cont l).measurable.comp (hX₀.mono (ℱ.mono (Nat.zero_le n)) le_rfl))
    (fun _ ↦ rfl)

private lemma continuous_integral_projFamily [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    (f : Proj1 E →ᵇ ℝ) :
    Continuous (fun x : X ↦ ∫ P, f P ∂(μ x : Measure (Proj1 E))) := by
  by_cases hpos : 0 ≤ L
  · rw [Metric.continuous_iff]
    intro x₀ ε hε
    have htv : ∀ x₁ x₂ : X,
        |∫ P, f P ∂(μ x₁ : Measure (Proj1 E)) - ∫ P, f P ∂(μ x₂ : Measure (Proj1 E))| ≤
          (2 * ‖f‖ + 1) * (L + 1) * dist x₁ x₂ := by
      intro x₁ x₂
      have hle : |∫ P, f P ∂(μ x₁ : Measure (Proj1 E)) - ∫ P, f P ∂(μ x₂ : Measure (Proj1 E))| ≤
          2 * ‖f‖ * L * dist x₁ x₂ := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        by_cases hf0 : ‖f‖ = 0
        · have hf_eq : ∀ P, f P = 0 := fun P ↦ by
            have := f.norm_coe_le_norm P; rw [hf0, Real.norm_eq_abs] at this
            exact abs_nonpos_iff.mp this
          simp [hf_eq, hf0]; linarith
        · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
          obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖f‖ / δ)
          have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
          have hN_nat : 0 < N := Nat.cast_pos.mp hN_pos
          let step : ℝ := 2 * ‖f‖ / (N : ℝ)
          have hstep_pos : 0 < step := by positivity
          let A : Fin N → Set (Proj1 E) := fun k ↦
            { P : Proj1 E | -‖f‖ + (k : ℝ) * step ≤ f P }
          have hA_meas : ∀ k : Fin N, MeasurableSet (A k) := fun k ↦
            measurableSet_le measurable_const f.continuous.measurable
          let g : Proj1 E → ℝ :=
            fun P ↦ -‖f‖ + step * ∑ k : Fin N, (A k).indicator (fun _ ↦ (1 : ℝ)) P
          have hg_approx : ∀ P : Proj1 E, |f P - g P| ≤ step := by
            intro P
            have hfP : -‖f‖ ≤ f P ∧ f P ≤ ‖f‖ := by
              have h := f.norm_coe_le_norm P; rw [Real.norm_eq_abs, abs_le] at h; exact h
            have hdiv_nn : 0 ≤ (f P + ‖f‖) / step := div_nonneg (by linarith [hfP.1]) hstep_pos.le
            let m : ℕ := min N (Nat.floor ((f P + ‖f‖) / step) + 1)
            have hsum_eq : ∑ k : Fin N, (A k).indicator (fun _ ↦ (1 : ℝ)) P = (m : ℝ) := by
              have hcount : ∀ k : Fin N, P ∈ A k ↔ (k : ℕ) < m := fun k ↦ by
                simp only [A, Set.mem_ofPred_eq, m, lt_min_iff]
                constructor
                · intro hk
                  refine ⟨k.2, Nat.lt_succ_of_le ?_⟩
                  rw [Nat.le_floor_iff hdiv_nn]
                  rw [le_div_iff₀ hstep_pos]
                  linarith
                · rintro ⟨_, hk⟩
                  have hle_fl : (k : ℕ) ≤ Nat.floor ((f P + ‖f‖) / step) := Nat.lt_succ_iff.mp hk
                  have hle_r : (k : ℝ) ≤ (f P + ‖f‖) / step :=
                    (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hdiv_nn)
                  rw [le_div_iff₀ hstep_pos] at hle_r
                  linarith
              have hsum_ind : ∑ k : Fin N, (A k).indicator (fun _ ↦ (1 : ℝ)) P =
                  ((Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).card : ℝ) := by
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                by_cases hk : P ∈ A k
                · simp [Set.indicator_of_mem hk, (hcount k).mp hk]
                · simp [Set.indicator_of_notMem hk, mt (hcount k).mpr hk]
              rw [hsum_ind]
              congr 1
              have hcard : (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).card = m := by
                have hm_le : m ≤ N := Nat.min_le_left _ _
                have hbi : (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m) =
                    (Finset.range m).attach.map
                      ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hm_le⟩,
                       fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩ := by
                  ext k
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Finset.mem_attach, Subtype.exists, Finset.mem_range]
                  constructor
                  · intro hk; exact ⟨k.1, hk, by ext; rfl⟩
                  · rintro ⟨j, hj, rfl⟩; exact hj
                rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
              exact hcard
            rw [show g P = -‖f‖ + step * (m : ℝ) by simp [g, hsum_eq]]
            rw [abs_le]
            by_cases hfl : Nat.floor ((f P + ‖f‖) / step) + 1 ≤ N
            · have hm_eq : m = Nat.floor ((f P + ‖f‖) / step) + 1 := min_eq_right hfl
              rw [hm_eq, Nat.cast_add, Nat.cast_one]
              have hlo : (Nat.floor ((f P + ‖f‖) / step) : ℝ) ≤ (f P + ‖f‖) / step :=
                Nat.floor_le hdiv_nn
              have hhi : (f P + ‖f‖) / step < (Nat.floor ((f P + ‖f‖) / step) : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              rw [le_div_iff₀ hstep_pos] at hlo
              rw [div_lt_iff₀ hstep_pos] at hhi
              constructor <;> nlinarith
            · push Not at hfl
              have hm_eq : m = N := min_eq_left hfl.le
              rw [hm_eq]
              have hNstep : step * (N : ℝ) = 2 * ‖f‖ := div_mul_cancel₀ _ hN_pos.ne'
              have hfl_ge : (N : ℝ) ≤ (f P + ‖f‖) / step := by
                have h1 : N ≤ Nat.floor ((f P + ‖f‖) / step) := Nat.lt_succ_iff.mp hfl
                exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hdiv_nn)
              rw [le_div_iff₀ hstep_pos] at hfl_ge
              constructor <;> nlinarith
          have hsum_int_set : ∀ (x : X) (s : Finset (Fin N)), Integrable
              (fun P ↦ ∑ k ∈ s, (A k).indicator (fun _ ↦ (1 : ℝ)) P)
              (μ x : Measure (Proj1 E)) := fun x s ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons k s _ ih =>
              simp only [Finset.sum_cons]
              exact ((integrable_const _).indicator (hA_meas k)).add ih
          have hg_int : ∀ x : X, Integrable g (μ x : Measure (Proj1 E)) := fun x ↦
            (integrable_const _).add ((hsum_int_set x Finset.univ).const_mul step)
          have hg_val : ∀ x : X, ∫ P, g P ∂(μ x : Measure (Proj1 E)) =
              -‖f‖ + step * ∑ k : Fin N, (μ x : Measure (Proj1 E)).real (A k) := fun x ↦ by
            have hsum_val : ∀ s : Finset (Fin N),
                ∫ P, (∑ k ∈ s, (A k).indicator (fun _ ↦ (1 : ℝ)) P) ∂(μ x : Measure (Proj1 E)) =
                  ∑ k ∈ s, (μ x : Measure (Proj1 E)).real (A k) := fun s ↦ by
              induction s using Finset.cons_induction with
              | empty => simp
              | cons k s _ ih =>
                simp only [Finset.sum_cons]
                rw [integral_add ((integrable_const _).indicator (hA_meas k))
                  (hsum_int_set x s), ih, integral_indicator (hA_meas k), setIntegral_const,
                  smul_eq_mul, mul_one]
            simp only [g]
            rw [integral_add (integrable_const _) ((hsum_int_set x Finset.univ).const_mul step),
              integral_const, probReal_univ, one_smul, integral_const_mul, hsum_val Finset.univ]
          have hg_diff : |∫ P, g P ∂(μ x₁ : Measure (Proj1 E)) -
              ∫ P, g P ∂(μ x₂ : Measure (Proj1 E))| ≤ 2 * ‖f‖ * L * dist x₁ x₂ := by
            rw [hg_val x₁, hg_val x₂]
            have hsub : (-‖f‖ + step * ∑ k : Fin N, (μ x₁ : Measure (Proj1 E)).real (A k)) -
                (-‖f‖ + step * ∑ k : Fin N, (μ x₂ : Measure (Proj1 E)).real (A k)) =
                step * ∑ k : Fin N, ((μ x₁ : Measure (Proj1 E)).real (A k) -
                  (μ x₂ : Measure (Proj1 E)).real (A k)) := by
              rw [Finset.sum_sub_distrib]; ring
            rw [hsub, abs_mul, abs_of_pos hstep_pos]
            calc step * |∑ k : Fin N, ((μ x₁ : Measure (Proj1 E)).real (A k) -
                    (μ x₂ : Measure (Proj1 E)).real (A k))|
                ≤ step * ∑ k : Fin N, |(μ x₁ : Measure (Proj1 E)).real (A k) -
                    (μ x₂ : Measure (Proj1 E)).real (A k)| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hstep_pos.le
              _ ≤ step * ∑ _k : Fin N, (L * dist x₁ x₂) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun k _ ↦ hμ_lip x₁ x₂ (A k) (hA_meas k)) hstep_pos.le
              _ = step * ((N : ℝ) * (L * dist x₁ x₂)) := by simp
              _ = 2 * ‖f‖ * L * dist x₁ x₂ := by
                  simp only [step]; field_simp [hN_pos.ne']
          have herr : ∀ x : X, |∫ P, f P ∂(μ x : Measure (Proj1 E)) -
              ∫ P, g P ∂(μ x : Measure (Proj1 E))| ≤ step := fun x ↦ by
            rw [← integral_sub (f.integrable _) (hg_int x)]
            calc |∫ P, (f P - g P) ∂(μ x : Measure (Proj1 E))|
                ≤ ∫ P, |f P - g P| ∂(μ x : Measure (Proj1 E)) := abs_integral_le_integral_abs
              _ ≤ ∫ _P, step ∂(μ x : Measure (Proj1 E)) :=
                  integral_mono ((f.integrable _).sub (hg_int x)).abs (integrable_const _) hg_approx
              _ = step := by simp
          have h2step : 2 * step ≤ δ := by
            have h1 : 4 * ‖f‖ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
            have h2 : 2 * step = 4 * ‖f‖ / (N : ℝ) := by simp only [step]; ring
            rw [h2, div_le_iff₀ hN_pos]; linarith
          have htri := abs_sub_le (∫ P, f P ∂(μ x₁ : Measure (Proj1 E)))
            (∫ P, g P ∂(μ x₁ : Measure (Proj1 E))) (∫ P, f P ∂(μ x₂ : Measure (Proj1 E)))
          have htri2 := abs_sub_le (∫ P, g P ∂(μ x₁ : Measure (Proj1 E)))
            (∫ P, g P ∂(μ x₂ : Measure (Proj1 E))) (∫ P, f P ∂(μ x₂ : Measure (Proj1 E)))
          rw [abs_sub_comm (∫ P, g P ∂(μ x₂ : Measure (Proj1 E)))] at htri2
          linarith [herr x₁, herr x₂]
      calc |∫ P, f P ∂(μ x₁ : Measure (Proj1 E)) - ∫ P, f P ∂(μ x₂ : Measure (Proj1 E))|
          ≤ 2 * ‖f‖ * L * dist x₁ x₂ := hle
        _ ≤ (2 * ‖f‖ + 1) * (L + 1) * dist x₁ x₂ := by
            refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
            nlinarith [norm_nonneg f]
    set C : ℝ := (2 * ‖f‖ + 1) * (L + 1)
    have hC_pos : 0 < C := mul_pos (by linarith [norm_nonneg f]) (by linarith)
    refine ⟨ε / C, div_pos hε hC_pos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq]
    calc |∫ P, f P ∂(μ x : Measure (Proj1 E)) - ∫ P, f P ∂(μ x₀ : Measure (Proj1 E))|
        ≤ C * dist x x₀ := htv x x₀
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · rw [Metric.continuous_iff]
    intro x₀ ε hε
    refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    have h0 : 0 ≤ L * dist x x₀ := le_trans (abs_nonneg _)
      (hμ_lip x x₀ Set.univ MeasurableSet.univ)
    have hxeq : x = x₀ := dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := x₀)])
    simp [hxeq, hε]

private lemma continuous_integral_projFamily_pair [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    (M : E →L[ℝ] E) (hM : Function.Injective M) (F : Proj1 E × Proj1 E →ᵇ ℝ) :
    Continuous (fun p : Proj1 E × X ↦
      ∫ P, F (p.1, projAct M hM P) ∂(μ p.2 : Measure (Proj1 E))) := by
  rw [Metric.continuous_iff]
  rintro ⟨Q₀, x₀⟩ ε hε
  have hF_unif : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous F.continuous
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hF_unif (ε / 2) (half_pos hε)
  let f₀ : Proj1 E →ᵇ ℝ :=
    F.compContinuous ⟨fun P ↦ (Q₀, projAct M hM P),
      continuous_const.prodMk (continuous_projAct M hM)⟩
  have hcont_x := continuous_integral_projFamily hμ_lip f₀
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp hcont_x x₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  rintro ⟨Q, x⟩ hdist
  have hQ : dist Q Q₀ < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx : dist x x₀ < δ₂ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h1 : |∫ P, F (Q, projAct M hM P) ∂(μ x : Measure (Proj1 E)) -
      ∫ P, F (Q₀, projAct M hM P) ∂(μ x : Measure (Proj1 E))| ≤ ε / 2 := by
    let fQ : Proj1 E →ᵇ ℝ :=
      F.compContinuous ⟨fun P ↦ (Q, projAct M hM P),
        continuous_const.prodMk (continuous_projAct M hM)⟩
    change |∫ P, fQ P ∂(μ x : Measure (Proj1 E)) - ∫ P, f₀ P ∂(μ x : Measure (Proj1 E))| ≤ ε / 2
    rw [← integral_sub (fQ.integrable _) (f₀.integrable _)]
    calc |∫ P, (fQ P - f₀ P) ∂(μ x : Measure (Proj1 E))|
        ≤ ∫ P, |fQ P - f₀ P| ∂(μ x : Measure (Proj1 E)) := abs_integral_le_integral_abs
      _ ≤ ∫ _P, (ε / 2) ∂(μ x : Measure (Proj1 E)) := by
          refine integral_mono ((fQ.integrable _).sub (f₀.integrable _)).abs (integrable_const _)
            fun P ↦ ?_
          have hpair : dist (Q, projAct M hM P) (Q₀, projAct M hM P) < δ₁ := by
            simpa [Prod.dist_eq, dist_self] using hQ
          exact (hδ₁ hpair).le
      _ = ε / 2 := by simp
  have h2 : |∫ P, F (Q₀, projAct M hM P) ∂(μ x : Measure (Proj1 E)) -
      ∫ P, F (Q₀, projAct M hM P) ∂(μ x₀ : Measure (Proj1 E))| < ε / 2 := by
    simpa [Real.dist_eq, f₀] using hδ₂ x hx
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ P, F (Q, projAct M hM P) ∂(μ x : Measure (Proj1 E)))
    (∫ P, F (Q₀, projAct M hM P) ∂(μ x : Measure (Proj1 E)))
    (∫ P, F (Q₀, projAct M hM P) ∂(μ x₀ : Measure (Proj1 E)))]

lemma measurable_projMartEval [Countable I] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (f : Proj1 E →ᵇ ℝ) (n : ℕ) :
    Measurable[ℱ n] (projMartEval T G hG μ X₀ η f n) := by
  refine measurable_of_countable_partition (p := prefixWord η n)
    (measurableSet_prefixWord_eq hη n)
    (g := fun l ω ↦ ∫ P, f (projAct (wordOp G l) (wordOp_injective hG l) P)
      ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)))
    (fun l ↦ ?_) (fun _ ↦ rfl)
  let fl : Proj1 E →ᵇ ℝ := f.compContinuous ⟨projAct (wordOp G l) (wordOp_injective hG l),
    continuous_projAct _ _⟩
  exact (continuous_integral_projFamily hμ_lip fl).measurable.comp
    (measurable_stateSeq hT hX₀ hη n)

lemma measurable_projMartEvalShift [Countable I] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (v : List I) (f : Proj1 E →ᵇ ℝ) (n : ℕ) :
    Measurable[ℱ n] (projMartEvalShift T G hG μ X₀ η v f n) := by
  have hword_cont : Continuous (wordMap T v) := by
    induction v with
    | nil => exact continuous_id
    | cons i rest ih => exact ih.comp (hT i)
  refine measurable_of_countable_partition (p := prefixWord η n)
    (measurableSet_prefixWord_eq hη n)
    (g := fun l ω ↦ ∫ P, f (projAct (wordOp G l ∘L wordOp G v)
      ((wordOp_injective hG l).comp (wordOp_injective hG v)) P)
      ∂(μ (wordMap T v (stateSeq T X₀ η n ω)) : Measure (Proj1 E)))
    (fun l ↦ ?_) (fun _ ↦ rfl)
  let fl : Proj1 E →ᵇ ℝ := f.compContinuous ⟨projAct (wordOp G l ∘L wordOp G v)
    ((wordOp_injective hG l).comp (wordOp_injective hG v)), continuous_projAct _ _⟩
  exact ((continuous_integral_projFamily hμ_lip fl).comp hword_cont).measurable.comp
    (measurable_stateSeq hT hX₀ hη n)

lemma measurable_projMartEvalPair [Countable I] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    {P_ref : Ω → Proj1 E} (hPref : Measurable[ℱ 0] P_ref)
    (F : Proj1 E × Proj1 E →ᵇ ℝ) (n : ℕ) :
    Measurable[ℱ n] (projMartEvalPair T G hG μ X₀ η P_ref F n) := by
  refine measurable_of_countable_partition (p := prefixWord η n)
    (measurableSet_prefixWord_eq hη n)
    (g := fun l ω ↦ ∫ P, F (P_ref ω, projAct (wordOp G l) (wordOp_injective hG l) P)
      ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)))
    (fun l ↦ ?_) (fun _ ↦ rfl)
  have hcont := continuous_integral_projFamily_pair hμ_lip (wordOp G l) (wordOp_injective hG l) F
  have hpair : Measurable[ℱ n] (fun ω ↦ (P_ref ω, stateSeq T X₀ η n ω)) :=
    (hPref.mono (ℱ.mono (Nat.zero_le n)) le_rfl).prodMk (measurable_stateSeq hT hX₀ hη n)
  exact hcont.measurable.comp hpair

/-- Exact martingale property for `projMartEvalPair` (and hence also `projMartEval`) under the
one-step Markov transition identity and projective stationarity. -/
lemma martingale_projMartEvalPair [Countable I] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (_hw_nn : ∀ i x, 0 ≤ w i x) (_hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hstat : ∀ x, (μ x : Measure (Proj1 E)) = projStepMeasure T w G hG μ x)
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (hmarkov : ∀ (n : ℕ) (S : Set Ω), MeasurableSet[ℱ n] S →
      ∀ (φ : Ω → I → ℝ≥0∞), (∀ i, Measurable[ℱ n] fun ω ↦ φ ω i) →
        ∑' i : I, ∫⁻ ω in S ∩ { ω | η n ω = i }, φ ω i ∂ℙ =
          ∫⁻ ω in S, (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η n ω)) * φ ω i) ∂ℙ)
    {P_ref : Ω → Proj1 E} (hPref : Measurable[ℱ 0] P_ref)
    (F : Proj1 E × Proj1 E →ᵇ ℝ) :
    Martingale (projMartEvalPair T G hG μ X₀ η P_ref F) ℱ ℙ := by
  have hmeas : ∀ n, Measurable[ℱ n] (projMartEvalPair T G hG μ X₀ η P_ref F n) :=
    fun n ↦ measurable_projMartEvalPair hT hG hμ_lip hX₀ hη hPref F n
  have hbdd : ∀ (H : Proj1 E × Proj1 E →ᵇ ℝ) (n : ℕ) (ω : Ω),
      |projMartEvalPair T G hG μ X₀ η P_ref H n ω| ≤ ‖H‖ := fun H n ω ↦ by
    rw [projMartEvalPair_def]
    let fω : Proj1 E →ᵇ ℝ :=
      H.compContinuous ⟨fun P ↦ (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P),
        continuous_const.prodMk (continuous_projAct _ _)⟩
    calc |∫ P, H (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)
            ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E))|
        ≤ ∫ P, |H (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)|
            ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) := abs_integral_le_integral_abs
      _ ≤ ∫ _P, ‖H‖ ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) :=
          integral_mono (fω.integrable _).abs (integrable_const _) fun P ↦ H.norm_coe_le_norm _
      _ = ‖H‖ := by simp
  have hint : ∀ (H : Proj1 E × Proj1 E →ᵇ ℝ) (n : ℕ),
      Integrable (projMartEvalPair T G hG μ X₀ η P_ref H n) ℙ := fun H n ↦
    Integrable.of_bound
      ((measurable_projMartEvalPair hT hG hμ_lip hX₀ hη hPref H n).mono
        (ℱ.le n) le_rfl).aestronglyMeasurable
      ‖H‖ (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd H n ω)
  have hnn : ∀ (H : Proj1 E × Proj1 E →ᵇ ℝ), (∀ p, 0 ≤ H p) →
      ∀ (n : ℕ) (S : Set Ω), MeasurableSet[ℱ n] S →
        ∫ ω in S, projMartEvalPair T G hG μ X₀ η P_ref H n ω ∂ℙ =
        ∫ ω in S, projMartEvalPair T G hG μ X₀ η P_ref H (n + 1) ω ∂ℙ := by
    intro H hH n S hS
    have hS0 : MeasurableSet S := ℱ.le n S hS
    have hpos_n : ∀ ω, 0 ≤ projMartEvalPair T G hG μ X₀ η P_ref H n ω := fun ω ↦
      integral_nonneg fun _ ↦ hH _
    have hpos_n1 : ∀ ω, 0 ≤ projMartEvalPair T G hG μ X₀ η P_ref H (n + 1) ω := fun ω ↦
      integral_nonneg fun _ ↦ hH _
    suffices hl : ∫⁻ ω in S, ENNReal.ofReal (projMartEvalPair T G hG μ X₀ η P_ref H n ω) ∂ℙ =
        ∫⁻ ω in S, ENNReal.ofReal (projMartEvalPair T G hG μ X₀ η P_ref H (n + 1) ω) ∂ℙ by
      have h1 := ofReal_integral_eq_lintegral_ofReal (μ := ℙ.restrict S)
        (hint H n).integrableOn (Eventually.of_forall hpos_n)
      have h2 := ofReal_integral_eq_lintegral_ofReal (μ := ℙ.restrict S)
        (hint H (n + 1)).integrableOn (Eventually.of_forall hpos_n1)
      exact (ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg hS0 fun ω _ ↦ hpos_n ω)
        (setIntegral_nonneg hS0 fun ω _ ↦ hpos_n1 ω)).mp (by rw [h1, h2, hl])
    let φ : Ω → I → ℝ≥0∞ := fun ω i ↦
      ENNReal.ofReal (∫ P, H (P_ref ω, projAct (cocycleOp G η n ω ∘L G i)
        ((wordOp_injective hG _).comp (hG i)) P)
        ∂(μ (T i (stateSeq T X₀ η n ω)) : Measure (Proj1 E)))
    have hφ_meas : ∀ i : I, Measurable[ℱ n] fun ω ↦ φ ω i := fun i ↦ by
      refine ENNReal.measurable_ofReal.comp ?_
      refine measurable_of_countable_partition (p := prefixWord η n)
        (measurableSet_prefixWord_eq hη n)
        (g := fun l ω ↦ ∫ P, H (P_ref ω, projAct (wordOp G l ∘L G i)
          ((wordOp_injective hG l).comp (hG i)) P)
          ∂(μ (T i (stateSeq T X₀ η n ω)) : Measure (Proj1 E)))
        (fun l ↦ ?_) (fun _ ↦ rfl)
      have hcont := continuous_integral_projFamily_pair hμ_lip
        (wordOp G l ∘L G i) ((wordOp_injective hG l).comp (hG i)) H
      have hpair : Measurable[ℱ n] (fun ω ↦ (P_ref ω, T i (stateSeq T X₀ η n ω))) :=
        (hPref.mono (ℱ.mono (Nat.zero_le n)) le_rfl).prodMk
          ((hT i).measurable.comp (measurable_stateSeq hT hX₀ hη n))
      exact hcont.measurable.comp hpair
    have hm := hmarkov n S hS φ hφ_meas
    have hLHS : ∑' i : I, ∫⁻ ω in S ∩ { ω | η n ω = i }, φ ω i ∂ℙ =
        ∫⁻ ω in S, ENNReal.ofReal (projMartEvalPair T G hG μ X₀ η P_ref H (n + 1) ω) ∂ℙ := by
      have hdisj : Pairwise fun i j : I ↦
          Disjoint (S ∩ { ω | η n ω = i }) (S ∩ { ω | η n ω = j }) :=
        fun i j hij ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.2.symm.trans h2.2)
      have hU : (⋃ i : I, S ∩ { ω | η n ω = i }) = S := by
        ext ω; simp
      have hmeas_Si : ∀ i : I, MeasurableSet (S ∩ { ω | η n ω = i }) := fun i ↦
        hS0.inter (ℱ.le (n + 1) _ (hη n i))
      have hterm : ∀ i : I, ∫⁻ ω in S ∩ { ω | η n ω = i }, φ ω i ∂ℙ =
          ∫⁻ ω in S ∩ { ω | η n ω = i },
            ENNReal.ofReal (projMartEvalPair T G hG μ X₀ η P_ref H (n + 1) ω) ∂ℙ := fun i ↦ by
        refine setLIntegral_congr_fun (hmeas_Si i) fun ω hω ↦ ?_
        have hi : η n ω = i := hω.2
        simp only [φ, projMartEvalPair_def, stateSeq_succ, hi]
        congr 2; ext P; congr 2
        exact projAct_congr (by rw [cocycleOp_succ, hi]) _ _ P
      simp_rw [hterm]
      rw [← lintegral_iUnion hmeas_Si hdisj, hU]
    have hRHS : ∀ ω : Ω,
        (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η n ω)) * φ ω i) =
        ENNReal.ofReal (projMartEvalPair T G hG μ X₀ η P_ref H n ω) := fun ω ↦ by
      let fω : Proj1 E →ᵇ ℝ :=
        H.compContinuous ⟨fun P ↦ (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P),
          continuous_const.prodMk (continuous_projAct _ _)⟩
      have hstep := lintegral_projStepMeasure (T := T) (w := w) (M := G) (hM := hG)
        μ (stateSeq T X₀ η n ω)
        (show Measurable (fun P ↦ ENNReal.ofReal (fω P)) from
          (ENNReal.continuous_ofReal.comp fω.continuous).measurable)
      rw [← hstat (stateSeq T X₀ η n ω)] at hstep
      have hof : ENNReal.ofReal (projMartEvalPair T G hG μ X₀ η P_ref H n ω) =
          ∫⁻ P, ENNReal.ofReal (fω P) ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) :=
        ofReal_integral_eq_lintegral_ofReal (fω.integrable _) (Eventually.of_forall fun _ ↦ hH _)
      rw [hof, hstep]
      refine tsum_congr fun i ↦ ?_
      congr 1
      let fωi : Proj1 E →ᵇ ℝ :=
        H.compContinuous ⟨fun P ↦ (P_ref ω, projAct (cocycleOp G η n ω ∘L G i)
          ((wordOp_injective hG _).comp (hG i)) P),
          continuous_const.prodMk (continuous_projAct _ _)⟩
      have hEq : ∀ P : Proj1 E, fω (projAct (G i) (hG i) P) = fωi P := fun P ↦ by
        simp only [fω, fωi, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
        congr 2
        exact (projAct_comp _ _ _ _ P).symm
      simp_rw [hEq]
      exact ofReal_integral_eq_lintegral_ofReal
        (μ := (μ (T i (stateSeq T X₀ η n ω)) : Measure (Proj1 E)))
        (fωi.integrable _) (Eventually.of_forall fun _ ↦ hH _)
    rw [← hLHS, hm]
    exact setLIntegral_congr_fun hS0 fun ω _ ↦ (hRHS ω).symm
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (hmeas n).stronglyMeasurable) (hint F) fun n S hS ↦ ?_
  let Fp : Proj1 E × Proj1 E →ᵇ ℝ := F + BoundedContinuousFunction.const _ ‖F‖
  have hFp_nn : ∀ p, 0 ≤ Fp p := fun p ↦ by
    change 0 ≤ F p + ‖F‖
    have h := F.norm_coe_le_norm p; rw [Real.norm_eq_abs] at h; linarith [neg_abs_le (F p)]
  have hshift_eq : ∀ k, projMartEvalPair T G hG μ X₀ η P_ref Fp k =
      fun ω ↦ projMartEvalPair T G hG μ X₀ η P_ref F k ω + ‖F‖ := fun k ↦ by
    ext ω
    rw [projMartEvalPair_def, projMartEvalPair_def]
    let fω : Proj1 E →ᵇ ℝ :=
      F.compContinuous ⟨fun P ↦ (P_ref ω, projAct (cocycleOp G η k ω) (wordOp_injective hG _) P),
        continuous_const.prodMk (continuous_projAct _ _)⟩
    change ∫ P, (fω P + ‖F‖) ∂(μ (stateSeq T X₀ η k ω) : Measure (Proj1 E)) = _
    rw [integral_add (fω.integrable _) (integrable_const _)]
    simp [fω]
  have heq := hnn Fp hFp_nn n S hS
  rw [hshift_eq n, hshift_eq (n + 1),
    integral_add (hint F n).integrableOn (integrable_const _).integrableOn,
    integral_add (hint F (n + 1)).integrableOn (integrable_const _).integrableOn] at heq
  linarith

/-- Multi-step cylinder expectation identity for `blockWord η n v.length = v`. -/
lemma lintegral_blockWord_eq [Countable I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω} {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i)) (hw_nn : ∀ i x, 0 ≤ w i x)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (hmarkov : ∀ (n : ℕ) (S : Set Ω), MeasurableSet[ℱ n] S →
      ∀ (φ : Ω → I → ℝ≥0∞), (∀ i, Measurable[ℱ n] fun ω ↦ φ ω i) →
        ∑' i : I, ∫⁻ ω in S ∩ { ω | η n ω = i }, φ ω i ∂ℙ =
          ∫⁻ ω in S, (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η n ω)) * φ ω i) ∂ℙ)
    (n : ℕ) (v : List I) {h : Ω → ℝ≥0∞} (hh : Measurable[ℱ n] h) :
    ∫⁻ ω in { ω | blockWord η n v.length ω = v }, h ω ∂ℙ =
      ∫⁻ ω, ENNReal.ofReal (wordWeight T w v (stateSeq T X₀ η n ω)) * h ω ∂ℙ := by
  classical
  have hword_cont : ∀ l : List I, Continuous (wordMap T l) := fun l ↦ by
    induction l with
    | nil => exact continuous_id
    | cons i rest ihr => exact ihr.comp (hT i)
  induction v using List.reverseRecOn generalizing h with
  | nil =>
    simp only [List.length_nil, blockWord_zero, Set.ofPred_true, Measure.restrict_univ,
      wordWeight_nil, ENNReal.ofReal_one, one_mul]
  | append_singleton u a ih =>
    have hlen : (u ++ [a]).length = u.length + 1 := by simp
    have hset : { ω : Ω | blockWord η n (u ++ [a]).length ω = u ++ [a] } =
        { ω | blockWord η n u.length ω = u } ∩ { ω | η (n + u.length) ω = a } := by
      ext ω
      simp only [hlen, blockWord_succ, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact append_singleton_eq_iff
    rw [hset]
    let S := { ω : Ω | blockWord η n u.length ω = u }
    have hS : MeasurableSet[ℱ (n + u.length)] S := measurableSet_blockWord_eq hη n u.length u
    let φ : Ω → I → ℝ≥0∞ := fun ω i ↦ if i = a then h ω else 0
    have hφ_meas : ∀ i, Measurable[ℱ (n + u.length)] fun ω ↦ φ ω i := fun i ↦ by
      by_cases hi : i = a
      · simp only [φ, hi, ↓reduceIte]
        exact hh.mono (ℱ.mono (Nat.le_add_right n u.length)) le_rfl
      · simp only [φ, hi, ↓reduceIte]; exact measurable_const
    have hm := hmarkov (n + u.length) S hS φ hφ_meas
    have hL : ∑' i : I, ∫⁻ ω in S ∩ { ω | η (n + u.length) ω = i }, φ ω i ∂ℙ =
        ∫⁻ ω in S ∩ { ω | η (n + u.length) ω = a }, h ω ∂ℙ := by
      rw [tsum_eq_single a]
      · simp [φ]
      · intro i hi; simp [φ, hi]
    have hR : ∀ ω : Ω, (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η (n + u.length) ω)) * φ ω i) =
        ENNReal.ofReal (w a (stateSeq T X₀ η (n + u.length) ω)) * h ω := fun ω ↦ by
      rw [tsum_eq_single a]
      · simp [φ]
      · intro i hi; simp [φ, hi]
    rw [← hL, hm]
    have hS0 : MeasurableSet S := ℱ.le (n + u.length) S hS
    have hcongr : ∫⁻ ω in S, (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η (n + u.length) ω)) *
          φ ω i) ∂ℙ =
        ∫⁻ ω in S, ENNReal.ofReal (w a (wordMap T u (stateSeq T X₀ η n ω))) * h ω ∂ℙ := by
      refine setLIntegral_congr_fun hS0 fun ω hω ↦ ?_
      rw [hR ω, stateSeq_add, hω]
    rw [hcongr]
    have hwa_meas : Measurable[ℱ n]
        (fun ω ↦ ENNReal.ofReal (w a (wordMap T u (stateSeq T X₀ η n ω))) * h ω) :=
      ((ENNReal.continuous_ofReal.comp ((hw_cont a).comp (hword_cont u))).measurable.comp
        (measurable_stateSeq hT hX₀ hη n)).mul hh
    rw [ih hwa_meas]
    refine lintegral_congr fun ω ↦ ?_
    rw [wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one,
      ENNReal.ofReal_mul (wordWeight_nonneg hw_nn u _), mul_assoc]

/-- Deterministic `L¹`-to-a.e. subsequence extraction for a countable family of bounded nonnegative
functions `h : ℕ → ℕ → Ω → ℝ` converging to `0` in `L¹(ℙ)`. -/
lemma exists_strictMono_ae_tendsto_zero_of_countable_L1
    {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {h : ℕ → ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : ∀ r n, Measurable (h r n))
    (hnn : ∀ r n ω, 0 ≤ h r n ω) (hbdd : ∀ r n ω, h r n ω ≤ C)
    (hlim : ∀ r, Tendsto (fun n ↦ ∫ ω, h r n ω ∂ℙ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂ℙ, ∀ r : ℕ, Tendsto (fun j ↦ h r (φ j) ω) atTop (𝓝 0) := by
  let H : ℕ → Ω → ℝ := fun n ω ↦ ∑' r : ℕ, (1 / 2 : ℝ) ^ r * h r n ω
  have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hH_meas : ∀ n, Measurable (H n) := fun n ↦
    Measurable.tsum fun r ↦ measurable_const.mul (hmeas r n)
  have hH_nn : ∀ n ω, 0 ≤ H n ω := fun n ω ↦
    tsum_nonneg fun r ↦ mul_nonneg (by positivity) (hnn r n ω)
  have hH_int_eq : ∀ n, ∫⁻ ω, ENNReal.ofReal (H n ω) ∂ℙ =
      ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ) := fun n ↦ by
    have hsplit : ∀ ω, ENNReal.ofReal (H n ω) =
        ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ r * h r n ω) := fun ω ↦
      ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg (by positivity) (hnn r n ω))
        (Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (by positivity) (hnn r n ω))
          (fun r ↦ mul_le_mul_of_nonneg_left (hbdd r n ω) (by positivity))
          (hgeom.mul_right C))
    simp_rw [hsplit]
    rw [lintegral_tsum (f := fun r ω ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ r * h r n ω)) fun r ↦
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (hmeas r n))).aemeasurable]
    refine tsum_congr fun r ↦ ?_
    have hint_r : Integrable (fun ω ↦ (1 / 2 : ℝ) ^ r * h r n ω) ℙ :=
      Integrable.of_bound (measurable_const.mul (hmeas r n)).aestronglyMeasurable
        ((1 / 2 : ℝ) ^ r * C) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hnn r n ω))]
          exact mul_le_mul_of_nonneg_left (hbdd r n ω) (by positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity) (hnn r n ω)),
      integral_const_mul]
  have hint_le : ∀ r n, ∫ ω, h r n ω ∂ℙ ≤ C := fun r n ↦ by
    calc ∫ ω, h r n ω ∂ℙ ≤ ∫ _ω, C ∂ℙ :=
          integral_mono (Integrable.of_bound (hmeas r n).aestronglyMeasurable C
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hnn r n ω)]; exact hbdd r n ω))
            (integrable_const C) (hbdd r n)
      _ = C := by simp
  have hH_int_lim : Tendsto (fun n ↦ ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_lim : Tendsto (fun K : ℕ ↦ ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + K) * C) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : ∀ K : ℕ, (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + K) * C) =
          ((1 / 2 : ℝ) ^ K) * (∑' r : ℕ, (1 / 2 : ℝ) ^ r * C) := fun K ↦ by
        rw [← tsum_mul_left]
        refine tsum_congr fun r ↦ by rw [pow_add]; ring
      simp_rw [heq]
      simpa using hhalf.mul_const (∑' r : ℕ, (1 / 2 : ℝ) ^ r * C)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
    have htail_lt : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + K) * C < ε / 2 := by
      have h1 := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h1
    have hfin_lim : Tendsto (fun n ↦ ∑ r ∈ Finset.range K,
        (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ) atTop (𝓝 0) := by
      have hgen : ∀ s : Finset ℕ, Tendsto (fun n ↦ ∑ r ∈ s,
          (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ) atTop (𝓝 0) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons r s _ ih =>
          have hr : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ) atTop (𝓝 0) := by
            simpa using (hlim r).const_mul ((1 / 2 : ℝ) ^ r)
          simpa only [Finset.sum_cons, add_zero] using hr.add ih
      exact hgen (Finset.range K)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsumm : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ) :=
      Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (by positivity) (integral_nonneg (hnn r n)))
        (fun r ↦ mul_le_mul_of_nonneg_left (hint_le r n) (by positivity)) (hgeom.mul_right C)
    have hsumm_shift : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + K) * C) :=
      ((hgeom.mul_right C).comp_injective (add_left_injective K))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (tsum_nonneg fun r ↦ mul_nonneg (by positivity) (integral_nonneg (hnn r n))),
      ← hsumm.sum_add_tsum_nat_add K]
    have hfin_lt : ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ < ε / 2 := by
      have h1 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (by positivity) (integral_nonneg (hnn r n)))] at h1
    have htail_le : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + K) * ∫ ω, h (r + K) n ω ∂ℙ ≤
        ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + K) * C :=
      (hsumm.comp_injective (add_left_injective K)).tsum_le_tsum
        (fun r ↦ mul_le_mul_of_nonneg_left (hint_le (r + K) n) (by positivity)) hsumm_shift
    linarith
  have hex : ∀ (j k : ℕ), ∃ n ≥ k,
      ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ∫ ω, h r n ω ∂ℙ < (1 / 2 : ℝ) ^ j := fun j k ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hH_int_lim ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨max N k, le_max_right _ _, ?_⟩
    have hlt := hN (max N k) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (tsum_nonneg fun r ↦ mul_nonneg (by positivity) (integral_nonneg (hnn r _)))] at hlt
    exact hlt
  let φ : ℕ → ℕ := Nat.rec (hex 0 0).choose fun j prev ↦ (hex (j + 1) (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hex (j + 1) (φ j + 1)).choose_spec.1
  have hφ_lt : ∀ j : ℕ, ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ∫ ω, h r (φ j) ω ∂ℙ < (1 / 2 : ℝ) ^ j := by
    intro j; cases j with
    | zero => exact (hex 0 0).choose_spec.2
    | succ j => exact (hex (j + 1) (φ j + 1)).choose_spec.2
  have hlint_lt : ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (H (φ j) ω)) ∂ℙ < ⊤ := by
    rw [lintegral_tsum (f := fun j ω ↦ ENNReal.ofReal (H (φ j) ω)) fun j ↦
      (ENNReal.measurable_ofReal.comp (hH_meas (φ j))).aemeasurable]
    have hle : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal (H (φ j) ω) ∂ℙ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j
      rw [hH_int_eq (φ j), ← ENNReal.ofReal_tsum_of_nonneg
        (fun r ↦ mul_nonneg (by positivity) (integral_nonneg (hnn r (φ j))))
        (Summable.of_nonneg_of_le
          (fun r ↦ mul_nonneg (by positivity) (integral_nonneg (hnn r (φ j))))
          (fun r ↦ mul_le_mul_of_nonneg_left (hint_le r (φ j)) (by positivity))
          (hgeom.mul_right C))]
      exact ENNReal.ofReal_le_ofReal (hφ_lt j).le
    calc ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (H (φ j) ω) ∂ℙ
        ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
          CompleteLattice.summable.tsum_le_tsum hle CompleteLattice.summable
      _ = ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [ae_lt_top (Measurable.tsum fun j ↦
    ENNReal.measurable_ofReal.comp (hH_meas (φ j))) hlint_lt.ne] with ω hω r
  have hsumm_H : Summable (fun j : ℕ ↦ H (φ j) ω) := by
    have hne : (∑' j : ℕ, ENNReal.ofReal (H (φ j) ω)) ≠ ⊤ := hω.ne
    exact ENNReal.summable_toReal hne |>.congr fun j ↦ ENNReal.toReal_ofReal (hH_nn (φ j) ω)
  have hH0 : Tendsto (fun j ↦ H (φ j) ω) atTop (𝓝 0) := hsumm_H.tendsto_atTop_zero
  refine squeeze_zero (fun j ↦ hnn r (φ j) ω) (fun j ↦ ?_) (by simpa using hH0.const_mul (2 ^ r))
  have hterm_le : (1 / 2 : ℝ) ^ r * h r (φ j) ω ≤ H (φ j) ω :=
    Summable.le_tsum (Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (by positivity) (hnn s (φ j) ω))
      (fun s ↦ mul_le_mul_of_nonneg_left (hbdd s (φ j) ω) (by positivity)) (hgeom.mul_right C))
      r (fun s _ ↦ mul_nonneg (by positivity) (hnn s (φ j) ω))
  have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc h r (φ j) ω = (2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r * h r (φ j) ω) := by
        rw [← mul_assoc, h2r, one_mul]
    _ ≤ (2 : ℝ) ^ r * H (φ j) ω := mul_le_mul_of_nonneg_left hterm_le (by positivity)

end WordSeqMarkov


end Dynamics
