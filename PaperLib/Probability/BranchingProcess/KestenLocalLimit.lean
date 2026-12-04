module

public import PaperLib.Probability.BranchingProcess.MultitypeKesten

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PaperLib.Probability.BranchingProcess.KestenLocalLimit.SingularityAnalysis
import PaperLib.Probability.BranchingProcess.KestenLocalLimit.TreeSplitting

/-!
# Stephenson Multitype Local Limit Theorem and Witnesses

Complete proof under standard Lean axioms of Stephenson's (2018) local weak convergence of
conditioned critical multitype Bienaymé–Galton–Watson trees to the infinite multitype Kesten
tree `ProbabilityTheory.kestenTreeMeasure`, together with its real-valued and explicit radius-$R$
ball corollaries and non-vacuity / hypothesis-sharpness witnesses:

1. **Stephenson (2018) local limit theorem and corollaries**:
   `ProbabilityTheory.stephenson_multitype_local_limit`,
   `ProbabilityTheory.stephenson_multitype_local_limit_real`, and
   `ProbabilityTheory.stephenson_multitype_local_limit_exact_ball`.
2. **Non-vacuity and hypothesis-sharpness witnesses**:
   `ProbabilityTheory.finTwoBalancedMultitype_kesten_witness`,
   `ProbabilityTheory.not_tendstoLocalTree_degenerate_single_type`, and
   `ProbabilityTheory.not_tendstoLocalTree_finTwoBalanced_const`.

## Main declarations

- `ProbabilityTheory.stephenson_multitype_local_limit`,
  `ProbabilityTheory.stephenson_multitype_local_limit_real`,
  `ProbabilityTheory.stephenson_multitype_local_limit_exact_ball`.
- `ProbabilityTheory.finTwoBalancedMultitype_kesten_witness`,
  `ProbabilityTheory.not_tendstoLocalTree_degenerate_single_type`,
  `ProbabilityTheory.not_tendstoLocalTree_finTwoBalanced_const`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Stephenson (2018) local limit theorem and corollaries -/

section StephensonPillar

private lemma list_sum_map_mod_eq {ι : Type*} {d : ℕ} {a b : ι → ℕ}
    (hab : ∀ i, b i % d = a i % d) (L : List ι) :
    (L.map b).sum % d = (L.map a).sum % d := by
  induction L with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, hab i, ih, ← Nat.add_mod]

private lemma mod_sub_eq_of_add_mod_eq {d c k s : ℕ} (hck : c ≤ k)
    (hmod : k % d = (c + s) % d) : (k - c) % d = s % d := by
  have h1 : c + (k - c) ≡ c + s [MOD d] := by
    change (c + (k - c)) % d = (c + s) % d
    rw [Nat.add_sub_of_le hck, hmod]
  exact Nat.ModEq.add_left_cancel' c h1

/-- **Stephenson (2018), Theorem 3.1**: A critical, irreducible, nondegenerate multitype
Bienaymé–Galton–Watson tree with small exponential moments, rooted at type `j` and conditioned on
$\sum_{i \in \iota} \gamma_i N_i(T) = k_n$ with $\gamma \not\equiv 0$ and $k_n \to \infty$ along
the positive-probability support, converges locally to `kestenTreeMeasure ζ hcrit hirr j`. -/
theorem stephenson_multitype_local_limit
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι))
    (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ)
    (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ)
    (γ : ι → ℕ) (hγ : ∃ i : ι, 0 < γ i) (j : ι) (k : ℕ → ℕ)
    (hk_pos : ∀ n, 0 < multitypeBGWMeasure ζ j
      {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = k n})
    (hk_tendsto : Tendsto k atTop atTop) :
    TendstoLocalTree (fun n ↦ conditionedMultitypeBGWMeasure ζ γ j (k n))
      (kestenTreeMeasure ζ hcrit hirr j) := by
  rw [tendstoLocalTree_def]
  intro R F
  by_cases hdepth : F.depth ≤ R
  · by_cases hroot : F.rootType = j
    · -- Main case: `F.depth ≤ R` and `F.rootType = j`.
      rw [kestenTreeMeasure_truncTree_eq ζ hcrit hirr j R F hdepth hroot,
        ← PaperLib.treeInteriorWeight_def R ζ F]
      let c_F : ℕ := PaperLib.treeInteriorCost R γ F
      let W_F : ℝ := PaperLib.treeInteriorWeight R ζ F
      let L_F : List ι := PaperLib.treeFrontierTypes R F
      let p : ι → ℕ → ℝ := PaperLib.weightedProgenyProb ζ γ
      have hcond_eq : ∀ n, conditionedMultitypeBGWMeasure ζ γ j (k n) {T | truncTree R T = F} =
          (ENNReal.ofReal (p j (k n)))⁻¹ *
            if c_F ≤ k n then
              ENNReal.ofReal (W_F * PaperLib.listNatConv p L_F (k n - c_F))
            else 0 := fun n ↦ by
        rw [conditionedMultitypeBGWMeasure_def, cond_apply' (measurableSet_truncTree_eq R F)]
        have hnum := PaperLib.multitypeBGWMeasure_truncTree_eq_listNatConv ζ γ j R F hdepth hroot
          (k n)
        have hden := (PaperLib.ofReal_weightedProgenyProb ζ γ j (k n)).symm
        simpa only [c_F, W_F, L_F, p] using congrArg₂ (·⁻¹ * ·) hden hnum
      simp_rw [hcond_eq]
      by_cases hW0 : W_F = 0
      · simp [W_F] at hW0
        simp [W_F, hW0]
      · have hW_pos : 0 < W_F :=
          lt_of_le_of_ne (PaperLib.treeInteriorWeight_nonneg R ζ F) (Ne.symm hW0)
        by_cases hL0 : L_F = []
        · have hfilt_empty : F.vertices.attach.filter (fun u ↦ u.1.length = R) = ∅ :=
            (PaperLib.treeFrontierTypes_eq_nil_iff R F).mp hL0
          simp only [hfilt_empty, Finset.sum_empty, mul_zero, zero_mul, ENNReal.ofReal_zero]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hk_tendsto.eventually_ge_atTop (c_F + 1)] with n hn
          have hle : c_F ≤ k n := by omega
          have hne : k n - c_F ≠ 0 := by omega
          simp [hle, hL0, PaperLib.listNatConv_nil, hne]
        · -- Core case: `0 < W_F` and `L_F ≠ []`.
          obtain ⟨d, a, C, hd_pos, hC_pos, hzero, hlim⟩ :=
            PaperLib.exists_periodic_asymptotic_weightedProgenyProb ζ hnondeg hcrit hirr hexp γ hγ
          have hr_pos : ∀ i : ι, 0 < multitypeRightPerronVec ζ i :=
            multitypeRightPerronVec_pos_of_isCritical hcrit hirr
          -- Extract a positive-probability residue witness `b i ≡ a i (mod d)` for each type `i`.
          have hb_ex : ∀ i : ι, ∃ m : ℕ, m % d = a i % d ∧ 0 < p i m := fun i ↦ by
            have hpos_lim : 0 < C * multitypeRightPerronVec ζ i := mul_pos hC_pos (hr_pos i)
            have hev_pos : ∀ᶠ q : ℕ in atTop ⊓ 𝓟 {q : ℕ | q % d = a i % d},
                0 < (q : ℝ) ^ (3 / 2 : ℝ) * p i q :=
              (hlim i).eventually (Ioi_mem_nhds hpos_lim)
            have hev_ge1 : ∀ᶠ q : ℕ in atTop ⊓ 𝓟 {q : ℕ | q % d = a i % d}, 1 ≤ q :=
              Filter.mem_inf_of_left (eventually_ge_atTop 1)
            have hev_mod : ∀ᶠ q : ℕ in atTop ⊓ 𝓟 {q : ℕ | q % d = a i % d}, q % d = a i % d :=
              Filter.mem_inf_of_right (Filter.mem_principal_self _)
            have hcomb := hev_pos.and (hev_ge1.and hev_mod)
            have hneBot : (atTop ⊓ 𝓟 {q : ℕ | q % d = a i % d}).NeBot := by
              rw [Filter.inf_principal_neBot_iff]
              intro s hs
              obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
              refine ⟨a i % d + N * d, hN _ (by nlinarith [Nat.zero_le (a i % d), hd_pos]), ?_⟩
              change (a i % d + N * d) % d = a i % d
              rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
            obtain ⟨q, hq_pos, hq1, hq_mod⟩ := hcomb.exists
            refine ⟨q, hq_mod, ?_⟩
            have hqR_pos : (0 : ℝ) < (q : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_pos_of_pos (by exact_mod_cast hq1) _
            exact pos_of_mul_pos_right hq_pos hqR_pos.le
          choose b hb_mod hb_pos using hb_ex
          -- Congruence relation between `k n`, `c_F`, and the frontier residues.
          have hp_kn_pos : ∀ n, 0 < p j (k n) := fun n ↦ by
            dsimp only [p]
            rw [PaperLib.weightedProgenyProb_def]
            exact ENNReal.toReal_pos (hk_pos n).ne' (measure_ne_top _ _)
          have hkn_mod : ∀ n, k n % d = a j % d := fun n ↦ by
            by_contra hne
            exact (hp_kn_pos n).ne' (hzero j (k n) hne)
          have htree_pos : 0 < p j (c_F + (L_F.map b).sum) :=
            PaperLib.pos_weightedProgenyProb_of_treeSplitting ζ γ j R F hdepth hroot hW_pos hb_pos
          have htree_mod : (c_F + (L_F.map b).sum) % d = a j % d := by
            by_contra hne
            exact htree_pos.ne' (hzero j _ hne)
          have hsum_mod : (c_F + (L_F.map a).sum) % d = a j % d := by
            rw [Nat.add_mod, ← list_sum_map_mod_eq hb_mod L_F, ← Nat.add_mod, htree_mod]
          have hsub_tendsto : Tendsto (fun n ↦ k n - c_F) atTop
              (atTop ⊓ 𝓟 {q : ℕ | q % d = (L_F.map a).sum % d}) := by
            refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
            · rw [tendsto_atTop]
              intro M
              filter_upwards [hk_tendsto.eventually_ge_atTop (M + c_F)] with n hn
              omega
            · filter_upwards [hk_tendsto.eventually_ge_atTop c_F] with n hn
              exact mod_sub_eq_of_add_mod_eq hn (by rw [hkn_mod n, ← hsum_mod])
          have hk_filt : Tendsto k atTop (atTop ⊓ 𝓟 {q : ℕ | q % d = a j % d}) :=
            tendsto_inf.mpr ⟨hk_tendsto, tendsto_principal.mpr (.of_forall hkn_mod)⟩
          -- Subexponential convolution limit for the numerator.
          have hconv_asym :=
            (PaperLib.tendsto_rpow_mul_listNatConv hd_pos
              (PaperLib.weightedProgenyProb_nonneg ζ γ)
              (PaperLib.hasSum_weightedProgenyProb_one ζ hnondeg hcrit hirr γ)
              hzero hlim L_F hL0).2.2.2
          have hnum_lim : Tendsto
              (fun n ↦ ((k n - c_F : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
                PaperLib.listNatConv p L_F (k n - c_F))
              atTop (𝓝 (L_F.map (fun i ↦ C * multitypeRightPerronVec ζ i)).sum) :=
            hconv_asym.comp hsub_tendsto
          have hden_lim : Tendsto
              (fun n ↦ (k n : ℝ) ^ (3 / 2 : ℝ) * p j (k n))
              atTop (𝓝 (C * multitypeRightPerronVec ζ j)) :=
            (hlim j).comp hk_filt
          have hratio_lim : Tendsto
              (fun n ↦ ((k n : ℝ) / ((k n - c_F : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
              atTop (𝓝 (1 : ℝ)) := by
            have hbase : Tendsto (fun n ↦ (k n : ℝ) / ((k n - c_F : ℕ) : ℝ)) atTop (𝓝 1) := by
              have hinv : Tendsto (fun n ↦ 1 - (c_F : ℝ) / (k n : ℝ)) atTop (𝓝 (1 - 0)) :=
                tendsto_const_nhds.sub
                  (tendsto_const_nhds.div_atTop
                    (tendsto_natCast_atTop_atTop.comp hk_tendsto))
              rw [sub_zero] at hinv
              have hinv' : Tendsto (fun n ↦ (1 - (c_F : ℝ) / (k n : ℝ))⁻¹) atTop (𝓝 1⁻¹) :=
                hinv.inv₀ one_ne_zero
              rw [inv_one] at hinv'
              refine hinv'.congr' ?_
              filter_upwards [hk_tendsto.eventually_ge_atTop (c_F + 1)] with n hn
              have hkn_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hsub_ne : ((k n - c_F : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hcast : ((k n - c_F : ℕ) : ℝ) = (k n : ℝ) - (c_F : ℝ) :=
                Nat.cast_sub (by omega)
              rw [hcast] at hsub_ne ⊢
              field_simp [hkn_ne, hsub_ne]
            have hpow :=
              (continuousAt_id.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp
                hbase
            simpa [Function.comp_def] using hpow
          -- Combine numerator, denominator, and ratio limits in `ℝ`.
          have hreal_lim : Tendsto
              (fun n ↦ W_F * PaperLib.listNatConv p L_F (k n - c_F) / p j (k n))
              atTop
              (𝓝 ((multitypeRightPerronVec ζ j)⁻¹ *
                (∑ u ∈ F.vertices.attach.filter (fun u ↦ u.1.length = R),
                  multitypeRightPerronVec ζ (F.vertexType u.1 u.2)) * W_F)) := by
            have hden_ne : C * multitypeRightPerronVec ζ j ≠ 0 :=
              (mul_pos hC_pos (hr_pos j)).ne'
            have hcomb := ((hratio_lim.mul hnum_lim).div hden_lim hden_ne).const_mul W_F
            have hlim_eq : W_F * (1 * (L_F.map (fun i ↦ C * multitypeRightPerronVec ζ i)).sum /
                  (C * multitypeRightPerronVec ζ j)) =
                (multitypeRightPerronVec ζ j)⁻¹ *
                  (∑ u ∈ F.vertices.attach.filter (fun u ↦ u.1.length = R),
                    multitypeRightPerronVec ζ (F.vertexType u.1 u.2)) * W_F := by
              rw [one_mul, PaperLib.sum_map_treeFrontierTypes R F
                (fun i ↦ C * multitypeRightPerronVec ζ i), ← Finset.mul_sum]
              have hC_ne : C ≠ 0 := hC_pos.ne'
              have hrj_ne : multitypeRightPerronVec ζ j ≠ 0 := (hr_pos j).ne'
              field_simp [hC_ne, hrj_ne]
            rw [hlim_eq] at hcomb
            refine hcomb.congr' ?_
            filter_upwards [hk_tendsto.eventually_ge_atTop (c_F + 1)] with n hn
            simp only [Pi.div_apply]
            have hsub_pos : (0 : ℝ) < ((k n - c_F : ℕ) : ℝ) := by
              exact_mod_cast (show 0 < k n - c_F by omega)
            have hkn_pos' : (0 : ℝ) < (k n : ℝ) := by
              exact_mod_cast (show 0 < k n by omega)
            have hpow_sub_ne : ((k n - c_F : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
              (Real.rpow_pos_of_pos hsub_pos _).ne'
            have hpow_kn_ne : (k n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
              (Real.rpow_pos_of_pos hkn_pos' _).ne'
            have hpj_ne : p j (k n) ≠ 0 := (hp_kn_pos n).ne'
            rw [Real.div_rpow hkn_pos'.le hsub_pos.le]
            field_simp [hpow_sub_ne, hpow_kn_ne, hpj_ne]
          -- Lift the real limit to `ℝ≥0∞` via `ENNReal.continuous_ofReal`.
          have henn_lim := (ENNReal.continuous_ofReal.tendsto _).comp hreal_lim
          refine henn_lim.congr' ?_
          filter_upwards [hk_tendsto.eventually_ge_atTop c_F] with n hn
          simp only [Function.comp_apply, hn, ↓reduceIte]
          rw [ENNReal.ofReal_div_of_pos (hp_kn_pos n), div_eq_mul_inv, mul_comm]
    · -- Case `F.depth ≤ R` and `F.rootType ≠ j`: both measures assign `0`.
      have hcond0 : ∀ n, conditionedMultitypeBGWMeasure ζ γ j (k n)
          {T | truncTree R T = F} = 0 := fun n ↦ by
        classical
        rw [conditionedMultitypeBGWMeasure_def, cond_apply' (measurableSet_truncTree_eq R F)]
        have hset : ({T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = k n} ∩
            {T : MultitypePlaneTree ι | truncTree R T = F}) =
            {T : MultitypePlaneTree ι | ∃ G : FiniteMultitypeTree ι,
              G.toMultitypePlaneTree = T ∧
              truncTree R G.toMultitypePlaneTree = F ∧ ∑ i : ι, γ i * G.typeCount i = k n} := by
          ext T
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
            MultitypePlaneTree.isFinite_iff_exists_finiteMultitypeTree]
          constructor
          · rintro ⟨⟨⟨G, rfl⟩, hq⟩, htr⟩
            exact ⟨G, rfl, htr, by simpa using hq⟩
          · rintro ⟨G, rfl, htr, hq⟩
            exact ⟨⟨⟨G, rfl⟩, by simpa using hq⟩, htr⟩
        rw [hset, multitypeBGWMeasure_setOf_finite_eq_tsum]
        have htsum0 : (∑' G : FiniteMultitypeTree ι,
            if G.rootType = j ∧
                truncTree R G.toMultitypePlaneTree = F ∧ ∑ i : ι, γ i * G.typeCount i = k n
            then treeWeight ζ G else 0) = 0 := by
          refine tsum_eq_zero_iff.mpr fun G ↦ ?_
          split_ifs with h
          · exfalso; apply hroot
            have hrt := congrArg FiniteMultitypeTree.rootType h.2.1
            simpa [h.1] using hrt.symm
          · rfl
        rw [htsum0, mul_zero]
      have hkest0 : kestenTreeMeasure ζ hcrit hirr j {T | truncTree R T = F} = 0 := by
        have hroot_ae : ∀ᵐ T ∂kestenTreeMeasure ζ hcrit hirr j, T.rootType = j := by
          rw [kestenTreeMeasure_def, ae_map_iff (measurable_buildKestenTree j).aemeasurable]
          · exact .of_forall fun p ↦ rootType_buildKestenTree j p.1 p.2
          · have heq : {T : MultitypePlaneTree ι | T.rootType = j} =
                (fun T : MultitypePlaneTree ι ↦ T.label []) ⁻¹' {some j} := by
              ext T; simp [MultitypePlaneTree.label_nil]
            rw [heq]
            refine ((measurable_pi_apply []).comp (comap_measurable MultitypePlaneTree.label)) ?_
            simpa using Option.measurableEmbedding_some.measurableSet_image'
              (measurableSet_singleton j)
        have hnull : kestenTreeMeasure ζ hcrit hirr j ({T | T.rootType = j}ᶜ) = 0 := by
          rwa [ae_iff] at hroot_ae
        refine measure_mono_null (fun T hT ↦ ?_) hnull
        change T.rootType ≠ j
        intro hTj
        apply hroot
        have hrt := congrArg FiniteMultitypeTree.rootType hT
        simpa [hTj] using hrt.symm
      simp_rw [hcond0, hkest0]
      exact tendsto_const_nhds
  · -- Case `¬ F.depth ≤ R`: the cylinder event `{T | truncTree R T = F}` is empty.
    have hempty : {T : MultitypePlaneTree ι | truncTree R T = F} = ∅ :=
      Set.eq_empty_of_forall_notMem fun T hT ↦ hdepth (hT ▸ depth_truncTree_le R T)
    simp [hempty]

/-- Real-valued cylinder-probability convergence under Stephenson's multitype local limit theorem.
-/
theorem stephenson_multitype_local_limit_real
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι))
    (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ)
    (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ)
    (γ : ι → ℕ) (hγ : ∃ i : ι, 0 < γ i) (j : ι) (k : ℕ → ℕ)
    (hk_pos : ∀ n, 0 < multitypeBGWMeasure ζ j
      {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = k n})
    (hk_tendsto : Tendsto k atTop atTop) (r : ℕ) (F : FiniteMultitypeTree ι) :
    Tendsto (fun n ↦ (conditionedMultitypeBGWMeasure ζ γ j (k n) {T | truncTree r T = F}).toReal)
      atTop (𝓝 ((kestenTreeMeasure ζ hcrit hirr j {T | truncTree r T = F}).toReal)) :=
  (stephenson_multitype_local_limit ζ hnondeg hcrit hirr hexp γ hγ j k hk_pos
    hk_tendsto).tendsto_real_ball r F

/-- Explicit Perron-eigenvector ball-probability limit under Stephenson's multitype local limit
theorem for finite trees `F` of depth at most `R` and root type `j`. -/
theorem stephenson_multitype_local_limit_exact_ball
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι))
    (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ)
    (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ)
    (γ : ι → ℕ) (hγ : ∃ i : ι, 0 < γ i) (j : ι) (k : ℕ → ℕ)
    (hk_pos : ∀ n, 0 < multitypeBGWMeasure ζ j
      {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = k n})
    (hk_tendsto : Tendsto k atTop atTop) (R : ℕ) (F : FiniteMultitypeTree ι)
    (hdepth : F.depth ≤ R) (hroot : F.rootType = j) :
    Tendsto (fun n ↦ conditionedMultitypeBGWMeasure ζ γ j (k n) {T | truncTree R T = F}) atTop
      (𝓝 (ENNReal.ofReal ((multitypeRightPerronVec ζ j)⁻¹ *
        (∑ u ∈ F.vertices.attach.filter (fun u ↦ u.1.length = R),
          multitypeRightPerronVec ζ (F.vertexType u.1 u.2)) *
        (∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < R),
          (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal)))) := by
  rw [← kestenTreeMeasure_truncTree_eq ζ hcrit hirr j R F hdepth hroot]
  exact (stephenson_multitype_local_limit ζ hnondeg hcrit hirr hexp γ hγ j k hk_pos
    hk_tendsto).tendsto_ball R F

end StephensonPillar

/-! ### 2. Under standard Lean axioms non-vacuity and hypothesis-sharpness witnesses -/

section StandardAxiomsWitnesses

private def oddFinTwoTree : Fin 2 → ℕ → FiniteMultitypeTree (Fin 2)
  | j, 0 => FiniteMultitypeTree.singleVertex j
  | j, n + 1 => FiniteMultitypeTree.ofRootChildren j
      [oddFinTwoTree 0 n, FiniteMultitypeTree.singleVertex 1]

private lemma oddFinTwoTree_rootType (j : Fin 2) (n : ℕ) :
    (oddFinTwoTree j n).rootType = j := by cases n <;> simp [oddFinTwoTree]

private lemma oddFinTwoTree_sum_typeCount (j : Fin 2) (n : ℕ) :
    ∑ i : Fin 2, (oddFinTwoTree j n).typeCount i = 2 * n + 1 := by
  induction n generalizing j with
  | zero => fin_cases j <;> simp [oddFinTwoTree]
  | succ n ih =>
    simp only [oddFinTwoTree, FiniteMultitypeTree.typeCount_ofRootChildren, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_add_distrib]
    have h0 : (∑ i : Fin 2, if j = i then 1 else 0) = 1 := by fin_cases j <;> simp
    have h1 : (∑ i : Fin 2, (FiniteMultitypeTree.singleVertex (1 : Fin 2)).typeCount i) = 1 := by
      simp
    rw [h0, ih 0, h1]; omega

private lemma oddFinTwoTree_treeWeight_pos (j : Fin 2) (n : ℕ) :
    0 < treeWeight finTwoBalancedMultitype (oddFinTwoTree j n) := by
  induction n generalizing j with
  | zero => simp [oddFinTwoTree]
  | succ n ih =>
    simp only [oddFinTwoTree, treeWeight_ofRootChildren, List.map_cons, List.map_nil,
      oddFinTwoTree_rootType, FiniteMultitypeTree.rootType_singleVertex, List.prod_cons,
      List.prod_nil, mul_one, treeWeight_singleVertex]
    have h1 : finTwoBalancedMultitype j [0, 1] ≠ 0 := by simp
    have h2 : finTwoBalancedMultitype 1 [] ≠ 0 := by simp
    exact ENNReal.mul_pos h1 (ENNReal.mul_pos (ih 0).ne' h2).ne'

/-- Positive base-case and joint non-vacuity witness (proved under standard Lean axioms):
`finTwoBalancedMultitype` satisfies all hypotheses of `stephenson_multitype_local_limit`
(including positive finite-tree probabilities on all odd sizes $2n + 1$), with canonical Perron
vector $r = (1/2, 1/2)$, size-biased offspring law putting mass $0$ on `[]` and $1$ on `[0, 1]`,
and `kestenTreeMeasure` assigning mass $1$ to the depth-1 tree with children `[0, 1]`. -/
theorem finTwoBalancedMultitype_kesten_witness :
    IsNondegenerateMultitype finTwoBalancedMultitype ∧
      HasSmallExpMomentsMultitype finTwoBalancedMultitype ∧
      ∃ (hcrit : IsCriticalMultitype finTwoBalancedMultitype)
        (hirr : IsIrreducibleMultitype finTwoBalancedMultitype),
        (multitypeRightPerronVec finTwoBalancedMultitype = fun _ ↦ (1 / 2 : ℝ)) ∧
        (∀ j : Fin 2,
          kestenBiasedOffspring finTwoBalancedMultitype
            (multitypeRightPerronVec finTwoBalancedMultitype)
            (multitypeRightPerronVec_pos_of_isCritical hcrit hirr)
            ((isCriticalMultitype_iff _).mp hcrit).1
            (multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr)
            j [] = 0 ∧
          kestenBiasedOffspring finTwoBalancedMultitype
            (multitypeRightPerronVec finTwoBalancedMultitype)
            (multitypeRightPerronVec_pos_of_isCritical hcrit hirr)
            ((isCriticalMultitype_iff _).mp hcrit).1
            (multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr)
            j [0, 1] = 1) ∧
        (∀ j : Fin 2,
          kestenTreeMeasure finTwoBalancedMultitype hcrit hirr j
            {T | truncTree 1 T = FiniteMultitypeTree.ofRootChildren j
              [FiniteMultitypeTree.singleVertex 0, FiniteMultitypeTree.singleVertex 1]} = 1) ∧
        (∀ (j : Fin 2) (n : ℕ), 0 < multitypeBGWMeasure finTwoBalancedMultitype j
          {T : MultitypePlaneTree (Fin 2) |
            T.IsFinite ∧ ∑ i : Fin 2, 1 * T.typeCount i = 2 * n + 1}) := by
  obtain ⟨hnondeg, hcrit, hirr, hexp⟩ := finTwoBalancedMultitype_properties.1
  have hsupp (i : Fin 2) {w : List (Fin 2)}
      (hw : w ∉ ({[0, 1], []} : Finset (List (Fin 2)))) : finTwoBalancedMultitype i w = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; simp [hw.1, hw.2]
  have hM (i j : Fin 2) : multitypeMeanMatrix finTwoBalancedMultitype i j = 1 / 2 := by
    rw [multitypeMeanMatrix_apply,
      tsum_eq_sum (s := {[0, 1], []}) fun w hw ↦ by simp [hsupp i hw],
      Finset.sum_pair (by decide)]
    fin_cases j <;> simp
  have hr_eq : multitypeRightPerronVec finTwoBalancedMultitype = fun _ ↦ (1 / 2 : ℝ) := by
    refine (eq_multitypeRightPerronVec_of_pos_of_sum_eq_one hirr
      ((isCriticalMultitype_iff _).mp hcrit).1 (fun _ ↦ by norm_num) (by simp) (μ := 1) ?_).symm
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rw [hM i 0, hM i 1]; norm_num
  refine ⟨hnondeg, hexp, hcrit, hirr, hr_eq,
    fun j ↦ ⟨kestenBiasedOffspring_nil _ _ _ _ _ j, ?_⟩, fun j ↦ ?_, fun j n ↦ ?_⟩
  · simp only [Fin.isValue, hr_eq, kestenBiasedOffspring_apply, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, finTwoBalancedMultitype_apply, reduceCtorEq,
      or_false, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.ofReal_eq_one]
    norm_num
  · let F := FiniteMultitypeTree.ofRootChildren j
      [FiniteMultitypeTree.singleVertex 0, FiniteMultitypeTree.singleVertex 1]
    have hdepth : F.depth ≤ 1 := by
      rw [FiniteMultitypeTree.depth_def]; refine Finset.sup_le fun u hu ↦ ?_
      cases u with
      | nil => simp
      | cons k rest =>
        rw [FiniteMultitypeTree.vertices_ofRootChildren] at hu
        simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion, Finset.mem_univ,
          true_and, false_or] at hu
        rcases hu with ⟨idx, hu⟩
        fin_cases idx <;> simp_all [FiniteMultitypeTree.vertices_singleVertex]
    rw [kestenTreeMeasure_truncTree_eq finTwoBalancedMultitype hcrit hirr j 1 F hdepth
      (by simp [F])]
    have hfilt1 : F.vertices.attach.filter (fun u ↦ u.1.length = 1) =
        {⟨[0], by simp [F]⟩, ⟨[1], by simp [F]⟩} := by
      ext ⟨u, hu⟩; cases u with
      | nil => simp
      | cons k rest =>
        cases rest with
        | nil =>
          simp only [Finset.mem_filter, Finset.mem_attach, List.length_cons, List.length_nil,
            zero_add, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, List.cons.injEq,
            and_true]
          refine ⟨fun _ ↦ ?_, fun hk ↦ by rcases hk with rfl | rfl <;> simp⟩
          rw [FiniteMultitypeTree.cons_mem_vertices_ofRootChildren] at hu
          rcases hu with ⟨hk_lt, _⟩
          have : k < 2 := by simpa [F] using hk_lt
          omega
        | cons _ _ => simp
    have hfilt0 : F.vertices.attach.filter (fun v ↦ v.1.length < 1) =
        {⟨[], F.nil_mem⟩} := by ext ⟨v, hv⟩; cases v <;> simp
    rw [hfilt1, hfilt0, Finset.sum_pair (by simp), Finset.prod_singleton, hr_eq]
    have hch : F.childrenTypes [] = [0, 1] := by simp [F]
    have hvt : F.vertexType [] F.nil_mem = j := by simp [F]
    rw [hvt, hch]
    simp only [Fin.isValue, finTwoBalancedMultitype_apply, reduceCtorEq, or_false, ↓reduceIte,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.ofReal_eq_one]
    norm_num
  · have hsub : {(oddFinTwoTree j n).toMultitypePlaneTree} ⊆
        {T : MultitypePlaneTree (Fin 2) |
          T.IsFinite ∧ ∑ i : Fin 2, 1 * T.typeCount i = 2 * n + 1} := by
      rintro T rfl
      exact ⟨(oddFinTwoTree j n).isFinite_toMultitypePlaneTree, by
        simpa using oddFinTwoTree_sum_typeCount j n⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [multitypeBGWMeasure_singleton_finite, ite_eq_left (oddFinTwoTree_rootType j n)]
    exact oddFinTwoTree_treeWeight_pos j n

/-- Hypothesis-sharpness counterexample for dropping `hnondeg`: `fun _ : Fin 1 ↦ PMF.pure [0]`
is critical, irreducible, and has small exponential moments, yet assigns probability $0$ to all
finite trees, so its conditioned BGW measures vanish identically and cannot converge locally to the
probability measure `kestenTreeMeasure`. -/
theorem not_tendstoLocalTree_degenerate_single_type :
    let ζ : Fin 1 → PMF (List (Fin 1)) := fun _ ↦ PMF.pure [0]
    ∃ (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ),
      HasSmallExpMomentsMultitype ζ ∧ ¬ IsNondegenerateMultitype ζ ∧
      (∀ (γ : Fin 1 → ℕ) (q : ℕ), conditionedMultitypeBGWMeasure ζ γ 0 q = 0) ∧
      ¬ TendstoLocalTree (fun n ↦ conditionedMultitypeBGWMeasure ζ (fun _ ↦ 1) 0 n)
        (kestenTreeMeasure ζ hcrit hirr 0) := by
  intro ζ
  have hexp : HasSmallExpMomentsMultitype ζ :=
    (hasSmallExpMomentsMultitype_iff _).mpr ⟨2, by norm_num, fun _ ↦
      summable_of_ne_finset_zero (s := {[0]}) fun w hw ↦ by
        simp only [Finset.mem_singleton] at hw; simp [ζ, PMF.pure_apply_of_ne _ _ hw]⟩
  have hM : multitypeMeanMatrix ζ = 1 := by
    ext a b; fin_cases a; fin_cases b
    rw [multitypeMeanMatrix_apply,
      tsum_eq_single [0] fun w hw ↦ by simp [ζ, PMF.pure_apply_of_ne _ _ hw]]
    simp [ζ]
  have hirr : IsIrreducibleMultitype ζ := by
    rw [isIrreducibleMultitype_iff_exists_pow_pos]
    intro a b; fin_cases a; fin_cases b; refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, multitypeIncidenceMatrix_pos_iff]
    exact ⟨[0], by simp, by simp [ζ]⟩
  have hcrit : IsCriticalMultitype ζ := by
    refine (isCriticalMultitype_iff _).mpr ⟨hexp.summable_multitypeMeanMatrix,
      Matrix.perronRoot_eq_of_isIrreducible_mulVec
        (hirr.isIrreducible_multitypeMeanMatrix hexp.summable_multitypeMeanMatrix)
        zero_le_one (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_⟩
    rw [hM]; simp
  have hnot_nondeg : ¬ IsNondegenerateMultitype ζ := by
    rw [isNondegenerateMultitype_iff]; rintro ⟨_, w, hlen, hw⟩
    rw [PMF.pure_apply] at hw
    split_ifs at hw with heq
    · subst heq; simp at hlen
    · exact hw rfl
  have hzero_wt (F : FiniteMultitypeTree (Fin 1)) : treeWeight ζ F = 0 := by
    obtain ⟨u_max, hu_mem, hu_max⟩ := F.vertices.exists_max_image List.length ⟨[], F.nil_mem⟩
    have hout0 : F.outdegree u_max = 0 := by
      rw [F.outdegree_eq_iff]; intro i
      exact ⟨fun hi ↦ by have hle := hu_max (u_max ++ [i]) hi; simp at hle, fun hi ↦ by omega⟩
    have hch_nil : F.childrenTypes u_max = [] := by
      rw [← List.length_eq_zero_iff, F.length_childrenTypes, hout0]
    rw [treeWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_attach F.vertices ⟨u_max, hu_mem⟩) ?_
    rw [hch_nil]; simp [ζ]
  have hcond_zero (γ : Fin 1 → ℕ) (q : ℕ) : conditionedMultitypeBGWMeasure ζ γ 0 q = 0 := by
    rw [conditionedMultitypeBGWMeasure_def, cond_eq_zero]; right
    have heq : {T : MultitypePlaneTree (Fin 1) |
          T.IsFinite ∧ ∑ i : Fin 1, γ i * T.typeCount i = q} =
        {T | ∃ F : FiniteMultitypeTree (Fin 1), F.toMultitypePlaneTree = T ∧
          ∑ i : Fin 1, γ i * F.typeCount i = q} := by
      ext T
      simp only [Set.mem_ofPred_eq, MultitypePlaneTree.isFinite_iff_exists_finiteMultitypeTree]
      exact ⟨fun ⟨⟨F, hF⟩, hq⟩ ↦ ⟨F, hF, by subst hF; simpa using hq⟩,
        fun ⟨F, hF, hq⟩ ↦ ⟨⟨F, hF⟩, by subst hF; simpa using hq⟩⟩
    rw [heq, multitypeBGWMeasure_setOf_finite_eq_tsum]
    simp_rw [hzero_wt, ite_self, tsum_zero]
  refine ⟨hcrit, hirr, hexp, hnot_nondeg, hcond_zero, fun hlim ↦ ?_⟩
  have ht := hlim.tendsto_ball 0 (FiniteMultitypeTree.singleVertex 0)
  simp_rw [hcond_zero] at ht
  have h1 : kestenTreeMeasure ζ hcrit hirr 0
      {T | truncTree 0 T = FiniteMultitypeTree.singleVertex 0} = 1 := by
    rw [kestenTreeMeasure_truncTree_eq ζ hcrit hirr 0 0 (FiniteMultitypeTree.singleVertex 0)
      (by simp) (by simp)]
    have hfilt0 : (FiniteMultitypeTree.singleVertex (0 : Fin 1)).vertices.attach.filter
        (fun u ↦ u.1.length = 0) =
        {⟨[], (FiniteMultitypeTree.singleVertex 0).nil_mem⟩} := by ext ⟨u, hu⟩; cases u <;> simp
    have hfiltlt : (FiniteMultitypeTree.singleVertex (0 : Fin 1)).vertices.attach.filter
        (fun v ↦ v.1.length < 0) = ∅ := by ext ⟨v, hv⟩; simp
    rw [hfilt0, hfiltlt, Finset.sum_singleton, Finset.prod_empty, mul_one]
    have hvt : (FiniteMultitypeTree.singleVertex (0 : Fin 1)).vertexType ([] : List ℕ)
        (FiniteMultitypeTree.singleVertex (0 : Fin 1)).nil_mem = 0 := by simp
    rw [hvt, inv_mul_cancel₀ (multitypeRightPerronVec_pos_of_isCritical hcrit hirr 0).ne',
      ENNReal.ofReal_one]
  rw [h1] at ht; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Hypothesis-sharpness counterexample for dropping `hk_tendsto`: on `finTwoBalancedMultitype`,
all structural hypotheses (`hnondeg`, `hcrit`, `hirr`, `hexp`, `hγ`, `hk_pos`) hold for the
constant sequence `k n = 1`, yet the conditioned BGW measures assign mass $1$ to
`truncTree 1 T = singleVertex 0` whereas `kestenTreeMeasure` assigns mass $0$. -/
theorem not_tendstoLocalTree_finTwoBalanced_const :
    IsNondegenerateMultitype finTwoBalancedMultitype ∧
      HasSmallExpMomentsMultitype finTwoBalancedMultitype ∧
      ∃ (hcrit : IsCriticalMultitype finTwoBalancedMultitype)
        (hirr : IsIrreducibleMultitype finTwoBalancedMultitype),
        (0 < multitypeBGWMeasure finTwoBalancedMultitype 0
          {T : MultitypePlaneTree (Fin 2) | T.IsFinite ∧ ∑ i : Fin 2, 1 * T.typeCount i = 1}) ∧
        ¬ TendstoLocalTree (fun _ ↦ conditionedMultitypeBGWMeasure finTwoBalancedMultitype
          (fun _ ↦ 1) 0 1) (kestenTreeMeasure finTwoBalancedMultitype hcrit hirr 0) := by
  obtain ⟨hnondeg, hexp, hcrit, hirr, _, _, _, hk_pos⟩ :=
    finTwoBalancedMultitype_kesten_witness
  have hpos : 0 < multitypeBGWMeasure finTwoBalancedMultitype 0
      {T : MultitypePlaneTree (Fin 2) | T.IsFinite ∧ ∑ i : Fin 2, 1 * T.typeCount i = 1} := by
    simpa only [Nat.mul_zero, zero_add] using hk_pos 0 0
  refine ⟨hnondeg, hexp, hcrit, hirr, hpos, fun hlim ↦ ?_⟩
  let S : Set (MultitypePlaneTree (Fin 2)) :=
    {T | T.IsFinite ∧ ∑ i : Fin 2, 1 * T.typeCount i = 1}
  let F0 := FiniteMultitypeTree.singleVertex (0 : Fin 2)
  have hroot_ae : ∀ᵐ T ∂multitypeBGWMeasure finTwoBalancedMultitype 0, T.rootType = 0 := by
    rw [multitypeBGWMeasure_def, ae_map_iff (measurable_buildMultitypeTree 0).aemeasurable]
    · exact .of_forall fun ω ↦ rootType_buildMultitypeTree 0 ω
    · have heq : {T : MultitypePlaneTree (Fin 2) | T.rootType = 0} =
          (fun T : MultitypePlaneTree (Fin 2) ↦ T.label []) ⁻¹' {some 0} := by
        ext T; simp [MultitypePlaneTree.label_nil]
      rw [heq]
      refine ((measurable_pi_apply []).comp (comap_measurable MultitypePlaneTree.label)) ?_
      simpa using Option.measurableEmbedding_some.measurableSet_image' (measurableSet_singleton 0)
  have hS_sub : S ∩ {T | T.rootType = 0} ⊆ {T | truncTree 1 T = F0} := by
    rintro T ⟨⟨hfin, hcnt⟩, hroot⟩
    change T.rootType = 0 at hroot
    obtain ⟨F, rfl⟩ := T.isFinite_iff_exists_finiteMultitypeTree.mp hfin
    rw [F.rootType_toMultitypePlaneTree] at hroot
    have hcard : F.vertices.card = 1 := by
      have hsum_eq : (∑ i : Fin 2, F.typeCount i) = F.vertices.card := by
        simp_rw [FiniteMultitypeTree.typeCount_def]
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun ⟨_, hu, _⟩ ↦ hu,
            fun hu ↦ ⟨F.vertexType u hu, hu, F.label_eq_some_vertexType hu⟩⟩
        · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hij (Option.some.inj (h1.2.symm.trans h2.2))
      simp only [one_mul, FiniteMultitypeTree.typeCount_toMultitypePlaneTree] at hcnt
      exact hsum_eq.symm.trans hcnt
    have hF_vert : F.vertices = {[]} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr F.nil_mem) (by simp [hcard])).symm
    have hFeq : F = F0 := by
      apply FiniteMultitypeTree.ext; intro u; cases u with
      | nil => simp [F.label_nil, hroot, F0]
      | cons _ _ =>
        rw [FiniteMultitypeTree.label_singleVertex_cons, F.label_eq_none_iff, hF_vert]; simp
    subst hFeq; simp [F0]
  have hcond1 : conditionedMultitypeBGWMeasure finTwoBalancedMultitype (fun _ ↦ 1) 0 1
      {T | truncTree 1 T = F0} = 1 := by
    rw [conditionedMultitypeBGWMeasure_def, cond_apply' (measurableSet_truncTree_eq 1 F0)]
    have hinter : multitypeBGWMeasure finTwoBalancedMultitype 0 (S ∩ {T | truncTree 1 T = F0}) =
        multitypeBGWMeasure finTwoBalancedMultitype 0 S := by
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      have hnull : multitypeBGWMeasure finTwoBalancedMultitype 0 ({T | T.rootType = 0}ᶜ) = 0 := by
        rwa [ae_iff] at hroot_ae
      rw [← measure_inter_conull hnull]
      exact measure_mono fun T ⟨hTS, hTr⟩ ↦ ⟨hTS, hS_sub ⟨hTS, hTr⟩⟩
    change (multitypeBGWMeasure finTwoBalancedMultitype 0 S)⁻¹ *
      multitypeBGWMeasure finTwoBalancedMultitype 0 (S ∩ {T | truncTree 1 T = F0}) = 1
    rw [hinter, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]
  have hk0 : kestenTreeMeasure finTwoBalancedMultitype hcrit hirr 0
      {T | truncTree 1 T = F0} = 0 := by
    rw [kestenTreeMeasure_truncTree_eq finTwoBalancedMultitype hcrit hirr 0 1 F0 (by simp [F0])
      (by simp [F0])]
    have hfilt1 : F0.vertices.attach.filter (fun u ↦ u.1.length = 1) = ∅ := by
      ext ⟨u, hu⟩; have hu' : u = [] := by simpa [F0] using hu
      subst hu'; simp
    simp [F0, hfilt1]
  have ht := hlim.tendsto_ball 1 F0
  simp_rw [hcond1, hk0] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end StandardAxiomsWitnesses

end ProbabilityTheory
