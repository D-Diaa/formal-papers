module

public import PaperLib.Computability.Weihrauch.Problem.Basic
public import PaperLib.Computability.Weihrauch.Problem.Defs

/-!
# Finite and Infinite Parallelization Operators on Weihrauch Degrees

Order-theoretic and algebraic laws of finite parallelization `Weihrauch.Problem.finParallel` (`P*`)
and countable infinite parallelization `Weihrauch.Problem.infParallel` (`P̂`) under continuous
Weihrauch reducibility `WeihrauchLe` (`≤_W`) and strong Weihrauch reducibility `StrongWeihrauchLe`
(`≤_{sW}`), the binary-product characterization `P ≡_W P* ↔ P ≡_W P × P` of finite
parallelizability `Weihrauch.Problem.IsFinitelyParallelizable` on nonempty domains, and the
separation between `idBaire` (finitely parallelizable) and `lpo` (`LPO <_W LPO × LPO` and
`LPO <_W LPO*`), proved under standard Lean axioms.

## Main declarations

- `Weihrauch.Problem.strongWeihrauchLe_finParallel`, `Weihrauch.Problem.weihrauchLe_finParallel`,
  `Weihrauch.Problem.strongWeihrauchLe_prod_finParallel`,
  `Weihrauch.Problem.weihrauchLe_prod_finParallel`,
  `Weihrauch.Problem.StrongWeihrauchLe.finParallel`, `Weihrauch.Problem.WeihrauchLe.finParallel`,
  `Weihrauch.Problem.StrongWeihrauchEquiv.finParallel`,
  `Weihrauch.Problem.WeihrauchEquiv.finParallel`:
  unconditional embeddings `P ≤_{sW} P*` and `P × P ≤_{sW} P*` and monotonicity and congruence
  of `finParallel` under `StrongWeihrauchLe`, `WeihrauchLe`, `StrongWeihrauchEquiv`, and
  `WeihrauchEquiv`.
- `Weihrauch.Problem.strongWeihrauchLe_prod_self`, `Weihrauch.Problem.weihrauchLe_prod_self`,
  `Weihrauch.Problem.finParallel_weihrauchLe_of_prod_weihrauchLe`,
  `Weihrauch.Problem.isFinitelyParallelizable_iff_weihrauchEquiv_prod`,
  `Weihrauch.Problem.WeihrauchEquiv.isFinitelyParallelizable_iff`: diagonal embedding
  `P ≤_{sW} P × P`, binary-product characterization of `IsFinitelyParallelizable` when
  `P.dom.Nonempty`, and invariance of `IsFinitelyParallelizable` under `WeihrauchEquiv`.
- `Weihrauch.Problem.isFinitelyParallelizable_idBaire`,
  `Weihrauch.Problem.not_lpo_prod_lpo_weihrauchLe_lpo`,
  `Weihrauch.Problem.lpo_weihrauchLt_lpo_prod_lpo`,
  `Weihrauch.Problem.lpo_strongWeihrauchLt_lpo_prod_lpo`,
  `Weihrauch.Problem.not_isFinitelyParallelizable_lpo`,
  `Weihrauch.Problem.lpo_weihrauchLt_finParallel_lpo`: finite parallelizability of `idBaire` and
  non-parallelizability of `lpo` (`LPO × LPO ≰_W LPO`, `LPO <_W LPO × LPO`, `LPO <_{sW} LPO × LPO`,
  and `LPO <_W LPO*`).
- `Weihrauch.Problem.strongWeihrauchLe_infParallel`, `Weihrauch.Problem.weihrauchLe_infParallel`,
  `Weihrauch.Problem.StrongWeihrauchLe.infParallel`, `Weihrauch.Problem.WeihrauchLe.infParallel`,
  `Weihrauch.Problem.StrongWeihrauchEquiv.infParallel`,
  `Weihrauch.Problem.WeihrauchEquiv.infParallel`,
  `Weihrauch.Problem.finParallel_weihrauchLe_infParallel`,
  `Weihrauch.Problem.infParallel_prod_strongWeihrauchLe_infParallel`,
  `Weihrauch.Problem.infParallel_prod_weihrauchLe_infParallel`,
  `Weihrauch.Problem.isFinitelyParallelizable_infParallel`,
  `Weihrauch.Problem.strongWeihrauchLe_infParallel_infParallel`,
  `Weihrauch.Problem.infParallel_infParallel_strongWeihrauchLe`,
  `Weihrauch.Problem.infParallel_infParallel_strongWeihrauchEquiv`,
  `Weihrauch.Problem.infParallel_infParallel_weihrauchEquiv`:
  embedding `P ≤_{sW} P̂` on nonempty domains, monotonicity and congruence of `infParallel`,
  the finite-to-infinite embedding `P* ≤_W P̂`, binary-product absorption `P̂ × P̂ ≤_{sW} P̂`,
  finite parallelizability of `P̂`, and unconditional idempotence `P̂̂ ≡_{sW} P̂`.
-/

public section
namespace Weihrauch.Problem
section FiniteParallelization
variable {X Y Z W : Type*}
/-- Every bundled problem `P` strongly Weihrauch reduces to its finite parallelization
`P.finParallel` (`P ≤_{sW} P*`) via length-`1` tuples. -/
theorem strongWeihrauchLe_finParallel (P : Problem X Y) : P.StrongWeihrauchLe P.finParallel := by
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ prependNat 1 (pairSeq fun _ ↦ u)
  refine ⟨K, fun v ↦ unpairSeq (tailSeq v) 0, ((continuous_prependNat 1).comp
      (continuous_pairSeq.comp (continuous_pi fun _ ↦ continuous_id))).continuousOn,
    fun u hu ↦ mem_finParallel_realizerDom_iff.mpr fun _ ↦ by simpa [K] using hu,
    (((continuous_apply 0).comp continuous_unpairSeq).comp continuous_tailSeq).continuousOn,
    fun u x z v w hu _ hz hv hw ↦ ?_⟩
  simp only [K, finParallel_ρX, finParallel_ρY, Representation.isName_finTupleSigma_iff,
    prependNat_zero, tailSeq_prependNat, unpairSeq_pairSeq] at hz hv
  simp only [finParallel_toMultifunction, Multifunction.mem_finParallel_iff] at hw
  have h0z : 0 < z.1 := hz.1 ▸ Nat.zero_lt_one
  have h0w : 0 < w.1 := (hw.1.trans hz.1) ▸ Nat.zero_lt_one
  exact ⟨w.2 ⟨0, h0w⟩, (hz.2 ⟨0, h0z⟩).unique hu ▸ hw.2 0 h0z h0w, hv.2 ⟨0, h0w⟩⟩

/-- Every bundled problem `P` continuously Weihrauch reduces to its finite parallelization
`P.finParallel` (`P ≤_W P*`). -/
theorem weihrauchLe_finParallel (P : Problem X Y) : P.WeihrauchLe P.finParallel :=
  (strongWeihrauchLe_finParallel P).weihrauchLe

/-- The binary product `P.prod P` strongly Weihrauch reduces to `P.finParallel`
(`P × P ≤_{sW} P*`) via length-`2` tuples. -/
theorem strongWeihrauchLe_prod_finParallel (P : Problem X Y) :
    (P.prod P).StrongWeihrauchLe P.finParallel := by
  let K := fun w ↦ prependNat 2 (pairSeq fun k ↦ if k = 0 then evenSubseq w else oddSubseq w)
  let H := fun v ↦ interleaveSeq (unpairSeq (tailSeq v) 0) (unpairSeq (tailSeq v) 1)
  have hK_c : Continuous K := (continuous_prependNat 2).comp (continuous_pairSeq.comp
    (continuous_pi fun k ↦ by by_cases hk : k = 0 <;> simp [hk, continuous_evenSubseq,
      continuous_oddSubseq]))
  have hH_c : Continuous H := continuous_interleaveSeq.comp
    ((((continuous_apply 0).comp continuous_unpairSeq).comp continuous_tailSeq).prodMk
      (((continuous_apply 1).comp continuous_unpairSeq).comp continuous_tailSeq))
  refine ⟨K, H, hK_c.continuousOn, fun w hw ↦ ?_, hH_c.continuousOn,
    fun w p z v q hw _ hz hv hq ↦ ?_⟩
  · rcases mem_prod_realizerDom_iff.mp hw with ⟨hw₀, hw₁⟩
    exact mem_finParallel_realizerDom_iff.mpr fun i ↦
      (eq_or_ne i.1 0).elim (fun h0 ↦ by simpa [K, h0] using hw₀)
        (fun h1 ↦ by simpa [K, h1] using hw₁)
  · simp only [prod_ρX, Representation.isName_prod_iff] at hw
    simp only [K, finParallel_ρX, finParallel_ρY, Representation.isName_finTupleSigma_iff,
      prependNat_zero, tailSeq_prependNat, unpairSeq_pairSeq] at hz hv
    simp only [finParallel_toMultifunction, Multifunction.mem_finParallel_iff] at hq
    have h0z : 0 < z.1 := hz.1 ▸ Nat.zero_lt_succ 1; have h1z : 1 < z.1 := hz.1 ▸ Nat.lt_succ_self 1
    have h0q : 0 < q.1 := (hq.1.trans hz.1) ▸ Nat.zero_lt_succ 1
    have h1q : 1 < q.1 := (hq.1.trans hz.1) ▸ Nat.lt_succ_self 1
    have hz0 : z.2 ⟨0, h0z⟩ = p.1 := (by simpa using hz.2 ⟨0, h0z⟩ : P.ρX.IsName _ _).unique hw.1
    have hz1 : z.2 ⟨1, h1z⟩ = p.2 := (by simpa using hz.2 ⟨1, h1z⟩ : P.ρX.IsName _ _).unique hw.2
    exact ⟨(q.2 ⟨0, h0q⟩, q.2 ⟨1, h1q⟩), by simp [hz0 ▸ hq.2 0 h0z h0q, hz1 ▸ hq.2 1 h1z h1q],
      by simp [H, hv.2 ⟨0, h0q⟩, hv.2 ⟨1, h1q⟩]⟩

/-- The binary product `P.prod P` continuously Weihrauch reduces to `P.finParallel`
(`P × P ≤_W P*`). -/
theorem weihrauchLe_prod_finParallel (P : Problem X Y) : (P.prod P).WeihrauchLe P.finParallel :=
  (strongWeihrauchLe_prod_finParallel P).weihrauchLe

private def mapFinPre (K : (ℕ → ℕ) → (ℕ → ℕ)) (w : ℕ → ℕ) : ℕ → ℕ :=
  prependNat (w 0) (pairSeq fun i ↦ if i < w 0 then K (unpairSeq (tailSeq w) i) else fun _ ↦ 0)

private lemma continuousOn_dispatch_finTuple {D : Set (ℕ → ℕ)} {c : (ℕ → ℕ) → ℕ} (hc : Continuous c)
    {g : ℕ → (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : ∀ n i, i < n → ContinuousOn (g i) {u : ℕ → ℕ | u ∈ D ∧ c u = n}) :
    ContinuousOn (fun u ↦ prependNat (c u)
      (pairSeq fun i ↦ if i < c u then g i u else fun _ ↦ 0)) D :=
  continuousOn_dispatch_nat hc (f := fun n u ↦ prependNat n
    (pairSeq fun i ↦ if i < n then g i u else fun _ ↦ 0)) fun n ↦
    (continuous_prependNat n).comp_continuousOn
      (continuous_pairSeq.comp_continuousOn (continuousOn_pi.mpr fun i ↦ by
        by_cases hi : i < n <;> simp [hi, hg, continuousOn_const]))

private lemma continuousOn_mapFinPre {Q : Problem X Y} {K : (ℕ → ℕ) → (ℕ → ℕ)}
    (hK_c : ContinuousOn K Q.realizerDom) : ContinuousOn (mapFinPre K) Q.finParallel.realizerDom :=
  continuousOn_dispatch_finTuple (continuous_apply 0) fun _ i hi ↦ hK_c.comp
    (((continuous_apply i).comp continuous_unpairSeq).comp continuous_tailSeq).continuousOn
      fun _ ⟨hw, hlen⟩ ↦ mem_finParallel_realizerDom_iff.mp hw ⟨i, hlen ▸ hi⟩

private lemma mapFinPre_mem_realizerDom {Q : Problem X Y} {P : Problem Z W}
    {K : (ℕ → ℕ) → (ℕ → ℕ)} (hK_d : ∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) :
    ∀ w ∈ Q.finParallel.realizerDom, mapFinPre K w ∈ P.finParallel.realizerDom := fun w hw ↦
  mem_finParallel_realizerDom_iff.mpr fun i ↦ by
    have hi : i.1 < w 0 := i.2
    simpa [mapFinPre, hi] using hK_d _ (mem_finParallel_realizerDom_iff.mp hw ⟨i.1, hi⟩)

private lemma finTuple_step_unpack {P : Problem Z W} {K : (ℕ → ℕ) → (ℕ → ℕ)}
    {w v : ℕ → ℕ} {z : Σ n : ℕ, Fin n → Z} {q : Σ n : ℕ, Fin n → W}
    (hz : P.finParallel.ρX.IsName (mapFinPre K w) z) (hv : P.finParallel.ρY.IsName v q)
    (hq : q ∈ P.finParallel.toMultifunction z) {i : ℕ} (hiw : i < w 0) :
    ∃ (hiz : i < z.1) (hiq : i < q.1), v 0 = w 0 ∧
      P.ρX.IsName (K (unpairSeq (tailSeq w) i)) (z.2 ⟨i, hiz⟩) ∧
      P.ρY.IsName (unpairSeq (tailSeq v) i) (q.2 ⟨i, hiq⟩) ∧
      q.2 ⟨i, hiq⟩ ∈ P.toMultifunction (z.2 ⟨i, hiz⟩) := by
  simp only [mapFinPre, finParallel_ρX, finParallel_ρY, Representation.isName_finTupleSigma_iff,
    prependNat_zero, tailSeq_prependNat, unpairSeq_pairSeq] at hz hv
  simp only [finParallel_toMultifunction, Multifunction.mem_finParallel_iff] at hq
  have hiz : i < z.1 := hz.1 ▸ hiw; have hiq : i < q.1 := (hq.1.trans hz.1) ▸ hiw
  exact ⟨hiz, hiq, hv.1.symm.trans (hq.1.trans hz.1), by simpa [hiw] using hz.2 ⟨i, hiz⟩,
    hv.2 ⟨i, hiq⟩, hq.2 i hiz hiq⟩

/-- Monotonicity of finite parallelization `finParallel` under strong Weihrauch reducibility:
`Q ≤_{sW} P` implies `Q* ≤_{sW} P*`. -/
theorem StrongWeihrauchLe.finParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchLe P) : Q.finParallel.StrongWeihrauchLe P.finParallel := by
  rcases h with ⟨K, H, hK_c, hK_d, hH_c, h_pt⟩
  have h_len : ∀ {w v : ℕ → ℕ} {z : Σ n : ℕ, Fin n → Z} {q : Σ n : ℕ, Fin n → W},
      P.finParallel.ρX.IsName (mapFinPre K w) z → P.finParallel.ρY.IsName v q →
      q ∈ P.finParallel.toMultifunction z → v 0 = w 0 := fun hz hv hq ↦ by
    simp only [mapFinPre, finParallel_ρX, finParallel_ρY, Representation.isName_finTupleSigma_iff,
      prependNat_zero] at hz hv
    simp only [finParallel_toMultifunction, Multifunction.mem_finParallel_iff] at hq
    exact hv.1.symm.trans (hq.1.trans hz.1)
  have hH'_c : ContinuousOn (mapFinPre H)
      (Q.finParallel.strongPostDom P.finParallel (mapFinPre K)) :=
    continuousOn_dispatch_finTuple (continuous_apply 0) fun _ i hi ↦
      hH_c.comp (((continuous_apply i).comp continuous_unpairSeq).comp
        continuous_tailSeq).continuousOn fun v ⟨⟨w, hw, z, q, hz, hv, hq⟩, hv0⟩ ↦ by
          have hiw : i < w 0 := ((h_len hz hv hq).symm.trans hv0) ▸ hi
          rcases finTuple_step_unpack hz hv hq hiw with ⟨hiz, hiq, -, hz_i, hv_i, hq_i⟩
          exact ⟨_, mem_finParallel_realizerDom_iff.mp hw ⟨i, hiw⟩, _, _, hz_i, hv_i, hq_i⟩
  refine ⟨mapFinPre K, mapFinPre H, continuousOn_mapFinPre hK_c, mapFinPre_mem_realizerDom hK_d,
    hH'_c, fun w p z v q hw hp hz hv hq ↦ ?_⟩
  simp only [finParallel_ρX, Representation.isName_finTupleSigma_iff] at hw
  simp only [dom_eq, finParallel_toMultifunction, Multifunction.finParallel_dom] at hp
  have h_each : ∀ i : Fin p.1, ∃ y ∈ Q.toMultifunction (p.2 i),
      Q.ρY.IsName (H (unpairSeq (tailSeq v) i.1)) y := fun i ↦ by
    have hiw : i.1 < w 0 := hw.1 ▸ i.2
    rcases finTuple_step_unpack hz hv hq hiw with ⟨_, _, -, hz_i, hv_i, hq_i⟩
    exact h_pt _ (p.2 i) _ _ _ (hw.2 i) (hp i) hz_i hv_i hq_i
  choose y hy_mem hy_name using h_each
  have hv0 : v 0 = p.1 := (h_len hz hv hq).trans hw.1.symm
  refine ⟨⟨p.1, y⟩, (finParallel_toMultifunction Q).symm ▸
      (Multifunction.mem_finParallel_iff _).mpr ⟨rfl, fun k hk _ ↦ hy_mem ⟨k, hk⟩⟩, ?_⟩
  simp only [mapFinPre, finParallel_ρY, Representation.isName_finTupleSigma_iff,
    prependNat_zero, tailSeq_prependNat, unpairSeq_pairSeq]
  exact ⟨hv0.symm, fun i ↦ by have hiv : i.1 < v 0 := hv0.symm ▸ i.2; simpa [hiv] using hy_name i⟩

/-- Monotonicity of finite parallelization `finParallel` under continuous Weihrauch reducibility:
`Q ≤_W P` implies `Q* ≤_W P*`. -/
theorem WeihrauchLe.finParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.WeihrauchLe P) : Q.finParallel.WeihrauchLe P.finParallel := by
  rcases h with ⟨K, H, hK_c, hK_d, hH_c, h_pt⟩
  let H' : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦ prependNat (evenSubseq s 0) (pairSeq fun i ↦
    if i < evenSubseq s 0 then H (interleaveSeq (unpairSeq (tailSeq (evenSubseq s)) i)
      (unpairSeq (tailSeq (oddSubseq s)) i)) else fun _ ↦ 0)
  have hH'_c : ContinuousOn H' (Q.finParallel.postDom P.finParallel (mapFinPre K)) :=
    continuousOn_dispatch_finTuple ((continuous_apply 0).comp continuous_evenSubseq) fun _ i hi ↦ by
      have h_in : Continuous (fun s : ℕ → ℕ ↦ interleaveSeq (unpairSeq (tailSeq (evenSubseq s)) i)
          (unpairSeq (tailSeq (oddSubseq s)) i)) :=
        continuous_interleaveSeq.comp
          (((((continuous_apply i).comp continuous_unpairSeq).comp continuous_tailSeq).comp
              continuous_evenSubseq).prodMk
            ((((continuous_apply i).comp continuous_unpairSeq).comp continuous_tailSeq).comp
              continuous_oddSubseq))
      refine hH_c.comp h_in.continuousOn fun s ⟨⟨hs_even, z, q, hz, hv, hq⟩, hs0⟩ ↦ ?_
      have hiw : i < evenSubseq s 0 := (by simpa using hs0 : evenSubseq s 0 = _) ▸ hi
      rcases finTuple_step_unpack hz hv hq hiw with ⟨hiz, hiq, -, hz_i, hv_i, hq_i⟩
      simp only [mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨mem_finParallel_realizerDom_iff.mp hs_even ⟨i, hiw⟩, _, _, hz_i, hv_i, hq_i⟩
  refine ⟨mapFinPre K, H', continuousOn_mapFinPre hK_c, mapFinPre_mem_realizerDom hK_d, hH'_c,
    fun w p z v q hw hp hz hv hq ↦ ?_⟩
  simp only [finParallel_ρX, Representation.isName_finTupleSigma_iff] at hw
  simp only [dom_eq, finParallel_toMultifunction, Multifunction.finParallel_dom] at hp
  have h_each : ∀ i : Fin p.1, ∃ y ∈ Q.toMultifunction (p.2 i),
      Q.ρY.IsName (H (interleaveSeq (unpairSeq (tailSeq w) i.1) (unpairSeq (tailSeq v) i.1))) y :=
    fun i ↦ by
      have hiw : i.1 < w 0 := hw.1 ▸ i.2
      rcases finTuple_step_unpack hz hv hq hiw with ⟨_, _, -, hz_i, hv_i, hq_i⟩
      exact h_pt _ (p.2 i) _ _ _ (hw.2 i) (hp i) hz_i hv_i hq_i
  choose y hy_mem hy_name using h_each
  refine ⟨⟨p.1, y⟩, (finParallel_toMultifunction Q).symm ▸
      (Multifunction.mem_finParallel_iff _).mpr ⟨rfl, fun k hk _ ↦ hy_mem ⟨k, hk⟩⟩, ?_⟩
  simp only [H', finParallel_ρY, Representation.isName_finTupleSigma_iff, evenSubseq_interleaveSeq,
    oddSubseq_interleaveSeq, prependNat_zero, tailSeq_prependNat, unpairSeq_pairSeq]
  exact ⟨hw.1, fun i ↦ by have hiw : i.1 < w 0 := hw.1 ▸ i.2; simpa [hiw] using hy_name i⟩

/-- Congruence of finite parallelization `finParallel` under strong Weihrauch equivalence:
`Q ≡_{sW} P` implies `Q* ≡_{sW} P*`. -/
theorem StrongWeihrauchEquiv.finParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchEquiv P) : Q.finParallel.StrongWeihrauchEquiv P.finParallel :=
  ⟨h.1.finParallel, h.2.finParallel⟩

/-- Congruence of finite parallelization `finParallel` under continuous Weihrauch equivalence:
`Q ≡_W P` implies `Q* ≡_W P*`. -/
theorem WeihrauchEquiv.finParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.WeihrauchEquiv P) : Q.finParallel.WeihrauchEquiv P.finParallel :=
  ⟨h.1.finParallel, h.2.finParallel⟩

/-- If `P.dom` is nonempty, then `P` strongly Weihrauch reduces to `P.prod P`
(`P ≤_{sW} P × P`). -/
theorem strongWeihrauchLe_prod_self {P : Problem X Y} (hP : P.dom.Nonempty) :
    P.StrongWeihrauchLe (P.prod P) := by
  rcases hP with ⟨x₀, hx₀⟩; rcases P.ρX.exists_isName x₀ with ⟨u₀, hu₀⟩
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ interleaveSeq u u₀
  refine ⟨K, evenSubseq,
    (continuous_interleaveSeq.comp (continuous_id.prodMk continuous_const)).continuousOn,
    fun u hu ↦ mem_prod_realizerDom_iff.mpr
      ⟨by simpa [K] using hu, by simpa [K] using (⟨x₀, hu₀, hx₀⟩ : u₀ ∈ P.realizerDom)⟩,
    continuous_evenSubseq.continuousOn, fun u x z v w hu _ hz hv hw ↦ ?_⟩
  simp only [K, prod_ρX, prod_ρY, Representation.isName_prod_iff, evenSubseq_interleaveSeq] at hz hv
  simp only [prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod] at hw
  exact ⟨w.1, hz.1.unique hu ▸ hw.1, hv.1⟩

/-- If `P.dom` is nonempty, then `P` continuously Weihrauch reduces to `P.prod P`
(`P ≤_W P × P`). -/
theorem weihrauchLe_prod_self {P : Problem X Y} (hP : P.dom.Nonempty) : P.WeihrauchLe (P.prod P) :=
  (strongWeihrauchLe_prod_self hP).weihrauchLe

private def foldFinPre (K₂ : (ℕ → ℕ) → (ℕ → ℕ)) (u₀ : ℕ → ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _ => u₀
  | n + 1, w => K₂ (interleaveSeq (foldFinPre K₂ u₀ n w) (unpairSeq (tailSeq w) n))

private def unpackFinPost (K₂ H₂ : (ℕ → ℕ) → (ℕ → ℕ)) (u₀ : ℕ → ℕ) :
    ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → (ℕ → ℕ)
  | 0, _, _, _ => fun _ ↦ 0
  | n + 1, w, v, k =>
    let z := H₂ (interleaveSeq (interleaveSeq (foldFinPre K₂ u₀ n w) (unpairSeq (tailSeq w) n)) v)
    if k = n then oddSubseq z else unpackFinPost K₂ H₂ u₀ n w (evenSubseq z) k

private def finParallelDomN (P : Problem X Y) (n : ℕ) : Set (ℕ → ℕ) :=
  {w : ℕ → ℕ | ∀ i < n, unpairSeq (tailSeq w) i ∈ P.realizerDom}

private def finParallelPostDomN (P : Problem X Y) (K₂ : (ℕ → ℕ) → (ℕ → ℕ)) (u₀ : ℕ → ℕ) (n : ℕ) :
    Set (ℕ → ℕ) :=
  {p : ℕ → ℕ | evenSubseq p ∈ finParallelDomN P n ∧
    ∃ z w, P.ρX.IsName (foldFinPre K₂ u₀ n (evenSubseq p)) z ∧
      P.ρY.IsName (oddSubseq p) w ∧ w ∈ P.toMultifunction z}

private lemma finParallelDomN_succ_sub (P : Problem X Y) (n : ℕ) {w : ℕ → ℕ}
    (hw : w ∈ finParallelDomN P (n + 1)) :
    w ∈ finParallelDomN P n ∧ unpairSeq (tailSeq w) n ∈ P.realizerDom :=
  ⟨fun i hi ↦ hw i (Nat.lt_succ_of_lt hi), hw n (Nat.lt_succ_self n)⟩

private lemma foldFinPre_mem_realizerDom {P : Problem X Y} {K₂ : (ℕ → ℕ) → (ℕ → ℕ)} {u₀ : ℕ → ℕ}
    (hu₀ : u₀ ∈ P.realizerDom) (hK₂_d : ∀ w ∈ (P.prod P).realizerDom, K₂ w ∈ P.realizerDom) :
    ∀ n {w : ℕ → ℕ}, w ∈ finParallelDomN P n → foldFinPre K₂ u₀ n w ∈ P.realizerDom
  | 0, _, _ => hu₀
  | n + 1, _, hw =>
    let ⟨hw_n, hw_last⟩ := finParallelDomN_succ_sub P n hw
    hK₂_d _ (mem_prod_realizerDom_iff.mpr
      (by simpa using And.intro (foldFinPre_mem_realizerDom hu₀ hK₂_d n hw_n) hw_last))

private lemma continuousOn_foldFinPre {P : Problem X Y} {K₂ : (ℕ → ℕ) → (ℕ → ℕ)} {u₀ : ℕ → ℕ}
    (hu₀ : u₀ ∈ P.realizerDom) (hK₂_c : ContinuousOn K₂ (P.prod P).realizerDom)
    (hK₂_d : ∀ w ∈ (P.prod P).realizerDom, K₂ w ∈ P.realizerDom) :
    ∀ n : ℕ, ContinuousOn (foldFinPre K₂ u₀ n) (finParallelDomN P n)
  | 0 => continuousOn_const
  | n + 1 =>
    hK₂_c.comp (continuous_interleaveSeq.comp_continuousOn
      (((continuousOn_foldFinPre hu₀ hK₂_c hK₂_d n).mono
          fun w hw ↦ (finParallelDomN_succ_sub P n hw).1).prodMk
        (((continuous_apply n).comp continuous_unpairSeq).comp continuous_tailSeq).continuousOn))
      fun w hw ↦
        let ⟨hw_n, hw_last⟩ := finParallelDomN_succ_sub P n hw
        mem_prod_realizerDom_iff.mpr
          (by simpa using And.intro (foldFinPre_mem_realizerDom hu₀ hK₂_d n hw_n) hw_last)

private lemma binary_step_unpack {P : Problem X Y} {K₂ H₂ : (ℕ → ℕ) → (ℕ → ℕ)} {u₀ : ℕ → ℕ}
    (hu₀ : u₀ ∈ P.realizerDom) (hK₂_d : ∀ w ∈ (P.prod P).realizerDom, K₂ w ∈ P.realizerDom)
    (h_pt : ∀ u x z v w, (P.prod P).ρX.IsName u x → x ∈ (P.prod P).dom → P.ρX.IsName (K₂ u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ (P.prod P).toMultifunction x, (P.prod P).ρY.IsName (H₂ (interleaveSeq u v)) y)
    {n : ℕ} {w v : ℕ → ℕ} {z : X} {q : Y} (hw : w ∈ finParallelDomN P (n + 1))
    (hz : P.ρX.IsName (foldFinPre K₂ u₀ (n + 1) w) z) (hv : P.ρY.IsName v q)
    (hq : q ∈ P.toMultifunction z) :
    w ∈ finParallelDomN P n ∧ ∃ x_p x_l y_p y_l,
      P.ρX.IsName (foldFinPre K₂ u₀ n w) x_p ∧ P.ρX.IsName (unpairSeq (tailSeq w) n) x_l ∧
      y_p ∈ P.toMultifunction x_p ∧ y_l ∈ P.toMultifunction x_l ∧
      P.ρY.IsName (evenSubseq (H₂ (interleaveSeq
        (interleaveSeq (foldFinPre K₂ u₀ n w) (unpairSeq (tailSeq w) n)) v))) y_p ∧
      P.ρY.IsName (oddSubseq (H₂ (interleaveSeq
        (interleaveSeq (foldFinPre K₂ u₀ n w) (unpairSeq (tailSeq w) n)) v))) y_l := by
  rcases finParallelDomN_succ_sub P n hw with ⟨hw_n, x_l, hx_l_n, hx_l_d⟩
  rcases foldFinPre_mem_realizerDom hu₀ hK₂_d n hw_n with ⟨x_p, hx_p_n, hx_p_d⟩
  rcases h_pt _ (x_p, x_l) z v q (by simp [hx_p_n, hx_l_n])
    (by rw [prod_dom]; exact ⟨hx_p_d, hx_l_d⟩) hz hv hq with ⟨⟨y_p, y_l⟩, hy_m, hy_n⟩
  simp only [prod_toMultifunction, Multifunction.prod_apply, Set.mem_prod] at hy_m
  simp only [prod_ρY, Representation.isName_prod_iff] at hy_n
  exact ⟨hw_n, x_p, x_l, y_p, y_l, hx_p_n, hx_l_n, hy_m.1, hy_m.2, hy_n.1, hy_n.2⟩

private lemma unpackFinPost_spec {P : Problem X Y} {K₂ H₂ : (ℕ → ℕ) → (ℕ → ℕ)} {u₀ : ℕ → ℕ}
    (hu₀ : u₀ ∈ P.realizerDom) (hK₂_d : ∀ w ∈ (P.prod P).realizerDom, K₂ w ∈ P.realizerDom)
    (h_pt : ∀ u x z v w, (P.prod P).ρX.IsName u x → x ∈ (P.prod P).dom → P.ρX.IsName (K₂ u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ (P.prod P).toMultifunction x, (P.prod P).ρY.IsName (H₂ (interleaveSeq u v)) y) :
    ∀ n {w v : ℕ → ℕ} {z : X} {q : Y}, w ∈ finParallelDomN P n →
      P.ρX.IsName (foldFinPre K₂ u₀ n w) z → P.ρY.IsName v q → q ∈ P.toMultifunction z →
      ∀ i < n, ∀ x_i, P.ρX.IsName (unpairSeq (tailSeq w) i) x_i →
        ∃ y_i ∈ P.toMultifunction x_i, P.ρY.IsName (unpackFinPost K₂ H₂ u₀ n w v i) y_i
  | 0, _, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, w, v, z, q, hw, hz, hv, hq, i, hi => fun x_i hx_i ↦ by
    rcases binary_step_unpack hu₀ hK₂_d h_pt hw hz hv hq with
      ⟨hw_n, x_p, x_l, y_p, y_l, hx_p_n, hx_l_n, hy_p_m, hy_l_m, hy_p_n, hy_l_n⟩
    dsimp [unpackFinPost]; split_ifs with hik
    · subst hik; exact ⟨y_l, hx_l_n.unique hx_i ▸ hy_l_m, hy_l_n⟩
    · exact unpackFinPost_spec hu₀ hK₂_d h_pt n hw_n hx_p_n hy_p_n hy_p_m i
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik) x_i hx_i

private lemma continuousOn_unpackFinPost {P : Problem X Y} {K₂ H₂ : (ℕ → ℕ) → (ℕ → ℕ)}
    {u₀ : ℕ → ℕ} (hu₀ : u₀ ∈ P.realizerDom) (hK₂_c : ContinuousOn K₂ (P.prod P).realizerDom)
    (hK₂_d : ∀ w ∈ (P.prod P).realizerDom, K₂ w ∈ P.realizerDom)
    (hH₂_c : ContinuousOn H₂ ((P.prod P).postDom P K₂))
    (h_pt : ∀ u x z v w, (P.prod P).ρX.IsName u x → x ∈ (P.prod P).dom → P.ρX.IsName (K₂ u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ (P.prod P).toMultifunction x, (P.prod P).ρY.IsName (H₂ (interleaveSeq u v)) y) :
    ∀ n k : ℕ, ContinuousOn (fun p : ℕ → ℕ ↦
      unpackFinPost K₂ H₂ u₀ n (evenSubseq p) (oddSubseq p) k) (finParallelPostDomN P K₂ u₀ n)
  | 0, _ => continuousOn_const
  | n + 1, k => by
    let wp : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦
      interleaveSeq (foldFinPre K₂ u₀ n (evenSubseq p)) (unpairSeq (tailSeq (evenSubseq p)) n)
    have h_fold : ContinuousOn (fun p ↦ foldFinPre K₂ u₀ n (evenSubseq p))
        (finParallelPostDomN P K₂ u₀ (n + 1)) :=
      (continuousOn_foldFinPre hu₀ hK₂_c hK₂_d n).comp continuous_evenSubseq.continuousOn
        fun p hp ↦ (finParallelDomN_succ_sub P n hp.1).1
    have h_wp_c : ContinuousOn wp (finParallelPostDomN P K₂ u₀ (n + 1)) :=
      continuous_interleaveSeq.comp_continuousOn (h_fold.prodMk
        ((((continuous_apply n).comp continuous_unpairSeq).comp continuous_tailSeq).comp
          continuous_evenSubseq).continuousOn)
    let zMap : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ H₂ (interleaveSeq (wp p) (oddSubseq p))
    have h_z_c : ContinuousOn zMap (finParallelPostDomN P K₂ u₀ (n + 1)) := by
      refine hH₂_c.comp (continuous_interleaveSeq.comp_continuousOn
        (h_wp_c.prodMk continuous_oddSubseq.continuousOn)) fun p ⟨hp_e, z, w, hz, hv, hw⟩ ↦ ?_
      rcases finParallelDomN_succ_sub P n hp_e with ⟨hw_n, hw_last⟩
      have hwp_d : wp p ∈ (P.prod P).realizerDom := mem_prod_realizerDom_iff.mpr
        ⟨by simpa [wp] using foldFinPre_mem_realizerDom hu₀ hK₂_d n hw_n,
         by simpa [wp] using hw_last⟩
      simp only [mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
      exact ⟨hwp_d, z, w, hz, hv, hw⟩
    dsimp [unpackFinPost]; split_ifs with hkn
    · exact continuous_oddSubseq.comp_continuousOn h_z_c
    · let nextP : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ interleaveSeq (evenSubseq p) (evenSubseq (zMap p))
      have h_next_c : ContinuousOn nextP (finParallelPostDomN P K₂ u₀ (n + 1)) :=
        continuous_interleaveSeq.comp_continuousOn (continuous_evenSubseq.continuousOn.prodMk
          (continuous_evenSubseq.comp_continuousOn h_z_c))
      refine ((continuousOn_unpackFinPost hu₀ hK₂_c hK₂_d hH₂_c h_pt n k).comp h_next_c ?_).congr
        fun p _ ↦ by simp [nextP, zMap, wp]
      rintro p ⟨hp_e, z, w, hz, hv, hw⟩
      rcases binary_step_unpack hu₀ hK₂_d h_pt hp_e hz hv hw with
        ⟨hw_n, x_p, _, y_p, _, hx_p_n, -, hy_p_m, -, hy_p_n, -⟩
      exact ⟨by simpa [nextP] using hw_n, x_p, y_p, by simpa [nextP] using hx_p_n,
        by simpa [nextP, zMap] using hy_p_n, hy_p_m⟩

/-- If `P.dom` is nonempty and `P.prod P ≤_W P`, then `P.finParallel ≤_W P` (`P* ≤_W P`). -/
theorem finParallel_weihrauchLe_of_prod_weihrauchLe {P : Problem X Y} (hP : P.dom.Nonempty)
    (hprod : (P.prod P).WeihrauchLe P) : P.finParallel.WeihrauchLe P := by
  rcases hP with ⟨x₀, hx₀⟩; rcases P.ρX.exists_isName x₀ with ⟨u₀, hu₀_n⟩
  have hu₀ : u₀ ∈ P.realizerDom := ⟨x₀, hu₀_n, hx₀⟩
  rcases hprod with ⟨K₂, H₂, hK₂_c, hK₂_d, hH₂_c, h_pt⟩
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦ foldFinPre K₂ u₀ (w 0) w
  let H : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ prependNat (evenSubseq p 0)
    (pairSeq fun k ↦ unpackFinPost K₂ H₂ u₀ (evenSubseq p 0) (evenSubseq p) (oddSubseq p) k)
  have hK_c : ContinuousOn K P.finParallel.realizerDom :=
    continuousOn_dispatch_nat (continuous_apply 0) (f := fun n w ↦ foldFinPre K₂ u₀ n w) fun n ↦
      (continuousOn_foldFinPre hu₀ hK₂_c hK₂_d n).mono fun w ⟨hw, h_eq⟩ i hi ↦
        mem_finParallel_realizerDom_iff.mp hw ⟨i, h_eq ▸ hi⟩
  have hK_d : ∀ w ∈ P.finParallel.realizerDom, K w ∈ P.realizerDom := fun w hw ↦
    foldFinPre_mem_realizerDom hu₀ hK₂_d (w 0) fun i hi ↦
      mem_finParallel_realizerDom_iff.mp hw ⟨i, hi⟩
  have hH_c : ContinuousOn H (P.finParallel.postDom P K) :=
    continuousOn_dispatch_nat ((continuous_apply 0).comp continuous_evenSubseq)
      (f := fun n p ↦ prependNat n (pairSeq fun k ↦
        unpackFinPost K₂ H₂ u₀ n (evenSubseq p) (oddSubseq p) k)) fun n ↦
      (continuous_prependNat n).comp_continuousOn
        (continuous_pairSeq.comp_continuousOn (continuousOn_pi.mpr fun k ↦
          (continuousOn_unpackFinPost hu₀ hK₂_c hK₂_d hH₂_c h_pt n k).mono
            fun _ ⟨⟨hp_e, z, w, hz, hv, hw⟩, rfl⟩ ↦
              ⟨fun i hi ↦ mem_finParallel_realizerDom_iff.mp hp_e ⟨i, hi⟩, z, w, hz, hv, hw⟩))
  refine ⟨K, H, hK_c, hK_d, hH_c, fun w x z v q hw hx hz hv hq ↦ ?_⟩
  have hw_n : w ∈ finParallelDomN P (w 0) := fun i hi ↦
    mem_finParallel_realizerDom_iff.mp ⟨x, hw, hx⟩ ⟨i, hi⟩
  simp only [finParallel_ρX, Representation.isName_finTupleSigma_iff] at hw
  choose y hy_mem hy_name using fun i : Fin x.1 ↦
    unpackFinPost_spec hu₀ hK₂_d h_pt (w 0) hw_n hz hv hq i.1 (hw.1 ▸ i.2) (x.2 i) (hw.2 i)
  refine ⟨⟨x.1, y⟩, (finParallel_toMultifunction P).symm ▸
      (Multifunction.mem_finParallel_iff _).mpr ⟨rfl, fun k hk _ ↦ hy_mem ⟨k, hk⟩⟩, ?_⟩
  simp only [H, finParallel_ρY, Representation.isName_finTupleSigma_iff, evenSubseq_interleaveSeq,
    oddSubseq_interleaveSeq, prependNat_zero, tailSeq_prependNat, unpairSeq_pairSeq]
  exact ⟨hw.1, hy_name⟩

/-- Binary-product characterization of finite parallelizability: when `P.dom` is nonempty,
`P.IsFinitelyParallelizable ↔ P.WeihrauchEquiv (P.prod P)` (`P ≡_W P* ↔ P ≡_W P × P`). -/
theorem isFinitelyParallelizable_iff_weihrauchEquiv_prod {P : Problem X Y} (hP : P.dom.Nonempty) :
    P.IsFinitelyParallelizable ↔ P.WeihrauchEquiv (P.prod P) :=
  ⟨fun h ↦ ⟨weihrauchLe_prod_self hP, (weihrauchLe_prod_finParallel P).trans h.2⟩,
   fun h ↦ ⟨weihrauchLe_finParallel P, finParallel_weihrauchLe_of_prod_weihrauchLe hP h.2⟩⟩

/-- Finite parallelizability is invariant under continuous Weihrauch equivalence. -/
theorem WeihrauchEquiv.isFinitelyParallelizable_iff {Q : Problem X Y} {P : Problem Z W}
    (h : Q.WeihrauchEquiv P) : Q.IsFinitelyParallelizable ↔ P.IsFinitelyParallelizable :=
  ⟨fun hQ ↦ h.symm.trans (hQ.trans h.finParallel),
   fun hP ↦ h.trans (hP.trans h.symm.finParallel)⟩

end FiniteParallelization
section Separations

/-- The Baire-space identity problem `idBaire` is finitely parallelizable
(`id_{ℕ^ℕ} ≡_W id_{ℕ^ℕ}*`). -/
theorem isFinitelyParallelizable_idBaire : idBaire.IsFinitelyParallelizable := by
  have hdom : idBaire.dom.Nonempty := ⟨fun _ ↦ 0, by rw [idBaire_dom]; trivial⟩
  refine (isFinitelyParallelizable_iff_weihrauchEquiv_prod hdom).mpr
    ⟨weihrauchLe_prod_self hdom, _root_.id, evenSubseq, continuousOn_id, fun _ _ ↦ by simp,
      continuous_evenSubseq.continuousOn, fun u x _ _ _ hu _ _ _ _ ↦ ?_⟩
  simp only [prod_ρX, idBaire_ρX, Representation.isName_prod_iff,
    Representation.isName_idBaire_iff] at hu
  exact ⟨x, by simp [prod_toMultifunction, Multifunction.prod_apply], by simp [hu.1, hu.2]⟩

private lemma tendsto_spikeSeq : Filter.Tendsto (fun k : ℕ ↦ Function.update (fun _ : ℕ ↦ 0) k 1)
    Filter.atTop (nhds (fun _ : ℕ ↦ 0)) := tendsto_pi_nhds.mpr fun j ↦
  tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop j).mono fun _ hk ↦ by
    simp [Function.update, Nat.ne_of_lt hk])

/-- The binary product `lpo.prod lpo` does not continuously Weihrauch reduce to `lpo`
(`LPO × LPO ≰_W LPO`). -/
theorem not_lpo_prod_lpo_weihrauchLe_lpo : ¬ (lpo.prod lpo).WeihrauchLe lpo := by
  rintro ⟨K, H, hK_c, -, hH_c, h_pt⟩
  let uSeq : ℕ → ℕ → ℕ := fun k ↦ Function.update (fun _ : ℕ ↦ 0) k 1
  let zeroSeq : ℕ → ℕ := fun _ ↦ 0; let oneSeq : ℕ → ℕ := fun _ ↦ 1
  have hu_false : ∀ k, lpoFun (uSeq k) = false := fun k ↦
    (lpoFun_eq_false_iff (uSeq k)).mpr ⟨k, by simp [uSeq]⟩
  have h_rdom : ∀ w, w ∈ (lpo.prod lpo).realizerDom := fun _ ↦
    mem_prod_realizerDom_iff.mpr ⟨by simp, by simp⟩
  have hp_dom : ∀ p : (ℕ → ℕ) × (ℕ → ℕ), p ∈ (lpo.prod lpo).dom := fun _ ↦ by
    rw [prod_dom, lpo_dom]; exact ⟨trivial, trivial⟩
  have h_pair : ∀ u₁ u₂ v w, lpo.ρY.IsName v w → lpoFun (K (interleaveSeq u₁ u₂)) = w →
      decide (evenSubseq (H (interleaveSeq (interleaveSeq u₁ u₂) v)) 0 = 0) = lpoFun u₁ ∧
        decide (oddSubseq (H (interleaveSeq (interleaveSeq u₁ u₂) v)) 0 = 0) = lpoFun u₂ := by
    intro u₁ u₂ v w hv hw
    rcases h_pt (interleaveSeq u₁ u₂) (u₁, u₂) (K (interleaveSeq u₁ u₂)) v w
      (by simp) (hp_dom _) (by simp) hv (by simpa [lpo_toMultifunction] using hw.symm) with
      ⟨y, hy_mem, hy_name⟩
    simp only [prod_toMultifunction, lpo_toMultifunction, Multifunction.prod_apply,
      Multifunction.ofFun_apply, Set.mem_prod, Set.mem_singleton_iff] at hy_mem
    simp only [prod_ρY, lpo_ρY, Representation.isName_prod_iff,
      Representation.isName_boolRep_iff] at hy_name
    exact ⟨hy_mem.1 ▸ hy_name.1, hy_mem.2 ▸ hy_name.2⟩
  have hK_cont : Continuous K := continuousOn_univ.mp (Set.eq_univ_of_forall h_rdom ▸ hK_c)
  have h_false_ne_true : ∀ (proj : (ℕ → ℕ) → (ℕ → ℕ)) (sSeq : ℕ → ℕ → ℕ) (sLim : ℕ → ℕ),
      Continuous proj → Filter.Tendsto sSeq Filter.atTop (nhds sLim) →
      sLim ∈ (lpo.prod lpo).postDom lpo K →
      (∀ᶠ k in Filter.atTop, sSeq k ∈ (lpo.prod lpo).postDom lpo K) →
      decide (proj (H sLim) 0 = 0) = true →
      (∀ᶠ k in Filter.atTop, decide (proj (H (sSeq k)) 0 = 0) = false) → False :=
    fun proj sSeq sLim hproj hs_t hs_lim hs_ev h_lim h_ev ↦ by
      have hH_t := (hH_c _ hs_lim).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_t, hs_ev⟩)
      have h_dec : Continuous (fun w : ℕ → ℕ ↦ decide (proj w 0 = 0)) :=
        (continuous_of_discreteTopology (f := fun n : ℕ ↦ decide (n = 0))).comp
          ((continuous_apply 0).comp hproj)
      exact Bool.false_ne_true (tendsto_nhds_unique
        (tendsto_const_nhds.congr' (h_ev.mono fun _ hk ↦ hk.symm))
        (h_lim ▸ (h_dec.tendsto _).comp hH_t))
  have h_true : ∀ u : ℕ → ℕ, lpoFun (K (interleaveSeq u zeroSeq)) = true := fun u ↦ by
    by_contra h_not
    have h_fls : lpoFun (K (interleaveSeq u zeroSeq)) = false := Bool.eq_false_iff.mpr h_not
    rcases (lpoFun_eq_false_iff _).mp h_fls with ⟨m, hm⟩
    have h_in_c : Continuous (fun v : ℕ → ℕ ↦ K (interleaveSeq u v) m) :=
      ((continuous_apply m).comp hK_cont).comp
        (continuous_interleaveSeq.comp ((continuous_const (y := u)).prodMk continuous_id))
    have h_ev : ∀ᶠ k in Filter.atTop, lpoFun (K (interleaveSeq u (uSeq k))) = false := by
      filter_upwards [((h_in_c.tendsto zeroSeq).comp tendsto_spikeSeq)
        ((isOpen_discrete ({K (interleaveSeq u zeroSeq) m} : Set ℕ)).mem_nhds rfl)] with k hk
      have hk_eq : K (interleaveSeq u (uSeq k)) m = K (interleaveSeq u zeroSeq) m := hk
      exact (lpoFun_eq_false_iff _).mpr ⟨m, hk_eq ▸ hm⟩
    have hs_c : Continuous (fun v : ℕ → ℕ ↦ interleaveSeq (interleaveSeq u v) oneSeq) :=
      continuous_interleaveSeq.comp ((continuous_interleaveSeq.comp
        ((continuous_const (y := u)).prodMk continuous_id)).prodMk (continuous_const (y := oneSeq)))
    exact h_false_ne_true oddSubseq (fun k ↦ interleaveSeq (interleaveSeq u (uSeq k)) oneSeq)
      (interleaveSeq (interleaveSeq u zeroSeq) oneSeq) continuous_oddSubseq
      ((hs_c.tendsto zeroSeq).comp tendsto_spikeSeq)
      ⟨h_rdom _, K (interleaveSeq u zeroSeq), false, by simp, by simp [oneSeq], by simp [h_fls]⟩
      (h_ev.mono fun k hk ↦ ⟨h_rdom _, K (interleaveSeq u (uSeq k)), false, by simp,
        by simp [oneSeq], by simp [hk]⟩)
      (by simpa [zeroSeq] using (h_pair u zeroSeq oneSeq false (by simp [oneSeq]) h_fls).2)
      (h_ev.mono fun k hk ↦ by simpa [hu_false k] using
        (h_pair u (uSeq k) oneSeq false (by simp [oneSeq]) hk).2)
  have ht_c : Continuous (fun v : ℕ → ℕ ↦ interleaveSeq (interleaveSeq v zeroSeq) zeroSeq) :=
    continuous_interleaveSeq.comp ((continuous_interleaveSeq.comp
      (continuous_id.prodMk (continuous_const (y := zeroSeq)))).prodMk
        (continuous_const (y := zeroSeq)))
  exact h_false_ne_true evenSubseq (fun k ↦ interleaveSeq (interleaveSeq (uSeq k) zeroSeq) zeroSeq)
    (interleaveSeq (interleaveSeq zeroSeq zeroSeq) zeroSeq) continuous_evenSubseq
    ((ht_c.tendsto zeroSeq).comp tendsto_spikeSeq)
    ⟨h_rdom _, K (interleaveSeq zeroSeq zeroSeq), true, by simp, by simp [zeroSeq],
      by simpa [lpo_toMultifunction] using (h_true zeroSeq).symm⟩
    (Filter.Eventually.of_forall fun k ↦ ⟨h_rdom _, K (interleaveSeq (uSeq k) zeroSeq), true,
      by simp, by simp [zeroSeq], by simpa [lpo_toMultifunction] using (h_true (uSeq k)).symm⟩)
    (by simpa [zeroSeq] using
      (h_pair zeroSeq zeroSeq zeroSeq true (by simp [zeroSeq]) (h_true zeroSeq)).1)
    (Filter.Eventually.of_forall fun k ↦ by simpa [hu_false k] using
      (h_pair (uSeq k) zeroSeq zeroSeq true (by simp [zeroSeq]) (h_true (uSeq k))).1)

/-- The Limited Principle of Omniscience `lpo` strictly continuously Weihrauch reduces to
`lpo.prod lpo` (`LPO <_W LPO × LPO`). -/
theorem lpo_weihrauchLt_lpo_prod_lpo : lpo.WeihrauchLt (lpo.prod lpo) :=
  ⟨weihrauchLe_prod_self ⟨fun _ ↦ 0, by rw [lpo_dom]; trivial⟩, not_lpo_prod_lpo_weihrauchLe_lpo⟩

/-- The Limited Principle of Omniscience `lpo` strictly strongly Weihrauch reduces to
`lpo.prod lpo` (`LPO <_{sW} LPO × LPO`). -/
theorem lpo_strongWeihrauchLt_lpo_prod_lpo : lpo.StrongWeihrauchLt (lpo.prod lpo) :=
  ⟨strongWeihrauchLe_prod_self ⟨0, by rw [lpo_dom]; trivial⟩, not_lpo_prod_lpo_weihrauchLe_lpo ∘
    StrongWeihrauchLe.weihrauchLe⟩

/-- The Limited Principle of Omniscience `lpo` is not finitely parallelizable. -/
theorem not_isFinitelyParallelizable_lpo : ¬ lpo.IsFinitelyParallelizable := fun h ↦
  not_lpo_prod_lpo_weihrauchLe_lpo
    ((isFinitelyParallelizable_iff_weihrauchEquiv_prod ⟨0, by rw [lpo_dom]; trivial⟩).mp h).2

/-- The Limited Principle of Omniscience `lpo` strictly continuously Weihrauch reduces to its
finite parallelization `lpo.finParallel` (`LPO <_W LPO*`). -/
theorem lpo_weihrauchLt_finParallel_lpo : lpo.WeihrauchLt lpo.finParallel :=
  ⟨weihrauchLe_finParallel lpo, fun h ↦ not_isFinitelyParallelizable_lpo
    (lpo.isFinitelyParallelizable_iff.mpr ⟨weihrauchLe_finParallel lpo, h⟩)⟩

end Separations
section InfiniteParallelization
variable {X Y Z W : Type*}

/-- If `P.dom` is nonempty, then `P` strongly Weihrauch reduces to its countable infinite
parallelization `P.infParallel` (`P ≤_{sW} P̂`). -/
theorem strongWeihrauchLe_infParallel {P : Problem X Y} (hP : P.dom.Nonempty) :
    P.StrongWeihrauchLe P.infParallel := by
  rcases hP with ⟨x₀, hx₀⟩; rcases P.ρX.exists_isName x₀ with ⟨u₀, hu₀⟩
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ pairSeq fun n ↦ if n = 0 then u else u₀
  have hK_c : Continuous K := continuous_pairSeq.comp (continuous_pi fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn, continuous_id', continuous_const])
  refine ⟨K, fun v ↦ unpairSeq v 0, hK_c.continuousOn, fun u hu ↦ ?_,
    ((continuous_apply 0).comp continuous_unpairSeq).continuousOn,
    fun u x z v w hu _ hz hv hw ↦ ?_⟩
  · exact mem_infParallel_realizerDom_iff.mpr fun n ↦
      (eq_or_ne n 0).elim (fun hn ↦ by simpa [K, hn] using hu)
        (fun hn ↦ by simpa [K, hn] using (⟨x₀, hu₀, hx₀⟩ : u₀ ∈ P.realizerDom))
  · simp only [K, infParallel_ρX, infParallel_ρY, Representation.isName_seqRep_iff,
      unpairSeq_pairSeq] at hz hv
    simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hw
    exact ⟨w 0, (by simpa using hz 0 : P.ρX.IsName u (z 0)).unique hu ▸ hw 0, hv 0⟩

/-- If `P.dom` is nonempty, then `P` continuously Weihrauch reduces to its countable infinite
parallelization `P.infParallel` (`P ≤_W P̂`). -/
theorem weihrauchLe_infParallel {P : Problem X Y} (hP : P.dom.Nonempty) :
    P.WeihrauchLe P.infParallel := (strongWeihrauchLe_infParallel hP).weihrauchLe

private def mapInfSeq (F : (ℕ → ℕ) → (ℕ → ℕ)) (w : ℕ → ℕ) : ℕ → ℕ :=
  pairSeq fun n ↦ F (unpairSeq w n)

private lemma continuousOn_mapInfPre {Q : Problem X Y} {K : (ℕ → ℕ) → (ℕ → ℕ)}
    (hK_c : ContinuousOn K Q.realizerDom) : ContinuousOn (mapInfSeq K) Q.infParallel.realizerDom :=
  continuous_pairSeq.comp_continuousOn (continuousOn_pi.mpr fun n ↦ hK_c.comp
    (((continuous_apply n).comp continuous_unpairSeq).continuousOn)
      fun _ hv ↦ mem_infParallel_realizerDom_iff.mp hv n)

private lemma mapInfPre_mem_realizerDom {Q : Problem X Y} {P : Problem Z W}
    {K : (ℕ → ℕ) → (ℕ → ℕ)} (hK_d : ∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) :
    ∀ w ∈ Q.infParallel.realizerDom, mapInfSeq K w ∈ P.infParallel.realizerDom := fun w hw ↦
  mem_infParallel_realizerDom_iff.mpr fun n ↦ by
    simpa [mapInfSeq] using hK_d (unpairSeq w n) (mem_infParallel_realizerDom_iff.mp hw n)

private lemma infSeq_step_unpack {P : Problem Z W} {K : (ℕ → ℕ) → (ℕ → ℕ)}
    {w v : ℕ → ℕ} {z : ℕ → Z} {q : ℕ → W}
    (hz : P.infParallel.ρX.IsName (mapInfSeq K w) z) (hv : P.infParallel.ρY.IsName v q)
    (hq : q ∈ P.infParallel.toMultifunction z) (n : ℕ) :
    P.ρX.IsName (K (unpairSeq w n)) (z n) ∧ P.ρY.IsName (unpairSeq v n) (q n) ∧
      q n ∈ P.toMultifunction (z n) := by
  simp only [mapInfSeq, infParallel_ρX, infParallel_ρY, Representation.isName_seqRep_iff,
    unpairSeq_pairSeq] at hz hv
  simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hq
  exact ⟨hz n, hv n, hq n⟩

/-- Monotonicity of countable infinite parallelization `infParallel` under strong Weihrauch
reducibility: `Q ≤_{sW} P` implies `Q̂ ≤_{sW} P̂`. -/
theorem StrongWeihrauchLe.infParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchLe P) : Q.infParallel.StrongWeihrauchLe P.infParallel := by
  rcases h with ⟨K, H, hK_c, hK_d, hH_c, h_pt⟩
  have hH'_c : ContinuousOn (mapInfSeq H)
      (Q.infParallel.strongPostDom P.infParallel (mapInfSeq K)) :=
    continuous_pairSeq.comp_continuousOn (continuousOn_pi.mpr fun n ↦
      hH_c.comp (((continuous_apply n).comp continuous_unpairSeq).continuousOn)
        fun v ⟨w, hw, z, q, hz, hv, hq⟩ ↦ by
          rcases infSeq_step_unpack hz hv hq n with ⟨hz_n, hv_n, hq_n⟩
          exact ⟨unpairSeq w n, mem_infParallel_realizerDom_iff.mp hw n, _, _, hz_n, hv_n, hq_n⟩)
  refine ⟨mapInfSeq K, mapInfSeq H, continuousOn_mapInfPre hK_c, mapInfPre_mem_realizerDom hK_d,
    hH'_c, fun w x z v q hw hx hz hv hq ↦ ?_⟩
  simp only [infParallel_ρX, Representation.isName_seqRep_iff] at hw
  simp only [dom_eq, infParallel_toMultifunction, Multifunction.infParallel_dom] at hx
  choose y hy_mem hy_name using fun n ↦ by
    rcases infSeq_step_unpack hz hv hq n with ⟨hz_n, hv_n, hq_n⟩
    exact h_pt (unpairSeq w n) (x n) (z n) (unpairSeq v n) (q n) (hw n) (hx n) hz_n hv_n hq_n
  exact ⟨y, by simpa using hy_mem, by simpa [mapInfSeq] using hy_name⟩

/-- Monotonicity of countable infinite parallelization `infParallel` under continuous Weihrauch
reducibility: `Q ≤_W P` implies `Q̂ ≤_W P̂`. -/
theorem WeihrauchLe.infParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.WeihrauchLe P) : Q.infParallel.WeihrauchLe P.infParallel := by
  rcases h with ⟨K, H, hK_c, hK_d, hH_c, h_pt⟩
  let H' : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦
    pairSeq fun n ↦ H (interleaveSeq (unpairSeq (evenSubseq s) n) (unpairSeq (oddSubseq s) n))
  have hH'_c : ContinuousOn H' (Q.infParallel.postDom P.infParallel (mapInfSeq K)) := by
    refine continuous_pairSeq.comp_continuousOn (continuousOn_pi.mpr fun n ↦ ?_)
    have h_in : Continuous (fun s : ℕ → ℕ ↦
        interleaveSeq (unpairSeq (evenSubseq s) n) (unpairSeq (oddSubseq s) n)) :=
      continuous_interleaveSeq.comp
        ((((continuous_apply n).comp continuous_unpairSeq).comp continuous_evenSubseq).prodMk
          (((continuous_apply n).comp continuous_unpairSeq).comp continuous_oddSubseq))
    refine hH_c.comp h_in.continuousOn fun s ⟨hs_even, z, q, hz, hv, hq⟩ ↦ ?_
    rcases infSeq_step_unpack hz hv hq n with ⟨hz_n, hv_n, hq_n⟩
    simp only [mem_postDom_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    exact ⟨mem_infParallel_realizerDom_iff.mp hs_even n, z n, q n, hz_n, hv_n, hq_n⟩
  refine ⟨mapInfSeq K, H', continuousOn_mapInfPre hK_c, mapInfPre_mem_realizerDom hK_d, hH'_c,
    fun w x z v q hw hx hz hv hq ↦ ?_⟩
  simp only [infParallel_ρX, Representation.isName_seqRep_iff] at hw
  simp only [dom_eq, infParallel_toMultifunction, Multifunction.infParallel_dom] at hx
  choose y hy_mem hy_name using fun n ↦ by
    rcases infSeq_step_unpack hz hv hq n with ⟨hz_n, hv_n, hq_n⟩
    exact h_pt (unpairSeq w n) (x n) (z n) (unpairSeq v n) (q n) (hw n) (hx n) hz_n hv_n hq_n
  exact ⟨y, by simpa using hy_mem, by simpa [H'] using hy_name⟩

/-- Congruence of countable infinite parallelization `infParallel` under strong Weihrauch
equivalence: `Q ≡_{sW} P` implies `Q̂ ≡_{sW} P̂`. -/
theorem StrongWeihrauchEquiv.infParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.StrongWeihrauchEquiv P) : Q.infParallel.StrongWeihrauchEquiv P.infParallel :=
  ⟨h.1.infParallel, h.2.infParallel⟩

/-- Congruence of countable infinite parallelization `infParallel` under continuous Weihrauch
equivalence: `Q ≡_W P` implies `Q̂ ≡_W P̂`. -/
theorem WeihrauchEquiv.infParallel {Q : Problem X Y} {P : Problem Z W}
    (h : Q.WeihrauchEquiv P) : Q.infParallel.WeihrauchEquiv P.infParallel :=
  ⟨h.1.infParallel, h.2.infParallel⟩

/-- If `P.dom` is nonempty, then finite parallelization continuously Weihrauch reduces to
countable infinite parallelization (`P* ≤_W P̂`). -/
theorem finParallel_weihrauchLe_infParallel {P : Problem X Y} (hP : P.dom.Nonempty) :
    P.finParallel.WeihrauchLe P.infParallel := by
  rcases hP with ⟨x₀, hx₀⟩; rcases P.ρX.exists_isName x₀ with ⟨u₀, hu₀⟩
  let K : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun w ↦ pairSeq fun i ↦ if i < w 0 then unpairSeq (tailSeq w) i else u₀
  let H : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦ prependNat (evenSubseq s 0) (oddSubseq s)
  have hK_c : ContinuousOn K P.finParallel.realizerDom :=
    continuousOn_dispatch_nat (continuous_apply 0)
      (f := fun n w ↦ pairSeq fun i ↦ if i < n then unpairSeq (tailSeq w) i else u₀) fun n ↦
        (continuous_pairSeq.comp (continuous_pi fun i ↦ by
          by_cases hi : i < n
          · simp only [hi, ↓reduceIte]
            exact ((continuous_apply i).comp continuous_unpairSeq).comp continuous_tailSeq
          · simp only [hi, ↓reduceIte]
            exact continuous_const)).continuousOn
  have hK_d : ∀ w ∈ P.finParallel.realizerDom, K w ∈ P.infParallel.realizerDom := fun w hw ↦
    mem_infParallel_realizerDom_iff.mpr fun i ↦ by
      by_cases hi : i < w 0
      · simpa [K, hi] using mem_finParallel_realizerDom_iff.mp hw ⟨i, hi⟩
      · simpa [K, hi] using (⟨x₀, hu₀, hx₀⟩ : u₀ ∈ P.realizerDom)
  have hH_c : ContinuousOn H (P.finParallel.postDom P.infParallel K) :=
    continuousOn_dispatch_nat ((continuous_apply 0).comp continuous_evenSubseq)
      (f := fun n s ↦ prependNat n (oddSubseq s)) fun n ↦
        ((continuous_prependNat n).comp continuous_oddSubseq).continuousOn
  refine ⟨K, H, hK_c, hK_d, hH_c, fun w p z v q hw _ hz hv hq ↦ ?_⟩
  simp only [finParallel_ρX, Representation.isName_finTupleSigma_iff] at hw
  simp only [K, infParallel_ρX, Representation.isName_seqRep_iff, unpairSeq_pairSeq] at hz
  simp only [infParallel_ρY, Representation.isName_seqRep_iff] at hv
  simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hq
  have hz_eq : ∀ i : Fin p.1, z i.1 = p.2 i := fun i ↦ by
    have hi : i.1 < w 0 := hw.1 ▸ i.2
    exact (by simpa [hi] using hz i.1 : P.ρX.IsName _ _).unique (hw.2 i)
  refine ⟨⟨p.1, fun i ↦ q i.1⟩, (finParallel_toMultifunction P).symm ▸
    (Multifunction.mem_finParallel_iff _).mpr
      ⟨rfl, fun k hk _ ↦ (hz_eq ⟨k, hk⟩) ▸ hq k⟩, ?_⟩
  simp only [H, finParallel_ρY, Representation.isName_finTupleSigma_iff,
    evenSubseq_interleaveSeq, oddSubseq_interleaveSeq, prependNat_zero, tailSeq_prependNat]
  exact ⟨hw.1, fun i ↦ hv i.1⟩

/-- The binary product `P.infParallel.prod P.infParallel` strongly Weihrauch reduces to
`P.infParallel` (`P̂ × P̂ ≤_{sW} P̂`) unconditionally. -/
theorem infParallel_prod_strongWeihrauchLe_infParallel (P : Problem X Y) :
    (P.infParallel.prod P.infParallel).StrongWeihrauchLe P.infParallel := by
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦ pairSeq fun k ↦
    if k % 2 = 0 then unpairSeq (evenSubseq w) (k / 2) else unpairSeq (oddSubseq w) (k / 2)
  let H : (ℕ → ℕ) → (ℕ → ℕ) := fun v ↦
    interleaveSeq (pairSeq fun n ↦ unpairSeq v (2 * n)) (pairSeq fun n ↦ unpairSeq v (2 * n + 1))
  have hK_c : Continuous K := continuous_pairSeq.comp (continuous_pi fun k ↦ by
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      exact ((continuous_apply (k / 2)).comp continuous_unpairSeq).comp continuous_evenSubseq
    · simp only [hk, ↓reduceIte]
      exact ((continuous_apply (k / 2)).comp continuous_unpairSeq).comp continuous_oddSubseq)
  have hH_c : Continuous H := continuous_interleaveSeq.comp
    ((continuous_pairSeq.comp (continuous_pi fun n ↦
        (continuous_apply (2 * n)).comp continuous_unpairSeq)).prodMk
      (continuous_pairSeq.comp (continuous_pi fun n ↦
        (continuous_apply (2 * n + 1)).comp continuous_unpairSeq)))
  refine ⟨K, H, hK_c.continuousOn, fun w hw ↦ ?_, hH_c.continuousOn,
    fun w p z v q hw _ hz hv hq ↦ ?_⟩
  · rcases mem_prod_realizerDom_iff.mp hw with ⟨hw₀, hw₁⟩
    exact mem_infParallel_realizerDom_iff.mpr fun k ↦ by
      by_cases hk : k % 2 = 0
      · simpa [K, hk] using mem_infParallel_realizerDom_iff.mp hw₀ (k / 2)
      · simpa [K, hk] using mem_infParallel_realizerDom_iff.mp hw₁ (k / 2)
  · simp only [prod_ρX, infParallel_ρX, Representation.isName_prod_iff,
      Representation.isName_seqRep_iff] at hw
    simp only [K, infParallel_ρX, Representation.isName_seqRep_iff, unpairSeq_pairSeq] at hz
    simp only [infParallel_ρY, Representation.isName_seqRep_iff] at hv
    simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hq
    have hz_even : ∀ n, z (2 * n) = p.1 n := fun n ↦
      (by simpa using hz (2 * n) : P.ρX.IsName _ _).unique (hw.1 n)
    have hz_odd : ∀ n, z (2 * n + 1) = p.2 n := fun n ↦ by
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      exact (by simpa [hmod, hdiv] using hz (2 * n + 1) : P.ρX.IsName _ _).unique (hw.2 n)
    refine ⟨(fun n ↦ q (2 * n), fun n ↦ q (2 * n + 1)), ?_, ?_⟩
    · simp only [prod_toMultifunction, infParallel_toMultifunction, Multifunction.prod_apply,
        Set.mem_prod, Multifunction.mem_infParallel_iff]
      exact ⟨fun n ↦ (hz_even n) ▸ hq (2 * n), fun n ↦ (hz_odd n) ▸ hq (2 * n + 1)⟩
    · simp only [H, prod_ρY, infParallel_ρY, Representation.isName_prod_iff,
        Representation.isName_seqRep_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq,
        unpairSeq_pairSeq]
      exact ⟨fun n ↦ hv (2 * n), fun n ↦ hv (2 * n + 1)⟩

/-- The binary product `P.infParallel.prod P.infParallel` continuously Weihrauch reduces to
`P.infParallel` (`P̂ × P̂ ≤_W P̂`) unconditionally. -/
theorem infParallel_prod_weihrauchLe_infParallel (P : Problem X Y) :
    (P.infParallel.prod P.infParallel).WeihrauchLe P.infParallel :=
  (infParallel_prod_strongWeihrauchLe_infParallel P).weihrauchLe

/-- If `P.dom` is nonempty, then `P.infParallel` is finitely parallelizable
(`P̂ ≡_W P̂*`). -/
theorem isFinitelyParallelizable_infParallel {P : Problem X Y} (hP : P.dom.Nonempty) :
    P.infParallel.IsFinitelyParallelizable := by
  rcases hP with ⟨x₀, hx₀⟩
  have hdom : P.infParallel.dom.Nonempty := ⟨fun _ ↦ x₀, P.infParallel_dom ▸ fun _ ↦ hx₀⟩
  exact (isFinitelyParallelizable_iff_weihrauchEquiv_prod hdom).mpr
    ⟨weihrauchLe_prod_self hdom, infParallel_prod_weihrauchLe_infParallel P⟩

/-- Countable infinite parallelization `P.infParallel` strongly Weihrauch reduces to
`P.infParallel.infParallel` (`P̂ ≤_{sW} P̂̂`) unconditionally. -/
theorem strongWeihrauchLe_infParallel_infParallel (P : Problem X Y) :
    P.infParallel.StrongWeihrauchLe P.infParallel.infParallel := by
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦ pairSeq fun _ ↦ w
  have hK_c : Continuous K :=
    continuous_pairSeq.comp (continuous_pi fun _ ↦ continuous_id)
  refine ⟨K, fun v ↦ unpairSeq v 0, hK_c.continuousOn,
    fun w hw ↦ mem_infParallel_realizerDom_iff.mpr fun _ ↦ by simpa [K] using hw,
    ((continuous_apply 0).comp continuous_unpairSeq).continuousOn,
    fun w x z v q hw _ hz hv hq ↦ ?_⟩
  simp only [K, infParallel_ρX, infParallel_ρY, Representation.isName_seqRep_iff,
    unpairSeq_pairSeq] at hw hz hv
  simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hq
  have hz0 : z 0 = x := by
    ext n
    exact (hz 0 n).unique (hw n)
  exact ⟨q 0, hz0 ▸ hq 0, by simpa using hv 0⟩

/-- Iterated countable infinite parallelization `P.infParallel.infParallel` strongly Weihrauch
reduces to `P.infParallel` (`P̂̂ ≤_{sW} P̂`) unconditionally. -/
theorem infParallel_infParallel_strongWeihrauchLe (P : Problem X Y) :
    P.infParallel.infParallel.StrongWeihrauchLe P.infParallel := by
  let K : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun w ↦ pairSeq fun k ↦ unpairSeq (unpairSeq w (Nat.unpair k).1) (Nat.unpair k).2
  let H : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun v ↦ pairSeq fun m ↦ pairSeq fun n ↦ unpairSeq v (Nat.pair m n)
  have hK_c : Continuous K := continuous_pairSeq.comp (continuous_pi fun k ↦
    ((continuous_apply (Nat.unpair k).2).comp continuous_unpairSeq).comp
      ((continuous_apply (Nat.unpair k).1).comp continuous_unpairSeq))
  have hH_c : Continuous H := continuous_pairSeq.comp (continuous_pi fun m ↦
    continuous_pairSeq.comp (continuous_pi fun n ↦
      (continuous_apply (Nat.pair m n)).comp continuous_unpairSeq))
  refine ⟨K, H, hK_c.continuousOn, fun w hw ↦ ?_, hH_c.continuousOn,
    fun w x z v q hw _ hz hv hq ↦ ?_⟩
  · exact mem_infParallel_realizerDom_iff.mpr fun k ↦ by
      simpa [K] using mem_infParallel_realizerDom_iff.mp
        (mem_infParallel_realizerDom_iff.mp hw (Nat.unpair k).1) (Nat.unpair k).2
  · simp only [K, infParallel_ρX, Representation.isName_seqRep_iff, unpairSeq_pairSeq] at hw hz
    simp only [infParallel_ρY, Representation.isName_seqRep_iff] at hv
    simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hq
    have hz_eq : ∀ m n, z (Nat.pair m n) = x m n := fun m n ↦
      (by simpa [Nat.unpair_pair] using hz (Nat.pair m n) : P.ρX.IsName _ _).unique (hw m n)
    refine ⟨fun m n ↦ q (Nat.pair m n), ?_, ?_⟩
    · simp only [infParallel_toMultifunction, Multifunction.mem_infParallel_iff]
      exact fun m n ↦ (hz_eq m n) ▸ hq (Nat.pair m n)
    · simp only [H, infParallel_ρY, Representation.isName_seqRep_iff, unpairSeq_pairSeq]
      exact fun m n ↦ hv (Nat.pair m n)

/-- Idempotence of countable infinite parallelization under strong Weihrauch equivalence:
`P̂̂ ≡_{sW} P̂` unconditionally. -/
theorem infParallel_infParallel_strongWeihrauchEquiv (P : Problem X Y) :
    P.infParallel.infParallel.StrongWeihrauchEquiv P.infParallel :=
  ⟨infParallel_infParallel_strongWeihrauchLe P, strongWeihrauchLe_infParallel_infParallel P⟩

/-- Idempotence of countable infinite parallelization under continuous Weihrauch equivalence:
`P̂̂ ≡_W P̂` unconditionally. -/
theorem infParallel_infParallel_weihrauchEquiv (P : Problem X Y) :
    P.infParallel.infParallel.WeihrauchEquiv P.infParallel :=
  (infParallel_infParallel_strongWeihrauchEquiv P).weihrauchEquiv

end InfiniteParallelization
end Weihrauch.Problem
