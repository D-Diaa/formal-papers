module

public import PaperLib.Probability.GenericChaining.BernsteinChaining

/-!
# Bounded-Set Two-Distance Bernstein Generic Chaining

This module extends Talagrand's two-distance Bernstein generic chaining tail and expectation
inequalities from finite index sets to general nonempty bounded subsets `T ⊆ ℝ^d` for
sample-continuous stochastic processes via monotone finite `1 / (k + 1)`-net approximations.

## Main declarations

* `ProbabilityTheory.bernstein_chaining_bounded_tail_lt`,
  `ProbabilityTheory.bernstein_chaining_bounded_tail_sq_lt`,
  `ProbabilityTheory.bernstein_chaining_bounded_tail_one_le_lt`:
  bounded-set two-distance Bernstein generic chaining tail inequalities for sample-continuous
  processes (`u > 0`, squared-parameter `u > 0`, and linear-in-`u` for `u ≥ 1`).
* `ProbabilityTheory.bernstein_chaining_bounded_integrable_sup_abs_sub`,
  `ProbabilityTheory.bernstein_chaining_bounded_integral_sup_abs_sub_le`,
  `ProbabilityTheory.bernstein_chaining_bounded_integrable_sup_abs_sub_base`,
  `ProbabilityTheory.bernstein_chaining_bounded_integral_sup_abs_sub_base_le`:
  integrability and expectation upper bounds `𝔼[sup |X s - X t|] ≤ 512 * (γ_1(T, d₁) + γ_2(T, d₂))`
  (and base-point versions `sup |X t - X t₀|`) on bounded subsets of `ℝ^d`.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Monotone Finite Net Approximations on Bounded Subsets of `ℝ^d` -/

section NetApproximation

private lemma exists_increasing_finset_nets_bounded {d : ℕ} {T : Set (Fin d → ℝ)}
    (hT : T.Nonempty) (hbdd : Bornology.IsBounded T) :
    ∃ F : ℕ → Finset (Fin d → ℝ),
      (∀ k, (F k).Nonempty) ∧ (∀ k, (F k : Set (Fin d → ℝ)) ⊆ T) ∧
      (∀ k, F k ⊆ F (k + 1)) ∧
      (∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT
  have hcov : ∀ k : ℕ, ∃ N : Finset (Fin d → ℝ), (N : Set (Fin d → ℝ)) ⊆ T ∧
      ∀ t ∈ T, ∃ s ∈ N, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := fun k ↦ by
    let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))
    have hsub : closure T ⊆ ⋃ y : T, Metric.ball y.1 ε := fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball.mpr hxy⟩
    obtain ⟨M, hM⟩ := hbdd.isCompact_closure.elim_finite_subcover
      (fun y : T ↦ Metric.ball y.1 ε) (fun _ ↦ Metric.isOpen_ball) hsub
    refine ⟨M.image Subtype.val, ?_, fun t ht ↦ ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    · obtain ⟨y, hyM, hty⟩ := Set.mem_iUnion₂.mp (hM (subset_closure ht))
      exact ⟨y.1, Finset.mem_image_of_mem Subtype.val hyM, (Metric.mem_ball.mp hty).le⟩
  let N := fun k ↦ (hcov k).choose
  let F := fun k ↦ insert t₀ ((Finset.range (k + 1)).biUnion N)
  refine ⟨F, fun _ ↦ Finset.insert_nonempty _ _, fun k x hx ↦ ?_, fun k x hx ↦ ?_,
    fun k t ht ↦ ?_⟩
  · simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx
    rcases hx with rfl | ⟨j, _, hxj⟩; exacts [ht₀, (hcov j).choose_spec.1 hxj]
  · simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨j, hj, hxj⟩; exacts [Or.inl rfl, Or.inr ⟨j, by omega, hxj⟩]
  · obtain ⟨s, hs, hd⟩ := (hcov k).choose_spec.2 t ht
    exact ⟨s, by simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
                 exact Or.inr ⟨k, Nat.lt_succ_self k, hs⟩, hd⟩

private lemma tendsto_finset_sup'_of_continuous_nets_bounded {d : ℕ} {T : Set (Fin d → ℝ)}
    {F : ℕ → Finset (Fin d → ℝ)} (hFne : ∀ k, (F k).Nonempty)
    (hFsub : ∀ k, (F k : Set (Fin d → ℝ)) ⊆ T)
    (hFnet : ∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    {φ : (Fin d → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : BddAbove (φ '' T)) :
    Tendsto (fun k ↦ (F k).sup' (hFne k) φ) atTop (𝓝 (sSup (φ '' T))) := by
  have hle : ∀ k, (F k).sup' (hFne k) φ ≤ sSup (φ '' T) := fun k ↦
    Finset.sup'_le (hFne k) _ fun t ht ↦ le_csSup hφ_bdd ⟨t, hFsub k ht, rfl⟩
  refine tendsto_order.mpr
    ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun k ↦ (hle k).trans_lt hb⟩
  have hTne : T.Nonempty := by obtain ⟨t₀, ht₀⟩ := hFne 0; exact ⟨t₀, hFsub 0 ht₀⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := exists_lt_of_lt_csSup (hTne.image φ) ha
  obtain ⟨δ, hδp, hδ⟩ :=
    Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t)) (φ t - a) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδp
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨s, hs, hts⟩ := hFnet k t ht
  have hst : dist s t < δ := by
    rw [dist_comm]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hK' : ((K + 1 : ℕ) : ℝ)⁻¹ < δ := by simpa [one_div, Nat.cast_add] using hK
    linarith
  have hdiff : |φ s - φ t| < φ t - a := by simpa [Real.dist_eq] using hδ hst
  exact (by linarith [(abs_lt.mp hdiff).1] : a < φ s).trans_le (Finset.le_sup' φ hs)

private lemma bddAbove_abs_sub_image_of_continuous {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (t₀ : Fin d → ℝ) : BddAbove ((fun t ↦ |φ t - φ t₀|) '' T) :=
  (hbdd.isCompact_closure.image (hφ.sub continuous_const).abs).bddAbove.mono
    (Set.image_mono subset_closure)

private lemma bddAbove_abs_sub_prod_of_continuous {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    BddAbove ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |φ p.1 - φ p.2|) '' (T ×ˢ T)) :=
  ((hbdd.isCompact_closure.prod hbdd.isCompact_closure).image
    ((hφ.comp continuous_fst).sub (hφ.comp continuous_snd)).abs).bddAbove.mono
    (Set.image_mono (Set.prod_mono subset_closure subset_closure))

private lemma tendsto_finset_sup'_prod_of_continuous_nets {d : ℕ} {T : Set (Fin d → ℝ)}
    {F : ℕ → Finset (Fin d → ℝ)} (hFne : ∀ k, (F k).Nonempty)
    (hFsub : ∀ k, (F k : Set (Fin d → ℝ)) ⊆ T)
    (hFnet : ∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    {φ : (Fin d → ℝ) → ℝ} (hφ_cont : Continuous φ) (hbdd : Bornology.IsBounded T) :
    Tendsto
      (fun k ↦ (F k).sup' (hFne k) (fun s ↦ (F k).sup' (hFne k) (fun t ↦ |φ s - φ t|)))
      atTop
      (𝓝 (sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |φ p.1 - φ p.2|) '' (T ×ˢ T)))) := by
  set ψ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦ |φ p.1 - φ p.2|
  have hbdd_ψ := bddAbove_abs_sub_prod_of_continuous hbdd hφ_cont
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun k ↦
    (Finset.sup'_le (hFne k) _ fun s hs ↦ Finset.sup'_le (hFne k) _ fun t ht ↦
      le_csSup hbdd_ψ ⟨(s, t), ⟨hFsub k hs, hFsub k ht⟩, rfl⟩).trans_lt hb⟩
  have hTne : T.Nonempty := by obtain ⟨t₀, ht₀⟩ := hFne 0; exact ⟨t₀, hFsub 0 ht₀⟩
  obtain ⟨_, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, ha_lt⟩ :=
    exists_lt_of_lt_csSup ((hTne.prod hTne).image ψ) ha
  have hψ_cont : Continuous ψ :=
    ((hφ_cont.comp continuous_fst).sub (hφ_cont.comp continuous_snd)).abs
  obtain ⟨δ, hδp, hδ⟩ :=
    Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := (s, t))) (ψ (s, t) - a) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδp
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨s', hs', hss'⟩ := hFnet k s hs; obtain ⟨t', ht', htt'⟩ := hFnet k t ht
  have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hK' : ((K + 1 : ℕ) : ℝ)⁻¹ < δ := by simpa [one_div, Nat.cast_add] using hK
  have hdp : dist (s', t') (s, t) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_comm s' s, dist_comm t' t]
    exact ⟨by linarith, by linarith⟩
  have hdiff : |ψ (s', t') - ψ (s, t)| < ψ (s, t) - a := by simpa [Real.dist_eq] using hδ hdp
  exact (by linarith [(abs_lt.mp hdiff).1] : a < |φ s' - φ t'|).trans_le <|
    (Finset.le_sup' (f := fun t'' ↦ |φ s' - φ t''|) ht').trans
      (Finset.le_sup' (f := fun s'' ↦ (F k).sup' (hFne k) (fun t'' ↦ |φ s'' - φ t''|)) hs')

private lemma measurable_finset_sup'_aux {Ω α : Type*} [MeasurableSpace Ω]
    {T : Finset α} (hT : T.Nonempty) {f : α → Ω → ℝ} (hf : ∀ t ∈ T, Measurable (f t)) :
    Measurable (fun ω ↦ T.sup' hT (fun t ↦ f t ω)) := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have hfun : (fun ω ↦
          (Finset.cons a s has).sup' (Finset.cons_nonempty has) (fun t ↦ f t ω)) =
        fun ω ↦ max (f a ω) (s.sup' hs (fun t ↦ f t ω)) := by
      ext ω; exact Finset.sup'_cons hs _
    rw [hfun]; exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun t ht ↦ hf t (Finset.mem_cons_of_mem ht))

end NetApproximation

/-! ### 2. Bounded-Set Two-Distance Bernstein Generic Chaining -/

section BoundedBernsteinChaining

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {T : Set (Fin d → ℝ)} {d₁ d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
  {X : (Fin d → ℝ) → Ω → ℝ}

section BernsteinHypotheses

variable (hT : T.Nonempty) (hbdd : Bornology.IsBounded T)
  (hd₁_diag : ∀ x ∈ T, d₁ x x = 0) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
  (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
  (hd₂_diag : ∀ x ∈ T, d₂ x x = 0) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
  (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
  (hfin₁ : ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤)
  (hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤)

include hT hbdd hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂

/-- **Bounded-set two-distance Bernstein generic chaining tail inequality (strict, `u > 0`)**:
`μ.real {ω | 256 * (u * γ_1(T, d₁) + √u * γ_2(T, d₂)) < sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 128 * exp (-u)`. -/
theorem bernstein_chaining_bounded_tail_lt
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX : HasBernsteinIncrements μ T d₁ d₂ X)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 256 * (u * gammaFunctional 1 T d₁ + Real.sqrt u * gammaFunctional 2 T d₂) <
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
      128 * Real.exp (-u) := by
  obtain ⟨F, hFne, hFsub, hFmono, hFnet⟩ := exists_increasing_finset_nets_bounded hT hbdd
  set B : ℝ := 256 * (u * gammaFunctional 1 T d₁ + Real.sqrt u * gammaFunctional 2 T d₂)
  set Z : Ω → ℝ := fun ω ↦
    sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))
  set Zk : ℕ → Ω → ℝ := fun k ω ↦
    (F k).sup' (hFne k) (fun s ↦ (F k).sup' (hFne k) (fun t ↦ |X s ω - X t ω|))
  have hZk_mono (ω : Ω) : Monotone (fun k ↦ Zk k ω) := monotone_nat_of_le_succ fun k ↦
    Finset.sup'_le (hFne k) _ fun s hs ↦ Finset.sup'_le (hFne k) _ fun t ht ↦
      (Finset.le_sup' (f := fun r ↦ |X s ω - X r ω|) (hFmono k ht)).trans
        (Finset.le_sup' (f := fun s' ↦ (F (k + 1)).sup' (hFne (k + 1))
          (fun r ↦ |X s' ω - X r ω|)) (hFmono k hs))
  have hZk_tend (ω : Ω) :=
    tendsto_finset_sup'_prod_of_continuous_nets hFne hFsub hFnet (hX_cont ω) hbdd
  have hcov : {ω | B < Z ω} = ⋃ k : ℕ, {ω | B < Zk k ω} := by
    ext ω; simp only [mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ((tendsto_order.mp (hZk_tend ω)).1 B h).exists, fun ⟨k, hk⟩ ↦
      hk.trans_le (Finset.sup'_le (hFne k) _ fun s hs ↦ Finset.sup'_le (hFne k) _ fun t ht ↦
        le_csSup (bddAbove_abs_sub_prod_of_continuous hbdd (hX_cont ω))
          ⟨(s, t), ⟨hFsub k hs, hFsub k ht⟩, rfl⟩)⟩
  have hstep (k : ℕ) : μ.real {ω | B < Zk k ω} ≤ 128 * Real.exp (-u) := by
    have hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y := fun x hx y hy ↦ by
      have h := hd₁_tri x hx y hy x hx; rw [hd₁_diag x hx, hd₁_symm y hy x hx] at h; linarith
    have hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y := fun x hx y hy ↦ by
      have h := hd₂_tri x hx y hy x hx; rw [hd₂_diag x hx, hd₂_symm y hy x hx] at h; linarith
    have hγ₁ :=
      gammaFunctional_mono_finset_subset (hFsub k) hd₁_nn hd₁_symm hd₁_tri hfin₁
    have hγ₂ :=
      gammaFunctional_mono_finset_subset (hFsub k) hd₂_nn hd₂_symm hd₂_tri hfin₂
    have hBk : 128 * (u * gammaFunctional 1 (F k : Set (Fin d → ℝ)) d₁ +
        Real.sqrt u * gammaFunctional 2 (F k : Set (Fin d → ℝ)) d₂) ≤ B := by
      dsimp only [B]; nlinarith [Real.sqrt_nonneg u]
    have hsub_ev : {ω | B < Zk k ω} ⊆
        {ω | 128 * (u * gammaFunctional 1 (F k : Set (Fin d → ℝ)) d₁ +
          Real.sqrt u * gammaFunctional 2 (F k : Set (Fin d → ℝ)) d₂) < Zk k ω} :=
      fun _ hω ↦ lt_of_le_of_lt hBk hω
    exact (measureReal_mono hsub_ev).trans <| bernstein_chaining_tail_lt (hFne k)
      (fun x hx ↦ hd₁_diag x (hFsub k hx))
      (fun x hx y hy ↦ hd₁_symm x (hFsub k hx) y (hFsub k hy))
      (fun x hx y hy z hz ↦ hd₁_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
      (fun x hx ↦ hd₂_diag x (hFsub k hx))
      (fun x hx y hy ↦ hd₂_symm x (hFsub k hx) y (hFsub k hy))
      (fun x hx y hy z hz ↦ hd₂_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
      (hasBernsteinIncrements_def.mpr fun s hs t ht ↦
        hasBernsteinIncrements_def.mp hX s (hFsub k hs) t (hFsub k ht)) hu
  have hle_enn : μ {ω | B < Z ω} ≤ ENNReal.ofReal (128 * Real.exp (-u)) := by
    rw [hcov]
    refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ)
      (fun _ _ hij ω (hω : B < _) ↦ lt_of_lt_of_le hω (hZk_mono ω hij)))
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]; rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hstep k)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Bounded-set squared-parameter tail form**: for every `u > 0`,
`μ.real {ω | 256 * (u^2 * γ_1(T, d₁) + u * γ_2(T, d₂)) < sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 128 * exp (-u^2)`. -/
theorem bernstein_chaining_bounded_tail_sq_lt
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX : HasBernsteinIncrements μ T d₁ d₂ X)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 256 * (u ^ 2 * gammaFunctional 1 T d₁ + u * gammaFunctional 2 T d₂) <
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
      128 * Real.exp (-(u ^ 2)) := by
  have h := bernstein_chaining_bounded_tail_lt hT hbdd hd₁_diag hd₁_symm hd₁_tri hd₂_diag
    hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX (sq_pos_of_pos hu)
  rwa [Real.sqrt_sq hu.le] at h

/-- **Bounded-set linear-in-`u` tail inequality (`u ≥ 1`)**: for every `u ≥ 1`,
`μ.real {ω | 256 * u * (γ_1(T, d₁) + γ_2(T, d₂)) < sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 128 * exp (-u)`. -/
theorem bernstein_chaining_bounded_tail_one_le_lt
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX : HasBernsteinIncrements μ T d₁ d₂ X)
    {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 256 * u * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) <
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
      128 * Real.exp (-u) := by
  have hsqrt : Real.sqrt u ≤ u := by
    have : Real.sqrt u ^ 2 ≤ u ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg u]
  have hle : 256 * (u * gammaFunctional 1 T d₁ + Real.sqrt u * gammaFunctional 2 T d₂) ≤
      256 * u * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) := by
    nlinarith [gammaFunctional_nonneg 2 T d₂]
  have hsub_ev :
      {ω | 256 * u * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) <
          sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ⊆
        {ω | 256 * (u * gammaFunctional 1 T d₁ + Real.sqrt u * gammaFunctional 2 T d₂) <
          sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} := fun _ hω ↦ lt_of_le_of_lt hle hω
  exact (measureReal_mono hsub_ev).trans <| bernstein_chaining_bounded_tail_lt hT hbdd hd₁_diag
    hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX (by linarith)

private lemma bernstein_chaining_bounded_integrable_and_integral_le
    (hX_meas : ∀ t ∈ T, Measurable (X t)) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX : HasBernsteinIncrements μ T d₁ d₂ X) :
    Integrable (fun ω ↦
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))) μ ∧
      ∫ ω, sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))
        ∂μ ≤ 512 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) := by
  obtain ⟨F, hFne, hFsub, hFmono, hFnet⟩ := exists_increasing_finset_nets_bounded hT hbdd
  set Z : Ω → ℝ := fun ω ↦
    sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))
  set Zk : ℕ → Ω → ℝ := fun k ω ↦
    (F k).sup' (hFne k) (fun s ↦ (F k).sup' (hFne k) (fun t ↦ |X s ω - X t ω|))
  have hZk_meas (k : ℕ) : Measurable (Zk k) := measurable_finset_sup'_aux (hFne k) fun s hs ↦
    measurable_finset_sup'_aux (hFne k) fun t ht ↦
      continuous_abs.measurable.comp ((hX_meas s (hFsub k hs)).sub (hX_meas t (hFsub k ht)))
  have hZk_nn (k : ℕ) (ω : Ω) : 0 ≤ Zk k ω := by
    obtain ⟨t₀, ht₀⟩ := hFne k
    exact (abs_nonneg _).trans <| (Finset.le_sup' (f := fun t ↦ |X t₀ ω - X t ω|) ht₀).trans
      (Finset.le_sup' (f := fun s ↦ (F k).sup' (hFne k) (fun t ↦ |X s ω - X t ω|)) ht₀)
  have hZk_mono (ω : Ω) : Monotone (fun k ↦ Zk k ω) := monotone_nat_of_le_succ fun k ↦
    Finset.sup'_le (hFne k) _ fun s hs ↦ Finset.sup'_le (hFne k) _ fun t ht ↦
      (Finset.le_sup' (f := fun r ↦ |X s ω - X r ω|) (hFmono k ht)).trans
        (Finset.le_sup' (f := fun s' ↦ (F (k + 1)).sup' (hFne (k + 1))
          (fun r ↦ |X s' ω - X r ω|)) (hFmono k hs))
  have hZk_tend (ω : Ω) :=
    tendsto_finset_sup'_prod_of_continuous_nets hFne hFsub hFnet (hX_cont ω) hbdd
  have hZ_nn (ω : Ω) : 0 ≤ Z ω :=
    ge_of_tendsto (hZk_tend ω) (Eventually.of_forall fun k ↦ hZk_nn k ω)
  have hZ_meas : Measurable Z :=
    measurable_of_tendsto_metrizable hZk_meas (tendsto_pi_nhds.mpr hZk_tend)
  have hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y := fun x hx y hy ↦ by
    have h := hd₁_tri x hx y hy x hx; rw [hd₁_diag x hx, hd₁_symm y hy x hx] at h; linarith
  have hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y := fun x hx y hy ↦ by
    have h := hd₂_tri x hx y hy x hx; rw [hd₂_diag x hx, hd₂_symm y hy x hx] at h; linarith
  have hZk_lint (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (Zk k ω) ∂μ ≤
      ENNReal.ofReal (512 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂)) := by
    have hXk := hasBernsteinIncrements_def.mpr fun s hs t ht ↦
      hasBernsteinIncrements_def.mp hX s (hFsub k hs) t (hFsub k ht)
    have hint_k := bernstein_chaining_integrable_sup_abs_sub (hFne k)
      (fun x hx ↦ hd₁_diag x (hFsub k hx))
      (fun x hx y hy ↦ hd₁_symm x (hFsub k hx) y (hFsub k hy))
      (fun x hx y hy z hz ↦ hd₁_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
      (fun x hx ↦ hd₂_diag x (hFsub k hx))
      (fun x hx y hy ↦ hd₂_symm x (hFsub k hx) y (hFsub k hy))
      (fun x hx y hy z hz ↦ hd₂_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
      (fun t ht ↦ hX_meas t (hFsub k ht)) hXk
    have hle_k := bernstein_chaining_integral_sup_abs_sub_le (hFne k)
      (fun x hx ↦ hd₁_diag x (hFsub k hx))
      (fun x hx y hy ↦ hd₁_symm x (hFsub k hx) y (hFsub k hy))
      (fun x hx y hy z hz ↦ hd₁_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
      (fun x hx ↦ hd₂_diag x (hFsub k hx))
      (fun x hx y hy ↦ hd₂_symm x (hFsub k hx) y (hFsub k hy))
      (fun x hx y hy z hz ↦ hd₂_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
      (fun t ht ↦ hX_meas t (hFsub k ht)) hXk
    have hγ₁ :=
      gammaFunctional_mono_finset_subset (hFsub k) hd₁_nn hd₁_symm hd₁_tri hfin₁
    have hγ₂ :=
      gammaFunctional_mono_finset_subset (hFsub k) hd₂_nn hd₂_symm hd₂_tri hfin₂
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ (hZk_nn k))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZ_lint : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤
      ENNReal.ofReal (512 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂)) :=
    le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hZk_meas k).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun ω _ _ hij ↦ ENNReal.ofReal_le_ofReal (hZk_mono ω hij))
      (ae_of_all _ fun ω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hZk_tend ω)))
      (Eventually.of_forall hZk_lint)
  refine ⟨⟨hZ_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hZ_nn ω)]
    exact lt_of_le_of_lt hZ_lint ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZ_nn) hZ_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num)
    (add_nonneg (gammaFunctional_nonneg 1 _ _) (gammaFunctional_nonneg 2 _ _))) hZ_lint

/-- Integrability of `sup_{s, t ∈ T} |X s ω - X t ω|` for sample-continuous processes on bounded
`T ⊆ ℝ^d` under two-distance Bernstein increments. -/
theorem bernstein_chaining_bounded_integrable_sup_abs_sub
    (hX_meas : ∀ t ∈ T, Measurable (X t)) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX : HasBernsteinIncrements μ T d₁ d₂ X) :
    Integrable (fun ω ↦
      sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))) μ :=
  (bernstein_chaining_bounded_integrable_and_integral_le hT hbdd hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_meas hX_cont hX).1

/-- **Bounded-set two-distance Bernstein generic chaining expectation bound**:
`∫ ω, sup_{s, t ∈ T} |X s ω - X t ω| ∂μ ≤ 512 * (γ_1(T, d₁) + γ_2(T, d₂))`. -/
theorem bernstein_chaining_bounded_integral_sup_abs_sub_le
    (hX_meas : ∀ t ∈ T, Measurable (X t)) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX : HasBernsteinIncrements μ T d₁ d₂ X) :
    ∫ ω, sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T)) ∂μ ≤
      512 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) :=
  (bernstein_chaining_bounded_integrable_and_integral_le hT hbdd hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_meas hX_cont hX).2

/-- Integrability of `sup_{t ∈ T} |X t ω - X t₀ ω|` for sample-continuous processes on bounded
`T ⊆ ℝ^d` and base point `t₀ ∈ T`. -/
theorem bernstein_chaining_bounded_integrable_sup_abs_sub_base
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T) (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX : HasBernsteinIncrements μ T d₁ d₂ X) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)) μ := by
  have hint := bernstein_chaining_bounded_integrable_sup_abs_sub hT hbdd hd₁_diag hd₁_symm
    hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_meas hX_cont hX
  obtain ⟨F, hFne, hFsub, _, hFnet⟩ := exists_increasing_finset_nets_bounded hT hbdd
  have hmeas : Measurable (fun ω ↦ sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)) :=
    measurable_of_tendsto_metrizable
      (fun k ↦ measurable_finset_sup'_aux (hFne k) fun t ht ↦
        continuous_abs.measurable.comp ((hX_meas t (hFsub k ht)).sub (hX_meas t₀ ht₀)))
      (tendsto_pi_nhds.mpr fun ω ↦ tendsto_finset_sup'_of_continuous_nets_bounded hFne hFsub hFnet
        ((hX_cont ω).sub continuous_const).abs
        (bddAbove_abs_sub_image_of_continuous hbdd (hX_cont ω) t₀))
  refine hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans
    (le_csSup (bddAbove_abs_sub_image_of_continuous hbdd (hX_cont ω) t₀) ⟨t₀, ht₀, rfl⟩))]
  exact csSup_le (hT.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸
    le_csSup (bddAbove_abs_sub_prod_of_continuous hbdd (hX_cont ω)) ⟨(t, t₀), ⟨ht, ht₀⟩, rfl⟩

/-- **Bounded-set base-point Bernstein chaining expectation bound**: for `t₀ ∈ T`,
`∫ ω, sup_{t ∈ T} |X t ω - X t₀ ω| ∂μ ≤ 512 * (γ_1(T, d₁) + γ_2(T, d₂))`. -/
theorem bernstein_chaining_bounded_integral_sup_abs_sub_base_le
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T) (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX : HasBernsteinIncrements μ T d₁ d₂ X) :
    ∫ ω, sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T) ∂μ ≤
      512 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) := by
  have hint₁ := bernstein_chaining_bounded_integrable_sup_abs_sub_base hT hbdd hd₁_diag hd₁_symm
    hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ ht₀ hX_meas hX_cont hX
  have hint₂ := bernstein_chaining_bounded_integrable_sup_abs_sub hT hbdd hd₁_diag hd₁_symm
    hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_meas hX_cont hX
  refine (integral_mono hint₁ hint₂ fun ω ↦ csSup_le (hT.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸
    le_csSup (bddAbove_abs_sub_prod_of_continuous hbdd (hX_cont ω))
      ⟨(t, t₀), ⟨ht, ht₀⟩, rfl⟩).trans ?_
  exact bernstein_chaining_bounded_integral_sup_abs_sub_le hT hbdd hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_meas hX_cont hX

end BernsteinHypotheses

end BoundedBernsteinChaining

/-! ### 3. Non-Vacuity Witness on the Unit Ball of `Fin 2 → ℝ` -/

section NonVacuity

/-- Explicit active witness for bounded-set two-distance Bernstein chaining on `Fin 2 → ℝ`:
the linear Gaussian process `X t ω = ω * t 0` under `gaussianReal 0 1` indexed by the closed unit
ball `T = Metric.closedBall 0 1` satisfies all hypotheses with `d₁ = 0`,
`d₂(x, y) = √2 |x 0 - y 0|`, `0 < γ_2(T, d₂)`, and the bounded-set expectation bound. -/
theorem exists_bounded_bernstein_chaining_witness :
    ∃ (T : Set (Fin 2 → ℝ)) (d₁ d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (X : (Fin 2 → ℝ) → ℝ → ℝ),
      T.Nonempty ∧ Bornology.IsBounded T ∧
      HasBernsteinIncrements (gaussianReal 0 1) T d₁ d₂ X ∧
      0 < gammaFunctional 2 T d₂ ∧
      ∫ ω, sSup ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))
        ∂(gaussianReal 0 1) ≤ 512 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) := by
  let T : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) 1
  let d₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  let d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ Real.sqrt 2 * |x 0 - y 0|
  let X : (Fin 2 → ℝ) → ℝ → ℝ := fun t ω ↦ ω * t 0
  have hTne : T.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hTbdd : Bornology.IsBounded T := Metric.isBounded_closedBall
  have hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x := fun x _ y _ ↦ by
    simp only [d₂, abs_sub_comm]
  have hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z := fun x _ y _ z _ ↦ by
    dsimp only [d₂]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le (x 0) (y 0) (z 0)) (Real.sqrt_nonneg 2)
  have hfin₁ : ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.zero_ne_top ?_
    rw [ennrealGamma_of_nonempty hTne]
    exact (iInf₂_le (fun _ ↦ {0}) (isAdmissibleSeq_const_singleton
      (Metric.mem_closedBall_self zero_le_one))).trans (by simp [d₁])
  have hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤ := by
    have hle1 : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≤
        ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) := by
      rw [ennrealGamma_of_nonempty hTne, ennrealGamma_of_nonempty hTne]
      exact iInf₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ tsum_le_tsum fun n ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))) _
    have hle_norm : ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≤
        ENNReal.ofReal (Real.sqrt 2) *
          ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal ‖x - y‖) := by
      rw [← ennrealGamma_const_mul ENNReal.ofReal_ne_top]
      refine ennrealGamma_mono_dist fun x _ y _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
      exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) 0) (Real.sqrt_nonneg 2)
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.sqrt 2))
        (ennrealGamma_one_ne_top_of_subset_closedBall zero_le_one subset_rfl))
      (hle1.trans hle_norm)
  have hX : HasBernsteinIncrements (gaussianReal 0 1) T d₁ d₂ X := by
    refine hasBernsteinIncrements_of_hasSubgaussianMGF (fun x _ y _ ↦ by positivity) ?_
    intro s _ t _
    have hsub : (fun ω : ℝ ↦ X s ω - X t ω) = fun ω ↦ (s 0 - t 0) * ω := by
      ext ω; dsimp only [X]; ring
    rw [hsub]
    have hid : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
      ⟨fun u ↦ integrable_exp_mul_gaussianReal u, fun u ↦ by rw [mgf_id_gaussianReal]; simp⟩
    have hnn : (⟨d₂ s t ^ 2 / 2, by positivity⟩ : ℝ≥0) = ⟨(s 0 - t 0) ^ 2, sq_nonneg _⟩ * 1 := by
      apply NNReal.eq
      change d₂ s t ^ 2 / 2 = (s 0 - t 0) ^ 2 * 1
      simp only [d₂, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
      ring
    rw [hnn]
    exact hid.const_mul (s 0 - t 0)
  have hpos : 0 < gammaFunctional 2 T d₂ := by
    let e : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have heT : e ∈ T := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp [e]
    have hdiam := dist_le_two_mul_gammaFunctional (p := 2) (T := T) (d := d₂)
      (fun x _ y _ ↦ by positivity) hd₂_symm hd₂_tri hfin₂
      (Metric.mem_closedBall_self zero_le_one) heT
    have hdist : d₂ 0 e = Real.sqrt 2 := by
      simp only [d₂, e, Pi.zero_apply, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  refine ⟨T, d₁, d₂, X, hTne, hTbdd, hX, hpos, ?_⟩
  exact bernstein_chaining_bounded_integral_sup_abs_sub_le hTne hTbdd
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num [d₁])
    (fun x _ ↦ by simp [d₂]) hd₂_symm hd₂_tri hfin₁ hfin₂
    (fun t _ ↦ measurable_id.mul measurable_const)
    (fun ω ↦ continuous_const.mul (continuous_apply 0)) hX

end NonVacuity

end ProbabilityTheory
