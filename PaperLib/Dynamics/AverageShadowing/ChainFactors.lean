module

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification

/-!
# Product Closure, Factor Inheritance, Conjugacy Invariance, and Witnesses

Product closure, surjective factor inheritance, uniform-equivalence conjugacy invariance, and
nontrivial negative witnesses for chain mixing, shadowing, average shadowing (ASP), asymptotic
average shadowing (AASP), specification, and almost specification.

## Main declarations

- `Dynamics.HasAsymptoticAvgShadowing.prod`, `Dynamics.HasAvgShadowing.prod`,
  `Dynamics.IsChainMixing.prod`: closure under Cartesian products with the `max` metric.
- `Dynamics.IsChainMixing.of_surjective_semiconj_uniformContinuous`,
  `Dynamics.IsChainMixing.of_surjective_semiconj_compact`,
  `Dynamics.HasSpecification.of_surjective_semiconj_compact`,
  `Dynamics.HasAlmostWeakSpecification.of_surjective_semiconj_compact`,
  `Dynamics.HasAlmostSpecification.of_surjective_semiconj_compact`,
  `Dynamics.HasAsymptoticAvgShadowing.of_surjective_semiconj_compact`: surjective factor
  inheritance.
- `Dynamics.isChainMixing_iff_of_uniformEquiv`,
  `Dynamics.hasAlmostSpecification_iff_of_uniformEquiv`,
  `Dynamics.hasAsymptoticAvgShadowing_iff_of_uniformEquiv`,
  `Dynamics.hasAvgShadowing_iff_of_uniformEquiv`: uniform-equivalence conjugacy invariance.
- `Dynamics.not_hasAlmostSpecification_id`, `Dynamics.not_hasAvgShadowing_id`,
  `Dynamics.not_hasAsymptoticAvgShadowing_id`, `Dynamics.not_isChainMixing_id_real`,
  `Dynamics.not_isChainMixing_id_bool`, `Dynamics.not_hasShadowing_id_real`: nontrivial negative
  witnesses for the identity map.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics
open Filter
open scoped Topology

/-! ### Product closure and surjective factor inheritance -/

section ProductsAndFactors

private lemma prod_map_iterate_apply {X Y : Type*} (T : X → X) (S : Y → Y) (n : ℕ) (p : X × Y) :
    (Prod.map T S)^[n] p = (T^[n] p.1, S^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih]; rfl

/-- Product closure of `HasAsymptoticAvgShadowing` on `X × Y` equipped with the product `max`
metric. -/
theorem HasAsymptoticAvgShadowing.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : X → X} {S : Y → Y} (hT : HasAsymptoticAvgShadowing T)
    (hS : HasAsymptoticAvgShadowing S) : HasAsymptoticAvgShadowing (Prod.map T S) := by
  intro p hp
  have hp1 : IsAsymptoticAvgPseudoOrbit T (fun j ↦ (p j).1) := by
    refine squeeze_zero (avg_dist_nonneg _ _) (fun n ↦ ?_) hp
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hp2 : IsAsymptoticAvgPseudoOrbit S (fun j ↦ (p j).2) := by
    refine squeeze_zero (avg_dist_nonneg _ _) (fun n ↦ ?_) hp
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
    rw [Prod.dist_eq]; exact le_max_right _ _
  obtain ⟨z₁, hz₁⟩ := hT (fun j ↦ (p j).1) hp1
  obtain ⟨z₂, hz₂⟩ := hS (fun j ↦ (p j).2) hp2
  refine ⟨(z₁, z₂), squeeze_zero (g := fun n : ℕ ↦
      (∑ j ∈ Finset.range n, dist (T^[j] z₁) (p j).1) / (n : ℝ) +
        (∑ j ∈ Finset.range n, dist (S^[j] z₂) (p j).2) / (n : ℝ))
      (avg_dist_nonneg _ _) (fun n ↦ ?_) (by simpa only [add_zero] using hz₁.add hz₂)⟩
  have hle :
      ∑ j ∈ Finset.range n, dist ((Prod.map T S)^[j] (z₁, z₂)) (p j) ≤
        ∑ j ∈ Finset.range n, dist (T^[j] z₁) (p j).1 +
          ∑ j ∈ Finset.range n, dist (S^[j] z₂) (p j).2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [prod_map_iterate_apply, Prod.dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  rw [← add_div]; exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)

/-- Product closure of `HasAvgShadowing` on `X × Y` equipped with the product `max` metric. -/
theorem HasAvgShadowing.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : X → X} {S : Y → Y} (hT : HasAvgShadowing T) (hS : HasAvgShadowing S) :
    HasAvgShadowing (Prod.map T S) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hsh₁⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hsh₂⟩ := hS (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
  obtain ⟨N, hN1, hN⟩ := hp
  have hp1 : IsDeltaAvgPseudoOrbit T δ₁ (fun j ↦ (p j).1) := by
    refine ⟨N, hN1, fun n hn k ↦ lt_of_le_of_lt ?_ (lt_of_lt_of_le (hN n hn k) (min_le_left _ _))⟩
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hp2 : IsDeltaAvgPseudoOrbit S δ₂ (fun j ↦ (p j).2) := by
    refine ⟨N, hN1, fun n hn k ↦ lt_of_le_of_lt ?_ (lt_of_lt_of_le (hN n hn k) (min_le_right _ _))⟩
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
    rw [Prod.dist_eq]; exact le_max_right _ _
  obtain ⟨z₁, hbdd₁, hz₁⟩ := hsh₁ _ hp1
  obtain ⟨z₂, hbdd₂, hz₂⟩ := hsh₂ _ hp2
  let u : ℕ → ℝ :=
    fun n ↦ (∑ j ∈ Finset.range n, dist ((Prod.map T S)^[j] (z₁, z₂)) (p j)) / (n : ℝ)
  let u₁ : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range n, dist (T^[j] z₁) (p j).1) / (n : ℝ)
  let u₂ : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range n, dist (S^[j] z₂) (p j).2) / (n : ℝ)
  have hle : ∀ n, u n ≤ u₁ n + u₂ n := fun n ↦ by
    dsimp only [u, u₁, u₂]
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
    rw [prod_map_iterate_apply, Prod.dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  have hbdd₁₂ : atTop.IsBoundedUnder (· ≤ ·) (u₁ + u₂) := isBoundedUnder_le_add hbdd₁ hbdd₂
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) u := hbdd₁₂.mono_le (Eventually.of_forall hle)
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) u :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Eventually.of_forall (avg_dist_nonneg _ _)).frequently
  have hcob₂ : atTop.IsCoboundedUnder (· ≤ ·) u₂ :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Eventually.of_forall (avg_dist_nonneg _ _)).frequently
  have hgb₁ : atTop.IsBoundedUnder (· ≥ ·) u₁ :=
    isBoundedUnder_of ⟨0, fun n ↦ avg_dist_nonneg _ _ n⟩
  have hle_sum : limsup u atTop ≤ limsup (u₁ + u₂) atTop :=
    limsup_le_limsup (Eventually.of_forall hle) hcob hbdd₁₂
  refine ⟨(z₁, z₂), hbdd, by linarith [hle_sum, limsup_add_le hgb₁ hbdd₁ hcob₂ hbdd₂, hz₁, hz₂]⟩

/-- Product closure of `IsChainMixing` on `X × Y` equipped with the product `max` metric. -/
theorem IsChainMixing.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : X → X} {S : Y → Y} (hT : IsChainMixing T) (hS : IsChainMixing S) :
    IsChainMixing (Prod.map T S) := by
  intro δ hδ
  obtain ⟨M₁, hM₁, hcm₁⟩ := hT δ hδ
  obtain ⟨M₂, hM₂, hcm₂⟩ := hS δ hδ
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun p q n hn ↦ ?_⟩
  obtain ⟨z₁, hz₁0, hz₁n, hc₁⟩ := hcm₁ p.1 q.1 n (le_trans (le_max_left _ _) hn)
  obtain ⟨z₂, hz₂0, hz₂n, hc₂⟩ := hcm₂ p.2 q.2 n (le_trans (le_max_right _ _) hn)
  refine ⟨fun k ↦ (z₁ k, z₂ k), Prod.ext hz₁0 hz₂0, Prod.ext hz₁n hz₂n, fun k hk ↦ ?_⟩
  rw [Prod.map_apply, Prod.dist_eq]
  exact max_le (hc₁ k hk) (hc₂ k hk)

/-- Factor inheritance of `IsChainMixing` under a uniformly continuous surjective semiconjugacy. -/
theorem IsChainMixing.of_surjective_semiconj_uniformContinuous {Z X : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hπ : UniformContinuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T)
    (hF : IsChainMixing F) : IsChainMixing T := by
  intro δ hδ
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp hπ δ hδ
  obtain ⟨M, hM, hcm⟩ := hF (η / 2) (half_pos hη)
  refine ⟨M, hM, fun x y n hn ↦ ?_⟩
  obtain ⟨x', rfl⟩ := hsurj x; obtain ⟨y', rfl⟩ := hsurj y
  obtain ⟨z, hz0, hzn, hz⟩ := hcm x' y' n hn
  refine ⟨fun k ↦ π (z k), congrArg π hz0, congrArg π hzn, fun k hk ↦ ?_⟩
  rw [← hsemi (z k)]; exact (huc (lt_of_le_of_lt (hz k hk) (half_lt_self hη))).le

/-- Compact factor inheritance of `IsChainMixing`. -/
theorem IsChainMixing.of_surjective_semiconj_compact {Z X : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T)
    (hF : IsChainMixing F) : IsChainMixing T :=
  IsChainMixing.of_surjective_semiconj_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous hπ) hsurj hsemi hF

private lemma hasGapShadowing_of_surjective_semiconj_compact {Z X : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T) {ε δ : ℝ}
    (huc : ∀ z₁ z₂ : Z, dist z₁ z₂ < δ → dist (π z₁) (π z₂) < ε) {L : ℕ → ℕ}
    (hF : HasGapShadowing F δ L) : HasGapShadowing T ε L := by
  intro k hk x a b hab hgap
  choose lift hlift using fun j ↦ hsurj (x j)
  obtain ⟨w, hw⟩ := hF k hk lift a b hab hgap
  refine ⟨π w, fun j i hi1 hi2 ↦ ?_⟩
  rw [← hsemi.iterate_right i w, ← hlift j, ← hsemi.iterate_right (i - a j) (lift j)]
  exact huc _ _ (hw j i hi1 hi2)

/-- Compact factor inheritance of `HasSpecification`. -/
theorem HasSpecification.of_surjective_semiconj_compact {Z X : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T)
    (hF : HasSpecification F) : HasSpecification T := fun ε hε ↦
  let ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hπ) ε hε
  let ⟨M, hM⟩ := hF δ hδ
  ⟨M, hasGapShadowing_of_surjective_semiconj_compact hsurj hsemi (fun _ _ h ↦ huc h) hM⟩

/-- Compact factor inheritance of `HasAlmostWeakSpecification`. -/
theorem HasAlmostWeakSpecification.of_surjective_semiconj_compact {Z X : Type*}
    [PseudoMetricSpace Z] [CompactSpace Z] [PseudoMetricSpace X] {π : Z → X} {F : Z → Z}
    {T : X → X} (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hsemi : Function.Semiconj π F T) (hF : HasAlmostWeakSpecification F) :
    HasAlmostWeakSpecification T := fun ε hε ↦
  let ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hπ) ε hε
  let ⟨L, hL, hshad⟩ := hF δ hδ
  ⟨L, hL, hasGapShadowing_of_surjective_semiconj_compact hsurj hsemi (fun _ _ h ↦ huc h) hshad⟩

private lemma hasAlmostSpecification_of_surjective_semiconj_uniformContinuous {Z X : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hπ : UniformContinuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T)
    (hF : HasAlmostSpecification F) : HasAlmostSpecification T := by
  classical
  obtain ⟨g, hg, N, hN⟩ := hF
  have huc := Metric.uniformContinuous_iff.mp hπ
  have hδ : ∀ ε : ℝ, ∃ δ : ℝ, 0 < ε →
      0 < δ ∧ ∀ z₁ z₂ : Z, dist z₁ z₂ < δ → dist (π z₁) (π z₂) < ε := fun ε ↦ by
    by_cases hε : 0 < ε
    · obtain ⟨δ, hδpos, hmap⟩ := huc ε hε; exact ⟨δ, fun _ ↦ ⟨hδpos, fun _ _ h ↦ hmap h⟩⟩
    · exact ⟨1, fun h' ↦ absurd h' hε⟩
  choose δ hδspec using hδ
  refine ⟨fun ε n ↦ g (δ ε) n, fun ε hε ↦ hg (δ ε) (hδspec ε hε).1, fun ε ↦ N (δ ε),
    fun k hk x εv hε n hn ↦ ?_⟩
  choose lift hlift using fun j ↦ hsurj (x j)
  obtain ⟨w, hw⟩ := hN k hk lift (fun j ↦ δ (εv j)) (fun j ↦ (hδspec _ (hε j)).1) n hn
  refine ⟨π w, fun j ↦ le_trans (Set.ncard_le_ncard ?_ ?_) (hw j)⟩
  · intro r hr
    refine ⟨hr.1, ?_⟩
    by_contra! hlt
    have hdist :
        dist (T^[r] (T^[∑ i : Fin j.1, n ⟨i.1, by omega⟩] (π w))) (T^[r] (x j)) < εv j := by
      rw [← Function.iterate_add_apply, ← hsemi.iterate_right, ← hlift j, ← hsemi.iterate_right,
        Function.iterate_add_apply]
      exact (hδspec _ (hε j)).2 _ _ hlt
    linarith [hr.2]
  · exact (Set.finite_lt_nat (n j)).subset fun _ h ↦ h.1

/-- Compact factor inheritance of `HasAlmostSpecification`. -/
theorem HasAlmostSpecification.of_surjective_semiconj_compact {Z X : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T)
    (hF : HasAlmostSpecification F) : HasAlmostSpecification T :=
  hasAlmostSpecification_of_surjective_semiconj_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous hπ) hsurj hsemi hF

private lemma exists_stage_mem_of_strictMono {M : ℕ → ℕ} (hM0 : M 0 = 0) (hMmono : StrictMono M)
    (n : ℕ) : ∃ m : ℕ, M m ≤ n ∧ n < M (m + 1) := by
  classical
  have hex : ∃ m : ℕ, n < M (m + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hMmono.id_le (n + 1))⟩
  have hspec := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero => exact ⟨0, by rw [hM0]; exact Nat.zero_le n, by simpa only [hfind] using hspec⟩
  | succ m' =>
    have hnot : ¬ n < M (m' + 1) :=
      Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self m')
    exact ⟨m' + 1, Nat.le_of_not_lt hnot, by simpa only [hfind] using hspec⟩

private lemma stage_mem_unique_of_strictMono {M : ℕ → ℕ} (hMmono : StrictMono M)
    {n m₁ m₂ : ℕ} (h₁ : M m₁ ≤ n ∧ n < M (m₁ + 1)) (h₂ : M m₂ ≤ n ∧ n < M (m₂ + 1)) :
    m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact absurd (lt_of_lt_of_le h₁.2 (hMmono.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h₂.1)
  · rfl
  · exact absurd (lt_of_lt_of_le h₂.2 (hMmono.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h₁.1)

/-- Compact factor inheritance of `HasAsymptoticAvgShadowing`. -/
theorem HasAsymptoticAvgShadowing.of_surjective_semiconj_compact {Z X : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [PseudoMetricSpace X] {π : Z → X} {F : Z → Z} {T : X → X}
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π F T)
    (hT : Continuous T) (hF : HasAsymptoticAvgShadowing F) : HasAsymptoticAvgShadowing T := by
  classical
  intro x hx
  have : CompactSpace X := ⟨by
    rw [← Set.image_univ_of_surjective hsurj]; exact isCompact_univ.image hπ⟩
  let DZ : ℝ := Metric.diam (Set.univ : Set Z)
  have hDZ : 0 ≤ DZ := Metric.diam_nonneg
  let L : ℕ → ℕ := fun m ↦ m + 1
  have hL : ∀ m, 1 ≤ L m := Nat.succ_pos
  obtain ⟨M, C_cnt, hM0, hMmono, _hC_pos, hM_succ, hM_growth, hcesaro⟩ :=
    exists_stage_cesaro_tendsto_zero hT hx (fun _ ↦ 0) L hL
      (fun m ↦ by simp only [Nat.cast_zero, zero_div]; positivity)
  let B : ℕ → ℕ := L
  have hB : ∀ m, 1 ≤ B m := hL
  have hM_succ' : ∀ k, M (k + 1) = M k + C_cnt k * B k := fun k ↦ by
    simpa only [zero_add] using hM_succ k
  choose lift hlift using hsurj
  let st : ℕ → ℕ := fun j ↦ (exists_stage_mem_of_strictMono hM0 hMmono j).choose
  have hst : ∀ j, M (st j) ≤ j ∧ j < M (st j + 1) :=
    fun j ↦ (exists_stage_mem_of_strictMono hM0 hMmono j).choose_spec
  let z : ℕ → Z := fun j ↦
    F^[(j - M (st j)) % B (st j)] (lift (x (M (st j) + ((j - M (st j)) / B (st j)) * B (st j))))
  have hz_step : ∀ j, (j - M (st j)) % B (st j) + 1 < B (st j) →
      dist (F (z j)) (z (j + 1)) = 0 := fun j hr ↦ by
    have hj1 : M (st j) ≤ j + 1 ∧ j + 1 < M (st j + 1) := by
      have hsub := hM_succ' (st j)
      have hdiv := Nat.div_add_mod (j - M (st j)) (B (st j)); rw [mul_comm] at hdiv
      have hj_b := hst j
      have hlt : (j - M (st j)) / B (st j) < C_cnt (st j) :=
        (Nat.div_lt_iff_lt_mul (hB _)).mpr (by omega)
      have hmul := Nat.mul_le_mul_right (B (st j)) hlt; rw [Nat.succ_mul] at hmul; omega
    have hst1 : st (j + 1) = st j := stage_mem_unique_of_strictMono hMmono (hst (j + 1)) hj1
    have heq_sub : j + 1 - M (st j) =
        B (st j) * ((j - M (st j)) / B (st j)) + ((j - M (st j)) % B (st j) + 1) := by
      have := Nat.div_add_mod (j - M (st j)) (B (st j)); have := (hst j).1; omega
    have hz1 : z (j + 1) = F (z j) := by
      dsimp only [z]
      rw [hst1, heq_sub, Nat.mul_add_div (hB _), Nat.div_eq_of_lt hr, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Function.iterate_succ_apply']
    rw [hz1, dist_self]
  have hz_aapo : IsAsymptoticAvgPseudoOrbit F z := by
    rw [isAsymptoticAvgPseudoOrbit_iff, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < η / (5 * (DZ + 1)) by positivity)
    refine ⟨M (m₀ + 1), fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (hM0 ▸ hMmono (Nat.succ_pos m₀)) hn
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)]
    obtain ⟨m, hm1, hm2⟩ := exists_stage_mem_of_strictMono hM0 hMmono n
    have hm_ge : m₀ + 1 ≤ m := by
      by_contra! hlt
      exact absurd (lt_of_le_of_lt hn (lt_of_lt_of_le hm2 (hMmono.monotone hlt))) (lt_irrefl _)
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hMm_eq : M (m - 1 + 1) = M m := congrArg M (Nat.sub_add_cancel (by omega))
    have hprev_le : (m + 1) * M (m - 1) ≤ n := by
      have hg := hM_growth (m - 1)
      have hm_eq2 : m - 1 + 2 = m + 1 := by omega
      rw [hm_eq2, hMm_eq] at hg
      exact le_trans (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hg) hm1
    let J := (Finset.range n).filter (fun j ↦ ¬ (j - M (st j)) % B (st j) + 1 < B (st j))
    have hcard_ico : ∀ A K len : ℕ,
        ((Finset.Ico A K).filter (fun j ↦ (j - A) % len + 1 = len)).card ≤ K / len + 1 := by
      intro A K len; rw [← Finset.card_range (K / len + 1)]
      refine Finset.card_le_card_of_injOn (fun j ↦ (j - A) / len) (fun j hj ↦ ?_)
        fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
        have d1 := Nat.div_add_mod (j₁ - A) len; have d2 := Nat.div_add_mod (j₂ - A) len
        dsimp only at heq; rw [heq] at d1; omega
    have hJ_card : J.card ≤ M (m - 1) + (n / B (m - 1) + 1) + (n / B m + 1) := by
      let J₁ := (Finset.Ico (M (m - 1)) (M m)).filter
        (fun j ↦ (j - M (m - 1)) % B (m - 1) + 1 = B (m - 1))
      let J₂ := (Finset.Ico (M m) n).filter (fun j ↦ (j - M m) % B m + 1 = B m)
      have hsub : J ⊆ Finset.range (M (m - 1)) ∪ J₁ ∪ J₂ := fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rcases lt_or_ge j (M (m - 1)) with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h1))
        · rcases lt_or_ge j (M m) with h2 | h2
          · have hstj := stage_mem_unique_of_strictMono hMmono (hst j)
              ⟨h1, by rwa [← hMm_eq] at h2⟩
            have hlt := Nat.mod_lt (j - M (m - 1)) (hB (m - 1)); have hge := hj.2; rw [hstj] at hge
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, by omega⟩))
          · have hstj := stage_mem_unique_of_strictMono hMmono (hst j) ⟨h2, lt_trans hj.1 hm2⟩
            have hlt := Nat.mod_lt (j - M m) (hB m); have hge := hj.2; rw [hstj] at hge
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2, hj.1⟩, by omega⟩)
      exact (Finset.card_le_card hsub).trans (((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]))
          _)).trans
        (Nat.add_le_add (Nat.add_le_add le_rfl ((hcard_ico _ _ _).trans
          (Nat.add_le_add_right (Nat.div_le_div_right hm1) _))) (hcard_ico _ _ _)))
    have hdiv_le : ∀ len : ℕ, ((n / len : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (len : ℝ) := fun len ↦ by
      rcases eq_or_ne len 0 with rfl | h0
      · simp
      · rw [div_le_div_iff₀ hn_real (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)), one_mul]
        exact_mod_cast Nat.div_mul_le_self n len
    have hJ_div : (J.card : ℝ) / (n : ℝ) ≤ 5 / (m : ℝ) := by
      have h1 : (J.card : ℝ) ≤ (M (m - 1) : ℝ) + (n / B (m - 1) : ℕ) + (n / B m : ℕ) + 2 := by
        exact_mod_cast hJ_card.trans (by omega)
      have h2 : (B (m - 1) : ℝ) = (m : ℝ) := by dsimp only [B, L]; norm_cast; omega
      have h3 : (m : ℝ) ≤ (B m : ℝ) := by dsimp only [B, L]; norm_cast; omega
      have hn_ge_m : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (hMmono.id_le m) hm1
      have hm1_le : (M (m - 1) : ℝ) / (n : ℝ) ≤ 1 / (m : ℝ) := by
        rw [div_le_div_iff₀ hn_real hm_real]
        have : (M (m - 1) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (by nlinarith) hprev_le
        linarith
      calc (J.card : ℝ) / (n : ℝ)
          ≤ ((M (m - 1) : ℝ) + (n / B (m - 1) : ℕ) + (n / B m : ℕ) + 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right h1 hn_real.le
        _ = (M (m - 1) : ℝ) / (n : ℝ) + ((n / B (m - 1) : ℕ) : ℝ) / (n : ℝ) +
              ((n / B m : ℕ) : ℝ) / (n : ℝ) + 2 / (n : ℝ) := by ring
        _ ≤ 1 / (m : ℝ) + 1 / (B (m - 1) : ℝ) + 1 / (B m : ℝ) + 2 / (m : ℝ) :=
            add_le_add (add_le_add (add_le_add hm1_le (hdiv_le _)) (hdiv_le _))
              (div_le_div_of_nonneg_left (by norm_num) hm_real hn_ge_m)
        _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) + 2 / (m : ℝ) := by
            rw [h2]; exact add_le_add
              (add_le_add le_rfl (one_div_le_one_div_of_le hm_real h3)) le_rfl
        _ = 5 / (m : ℝ) := by ring
    refine avg_dist_lt_of_bad_ratio (fun j ↦ F (z j)) (fun j ↦ z (j + 1)) hn_pos J hDZ le_rfl
      (fun j _ ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
        (Set.mem_univ _) (Set.mem_univ _))
      (fun j hj hnot ↦ hz_step j (lt_of_not_ge fun hge ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, not_lt_of_ge hge⟩)) ▸ le_rfl)
      hJ_div ?_
    have hm_ge' : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hm_lt : (1 : ℝ) / (m : ℝ) < η / (5 * (DZ + 1)) :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hm_ge') hm₀
    calc (5 / (m : ℝ)) * DZ + 0 ≤ 5 * (DZ + 1) * (1 / (m : ℝ)) := by
          have : (5 / (m : ℝ)) * DZ = 5 * DZ * (1 / (m : ℝ)) := by ring
          have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
          nlinarith
      _ < 5 * (DZ + 1) * (η / (5 * (DZ + 1))) := mul_lt_mul_of_pos_left hm_lt (by positivity)
      _ = η := by field_simp
  obtain ⟨w, hw⟩ := hF z hz_aapo
  have hπw : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] (π w)) (π (z j))) / (n : ℝ))
      atTop (𝓝 0) :=
    (tendsto_cesaro_of_uniformContinuous (CompactSpace.uniformContinuous_of_continuous hπ)
      hw).congr fun n ↦ by
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hsemi.iterate_right]
  have hzx : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (π (z j)) (x j)) / (n : ℝ))
      atTop (𝓝 0) :=
    hcesaro (fun j ↦ π (z j)) 0 fun m _ n _ _ ↦ ⟨∅, by simp, fun k _ q hq _ r hr _ _ ↦ by
      have hst_sr : st (M k + q * (0 + L k) + 0 + r) = k := by
        rw [zero_add, add_zero]
        refine stage_mem_unique_of_strictMono hMmono (hst _) ⟨by omega, ?_⟩
        have hM_s := hM_succ' k
        have hmul : (q + 1) * B k ≤ C_cnt k * B k := Nat.mul_le_mul_right _ hq
        rw [Nat.succ_mul] at hmul
        dsimp only [B] at hM_s hmul; omega
      have hsub : M k + q * (0 + L k) + 0 + r - M k = B k * q + r := by
        dsimp only [B]; rw [zero_add, add_zero, add_assoc, Nat.add_sub_cancel_left, mul_comm]
      dsimp only [z]
      rw [hst_sr, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (hB k),
        Nat.div_eq_of_lt hr, add_zero, hsemi.iterate_right, hlift, zero_add, add_zero, dist_self]
      positivity⟩
  refine ⟨π w, squeeze_zero (g := fun n : ℕ ↦
      (∑ j ∈ Finset.range n, dist (T^[j] (π w)) (π (z j))) / (n : ℝ) +
        (∑ j ∈ Finset.range n, dist (π (z j)) (x j)) / (n : ℝ))
      (avg_dist_nonneg _ _) (fun n ↦ ?_) (by simpa only [add_zero] using hπw.add hzx)⟩
  have hle : ∑ j ∈ Finset.range n, dist (T^[j] (π w)) (x j) ≤
      ∑ j ∈ Finset.range n, dist (T^[j] (π w)) (π (z j)) +
        ∑ j ∈ Finset.range n, dist (π (z j)) (x j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ dist_triangle _ _ _
  rw [← add_div]; exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)

end ProductsAndFactors

/-! ### Uniform-equivalence conjugacy invariance -/

section UniformEquivInvariance

private lemma semiconj_symm_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S) :
    Function.Semiconj e.symm S T := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

/-- Chain mixing is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem isChainMixing_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S) :
    IsChainMixing T ↔ IsChainMixing S :=
  ⟨IsChainMixing.of_surjective_semiconj_uniformContinuous e.uniformContinuous e.surjective hconj,
    IsChainMixing.of_surjective_semiconj_uniformContinuous e.symm.uniformContinuous
      e.symm.surjective (semiconj_symm_of_uniformEquiv hconj)⟩

/-- Almost specification is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem hasAlmostSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S) :
    HasAlmostSpecification T ↔ HasAlmostSpecification S :=
  ⟨hasAlmostSpecification_of_surjective_semiconj_uniformContinuous
      e.uniformContinuous e.surjective hconj,
    hasAlmostSpecification_of_surjective_semiconj_uniformContinuous
      e.symm.uniformContinuous e.symm.surjective (semiconj_symm_of_uniformEquiv hconj)⟩

private lemma hasAsymptoticAvgShadowing_of_uniformEquiv_left {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S)
    (hT : HasAsymptoticAvgShadowing T) : HasAsymptoticAvgShadowing S := by
  intro y hy
  let x : ℕ → X := fun j ↦ e.symm (y j)
  have hx : IsAsymptoticAvgPseudoOrbit T x := by
    refine (tendsto_cesaro_of_uniformContinuous e.symm.uniformContinuous hy).congr fun n ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [semiconj_symm_of_uniformEquiv hconj (y j)]
  obtain ⟨z, hz⟩ := hT x hx
  refine ⟨e z, (tendsto_cesaro_of_uniformContinuous e.uniformContinuous hz).congr fun n ↦ ?_⟩
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hconj.iterate_right j z, e.apply_symm_apply]

/-- On bounded pseudometric spaces, the asymptotic average shadowing property is invariant under
conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem hasAsymptoticAvgShadowing_iff_of_uniformEquiv {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S) :
    HasAsymptoticAvgShadowing T ↔ HasAsymptoticAvgShadowing S :=
  ⟨hasAsymptoticAvgShadowing_of_uniformEquiv_left hconj,
    hasAsymptoticAvgShadowing_of_uniformEquiv_left (e := e.symm)
      (semiconj_symm_of_uniformEquiv hconj)⟩

private lemma hasAvgShadowing_of_uniformEquiv_left {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S)
    (hT : HasAvgShadowing T) : HasAvgShadowing S := by
  intro ε hε
  obtain ⟨ε₁, hε₁, he⟩ := avg_dist_lt_of_uniformContinuous e.uniformContinuous (half_pos hε)
  obtain ⟨δ₁, hδ₁, hsh⟩ := hT ε₁ hε₁
  obtain ⟨δ, hδ, he_inv⟩ := avg_dist_lt_of_uniformContinuous e.symm.uniformContinuous hδ₁
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨N, hN1, hN⟩ := hy
  let x : ℕ → X := fun j ↦ e.symm (y j)
  have hx : IsDeltaAvgPseudoOrbit T δ₁ x := by
    refine ⟨N, hN1, fun n hn k ↦ ?_⟩
    have hlt := he_inv (fun j ↦ S (y (j + k))) (fun j ↦ y (j + k + 1)) n (by omega) (hN n hn k)
    refine lt_of_eq_of_lt ?_ hlt
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [semiconj_symm_of_uniformEquiv hconj (y (j + k))]
  obtain ⟨z, _hz_bdd, hz⟩ := hsh x hx
  refine ⟨e z, avg_dist_isBoundedUnder _ _, ?_⟩
  have hcob_y : atTop.IsCoboundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (S^[j] (e z)) (y j)) / (n : ℝ)) :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Eventually.of_forall (avg_dist_nonneg _ _)).frequently
  have hev : ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range n, dist (S^[j] (e z)) (y j)) / (n : ℝ) ≤ ε / 2 := by
    have hlt := eventually_lt_of_limsup_lt hz (avg_dist_isBoundedUnder (fun j ↦ T^[j] z) x)
    filter_upwards [hlt, eventually_ge_atTop 1] with n hn_lt hn1
    have hstep := he (fun j ↦ T^[j] z) x n hn1 hn_lt
    have hcongr :
        (∑ j ∈ Finset.range n, dist (S^[j] (e z)) (y j)) / (n : ℝ) =
          (∑ j ∈ Finset.range n, dist (e (T^[j] z)) (e (x j))) / (n : ℝ) := by
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hconj.iterate_right j z, e.apply_symm_apply]
    exact hcongr.symm ▸ hstep.le
  have hle : limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (S^[j] (e z)) (y j)) / (n : ℝ))
      atTop ≤ ε / 2 :=
    limsup_le_of_le hcob_y hev
  linarith

/-- On bounded pseudometric spaces, the average shadowing property is invariant under conjugacy by
a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem hasAvgShadowing_iff_of_uniformEquiv {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {e : X ≃ᵤ Y} {T : X → X} {S : Y → Y} (hconj : Function.Semiconj e T S) :
    HasAvgShadowing T ↔ HasAvgShadowing S :=
  ⟨hasAvgShadowing_of_uniformEquiv_left hconj,
    hasAvgShadowing_of_uniformEquiv_left (e := e.symm) (semiconj_symm_of_uniformEquiv hconj)⟩

end UniformEquivInvariance

/-! ### Nontrivial negative witnesses -/

section NegativeWitnesses

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy the almost specification property. -/
theorem not_hasAlmostSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasAlmostSpecification (id : X → X) := by
  classical
  rintro ⟨g, hg, N_min, hAS⟩
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let ε : ℝ := dist x₀ x₁ / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hg ε hε)) 1 zero_lt_one
  let n₀ : ℕ := max (max M₀ (N_min ε)) 1
  have hn₀_pos : 0 < n₀ := by omega
  have hg_lt : g ε n₀ < n₀ := by
    have hlt := hM₀ n₀ (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      div_lt_one (Nat.cast_pos.mpr hn₀_pos)] at hlt
    exact_mod_cast hlt
  let pts : Fin 2 → X := fun j ↦ if j.1 = 0 then x₀ else x₁
  obtain ⟨y, hy⟩ := hAS 2 (by omega) pts (fun _ ↦ ε) (fun _ ↦ hε) (fun _ ↦ n₀)
    (fun _ ↦ le_trans (le_max_right _ _) (le_max_left _ _))
  have hex : ∀ j : Fin 2, dist y (pts j) < ε := fun j ↦ by
    by_contra! hge
    have hsub : {r : ℕ | r < n₀} ⊆ {r : ℕ | r < n₀ ∧
        ε ≤ dist ((id : X → X)^[r] ((id : X → X)^[∑ _i : Fin j.1, n₀] y))
          ((id : X → X)^[r] (pts j))} := fun r hr ↦ by
      simpa only [Set.mem_ofPred_eq, Function.iterate_id, id_eq] using ⟨hr, hge⟩
    have hfin : {r : ℕ | r < n₀ ∧
        ε ≤ dist ((id : X → X)^[r] ((id : X → X)^[∑ _i : Fin j.1, n₀] y))
          ((id : X → X)^[r] (pts j))}.Finite :=
      (Set.finite_lt_nat n₀).subset fun _ h ↦ h.1
    have hcard := (Set.ncard_le_ncard hsub hfin).trans (hy j)
    have hrange : {r : ℕ | r < n₀}.ncard = n₀ := by
      have hset : ({r : ℕ | r < n₀} : Set ℕ) = (Finset.range n₀ : Set ℕ) := by
        ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
      rw [hset, Set.ncard_coe_finset, Finset.card_range]
    omega
  have h0 : dist y x₀ < dist x₀ x₁ / 2 := by simpa only [pts, Fin.val_zero, ↓reduceIte] using hex 0
  have h1 : dist y x₁ < dist x₀ x₁ / 2 := by
    simpa only [pts, Fin.val_one, one_ne_zero, ↓reduceIte] using hex 1
  linarith [dist_triangle_left x₀ x₁ y]

private lemma sum_sub_of_monotone (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (j + 1) - f j) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h0 : f 0 ≤ f n := hf (Nat.zero_le n)
    have h1 : f n ≤ f (n + 1) := hf (Nat.le_succ n)
    omega

private lemma sum_dist_step_le_of_monotone {X : Type*} [PseudoMetricSpace X] (x₀ x₁ : X)
    (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    ∑ j ∈ Finset.range n,
      dist (if f j % 2 = 0 then x₀ else x₁) (if f (j + 1) % 2 = 0 then x₀ else x₁) ≤
        ((f n - f 0 : ℕ) : ℝ) * dist x₀ x₁ := by
  calc ∑ j ∈ Finset.range n,
        dist (if f j % 2 = 0 then x₀ else x₁) (if f (j + 1) % 2 = 0 then x₀ else x₁)
      ≤ ∑ j ∈ Finset.range n, ((f (j + 1) - f j : ℕ) : ℝ) * dist x₀ x₁ :=
        Finset.sum_le_sum fun j _ ↦ by
          by_cases heq : f j = f (j + 1)
          · rw [heq, dist_self]; positivity
          · have hle : f j ≤ f (j + 1) := hf (Nat.le_add_right j 1)
            have h1 : (1 : ℝ) ≤ ((f (j + 1) - f j : ℕ) : ℝ) := by
              exact_mod_cast (show 1 ≤ f (j + 1) - f j by omega)
            calc dist (if f j % 2 = 0 then x₀ else x₁) (if f (j + 1) % 2 = 0 then x₀ else x₁)
                ≤ 1 * dist x₀ x₁ := by
                  rw [one_mul]; split_ifs <;> simp [dist_self, dist_nonneg, dist_comm x₁ x₀]
              _ ≤ ((f (j + 1) - f j : ℕ) : ℝ) * dist x₀ x₁ :=
                  mul_le_mul_of_nonneg_right h1 dist_nonneg
    _ = (∑ j ∈ Finset.range n, ((f (j + 1) - f j : ℕ) : ℝ)) * dist x₀ x₁ :=
        (Finset.sum_mul _ _ _).symm
    _ = ((f n - f 0 : ℕ) : ℝ) * dist x₀ x₁ := by
        rw [← Nat.cast_sum, sum_sub_of_monotone f hf n]

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy the average shadowing property. -/
theorem not_hasAvgShadowing_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasAvgShadowing (id : X → X) := by
  classical
  intro h; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hd : 0 < dist x₀ x₁ := dist_pos.mpr hne
  obtain ⟨δ, hδ, hsh⟩ := h (dist x₀ x₁ / 4) (by positivity)
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 * dist x₀ x₁ / δ)
  let L : ℕ := L₀ + 1; have hL : 1 ≤ L := by omega
  let x : ℕ → X := fun j ↦ if (j / L) % 2 = 0 then x₀ else x₁
  have hx_apo : IsDeltaAvgPseudoOrbit (id : X → X) δ x := by
    refine ⟨L, hL, fun n hn k ↦ ?_⟩
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hL hn)
    have hsum : ∑ j ∈ Finset.range n, dist (id (x (j + k))) (x (j + k + 1)) ≤
        (((n + k) / L - k / L : ℕ) : ℝ) * dist x₀ x₁ := by
      simpa only [id_eq, x, zero_add, add_right_comm _ _ 1] using sum_dist_step_le_of_monotone
        x₀ x₁ (fun j ↦ (j + k) / L) (fun a b hab ↦ Nat.div_le_div_right (by omega)) n
    have h1 : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
    have hsub_le : (n + k) / L - k / L ≤ 2 * (n / L) := by
      have hdiv_lt : (n + k) / L < n / L + k / L + 2 := by
        rw [Nat.div_lt_iff_lt_mul hL]
        have d1 := Nat.div_add_mod n L; have d2 := Nat.div_add_mod k L
        have m1 := Nat.mod_lt n hL; have m2 := Nat.mod_lt k hL; nlinarith
      omega
    have h2d : 2 * dist x₀ x₁ < (L : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp (hL₀.trans ((Nat.cast_lt (α := ℝ)).mpr (Nat.lt_succ_self L₀)))
    have hnL_pos : (0 : ℝ) < ((n / L : ℕ) : ℝ) := Nat.cast_pos.mpr h1
    have hdiv_mul : ((n / L : ℕ) : ℝ) * (L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n L
    rw [div_lt_iff₀ hn_real]
    calc ∑ j ∈ Finset.range n, dist (id (x (j + k))) (x (j + k + 1))
        ≤ ((2 * (n / L) : ℕ) : ℝ) * dist x₀ x₁ :=
          hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub_le) dist_nonneg)
      _ = ((n / L : ℕ) : ℝ) * (2 * dist x₀ x₁) := by push_cast; ring
      _ < ((n / L : ℕ) : ℝ) * ((L : ℝ) * δ) := mul_lt_mul_of_pos_left h2d hnL_pos
      _ = δ * (((n / L : ℕ) : ℝ) * (L : ℝ)) := by ring
      _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hdiv_mul hδ.le
  obtain ⟨z, _hz_bdd, hz⟩ := hsh x hx_apo
  let u : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range n, dist ((id : X → X)^[j] z) (x j)) / (n : ℝ)
  have hubdd : atTop.IsBoundedUnder (· ≤ ·) u := by
    refine isBoundedUnder_of ⟨max (dist z x₀) (dist z x₁), fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [u, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero]; positivity
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      calc ∑ j ∈ Finset.range n, dist ((id : X → X)^[j] z) (x j)
          ≤ ∑ _j ∈ Finset.range n, max (dist z x₀) (dist z x₁) := Finset.sum_le_sum fun j _ ↦ by
            simp only [Function.iterate_id, id_eq, x]
            split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = max (dist z x₀) (dist z x₁) * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hper : ∀ K : ℕ, (K : ℝ) * (L : ℝ) * dist x₀ x₁ ≤
      ∑ j ∈ Finset.range (K * (2 * L)), dist ((id : X → X)^[j] z) (x j) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show (K + 1) * (2 * L) = K * (2 * L) + L + L by ring,
        Finset.sum_range_add, Finset.sum_range_add]
      have hs0 : ∑ r ∈ Finset.range L, dist ((id : X → X)^[K * (2 * L) + r] z)
          (x (K * (2 * L) + r)) = (L : ℝ) * dist z x₀ := by
        calc ∑ r ∈ Finset.range L, dist ((id : X → X)^[K * (2 * L) + r] z) (x (K * (2 * L) + r))
            = ∑ _r ∈ Finset.range L, dist z x₀ := Finset.sum_congr rfl fun r hr ↦ by
              have hd0 : (K * (2 * L) + r) / L = 2 * K := by
                rw [show K * (2 * L) + r = L * (2 * K) + r by ring, Nat.mul_add_div hL,
                  Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
              simp only [Function.iterate_id, id_eq, x, hd0, Nat.mul_mod_right, ↓reduceIte]
          _ = (L : ℝ) * dist z x₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs1 : ∑ r ∈ Finset.range L, dist ((id : X → X)^[K * (2 * L) + L + r] z)
          (x (K * (2 * L) + L + r)) = (L : ℝ) * dist z x₁ := by
        calc ∑ r ∈ Finset.range L,
              dist ((id : X → X)^[K * (2 * L) + L + r] z) (x (K * (2 * L) + L + r))
            = ∑ _r ∈ Finset.range L, dist z x₁ := Finset.sum_congr rfl fun r hr ↦ by
              have hd1 : (K * (2 * L) + L + r) / L = 2 * K + 1 := by
                rw [show K * (2 * L) + L + r = L * (2 * K + 1) + r by ring, Nat.mul_add_div hL,
                  Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
              have hmod : (2 * K + 1) % 2 = 1 := by omega
              simp only [Function.iterate_id, id_eq, x, hd1, hmod, one_ne_zero, ↓reduceIte]
          _ = (L : ℝ) * dist z x₁ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hs0, hs1]; push_cast
      nlinarith [dist_triangle_left x₀ x₁ z, show (0 : ℝ) ≤ L by positivity]
  have hfreq : ∃ᶠ n in atTop, dist x₀ x₁ / 4 ≤ u n := by
    rw [Filter.frequently_atTop]; intro N₀
    refine ⟨(N₀ + 1) * (2 * L),
      le_trans (Nat.le_succ N₀) (Nat.le_mul_of_pos_right _ (by omega)), ?_⟩
    dsimp only [u]
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (by omega)))]
    have hb := hper (N₀ + 1)
    rw [show (((N₀ + 1) * (2 * L) : ℕ) : ℝ) = 2 * ((N₀ + 1 : ℕ) : ℝ) * (L : ℝ) by push_cast; ring]
    nlinarith [show (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) * (L : ℝ) by positivity]
  exact absurd hz (not_lt_of_ge (le_limsup_of_frequently_le hfreq hubdd))

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy the asymptotic average shadowing property. -/
theorem not_hasAsymptoticAvgShadowing_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasAsymptoticAvgShadowing (id : X → X) := by
  classical
  intro h; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hd : 0 < dist x₀ x₁ := dist_pos.mpr hne
  have hex_lg : ∀ j : ℕ, ∃ k : ℕ, j < 2 ^ (k + 1) := fun j ↦
    ⟨j, lt_trans (Nat.lt_succ_self j) (@Nat.lt_two_pow_self (j + 1))⟩
  let lg : ℕ → ℕ := fun j ↦ Nat.find (hex_lg j)
  have hlg_mono : Monotone lg := fun i j hij ↦
    Nat.find_min' (hex_lg i) (lt_of_le_of_lt hij (Nat.find_spec (hex_lg j)))
  have hlg_eq : ∀ k j : ℕ, 2 ^ k ≤ j → j < 2 ^ (k + 1) → lg j = k := fun k j h1 h2 ↦
    le_antisymm (Nat.find_min' (hex_lg j) h2)
      (by_contra fun hlt ↦ not_lt_of_ge
        (le_trans (Nat.pow_le_pow_right (by omega) (show lg j + 1 ≤ k by omega)) h1)
        (Nat.find_spec (hex_lg j)))
  let x : ℕ → X := fun j ↦ if lg j % 2 = 0 then x₀ else x₁
  have hx_aapo : IsAsymptoticAvgPseudoOrbit (id : X → X) x := by
    rw [isAsymptoticAvgPseudoOrbit_iff, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * dist x₀ x₁ / ε)
    let M₁ : ℕ := M + 1
    refine ⟨4 * M₁ ^ 2 + 1, fun n hn ↦ ?_⟩
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)]
    have hsum_le : ∑ j ∈ Finset.range n, dist (id (x j)) (x (j + 1)) ≤ (lg n : ℝ) * dist x₀ x₁ :=
      (sum_dist_step_le_of_monotone x₀ x₁ lg hlg_mono n).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) dist_nonneg)
    have hlg_bound : lg n * M₁ ≤ 2 * n := by
      rcases lt_or_ge (lg n / 2) M₁ with hlt | hge
      · have h1 : lg n ≤ 2 * M₁ := by omega
        nlinarith
      · have hpow_le : 2 ^ lg n ≤ n := by
          by_contra! hgt
          have hsub : lg n - 1 + 1 = lg n := by omega
          exact Nat.find_min (hex_lg n) (show lg n - 1 < lg n by omega) (by rwa [hsub])
        have hm_pow : lg n / 2 + 1 ≤ 2 ^ (lg n / 2) :=
          Nat.succ_le_of_lt (@Nat.lt_two_pow_self (lg n / 2))
        have hlg_2m : lg n ≤ 2 * 2 ^ (lg n / 2) := by omega
        have h2m_n : 2 ^ (lg n / 2) * 2 ^ (lg n / 2) ≤ n := by
          calc 2 ^ (lg n / 2) * 2 ^ (lg n / 2) = 2 ^ (2 * (lg n / 2)) := by rw [← pow_add, two_mul]
            _ ≤ 2 ^ lg n := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le (lg n) 2)
            _ ≤ n := hpow_le
        have hM_2m : M₁ * 2 ^ (lg n / 2) ≤ n :=
          le_trans (Nat.mul_le_mul_right _ (le_trans hge (le_trans (Nat.le_succ _) hm_pow))) h2m_n
        nlinarith
    rw [div_lt_iff₀ hn_real]
    have hM_real : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
    have hlg_real : (lg n : ℝ) * (M₁ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hlg_bound
    have hd_lt : 2 * dist x₀ x₁ < (M₁ : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (hM.trans ((Nat.cast_lt (α := ℝ)).mpr (Nat.lt_succ_self M)))
    have hprod : (lg n : ℝ) * dist x₀ x₁ * (M₁ : ℝ) < ε * (n : ℝ) * (M₁ : ℝ) := by nlinarith
    exact lt_of_le_of_lt hsum_le (lt_of_mul_lt_mul_right hprod hM_real.le)
  obtain ⟨z, hz⟩ := h x hx_aapo
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hz) (dist x₀ x₁ / 4) (by positivity)
  have hblock : ∀ k : ℕ, 2 ^ (k + 1) ≥ N₀ →
      dist z (if k % 2 = 0 then x₀ else x₁) < dist x₀ x₁ / 2 := fun k hk ↦ by
    have hlt := hN₀ (2 ^ (k + 1)) hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ _)] at hlt
    have hsum_ge : (2 ^ k : ℝ) * dist z (if k % 2 = 0 then x₀ else x₁) ≤
        ∑ j ∈ Finset.range (2 ^ (k + 1)), dist ((id : X → X)^[j] z) (x j) := by
      calc (2 ^ k : ℝ) * dist z (if k % 2 = 0 then x₀ else x₁)
          = ∑ _j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), dist z (if k % 2 = 0 then x₀ else x₁) := by
            rw [Finset.sum_const, Nat.card_Ico, pow_succ, nsmul_eq_mul]
            rw [show 2 ^ k * 2 - 2 ^ k = 2 ^ k by omega, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), dist ((id : X → X)^[j] z) (x j) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.mem_Ico] at hj
              simp only [Function.iterate_id, id_eq, x, hlg_eq k j hj.1 hj.2, le_rfl]
        _ ≤ ∑ j ∈ Finset.range (2 ^ (k + 1)), dist ((id : X → X)^[j] z) (x j) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ dist_nonneg
    have hub := (div_lt_iff₀ (Nat.cast_pos.mpr (by positivity))).mp hlt
    rw [show ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; push_cast; ring] at hub
    exact lt_of_mul_lt_mul_left
      (show (2 : ℝ) ^ k * dist z (if k % 2 = 0 then x₀ else x₁) <
        (2 : ℝ) ^ k * (dist x₀ x₁ / 2) by linarith) (by positivity)
  have h0 := hblock (2 * N₀) (le_trans (by omega : N₀ ≤ 2 * N₀ + 1)
    (Nat.le_of_lt (@Nat.lt_two_pow_self (2 * N₀ + 1))))
  have h1 := hblock (2 * N₀ + 1) (le_trans (by omega : N₀ ≤ 2 * N₀ + 2)
    (Nat.le_of_lt (@Nat.lt_two_pow_self (2 * N₀ + 2))))
  simp only [Nat.mul_mod_right, ↓reduceIte] at h0
  rw [show (2 * N₀ + 1) % 2 = 1 by omega] at h1
  simp only [one_ne_zero, ↓reduceIte] at h1
  linarith [dist_triangle_left x₀ x₁ z]

/-- **Negative witness**: on `ℝ`, the identity map `id : ℝ → ℝ` is not chain mixing. -/
theorem not_isChainMixing_id_real : ¬ IsChainMixing (id : ℝ → ℝ) := by
  intro h
  obtain ⟨M, _, hcm⟩ := h 1 zero_lt_one
  obtain ⟨z, hz0, hzM, hz⟩ := hcm 0 ((M : ℝ) + 1) M le_rfl
  have hbd : ∀ k ≤ M, dist (0 : ℝ) (z k) ≤ (k : ℝ) := fun k hk ↦ by
    induction k with
    | zero => simp [hz0]
    | succ k ih =>
      have hstep := hz k (Nat.lt_of_succ_le hk)
      simp only [id_eq] at hstep; push_cast
      linarith [ih (Nat.le_of_succ_le hk), dist_triangle (0 : ℝ) (z k) (z (k + 1))]
  have hfinal := hbd M le_rfl
  rw [hzM, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)] at hfinal
  linarith

/-- **Negative witness**: on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`, the identity
map `id : Bool → Bool` is not chain mixing. -/
theorem not_isChainMixing_id_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ¬ IsChainMixing (id : Bool → Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun h ↦ by
    obtain ⟨M, _, hcm⟩ := h (1 / 2) (by norm_num)
    obtain ⟨z, hz0, hzM, hz⟩ := hcm false true M le_rfl
    have hconst : ∀ k ≤ M, z k = false := fun k hk ↦ by
      induction k with
      | zero => exact hz0
      | succ k ih =>
        have hstep := hz k (Nat.lt_of_succ_le hk)
        change (if z k = z (k + 1) then (0 : ℝ) else 1) ≤ 1 / 2 at hstep
        by_contra hne
        have heq : z k ≠ z (k + 1) := by
          rw [ih (Nat.le_of_succ_le hk)]; exact fun h' ↦ hne h'.symm
        rw [ite_eq_right heq] at hstep; norm_num at hstep
    cases (hconst M le_rfl).symm.trans hzM

/-- **Negative witness**: on `ℝ`, the identity map `id : ℝ → ℝ` does not satisfy the shadowing
property. -/
theorem not_hasShadowing_id_real : ¬ HasShadowing (id : ℝ → ℝ) := by
  intro h
  obtain ⟨δ, hδ, hsh⟩ := h 1 zero_lt_one
  obtain ⟨z, hz⟩ := hsh (fun j : ℕ ↦ (j : ℝ) * (δ / 2)) fun j ↦ by
    simp only [id_eq, Real.dist_eq, Nat.cast_add, Nat.cast_one]
    rw [show (j : ℝ) * (δ / 2) - ((j : ℝ) + 1) * (δ / 2) = -(δ / 2) by ring,
      abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((|z| + 2) / (δ / 2))
  have hlt := hz N
  simp only [Function.iterate_id, id_eq, Real.dist_eq] at hlt
  have hmul : |z| + 2 < (N : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hN
  have hnn : (0 : ℝ) ≤ (N : ℝ) * (δ / 2) := by positivity
  linarith [abs_sub_abs_le_abs_sub ((N : ℝ) * (δ / 2)) z, abs_nonneg z,
    abs_of_nonneg hnn, abs_sub_comm z ((N : ℝ) * (δ / 2))]

end NegativeWitnesses

end Dynamics
