module

public import PaperLib.GroupTheory.GeometricGroupTheory.HyperbolicStraightening.StepChain

/-!
# Optional Stopping and Uniform Right-Lipschitz Stability of Raw Straightening

This module establishes uniform right-Lipschitz stability of the raw straightened rational bicombing
`SimpleGraph.rawStraighten` (`SimpleGraph.exists_l1Norm_rawStraighten_sub_le_mul_dist`) on locally
finite connected quasi-transitive Gromov hyperbolic simple graphs. By stopping the
`SimpleGraph.hatStepKernel` Markov walk upon first entry into concentric closed balls around `a` of
shell spacing `120 * (30 * δ)` (`SimpleGraph.hitZeroChain`, `SimpleGraph.stoppedOneChain`) and
exhibiting an $11$-step common-vertex Doeblin lower bound `(M₂⁻¹) ^ 11` across every shell,
differences of augmentation $0$ contract exponentially as they travel toward `a`.

## Main declarations

- `SimpleGraph.hitZeroChain`, `SimpleGraph.stoppedOneChain`, `SimpleGraph.hitZeroChain_zero`,
  `SimpleGraph.stoppedOneChain_zero`,
  `SimpleGraph.rawStraighten_eq_stoppedOneChain_add_hitZeroChain`: optional-stopping $0$-chain and
  $1$-chain operators and exact decomposition of `SimpleGraph.rawStraighten`.
- `SimpleGraph.exists_l1Norm_rawStraighten_sub_le_mul_dist`: uniform right-Lipschitz stability
  `(rawStraighten X δ a u - rawStraighten X δ a v).l1Norm ≤ C_R * X.dist u v`.
-/

public section

namespace SimpleGraph

/-! ### 1. First-Entry Optional-Stopping Operators `hitZeroChain` and `stoppedOneChain` -/

section OptionalStopping

variable {V : Type*}

/-- Stopped $0$-chain distribution `hitZeroChain X δ R a fuel u` obtained by running the
`hatStepKernel X δ a`-walk from `u` for at most `fuel` steps and freezing upon first entry into the
closed ball `{ w | X.dist a w ≤ R }`. -/
noncomputable def hitZeroChain (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ R : ℕ) (a : V) : ℕ → V → (V →₀ ℚ)
  | 0, u => Finsupp.single u 1
  | fuel + 1, u =>
    if X.dist a u ≤ R then
      Finsupp.single u 1
    else
      pushZeroChain (hitZeroChain X δ R a fuel) (hatStepKernel X δ a u)

@[simp] theorem hitZeroChain_zero (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ R : ℕ) (a u : V) :
    hitZeroChain X δ R a 0 u = Finsupp.single u 1 := by rfl

/-- Stopped $1$-chain `stoppedOneChain X δ R a fuel u` accumulated prior to first entry into
`{ w | X.dist a w ≤ R }`. -/
noncomputable def stoppedOneChain (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ R : ℕ) (a : V) : ℕ → V → X.RatOneChain
  | 0, _ => 0
  | fuel + 1, u =>
    if X.dist a u ≤ R then
      0
    else
      hatStepChain X δ a u + pushOneChain (stoppedOneChain X δ R a fuel) (hatStepKernel X δ a u)

@[simp] theorem stoppedOneChain_zero (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ R : ℕ) (a u : V) :
    stoppedOneChain X δ R a 0 u = 0 := by rfl

private lemma pushOneChain_add_fun {W : Type*} {Y : SimpleGraph W}
    (F₁ F₂ : V → Y.RatOneChain) (μ : V →₀ ℚ) :
    pushOneChain (fun u ↦ F₁ u + F₂ u) μ = pushOneChain F₁ μ + pushOneChain F₂ μ := by
  rw [pushOneChain_apply, pushOneChain_apply, pushOneChain_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_add]

private lemma getVert_copy_eq {X : SimpleGraph V} {u v u' v' : V} (p : X.Walk u v)
    (hu : u = u') (hv : v = v') (i : ℕ) :
    (p.copy hu hv).getVert i = p.getVert i := by
  subst hu hv
  rfl

/-- **Optional-Stopping Decomposition of `rawStraighten`**: for every `R ≥ 20 * (30 * δ)` and every
`fuel : ℕ`, `rawStraighten X δ a u` splits into `stoppedOneChain X δ R a fuel u` plus the
expectation of `rawStraighten X δ a` over `hitZeroChain X δ R a fuel u`. -/
theorem rawStraighten_eq_stoppedOneChain_add_hitZeroChain {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ R : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hR : 20 * (30 * δ) ≤ R) (a : V) :
    ∀ (fuel : ℕ) (u : V),
      rawStraighten X δ a u =
        stoppedOneChain X δ R a fuel u +
          pushOneChain (rawStraighten X δ a) (hitZeroChain X δ R a fuel u)
  | 0, u => by
    simp
  | fuel + 1, u => by
    simp only [stoppedOneChain, hitZeroChain]
    by_cases hle : X.dist a u ≤ R
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hge : 20 * (30 * δ) ≤ X.dist a u := by omega
      rw [pushOneChain_pushZeroChain, add_assoc]
      nth_rw 1 [rawStraighten_of_ge hδ hGrom hge]
      congr 1
      rw [← pushOneChain_add_fun]
      refine pushOneChain_congr fun z _ ↦ ?_
      exact rawStraighten_eq_stoppedOneChain_add_hitZeroChain hδ hGrom hR a fuel z

private lemma hitZeroChain_nonneg {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ R : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hR : 20 * (30 * δ) ≤ R) (a : V) :
    ∀ (fuel : ℕ) (u w : V), 0 ≤ hitZeroChain X δ R a fuel u w
  | 0, u, w => by
    classical
    simp only [hitZeroChain, Finsupp.single_apply]
    by_cases h : u = w
    · simp [h]
    · simp [h]
  | fuel + 1, u, w => by
    classical
    simp only [hitZeroChain]
    by_cases hle : X.dist a u ≤ R
    · simp only [hle, ↓reduceIte, Finsupp.single_apply]
      by_cases h : u = w
      · simp [h]
      · simp [h]
    · simp only [hle, ↓reduceIte]
      exact pushZeroChain_nonneg (fun z _ ↦ hatStepKernel_nonneg hδ hGrom (by omega) z)
        (fun z _ v ↦ hitZeroChain_nonneg hδ hGrom hR a fuel z v) w

private lemma hitZeroChain_props {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ R : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) (hR : 20 * (30 * δ) ≤ R) (a b : V)
    {γ : X.Walk a b} (hγ : γ.IsGeodesic) :
    ∀ (fuel : ℕ) (u : V),
      X.dist a u ≤ R + 7 * (30 * δ) * fuel →
      (∃ i₀ ≤ γ.length, X.dist u (γ.getVert i₀) ≤ 3 * (30 * δ)) →
      zeroChainAugmentation (hitZeroChain X δ R a fuel u) = 1 ∧
      (stoppedOneChain X δ R a fuel u).l1Norm ≤ (fuel : ℝ) * (12 * (30 * δ) : ℝ) ∧
      ∀ w ∈ (hitZeroChain X δ R a fuel u).support,
        X.dist a w ≤ R ∧
        (R < X.dist a u → R - 12 * (30 * δ) ≤ X.dist a w) ∧
        (∃ i₁ ≤ γ.length, X.dist w (γ.getVert i₁) ≤ 3 * (30 * δ))
  | 0, u, hdu, htube => by
    refine ⟨by simp, by simp, fun w hw ↦ ?_⟩
    have hwu : w = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hwu
    exact ⟨by omega, fun hgt ↦ by omega, htube⟩
  | fuel + 1, u, hdu, ⟨i₀, hi₀, hu_tube⟩ => by
    simp only [hitZeroChain, stoppedOneChain]
    by_cases hle : X.dist a u ≤ R
    · simp only [hle, ↓reduceIte, zeroChainAugmentation_single, RatOneChain.l1Norm_zero]
      refine ⟨trivial, by positivity, fun w hw ↦ ?_⟩
      have hwu : w = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
      subst hwu
      exact ⟨hle, fun hgt ↦ by omega, ⟨i₀, hi₀, hu_tube⟩⟩
    · simp only [hle, ↓reduceIte]
      have hgt : R < X.dist a u := not_le.mp hle
      have hge : 20 * (30 * δ) ≤ X.dist a u := by omega
      have hmul_f : 7 * (30 * δ) * (fuel + 1) = 7 * (30 * δ) * fuel + 7 * (30 * δ) :=
        Nat.mul_succ (7 * (30 * δ)) fuel
      have h_ih : ∀ z ∈ (hatStepKernel X δ a u).support,
          zeroChainAugmentation (hitZeroChain X δ R a fuel z) = 1 ∧
          (stoppedOneChain X δ R a fuel z).l1Norm ≤ (fuel : ℝ) * (12 * (30 * δ) : ℝ) ∧
          ∀ w ∈ (hitZeroChain X δ R a fuel z).support,
            X.dist a w ≤ R ∧
            (R < X.dist a z → R - 12 * (30 * δ) ≤ X.dist a w) ∧
            (∃ i₁ ≤ γ.length, X.dist w (γ.getVert i₁) ≤ 3 * (30 * δ)) := by
        intro z hz
        have hb := mem_support_hatStepKernel_bounds hδ hGrom hge hz
        obtain ⟨i₁, hi₁, hz_tube⟩ := mem_support_hatStepKernel_tube hδ hGrom hrips hγ hi₀
          hu_tube hge hz
        exact hitZeroChain_props hδ hGrom hrips hR a b hγ fuel z (by omega)
          ⟨i₁, hi₁.trans hi₀, hz_tube⟩
      have haug : zeroChainAugmentation
          (pushZeroChain (hitZeroChain X δ R a fuel) (hatStepKernel X δ a u)) = 1 := by
        rw [zeroChainAugmentation_pushZeroChain (fun z hz ↦ (h_ih z hz).1),
          zeroChainAugmentation_hatStepKernel hδ hGrom (by omega)]
      have hl1 : (hatStepChain X δ a u +
          pushOneChain (stoppedOneChain X δ R a fuel) (hatStepKernel X δ a u)).l1Norm ≤
          ((fuel + 1 : ℕ) : ℝ) * (12 * (30 * δ) : ℝ) := by
        have hs1 := l1Norm_hatStepChain_le hδ hGrom hge
        have hs2 := l1Norm_pushOneChain_le (F := stoppedOneChain X δ R a fuel)
          (μ := hatStepKernel X δ a u) (C := (fuel : ℝ) * (12 * (30 * δ) : ℝ))
          (fun z hz ↦ (h_ih z hz).2.1)
        rw [zeroChainL1Norm_hatStepKernel hδ hGrom (by omega), mul_one] at hs2
        have htri := RatOneChain.l1Norm_add_le (hatStepChain X δ a u)
          (pushOneChain (stoppedOneChain X δ R a fuel) (hatStepKernel X δ a u))
        push_cast
        linarith
      refine ⟨haug, hl1, fun w hw ↦ ?_⟩
      obtain ⟨z, hz_mem, hw_z⟩ := mem_support_pushZeroChain_imp hw
      obtain ⟨hw_le, hw_lo, hw_tube⟩ := (h_ih z hz_mem).2.2 w hw_z
      refine ⟨hw_le, fun _ ↦ ?_, hw_tube⟩
      by_cases hzr : R < X.dist a z
      · exact hw_lo hzr
      · have hwu_eq : w = z := by
          rcases fuel with _ | f'
          · exact Finset.mem_singleton.mp (Finsupp.support_single_subset hw_z)
          · simp only [hitZeroChain, not_lt.mp hzr, ↓reduceIte] at hw_z
            exact Finset.mem_singleton.mp (Finsupp.support_single_subset hw_z)
        subst hwu_eq
        have hb := (mem_support_hatStepKernel_bounds hδ hGrom hge hz_mem).2.1
        omega

private lemma hitZeroChain_lower_bound_along_chain {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ R M₂ : ℕ} (hδ : 1 ≤ δ) (hM₂_pos : 1 ≤ M₂)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hR : 20 * (30 * δ) ≤ R) {a z_star : V} (hz_star : X.dist a z_star ≤ R) :
    ∀ {m fuel : ℕ} {seq : ℕ → V},
      m ≤ fuel →
      seq m = z_star →
      (∀ j < m, R < X.dist a (seq j) ∧
        (M₂ : ℚ)⁻¹ ≤ hatStepKernel X δ a (seq j) (seq (j + 1))) →
      ((M₂ : ℚ)⁻¹) ^ m ≤ hitZeroChain X δ R a fuel (seq 0) z_star
  | 0, fuel, seq, _, hseq0, _ => by
    rw [pow_zero, hseq0]
    rcases fuel with _ | f'
    · simp
    · simp [hitZeroChain, hz_star]
  | m + 1, fuel, seq, hmf, hseqm, hstep => by
    rcases fuel with _ | f'
    · omega
    · obtain ⟨hgt0, hk0⟩ := hstep 0 (Nat.zero_lt_succ m)
      have hnot_le : ¬ (X.dist a (seq 0) ≤ R) := not_le.mpr hgt0
      simp only [hitZeroChain, hnot_le, ↓reduceIte]
      let ev : (V →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply z_star
      change ((M₂ : ℚ)⁻¹) ^ (m + 1) ≤
        ev (pushZeroChain (hitZeroChain X δ R a f') (hatStepKernel X δ a (seq 0)))
      rw [pushZeroChain_apply, map_sum]
      have hpos_inv : (0 : ℚ) < (M₂ : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM₂_pos)
      have hmem1 : seq 1 ∈ (hatStepKernel X δ a (seq 0)).support :=
        Finsupp.mem_support_iff.mpr (hpos_inv.trans_le hk0).ne'
      have hsingle_le : ev (hatStepKernel X δ a (seq 0) (seq 1) •
          hitZeroChain X δ R a f' (seq 1)) ≤
          ∑ w ∈ (hatStepKernel X δ a (seq 0)).support,
            ev (hatStepKernel X δ a (seq 0) w • hitZeroChain X δ R a f' w) :=
        Finset.single_le_sum
          (f := fun w ↦ ev (hatStepKernel X δ a (seq 0) w • hitZeroChain X δ R a f' w))
          (fun w _ ↦ by
            rw [LinearMap.map_smul, smul_eq_mul]
            exact mul_nonneg (hatStepKernel_nonneg hδ hGrom (by omega) w)
              (hitZeroChain_nonneg hδ hGrom hR a f' w z_star)) hmem1
      have ih := hitZeroChain_lower_bound_along_chain hδ hM₂_pos hGrom hR hz_star
        (m := m) (fuel := f') (seq := fun j ↦ seq (j + 1)) (by omega) hseqm
        (fun j hj ↦ hstep (j + 1) (Nat.succ_lt_succ hj))
      rw [LinearMap.map_smul, smul_eq_mul] at hsingle_le
      have hprod : ((M₂ : ℚ)⁻¹) ^ (m + 1) ≤
          hatStepKernel X δ a (seq 0) (seq 1) * hitZeroChain X δ R a f' (seq 1) z_star := by
        rw [pow_succ']
        exact mul_le_mul hk0 ih (pow_nonneg hpos_inv.le m) (hpos_inv.le.trans hk0)
      exact hprod.trans hsingle_le

private lemma exists_step_seq (L₁ : ℕ) :
    ∀ (n D : ℕ), n * (9 * L₁) ≤ D → D ≤ n * (11 * L₁) →
      ∃ s : ℕ → ℕ, (∀ i < n, 9 * L₁ ≤ s i ∧ s i ≤ 11 * L₁) ∧
        ∑ i ∈ Finset.range n, s i = D
  | 0, D, _, hhi => by
    have hD0 : D = 0 := by omega
    subst hD0
    exact ⟨fun _ ↦ 9 * L₁, fun _ h ↦ (Nat.not_lt_zero _ h).elim, by simp⟩
  | n + 1, D, hlo, hhi => by
    have hm9 : (n + 1) * (9 * L₁) = n * (9 * L₁) + 9 * L₁ := Nat.succ_mul n (9 * L₁)
    have hm11 : (n + 1) * (11 * L₁) = n * (11 * L₁) + 11 * L₁ := Nat.succ_mul n (11 * L₁)
    have hn_le : n * (9 * L₁) ≤ n * (11 * L₁) := Nat.mul_le_mul_left n (by omega)
    let sn : ℕ := min (11 * L₁) (D - n * (9 * L₁))
    have hsn_lo : 9 * L₁ ≤ sn := by omega
    have hsn_hi : sn ≤ 11 * L₁ := Nat.min_le_left _ _
    have hsn_le_D : sn ≤ D := by omega
    obtain ⟨s', hs'_bnd, hs'_sum⟩ := exists_step_seq L₁ n (D - sn) (by omega) (by omega)
    refine ⟨fun i ↦ if i = n then sn else s' i, fun i hi ↦ ?_, ?_⟩
    · by_cases hin : i = n
      · subst hin
        simp [hsn_lo, hsn_hi]
      · simp only [hin, ↓reduceIte]
        exact hs'_bnd i (by omega)
    · rw [Finset.sum_range_succ]
      have hcongr : ∑ x ∈ Finset.range n, (if x = n then sn else s' x) =
          ∑ x ∈ Finset.range n, s' x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ n := (Finset.mem_range.mp hx).ne
          simp [hne]
      simp only [↓reduceIte]
      rw [hcongr, hs'_sum]
      omega

end OptionalStopping

/-! ### 2. Concentric Shell Contraction and Uniform Right-Lipschitz Stability -/

section ShellContraction

variable {V : Type*}

private lemma shell_contraction_step {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ M₂ R : ℕ} (hδ : 1 ≤ δ) (hM₂_pos : 1 ≤ M₂)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ)
    (hM₂ : ∀ x : V, (closedVertBall X (2 * (30 * δ)) x).card ≤ M₂)
    (hR : 150 * (30 * δ) ≤ R) {a : V} {ν : V →₀ ℚ}
    (haug : zeroChainAugmentation ν = 0)
    (hA : ∀ u ∈ ν.support, R - 12 * (30 * δ) ≤ X.dist a u ∧ X.dist a u ≤ R)
    (hdiam : ∀ u₁ ∈ ν.support, ∀ u₂ ∈ ν.support, X.dist u₁ u₂ ≤ 30 * (30 * δ)) :
    let R' : ℕ := R - 120 * (30 * δ)
    let ν' : V →₀ ℚ := pushZeroChain (hitZeroChain X δ R' a 18) ν
    let c_step : X.RatOneChain := pushOneChain (stoppedOneChain X δ R' a 18) ν
    pushOneChain (rawStraighten X δ a) ν =
      c_step + pushOneChain (rawStraighten X δ a) ν' ∧
    c_step.l1Norm ≤ (216 * (30 * δ) : ℝ) * zeroChainL1Norm ν ∧
    zeroChainAugmentation ν' = 0 ∧
    (∀ w ∈ ν'.support, R' - 12 * (30 * δ) ≤ X.dist a w ∧ X.dist a w ≤ R') ∧
    (∀ w₁ ∈ ν'.support, ∀ w₂ ∈ ν'.support, X.dist w₁ w₂ ≤ 30 * (30 * δ)) ∧
    zeroChainL1Norm ν' ≤ (1 - ((M₂ : ℝ)⁻¹) ^ 11) * zeroChainL1Norm ν := by
  classical
  intro R' ν' c_step
  have hR' : 20 * (30 * δ) ≤ R' := by
    dsimp only [R']
    omega
  have hsplit : pushOneChain (rawStraighten X δ a) ν =
      c_step + pushOneChain (rawStraighten X δ a) ν' := by
    dsimp only [c_step, ν']
    rw [pushOneChain_pushZeroChain, ← pushOneChain_add_fun]
    refine pushOneChain_congr fun u _ ↦ ?_
    exact rawStraighten_eq_stoppedOneChain_add_hitZeroChain hδ hGrom hR' a 18 u
  have hu_props : ∀ u ∈ ν.support,
      zeroChainAugmentation (hitZeroChain X δ R' a 18 u) = 1 ∧
      (stoppedOneChain X δ R' a 18 u).l1Norm ≤ (18 : ℝ) * (12 * (30 * δ) : ℝ) ∧
      ∀ w ∈ (hitZeroChain X δ R' a 18 u).support,
        (R' - 12 * (30 * δ) ≤ X.dist a w ∧ X.dist a w ≤ R') ∧
        (∃ i₁ ≤ (hconn.out.geodesicWalk a u).length,
          X.dist w ((hconn.out.geodesicWalk a u).getVert i₁) ≤ 3 * (30 * δ)) := by
    intro u hu
    obtain ⟨hu_lo, hu_hi⟩ := hA u hu
    let γu := hconn.out.geodesicWalk a u
    have hpr := hitZeroChain_props hδ hGrom hrips hR' a u (hconn.out.isGeodesic_geodesicWalk a u)
      18 u
      (by
        dsimp only [R']
        omega)
      ⟨γu.length, le_rfl, by
        rw [Walk.getVert_length, SimpleGraph.dist_self]
        exact Nat.zero_le _⟩
    refine ⟨hpr.1, hpr.2.1, fun w hw ↦ ?_⟩
    obtain ⟨hw_hi, hw_lo, hw_tube⟩ := hpr.2.2 w hw
    refine ⟨⟨hw_lo ?_, hw_hi⟩, hw_tube⟩
    dsimp only [R']
    omega
  have hl1_step : c_step.l1Norm ≤ (216 * (30 * δ) : ℝ) * zeroChainL1Norm ν := by
    dsimp only [c_step]
    refine l1Norm_pushOneChain_le fun u hu ↦ ?_
    exact ((hu_props u hu).2.1).trans_eq (by ring)
  have haug' : zeroChainAugmentation ν' = 0 := by
    dsimp only [ν']
    rw [zeroChainAugmentation_pushZeroChain (fun u hu ↦ (hu_props u hu).1), haug]
  have hA' : ∀ w ∈ ν'.support, R' - 12 * (30 * δ) ≤ X.dist a w ∧ X.dist a w ≤ R' := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := mem_support_pushZeroChain_imp hw
    exact ((hu_props u hu).2.2 w hwu).1
  have hdiam' : ∀ w₁ ∈ ν'.support, ∀ w₂ ∈ ν'.support, X.dist w₁ w₂ ≤ 30 * (30 * δ) := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨u₁, hu₁, hw₁_u⟩ := mem_support_pushZeroChain_imp hw₁
    obtain ⟨u₂, hu₂, hw₂_u⟩ := mem_support_pushZeroChain_imp hw₂
    obtain ⟨⟨hw₁_lo, hw₁_hi⟩, ⟨idx₁, hidx₁, hd_w₁p₁⟩⟩ := (hu_props u₁ hu₁).2.2 w₁ hw₁_u
    obtain ⟨⟨hw₂_lo, hw₂_hi⟩, ⟨idx₂, hidx₂, hd_w₂p₂⟩⟩ := (hu_props u₂ hu₂).2.2 w₂ hw₂_u
    let γ₁ := hconn.out.geodesicWalk a u₁
    let γ₂ := hconn.out.geodesicWalk a u₂
    have hlen₁ : γ₁.length = X.dist a u₁ := hconn.out.geodesicWalk_length a u₁
    have hlen₂ : γ₂.length = X.dist a u₂ := hconn.out.geodesicWalk_length a u₂
    let p₁ := γ₁.getVert idx₁
    let p₂ := γ₂.getVert idx₂
    have hd_ap₁ : X.dist a p₁ = idx₁ := by
      simpa using (hconn.out.isGeodesic_geodesicWalk a u₁).dist_getVert (Nat.zero_le _) hidx₁
    have hd_ap₂ : X.dist a p₂ = idx₂ := by
      simpa using (hconn.out.isGeodesic_geodesicWalk a u₂).dist_getVert (Nat.zero_le _) hidx₂
    have hd_p₁u₁ : X.dist p₁ u₁ = X.dist a u₁ - idx₁ := by
      have h := (hconn.out.isGeodesic_geodesicWalk a u₁).dist_getVert hidx₁ le_rfl
      rw [Walk.getVert_length, hlen₁] at h
      exact h
    have ht_aw₁ := hconn.out.dist_triangle (u := a) (v := w₁) (w := p₁)
    have ht_ap₁ := hconn.out.dist_triangle (u := a) (v := p₁) (w := w₁)
    rw [SimpleGraph.dist_comm (u := p₁) (v := w₁)] at ht_ap₁
    have ht_aw₂ := hconn.out.dist_triangle (u := a) (v := w₂) (w := p₂)
    have ht_ap₂ := hconn.out.dist_triangle (u := a) (v := p₂) (w := w₂)
    rw [SimpleGraph.dist_comm (u := p₂) (v := w₂)] at ht_ap₂
    obtain ⟨v, hv_or, hdv⟩ := hrips.2 (hconn.out.isGeodesic_geodesicWalk a u₁)
      (hconn.out.isGeodesic_geodesicWalk a u₂) (hconn.out.isGeodesic_geodesicWalk u₂ u₁)
      p₁ (γ₁.getVert_mem_support idx₁)
    rcases hv_or with hv_γ₂ | hv_u₂₁
    · obtain ⟨j₂, rfl, hj₂_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_γ₂
      have hd_aj₂ : X.dist a (γ₂.getVert j₂) = j₂ := by
        simpa using (hconn.out.isGeodesic_geodesicWalk a u₂).dist_getVert (Nat.zero_le _) hj₂_le
      have ht_aj₁ := hconn.out.dist_triangle (u := a) (v := p₁) (w := γ₂.getVert j₂)
      have ht_aj₂ := hconn.out.dist_triangle (u := a) (v := γ₂.getVert j₂) (w := p₁)
      rw [SimpleGraph.dist_comm (u := γ₂.getVert j₂) (v := p₁)] at ht_aj₂
      have hd_j₂p₂ : X.dist (γ₂.getVert j₂) p₂ ≤ 18 * (30 * δ) + δ := by
        rcases le_total j₂ idx₂ with hle | hle
        · have hd := (hconn.out.isGeodesic_geodesicWalk a u₂).dist_getVert hle hidx₂
          dsimp only [p₁, p₂, γ₁, γ₂] at *
          omega
        · rw [SimpleGraph.dist_comm]
          have hd := (hconn.out.isGeodesic_geodesicWalk a u₂).dist_getVert hle hj₂_le
          dsimp only [p₁, p₂, γ₁, γ₂] at *
          omega
      have hc1 := hconn.out.dist_triangle (u := w₁) (v := p₁) (w := w₂)
      have hc2 := hconn.out.dist_triangle (u := p₁) (v := γ₂.getVert j₂) (w := w₂)
      have hc3 := hconn.out.dist_triangle (u := γ₂.getVert j₂) (v := p₂) (w := w₂)
      rw [SimpleGraph.dist_comm (u := p₂) (v := w₂)] at hc3
      dsimp only [p₁, p₂, γ₁, γ₂] at *
      omega
    · have hv_int := mem_geodesicInterval_of_mem_support_of_length_eq_dist
        (hconn.out.geodesicWalk_length u₂ u₁) hv_u₂₁
      rw [X.mem_geodesicInterval_iff] at hv_int
      have hdu₁₂ := hdiam u₁ hu₁ u₂ hu₂
      have hu₁_lo := (hA u₁ hu₁).1
      have htri_pu := hconn.out.dist_triangle (u := p₁) (v := v) (w := u₁)
      rw [SimpleGraph.dist_comm (u := u₂) (v := u₁)] at hv_int
      dsimp only [R', p₁, p₂, γ₁, γ₂] at *
      omega
  have hcontr : zeroChainL1Norm ν' ≤ (1 - ((M₂ : ℝ)⁻¹) ^ 11) * zeroChainL1Norm ν := by
    by_cases hne : ν.support.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      let γ₀ := hconn.out.geodesicWalk a u₀
      have hlen₀ : γ₀.length = X.dist a u₀ := hconn.out.geodesicWalk_length a u₀
      have hR'_le_u₀ : R' ≤ γ₀.length := by
        rw [hlen₀]
        have := (hA u₀ hu₀).1
        dsimp only [R']
        omega
      let z_star := γ₀.getVert R'
      have hd_az_star : X.dist a z_star = R' := by
        simpa using (hconn.out.isGeodesic_geodesicWalk a u₀).dist_getVert (Nat.zero_le _) hR'_le_u₀
      have hdoeb : ∀ u ∈ ν.support, ((M₂ : ℚ)⁻¹) ^ 11 ≤ hitZeroChain X δ R' a 18 u z_star := by
        intro u hu
        obtain ⟨hu_lo, hu_hi⟩ := hA u hu
        let γu := hconn.out.geodesicWalk a u
        have hlen_u : γu.length = X.dist a u := hconn.out.geodesicWalk_length a u
        obtain ⟨v, hv_or, hdv⟩ := hrips.2 (hconn.out.isGeodesic_geodesicWalk a u₀)
          (hconn.out.isGeodesic_geodesicWalk a u) (hconn.out.isGeodesic_geodesicWalk u u₀)
          z_star (γ₀.getVert_mem_support R')
        have h_on_γu : ∃ jp ≤ γu.length, X.dist z_star (γu.getVert jp) ≤ δ := by
          rcases hv_or with hv_u | hv_uu₀
          · obtain ⟨jp, rfl, hjp_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_u
            exact ⟨jp, hjp_le, hdv⟩
          · have hv_int := mem_geodesicInterval_of_mem_support_of_length_eq_dist
              (hconn.out.geodesicWalk_length u u₀) hv_uu₀
            rw [X.mem_geodesicInterval_iff, SimpleGraph.dist_comm (u := u) (v := u₀)] at hv_int
            have hd_z_u₀ : X.dist z_star u₀ = X.dist a u₀ - R' := by
              have h := (hconn.out.isGeodesic_geodesicWalk a u₀).dist_getVert hR'_le_u₀ le_rfl
              rwa [Walk.getVert_length, hlen₀] at h
            have hdu₀ := hdiam u₀ hu₀ u hu
            have hu₀_lo := (hA u₀ hu₀).1
            have htri := hconn.out.dist_triangle (u := z_star) (v := v) (w := u₀)
            dsimp only [R'] at hd_z_u₀
            omega
        obtain ⟨jp, hjp_le, hd_z_jp⟩ := h_on_γu
        have hd_ajp : X.dist a (γu.getVert jp) = jp := by
          simpa using (hconn.out.isGeodesic_geodesicWalk a u).dist_getVert (Nat.zero_le _) hjp_le
        have ht1 := hconn.out.dist_triangle (u := a) (v := z_star) (w := γu.getVert jp)
        have ht2 := hconn.out.dist_triangle (u := a) (v := γu.getVert jp) (w := z_star)
        rw [SimpleGraph.dist_comm (u := γu.getVert jp) (v := z_star)] at ht2
        have hR'_le_u : R' ≤ γu.length := by
          rw [hlen_u]
          dsimp only [R']
          omega
        have hd_q'_jp : X.dist (γu.getVert R') (γu.getVert jp) ≤ δ := by
          rcases le_total R' jp with hle | hle
          · have hd := (hconn.out.isGeodesic_geodesicWalk a u).dist_getVert hle hjp_le
            dsimp only [γu] at *
            omega
          · rw [SimpleGraph.dist_comm]
            have hd := (hconn.out.isGeodesic_geodesicWalk a u).dist_getVert hle hR'_le_u
            dsimp only [γu] at *
            omega
        have hd_q'_z : X.dist (γu.getVert R') z_star ≤ 2 * δ := by
          have ht := hconn.out.dist_triangle (u := γu.getVert R') (v := γu.getVert jp) (w := z_star)
          rw [SimpleGraph.dist_comm (u := z_star) (v := γu.getVert jp)] at hd_z_jp
          omega
        let D : ℕ := X.dist a u - (R - 110 * (30 * δ))
        obtain ⟨s, hs_bnd, hs_sum⟩ := exists_step_seq (30 * δ) 10 D (by omega) (by omega)
        let prefSum : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.range j, s i
        let seq : ℕ → V := fun j ↦
          if j ≤ 10 then γu.getVert (X.dist a u - prefSum j) else z_star
        have hpref_mono : ∀ j ≤ 10, prefSum j ≤ D := fun j hj ↦ by
          rw [← hs_sum]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
        have hseq0 : seq 0 = u := by
          simp only [seq, Nat.zero_le, ↓reduceIte, prefSum, Finset.range_zero, Finset.sum_empty,
            Nat.sub_zero, ← hlen_u, Walk.getVert_length]
        have hseq11 : seq 11 = z_star := by
          simp [seq]
        rw [← hseq0]
        refine hitZeroChain_lower_bound_along_chain hδ hM₂_pos hGrom hR' hd_az_star.le
          (m := 11) (fuel := 18) (seq := seq) (by omega) hseq11 fun j hj ↦ ?_
        by_cases hj10 : j < 10
        · have hj_le : j ≤ 10 := hj10.le
          have hj1_le : j + 1 ≤ 10 := hj10
          have hseq_j : seq j = γu.getVert (X.dist a u - prefSum j) := by
            simp [seq, hj_le]
          have hseq_j1 : seq (j + 1) = γu.getVert (X.dist a u - prefSum (j + 1)) := by
            simp [seq, hj1_le]
          have hpj_le : prefSum j ≤ D := hpref_mono j hj_le
          have hd_aj : X.dist a (seq j) = X.dist a u - prefSum j := by
            rw [hseq_j]
            simpa using (hconn.out.isGeodesic_geodesicWalk a u).dist_getVert (Nat.zero_le _)
              (by
                rw [hlen_u]
                omega)
          refine ⟨?_, ?_⟩
          · dsimp only [R', D] at hpj_le ⊢
            omega
          · let γj := γu.take (X.dist a u - prefSum j)
            have hγj_end : γu.getVert (X.dist a u - prefSum j) = seq j := hseq_j.symm
            let γj' : X.Walk a (seq j) := γj.copy rfl hγj_end
            have hγj'_geo : γj'.IsGeodesic :=
              (hconn.out.isGeodesic_geodesicWalk a u).subwalk
                ((γu.isSubwalk_take _).copy rfl hγj_end rfl rfl)
            obtain ⟨hsj_lo, hsj_hi⟩ := hs_bnd j hj10
            have hsub_idx : X.dist a (seq j) - s j = X.dist a u - prefSum (j + 1) := by
              rw [hd_aj]
              dsimp only [prefSum]
              rw [Finset.sum_range_succ]
              omega
            have hget_eq : γj'.getVert (X.dist a (seq j) - s j) = seq (j + 1) := by
              rw [hsub_idx, hseq_j1]
              dsimp only [γj', γj]
              rw [getVert_copy_eq, Walk.take_getVert, min_eq_right]
              dsimp only [prefSum]
              rw [Finset.sum_range_succ]
              omega
            refine inv_le_hatStepKernel_near_getVert hδ hGrom hM₂
              (by
                dsimp only [D] at hpj_le
                omega) hγj'_geo hsj_lo hsj_hi ?_
            rw [hget_eq, SimpleGraph.dist_self]
            exact Nat.zero_le _
        · have hj_eq : j = 10 := by omega
          subst hj_eq
          have hseq10 : seq 10 = γu.getVert (R - 110 * (30 * δ)) := by
            have hsub : X.dist a u - prefSum 10 = R - 110 * (30 * δ) := by
              dsimp only [prefSum]
              rw [hs_sum]
              dsimp only [D]
              omega
            simp [seq, hsub]
          have hd_a10 : X.dist a (seq 10) = R - 110 * (30 * δ) := by
            rw [hseq10]
            simpa using (hconn.out.isGeodesic_geodesicWalk a u).dist_getVert (Nat.zero_le _)
              (by
                rw [hlen_u]
                omega)
          refine ⟨?_, ?_⟩
          · dsimp only [R']
            omega
          · let γ10 := γu.take (R - 110 * (30 * δ))
            have hend10 : γu.getVert (R - 110 * (30 * δ)) = seq 10 := hseq10.symm
            let γ10' : X.Walk a (seq 10) := γ10.copy rfl hend10
            have hγ10'_geo : γ10'.IsGeodesic :=
              (hconn.out.isGeodesic_geodesicWalk a u).subwalk
                ((γu.isSubwalk_take _).copy rfl hend10 rfl rfl)
            have hget10 : γ10'.getVert (X.dist a (seq 10) - 10 * (30 * δ)) = γu.getVert R' := by
              have hsub10 : X.dist a (seq 10) - 10 * (30 * δ) = R' := by
                rw [hd_a10]
                dsimp only [R']
                omega
              rw [hsub10]
              dsimp only [γ10', γ10]
              rw [getVert_copy_eq, Walk.take_getVert,
                min_eq_right (by
                  dsimp only [R']
                  omega)]
            rw [hseq11]
            refine inv_le_hatStepKernel_near_getVert hδ hGrom hM₂
              (by omega) hγ10'_geo (s := 10 * (30 * δ)) (by omega) (by omega) ?_
            rwa [hget10]
      have h1step := zeroChainL1Norm_pushZeroChain_le_one_sub haug
        (fun u _ w ↦ hitZeroChain_nonneg hδ hGrom hR' a 18 u w)
        (fun u hu ↦ (hu_props u hu).1) hdoeb
      rwa [Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast] at h1step
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      subst hne
      simp [ν']
  exact ⟨hsplit, hl1_step, haug', hA', hdiam', hcontr⟩

private lemma shell_contraction_iter {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ M₂ : ℕ} (hδ : 1 ≤ δ) (hM₂_pos : 1 ≤ M₂)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ)
    (hM₂ : ∀ x : V, (closedVertBall X (2 * (30 * δ)) x).card ≤ M₂) (a : V) :
    ∀ (m R₀ : ℕ) (ν : V →₀ ℚ),
      R₀ ≤ 270 * (30 * δ) →
      zeroChainAugmentation ν = 0 →
      (∀ u ∈ ν.support,
        R₀ + 120 * (30 * δ) * m - 12 * (30 * δ) ≤ X.dist a u ∧
        X.dist a u ≤ R₀ + 120 * (30 * δ) * m) →
      (∀ u₁ ∈ ν.support, ∀ u₂ ∈ ν.support, X.dist u₁ u₂ ≤ 30 * (30 * δ)) →
      (pushOneChain (rawStraighten X δ a) ν).l1Norm ≤
        ((540 * (30 * δ) : ℝ) +
          ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * (1 - ((M₂ : ℝ)⁻¹) ^ 11) ^ k) *
          zeroChainL1Norm ν
  | 0, R₀, ν, hR₀, _, hA, _ => by
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    refine l1Norm_pushOneChain_le fun u hu ↦ ?_
    have hu_hi : X.dist a u ≤ 270 * (30 * δ) := by
      have := (hA u hu).2
      omega
    have hcast : (X.dist a u : ℝ) ≤ (270 * (30 * δ) : ℝ) := by exact_mod_cast hu_hi
    linarith [l1Norm_rawStraighten_le hδ hGrom a u]
  | m + 1, R₀, ν, hR₀, haug, hA, hdiam => by
    have hmul_m : 120 * (30 * δ) * (m + 1) = 120 * (30 * δ) * m + 120 * (30 * δ) :=
      Nat.mul_succ (120 * (30 * δ)) m
    by_cases hlow : R₀ + 120 * (30 * δ) * (m + 1) < 150 * (30 * δ)
    · have hbase : (pushOneChain (rawStraighten X δ a) ν).l1Norm ≤
          (540 * (30 * δ) : ℝ) * zeroChainL1Norm ν := by
        refine l1Norm_pushOneChain_le fun u hu ↦ ?_
        have hu_hi : X.dist a u ≤ 270 * (30 * δ) := by
          have := (hA u hu).2
          omega
        have hcast : (X.dist a u : ℝ) ≤ (270 * (30 * δ) : ℝ) := by exact_mod_cast hu_hi
        linarith [l1Norm_rawStraighten_le hδ hGrom a u]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
          (216 * (30 * δ) : ℝ) * (1 - ((M₂ : ℝ)⁻¹) ^ 11) ^ k := by
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg ?_ k)
        have hinv : ((M₂ : ℝ)⁻¹) ^ 11 ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM₂_pos))
        linarith
      calc (pushOneChain (rawStraighten X δ a) ν).l1Norm
        _ ≤ (540 * (30 * δ) : ℝ) * zeroChainL1Norm ν := hbase
        _ ≤ ((540 * (30 * δ) : ℝ) +
              ∑ k ∈ Finset.range (m + 1), (216 * (30 * δ) : ℝ) * (1 - ((M₂ : ℝ)⁻¹) ^ 11) ^ k) *
              zeroChainL1Norm ν :=
            mul_le_mul_of_nonneg_right (by linarith) (zeroChainL1Norm_nonneg ν)
    · have hR_ge : 150 * (30 * δ) ≤ R₀ + 120 * (30 * δ) * (m + 1) := not_lt.mp hlow
      obtain ⟨hsplit, hl1_c, haug', hA', hdiam', hcontr⟩ :=
        shell_contraction_step hδ hM₂_pos hGrom hrips hM₂ hR_ge haug hA hdiam
      have hR'_eq : R₀ + 120 * (30 * δ) * (m + 1) - 120 * (30 * δ) =
          R₀ + 120 * (30 * δ) * m := by omega
      rw [hR'_eq] at hsplit hl1_c haug' hA' hdiam' hcontr
      have ih := shell_contraction_iter hδ hM₂_pos hGrom hrips hM₂ a m R₀
        (pushZeroChain (hitZeroChain X δ (R₀ + 120 * (30 * δ) * m) a 18) ν)
        hR₀ haug' hA' hdiam'
      let r : ℝ := 1 - ((M₂ : ℝ)⁻¹) ^ 11
      have hr0 : 0 ≤ r := by
        dsimp only [r]
        have hinv : ((M₂ : ℝ)⁻¹) ^ 11 ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM₂_pos))
        linarith
      have hr1 : r ≤ 1 := by
        dsimp only [r]
        have hpos : 0 ≤ ((M₂ : ℝ)⁻¹) ^ 11 := by positivity
        linarith
      have hcoef_nn : 0 ≤ (540 * (30 * δ) : ℝ) +
          ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k := by
        refine add_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
        exact mul_nonneg (by positivity) (pow_nonneg hr0 k)
      rw [hsplit]
      have hmul_ih : (pushOneChain (rawStraighten X δ a)
          (pushZeroChain (hitZeroChain X δ (R₀ + 120 * (30 * δ) * m) a 18)
            ν)).l1Norm ≤
          ((540 * (30 * δ) : ℝ) + ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k) *
            (r * zeroChainL1Norm ν) :=
        ih.trans (mul_le_mul_of_nonneg_left hcontr hcoef_nn)
      have hshift : (216 * (30 * δ) : ℝ) +
          r * ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k =
          ∑ k ∈ Finset.range (m + 1), (216 * (30 * δ) : ℝ) * r ^ k := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ']
        ring
      have h540 : (540 * (30 * δ) : ℝ) * r ≤ (540 * (30 * δ) : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (540 * (30 * δ) : ℝ) by positivity]
      have hlin : (216 * (30 * δ) : ℝ) * zeroChainL1Norm ν +
          ((540 * (30 * δ) : ℝ) + ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k) *
            (r * zeroChainL1Norm ν) ≤
          ((540 * (30 * δ) : ℝ) + ∑ k ∈ Finset.range (m + 1), (216 * (30 * δ) : ℝ) * r ^ k) *
            zeroChainL1Norm ν := by
        rw [← hshift]
        nlinarith [zeroChainL1Norm_nonneg ν]
      exact (RatOneChain.l1Norm_add_le _ _).trans ((add_le_add hl1_c hmul_ih).trans hlin)

private lemma adj_single_sub_shell_props {X : SimpleGraph V} [hconn : Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) {a u₁ u₂ : V} (hadj : X.Adj u₁ u₂) :
    let R : ℕ := max (X.dist a u₁) (X.dist a u₂)
    let ν : V →₀ ℚ := Finsupp.single u₁ 1 - Finsupp.single u₂ 1
    (∀ u ∈ ν.support, R - 12 * (30 * δ) ≤ X.dist a u ∧ X.dist a u ≤ R) ∧
    (∀ x ∈ ν.support, ∀ y ∈ ν.support, X.dist x y ≤ 30 * (30 * δ)) := by
  classical
  intro R ν
  have hd_adj : X.dist u₁ u₂ = 1 := dist_eq_one_iff_adj.mpr hadj
  have hmem_or : ∀ z ∈ ν.support, z = u₁ ∨ z = u₂ := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_sub hz) with h1 | h2
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h2))
  refine ⟨fun u hu ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have htri₁ := hconn.out.dist_triangle (u := a) (v := u₁) (w := u₂)
    have htri₂ := hconn.out.dist_triangle (u := a) (v := u₂) (w := u₁)
    rw [SimpleGraph.dist_comm (u := u₂) (v := u₁)] at htri₂
    have hle₁ : X.dist a u₁ ≤ R := le_max_left _ _
    have hle₂ : X.dist a u₂ ≤ R := le_max_right _ _
    have hmax : R = X.dist a u₁ ∨ R = X.dist a u₂ := max_choice _ _
    rcases hmem_or u hu with rfl | rfl
    · rcases hmax with hr | hr
      · omega
      · omega
    · rcases hmax with hr | hr
      · omega
      · omega
  · rcases hmem_or x hx with rfl | rfl
    · rcases hmem_or y hy with rfl | rfl
      · simp
      · omega
    · rcases hmem_or y hy with rfl | rfl
      · rw [SimpleGraph.dist_comm]
        omega
      · simp

/-- **Uniform Right-Lipschitz Stability of `rawStraighten`**: on a locally finite connected
quasi-transitive graph `X` with `1 ≤ δ`, `δ`-Gromov hyperbolicity, and `δ`-Rips slimness, there
exists `C_R ≥ 0` such that `(rawStraighten X δ a u - rawStraighten X δ a v).l1Norm ≤
C_R * X.dist u v` for all `a, u, v : V`. -/
theorem exists_l1Norm_rawStraighten_sub_le_mul_dist {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] (hqt : X.IsQuasiTransitive) {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ a u v : V,
      (rawStraighten X δ a u - rawStraighten X δ a v).l1Norm ≤ C_R * (X.dist u v : ℝ) := by
  obtain ⟨M₀, _, hM₀⟩ := exists_card_closedVertBall_le_of_isQuasiTransitive X hqt (2 * (30 * δ))
  let M₂ : ℕ := max 2 M₀
  have hM₂_pos : 1 ≤ M₂ := le_trans (by decide : 1 ≤ 2) (le_max_left 2 M₀)
  have hM₂ : ∀ x : V, (closedVertBall X (2 * (30 * δ)) x).card ≤ M₂ := fun x ↦
    (hM₀ x).trans (le_max_right 2 M₀)
  let r : ℝ := 1 - ((M₂ : ℝ)⁻¹) ^ 11
  have hinv_pos : 0 < ((M₂ : ℝ)⁻¹) ^ 11 := by positivity
  have hinv_le_one : ((M₂ : ℝ)⁻¹) ^ 11 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM₂_pos))
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    linarith
  have hr1 : r < 1 := by
    dsimp only [r]
    linarith
  let C_R : ℝ := 2 * ((540 * (30 * δ) : ℝ) + (216 * (30 * δ) : ℝ) * (1 - r)⁻¹)
  have hCR_nn : 0 ≤ C_R := by
    dsimp only [C_R]
    have hsub : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr1.le)
    positivity
  have hadj_le : ∀ (a u₁ u₂ : V), X.Adj u₁ u₂ →
      (rawStraighten X δ a u₁ - rawStraighten X δ a u₂).l1Norm ≤ C_R := by
    intro a u₁ u₂ hadj
    let R : ℕ := max (X.dist a u₁) (X.dist a u₂)
    let ν : V →₀ ℚ := Finsupp.single u₁ 1 - Finsupp.single u₂ 1
    obtain ⟨hA_ν, hdiam_ν⟩ := adj_single_sub_shell_props hδ (a := a) hadj
    have hpush_eq : pushOneChain (rawStraighten X δ a) ν =
        rawStraighten X δ a u₁ - rawStraighten X δ a u₂ := by
      dsimp only [ν]
      rw [map_sub, pushOneChain_single, pushOneChain_single, one_smul, one_smul]
    have hnorm_ν : zeroChainL1Norm ν ≤ 2 := by
      dsimp only [ν]
      have h := zeroChainL1Norm_sub_le (Finsupp.single u₁ 1) (Finsupp.single u₂ 1)
      rw [zeroChainL1Norm_single, zeroChainL1Norm_single] at h
      norm_num at h
      exact h
    by_cases hsmall : R ≤ 270 * (30 * δ)
    · rw [← hpush_eq]
      have h0 := shell_contraction_iter hδ hM₂_pos hGrom hrips hM₂ a 0 R ν hsmall
        (by simp [ν])
        (by
          simp only [Nat.mul_zero, add_zero]
          exact hA_ν) hdiam_ν
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
      have hsub_nn : 0 ≤ (216 * (30 * δ) : ℝ) * (1 - r)⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
      dsimp only [C_R]
      nlinarith [zeroChainL1Norm_nonneg ν]
    · let m : ℕ := (R - 150 * (30 * δ)) / (120 * (30 * δ))
      let R₀ : ℕ := R - 120 * (30 * δ) * m
      have hR_eq : R₀ + 120 * (30 * δ) * m = R := by
        dsimp only [R₀, m]
        have hm_le : 120 * (30 * δ) * ((R - 150 * (30 * δ)) / (120 * (30 * δ))) ≤
            R - 150 * (30 * δ) := Nat.mul_div_le _ _
        omega
      have hR₀_le : R₀ ≤ 270 * (30 * δ) := by
        dsimp only [R₀, m]
        have hpos_step : 0 < 120 * (30 * δ) := by omega
        have hmod := Nat.mod_lt (R - 150 * (30 * δ)) hpos_step
        have hdiv := Nat.div_add_mod (R - 150 * (30 * δ)) (120 * (30 * δ))
        omega
      rw [← hpush_eq]
      have hm_iter := shell_contraction_iter hδ hM₂_pos hGrom hrips hM₂ a m R₀ ν hR₀_le
        (by simp [ν])
        (by
          rw [hR_eq]
          exact hA_ν) hdiam_ν
      have hgeom : ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k ≤
          (216 * (30 * δ) : ℝ) * (1 - r)⁻¹ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub hr0 hr1 m) (by positivity)
      have hcoef_le : (540 * (30 * δ) : ℝ) +
          ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k ≤
          (540 * (30 * δ) : ℝ) + (216 * (30 * δ) : ℝ) * (1 - r)⁻¹ := by
        linarith
      have hcoef_pos : 0 ≤ (540 * (30 * δ) : ℝ) + (216 * (30 * δ) : ℝ) * (1 - r)⁻¹ :=
        add_nonneg (by positivity)
          (mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hr1.le)))
      calc (pushOneChain (rawStraighten X δ a) ν).l1Norm
        _ ≤ ((540 * (30 * δ) : ℝ) +
              ∑ k ∈ Finset.range m, (216 * (30 * δ) : ℝ) * r ^ k) * zeroChainL1Norm ν := hm_iter
        _ ≤ ((540 * (30 * δ) : ℝ) + (216 * (30 * δ) : ℝ) * (1 - r)⁻¹) * zeroChainL1Norm ν :=
            mul_le_mul_of_nonneg_right hcoef_le (zeroChainL1Norm_nonneg ν)
        _ ≤ ((540 * (30 * δ) : ℝ) + (216 * (30 * δ) : ℝ) * (1 - r)⁻¹) * 2 :=
            mul_le_mul_of_nonneg_left hnorm_ν hcoef_pos
        _ = C_R := by
            dsimp only [C_R]
            ring
  refine ⟨C_R, hCR_nn, fun a u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist u v
  rw [← hp]
  have hwalk : ∀ {x y : V} (w : X.Walk x y),
      (rawStraighten X δ a x - rawStraighten X δ a y).l1Norm ≤ C_R * (w.length : ℝ) := by
    intro x y w
    induction w with
    | nil => simp
    | @cons x z y hxz w' ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hsplit : rawStraighten X δ a x - rawStraighten X δ a y =
          (rawStraighten X δ a x - rawStraighten X δ a z) +
          (rawStraighten X δ a z - rawStraighten X δ a y) := by
        abel
      rw [hsplit]
      have htri := RatOneChain.l1Norm_add_le
        (rawStraighten X δ a x - rawStraighten X δ a z)
        (rawStraighten X δ a z - rawStraighten X δ a y)
      linarith [hadj_le a x z hxz, ih]
  exact hwalk p

end ShellContraction

end SimpleGraph
