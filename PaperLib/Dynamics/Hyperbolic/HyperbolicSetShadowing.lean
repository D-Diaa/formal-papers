/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.HyperbolicSet

import PaperLib.Dynamics.Hyperbolic.HyperbolicChartShadowing

/-!
# Shadowing Lemma for Compact Hyperbolic Invariant Sets

This module establishes the Brin–Stuck shadowing theorem under standard Lean axioms for compact
uniformly hyperbolic invariant sets of both open-domain $C^1$ local diffeomorphisms
(`PartialHomeomorph M M`, `Dynamics.IsOpenHyperbolicSet*` from
`PaperLib.Dynamics.Hyperbolic.HyperbolicSet`) and global $C^1$ diffeomorphisms (`M ≃ₜ M`,
`Dynamics.IsUniformlyHyperbolicSet*` from
`PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo`) on Banach-modelled boundaryless
Riemannian manifolds, and deduces intrinsic shadowing inside locally maximal hyperbolic sets
(`Dynamics.IsLocallyMaximalIn` and `Dynamics.IsLocallyMaximalSet`).

## Main results

* `Dynamics.IsOpenHyperbolicSetWith.exists_shadows_twoSided`,
  `Dynamics.IsOpenHyperbolicSet.exists_shadows_ordConnected`: Brin–Stuck shadowing of bi-infinite
  and `Set.OrdConnected` integer-interval $\delta$-pseudo-orbits near an open-domain compact
  hyperbolic invariant set `Λ` by exact `partialHomeomorphZPow` orbits in `f.source`.
* `Dynamics.IsOpenHyperbolicSet.exists_mem_shadows_ordConnected_of_isLocallyMaximalIn`: intrinsic
  shadowing inside a locally maximal open-domain compact hyperbolic invariant set.
* `Dynamics.IsUniformlyHyperbolicSetWith.exists_shadows_twoSided`,
  `Dynamics.IsUniformlyHyperbolicSet.exists_shadows_ordConnected`: Brin–Stuck shadowing of
  two-sided and `Set.OrdConnected` integer-interval $\delta$-pseudo-orbits near a global compact
  uniformly hyperbolic invariant set `Λ`.
* `Dynamics.IsUniformlyHyperbolicSet.exists_mem_shadows_ordConnected_of_isLocallyMaximalSet`:
  intrinsic shadowing (`z ∈ Λ`) inside a locally maximal global uniformly hyperbolic set.

## References

* M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press, Cambridge,
  2002, `doi:10.1017/cbo9780511755316`, `ISBN 978-0-521-80841-5`.
* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer-Verlag, Berlin, 1975, `doi:10.1007/bfb0081279`,
  `ISBN 978-3-540-07187-7`.
* S. Yu. Pilyugin, *Shadowing in Dynamical Systems*, Lecture Notes in Mathematics 1706,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093184`, `ISBN 978-3-540-66299-0`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, Cambridge, 1995,
  `doi:10.1017/cbo9780511809187`, `ISBN 978-0-521-34187-5`.

## Tags

hyperbolic set, shadowing lemma, pseudo-orbit, local maximality, diffeomorphism
-/

public section

open Bundle Filter Manifold Set Topology

namespace Dynamics

section ShadowingProofs

private lemma mem_or_isLeast_or_isGreatest_int {J : Set ℤ}
    (hJ : J.OrdConnected) (hJne : J.Nonempty) (k : ℤ) :
    k ∈ J ∨ (∃ a, IsLeast J a ∧ k < a) ∨ (∃ b, IsGreatest J b ∧ b < k) := by
  classical
  by_cases hk : k ∈ J
  · exact Or.inl hk
  · obtain ⟨k₀, hk₀⟩ := hJne
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · right; left
      have hbdd : ∀ m ∈ J, k < m := fun m hm ↦ by
        by_contra! hle; exact hk (hJ.out hm hk₀ ⟨hle, hlt.le⟩)
      obtain ⟨a, ha_mem, ha_le⟩ :=
        Int.exists_least_of_bdd ⟨k, fun m hm ↦ (hbdd m hm).le⟩ ⟨k₀, hk₀⟩
      exact ⟨a, ⟨ha_mem, ha_le⟩, hbdd a ha_mem⟩
    · exact absurd hk₀ hk
    · right; right
      have hbdd : ∀ m ∈ J, m < k := fun m hm ↦ by
        by_contra! hle; exact hk (hJ.out hk₀ hm ⟨hgt.le, hle⟩)
      obtain ⟨b, hb_mem, hb_le⟩ :=
        Int.exists_greatest_of_bdd ⟨k, fun m hm ↦ (hbdd m hm).le⟩ ⟨k₀, hk₀⟩
      exact ⟨b, ⟨hb_mem, hb_le⟩, hbdd b hb_mem⟩

private lemma int_ediv_emod_toNat_spec {N : ℕ} (hN : 0 < (N : ℤ)) (k : ℤ) :
    k = (k / (N : ℤ)) * (N : ℤ) + ((k % (N : ℤ)).toNat : ℤ) ∧ (k % (N : ℤ)).toNat < N := by
  have hr0 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN.ne'
  have hlt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k hN
  have hdiv : k % (N : ℤ) + (N : ℤ) * (k / (N : ℤ)) = k := Int.emod_add_mul_ediv k (N : ℤ)
  have hr_eq : ((k % (N : ℤ)).toNat : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg hr0
  exact ⟨by linarith, by omega⟩

private lemma exists_biinfinite_pseudoOrbit_extension {M : Type*} [PseudoMetricSpace M]
    {f : PartialHomeomorph M M} {Λ : Set M} {r_lip L_f δ : ℝ}
    (hΛ_src : Λ ⊆ f.source) (hΛ_inv : f '' Λ = Λ) (hr_lip : 0 < r_lip) (hL_f : 1 ≤ L_f)
    (hlip_nhds : ∀ p : M, (∃ a₀ ∈ Λ, dist p a₀ < r_lip) →
      p ∈ f.source ∧ ∀ q : M, dist p q < r_lip → dist (f p) (f q) ≤ L_f * dist p q)
    (hδ0 : 0 < δ) (hδ_r : δ ≤ r_lip / 2)
    {J : Set ℤ} {ξ : ℤ → M} (hJord : J.OrdConnected) (hJne : J.Nonempty)
    (hJstep : ∀ k ∈ J, k + 1 ∈ J → ξ k ∈ f.source ∧ dist (f (ξ k)) (ξ (k + 1)) < δ)
    (hJnear : ∀ k ∈ J, ∃ p ∈ Λ, dist (ξ k) p < δ) :
    ∃ ξ' : ℤ → M,
      (∀ k ∈ J, ξ' k = ξ k) ∧
      (∀ k : ℤ, ∃ p ∈ Λ, dist (ξ' k) p < δ) ∧
      (∀ k : ℤ, dist (f (ξ' k)) (ξ' (k + 1)) < (L_f + 1) * δ) := by
  classical
  have hp_ex : ∀ k : J, ∃ p ∈ Λ, dist (ξ k.1) p < δ := fun k ↦ hJnear k.1 k.2
  choose p_J hp_J_mem hp_J_dist using hp_ex
  let ξ' : ℤ → M := fun k ↦
    if _ : k ∈ J then ξ k
    else if hlo : ∃ a, IsLeast J a ∧ k < a then
      partialHomeomorphZPow f (k - hlo.choose) (p_J ⟨hlo.choose, hlo.choose_spec.1.1⟩)
    else if hhi : ∃ b, IsGreatest J b then
      partialHomeomorphZPow f (k - hhi.choose) (p_J ⟨hhi.choose, hhi.choose_spec.1⟩)
    else ξ k
  have hξ'_mem : ∀ {k : ℤ}, k ∈ J → ξ' k = ξ k := fun hk ↦ by simp only [ξ', hk, ↓reduceDIte]
  have hξ'_lo : ∀ {k a : ℤ} (ha : IsLeast J a), k < a →
      ξ' k = partialHomeomorphZPow f (k - a) (p_J ⟨a, ha.1⟩) := fun {k a} ha hka ↦ by
    have hknot : k ∉ J := fun hk ↦ (ha.2 hk).not_gt hka
    have hex : ∃ a', IsLeast J a' ∧ k < a' := ⟨a, ha, hka⟩
    simp only [ξ', hknot, ↓reduceDIte, hex, (ha.unique hex.choose_spec.1).symm]
  have hξ'_hi : ∀ {k b : ℤ} (hb : IsGreatest J b), b < k →
      ξ' k = partialHomeomorphZPow f (k - b) (p_J ⟨b, hb.1⟩) := fun {k b} hb hbk ↦ by
    have hknot : k ∉ J := fun hk ↦ (hb.2 hk).not_gt hbk
    have hno_lo : ¬ ∃ a, IsLeast J a ∧ k < a := fun ⟨a, ha, hka⟩ ↦
      (ha.2 hb.1).not_gt (hbk.trans hka)
    have hex : ∃ b', IsGreatest J b' := ⟨b, hb⟩
    simp only [ξ', hknot, ↓reduceDIte, hno_lo, hex, (hb.unique hex.choose_spec).symm]
  let δ₁ : ℝ := (L_f + 1) * δ
  have hδ₁0 : 0 < δ₁ := by positivity
  refine ⟨ξ', fun _ hk ↦ hξ'_mem hk, fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases mem_or_isLeast_or_isGreatest_int hJord hJne k with
        hk | ⟨a, ha, hka⟩ | ⟨b, hb, hbk⟩
    · rw [hξ'_mem hk]; exact ⟨p_J ⟨k, hk⟩, hp_J_mem ⟨k, hk⟩, hp_J_dist ⟨k, hk⟩⟩
    · rw [hξ'_lo ha hka]
      exact ⟨_, partialHomeomorphZPow_mem_of_invariant hΛ_src hΛ_inv (hp_J_mem _) _,
        by rw [dist_self]; exact hδ0⟩
    · rw [hξ'_hi hb hbk]
      exact ⟨_, partialHomeomorphZPow_mem_of_invariant hΛ_src hΛ_inv (hp_J_mem _) _,
        by rw [dist_self]; exact hδ0⟩
  · have hδ_le_δ₁ : δ < δ₁ := by dsimp only [δ₁]; nlinarith
    rcases mem_or_isLeast_or_isGreatest_int hJord hJne k with
        hk | ⟨a, ha, hka⟩ | ⟨b, hb, hbk⟩
    · rcases mem_or_isLeast_or_isGreatest_int hJord hJne (k + 1) with
          hk1 | ⟨a, ha, _⟩ | ⟨b, hb, hbk1⟩
      · rw [hξ'_mem hk, hξ'_mem hk1]; exact (hJstep k hk hk1).2.trans hδ_le_δ₁
      · exact absurd (ha.2 hk) (by omega)
      · have hkb : k = b := le_antisymm (hb.2 hk) (by omega)
        subst hkb
        rw [hξ'_mem hk, hξ'_hi hb hbk1, show k + 1 - k = (1 : ℕ) by omega,
          partialHomeomorphZPow_natCast, Function.iterate_one]
        have hpb_lip := (hlip_nhds (p_J ⟨k, hk⟩) ⟨p_J ⟨k, hk⟩, hp_J_mem _,
          by rw [dist_self]; exact hr_lip⟩).2 (ξ k) (by
            rw [dist_comm]; exact (hp_J_dist ⟨k, hk⟩).trans_le (hδ_r.trans (by linarith)))
        rw [dist_comm]
        calc dist (f (p_J ⟨k, hk⟩)) (f (ξ k))
            ≤ L_f * dist (p_J ⟨k, hk⟩) (ξ k) := hpb_lip
          _ < L_f * δ := mul_lt_mul_of_pos_left
              (by rw [dist_comm]; exact hp_J_dist ⟨k, hk⟩) (by positivity)
          _ < δ₁ := by dsimp only [δ₁]; linarith
    · rw [hξ'_lo ha hka, apply_partialHomeomorphZPow_of_invariant hΛ_src hΛ_inv (hp_J_mem _)]
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hka) with hk1 | hk1
      · rw [hξ'_lo ha hk1, show k - a + 1 = k + 1 - a by omega, dist_self]; exact hδ₁0
      · rw [hk1, hξ'_mem ha.1, show k - a + 1 = 0 by omega, partialHomeomorphZPow_zero, dist_comm]
        exact (hp_J_dist ⟨a, ha.1⟩).trans hδ_le_δ₁
    · rw [hξ'_hi hb hbk, hξ'_hi hb (by omega),
        apply_partialHomeomorphZPow_of_invariant hΛ_src hΛ_inv (hp_J_mem _),
        show k - b + 1 = k + 1 - b by omega, dist_self]; exact hδ₁0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

private lemma exists_shadows_ordConnected_master {f : PartialHomeomorph M M} {Λ : Set M}
    {C lam : ℝ} (h : IsOpenHyperbolicSetWith I f Λ C lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → M), J.OrdConnected → J.Nonempty →
      (∀ k ∈ J, k + 1 ∈ J → ξ k ∈ f.source ∧ dist (f (ξ k)) (ξ (k + 1)) < δ) →
      (∀ k ∈ J, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z : M, (∀ k : ℤ, partialHomeomorphZPow f k z ∈ f.source ∧
          ∃ p ∈ Λ, dist (partialHomeomorphZPow f k z) p < 2 * ε) ∧
        ∀ k ∈ J, dist (partialHomeomorphZPow f k z) (ξ k) < ε := by
  classical
  by_cases hΛne : Λ.Nonempty
  · -- Step 1: Choose uniform local Lipschitz constants and high-iterate shadowing parameters.
    obtain ⟨hs, -, hΛc, hΛ_src, hΛ_inv, -, -, -, hf, -⟩ := isOpenHyperbolicSetWith_iff.mp h
    obtain ⟨r_lip, hr_lip, L_f, hL_f, hlip_nhds⟩ :=
      exists_lipschitz_nhds_compact hs hΛc hΛ_src hf
    obtain ⟨N, hN1, hStepB⟩ := exists_stepB_iterate_shadowing h hΛne
    have hLN_pos : 0 < L_f ^ N := by positivity
    let ε_q : ℝ := min (ε / (2 * L_f ^ N)) (r_lip / (2 * L_f ^ N))
    have hε_q0 : 0 < ε_q := lt_min (by positivity) (by positivity)
    obtain ⟨δ_q, hδ_q0, hq_shad⟩ := hStepB hε_q0
    let K_step : ℝ := (2 * L_f) ^ N * (L_f + 1)
    have hK_step_pos : 0 < K_step := by positivity
    let δ : ℝ := min (r_lip / 2)
      (min (ε / (2 * (K_step + 1))) (min (r_lip / (2 * (K_step + 1))) (δ_q / (K_step + 1))))
    have hδ0 : 0 < δ := lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    refine ⟨δ, hδ0, fun J ξ hJord hJne hJstep hJnear ↦ ?_⟩
    -- Step 2: Extend `(ξ_k)_{k ∈ J}` to a bi-infinite `(L_f + 1)δ`-pseudo-orbit near `Λ`.
    obtain ⟨ξ', hξ'_mem, hξ'_near, hξ'_step⟩ := exists_biinfinite_pseudoOrbit_extension
      hΛ_src hΛ_inv hr_lip hL_f hlip_nhds hδ0 (min_le_left _ _) hJord hJne hJstep hJnear
    let δ₁ : ℝ := (L_f + 1) * δ
    have hδ₁0 : 0 < δ₁ := by positivity
    -- Step 3: Sample nearest points `q m ∈ Λ` at `m * N` to form an `f^[N]` `δ_q`-pseudo-orbit.
    choose p_all hp_all_mem hp_all_dist using hξ'_near
    let q : ℤ → M := fun m ↦ p_all (m * N)
    have hiter_ξ' : ∀ (m : ℤ) (j : ℕ), j ≤ N →
        dist (f^[j] (q m)) (ξ' (m * N + j)) ≤ (2 * L_f) ^ j * δ₁ := by
      intro m j hj
      induction j with
      | zero =>
        simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero, pow_zero, one_mul, q]
        rw [dist_comm]; exact (hp_all_dist _).le.trans (by dsimp only [δ₁]; nlinarith)
      | succ j ih =>
        have hj_le : j ≤ N := Nat.le_of_succ_le hj
        have hdj := ih hj_le
        have hpow_le : (2 * L_f) ^ j ≤ (2 * L_f) ^ N := pow_le_pow_right₀ (by linarith) hj_le
        have hdj_r : dist (f^[j] (q m)) (ξ' (m * N + j)) < r_lip := by
          have h1 : (2 * L_f) ^ j * δ₁ ≤ K_step * δ := by
            dsimp only [K_step, δ₁]
            exact (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans_eq (by ring)
          have h2 : δ ≤ r_lip / (2 * (K_step + 1)) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have h3 : (K_step + 1) * δ ≤ r_lip / 2 :=
            (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
              (by field_simp [(show (0 : ℝ) < K_step + 1 by positivity).ne'])
          linarith
        have hfj_mem : f^[j] (q m) ∈ Λ := iterate_mem_of_image_eq hΛ_inv (hp_all_mem _) j
        have hfl := (hlip_nhds (f^[j] (q m))
          ⟨f^[j] (q m), hfj_mem, by rw [dist_self]; exact hr_lip⟩).2 (ξ' (m * N + j)) hdj_r
        rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, ← add_assoc]
        calc dist (f (f^[j] (q m))) (ξ' (m * N + j + 1))
            ≤ dist (f (f^[j] (q m))) (f (ξ' (m * N + j))) +
                dist (f (ξ' (m * N + j))) (ξ' (m * N + j + 1)) := dist_triangle _ _ _
          _ ≤ L_f * ((2 * L_f) ^ j * δ₁) + L_f * ((2 * L_f) ^ j * δ₁) := add_le_add
              (hfl.trans (mul_le_mul_of_nonneg_left hdj (by linarith)))
              ((hξ'_step _).le.trans (by
                have h1 : 1 ≤ L_f * (2 * L_f) ^ j :=
                  one_le_mul_of_one_le_of_one_le hL_f (one_le_pow₀ (by linarith))
                nlinarith))
          _ = (2 * L_f) ^ (j + 1) * δ₁ := by rw [pow_succ]; ring
    have hq_step : ∀ m : ℤ, dist (f^[N] (q (m - 1))) (q m) < δ_q := fun m ↦ by
      have hdN := hiter_ξ' (m - 1) N le_rfl
      rw [show (m - 1) * (N : ℤ) + (N : ℤ) = m * N by ring] at hdN
      have h2 : δ ≤ δ_q / (K_step + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h3 : (K_step + 1) * δ ≤ δ_q :=
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
          (by field_simp [(show (0 : ℝ) < K_step + 1 by positivity).ne'])
      have h4 : (2 * L_f) ^ N * δ₁ = K_step * δ := by dsimp only [K_step, δ₁]; ring
      calc dist (f^[N] (q (m - 1))) (q m)
          ≤ dist (f^[N] (q (m - 1))) (ξ' (m * N)) + dist (ξ' (m * N)) (q m) := dist_triangle _ _ _
        _ < (K_step + 1) * δ :=
            (add_lt_add_of_le_of_lt (hdN.trans_eq h4) (hp_all_dist (m * N))).trans_eq (by ring)
        _ ≤ δ_q := h3
    -- Step 4: Shadow `q` by an exact `f^[N]`-orbit `w` and interpolate to an exact `f`-orbit `orb`.
    obtain ⟨w, hw⟩ := hq_shad q (fun m ↦ hp_all_mem (m * N)) hq_step
    have hN_pos : (0 : ℤ) < N := by omega
    let orb : ℤ → M := fun k ↦ f^[(k % (N : ℤ)).toNat] (w (k / (N : ℤ)))
    have horb_src : ∀ k : ℤ, orb k ∈ f.source := fun k ↦
      (iterate_mem_source_target_of_mem_partialHomeomorphDomain (hw (k / (N : ℤ))).1
        (int_ediv_emod_toNat_spec hN_pos k).2.le).1
    have horb_step : ∀ k : ℤ, orb (k + 1) = f (orb k) := fun k ↦ by
      let m := k / (N : ℤ)
      let r := (k % (N : ℤ)).toNat
      obtain ⟨hk_div, hrN⟩ := int_ediv_emod_toNat_spec hN_pos k
      have hk_eq : k + 1 = ((r + 1 : ℕ) : ℤ) + m * (N : ℤ) := by push_cast; linarith
      by_cases hr1 : r + 1 < N
      · have hdiv1 : (k + 1) / (N : ℤ) = m := by
          rw [hk_eq, Int.add_mul_ediv_right _ _ hN_pos.ne',
            Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hr1), zero_add]
        have hmod1 : ((k + 1) % (N : ℤ)).toNat = r + 1 := by
          rw [hk_eq, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr1), Int.toNat_natCast]
        change f^[((k + 1) % (N : ℤ)).toNat] (w ((k + 1) / (N : ℤ))) = f (f^[r] (w m))
        rw [hdiv1, hmod1, Function.iterate_succ_apply']
      · have hr_eqN : r + 1 = N := by omega
        have hk_eq' : k + 1 = (m + 1) * (N : ℤ) := by
          rw [hk_eq, show ((r + 1 : ℕ) : ℤ) = (N : ℤ) by exact_mod_cast hr_eqN]; ring
        have hdiv1 : (k + 1) / (N : ℤ) = m + 1 := by rw [hk_eq', Int.mul_ediv_cancel _ hN_pos.ne']
        have hmod1 : ((k + 1) % (N : ℤ)).toNat = 0 := by
          rw [hk_eq', Int.mul_emod_left, Int.toNat_zero]
        change f^[((k + 1) % (N : ℤ)).toNat] (w ((k + 1) / (N : ℤ))) = f (f^[r] (w m))
        rw [hdiv1, hmod1, Function.iterate_zero_apply, (hw m).2.1, ← hr_eqN,
          Function.iterate_succ_apply']
    have horb_zpow : ∀ k : ℤ, partialHomeomorphZPow f k (orb 0) = orb k :=
      fun k ↦ (eq_partialHomeomorphZPow_of_step horb_src horb_step k).symm
    -- Step 5: Bound `dist (orb k) (ξ' k) < ε` by summing `f^[r]`-error bounds from `w` and `ξ'`.
    have hiter_w : ∀ (m : ℤ) (j : ℕ), j ≤ N →
        dist (f^[j] (q m)) (f^[j] (w m)) ≤ L_f ^ j * ε_q := by
      intro m j hj
      induction j with
      | zero =>
        simp only [Function.iterate_zero_apply, pow_zero, one_mul]
        rw [dist_comm]; exact (hw m).2.2.le
      | succ j ih =>
        have hj_le : j ≤ N := Nat.le_of_succ_le hj
        have hdj_r : dist (f^[j] (q m)) (f^[j] (w m)) < r_lip := by
          have h1 : L_f ^ j * ε_q ≤ L_f ^ N * ε_q :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL_f hj_le) hε_q0.le
          have h2 : L_f ^ N * ε_q ≤ r_lip / 2 :=
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hLN_pos.le).trans_eq
              (by field_simp [hLN_pos.ne'])
          linarith [ih hj_le]
        have hfj_mem : f^[j] (q m) ∈ Λ := iterate_mem_of_image_eq hΛ_inv (hp_all_mem _) j
        have hfl := (hlip_nhds (f^[j] (q m))
          ⟨f^[j] (q m), hfj_mem, by rw [dist_self]; exact hr_lip⟩).2 (f^[j] (w m)) hdj_r
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (hfl.trans (mul_le_mul_of_nonneg_left (ih hj_le) (by linarith))).trans_eq
          (by rw [pow_succ]; ring)
    have horb_ξ' : ∀ k : ℤ, dist (orb k) (ξ' k) < ε := fun k ↦ by
      let m := k / (N : ℤ)
      let r := (k % (N : ℤ)).toNat
      obtain ⟨hk_eq, hr_lt⟩ := int_ediv_emod_toNat_spec hN_pos k
      have hr_le : r ≤ N := hr_lt.le
      have hd1 : dist (f^[r] (w m)) (f^[r] (q m)) ≤ ε / 2 := by
        rw [dist_comm]
        exact ((hiter_w m r hr_le).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL_f hr_le) hε_q0.le)).trans <|
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hLN_pos.le).trans_eq
            (by field_simp [hLN_pos.ne'])
      have hd2 : dist (f^[r] (q m)) (ξ' (m * N + r)) < ε / 2 := by
        have hpow_le : (2 * L_f) ^ r ≤ (2 * L_f) ^ N := pow_le_pow_right₀ (by linarith) hr_le
        have h2 : δ ≤ ε / (2 * (K_step + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        have h3 : K_step * δ < (K_step + 1) * δ := by linarith
        have h4 : (K_step + 1) * δ ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
            (by field_simp [(show (0 : ℝ) < K_step + 1 by positivity).ne'])
        calc dist (f^[r] (q m)) (ξ' (m * N + r))
            ≤ (2 * L_f) ^ N * δ₁ :=
              (hiter_ξ' m r hr_le).trans (mul_le_mul_of_nonneg_right hpow_le hδ₁0.le)
          _ = K_step * δ := by dsimp only [K_step, δ₁]; ring
          _ < ε / 2 := h3.trans_le h4
      change dist (f^[r] (w m)) (ξ' k) < ε; rw [hk_eq]
      exact (dist_triangle _ (f^[r] (q m)) _).trans_lt
        ((add_lt_add_of_le_of_lt hd1 hd2).trans_eq (add_halves ε))
    refine ⟨orb 0, fun k ↦ ?_, fun k hk ↦ ?_⟩
    · rw [horb_zpow k]
      have hδ_le_ε : δ ≤ ε := ((min_le_right _ _).trans (min_le_left _ _)).trans
        (div_le_self hε.le (by linarith))
      exact ⟨horb_src k, p_all k, hp_all_mem k, (dist_triangle _ (ξ' k) (p_all k)).trans_lt
        ((add_lt_add (horb_ξ' k) ((hp_all_dist k).trans_le hδ_le_ε)).trans_eq (by ring))⟩
    · rw [horb_zpow k, ← hξ'_mem k hk]; exact horb_ξ' k
  · have hΛ0 : Λ = ∅ := not_nonempty_iff_eq_empty.mp hΛne
    refine ⟨1, zero_lt_one, fun J ξ _ ⟨k₀, hk₀⟩ _ hJnear ↦ ?_⟩
    obtain ⟨p, hp, -⟩ := hJnear k₀ hk₀
    rw [hΛ0] at hp; exact False.elim hp

/-- Shadowing theorem for a compact hyperbolic invariant set `Λ` of an open-domain $C^1$ local
diffeomorphism `f : PartialHomeomorph M M`: every bi-infinite $\delta$-pseudo-orbit of `f` staying
within distance $\delta$ of `Λ` is $\varepsilon$-shadowed by an exact `partialHomeomorphZPow` orbit
in `f.source`. -/
theorem IsOpenHyperbolicSetWith.exists_shadows_twoSided {f : PartialHomeomorph M M} {Λ : Set M}
    {C lam : ℝ} (h : IsOpenHyperbolicSetWith I f Λ C lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℤ → M,
      (∀ k : ℤ, ξ k ∈ f.source ∧ dist (f (ξ k)) (ξ (k + 1)) < δ) →
      (∀ k : ℤ, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z : M, ∀ k : ℤ,
        partialHomeomorphZPow f k z ∈ f.source ∧ dist (partialHomeomorphZPow f k z) (ξ k) < ε := by
  obtain ⟨δ, hδ, hM⟩ := exists_shadows_ordConnected_master h hε
  refine ⟨δ, hδ, fun ξ hstep hnear ↦ ?_⟩
  obtain ⟨z, hz_src, hz_dist⟩ := hM univ ξ ordConnected_univ univ_nonempty
    (fun k _ _ ↦ hstep k) (fun k _ ↦ hnear k)
  exact ⟨z, fun k ↦ ⟨(hz_src k).1, hz_dist k (mem_univ k)⟩⟩

/-- Every open-domain compact hyperbolic invariant set `Λ` shadows arbitrary finite, one-sided, or
bi-infinite `Set.OrdConnected` integer-interval $\delta$-pseudo-orbits staying within $\delta$ of
`Λ`. -/
theorem IsOpenHyperbolicSet.exists_shadows_ordConnected {f : PartialHomeomorph M M} {Λ : Set M}
    (h : IsOpenHyperbolicSet I f Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → M), J.OrdConnected → J.Nonempty →
      (∀ k ∈ J, k + 1 ∈ J → ξ k ∈ f.source ∧ dist (f (ξ k)) (ξ (k + 1)) < δ) →
      (∀ k ∈ J, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z : M, (∀ k : ℤ, partialHomeomorphZPow f k z ∈ f.source) ∧
        ∀ k ∈ J, dist (partialHomeomorphZPow f k z) (ξ k) < ε := by
  obtain ⟨C, lam, hC⟩ := isOpenHyperbolicSet_iff.mp h
  obtain ⟨δ, hδ, hM⟩ := exists_shadows_ordConnected_master hC hε
  refine ⟨δ, hδ, fun J ξ hJord hJne hstep hnear ↦ ?_⟩
  obtain ⟨z, hz_src, hz_dist⟩ := hM J ξ hJord hJne hstep hnear
  exact ⟨z, fun k ↦ (hz_src k).1, hz_dist⟩

/-- Intrinsic shadowing inside a locally maximal open-domain compact hyperbolic invariant set `Λ`:
every `Set.OrdConnected` $\delta$-pseudo-orbit near `Λ` is $\varepsilon$-shadowed by a point
`z ∈ Λ`. -/
theorem IsOpenHyperbolicSet.exists_mem_shadows_ordConnected_of_isLocallyMaximalIn
    {f : PartialHomeomorph M M} {Λ : Set M} (h : IsOpenHyperbolicSet I f Λ)
    (hmax : IsLocallyMaximalIn f Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → M), J.OrdConnected → J.Nonempty →
      (∀ k ∈ J, k + 1 ∈ J → ξ k ∈ f.source ∧ dist (f (ξ k)) (ξ (k + 1)) < δ) →
      (∀ k ∈ J, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z ∈ Λ, (∀ k : ℤ, partialHomeomorphZPow f k z ∈ f.source) ∧
        ∀ k ∈ J, dist (partialHomeomorphZPow f k z) (ξ k) < ε := by
  obtain ⟨C, lam, hC⟩ := isOpenHyperbolicSet_iff.mp h
  obtain ⟨η, hη, hiso⟩ := isLocallyMaximalIn_iff.mp hmax
  obtain ⟨δ, hδ, hM⟩ := exists_shadows_ordConnected_master hC (lt_min hε (half_pos hη))
  refine ⟨δ, hδ, fun J ξ hJord hJne hstep hnear ↦ ?_⟩
  obtain ⟨z, hz_all, hz_J⟩ := hM J ξ hJord hJne hstep hnear
  have hz_mem : z ∈ Λ := hiso z fun k ↦ by
    obtain ⟨hsrc, p, hp, hdist⟩ := hz_all k
    exact ⟨hsrc, p, hp, hdist.trans_le (by linarith [min_le_right ε (η / 2)])⟩
  exact ⟨z, hz_mem, fun k ↦ (hz_all k).1, fun k hk ↦ (hz_J k hk).trans_le (min_le_left _ _)⟩

/-- Shadowing theorem for a uniformly hyperbolic compact invariant set `Λ` of a global $C^1$
diffeomorphism `f : M ≃ₜ M`: every two-sided $\delta$-pseudo-orbit staying within distance
$\delta$ of `Λ` is two-sided $\varepsilon$-shadowed in `M`. -/
theorem IsUniformlyHyperbolicSetWith.exists_shadows_twoSided {f : M ≃ₜ M} {Λ : Set M}
    {C lam : ℝ} (h : IsUniformlyHyperbolicSetWith I f Λ C lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℤ → M, IsTwoSidedPseudoOrbit f δ ξ →
      (∀ k : ℤ, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z : M, TwoSidedShadows f ε z ξ := by
  obtain ⟨δ, hδ, hsh⟩ := h.isOpenHyperbolicSetWith.exists_shadows_twoSided hε
  refine ⟨δ, hδ, fun ξ hξ hnear ↦ ?_⟩
  obtain ⟨z, hz⟩ := hsh ξ (fun k ↦ ⟨trivial, (isTwoSidedPseudoOrbit_iff.mp hξ).2 k⟩) hnear
  exact ⟨z, twoSidedShadows_iff.mpr ⟨hε, fun k ↦ by
    simpa only [partialHomeomorphZPow_toPartialHomeomorph] using (hz k).2⟩⟩

/-- Every global uniformly hyperbolic compact invariant set `Λ` of a $C^1$ diffeomorphism
`f : M ≃ₜ M` shadows arbitrary finite, one-sided, or `Set.OrdConnected` integer-interval
$\delta$-pseudo-orbits staying within distance $\delta$ of `Λ`. -/
theorem IsUniformlyHyperbolicSet.exists_shadows_ordConnected {f : M ≃ₜ M} {Λ : Set M}
    (h : IsUniformlyHyperbolicSet I f Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → M), IsOrdConnectedPseudoOrbit f δ J ξ →
      (∀ k ∈ J, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z : M, ∀ k ∈ J, dist ((f ^ k) z) (ξ k) < ε := by
  obtain ⟨δ, hδ, hsh⟩ := h.isOpenHyperbolicSet.exists_shadows_ordConnected hε
  refine ⟨δ, hδ, fun J ξ hξ hnear ↦ ?_⟩
  obtain ⟨-, hJord, hJne, hstep⟩ := isOrdConnectedPseudoOrbit_iff.mp hξ
  obtain ⟨z, -, hz⟩ := hsh J ξ hJord hJne (fun k hk hk1 ↦ ⟨trivial, hstep k hk hk1⟩) hnear
  exact ⟨z, fun k hk ↦ by simpa only [partialHomeomorphZPow_toPartialHomeomorph] using hz k hk⟩

/-- Intrinsic shadowing inside a locally maximal uniformly hyperbolic compact invariant set `Λ` of a
global $C^1$ diffeomorphism `f : M ≃ₜ M`: every `Set.OrdConnected` $\delta$-pseudo-orbit near `Λ`
is $\varepsilon$-shadowed by a point `z ∈ Λ`. -/
theorem IsUniformlyHyperbolicSet.exists_mem_shadows_ordConnected_of_isLocallyMaximalSet
    {f : M ≃ₜ M} {Λ : Set M} (h : IsUniformlyHyperbolicSet I f Λ)
    (hmax : IsLocallyMaximalSet f Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Set ℤ) (ξ : ℤ → M), IsOrdConnectedPseudoOrbit f δ J ξ →
      (∀ k ∈ J, ∃ p ∈ Λ, dist (ξ k) p < δ) →
      ∃ z ∈ Λ, ∀ k ∈ J, dist ((f ^ k) z) (ξ k) < ε := by
  obtain ⟨δ, hδ, hsh⟩ := h.isOpenHyperbolicSet.exists_mem_shadows_ordConnected_of_isLocallyMaximalIn
    ((isLocallyMaximalIn_toPartialHomeomorph_iff f Λ).mpr hmax) hε
  refine ⟨δ, hδ, fun J ξ hξ hnear ↦ ?_⟩
  obtain ⟨-, hJord, hJne, hstep⟩ := isOrdConnectedPseudoOrbit_iff.mp hξ
  obtain ⟨z, hzΛ, -, hz⟩ := hsh J ξ hJord hJne (fun k hk hk1 ↦ ⟨trivial, hstep k hk hk1⟩) hnear
  exact ⟨z, hzΛ, fun k hk ↦ by
    simpa only [partialHomeomorphZPow_toPartialHomeomorph] using hz k hk⟩

end ShadowingProofs

end Dynamics
