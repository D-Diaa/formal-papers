module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.InvariantLamination

/-!
# Density of Deck Orbits of Unstable Leaves

This module completes the proof of unstable-leaf orbit density (Link A, Steps A3–A4) on the
universal cover `E` of a codimension-one topological Anosov homeomorphism:

- `Dynamics.posRay_disjoint_locus_eq_singleton`: inside the unstable leaf `W^u(p₁)` of a
  one-sided fixed point `p₁ ∈ Λ`, the locus of points whose positive stable ray avoids `Λ` is
  reduced to `{p₁}`.
- `Dynamics.not_exists_fixedPt_posRay_disjoint`: no lifted periodic point `p₁ ∈ Λ` can have its
  entire open positive stable ray disjoint from a closed `Γ`- and `H₁`-invariant `W^u`-saturated
  set `Λ` (for `1 ≤ u`).
- `Dynamics.dense_deck_orbit_unstableSet`: for every `z₀ : E`, the `Γ`-orbit of `W^u(F, z₀)` is
  dense in `E`.
-/

open Filter Topology

namespace Dynamics

@[expose] public section

section PosRayDisjointSingleton

variable {E M : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
variable {P : E → M} {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ r₁ : ℝ}

/-- **Step A3**: Inside the unstable leaf `W^u(F, p₁)` of a fixed point `p₁ ∈ Λ` of
`H₁ = g₁ • F^{k₁}` (`k₁ > 0`, `g₁ ∈ Γ`), any point `y ∈ W^u(F, p₁)` whose positive stable ray
avoids `Λ` must equal `p₁`. -/
theorem posRay_disjoint_locus_eq_singleton
    (hP : IsCoveringMap P) (hr₁ : 0 < r₁)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
    (hsem : ∀ x : E, P (F x) = f (P x))
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (Γ : Subgroup (deck P))
    (hΓ_mem : ∀ g : deck P,
      g ∈ Γ ↔ ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b))
    (hΓ_idx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ)
    {Λ : Set E} (hΛ_Γ : ∀ g ∈ Γ, ∀ x ∈ Λ, g • x ∈ Λ)
    (hΛ_u : ∀ x ∈ Λ, unstableSet F x ⊆ Λ)
    {p₁ : E} {k₁ : ℕ} (hk₁ : 0 < k₁) {g₁ : deck P}
    (hp₁Λ : p₁ ∈ Λ) (hp₁_fix : g₁ • (F ^ (k₁ : ℤ)) p₁ = p₁)
    (hH₁_Λ : ∀ x : E, x ∈ Λ ↔ g₁ • (F ^ (k₁ : ℤ)) x ∈ Λ)
    (hH₁_lt : ∀ a b : E, LeafLt F hpos a b ↔
      LeafLt F hpos (g₁ • (F ^ (k₁ : ℤ)) a) (g₁ • (F ^ (k₁ : ℤ)) b))
    {y : E} (hy_u : y ∈ unstableSet F p₁)
    (hy_disj : ∀ w ∈ stableSet F y, LeafLt F hpos y w → w ∉ Λ) :
    y = p₁ := by
  let H₁ : E ≃ₜ E := (F ^ (k₁ : ℤ)).trans g₁.1
  have hH₁_apply : ∀ x : E, H₁ x = g₁ • (F ^ (k₁ : ℤ)) x := fun _ ↦ rfl
  have hH₁_p₁ : H₁ p₁ = p₁ := hp₁_fix
  have hH₁_symm_p₁ : H₁.symm p₁ = p₁ := by
    apply H₁.injective; rw [H₁.apply_symm_apply, hH₁_p₁]
  have hH₁_s : ∀ a b : E,
      b ∈ stableSet F a ↔ H₁ b ∈ stableSet F (H₁ a) := fun a b ↦ by
    obtain ⟨hFs, -⟩ := zpow_preserves_stableSet_and_unstableSet F (k₁ : ℤ)
    obtain ⟨hgs, -⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₁
    exact (hFs a b).trans (hgs ((F ^ (k₁ : ℤ)) a) ((F ^ (k₁ : ℤ)) b))
  have hH₁_u : ∀ a b : E,
      b ∈ unstableSet F a ↔ H₁ b ∈ unstableSet F (H₁ a) := fun a b ↦ by
    obtain ⟨-, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k₁ : ℤ)
    obtain ⟨-, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₁
    exact (hFu a b).trans (hgu ((F ^ (k₁ : ℤ)) a) ((F ^ (k₁ : ℤ)) b))
  let S : Set E :=
    {z ∈ unstableSet F p₁ | ∀ w ∈ stableSet F z, LeafLt F hpos z w → w ∉ Λ}
  have hS_H₁ : ∀ {z : E}, z ∈ S → H₁ z ∈ S := by
    rintro z ⟨hz_u, hz_disj⟩
    refine ⟨?_, fun w hw_s hlt ↦ ?_⟩
    · have h1 := (hH₁_u p₁ z).mp hz_u
      rwa [hH₁_p₁] at h1
    · let w' := H₁.symm w
      have hw'eq : H₁ w' = w := H₁.apply_symm_apply w
      have hw'_s : w' ∈ stableSet F z :=
        (hH₁_s z w').mpr (by rwa [hw'eq])
      have hw'_lt : LeafLt F hpos z w' :=
        (hH₁_lt z w').mpr (by rwa [← hH₁_apply, ← hH₁_apply, hw'eq])
      intro hwΛ
      exact hz_disj w' hw'_s hw'_lt ((hH₁_Λ w').mpr (by rwa [← hH₁_apply, hw'eq]))
  have hS_iter : ∀ (j : ℕ) {z : E}, z ∈ S → (H₁ ^ (j : ℤ)) z ∈ S := fun j ↦ by
    induction j with
    | zero => intro z hz; simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hz
    | succ j ih =>
      intro z hz
      rw [show ((j + 1 : ℕ) : ℤ) = 1 + (j : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply]
      exact hS_H₁ (ih hz)
  have hH₁_u_zpow : ∀ (m : ℤ) {z : E},
      z ∈ unstableSet F p₁ → (H₁ ^ m) z ∈ unstableSet F p₁ := by
    have hstep : ∀ {z : E},
        z ∈ unstableSet F p₁ → H₁ z ∈ unstableSet F p₁ := fun {z} hz ↦ by
      have h1 := (hH₁_u p₁ z).mp hz; rwa [hH₁_p₁] at h1
    have hback : ∀ {z : E},
        z ∈ unstableSet F p₁ → H₁.symm z ∈ unstableSet F p₁ := fun {z} hz ↦ by
      have h1 := (hH₁_u p₁ (H₁.symm z)).mpr (by rwa [hH₁_p₁, H₁.apply_symm_apply])
      exact h1
    have hnat : ∀ (n : ℕ) {z : E},
        z ∈ unstableSet F p₁ → (H₁ ^ (n : ℤ)) z ∈ unstableSet F p₁ := by
      intro n; induction n with
      | zero => intro z hz; simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hz
      | succ n ih =>
        intro z hz
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply]
        exact hstep (ih hz)
    have hneg : ∀ (n : ℕ) {z : E}, z ∈ unstableSet F p₁ →
        (H₁ ^ (-(n : ℤ))) z ∈ unstableSet F p₁ := by
      intro n; induction n with
      | zero => intro z hz; simpa only [Nat.cast_zero, neg_zero, zpow_zero,
          Homeomorph.one_apply] using hz
      | succ n ih =>
        intro z hz
        rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]
        exact hback (ih hz)
    intro m z hz
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n hz
    · exact hneg n hz
  -- Build a compact superset `K_S ⊆ W^u(p₁)` containing `S` using fundamental domain `K`.
  obtain ⟨K, hK_comp, hK_cov⟩ :=
    exists_compact_fundamental_domain hP hr₁ hP_lift hP_loc_iso Γ hΓ_idx
  choose gS hgS_Γ hgS_K using hK_cov
  have hr2 : 0 < r₀ / 2 := by positivity
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
    (fun c : E ↦ Metric.ball c (r₀ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr2⟩)
  have huniq : ∀ {c z₁ z₂ : E}, z₁ ∈ S → z₂ ∈ S →
      gS z₁ • z₁ ∈ Metric.ball c (r₀ / 2) →
      gS z₂ • z₂ ∈ Metric.ball c (r₀ / 2) → gS z₂ = gS z₁ := by
    intro c z₁ z₂ hz₁S hz₂S hB₁ hB₂
    have hdist : dist (gS z₁ • z₁) (gS z₂ • z₂) < r₀ := by
      have h1 : dist (gS z₁ • z₁) c < r₀ / 2 := Metric.mem_ball.mp hB₁
      have h2 : dist (gS z₂ • z₂) c < r₀ / 2 := Metric.mem_ball.mp hB₂
      calc dist (gS z₁ • z₁) (gS z₂ • z₂)
          ≤ dist (gS z₁ • z₁) c + dist c (gS z₂ • z₂) := dist_triangle _ _ _
        _ = dist (gS z₁ • z₁) c + dist (gS z₂ • z₂) c := by rw [dist_comm c]
        _ < r₀ / 2 + r₀ / 2 := add_lt_add h1 h2
        _ = r₀ := add_halves r₀
    have hgz_Λ : ∀ {z : E}, z ∈ S → gS z • z ∈ Λ := fun {z} hzS ↦
      hΛ_Γ (gS z) (hgS_Γ z) z (hΛ_u p₁ hp₁Λ hzS.1)
    have hgz_disj : ∀ {z : E}, z ∈ S →
        ∀ w ∈ stableSet F (gS z • z), LeafLt F hpos (gS z • z) w → w ∉ Λ := by
      intro z hzS w hw_s hlt hwΛ
      obtain ⟨hgs, -⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem (gS z)
      have hw'_s : (gS z)⁻¹ • w ∈ stableSet F z :=
        (hgs z ((gS z)⁻¹ • w)).mpr (by rwa [smul_inv_smul])
      have hw'_lt : LeafLt F hpos z ((gS z)⁻¹ • w) :=
        ((hΓ_mem (gS z)).mp (hgS_Γ z) z ((gS z)⁻¹ • w)).mpr (by rwa [smul_inv_smul])
      have hw'_Λ : (gS z)⁻¹ • w ∈ Λ := hΛ_Γ (gS z)⁻¹ (Γ.inv_mem (hgS_Γ z)) w hwΛ
      exact hzS.2 ((gS z)⁻¹ • w) hw'_s hw'_lt hw'_Λ
    have hwu : gS z₂ • z₂ ∈ unstableSet F (gS z₁ • z₁) :=
      mem_unstableSet_of_posRay_disjoint_of_dist_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc hΛ_u
        (hgz_Λ hz₁S) (hgz_Λ hz₂S) hdist (hgz_disj hz₁S) (hgz_disj hz₂S)
    obtain ⟨-, hgu₁⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem (gS z₁)
    have hz₁₂ : z₁ ∈ unstableSet F z₂ :=
      mem_unstableSet_trans (mem_unstableSet_comm.mp hz₂S.1) hz₁S.1
    have hgz₁₂ : gS z₁ • z₁ ∈ unstableSet F (gS z₁ • z₂) :=
      (hgu₁ z₂ z₁).mp hz₁₂
    have hgz₂_u : gS z₂ • z₂ ∈ unstableSet F (gS z₁ • z₂) :=
      mem_unstableSet_trans hgz₁₂ hwu
    have hprod_u : ((gS z₁)⁻¹ * gS z₂) • z₂ ∈ unstableSet F z₂ := by
      rw [mul_smul]
      exact (hgu₁ z₂ ((gS z₁)⁻¹ • (gS z₂ • z₂))).mpr (by rwa [smul_inv_smul])
    have heq1 : (gS z₁)⁻¹ * gS z₂ = 1 := by
      by_contra hne
      exact deck_smul_notMem_unstableSet hr₁ hdeck_sep hsem hne z₂ hprod_u
    exact inv_mul_eq_one.mp heq1 |>.symm
  have hd_ex : ∀ c : E, ∃ d : deck P,
      ∀ z ∈ S, gS z • z ∈ Metric.ball c (r₀ / 2) → gS z = d := fun c ↦ by
    by_cases h : ∃ z ∈ S, gS z • z ∈ Metric.ball c (r₀ / 2)
    · obtain ⟨z₀, hz₀S, hz₀B⟩ := h
      exact ⟨gS z₀, fun z hzS hzB ↦ huniq hz₀S hzS hz₀B hzB⟩
    · exact ⟨1, fun z hzS hzB ↦ (h ⟨z, hzS, hzB⟩).elim⟩
  choose d hd using hd_ex
  let K_S : Set E :=
    (⋃ c ∈ s, (fun x : E ↦ (d c)⁻¹ • x) '' (K ∩ Metric.closedBall c (r₀ / 2))) ∩
      unstableSet F p₁
  have hK_S_comp : IsCompact K_S := by
    refine (s.isCompact_biUnion fun c _ ↦ ?_).inter_right
      (isClosed_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc p₁)
    exact (hK_comp.inter_right Metric.isClosed_closedBall).image (d c)⁻¹.1.continuous
  have hS_sub : S ⊆ K_S := fun z hzS ↦ by
    have hmem : gS z • z ∈ ⋃ c ∈ s, Metric.ball c (r₀ / 2) := hs (hgS_K z)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨c, hcs, hcB⟩ := hmem
    refine ⟨Set.mem_iUnion₂.mpr ⟨c, hcs, gS z • z,
      ⟨hgS_K z, Metric.ball_subset_closedBall hcB⟩, ?_⟩, hzS.1⟩
    dsimp only
    rw [← hd c z hzS hcB, inv_smul_smul]
  -- Backward contraction of `H₁⁻¹` on `W^u(p₁) ∩ B(p₁, r₀)`.
  have hH₁_symm_eq : ∃ d₀ : deck P,
      ∀ x : E, H₁.symm x = d₀ • (F ^ (-(k₁ : ℤ))) x := by
    obtain ⟨d₀, -, hd₀⟩ := exists_deck_conj_zpow hsem (-(k₁ : ℤ)) g₁⁻¹
    refine ⟨d₀, fun x ↦ ?_⟩
    rw [← hd₀ x]
    apply H₁.injective
    rw [H₁.apply_symm_apply]
    symm
    change g₁ • (F ^ (k₁ : ℤ)) ((F ^ (-(k₁ : ℤ))) (g₁⁻¹ • x)) = x
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
      smul_inv_smul]
  have hH₁_symm_con : ∀ {z : E}, z ∈ unstableSet F p₁ → dist z p₁ < r₀ →
      dist (H₁.symm z) p₁ ≤ lam ^ k₁ * dist z p₁ := by
    intro z hz_u hdist
    have hz_in : z ∈ Set.range (hpos p₁) := (hh p₁).2.2.1 (Metric.mem_ball.mpr hdist)
    have hz_loc : z ∈ localUnstableSet F ε p₁ := by
      have hpl := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F p₁) ⟨(0, 0), (hh p₁).2.1⟩
      have hmem : z ∈ unstableSet F p₁ ∩ Set.range (hpos p₁) := ⟨hz_u, hz_in⟩
      rw [hpl] at hmem
      exact hmem.1
    obtain ⟨d₀, hd₀⟩ := hH₁_symm_eq
    calc dist (H₁.symm z) p₁
        = dist (H₁.symm z) (H₁.symm p₁) := by rw [hH₁_symm_p₁]
      _ = dist (d₀ • (F ^ (-(k₁ : ℤ))) z) (d₀ • (F ^ (-(k₁ : ℤ))) p₁) := by
          rw [hd₀ z, hd₀ p₁]
      _ = dist ((F ^ (-(k₁ : ℤ))) z) ((F ^ (-(k₁ : ℤ))) p₁) :=
          (hdeck_iso d₀).dist_eq _ _
      _ = dist ((F ^ (-(k₁ : ℤ))) p₁) ((F ^ (-(k₁ : ℤ))) z) := dist_comm _ _
      _ ≤ lam ^ k₁ * dist p₁ z := hcon_u p₁ z hz_loc k₁
      _ = lam ^ k₁ * dist z p₁ := by rw [dist_comm]
  have hlamk_lt : lam ^ k₁ < 1 := pow_lt_one₀ hlam.1.le hlam.2 hk₁.ne'
  have hlamk_nonneg : 0 ≤ lam ^ k₁ := pow_nonneg hlam.1.le k₁
  have hH₁_neg_con : ∀ (m : ℕ) {z : E}, z ∈ unstableSet F p₁ → dist z p₁ < r₀ →
      dist ((H₁ ^ (-(m : ℤ))) z) p₁ ≤ (lam ^ k₁) ^ m * dist z p₁ := fun m ↦ by
    induction m with
    | zero => intro z _ _; simp
    | succ m ih =>
      intro z hz_u hdist
      have hprev := ih hz_u hdist
      have hprev_lt : dist ((H₁ ^ (-(m : ℤ))) z) p₁ < r₀ := by
        have hpow_le : (lam ^ k₁) ^ m ≤ 1 := pow_le_one₀ hlamk_nonneg hlamk_lt.le
        calc dist ((H₁ ^ (-(m : ℤ))) z) p₁
            ≤ (lam ^ k₁) ^ m * dist z p₁ := hprev
          _ ≤ 1 * dist z p₁ := mul_le_mul_of_nonneg_right hpow_le dist_nonneg
          _ = dist z p₁ := one_mul _
          _ < r₀ := hdist
      have hstep := hH₁_symm_con (hH₁_u_zpow (-(m : ℤ)) hz_u) hprev_lt
      rw [show -((m + 1 : ℕ) : ℤ) = -1 + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply]
      calc dist (H₁.symm ((H₁ ^ (-(m : ℤ))) z)) p₁
          ≤ lam ^ k₁ * dist ((H₁ ^ (-(m : ℤ))) z) p₁ := hstep
        _ ≤ lam ^ k₁ * ((lam ^ k₁) ^ m * dist z p₁) :=
            mul_le_mul_of_nonneg_left hprev hlamk_nonneg
        _ = (lam ^ k₁) ^ (m + 1) * dist z p₁ := by rw [pow_succ']; ring
  -- Finite open subcover of `K_S` by `(H₁ ^ (-n)) ⁻¹' B(p₁, r₀)`.
  let U : ℕ → Set E := fun n ↦ (H₁ ^ (-(n : ℤ))) ⁻¹' Metric.ball p₁ r₀
  have hK_S_cov : K_S ⊆ ⋃ n : ℕ, U n := fun z hz ↦ by
    have htend := tendsto_unstableSet_of_fixedPt hdeck_iso hsem hk₁ g₁ hp₁_fix hz.2
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend r₀ hr₀)
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (hn n le_rfl)⟩
  obtain ⟨t, ht⟩ := hK_S_comp.elim_finite_subcover U
    (fun n ↦ Metric.isOpen_ball.preimage (H₁ ^ (-(n : ℤ))).continuous) hK_S_cov
  let M : ℕ := t.sup id
  have hK_S_sub : K_S ⊆ U M := fun z hz ↦ by
    have hmem := ht hz
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨n, hnt, hzn⟩ := hmem
    have hnM : n ≤ M := Finset.le_sup (f := id) hnt
    have hzn_dist : dist ((H₁ ^ (-(n : ℤ))) z) p₁ < r₀ := Metric.mem_ball.mp hzn
    have hbound := hH₁_neg_con (M - n) (hH₁_u_zpow (-(n : ℤ)) hz.2) hzn_dist
    have hexp : -((M - n : ℕ) : ℤ) + -(n : ℤ) = -(M : ℤ) := by omega
    rw [← Homeomorph.mul_apply, ← zpow_add, hexp] at hbound
    have hpow_le : (lam ^ k₁) ^ (M - n) ≤ 1 := pow_le_one₀ hlamk_nonneg hlamk_lt.le
    refine Metric.mem_ball.mpr ?_
    calc dist ((H₁ ^ (-(M : ℤ))) z) p₁
        ≤ (lam ^ k₁) ^ (M - n) * dist ((H₁ ^ (-(n : ℤ))) z) p₁ := hbound
      _ ≤ 1 * dist ((H₁ ^ (-(n : ℤ))) z) p₁ :=
          mul_le_mul_of_nonneg_right hpow_le dist_nonneg
      _ = dist ((H₁ ^ (-(n : ℤ))) z) p₁ := one_mul _
      _ < r₀ := hzn_dist
  -- Every forward iterate `H₁ ^ (j + M) y` lies in `S ⊆ K_S ⊆ U M`, forcing `y = p₁`.
  have hyS : y ∈ S := ⟨hy_u, hy_disj⟩
  have hdist_le : ∀ j : ℕ, dist y p₁ ≤ (lam ^ k₁) ^ j * r₀ := fun j ↦ by
    have hiter_in : (H₁ ^ ((j + M : ℕ) : ℤ)) y ∈ U M :=
      hK_S_sub (hS_sub (hS_iter (j + M) hyS))
    have hexp1 : -(M : ℤ) + ((j + M : ℕ) : ℤ) = (j : ℤ) := by omega
    have hj_dist : dist ((H₁ ^ (j : ℤ)) y) p₁ < r₀ := by
      have h1 : dist ((H₁ ^ (-(M : ℤ))) ((H₁ ^ ((j + M : ℕ) : ℤ)) y)) p₁ < r₀ :=
        Metric.mem_ball.mp hiter_in
      rwa [← Homeomorph.mul_apply, ← zpow_add, hexp1] at h1
    have hbound := hH₁_neg_con j (hH₁_u_zpow (j : ℤ) hy_u) hj_dist
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
      at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left hj_dist.le (pow_nonneg hlamk_nonneg j))
  have htend0 : Tendsto (fun j : ℕ ↦ (lam ^ k₁) ^ j * r₀) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlamk_nonneg hlamk_lt).mul_const r₀
  have hle0 : dist y p₁ ≤ 0 := ge_of_tendsto htend0 (Eventually.of_forall hdist_le)
  exact dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)

end PosRayDisjointSingleton

section NoFixedPtPosRayDisjoint

variable {E M : Type*} [MetricSpace E] [CompleteSpace E] [SimplyConnectedSpace E]
variable [LocallyPathConnectedSpace E] [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
variable {P : E → M} {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ r₁ : ℝ}

/-- **Step A4**: For `1 ≤ u`, no lifted periodic point `p₁ ∈ Λ` fixed by an orientation- and
`Λ`-preserving map `H₁ = g₁ • F^{k₁}` (`k₁ > 0`, `g₁ ∈ Γ`) can have its positive stable ray
disjoint from a closed `Γ`-invariant `W^u`-saturated set `Λ`. -/
theorem not_exists_fixedPt_posRay_disjoint
    (hu : 1 ≤ u) (hP : IsCoveringMap P) (hr₁ : 0 < r₁)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
    (hsem : ∀ x : E, P (F x) = f (P x))
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (Γ : Subgroup (deck P))
    (hΓ_mem : ∀ g : deck P,
      g ∈ Γ ↔ ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b))
    (hΓ_idx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ)
    (hΓ_norm : ∀ g ∈ Γ, ∀ m : ℤ,
      ∃ h ∈ Γ, ∀ x : E, (F ^ m) (g • x) = h • (F ^ m) x)
    {Λ : Set E} (hΛ_Γ : ∀ g ∈ Γ, ∀ x ∈ Λ, g • x ∈ Λ)
    (hΛ_u : ∀ x ∈ Λ, unstableSet F x ⊆ Λ)
    {p₁ : E} {k₁ : ℕ} (hk₁ : 0 < k₁) {g₁ : deck P} (hg₁Γ : g₁ ∈ Γ)
    (hp₁Λ : p₁ ∈ Λ) (hp₁_fix : g₁ • (F ^ (k₁ : ℤ)) p₁ = p₁)
    (hH₁_Λ : ∀ x : E, x ∈ Λ ↔ g₁ • (F ^ (k₁ : ℤ)) x ∈ Λ)
    (hH₁_lt : ∀ a b : E, LeafLt F hpos a b ↔
      LeafLt F hpos (g₁ • (F ^ (k₁ : ℤ)) a) (g₁ • (F ^ (k₁ : ℤ)) b))
    (hp₁_disj : ∀ w ∈ stableSet F p₁, LeafLt F hpos p₁ w → w ∉ Λ) :
    False := by
  -- Build `H₁ = g₁ • F^{k₁}` and `H₂ = g₂ • F^{2 k₁}` preserving `C ⊆ W^u(p₁) \ {p₁}`.
  let H₁ : E ≃ₜ E := (F ^ (k₁ : ℤ)).trans g₁.1
  have hH₁_p₁ : H₁ p₁ = p₁ := hp₁_fix
  have hH₁_u_p₁ : ∀ x : E,
      x ∈ unstableSet F p₁ ↔ H₁ x ∈ unstableSet F p₁ := fun x ↦ by
    obtain ⟨-, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k₁ : ℤ)
    obtain ⟨-, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₁
    have h1 := (hFu p₁ x).trans (hgu ((F ^ (k₁ : ℤ)) p₁) ((F ^ (k₁ : ℤ)) x))
    rw [hp₁_fix] at h1
    exact h1
  obtain ⟨C, hC_sub, hC_ne, hC_conn, -, hC_fwd, hC_bwd⟩ :=
    exists_invariant_component_punctured_unstableSet hu hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      H₁ hH₁_p₁ hH₁_u_p₁
  obtain ⟨g₁', hg₁'Γ, hg₁'_eq⟩ := hΓ_norm g₁ hg₁Γ (k₁ : ℤ)
  let g₂ : deck P := g₁ * g₁'
  let k₂ : ℕ := 2 * k₁
  have hk₂ : 0 < k₂ := by omega
  let H₂ : E ≃ₜ E := (F ^ (k₂ : ℤ)).trans g₂.1
  have hH₂_eq : ∀ x : E, H₂ x = H₁ (H₁ x) := fun x ↦ by
    change (g₁ * g₁') • (F ^ ((2 * k₁ : ℕ) : ℤ)) x =
      g₁ • (F ^ (k₁ : ℤ)) (g₁ • (F ^ (k₁ : ℤ)) x)
    rw [hg₁'_eq ((F ^ (k₁ : ℤ)) x), ← mul_smul, ← Homeomorph.mul_apply, ← zpow_add]
    have hexp : ((2 * k₁ : ℕ) : ℤ) = (k₁ : ℤ) + (k₁ : ℤ) := by push_cast; ring
    rw [hexp]
  have hH₂_symm_eq : ∀ x : E, H₂.symm x = H₁.symm (H₁.symm x) := fun x ↦ by
    apply H₂.injective
    rw [H₂.apply_symm_apply, hH₂_eq, H₁.apply_symm_apply, H₁.apply_symm_apply]
  have hH₂_p₁ : H₂ p₁ = p₁ := by rw [hH₂_eq, hH₁_p₁, hH₁_p₁]
  have hH₂_s : ∀ a b : E,
      b ∈ stableSet F a ↔ H₂ b ∈ stableSet F (H₂ a) := fun a b ↦ by
    obtain ⟨hFs, -⟩ := zpow_preserves_stableSet_and_unstableSet F (k₂ : ℤ)
    obtain ⟨hgs, -⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₂
    exact (hFs a b).trans (hgs ((F ^ (k₂ : ℤ)) a) ((F ^ (k₂ : ℤ)) b))
  have hH₂_u : ∀ a b : E,
      b ∈ unstableSet F a ↔ H₂ b ∈ unstableSet F (H₂ a) := fun a b ↦ by
    obtain ⟨-, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k₂ : ℤ)
    obtain ⟨-, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₂
    exact (hFu a b).trans (hgu ((F ^ (k₂ : ℤ)) a) ((F ^ (k₂ : ℤ)) b))
  have hH₂_lt : ∀ a b : E,
      LeafLt F hpos a b ↔ LeafLt F hpos (H₂ a) (H₂ b) := fun a b ↦ by
    rw [hH₂_eq a, hH₂_eq b]
    exact (hH₁_lt a b).trans (hH₁_lt (H₁ a) (H₁ b))
  have hH₂_s_zpow : ∀ (m : ℤ) (a b : E),
      b ∈ stableSet F a ↔ (H₂ ^ m) b ∈ stableSet F ((H₂ ^ m) a) := by
    have hback : ∀ a b : E,
        b ∈ stableSet F a ↔ H₂.symm b ∈ stableSet F (H₂.symm a) := fun a b ↦ by
      have h1 := hH₂_s (H₂.symm a) (H₂.symm b)
      simpa only [H₂.apply_symm_apply] using h1.symm
    have hnat : ∀ (n : ℕ) (a b : E),
        b ∈ stableSet F a ↔
          (H₂ ^ (n : ℤ)) b ∈ stableSet F ((H₂ ^ (n : ℤ)) a) := fun n ↦ by
      induction n with
      | zero => intro a b; simp
      | succ n ih =>
        intro a b
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply, Homeomorph.mul_apply]
        exact (ih a b).trans (hH₂_s _ _)
    have hneg : ∀ (n : ℕ) (a b : E),
        b ∈ stableSet F a ↔
          (H₂ ^ (-(n : ℤ))) b ∈ stableSet F ((H₂ ^ (-(n : ℤ))) a) := fun n ↦ by
      induction n with
      | zero => intro a b; simp
      | succ n ih =>
        intro a b
        rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply, Homeomorph.mul_apply]
        exact (ih a b).trans (hback _ _)
    intro m a b
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n a b
    · exact hneg n a b
  have hH₂_u_zpow : ∀ (m : ℤ) (a b : E),
      b ∈ unstableSet F a ↔ (H₂ ^ m) b ∈ unstableSet F ((H₂ ^ m) a) := by
    have hback : ∀ a b : E,
        b ∈ unstableSet F a ↔ H₂.symm b ∈ unstableSet F (H₂.symm a) :=
      fun a b ↦ by
        have h1 := hH₂_u (H₂.symm a) (H₂.symm b)
        simpa only [H₂.apply_symm_apply] using h1.symm
    have hnat : ∀ (n : ℕ) (a b : E),
        b ∈ unstableSet F a ↔
          (H₂ ^ (n : ℤ)) b ∈ unstableSet F ((H₂ ^ (n : ℤ)) a) := fun n ↦ by
      induction n with
      | zero => intro a b; simp
      | succ n ih =>
        intro a b
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply, Homeomorph.mul_apply]
        exact (ih a b).trans (hH₂_u _ _)
    have hneg : ∀ (n : ℕ) (a b : E),
        b ∈ unstableSet F a ↔
          (H₂ ^ (-(n : ℤ))) b ∈ unstableSet F ((H₂ ^ (-(n : ℤ))) a) :=
      fun n ↦ by
        induction n with
        | zero => intro a b; simp
        | succ n ih =>
          intro a b
          rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Homeomorph.mul_apply, Homeomorph.mul_apply]
          exact (ih a b).trans (hback _ _)
    intro m a b
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n a b
    · exact hneg n a b
  have hH₂_lt_zpow : ∀ (m : ℤ) (a b : E),
      LeafLt F hpos a b ↔ LeafLt F hpos ((H₂ ^ m) a) ((H₂ ^ m) b) := by
    have hback : ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (H₂.symm a) (H₂.symm b) :=
      fun a b ↦ by
        have h1 := hH₂_lt (H₂.symm a) (H₂.symm b)
        simpa only [H₂.apply_symm_apply] using h1.symm
    have hnat : ∀ (n : ℕ) (a b : E),
        LeafLt F hpos a b ↔
          LeafLt F hpos ((H₂ ^ (n : ℤ)) a) ((H₂ ^ (n : ℤ)) b) := fun n ↦ by
      induction n with
      | zero => intro a b; simp
      | succ n ih =>
        intro a b
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply, Homeomorph.mul_apply]
        exact (ih a b).trans (hH₂_lt _ _)
    have hneg : ∀ (n : ℕ) (a b : E),
        LeafLt F hpos a b ↔
          LeafLt F hpos ((H₂ ^ (-(n : ℤ))) a) ((H₂ ^ (-(n : ℤ))) b) :=
      fun n ↦ by
        induction n with
        | zero => intro a b; simp
        | succ n ih =>
          intro a b
          rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Homeomorph.mul_apply, Homeomorph.mul_apply]
          exact (ih a b).trans (hback _ _)
    intro m a b
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n a b
    · exact hneg n a b
  have hC_H₂ : ∀ {x : E}, x ∈ C → H₂ x ∈ C := fun {x} hx ↦ by
    rw [hH₂_eq]; exact hC_fwd x hx
  have hC_H₂_symm : ∀ {x : E}, x ∈ C → H₂.symm x ∈ C := fun {x} hx ↦ by
    rw [hH₂_symm_eq]; exact hC_bwd x hx
  have hC_neg_iter : ∀ (j : ℕ) {x : E},
      x ∈ C → (H₂ ^ (-(j : ℤ))) x ∈ C := fun j ↦ by
    induction j with
    | zero => intro x hx; simpa only [Nat.cast_zero, neg_zero, zpow_zero,
        Homeomorph.one_apply] using hx
    | succ j ih =>
      intro x hx
      rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply]
      exact hC_H₂_symm (ih hx)
  -- Open `W^u`-saturated neighborhood `W` of `W^s_+(p₁)` and its closed complement `K_W ⊇ Λ`.
  let W : Set E :=
    {x : E | ∃ q ∈ stableSet F p₁, LeafLt F hpos p₁ q ∧ x ∈ unstableSet F q}
  let K_W : Set E := Wᶜ
  have hW_open : IsOpen W :=
    isOpen_unstableSaturation_posRay hlam hε hr₀ hcon_s hcon_u hpos hh hinc p₁
  have hK_W_cl : IsClosed K_W := hW_open.isClosed_compl
  have hW_u : ∀ {x y : E}, x ∈ W → y ∈ unstableSet F x → y ∈ W := by
    rintro x y ⟨q, hqs, hlt, hxq⟩ hyx
    exact ⟨q, hqs, hlt, mem_unstableSet_trans hxq hyx⟩
  have hK_W_u : ∀ {x y : E},
      x ∈ K_W → y ∈ unstableSet F x → y ∈ K_W := fun hxK hyx hyW ↦
    hxK (hW_u hyW (mem_unstableSet_comm.mp hyx))
  have hΛ_sub_K_W : Λ ⊆ K_W := fun x hxΛ ⟨q, hqs, hlt, hxq⟩ ↦
    hp₁_disj q hqs hlt (hΛ_u x hxΛ (mem_unstableSet_comm.mp hxq))
  have hW_H₂ : ∀ x : E, x ∈ W ↔ H₂ x ∈ W := fun x ↦ by
    constructor
    · rintro ⟨q, hqs, hlt, hxq⟩
      refine ⟨H₂ q, ?_, ?_, (hH₂_u q x).mp hxq⟩
      · have h1 := (hH₂_s p₁ q).mp hqs; rwa [hH₂_p₁] at h1
      · have h1 := (hH₂_lt p₁ q).mp hlt; rwa [hH₂_p₁] at h1
    · rintro ⟨q, hqs, hlt, hxq⟩
      let q' := H₂.symm q
      refine ⟨q', ?_, ?_, (hH₂_u q' x).mpr (by rwa [H₂.apply_symm_apply])⟩
      · exact (hH₂_s p₁ q').mpr (by rwa [hH₂_p₁, H₂.apply_symm_apply])
      · exact (hH₂_lt p₁ q').mpr (by rwa [hH₂_p₁, H₂.apply_symm_apply])
  have hW_zpow : ∀ (m : ℤ) (x : E), x ∈ W ↔ (H₂ ^ m) x ∈ W := by
    have hback : ∀ x : E, x ∈ W ↔ H₂.symm x ∈ W := fun x ↦ by
      have h1 := hW_H₂ (H₂.symm x); simpa only [H₂.apply_symm_apply] using h1.symm
    have hnat : ∀ (n : ℕ) (x : E), x ∈ W ↔ (H₂ ^ (n : ℤ)) x ∈ W := fun n ↦ by
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply]
        exact (ih x).trans (hW_H₂ _)
    have hneg : ∀ (n : ℕ) (x : E), x ∈ W ↔ (H₂ ^ (-(n : ℤ))) x ∈ W := fun n ↦ by
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]
        exact (ih x).trans (hback _)
    intro m x
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n x
    · exact hneg n x
  -- Every `y ∈ C` has an initial positive stable segment `(y, b]` lying entirely in `W`.
  have hpos_seg : ∀ {y : E}, y ∈ C →
      ∃ b ∈ stableSet F y, LeafLt F hpos y b ∧
        ∀ w ∈ stableSet F y,
          LeafLt F hpos y w → (w = b ∨ LeafLt F hpos w b) → w ∈ W := by
    intro y hyC
    have hy_u : y ∈ unstableSet F p₁ := (hC_sub hyC).1
    have htend := tendsto_unstableSet_of_fixedPt hdeck_iso hsem hk₂ g₂ hH₂_p₁ hy_u
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp htend r₀ hr₀
    let y' : E := (H₂ ^ (-(j : ℤ))) y
    have hy'_ball : y' ∈ Metric.ball p₁ r₀ := Metric.mem_ball.mpr (hj j le_rfl)
    have hy'_in : y' ∈ Set.range (hpos p₁) := (hh p₁).2.2.1 hy'_ball
    have hy'_u : y' ∈ unstableSet F p₁ := (hC_sub (hC_neg_iter j hyC)).1
    have hy'_loc : y' ∈ localUnstableSet F ε p₁ := by
      have hpl := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F p₁) ⟨(0, 0), (hh p₁).2.1⟩
      have hmem : y' ∈ unstableSet F p₁ ∩ Set.range (hpos p₁) := ⟨hy'_u, hy'_in⟩
      rw [hpl] at hmem
      exact hmem.1
    obtain ⟨⟨sy', vy'⟩, hvy'_eq⟩ := hy'_in
    have hsy'_eq : sy' = 0 := by
      have hcs : chartCoordS (hpos p₁) (hh p₁).1.1 y' =
          chartCoordS (hpos p₁) (hh p₁).1.1 p₁ :=
        ((mem_localUnstableSet_iff_chartCoordS_eq (hh p₁).1 ⟨(0, 0), (hh p₁).2.1⟩
          ⟨(sy', vy'), hvy'_eq⟩).mp hy'_loc).symm
      have hp₁_cs : chartCoordS (hpos p₁) (hh p₁).1.1 p₁ = 0 := by
        calc chartCoordS (hpos p₁) (hh p₁).1.1 p₁
            = chartCoordS (hpos p₁) (hh p₁).1.1 (hpos p₁ (0, 0)) :=
              congrArg _ (hh p₁).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rw [← hvy'_eq, chartCoordS_apply, hp₁_cs] at hcs
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hcs
    have hy'_eq : hpos p₁ (0, vy') = y' := hsy'_eq ▸ hvy'_eq
    let ps : ℝ → E := fun s ↦ hpos p₁ (realEquivEuclideanOne s, vy')
    have hps_cont : Continuous ps :=
      (hh p₁).1.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const)
    have hps0 : ps 0 = y' := by
      dsimp only [ps]; rw [realEquivEuclideanOne_zero]; exact hy'_eq
    have hps_s : ∀ s : ℝ, ps s ∈ stableSet F y' := fun s ↦ by
      have hloc : ps s ∈ localStableSet F ε y' := by
        rw [mem_localStableSet_iff_chartCoordU_eq (hh p₁).1 ⟨(0, vy'), hy'_eq⟩ ⟨_, rfl⟩,
          chartCoordU_apply]
        calc chartCoordU (hpos p₁) (hh p₁).1.1 y'
            = chartCoordU (hpos p₁) (hh p₁).1.1 (hpos p₁ (0, vy')) := congrArg _ hy'_eq.symm
          _ = vy' := chartCoordU_apply (hh p₁).1.1 0 vy'
      exact localStableSet_subset_stableSet_of_exp hlam hcon_s y' hloc
    have hps_W : ∀ {s : ℝ}, 0 < s → ps s ∈ W := fun {s} hs_pos ↦ by
      let q : E := hpos p₁ (realEquivEuclideanOne s, 0)
      have hqs : q ∈ stableSet F p₁ := by
        have hloc : q ∈ localStableSet F ε p₁ := by
          rw [mem_localStableSet_iff_chartCoordU_eq (hh p₁).1
            ⟨(0, 0), (hh p₁).2.1⟩ ⟨_, rfl⟩, chartCoordU_apply]
          calc chartCoordU (hpos p₁) (hh p₁).1.1 p₁
              = chartCoordU (hpos p₁) (hh p₁).1.1 (hpos p₁ (0, 0)) :=
                congrArg _ (hh p₁).2.1.symm
            _ = 0 := chartCoordU_apply (hh p₁).1.1 0 0
        exact localStableSet_subset_stableSet_of_exp hlam hcon_s p₁ hloc
      have hq_lt : LeafLt F hpos p₁ q := by
        apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ⟨(0, 0), (hh p₁).2.1⟩ ⟨_, rfl⟩
        have hp₁_cs : chartCoordS (hpos p₁) (hh p₁).1.1 p₁ = 0 := by
          calc chartCoordS (hpos p₁) (hh p₁).1.1 p₁
              = chartCoordS (hpos p₁) (hh p₁).1.1 (hpos p₁ (0, 0)) :=
                congrArg _ (hh p₁).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        rw [hp₁_cs, chartCoordS_apply, realEquivEuclideanOne_apply]
        exact hs_pos
      have hpsu : ps s ∈ unstableSet F q := by
        have hloc : ps s ∈ localUnstableSet F ε q := by
          rw [mem_localUnstableSet_iff_chartCoordS_eq (hh p₁).1 ⟨_, rfl⟩ ⟨_, rfl⟩,
            chartCoordS_apply, chartCoordS_apply]
        exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q hloc
      exact ⟨q, hqs, hq_lt, hpsu⟩
    let b' : E := ps 1
    have hb'_lt : LeafLt F hpos y' b' := by
      rw [← hps0]
      apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        ⟨_, rfl⟩ ⟨_, rfl⟩
      rw [chartCoordS_apply, chartCoordS_apply, realEquivEuclideanOne_apply,
        realEquivEuclideanOne_apply]
      exact zero_lt_one
    have hb'_seg : ∀ w' ∈ stableSet F y', LeafLt F hpos y' w' →
        (w' = b' ∨ LeafLt F hpos w' b') → w' ∈ W := by
      intro w' hw'_s hw'_gt hw'_le
      rcases hw'_le with rfl | hw'_lt
      · exact hps_W zero_lt_one
      · obtain ⟨ey', -, hey'_lt⟩ :=
          exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc y'
        have hey'_lt_iff : ∀ (q₁ q₂ : ↥(stableSet F y')),
            LeafLt F hpos q₁.1 q₂.1 ↔ ey'.symm q₁ < ey'.symm q₂ := by
          intro q₁ q₂
          constructor
          · intro hlp
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · have hq : q₁ = q₂ := ey'.symm.injective heq.symm
              exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp (hq ▸ hlp)
            · have hrev : LeafLt F hpos q₂.1 q₁.1 := by
                simpa only [ey'.apply_symm_apply] using hey'_lt hgt
              exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp hrev
          · intro hl
            simpa only [ey'.apply_symm_apply] using hey'_lt hl
        let φ : ℝ → ℝ := fun s ↦ ey'.symm ⟨ps s, hps_s s⟩
        have hφ_cont : Continuous φ := ey'.symm.continuous.comp (hps_cont.subtype_mk hps_s)
        have hmem_Icc : ey'.symm ⟨w', hw'_s⟩ ∈ Set.Icc (φ 0) (φ 1) :=
          ⟨((hey'_lt_iff ⟨ps 0, hps_s 0⟩ ⟨w', hw'_s⟩).mp (by dsimp only; rwa [hps0])).le,
            ((hey'_lt_iff ⟨w', hw'_s⟩ ⟨ps 1, hps_s 1⟩).mp hw'_lt).le⟩
        obtain ⟨s, hsIcc, hφs⟩ :=
          intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmem_Icc
        have hps_eq : ps s = w' := congrArg Subtype.val (ey'.symm.injective hφs)
        have hs_pos : 0 < s := lt_of_le_of_ne hsIcc.1 fun h0 ↦ by
          have hww : LeafLt F hpos w' w' := by
            have hwy : w' = y' := by rw [← hps_eq, ← h0, hps0]
            rw [hwy]; rwa [hwy] at hw'_gt
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hww hww
        exact hps_eq ▸ hps_W hs_pos
    -- Push `b'` forward by `H₂ ^ j`.
    let b : E := (H₂ ^ (j : ℤ)) b'
    have hH₂j_y' : (H₂ ^ (j : ℤ)) y' = y := by
      dsimp only [y']
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    refine ⟨b, ?_, ?_, fun w hw_s hw_gt hw_le ↦ ?_⟩
    · have h1 := (hH₂_s_zpow (j : ℤ) y' b').mp (hps_s 1)
      rwa [hH₂j_y'] at h1
    · have h1 := (hH₂_lt_zpow (j : ℤ) y' b').mp hb'_lt
      rwa [hH₂j_y'] at h1
    · let w' : E := (H₂ ^ (-(j : ℤ))) w
      have hH₂j_w' : (H₂ ^ (j : ℤ)) w' = w := by
        dsimp only [w']
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      have hw'_s : w' ∈ stableSet F y' :=
        (hH₂_s_zpow (j : ℤ) y' w').mpr (by rwa [hH₂j_y', hH₂j_w'])
      have hw'_gt : LeafLt F hpos y' w' :=
        (hH₂_lt_zpow (j : ℤ) y' w').mpr (by rwa [hH₂j_y', hH₂j_w'])
      have hw'_le : w' = b' ∨ LeafLt F hpos w' b' := by
        rcases hw_le with rfl | hlt
        · exact Or.inl ((H₂ ^ (j : ℤ)).injective (by rw [hH₂j_w']))
        · exact Or.inr ((hH₂_lt_zpow (j : ℤ) w' b').mpr (by rwa [hH₂j_w']))
      exact hH₂j_w' ▸ (hW_zpow (j : ℤ) w').mp (hb'_seg w' hw'_s hw'_gt hw'_le)
  -- Define the unique first hit `w_*(y) ∈ W^s_+(y) ∩ K_W` for every `y ∈ C`.
  have hfirst_uniq : ∀ {y w₁ w₂ : E},
      w₁ ∈ stableSet F y → LeafLt F hpos y w₁ → w₁ ∈ K_W →
      (∀ w ∈ stableSet F y, LeafLt F hpos y w → LeafLt F hpos w w₁ → w ∈ W) →
      w₂ ∈ stableSet F y → LeafLt F hpos y w₂ → w₂ ∈ K_W →
      (∀ w ∈ stableSet F y, LeafLt F hpos y w → LeafLt F hpos w w₂ → w ∈ W) →
      w₁ = w₂ := by
    intro y w₁ w₂ hw₁s hw₁gt hw₁K hw₁min hw₂s hw₂gt hw₂K hw₂min
    obtain ⟨ey, -, hey_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
    let t₁ := ey.symm ⟨w₁, hw₁s⟩
    let t₂ := ey.symm ⟨w₂, hw₂s⟩
    have het₁ : (ey t₁ : E) = w₁ :=
      congrArg Subtype.val (ey.apply_symm_apply ⟨w₁, hw₁s⟩)
    have het₂ : (ey t₂ : E) = w₂ :=
      congrArg Subtype.val (ey.apply_symm_apply ⟨w₂, hw₂s⟩)
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have h12 : LeafLt F hpos w₁ w₂ := by simpa only [het₁, het₂] using hey_lt hlt
      exact (hw₁K (hw₂min w₁ hw₁s hw₁gt h12)).elim
    · rw [← het₁, ← het₂, heq]
    · have h21 : LeafLt F hpos w₂ w₁ := by simpa only [het₁, het₂] using hey_lt hgt
      exact (hw₂K (hw₁min w₂ hw₂s hw₂gt h21)).elim
  have hfirst_ex : ∀ y : ↥C,
      ∃ wstar ∈ stableSet F y.1, LeafLt F hpos y.1 wstar ∧ wstar ∈ K_W ∧
        ∀ w ∈ stableSet F y.1, LeafLt F hpos y.1 w → LeafLt F hpos w wstar → w ∈ W := by
    intro ⟨y, hyC⟩
    obtain ⟨b, hb_s, hb_lt, hb_seg⟩ := hpos_seg hyC
    have hy_ne : y ≠ p₁ := (hC_sub hyC).2
    have hy_hitΛ : ∃ d ∈ stableSet F y, LeafLt F hpos y d ∧ d ∈ Λ := by
      by_contra hno; push Not at hno
      exact hy_ne (posRay_disjoint_locus_eq_singleton hP hr₁ hP_lift hP_loc_iso hdeck_iso
        hdeck_sep hsem hlam hε hr₀ hcon_s hcon_u hpos hh hinc Γ hΓ_mem hΓ_idx hΛ_Γ hΛ_u
        hk₁ hp₁Λ hp₁_fix hH₁_Λ hH₁_lt (hC_sub hyC).1 hno)
    obtain ⟨d, hd_s, hd_lt, hdΛ⟩ := hy_hitΛ
    obtain ⟨ey, hey0, hey_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
    have hey_lt_iff : ∀ {s₁ s₂ : ℝ},
        LeafLt F hpos (ey s₁ : E) (ey s₂ : E) ↔ s₁ < s₂ :=
      fun {s₁ s₂} ↦ by
        constructor
        · intro hlp
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · subst heq
            exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp hlp
          · exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp (hey_lt hgt)
        · exact hey_lt
    let tb : ℝ := ey.symm ⟨b, hb_s⟩
    let td : ℝ := ey.symm ⟨d, hd_s⟩
    have htb_eq : (ey tb : E) = b := congrArg Subtype.val (ey.apply_symm_apply ⟨b, hb_s⟩)
    have htd_eq : (ey td : E) = d := congrArg Subtype.val (ey.apply_symm_apply ⟨d, hd_s⟩)
    have htb_pos : 0 < tb := hey_lt_iff.mp (by rwa [hey0, htb_eq])
    have htd_pos : 0 < td := hey_lt_iff.mp (by rwa [hey0, htd_eq])
    let Aset : Set ℝ := {t : ℝ | 0 < t ∧ (ey t : E) ∈ K_W}
    have hA_ne : Aset.Nonempty := ⟨td, htd_pos, htd_eq ▸ hΛ_sub_K_W hdΛ⟩
    have hA_bdd : ∀ t ∈ Aset, tb ≤ t := fun t ⟨ht_pos, htK⟩ ↦ by
      by_contra hlt; push Not at hlt
      have hgt : LeafLt F hpos y (ey t : E) := by simpa only [hey0] using hey_lt ht_pos
      have hlt' : LeafLt F hpos (ey t : E) b := by simpa only [htb_eq] using hey_lt hlt
      exact htK (hb_seg (ey t : E) (ey t).2 hgt (Or.inr hlt'))
    let tstar : ℝ := sInf Aset
    have htstar_ge : tb ≤ tstar := le_csInf hA_ne hA_bdd
    have htstar_pos : 0 < tstar := lt_of_lt_of_le htb_pos htstar_ge
    have htstar_K : (ey tstar : E) ∈ K_W := by
      have hcl : tstar ∈ closure Aset := csInf_mem_closure hA_ne ⟨tb, hA_bdd⟩
      have hcont : Continuous (fun t : ℝ ↦ (ey t : E)) :=
        continuous_subtype_val.comp ey.continuous
      have h1 : (ey tstar : E) ∈ closure ((fun t : ℝ ↦ (ey t : E)) '' Aset) :=
        image_closure_subset_closure_image hcont ⟨tstar, hcl, rfl⟩
      have hsub : (fun t : ℝ ↦ (ey t : E)) '' Aset ⊆ K_W := by
        rintro _ ⟨t, ⟨-, htK⟩, rfl⟩; exact htK
      exact hK_W_cl.closure_eq ▸ closure_mono hsub h1
    refine ⟨(ey tstar : E), (ey tstar).2, by simpa only [hey0] using hey_lt htstar_pos,
      htstar_K, fun w hw_s hw_gt hw_lt ↦ ?_⟩
    let tw : ℝ := ey.symm ⟨w, hw_s⟩
    have htw_eq : (ey tw : E) = w := congrArg Subtype.val (ey.apply_symm_apply ⟨w, hw_s⟩)
    have htw_pos : 0 < tw := hey_lt_iff.mp (by rwa [hey0, htw_eq])
    have htw_lt : tw < tstar := hey_lt_iff.mp (by rwa [htw_eq])
    by_contra hw_notW
    exact not_lt_of_ge (csInf_le ⟨tb, hA_bdd⟩ ⟨htw_pos, htw_eq ▸ hw_notW⟩) htw_lt
  choose wstar hwstar_s hwstar_lt hwstar_K hwstar_min using hfirst_ex
  -- Local constancy of `y ↦ W^u(w_*(y))` on `C` via `exists_stableSegment_tube`.
  have hloc_const : ∀ y₁ : ↥C, ∃ U : Set E, IsOpen U ∧ y₁.1 ∈ U ∧
      ∀ y : ↥C, y.1 ∈ U → wstar y ∈ unstableSet F (wstar y₁) := by
    intro y₁
    obtain ⟨δ, hδ_pos, Φ, -, hΦ00, hΦ01, hΦy0, hΦ_u, hΦ_s, hΦ_lt, hΦ_surj⟩ :=
      exists_stableSegment_tube hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (hwstar_s y₁) (hwstar_lt y₁)
    let U : Set E := hpos y₁.1 '' (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ)
    refine ⟨U, (hh y₁.1).1.1.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball),
      ⟨(0, 0), ⟨Set.mem_univ _, Metric.mem_ball_self hδ_pos⟩, (hh y₁.1).2.1⟩,
      fun y hyU ↦ ?_⟩
    obtain ⟨⟨sy, vy⟩, ⟨-, hvy_ball⟩, hvy_eq⟩ := hyU
    have hy_u : y.1 ∈ unstableSet F y₁.1 :=
      mem_unstableSet_trans (mem_unstableSet_comm.mp (hC_sub y₁.2).1) (hC_sub y.2).1
    have hy_loc : y.1 ∈ localUnstableSet F ε y₁.1 := by
      have hpl := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F y₁.1) ⟨(0, 0), (hh y₁.1).2.1⟩
      have hmem : y.1 ∈ unstableSet F y₁.1 ∩ Set.range (hpos y₁.1) :=
        ⟨hy_u, ⟨(sy, vy), hvy_eq⟩⟩
      rw [hpl] at hmem
      exact hmem.1
    have hsy0 : sy = 0 := by
      have hcs : chartCoordS (hpos y₁.1) (hh y₁.1).1.1 y.1 =
          chartCoordS (hpos y₁.1) (hh y₁.1).1.1 y₁.1 :=
        ((mem_localUnstableSet_iff_chartCoordS_eq (hh y₁.1).1 ⟨(0, 0), (hh y₁.1).2.1⟩
          ⟨(sy, vy), hvy_eq⟩).mp hy_loc).symm
      have hy₁_cs : chartCoordS (hpos y₁.1) (hh y₁.1).1.1 y₁.1 = 0 := by
        calc chartCoordS (hpos y₁.1) (hh y₁.1).1.1 y₁.1
            = chartCoordS (hpos y₁.1) (hh y₁.1).1.1 (hpos y₁.1 (0, 0)) :=
              congrArg _ (hh y₁.1).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rw [← hvy_eq, chartCoordS_apply, hy₁_cs] at hcs
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hcs
    have hΦvy0 : Φ vy 0 = y.1 := by rw [hΦy0 vy hvy_ball, ← hsy0, hvy_eq]
    have hΦvy1_s : Φ vy 1 ∈ stableSet F y.1 := by
      rw [← hΦvy0]; exact hΦ_s vy hvy_ball 1 ⟨zero_le_one, le_rfl⟩
    have hΦvy1_lt : LeafLt F hpos y.1 (Φ vy 1) := by
      rw [← hΦvy0]
      exact hΦ_lt vy hvy_ball 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_lt_one
    have hΦvy1_u : Φ vy 1 ∈ unstableSet F (wstar y₁) := by
      rw [← hΦ01]; exact hΦ_u vy hvy_ball 1 ⟨zero_le_one, le_rfl⟩
    have hΦvy1_K : Φ vy 1 ∈ K_W := hK_W_u (hwstar_K y₁) hΦvy1_u
    have hΦvy1_min : ∀ w ∈ stableSet F y.1,
        LeafLt F hpos y.1 w → LeafLt F hpos w (Φ vy 1) → w ∈ W := by
      intro w hw_s hw_gt hw_lt
      obtain ⟨t, htIcc, hΦvt⟩ := hΦ_surj vy hvy_ball w (hΦvy0.symm ▸ hw_s)
        (Or.inr (hΦvy0.symm ▸ hw_gt)) (Or.inr hw_lt)
      have ht_pos : 0 < t := lt_of_le_of_ne htIcc.1 fun h0 ↦ by
        have hwy : w = y.1 := by rw [← hΦvt, ← h0, hΦvy0]
        have hww : LeafLt F hpos w w := by rw [hwy]; rwa [hwy] at hw_gt
        exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hww hww
      have ht_lt1 : t < 1 := lt_of_le_of_ne htIcc.2 fun h1 ↦ by
        have hweq : w = Φ vy 1 := by rw [← hΦvt, h1]
        have hww : LeafLt F hpos w w := by rw [hweq]; rwa [hweq] at hw_lt
        exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hww hww
      have h0t_s : Φ 0 t ∈ stableSet F y₁.1 := by
        rw [← hΦ00]; exact hΦ_s 0 (Metric.mem_ball_self hδ_pos) t htIcc
      have h0t_gt : LeafLt F hpos y₁.1 (Φ 0 t) := by
        rw [← hΦ00]
        exact hΦ_lt 0 (Metric.mem_ball_self hδ_pos) 0 ⟨le_rfl, zero_le_one⟩ t htIcc ht_pos
      have h0t_lt : LeafLt F hpos (Φ 0 t) (wstar y₁) := by
        rw [← hΦ01]
        exact hΦ_lt 0 (Metric.mem_ball_self hδ_pos) t htIcc 1 ⟨zero_le_one, le_rfl⟩ ht_lt1
      exact hW_u (hwstar_min y₁ (Φ 0 t) h0t_s h0t_gt h0t_lt)
        (hΦvt ▸ hΦ_u vy hvy_ball t htIcc)
    have hweq : wstar y = Φ vy 1 :=
      hfirst_uniq (hwstar_s y) (hwstar_lt y) (hwstar_K y) (hwstar_min y)
        hΦvy1_s hΦvy1_lt hΦvy1_K hΦvy1_min
    exact hweq ▸ hΦvy1_u
  choose Uloc hUloc_open hUloc_mem hUloc_eq using hloc_const
  obtain ⟨y₀, hy₀C⟩ := hC_ne
  let w₀ : E := wstar ⟨y₀, hy₀C⟩
  have hwstar_all : ∀ y : ↥C, wstar y ∈ unstableSet F w₀ := by
    let U₁ : Set E := ⋃ (y₁ : ↥C) (_ : wstar y₁ ∈ unstableSet F w₀), Uloc y₁
    let U₂ : Set E := ⋃ (y₁ : ↥C) (_ : wstar y₁ ∉ unstableSet F w₀), Uloc y₁
    have hU₁_open : IsOpen U₁ :=
      isOpen_iUnion fun y₁ ↦ isOpen_iUnion fun _ ↦ hUloc_open y₁
    have hU₂_open : IsOpen U₂ :=
      isOpen_iUnion fun y₁ ↦ isOpen_iUnion fun _ ↦ hUloc_open y₁
    have hC_cov : C ⊆ U₁ ∪ U₂ := fun y hyC ↦ by
      by_cases hm : wstar ⟨y, hyC⟩ ∈ unstableSet F w₀
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨y, hyC⟩, hm, hUloc_mem ⟨y, hyC⟩⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨y, hyC⟩, hm, hUloc_mem ⟨y, hyC⟩⟩)
    have hne₁ : (C ∩ U₁).Nonempty :=
      ⟨y₀, hy₀C, Set.mem_iUnion₂.mpr ⟨⟨y₀, hy₀C⟩, mem_unstableSet_self F w₀,
        hUloc_mem ⟨y₀, hy₀C⟩⟩⟩
    intro y
    by_contra hnot
    have hne₂ : (C ∩ U₂).Nonempty :=
      ⟨y.1, y.2, Set.mem_iUnion₂.mpr ⟨y, hnot, hUloc_mem y⟩⟩
    obtain ⟨z, hzC, hzU₁, hzU₂⟩ :=
      hC_conn.2 U₁ U₂ hU₁_open hU₂_open hC_cov hne₁ hne₂
    simp only [U₁, U₂, Set.mem_iUnion] at hzU₁ hzU₂
    obtain ⟨y₁, hy₁_in, hzU₁'⟩ := hzU₁
    obtain ⟨y₂, hy₂_out, hzU₂'⟩ := hzU₂
    have hz1 : wstar ⟨z, hzC⟩ ∈ unstableSet F w₀ :=
      mem_unstableSet_trans hy₁_in (hUloc_eq y₁ ⟨z, hzC⟩ hzU₁')
    have hz2 : wstar y₂ ∈ unstableSet F (wstar ⟨z, hzC⟩) :=
      mem_unstableSet_comm.mp (hUloc_eq y₂ ⟨z, hzC⟩ hzU₂')
    exact hy₂_out (mem_unstableSet_trans hz1 hz2)
  -- `H₂` commutes with `wstar`, maps `w₀` into `W^u(w₀)`, and fixes some `p₃ ∈ W^u(w₀)`.
  have hH₂_wstar : ∀ y : ↥C,
      H₂ (wstar y) = wstar ⟨H₂ y.1, hC_H₂ y.2⟩ := fun y ↦ by
    refine hfirst_uniq ((hH₂_s y.1 (wstar y)).mp (hwstar_s y))
      ((hH₂_lt y.1 (wstar y)).mp (hwstar_lt y))
      (fun hW ↦ hwstar_K y ((hW_H₂ (wstar y)).mpr hW))
      (fun w hws hgt hlt ↦ ?_)
      (hwstar_s ⟨H₂ y.1, hC_H₂ y.2⟩) (hwstar_lt ⟨H₂ y.1, hC_H₂ y.2⟩)
      (hwstar_K ⟨H₂ y.1, hC_H₂ y.2⟩) (hwstar_min ⟨H₂ y.1, hC_H₂ y.2⟩)
    let w' := H₂.symm w
    have hw's : w' ∈ stableSet F y.1 := (hH₂_s y.1 w').mpr (by rwa [H₂.apply_symm_apply])
    have hw'gt : LeafLt F hpos y.1 w' := (hH₂_lt y.1 w').mpr (by rwa [H₂.apply_symm_apply])
    have hw'lt : LeafLt F hpos w' (wstar y) :=
      (hH₂_lt w' (wstar y)).mpr (by rwa [H₂.apply_symm_apply])
    have hw'W : w' ∈ W := hwstar_min y w' hw's hw'gt hw'lt
    have h1 := (hW_H₂ w').mp hw'W
    rwa [H₂.apply_symm_apply] at h1
  have hH₂_w₀_u : g₂ • (F ^ (k₂ : ℤ)) w₀ ∈ unstableSet F w₀ := by
    change H₂ w₀ ∈ unstableSet F w₀
    dsimp only [w₀]
    rw [hH₂_wstar ⟨y₀, hy₀C⟩]
    exact hwstar_all ⟨H₂ y₀, hC_H₂ hy₀C⟩
  obtain ⟨p₃, hp₃_u, hp₃_fix⟩ := exists_fixedPt_in_unstableSet_of_map_mem hdeck_iso hsem
    hlam hε hr₀ hcon_s hcon_u hpos hh hinc hk₂ g₂ hH₂_w₀_u
  have hH₂_p₃ : H₂ p₃ = p₃ := hp₃_fix
  have hH₂_neg_w₀ : ∀ j : ℕ, (H₂ ^ (-(j : ℤ))) w₀ =
      wstar ⟨(H₂ ^ (-(j : ℤ))) y₀, hC_neg_iter j hy₀C⟩ := fun j ↦ by
    induction j with
    | zero => simp [w₀]
    | succ j ih =>
      have hstep : (H₂ ^ (-((j + 1 : ℕ) : ℤ))) w₀ =
          H₂.symm ((H₂ ^ (-(j : ℤ))) w₀) := by
        rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]; rfl
      have hstep_y : (H₂ ^ (-((j + 1 : ℕ) : ℤ))) y₀ =
          H₂.symm ((H₂ ^ (-(j : ℤ))) y₀) := by
        rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]; rfl
      apply H₂.injective
      rw [hstep, H₂.apply_symm_apply, ih, hH₂_wstar]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [hstep_y, H₂.apply_symm_apply]
  -- Pull `w₀` back near `p₃`, project a point `q ∈ W` onto `W^s_-(p₃)`, and derive a
  -- contradiction from forward `H₂^N`-contraction along `W^s(p₃)` and `W^s(p₁)`.
  have htend_p₃ := tendsto_unstableSet_of_fixedPt hdeck_iso hsem hk₂ g₂ hH₂_p₃
    (mem_unstableSet_comm.mp hp₃_u)
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp htend_p₃ r₀ hr₀
  let yj : ↥C := ⟨(H₂ ^ (-(j : ℤ))) y₀, hC_neg_iter j hy₀C⟩
  let wj : E := wstar yj
  have hwj_eq : wj = (H₂ ^ (-(j : ℤ))) w₀ := (hH₂_neg_w₀ j).symm
  have hwj_in : wj ∈ Set.range (hpos p₃) :=
    (hh p₃).2.2.1 (Metric.mem_ball.mpr (hwj_eq ▸ hj j le_rfl))
  have hwj_u : wj ∈ unstableSet F p₃ := by
    rw [hwj_eq]
    have h1 := (hH₂_u_zpow (-(j : ℤ)) p₃ w₀).mp (mem_unstableSet_comm.mp hp₃_u)
    have hp₃_neg : ∀ n : ℕ, (H₂ ^ (-(n : ℤ))) p₃ = p₃ := by
      have hH₂_symm_p₃ : H₂.symm p₃ = p₃ := by
        apply H₂.injective; rw [H₂.apply_symm_apply, hH₂_p₃]
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [show -((m + 1 : ℕ) : ℤ) = -1 + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]
        change H₂.symm ((H₂ ^ (-(m : ℤ))) p₃) = p₃
        rw [ih, hH₂_symm_p₃]
    rwa [hp₃_neg j] at h1
  -- Find `q ∈ (yj, wj) ∩ range (hpos p₃)` (hence `q ∈ W`).
  obtain ⟨eyj, heyj0, heyj_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc yj.1
  let twj : ℝ := eyj.symm ⟨wj, hwstar_s yj⟩
  have htwj_eq : (eyj twj : E) = wj :=
    congrArg Subtype.val (eyj.apply_symm_apply ⟨wj, hwstar_s yj⟩)
  have htwj_pos : 0 < twj := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · have hwy : wj = yj.1 := by rw [← htwj_eq, h0, heyj0]
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc (hwstar_lt yj)
        (hwy ▸ hwstar_lt yj)
    · have hrev : LeafLt F hpos wj yj.1 := by simpa only [htwj_eq, heyj0] using heyj_lt hneg
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc (hwstar_lt yj) hrev
  have hcont_eyj : Continuous (fun t : ℝ ↦ (eyj t : E)) :=
    continuous_subtype_val.comp eyj.continuous
  have hnhds_wj : {t : ℝ | (eyj t : E) ∈ Set.range (hpos p₃)} ∈ nhds twj :=
    hcont_eyj.continuousAt.preimage_mem_nhds
      ((hh p₃).1.1.isOpen_range.mem_nhds (htwj_eq.symm ▸ hwj_in))
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hnhds_wj
  let tq : ℝ := max (twj / 2) (twj - η / 2)
  have htq_pos : 0 < tq := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htq_lt : tq < twj := max_lt (by linarith) (by linarith)
  let q : E := (eyj tq : E)
  have hq_in : q ∈ Set.range (hpos p₃) := by
    have hdist : dist tq twj < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htq_lt)]
      have hle : twj - η / 2 ≤ tq := le_max_right _ _
      linarith
    exact hη (Metric.mem_ball.mpr hdist)
  have hq_gt : LeafLt F hpos yj.1 q := by simpa only [heyj0] using heyj_lt htq_pos
  have hq_lt : LeafLt F hpos q wj := by simpa only [htwj_eq] using heyj_lt htq_lt
  have hq_W : q ∈ W := hwstar_min yj q (eyj tq).2 hq_gt hq_lt
  -- Project `q` in `hpos p₃` onto `v ∈ W^s(p₃) ∩ W` with `LeafLt v p₃`.
  let sq : ℝ := chartCoordS (hpos p₃) (hh p₃).1.1 q
  let v : E := hpos p₃ (realEquivEuclideanOne sq, 0)
  have hv_s : v ∈ stableSet F p₃ := by
    have hloc : v ∈ localStableSet F ε p₃ := by
      rw [mem_localStableSet_iff_chartCoordU_eq (hh p₃).1
        ⟨(0, 0), (hh p₃).2.1⟩ ⟨_, rfl⟩, chartCoordU_apply]
      calc chartCoordU (hpos p₃) (hh p₃).1.1 p₃
          = chartCoordU (hpos p₃) (hh p₃).1.1 (hpos p₃ (0, 0)) :=
            congrArg _ (hh p₃).2.1.symm
        _ = 0 := chartCoordU_apply (hh p₃).1.1 0 0
    exact localStableSet_subset_stableSet_of_exp hlam hcon_s p₃ hloc
  have hv_u : v ∈ unstableSet F q := by
    have hloc : v ∈ localUnstableSet F ε q := by
      rw [mem_localUnstableSet_iff_chartCoordS_eq (hh p₃).1 hq_in ⟨_, rfl⟩,
        chartCoordS_apply, realEquivEuclideanOne_apply]
    exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q hloc
  have hv_W : v ∈ W := hW_u hq_W hv_u
  have hsq_neg : sq < 0 := by
    have hp₃_cs : chartCoordS (hpos p₃) (hh p₃).1.1 p₃ = 0 := by
      calc chartCoordS (hpos p₃) (hh p₃).1.1 p₃
          = chartCoordS (hpos p₃) (hh p₃).1.1 (hpos p₃ (0, 0)) :=
            congrArg _ (hh p₃).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hpos_sq
    · have hq_loc : q ∈ localUnstableSet F ε p₃ := by
        rw [mem_localUnstableSet_iff_chartCoordS_eq (hh p₃).1 ⟨(0, 0), (hh p₃).2.1⟩ hq_in,
          hp₃_cs]
        exact h0
      have hq_u : q ∈ unstableSet F wj :=
        mem_unstableSet_trans (mem_unstableSet_comm.mp hwj_u)
          (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u p₃ hq_loc)
      have hww : LeafLt F hpos wj wj :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_comm.mp hq_u) (mem_unstableSet_self F wj) hq_lt
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hww hww
    · have hp₃_lt_q : LeafLt F hpos p₃ q :=
        leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ⟨(0, 0), (hh p₃).2.1⟩ hq_in (by rwa [hp₃_cs])
      have hwj_lt_q : LeafLt F hpos wj q :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hwj_u (mem_unstableSet_self F q) hp₃_lt_q
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hq_lt hwj_lt_q
  have hv_lt_p₃ : LeafLt F hpos v p₃ := by
    have hp₃_cs : chartCoordS (hpos p₃) (hh p₃).1.1 p₃ = 0 := by
      calc chartCoordS (hpos p₃) (hh p₃).1.1 p₃
          = chartCoordS (hpos p₃) (hh p₃).1.1 (hpos p₃ (0, 0)) :=
            congrArg _ (hh p₃).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      ⟨_, rfl⟩ ⟨(0, 0), (hh p₃).2.1⟩
    rw [chartCoordS_apply, realEquivEuclideanOne_apply, hp₃_cs]
    exact hsq_neg
  -- Unpack `v ∈ W`: `∃ x₁ ∈ W^s_+(p₁)` with `v ∈ W^u(x₁)`.
  obtain ⟨x₁, hx₁_s, hx₁_lt, hv_u_x₁⟩ := hv_W
  -- Helper: on a single stable leaf `W^s(a)`, membership in `H_+(a)` (resp. `H_-(a)`) implies
  -- `LeafLt a z` (resp. `LeafLt z a`).
  have hpos_of_stable : ∀ {a z : E}, z ∈ stableSet F a →
      z ∈ unstableHalfPos F hpos a → LeafLt F hpos a z := by
    intro a z hzs hzpos
    have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
    obtain ⟨ea, hea0, hea_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
    let tz := ea.symm ⟨z, hzs⟩
    have htz_eq : (ea tz : E) = z := congrArg Subtype.val (ea.apply_symm_apply ⟨z, hzs⟩)
    have htz_pos : 0 < tz := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · have hza : z = a := by rw [← htz_eq, h0, hea0]
        have hnotu : z ∈ (unstableSet F a)ᶜ := hsp.2.2.2.2.2.1 ▸ Or.inr hzpos
        exact hnotu (hza ▸ mem_unstableSet_self F a)
      · have hza : LeafLt F hpos z a := by simpa only [htz_eq, hea0] using hea_lt hneg
        exact Set.disjoint_left.mp hsp.2.2.2.2.1 hza.2 hzpos
    simpa only [htz_eq, hea0] using hea_lt htz_pos
  have hneg_of_stable : ∀ {a z : E}, z ∈ stableSet F a →
      z ∈ unstableHalfNeg F hpos a → LeafLt F hpos z a := by
    intro a z hzs hzneg
    have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
    obtain ⟨ea, hea0, hea_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
    let tz := ea.symm ⟨z, hzs⟩
    have htz_eq : (ea tz : E) = z := congrArg Subtype.val (ea.apply_symm_apply ⟨z, hzs⟩)
    have htz_neg : tz < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos_tz
      · have hza : z = a := by rw [← htz_eq, ← h0, hea0]
        have hnotu : z ∈ (unstableSet F a)ᶜ := hsp.2.2.2.2.2.1 ▸ Or.inl hzneg
        exact hnotu (hza ▸ mem_unstableSet_self F a)
      · have haz : LeafLt F hpos a z := by simpa only [htz_eq, hea0] using hea_lt hpos_tz
        exact Set.disjoint_left.mp hsp.2.2.2.2.1 hzneg haz.1
    simpa only [htz_eq, hea0] using hea_lt htz_neg
  -- Forward iterates `H₂^N v → p₃ ∈ H_+(v)` and `H₂^N x₁ → p₁ ∈ H_-(x₁)` yield a contradiction.
  have htend_v := tendsto_stableSet_of_fixedPt hdeck_iso hsem hk₂ g₂ hH₂_p₃ hv_s
  have htend_x₁ := tendsto_stableSet_of_fixedPt hdeck_iso hsem hk₂ g₂ hH₂_p₁ hx₁_s
  have hev_v : ∀ᶠ N : ℕ in atTop, (H₂ ^ (N : ℤ)) v ∈ unstableHalfPos F hpos v :=
    htend_v.eventually
      ((unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc v).2.1.mem_nhds
        hv_lt_p₃.1)
  have hev_x₁ : ∀ᶠ N : ℕ in atTop,
      (H₂ ^ (N : ℤ)) x₁ ∈ unstableHalfNeg F hpos x₁ :=
    htend_x₁.eventually
      ((unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc x₁).1.mem_nhds
        hx₁_lt.2)
  obtain ⟨N, hNv, hNx₁⟩ := (hev_v.and hev_x₁).exists
  have hH₂N_fix : ∀ {p : E}, H₂ p = p → (H₂ ^ (N : ℤ)) p = p := by
    intro p hp
    clear hNv hNx₁
    induction N with
    | zero => simp
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply, ih, hp]
  have hNv_s : (H₂ ^ (N : ℤ)) v ∈ stableSet F v := by
    have h1 := (hH₂_s_zpow (N : ℤ) p₃ v).mp hv_s
    rw [hH₂N_fix hH₂_p₃] at h1
    exact mem_stableSet_trans (mem_stableSet_comm.mp hv_s) h1
  have hNx₁_s : (H₂ ^ (N : ℤ)) x₁ ∈ stableSet F x₁ := by
    have h1 := (hH₂_s_zpow (N : ℤ) p₁ x₁).mp hx₁_s
    rw [hH₂N_fix hH₂_p₁] at h1
    exact mem_stableSet_trans (mem_stableSet_comm.mp hx₁_s) h1
  have hlt_v : LeafLt F hpos v ((H₂ ^ (N : ℤ)) v) := hpos_of_stable hNv_s hNv
  have hlt_x₁_rev : LeafLt F hpos ((H₂ ^ (N : ℤ)) x₁) x₁ := hneg_of_stable hNx₁_s hNx₁
  have hNu : (H₂ ^ (N : ℤ)) v ∈ unstableSet F ((H₂ ^ (N : ℤ)) x₁) :=
    (hH₂_u_zpow (N : ℤ) x₁ v).mp hv_u_x₁
  have hlt_x₁ : LeafLt F hpos x₁ ((H₂ ^ (N : ℤ)) x₁) :=
    leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      (mem_unstableSet_comm.mp hv_u_x₁) (mem_unstableSet_comm.mp hNu) hlt_v
  exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlt_x₁ hlt_x₁_rev

end NoFixedPtPosRayDisjoint

section DenseUnstableOrbit

variable {E M : Type*} [MetricSpace E] [CompleteSpace E] [SimplyConnectedSpace E]
variable [LocallyPathConnectedSpace E] [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
variable {P : E → M} {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ r₁ : ℝ}

/-- **Link A (Density of Deck Orbits of Unstable Leaves)**: on the universal cover `E` of a
compact connected manifold `M` with a codimension-one (`1 ≤ u`) topological Anosov homeomorphism
`f` and orientation-preserving deck subgroup `Γ ≤ deck P`, the `Γ`-orbit of every unstable leaf
`W^u(F, z₀)` is dense in `E`. -/
theorem dense_deck_orbit_unstableSet
    (hu : 1 ≤ u) (hP : IsCoveringMap P) (hr₁ : 0 < r₁)
    (hP_lip : ∀ a b : E, dist (P a) (P b) ≤ dist a b)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
    (hsem : ∀ x : E, P (F x) = f (P x))
    (hexp : IsTwoSidedExpansive f) (hshad : HasTwoSidedShadowing f)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (Γ : Subgroup (deck P))
    (hΓ_mem : ∀ g : deck P,
      g ∈ Γ ↔ ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b))
    (hΓ_idx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ)
    (hΓ_norm : ∀ g ∈ Γ, ∀ m : ℤ,
      ∃ h ∈ Γ, ∀ x : E, (F ^ m) (g • x) = h • (F ^ m) x)
    (z₀ : E) :
    Dense (⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F z₀) := by
  rw [dense_iff_closure_eq]
  by_contra hnd
  obtain ⟨Λ, m, hm, hΛ_cl, hΛ_ne, hΛ_prop, hΛ_Γ, hΛ_u, hΛ_Fm, hΛ_Fnegm, hFm_lt⟩ :=
    exists_proper_invariant_unstableSaturated_of_not_dense hP hr₁ hP_lip hP_lift hP_loc_iso
      hdeck_iso hsem hexp hshad hlam hε hr₀ hcon_s hcon_u hpos hh hinc Γ hΓ_idx hΓ_norm
      z₀ hnd
  obtain ⟨a₀, b₀, ha₀Λ, hb₀_s, hgap_disj⟩ :=
    exists_boundary_stable_gap hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      hΛ_cl hΛ_ne hΛ_prop hΛ_u
  rcases hgap_disj with ⟨hab₀, hgap⟩ | ⟨hba₀, hgap⟩
  · obtain ⟨p₁, k₁, hk₁, g₁, hg₁Γ, hp₁Λ, hp₁_fix, hH₁_Λ, hH₁_lt,
        hp₁_disj⟩ :=
      exists_fixedPt_posRay_disjoint_of_boundary_gap hP hr₁ hP_lift hP_loc_iso hdeck_iso hsem
        hlam hε hr₀ hcon_s hcon_u hpos hh hinc Γ hΓ_mem hΓ_idx hΓ_norm hm hΛ_cl hΛ_Γ hΛ_u
        hΛ_Fm hΛ_Fnegm hFm_lt ha₀Λ hb₀_s hab₀ hgap
    exact not_exists_fixedPt_posRay_disjoint hu hP hr₁ hP_lift hP_loc_iso hdeck_iso hdeck_sep
      hsem hlam hε hr₀ hcon_s hcon_u hpos hh hinc Γ hΓ_mem hΓ_idx hΓ_norm hΛ_Γ hΛ_u
      hk₁ hg₁Γ hp₁Λ hp₁_fix hH₁_Λ hH₁_lt hp₁_disj
  · -- Flip stable orientation so the negative stable gap becomes a positive stable gap.
    let hpos' := flipPosCharts hpos
    obtain ⟨hh', hinc'⟩ := flipPosCharts_spec hpos hh hinc
    have hflip : ∀ a b : E, LeafLt F hpos' a b ↔ LeafLt F hpos b a :=
      leafLt_flipPosCharts_iff hlam hε hr₀ hcon_s hcon_u hpos hh hinc
    have hΓ_mem' : ∀ g : deck P, g ∈ Γ ↔
        ∀ a b : E, LeafLt F hpos' a b ↔ LeafLt F hpos' (g • a) (g • b) := fun g ↦ by
      rw [hΓ_mem g]
      constructor
      · intro h a b; rw [hflip, hflip]; exact h b a
      · intro h a b; have h1 := h b a; rwa [hflip, hflip] at h1
    have hFm_lt' : ∀ a b : E, LeafLt F hpos' a b ↔
        LeafLt F hpos' ((F ^ (m : ℤ)) a) ((F ^ (m : ℤ)) b) := fun a b ↦ by
      rw [hflip, hflip]; exact hFm_lt b a
    have hab₀' : LeafLt F hpos' a₀ b₀ := (hflip a₀ b₀).mpr hba₀
    have hgap' : ∀ w ∈ stableSet F a₀,
        LeafLt F hpos' a₀ w → LeafLt F hpos' w b₀ → w ∉ Λ :=
      fun w hw h1 h2 ↦ hgap w hw ((hflip w b₀).mp h2) ((hflip a₀ w).mp h1)
    obtain ⟨p₁, k₁, hk₁, g₁, hg₁Γ, hp₁Λ, hp₁_fix, hH₁_Λ, hH₁_lt,
        hp₁_disj⟩ :=
      exists_fixedPt_posRay_disjoint_of_boundary_gap hP hr₁ hP_lift hP_loc_iso hdeck_iso hsem
        hlam hε hr₀ hcon_s hcon_u hpos' hh' hinc' Γ hΓ_mem' hΓ_idx hΓ_norm hm hΛ_cl hΛ_Γ
        hΛ_u hΛ_Fm hΛ_Fnegm hFm_lt' ha₀Λ hb₀_s hab₀' hgap'
    exact not_exists_fixedPt_posRay_disjoint hu hP hr₁ hP_lift hP_loc_iso hdeck_iso hdeck_sep
      hsem hlam hε hr₀ hcon_s hcon_u hpos' hh' hinc' Γ hΓ_mem' hΓ_idx hΓ_norm hΛ_Γ hΛ_u
      hk₁ hg₁Γ hp₁Λ hp₁_fix hH₁_Λ hH₁_lt hp₁_disj

end DenseUnstableOrbit

end

end Dynamics
