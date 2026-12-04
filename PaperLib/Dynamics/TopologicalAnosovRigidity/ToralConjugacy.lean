module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralLeaves

/-!
# Injectivity of the Franks Semiconjugacy and Toral Topological Anosov Classification

This module completes the proof of the Franks–Manning–Hiraide classification theorem for toral
topological Anosov homeomorphisms:

1. Using periodic shadowing and injectivity on periodic points, any two points in the same fiber
   of the semiconjugacy `h_g` approach each other arbitrarily closely along both positive and
   negative iterates of `g`.
2. Splicing two orbits through the fixed point `p₀` with dense stable and unstable manifolds
   `W^s(g, p₀)` and `W^u(g, p₀)` proves `Function.Injective h_g`.
3. Descending via uniqueness of bounded-displacement semiconjugacies from the finite-cover
   iterate `g = fHat ^ (2 * k₀)` to `fHat` and then to `f` yields a topological conjugacy
   `e : 𝕋^n ≃ₜ 𝕋^n` between `f` and `F_A`.
4. Transferring along any homeomorphism `M ≃ₜ 𝕋^n` establishes
   `Dynamics.franks_manning_hiraide_toral_anosov_proof`.

## Main declarations

- `Dynamics.exists_pos_zpow_dist_lt_of_semiconj_eq`: forward fiber-closeness via periodic
  shadowing.
- `Dynamics.injective_of_semiconj_dense_leaves`: injectivity of a semiconjugacy with periodic
  injectivity and dense stable/unstable manifolds at a fixed point.
- `Dynamics.isConjugateToLinearAnosov_of_isTopologicalAnosov_torus`: classification on
  `EuclideanTorus n` (`1 ≤ n`).
- `Dynamics.franks_manning_hiraide_toral_anosov_proof`: full Franks–Manning–Hiraide theorem on
  compact metric spaces homeomorphic to `EuclideanTorus n` (`1 ≤ n`).
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

section ToralConjugacyProof

variable {n : ℕ}

/-- **Forward fiber closeness**: if `h` continuously semiconjugates a topological Anosov
homeomorphism `g` on a compact metric space to an expansive homeomorphism `F`, and `h` is
injective on `Fix(g^r)` for every `r ≥ 1`, then any two points `x, y` with `h x = h y` come
arbitrarily close under some positive iterate `g ^ N`. -/
theorem exists_pos_zpow_dist_lt_of_semiconj_eq {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {g : X ≃ₜ X} {F : Y ≃ₜ Y} {h : X → Y}
    (hg_TA : IsTopologicalAnosov g) (hF_exp : IsTwoSidedExpansive F)
    (hh_cont : Continuous h) (hsem : Function.Semiconj h g F)
    (hinj : ∀ r : ℕ, 1 ≤ r → Set.InjOn h (Function.fixedPoints ⇑(g ^ r)))
    {x y : X} (hxy : h x = h y) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ dist ((g ^ (N : ℤ)) x) ((g ^ (N : ℤ)) y) < η := by
  obtain ⟨c_g, hc_g_pos, hc_g⟩ := hg_TA.1
  obtain ⟨c_F, hc_F_pos, hc_F⟩ := hF_exp
  have hh_unif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh_cont
  obtain ⟨ε_u, hε_u_pos, hε_u⟩ :=
    Metric.uniformContinuous_iff.mp hh_unif (c_F / 2) (half_pos hc_F_pos)
  let ε : ℝ := min (η / 2) (min (c_g / 2) ε_u)
  have hε_pos : 0 < ε := lt_min (half_pos hη) (lt_min (half_pos hc_g_pos) hε_u_pos)
  have h2ε_cg : 2 * ε ≤ c_g := by
    have : ε ≤ c_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_eu : ε ≤ ε_u := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    exists_fixedPoint_shadowing_periodic ⟨hc_g_pos, hc_g⟩ hg_TA.2 hε_pos h2ε_cg
  have hsem_zpow : ∀ (t : ℤ) (z : X), h ((g ^ t) z) = (F ^ t) (h z) := fun t ↦ by
    have hnat : ∀ (r : ℕ) (z : X), h ((g ^ r) z) = (F ^ r) (h z) := fun r ↦ by
      induction r with
      | zero => intro z; rfl
      | succ r ih =>
        intro z
        rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem, ih]
    cases t with
    | ofNat r => simpa [Int.ofNat_eq_natCast] using hnat r
    | negSucc r =>
      have hsem_inv : ∀ z : X, h (g.symm z) = F.symm (h z) := fun z ↦ by
        apply F.injective
        rw [← hsem, g.apply_symm_apply, F.apply_symm_apply]
      have hnat' : ∀ (r : ℕ) (z : X), h ((g.symm ^ r) z) = (F.symm ^ r) (h z) := fun r ↦ by
        induction r with
        | zero => intro z; rfl
        | succ r ih =>
          intro z
          rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem_inv, ih]
      intro z
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hnat' (r + 1) z
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq
      (x := fun k : ℕ ↦ ((g ^ ((k + 1 : ℕ) : ℤ)) x, (g ^ ((k + 1 : ℕ) : ℤ)) y))
      (fun _ ↦ trivial)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq δ hδ_pos
  let i : ℕ := φ N₀ + 1
  let j : ℕ := φ (N₀ + 1) + 1
  have hij : i < j := Nat.add_lt_add_right (hφ_mono (Nat.lt_succ_self N₀)) 1
  have hi_pos : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le _)
  have hprod_lt : dist ((g ^ (i : ℤ)) x, (g ^ (i : ℤ)) y)
      ((g ^ (j : ℤ)) x, (g ^ (j : ℤ)) y) < δ :=
    hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
  rw [Prod.dist_eq, max_lt_iff] at hprod_lt
  obtain ⟨hdx_ij, hdy_ij⟩ := hprod_lt
  let R : ℕ := j - i
  have hR_pos : 1 ≤ R := by omega
  have hR_int_pos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
  have mk_po : ∀ (z : X), dist ((g ^ (i : ℤ)) z) ((g ^ (j : ℤ)) z) < δ →
      IsTwoSidedPseudoOrbit g δ (fun t ↦ (g ^ ((i : ℤ) + t % (R : ℤ))) z) ∧
      ∀ t : ℤ, (g ^ ((i : ℤ) + (t + (R : ℤ)) % (R : ℤ))) z =
        (g ^ ((i : ℤ) + t % (R : ℤ))) z := by
    intro z hdz
    refine ⟨⟨hδ_pos, fun t ↦ ?_⟩, fun t ↦ by rw [Int.add_emod_right]⟩
    dsimp only
    have hnn : 0 ≤ t % (R : ℤ) := Int.emod_nonneg t hR_int_pos.ne'
    have hlt : t % (R : ℤ) < (R : ℤ) := Int.emod_lt_of_pos t hR_int_pos
    have hstep : g ((g ^ ((i : ℤ) + t % (R : ℤ))) z) =
        (g ^ ((i : ℤ) + (t % (R : ℤ) + 1))) z := by
      rw [← add_assoc, add_comm _ (1 : ℤ), zpow_one_add, Homeomorph.mul_apply]
    rw [hstep]
    by_cases htop : t % (R : ℤ) + 1 = (R : ℤ)
    · have hmod1 : (t + 1) % (R : ℤ) = 0 := by
        have : (t + 1) % (R : ℤ) = (t % (R : ℤ) + 1) % (R : ℤ) := by
          rw [Int.add_emod, Int.add_emod (t % (R : ℤ)) 1, Int.emod_emod]
        rw [this, htop, Int.emod_self]
      rw [hmod1, add_zero, htop, show (i : ℤ) + (R : ℤ) = (j : ℤ) by omega, dist_comm]
      exact hdz
    · have hmod1 : (t + 1) % (R : ℤ) = t % (R : ℤ) + 1 := by
        have : (t + 1) % (R : ℤ) = (t % (R : ℤ) + 1) % (R : ℤ) := by
          rw [Int.add_emod, Int.add_emod (t % (R : ℤ)) 1, Int.emod_emod]
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod1, dist_self]
      exact hδ_pos
  let ξ₁ : ℤ → X := fun t ↦ (g ^ ((i : ℤ) + t % (R : ℤ))) x
  let ξ₂ : ℤ → X := fun t ↦ (g ^ ((i : ℤ) + t % (R : ℤ))) y
  obtain ⟨hξ₁_po, hξ₁_per⟩ := mk_po x hdx_ij
  obtain ⟨hξ₂_po, hξ₂_per⟩ := mk_po y hdy_ij
  obtain ⟨p, hp_fix, hp_shad⟩ := hδ_shad hR_pos ξ₁ hξ₁_po hξ₁_per
  obtain ⟨q, hq_fix, hq_shad⟩ := hδ_shad hR_pos ξ₂ hξ₂_po hξ₂_per
  have hhp_eq : h p = h q := by
    refine hc_F fun t ↦ ?_
    have hξ_eq : h (ξ₁ t) = h (ξ₂ t) := by
      dsimp only [ξ₁, ξ₂]
      rw [hsem_zpow, hsem_zpow, hxy]
    rw [← hsem_zpow t p, ← hsem_zpow t q]
    have h1 := hε_u ((hp_shad.2 t).trans_le hε_eu)
    have h2 := hε_u ((hq_shad.2 t).trans_le hε_eu)
    rw [← hξ_eq] at h2
    have htri := dist_triangle_right (h ((g ^ t) p)) (h ((g ^ t) q)) (h (ξ₁ t))
    linarith
  have hpq : p = q := hinj R hR_pos hp_fix hq_fix hhp_eq
  refine ⟨i, hi_pos, ?_⟩
  have h0₁ := hp_shad.2 0
  have h0₂ := hq_shad.2 0
  simp only [zpow_zero, Homeomorph.one_apply, ξ₁, ξ₂, Int.zero_emod, add_zero] at h0₁ h0₂
  rw [hpq] at h0₁
  have htri := dist_triangle ((g ^ (i : ℤ)) x) q ((g ^ (i : ℤ)) y)
  have h2ε_η : 2 * ε ≤ η := by linarith [min_le_left (η / 2) (min (c_g / 2) ε_u)]
  rw [dist_comm] at h0₁
  linarith

/-- **Injectivity via periodic-shadowing splicing**: if `h` continuously semiconjugates a
topological Anosov homeomorphism `g` on a compact metric space to an expansive homeomorphism `F`,
is injective on `Fix(g^r)` for every `r ≥ 1`, and some fixed point `p₀ ∈ Fix(g)` has both
`Dense (stableSet g p₀)` and `Dense (unstableSet g p₀)`, then `h` is injective. -/
theorem injective_of_semiconj_dense_leaves {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {g : X ≃ₜ X} {F : Y ≃ₜ Y} {h : X → Y}
    (hg_TA : IsTopologicalAnosov g) (hF_exp : IsTwoSidedExpansive F)
    (hh_cont : Continuous h) (hsem : Function.Semiconj h g F)
    (hinj : ∀ r : ℕ, 1 ≤ r → Set.InjOn h (Function.fixedPoints ⇑(g ^ r)))
    {p₀ : X} (hp₀ : p₀ ∈ Function.fixedPoints ⇑g)
    (hS_dense : Dense (stableSet g p₀)) (hU_dense : Dense (unstableSet g p₀)) :
    Function.Injective h := by
  obtain ⟨c_g, hc_g_pos, hc_g⟩ := hg_TA.1
  obtain ⟨c_F, hc_F_pos, hc_F⟩ := hF_exp
  have hh_unif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh_cont
  have hp₀_zpow : ∀ t : ℤ, (g ^ t) p₀ = p₀ := fun t ↦ by
    have hnat : ∀ k : ℕ, (g ^ k) p₀ = p₀ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hp₀
    cases t with
    | ofNat k => simpa [Int.ofNat_eq_natCast] using hnat k
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      have hsym : g.symm p₀ = p₀ := g.injective (by rw [g.apply_symm_apply]; exact hp₀.symm)
      have hnat' : ∀ r : ℕ, (g.symm ^ r) p₀ = p₀ := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hsym
      exact hnat' (k + 1)
  have hsem_symm : Function.Semiconj h g.symm F.symm := fun z ↦ by
    apply F.injective
    rw [← hsem, g.apply_symm_apply, F.apply_symm_apply]
  have hinj_symm : ∀ r : ℕ, 1 ≤ r → Set.InjOn h (Function.fixedPoints ⇑(g.symm ^ r)) := by
    intro r hr a ha b hb hab
    have hgs : g * g.symm = 1 := mul_inv_cancel g
    have ha' : a ∈ Function.fixedPoints ⇑(g ^ r) := by
      change (g ^ r) a = a
      have h2 := congrArg (⇑(g ^ r)) (ha : (g.symm ^ r) a = a)
      rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hgs r] at h2
      exact h2.symm
    have hb' : b ∈ Function.fixedPoints ⇑(g ^ r) := by
      change (g ^ r) b = b
      have h2 := congrArg (⇑(g ^ r)) (hb : (g.symm ^ r) b = b)
      rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hgs r] at h2
      exact h2.symm
    exact hinj r hr ha' hb' hab
  have hsem_zpow : ∀ (t : ℤ) (z : X), h ((g ^ t) z) = (F ^ t) (h z) := fun t ↦ by
    have hnat : ∀ (r : ℕ) (z : X), h ((g ^ r) z) = (F ^ r) (h z) := fun r ↦ by
      induction r with
      | zero => intro z; rfl
      | succ r ih =>
        intro z
        rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem, ih]
    cases t with
    | ofNat r => simpa [Int.ofNat_eq_natCast] using hnat r
    | negSucc r =>
      have hnat' : ∀ (r : ℕ) (z : X), h ((g.symm ^ r) z) = (F.symm ^ r) (h z) := fun r ↦ by
        induction r with
        | zero => intro z; rfl
        | succ r ih =>
          intro z
          rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem_symm, ih]
      intro z
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hnat' (r + 1) z
  intro x y hxy
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  obtain ⟨ε_u, hε_u_pos, hε_u⟩ :=
    Metric.uniformContinuous_iff.mp hh_unif (c_F / 2) (half_pos hc_F_pos)
  let ε : ℝ := min (η / 2) (min (c_g / 2) ε_u)
  have hε_pos : 0 < ε := lt_min (half_pos hη) (lt_min (half_pos hc_g_pos) hε_u_pos)
  have h2ε_cg : 2 * ε ≤ c_g := by
    have : ε ≤ c_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_eu : ε ≤ ε_u := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    exists_fixedPoint_shadowing_periodic ⟨hc_g_pos, hc_g⟩ hg_TA.2 hε_pos h2ε_cg
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_pos_zpow_dist_lt_of_semiconj_eq hg_TA
    ⟨c_F, hc_F_pos, hc_F⟩ hh_cont hsem hinj hxy (half_pos hδ_pos)
  obtain ⟨N₂, hN₂_pos, hN₂'⟩ := exists_pos_zpow_dist_lt_of_semiconj_eq hg_TA.symm
    (isTwoSidedExpansive_symm_iff.mpr ⟨c_F, hc_F_pos, hc_F⟩) hh_cont hsem_symm hinj_symm hxy
    (half_pos hδ_pos)
  have hN₂ : dist ((g ^ (-(N₂ : ℤ))) x) ((g ^ (-(N₂ : ℤ))) y) < δ / 2 := by
    have hz : ∀ z : X, (g.symm ^ (N₂ : ℤ)) z = (g ^ (-(N₂ : ℤ))) z := fun z ↦ by
      rw [zpow_neg, ← inv_zpow]; rfl
    rwa [hz x, hz y] at hN₂'
  -- Pick `s ∈ W^s(p₀)` near `g^{N₁} x` and `u ∈ W^u(p₀)` near `g^{-N₂} x`.
  obtain ⟨s, hs_ball, hs_mem⟩ :=
    Metric.dense_iff.mp hS_dense ((g ^ (N₁ : ℤ)) x) (δ / 2) (half_pos hδ_pos)
  have hs_x : dist ((g ^ (N₁ : ℤ)) x) s < δ := by
    rw [dist_comm]; exact (Metric.mem_ball.mp hs_ball).trans (half_lt_self hδ_pos)
  have hs_y : dist ((g ^ (N₁ : ℤ)) y) s < δ := by
    have h1 : dist ((g ^ (N₁ : ℤ)) x) s < δ / 2 := by
      rw [dist_comm]; exact Metric.mem_ball.mp hs_ball
    calc dist ((g ^ (N₁ : ℤ)) y) s
        ≤ dist ((g ^ (N₁ : ℤ)) y) ((g ^ (N₁ : ℤ)) x) + dist ((g ^ (N₁ : ℤ)) x) s :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) h1
      _ = δ := add_halves δ
  obtain ⟨u, hu_ball, hu_mem⟩ :=
    Metric.dense_iff.mp hU_dense ((g ^ (-(N₂ : ℤ))) x) (δ / 2) (half_pos hδ_pos)
  have hu_x : dist u ((g ^ (-(N₂ : ℤ))) x) < δ :=
    (Metric.mem_ball.mp hu_ball).trans (half_lt_self hδ_pos)
  have hu_y : dist u ((g ^ (-(N₂ : ℤ))) y) < δ := by
    calc dist u ((g ^ (-(N₂ : ℤ))) y)
        ≤ dist u ((g ^ (-(N₂ : ℤ))) x) + dist ((g ^ (-(N₂ : ℤ))) x) ((g ^ (-(N₂ : ℤ))) y) :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hu_ball) hN₂
      _ = δ := add_halves δ
  obtain ⟨M₁', hM₁'⟩ :=
    Metric.tendsto_atTop.mp (mem_stableSet_iff.mp hs_mem) (δ / 2) (half_pos hδ_pos)
  let M₁ : ℕ := max M₁' 1
  have hM₁_pos : 1 ≤ M₁ := le_max_right _ _
  have hM₁_dist : dist ((g ^ (M₁ : ℤ)) s) p₀ < δ / 2 := by
    have h1 := hM₁' M₁ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hp₀_zpow, dist_comm] at h1
    exact h1
  obtain ⟨M₂', hM₂'⟩ :=
    Metric.tendsto_atTop.mp (mem_unstableSet_iff.mp hu_mem) (δ / 2) (half_pos hδ_pos)
  let M₂ : ℕ := max M₂' 1
  have hM₂_pos : 1 ≤ M₂ := le_max_right _ _
  have hM₂_dist : dist p₀ ((g ^ (-(M₂ : ℤ))) u) < δ / 2 := by
    have h1 := hM₂' M₂ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hp₀_zpow] at h1
    exact h1
  have hjump_su : dist ((g ^ (M₁ : ℤ)) s) ((g ^ (-(M₂ : ℤ))) u) < δ := by
    calc dist ((g ^ (M₁ : ℤ)) s) ((g ^ (-(M₂ : ℤ))) u)
        ≤ dist ((g ^ (M₁ : ℤ)) s) p₀ + dist p₀ ((g ^ (-(M₂ : ℤ))) u) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hM₁_dist hM₂_dist
      _ = δ := add_halves δ
  -- Build two `R`-periodic `δ`-pseudo-orbits with identical `h`-images passing through `x` and `y`.
  let L₁ : ℕ := N₁ + N₂
  let L₂ : ℕ := L₁ + M₁
  let R : ℕ := L₂ + M₂
  have hR_pos : 1 ≤ R := by omega
  have hR_int_pos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
  let mkSeq : X → ℤ → X := fun z t ↦
    let r : ℤ := (t + (N₂ : ℤ)) % (R : ℤ)
    if r < (L₁ : ℤ) then (g ^ (r - (N₂ : ℤ))) z
    else if r < (L₂ : ℤ) then (g ^ (r - (L₁ : ℤ))) s
    else (g ^ (r - (R : ℤ))) u
  have hseq_per : ∀ (z : X) (t : ℤ), mkSeq z (t + (R : ℤ)) = mkSeq z t := fun z t ↦ by
    dsimp only [mkSeq]
    rw [show t + (R : ℤ) + (N₂ : ℤ) = (t + (N₂ : ℤ)) + (R : ℤ) by ring, Int.add_emod_right]
  have hseq_po : ∀ (z : X),
      dist ((g ^ (N₁ : ℤ)) z) s < δ → dist u ((g ^ (-(N₂ : ℤ))) z) < δ →
      IsTwoSidedPseudoOrbit g δ (mkSeq z) := by
    intro z hzs huz
    refine ⟨hδ_pos, fun t ↦ ?_⟩
    let r : ℤ := (t + (N₂ : ℤ)) % (R : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hR_int_pos.ne'
    have hr_lt : r < (R : ℤ) := Int.emod_lt_of_pos _ hR_int_pos
    have hmod_step : (t + 1 + (N₂ : ℤ)) % (R : ℤ) = (r + 1) % (R : ℤ) := by
      rw [show t + 1 + (N₂ : ℤ) = (t + (N₂ : ℤ)) + 1 by ring]
      dsimp only [r]
      rw [Int.add_emod, Int.add_emod ((t + (N₂ : ℤ)) % (R : ℤ)) 1, Int.emod_emod]
    change dist (g (if r < (L₁ : ℤ) then (g ^ (r - (N₂ : ℤ))) z
        else if r < (L₂ : ℤ) then (g ^ (r - (L₁ : ℤ))) s
        else (g ^ (r - (R : ℤ))) u))
      (if (t + 1 + (N₂ : ℤ)) % (R : ℤ) < (L₁ : ℤ)
        then (g ^ ((t + 1 + (N₂ : ℤ)) % (R : ℤ) - (N₂ : ℤ))) z
        else if (t + 1 + (N₂ : ℤ)) % (R : ℤ) < (L₂ : ℤ)
        then (g ^ ((t + 1 + (N₂ : ℤ)) % (R : ℤ) - (L₁ : ℤ))) s
        else (g ^ ((t + 1 + (N₂ : ℤ)) % (R : ℤ) - (R : ℤ))) u) < δ
    rw [hmod_step]
    by_cases h1 : r + 1 < (L₁ : ℤ)
    · rw [ite_eq_left (by omega : r < (L₁ : ℤ)), Int.emod_eq_of_lt (by omega) (by omega),
        ite_eq_left h1, show r + 1 - (N₂ : ℤ) = 1 + (r - (N₂ : ℤ)) by ring, zpow_one_add,
        Homeomorph.mul_apply, dist_self]
      exact hδ_pos
    · by_cases h2 : r + 1 = (L₁ : ℤ)
      · rw [ite_eq_left (by omega : r < (L₁ : ℤ)), Int.emod_eq_of_lt (by omega) (by omega), h2,
          ite_eq_right (lt_irrefl _), ite_eq_left (by omega : (L₁ : ℤ) < (L₂ : ℤ)), sub_self,
          zpow_zero, Homeomorph.one_apply,
          show g ((g ^ (r - (N₂ : ℤ))) z) = (g ^ ((r + 1) - (N₂ : ℤ))) z by
            rw [show r + 1 - (N₂ : ℤ) = 1 + (r - (N₂ : ℤ)) by ring, zpow_one_add,
              Homeomorph.mul_apply],
          h2, show (L₁ : ℤ) - (N₂ : ℤ) = (N₁ : ℤ) by omega]
        exact hzs
      · by_cases h3 : r + 1 < (L₂ : ℤ)
        · rw [ite_eq_right (by omega : ¬ r < (L₁ : ℤ)), ite_eq_left (by omega : r < (L₂ : ℤ)),
            Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega : ¬ r + 1 < (L₁ : ℤ)),
            ite_eq_left h3, show r + 1 - (L₁ : ℤ) = 1 + (r - (L₁ : ℤ)) by ring, zpow_one_add,
            Homeomorph.mul_apply, dist_self]
          exact hδ_pos
        · by_cases h4 : r + 1 = (L₂ : ℤ)
          · rw [ite_eq_right (by omega : ¬ r < (L₁ : ℤ)), ite_eq_left (by omega : r < (L₂ : ℤ)),
              Int.emod_eq_of_lt (by omega) (by omega), h4,
              ite_eq_right (by omega : ¬ (L₂ : ℤ) < (L₁ : ℤ)), ite_eq_right (lt_irrefl _),
              show g ((g ^ (r - (L₁ : ℤ))) s) = (g ^ ((r + 1) - (L₁ : ℤ))) s by
                rw [show r + 1 - (L₁ : ℤ) = 1 + (r - (L₁ : ℤ)) by ring, zpow_one_add,
                  Homeomorph.mul_apply],
              h4, show (L₂ : ℤ) - (L₁ : ℤ) = (M₁ : ℤ) by omega,
              show (L₂ : ℤ) - (R : ℤ) = -(M₂ : ℤ) by omega]
            exact hjump_su
          · by_cases h5 : r + 1 = (R : ℤ)
            · rw [ite_eq_right (by omega : ¬ r < (L₁ : ℤ)),
                ite_eq_right (by omega : ¬ r < (L₂ : ℤ)), h5, Int.emod_self,
                ite_eq_left (by omega : (0 : ℤ) < (L₁ : ℤ)), zero_sub,
                show g ((g ^ (r - (R : ℤ))) u) = (g ^ ((r + 1) - (R : ℤ))) u by
                  rw [show r + 1 - (R : ℤ) = 1 + (r - (R : ℤ)) by ring, zpow_one_add,
                    Homeomorph.mul_apply],
                h5, sub_self, zpow_zero, Homeomorph.one_apply]
              exact huz
            · rw [ite_eq_right (by omega : ¬ r < (L₁ : ℤ)),
                ite_eq_right (by omega : ¬ r < (L₂ : ℤ)),
                Int.emod_eq_of_lt (by omega) (by omega),
                ite_eq_right (by omega : ¬ r + 1 < (L₁ : ℤ)),
                ite_eq_right (by omega : ¬ r + 1 < (L₂ : ℤ)),
                show r + 1 - (R : ℤ) = 1 + (r - (R : ℤ)) by ring, zpow_one_add,
                Homeomorph.mul_apply, dist_self]
              exact hδ_pos
  obtain ⟨p, hp_fix, hp_shad⟩ := hδ_shad hR_pos (mkSeq x) (hseq_po x hs_x hu_x) (hseq_per x)
  obtain ⟨q, hq_fix, hq_shad⟩ := hδ_shad hR_pos (mkSeq y) (hseq_po y hs_y hu_y) (hseq_per y)
  have hhp_eq : h p = h q := by
    refine hc_F fun t ↦ ?_
    have hseq_h : h (mkSeq x t) = h (mkSeq y t) := by
      dsimp only [mkSeq]
      split_ifs
      · rw [hsem_zpow, hsem_zpow, hxy]
      · rfl
      · rfl
    rw [← hsem_zpow t p, ← hsem_zpow t q]
    have h1 := hε_u ((hp_shad.2 t).trans_le hε_eu)
    have h2 := hε_u ((hq_shad.2 t).trans_le hε_eu)
    rw [← hseq_h] at h2
    have htri := dist_triangle_right (h ((g ^ t) p)) (h ((g ^ t) q)) (h (mkSeq x t))
    linarith
  have hpq : p = q := hinj R hR_pos hp_fix hq_fix hhp_eq
  have h0_eq : ∀ z : X, mkSeq z 0 = z := fun z ↦ by
    dsimp only [mkSeq]
    rw [zero_add, Int.emod_eq_of_lt (by positivity) (by omega),
      ite_eq_left (by omega : (N₂ : ℤ) < (L₁ : ℤ)), sub_self, zpow_zero, Homeomorph.one_apply]
  have h0₁ := hp_shad.2 0
  have h0₂ := hq_shad.2 0
  rw [zpow_zero, Homeomorph.one_apply, hpq, h0_eq x, dist_comm] at h0₁
  rw [zpow_zero, Homeomorph.one_apply, h0_eq y] at h0₂
  have h2ε_η : 2 * ε ≤ η := by linarith [min_le_left (η / 2) (min (c_g / 2) ε_u)]
  linarith [dist_triangle x q y]

/-- **Toral classification**: every topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` (`1 ≤ n`)
is topologically conjugate to a linear Anosov toral automorphism. -/
theorem isConjugateToLinearAnosov_of_isTopologicalAnosov_torus (hn : 1 ≤ n)
    {f : EuclideanTorus n ≃ₜ EuclideanTorus n} (hf : IsTopologicalAnosov f) :
    IsConjugateToLinearAnosov n f := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨fLift, A, hA_det, hlift, heq⟩ := exists_toralHomeomorph_lift f
  have hA : IsEuclideanHyperbolicMatrix A :=
    isEuclideanHyperbolicMatrix_of_isTopologicalAnosov hn hA_det hlift heq hf
  obtain ⟨FsA, FuA, CA, lamA, hA_with⟩ := hA
  obtain ⟨h_f, hLift_f, Bf, hBf_nn, hh_f_lift, hLift_f_eq, hBf, hLift_f_sem, hh_f_sem⟩ :=
    exists_toralSemiconj hA_with hlift heq
  -- Pass to the finite-cover iterate `g = fHat ^ (2 * k₀)` with exact fixed-point counts.
  obtain ⟨P, B, eP, fHat, fHatLift, k₀, hk₀_pos, hPdet, hAP, hBdet, heP, hconj, hfHat_lift,
      hfHat_eq, hfHat_TA, hcard⟩ :=
    exists_cover_pow_card_fixedPoints_eq_abs_det hn hA_det hlift heq hf
  let M : ℕ := 2 * k₀
  let g : EuclideanTorus n ≃ₜ EuclideanTorus n := fHat ^ M
  let gLift : E ≃ₜ E := fHatLift ^ M
  let C : Matrix (Fin n) (Fin n) ℤ := B ^ M
  have hC_det : |C.det| = 1 := by
    rw [Matrix.det_pow, abs_pow, hBdet, one_pow]
  have hg_lift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x) := fun x ↦ by
    have := toralLift_zpow_semiconj hfHat_lift (M : ℤ) x
    simpa only [zpow_natCast] using this
  have hg_eq : ∀ x k,
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (C.mulVec k) :=
    toralLift_pow_equivariant hfHat_eq M
  have hg_TA : IsTopologicalAnosov g :=
    (isTopologicalAnosov_pow_iff_of_compactSpace (by omega : 0 < M)).mpr hfHat_TA
  have hC : IsEuclideanHyperbolicMatrix C :=
    isEuclideanHyperbolicMatrix_of_isTopologicalAnosov hn hC_det hg_lift hg_eq hg_TA
  obtain ⟨FsC, FuC, CC, lamC, hC_with⟩ := hC
  obtain ⟨h_g, hLift_g, Bg, p₀, hBg_nn, hh_g_lift, hLift_g_eq, hBg, hLift_g_sem, hh_g_sem,
      hinj_fix, hp₀_fix, hS_dense, hU_dense⟩ :=
    exists_toralSemiconj_periodic_and_dense_leaves hn hC_with hg_lift hg_eq hg_TA hcard
  have hF_C_exp : IsTwoSidedExpansive (toralAuto hC_with.abs_det_eq_one) :=
    IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_toralAuto ⟨FsC, FuC, CC, lamC, hC_with⟩
  -- Injectivity of `h_g` and its lift `hLift_g`.
  have hh_g_inj : Function.Injective h_g :=
    injective_of_semiconj_dense_leaves hg_TA hF_C_exp h_g.continuous hh_g_sem hinj_fix hp₀_fix
      hS_dense hU_dense
  have hLift_g_inj : Function.Injective hLift_g := by
    intro x y hxy
    have hmk : euclideanTorusMk n x = euclideanTorusMk n y :=
      hh_g_inj (by rw [← hh_g_lift x, ← hh_g_lift y, hxy])
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hmk
    have hx : x = y + euclideanIntCastHom n k := by rw [hk]; abel
    rw [hx, hLift_g_eq] at hxy
    have hk0 : euclideanIntCastHom n k = 0 := by simpa using hxy
    have hk_zero : k = 0 := injective_euclideanIntCastHom n (by simpa using hk0)
    rw [hx, hk_zero, map_zero, add_zero]
  -- Identify `eP.symm ∘ hLift_f ∘ eP` with `hLift_g` via bounded-displacement uniqueness.
  let hLift_conj : E → E := fun x ↦ eP.symm (hLift_f (eP x))
  have hconj_bd : ∃ K : ℝ, ∀ x : E, ‖hLift_conj x - hLift_g x‖ ≤ K := by
    refine ⟨‖(eP.symm : E →L[ℝ] E)‖ * Bf + Bg, fun x ↦ ?_⟩
    have h1 : ‖hLift_conj x - x‖ ≤ ‖(eP.symm : E →L[ℝ] E)‖ * Bf := by
      have heq1 : hLift_conj x - x = eP.symm (hLift_f (eP x) - eP x) := by
        rw [map_sub, eP.symm_apply_apply]
      rw [heq1]
      exact ((eP.symm : E →L[ℝ] E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hBf (eP x)) (norm_nonneg _))
    have hsplit : hLift_conj x - hLift_g x = (hLift_conj x - x) - (hLift_g x - x) := by abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add h1 (hBg x))
  have hconj_fHat_sem : ∀ x : E, hLift_conj (fHatLift x) = euclideanMatrixCLM B (hLift_conj x) := by
    intro x
    apply eP.injective
    dsimp only [hLift_conj]
    rw [eP.apply_symm_apply, hconj x, eP.apply_symm_apply, hLift_f_sem (eP x),
      heP (euclideanMatrixCLM B _), ← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      ← hAP, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply, ← heP, eP.apply_symm_apply]
  have hconj_g_sem : ∀ x : E, hLift_conj (gLift x) = euclideanMatrixCLM C (hLift_conj x) := by
    have hiter : ∀ (r : ℕ) (x : E),
        hLift_conj ((fHatLift ^ r) x) = euclideanMatrixCLM (B ^ r) (hLift_conj x) := fun r ↦ by
      induction r with
      | zero => intro x; simp
      | succ r ih =>
        intro x
        rw [pow_succ', Homeomorph.mul_apply, hconj_fHat_sem, ih, pow_succ',
          euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
    exact hiter M
  have hLift_eq_g : hLift_conj = ⇑hLift_g :=
    eq_of_bounded_displacement_semiconj hC_with hconj_bd hconj_g_sem hLift_g_sem
  -- Deduce injectivity of `hLift_f` and `h_f`, and package the homeomorphism `𝕋^n ≃ₜ 𝕋^n`.
  have hLift_f_inj : Function.Injective hLift_f := by
    intro x y hxy
    have h1 : hLift_conj (eP.symm x) = hLift_conj (eP.symm y) := by
      dsimp only [hLift_conj]
      rw [eP.apply_symm_apply, eP.apply_symm_apply, hxy]
    rw [hLift_eq_g] at h1
    exact eP.symm.injective (hLift_g_inj h1)
  have hh_f_inj : Function.Injective h_f := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := surjective_euclideanTorusMk n q₁
    obtain ⟨x₂, rfl⟩ := surjective_euclideanTorusMk n q₂
    have hmk : euclideanTorusMk n (hLift_f x₁) = euclideanTorusMk n (hLift_f x₂) := by
      rw [hh_f_lift x₁, hh_f_lift x₂, hq]
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hmk
    have hx : hLift_f x₁ = hLift_f (x₂ + euclideanIntCastHom n k) := by
      rw [hLift_f_eq, hk]
      abel
    have hx_eq : x₁ = x₂ + euclideanIntCastHom n k := hLift_f_inj hx
    have hk0 : euclideanTorusMk n (euclideanIntCastHom n k) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩
    rw [hx_eq, map_add, hk0, add_zero]
  have hh_f_surj : Function.Surjective h_f :=
    (surjective_of_bounded_displacement_equivariant hn h_f hLift_f hh_f_lift ⟨Bf, hBf⟩).2
  let eEquiv : EuclideanTorus n ≃ EuclideanTorus n := Equiv.ofBijective h_f ⟨hh_f_inj, hh_f_surj⟩
  let e : EuclideanTorus n ≃ₜ EuclideanTorus n :=
    Continuous.homeoOfEquivCompactToT2 (f := eEquiv) h_f.continuous
  exact ⟨A, ⟨FsA, FuA, CA, lamA, hA_with⟩, e, hh_f_sem⟩

/-- **Franks–Manning–Hiraide Toral Topological Anosov Classification Theorem**: every topological
Anosov homeomorphism on a compact metric space homeomorphic to `EuclideanTorus n` (`1 ≤ n`) is
topologically conjugate to a linear Anosov toral automorphism. -/
theorem franks_manning_hiraide_toral_anosov_proof {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    IsConjugateToLinearAnosov n f := by
  obtain ⟨e₀⟩ := he
  let g : EuclideanTorus n ≃ₜ EuclideanTorus n := (e₀.symm.trans f).trans e₀
  have hconj : Function.Semiconj e₀ f g := fun x ↦ by
    change e₀ (f x) = e₀ (f (e₀.symm (e₀ x)))
    rw [e₀.symm_apply_apply]
  have hg : IsTopologicalAnosov g :=
    (isTopologicalAnosov_iff_of_homeomorph_compactSpace hconj).mp hf
  exact (isConjugateToLinearAnosov_iff_of_homeomorph hconj).mpr
    (isConjugateToLinearAnosov_of_isTopologicalAnosov_torus hn hg)

end ToralConjugacyProof

end Dynamics
