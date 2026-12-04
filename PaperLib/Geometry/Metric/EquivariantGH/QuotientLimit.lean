module

public import PaperLib.Geometry.Metric.EquivariantGH.Convergence

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Equivariant Ultralimit Characterization, Quotient Convergence, and Lattice Witnesses

This module completes the theory of equivariant pointed Gromov–Hausdorff convergence by proving:

1. **Equivariant Ultralimit Equivalence (`\label{prop:equivariant-gh-ultralimit}`)**:
   a sequence $(\Gamma_j, X_j, x_j)$ converges in `TendstoEquivPointedGH` to a proper limit
   $(\Lambda, Y, y)$ with $\Lambda$ closed in $Y \simeqᵢ Y$ if and only if for every free
   ultrafilter $\omega$ on $\mathbb{N}$, the ultralimit triple
   $(\Gamma_\omega, X_\omega, x_\omega)$ is pointedly equivariantly isometric to $(\Lambda, Y, y)$,
   together with eventual $\omega$-approximations and convergent subsequence extraction whenever
   $X_\omega$ is proper.
2. **Convergence of Cocompact Orbit Quotients (`\label{prop:equivariant-gh-quotient}`)**:
   uniform $D_0$-cocompactness passes to `TendstoEquivPointedGH` limits, and the compact quotient
   metric spaces $\Gamma_j \backslash X_j$ converge in Gromov–Hausdorff distance `ghDist` to
   $\Lambda \backslash Y$.
3. **Concrete Lattice Separation Witnesses (`\label{prop:equivariant-gh-witnesses}`)**:
   for additive subgroups $A \le \mathbb{R}$ acting by isometric translations via
   `AddSubgroup.realTransIsomSubgroup`, the constant sequence $(\mathbb{Z}, \mathbb{R}, 0)$
   converges to itself and does *not* converge to $(\mathbb{R}, \mathbb{R}, 0)$, whereas the
   rescaled lattices $((j + 1)^{-1}\mathbb{Z}, \mathbb{R}, 0)$ converge in `TendstoEquivPointedGH`
   to $(\mathbb{R}, \mathbb{R}, 0)$.

## Main declarations

* `GromovHausdorff.TendstoEquivPointedGH.exists_ultrafilter_approx_family`,
  `GromovHausdorff.TendstoEquivPointedGH.exists_isPointedEquivIsometry_ultralimit`: forward
  ultralimit identification $(\Gamma_\omega, X_\omega, x_\omega) \simeq (\Lambda, Y, y)$ along any
  free ultrafilter $\omega$.
* `GromovHausdorff.eventually_exists_isEquivPointedGHApprox_ultralimit`,
  `GromovHausdorff.exists_subseq_tendstoEquivPointedGH_ultralimit`: eventual
  $\varepsilon$-equivariant approximations along $\omega$ and strictly increasing convergent
  subsequence extraction when $X_\omega$ is proper.
* `GromovHausdorff.tendstoEquivPointedGH_iff_forall_ultrafilter`: equivalence of
  `TendstoEquivPointedGH Γ x Λ y` with pointed equivariant isometry across all free ultrafilters on
  $\mathbb{N}$.
* `GromovHausdorff.TendstoEquivPointedGH.isCocompactWith_limit`,
  `GromovHausdorff.TendstoEquivPointedGH.tendsto_ghDist_quotient`: limit cocompactness and
  Gromov–Hausdorff convergence $\Gamma_j \backslash X_j \to \Lambda \backslash Y$.
* `AddSubgroup.realTransIsomSubgroup`,
  `GromovHausdorff.tendstoEquivPointedGH_const_int_real`,
  `GromovHausdorff.not_tendstoEquivPointedGH_const_int_top_real`,
  `GromovHausdorff.tendstoEquivPointedGH_rescaledInt_top_real`: positive and negative witnesses on
  $(\mathbb{Z}, \mathbb{R}, 0)$ and $((j + 1)^{-1}\mathbb{Z}, \mathbb{R}, 0)$.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace GromovHausdorff

/-! ### Equivariant Ultralimit Equivalence (`Prop 4.4`) -/

section UltralimitEquivalence

/-- Along any free ultrafilter `ω` on `ℕ`, `TendstoEquivPointedGH Γ x Λ y` produces an
`ω`-eventually valid family of `(R j, ε j)`-equivariant pointed Gromov–Hausdorff approximations
`(f j, φ j, ψ j)` with `R j → ∞` and `ε j → 0` along `ω`. -/
theorem TendstoEquivPointedGH.exists_ultrafilter_approx_family
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)}
    {x : ∀ j, X j} {Y : Type*} [PseudoMetricSpace Y] {Λ : Subgroup (Y ≃ᵢ Y)} {y₀ : Y}
    (h : TendstoEquivPointedGH Γ x Λ y₀) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    ∃ (R ε : ℕ → ℝ) (f : ∀ j, X j → Y) (φ : ∀ j, Γ j → Λ) (ψ : ∀ j, Λ → Γ j),
      (∀ j, 0 < ε j) ∧
      Tendsto R (ω : Filter ℕ) atTop ∧
      Tendsto ε (ω : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ j in (ω : Filter ℕ),
        IsEquivPointedGHApproxAt (R j) (ε j) (Γ j) (x j) Λ y₀ (f j) (φ j) (ψ j) := by
  classical
  have htwo := (tendstoEquivPointedGH_iff_forall_twoScale Γ x Λ y₀).mp h
  have hE : ∀ m : ℕ, 1 ≤ m →
      {j : ℕ | ∃ (f : X j → Y) (φ : Γ j → Λ) (ψ : Λ → Γ j),
        IsEquivPointedGHApproxAt m (1 / (m : ℝ)) (Γ j) (x j) Λ y₀ f φ ψ} ∈ (ω : Filter ℕ) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      exact hω.le_atTop (htwo m hm_pos (1 / (m : ℝ)) (by positivity))
  let B : ℕ → Set ℕ := fun k ↦
    {j : ℕ | k ≤ j ∧ ∀ m ∈ Finset.Icc 1 k,
      ∃ (f : X j → Y) (φ : Γ j → Λ) (ψ : Λ → Γ j),
        IsEquivPointedGHApproxAt m (1 / (m : ℝ)) (Γ j) (x j) Λ y₀ f φ ψ}
  have hB_mem : ∀ k : ℕ, 1 ≤ k → B k ∈ (ω : Filter ℕ) := fun k _ ↦ by
    have hge : {j : ℕ | k ≤ j} ∈ (ω : Filter ℕ) := hω.le_atTop (eventually_ge_atTop k)
    have hall : ∀ᶠ j in (ω : Filter ℕ), ∀ m ∈ Finset.Icc 1 k,
        ∃ (f : X j → Y) (φ : Γ j → Λ) (ψ : Λ → Γ j),
          IsEquivPointedGHApproxAt m (1 / (m : ℝ)) (Γ j) (x j) Λ y₀ f φ ψ :=
      (Finset.Icc 1 k).finite_toSet.eventually_all.mpr fun m hm ↦ hE m (Finset.mem_Icc.mp hm).1
    filter_upwards [hge, hall] with j hj₁ hj₂
    exact ⟨hj₁, hj₂⟩
  have hB_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → B k₂ ⊆ B k₁ := fun hk j hj ↦
    ⟨hk.trans hj.1, fun m hm ↦ hj.2 m (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hk⟩)⟩
  let S : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 j).filter (fun k ↦ j ∈ B k)
  have hS_ne : ∀ {j : ℕ}, j ∈ B 1 → (S j).Nonempty := fun {j} hj ↦
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj.1⟩, hj⟩⟩
  let kIdx : ℕ → ℕ := fun j ↦ if hj : j ∈ B 1 then (S j).max' (hS_ne hj) else 1
  have hkIdx_pos : ∀ j : ℕ, 1 ≤ kIdx j := fun j ↦ by
    dsimp only [kIdx]
    split_ifs with hj
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem (S j) (hS_ne hj))).1).1
    · exact le_rfl
  have hkIdx_mem : ∀ {j : ℕ}, j ∈ B 1 → j ∈ B (kIdx j) := fun {j} hj ↦ by
    have hmax := Finset.max'_mem (S j) (hS_ne hj)
    simpa only [kIdx, dite_eq_left hj] using (Finset.mem_filter.mp hmax).2
  have hkIdx_ge : ∀ {K j : ℕ}, 1 ≤ K → j ∈ B K → K ≤ kIdx j := fun {K j} hK hj ↦ by
    have hj1 : j ∈ B 1 := hB_anti hK hj
    have hmem : K ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK, hj.1⟩, hj⟩
    simpa only [kIdx, dite_eq_left hj1] using Finset.le_max' (S j) K hmem
  have hf_ex : ∀ j : ℕ, ∃ (f : X j → Y) (φ : Γ j → Λ) (ψ : Λ → Γ j),
      j ∈ B 1 → IsEquivPointedGHApproxAt (kIdx j) (1 / (kIdx j : ℝ)) (Γ j) (x j) Λ y₀ f φ ψ :=
    fun j ↦ by
      by_cases hj : j ∈ B 1
      · obtain ⟨f, φ, ψ, hg⟩ :=
          (hkIdx_mem hj).2 (kIdx j) (Finset.mem_Icc.mpr ⟨hkIdx_pos j, le_rfl⟩)
        exact ⟨f, φ, ψ, fun _ ↦ hg⟩
      · exact ⟨fun _ ↦ y₀, fun _ ↦ 1, fun _ ↦ 1, fun h' ↦ False.elim (hj h')⟩
  choose f φ ψ hf using hf_ex
  refine ⟨fun j ↦ (kIdx j : ℝ), fun j ↦ 1 / (kIdx j : ℝ), f, φ, ψ, fun j ↦ ?_, ?_, ?_, ?_⟩
  · have hk : (0 : ℝ) < kIdx j :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hkIdx_pos j; omega))
    positivity
  · rw [Filter.tendsto_atTop]
    intro C
    obtain ⟨K, hK⟩ := exists_nat_gt (max C 1)
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < K := (le_max_right C 1).trans_lt hK
      exact_mod_cast this.le
    filter_upwards [hB_mem K hK1] with j hj
    have hle : (K : ℝ) ≤ kIdx j := Nat.cast_le.mpr (hkIdx_ge hK1 hj)
    linarith [le_max_left C 1]
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (max (1 / δ) 1)
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < K := (le_max_right (1 / δ) 1).trans_lt hK
      exact_mod_cast this.le
    filter_upwards [hB_mem K hK1] with j hj
    have hk_pos : (0 : ℝ) < kIdx j :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hkIdx_pos j; omega))
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hgt : 1 / δ < (kIdx j : ℝ) :=
      ((le_max_left (1 / δ) 1).trans_lt hK).trans_le (Nat.cast_le.mpr (hkIdx_ge hK1 hj))
    exact (div_lt_iff₀ hk_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hgt)
  · filter_upwards [hB_mem 1 le_rfl] with j hj
    exact hf j hj

/-- **Forward ultralimit identification (`Prop 4.4(1)`)**: if `(Γ j, X j, x j)` converges in
`TendstoEquivPointedGH` to `(Λ, Y, y₀)` with `ProperSpace Y` and `IsClosed (Λ : Set (Y ≃ᵢ Y))`,
then for every free ultrafilter `ω` on `ℕ`, `(ultralimitIsomGroup Γ x ω, MetricUltralimit X x ω,
ultralimitBasepoint X x ω)` is pointedly equivariantly isometric to `(Λ, Y, y₀)`. -/
theorem TendstoEquivPointedGH.exists_isPointedEquivIsometry_ultralimit
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)}
    {x : ∀ j, X j} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {Λ : Subgroup (Y ≃ᵢ Y)} {y₀ : Y} (hΛ : IsClosed (Λ : Set (Y ≃ᵢ Y)))
    (h : TendstoEquivPointedGH Γ x Λ y₀) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    ∃ Φ : Metric.MetricUltralimit X x ω ≃ᵢ Y,
      Metric.IsPointedEquivIsometry (Metric.ultralimitIsomGroup Γ x ω)
        (Metric.ultralimitBasepoint X x ω) Λ y₀ Φ := by
  obtain ⟨R, ε, f, φ, ψ, -, hR_top, hε_zero, hev⟩ := h.exists_ultrafilter_approx_family hω
  have hf_ev : ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox (R j) (ε j) (x j) y₀ (f j) := by
    filter_upwards [hev] with j hj
    exact hj.2.1
  let Φ : Metric.MetricUltralimit X x ω ≃ᵢ Y :=
    ultralimitIsometryEquivOfFamily hR_top hε_zero hf_ev
  refine ⟨Φ, ultralimitIsometryEquivOfFamily_basepoint hR_top hε_zero hf_ev, fun γ ↦ ⟨?_, ?_⟩⟩
  · intro hγ_mem
    let h_t : Y ≃ᵢ Y := IsometryEquiv.conjMulEquiv Φ γ
    have hh_t : h_t ∈ Λ := hγ_mem
    have hψ_adm : Metric.IsAdmissibleSeq Γ x ω (fun j ↦ (ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j)) := by
      refine ⟨fun j ↦ (ψ j ⟨h_t, hh_t⟩).2, dist (h_t • y₀) y₀ + 2, ?_⟩
      filter_upwards [hev,
        hR_top.eventually (eventually_ge_atTop (dist (h_t • y₀) y₀ + 2)),
        hε_zero.eventually (gt_mem_nhds one_pos)] with j hj hjR hjε
      obtain ⟨_, hfj, _, hψj⟩ := hj
      obtain ⟨hfxj, hdistj, _⟩ := isPointedGHApprox_iff.mp hfj
      change ε j < 1 at hjε
      have hh_sub : dist ((⟨h_t, hh_t⟩ : Λ) • y₀) y₀ ≤ R j - ε j := by
        change dist (h_t • y₀) y₀ ≤ R j - ε j
        linarith
      obtain ⟨hψ_rad, hψ_eqv⟩ := hψj ⟨h_t, hh_t⟩ hh_sub
      have hx_in : x j ∈ closedBall (x j) (R j) :=
        mem_closedBall_self (by linarith [dist_nonneg (x := h_t • y₀) (y := y₀)])
      have hψx_in : ψ j ⟨h_t, hh_t⟩ • x j ∈ closedBall (x j) (R j) :=
        mem_closedBall.mpr hψ_rad
      have heqv : dist (f j (ψ j ⟨h_t, hh_t⟩ • x j)) (h_t • y₀) < ε j := by
        have h1 := hψ_eqv (x j) hx_in hψx_in
        rw [hfxj] at h1
        exact h1
      have hd := abs_lt.mp (hdistj (ψ j ⟨h_t, hh_t⟩ • x j) hψx_in (x j) hx_in)
      rw [hfxj] at hd
      have htri := dist_triangle (f j (ψ j ⟨h_t, hh_t⟩ • x j)) (h_t • y₀) y₀
      rw [dist_comm (x j)]
      change dist (ψ j ⟨h_t, hh_t⟩ • x j) (x j) ≤ dist (h_t • y₀) y₀ + 2
      linarith
    let γ' : Metric.MetricUltralimit X x ω ≃ᵢ Metric.MetricUltralimit X x ω :=
      Metric.ultralimitIsom (fun j ↦ (ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j)) hψ_adm.2
    have hγ'_mem : γ' ∈ Metric.ultralimitIsomGroup Γ x ω := ⟨_, hψ_adm, rfl⟩
    suffices hγ_eq : γ = γ' by
      exact hγ_eq ▸ hγ'_mem
    ext u
    refine Φ.injective ?_
    have hlhs : Φ (γ u) = h_t (Φ u) := by
      simp [h_t]
    rw [hlhs]
    refine Quotient.inductionOn u fun ySeq ↦ ?_
    change h_t (Φ (Metric.ultralimitMk ySeq.1 ySeq.2)) =
      Φ (γ' (Metric.ultralimitMk ySeq.1 ySeq.2))
    symm
    obtain ⟨My, hMy⟩ := ySeq.2
    obtain ⟨Mg, hMg⟩ := hψ_adm.2
    have hlim_u := tendsto_ultralimitIsometryEquivOfFamily_mk hR_top hε_zero hf_ev ySeq.1 ySeq.2
    have hlim_hu : Tendsto (fun j ↦ h_t (f j (ySeq.1 j))) (ω : Filter ℕ)
        (𝓝 (h_t (Φ (Metric.ultralimitMk ySeq.1 ySeq.2)))) :=
      (h_t.continuous.tendsto _).comp hlim_u
    have hψy_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ),
        dist ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (ySeq.1 j)) (x j) ≤ M := by
      refine ⟨My + Mg, ?_⟩
      filter_upwards [hMy, hMg] with j hjy hjg
      calc dist ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (ySeq.1 j)) (x j)
          ≤ dist ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (ySeq.1 j))
              ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (x j)) +
            dist ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (x j)) (x j) := dist_triangle _ _ _
        _ = dist (ySeq.1 j) (x j) + dist (x j) ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (x j)) := by
            rw [IsometryEquiv.dist_eq, dist_comm (x j)]
        _ ≤ My + Mg := add_le_add hjy hjg
    have hlim_γ' := tendsto_ultralimitIsometryEquivOfFamily_mk hR_top hε_zero hf_ev
      (fun j ↦ (ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (ySeq.1 j)) hψy_bdd
    have hdiff : Tendsto (fun j ↦
        dist (f j ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (ySeq.1 j))) (h_t (f j (ySeq.1 j))))
        (ω : Filter ℕ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set Bnd : ℝ := max (My + Mg) (dist (h_t • y₀) y₀ + 2)
      filter_upwards [hev, hMy, hMg, hR_top.eventually (eventually_ge_atTop Bnd),
        hε_zero.eventually (gt_mem_nhds (lt_min hδ one_pos))] with j hj hjy hjg hjR hjε
      change ε j < min δ 1 at hjε
      have hjε_δ : ε j < δ := hjε.trans_le (min_le_left _ _)
      have hjε_1 : ε j < 1 := hjε.trans_le (min_le_right _ _)
      have hBnd_y : My ≤ R j := by
        have : My + Mg ≤ Bnd := le_max_left _ _
        have : 0 ≤ Mg := dist_nonneg.trans hjg
        linarith
      have hBnd_ψy : My + Mg ≤ R j := (le_max_left _ _).trans hjR
      have hh_sub : dist ((⟨h_t, hh_t⟩ : Λ) • y₀) y₀ ≤ R j - ε j := by
        have : dist (h_t • y₀) y₀ + 2 ≤ Bnd := le_max_right _ _
        change dist (h_t • y₀) y₀ ≤ R j - ε j
        linarith
      have hy_in : ySeq.1 j ∈ closedBall (x j) (R j) := mem_closedBall.mpr (hjy.trans hBnd_y)
      have hψy_in : ψ j ⟨h_t, hh_t⟩ • ySeq.1 j ∈ closedBall (x j) (R j) := by
        rw [mem_closedBall]
        calc dist (ψ j ⟨h_t, hh_t⟩ • ySeq.1 j) (x j)
            ≤ dist (ψ j ⟨h_t, hh_t⟩ • ySeq.1 j) (ψ j ⟨h_t, hh_t⟩ • x j) +
                dist (ψ j ⟨h_t, hh_t⟩ • x j) (x j) := dist_triangle _ _ _
          _ = dist (ySeq.1 j) (x j) + dist (x j) ((ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (x j)) := by
              rw [dist_smul, dist_comm (ψ j ⟨h_t, hh_t⟩ • x j) (x j)]
              rfl
          _ ≤ R j := (add_le_add hjy hjg).trans hBnd_ψy
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact ((hj.2.2.2 ⟨h_t, hh_t⟩ hh_sub).2 (ySeq.1 j) hy_in hψy_in).trans hjε_δ
    have heq_lim : Φ (Metric.ultralimitMk (fun j ↦ (ψ j ⟨h_t, hh_t⟩ : X j ≃ᵢ X j) (ySeq.1 j))
        hψy_bdd) = h_t (Φ (Metric.ultralimitMk ySeq.1 ySeq.2)) :=
      dist_eq_zero.mp (tendsto_nhds_unique (hlim_γ'.dist hlim_hu) hdiff)
    simpa [γ'] using heq_lim
  · rintro ⟨g, hg_adm, rfl⟩
    let hg_in : ∀ j, g j ∈ Γ j := hg_adm.1
    obtain ⟨Mg, hMg⟩ := hg_adm.2
    set Bnd : ℝ := max Mg 0 + 2
    have hK : IsCompact {h : Λ | dist (h • y₀) y₀ ≤ Bnd} :=
      IsometryEquiv.isCompact_closedBall_smul_of_isClosed hΛ y₀ Bnd
    have hφ_in_K : {h : Λ | dist (h • y₀) y₀ ≤ Bnd} ∈
        ω.map (fun j ↦ φ j ⟨g j, hg_in j⟩) := by
      refine mem_map.mpr ?_
      filter_upwards [hev, hMg, hR_top.eventually (eventually_ge_atTop (max Mg 0)),
        hε_zero.eventually (gt_mem_nhds one_pos)] with j hj hjg hjR hjε
      obtain ⟨_, hfj, hφj, _⟩ := hj
      obtain ⟨hfxj, hdistj, _⟩ := isPointedGHApprox_iff.mp hfj
      change ε j < 1 at hjε
      have hgx_rad : dist ((⟨g j, hg_in j⟩ : Γ j) • x j) (x j) ≤ R j := by
        change dist (g j (x j)) (x j) ≤ R j
        rw [dist_comm]
        exact (hjg.trans (le_max_left Mg 0)).trans hjR
      have hx_in : x j ∈ closedBall (x j) (R j) :=
        mem_closedBall_self ((le_max_right Mg 0).trans hjR)
      have hgx_in : (⟨g j, hg_in j⟩ : Γ j) • x j ∈ closedBall (x j) (R j) :=
        mem_closedBall.mpr hgx_rad
      have heqv := hφj ⟨g j, hg_in j⟩ hgx_rad (x j) hx_in hgx_in
      rw [hfxj] at heqv
      have hd := abs_lt.mp (hdistj ((⟨g j, hg_in j⟩ : Γ j) • x j) hgx_in (x j) hx_in)
      rw [hfxj] at hd
      have htri := dist_triangle (φ j ⟨g j, hg_in j⟩ • y₀)
        (f j ((⟨g j, hg_in j⟩ : Γ j) • x j)) y₀
      rw [dist_comm (φ j ⟨g j, hg_in j⟩ • y₀) (f j ((⟨g j, hg_in j⟩ : Γ j) • x j))] at htri
      have hgj_le : dist ((⟨g j, hg_in j⟩ : Γ j) • x j) (x j) ≤ max Mg 0 := by
        change dist (g j (x j)) (x j) ≤ max Mg 0
        rw [dist_comm]
        exact hjg.trans (le_max_left Mg 0)
      rw [mem_preimage]
      change dist (φ j ⟨g j, hg_in j⟩ • y₀) y₀ ≤ Bnd
      linarith
    obtain ⟨h_lim, -, hh_lim⟩ := hK.ultrafilter_le_nhds' _ hφ_in_K
    suffices hconj_eq : IsometryEquiv.conjMulEquiv Φ (Metric.ultralimitIsom g hg_adm.2) =
        (h_lim : Y ≃ᵢ Y) by
      rw [hconj_eq]
      exact h_lim.2
    ext q
    obtain ⟨u, rfl⟩ := Φ.surjective q
    have hconj_u : IsometryEquiv.conjMulEquiv Φ (Metric.ultralimitIsom g hg_adm.2) (Φ u) =
        Φ (Metric.ultralimitIsom g hg_adm.2 u) := by
      simp
    rw [hconj_u]
    refine Quotient.inductionOn u fun ySeq ↦ ?_
    change Φ (Metric.ultralimitIsom g hg_adm.2 (Metric.ultralimitMk ySeq.1 ySeq.2)) =
      (h_lim : Y ≃ᵢ Y) (Φ (Metric.ultralimitMk ySeq.1 ySeq.2))
    rw [Metric.ultralimitIsom_mk]
    obtain ⟨My, hMy⟩ := ySeq.2
    have hgy_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (g j (ySeq.1 j)) (x j) ≤ M :=
      Metric.isBoundedIsomSeq_apply_bdd hg_adm.2 ySeq.2
    have hlim_gy := tendsto_ultralimitIsometryEquivOfFamily_mk hR_top hε_zero hf_ev
      (fun j ↦ g j (ySeq.1 j)) hgy_bdd
    have hlim_y := tendsto_ultralimitIsometryEquivOfFamily_mk hR_top hε_zero hf_ev
      ySeq.1 ySeq.2
    have hlim_φfy : Tendsto (fun j ↦ (φ j ⟨g j, hg_in j⟩ : Y ≃ᵢ Y) (f j (ySeq.1 j)))
        (ω : Filter ℕ) (𝓝 ((h_lim : Y ≃ᵢ Y) (Φ (Metric.ultralimitMk ySeq.1 ySeq.2)))) := by
      have hval : Tendsto (fun j ↦ (φ j ⟨g j, hg_in j⟩ : Y ≃ᵢ Y)) (ω : Filter ℕ)
          (𝓝 (h_lim : Y ≃ᵢ Y)) := continuous_subtype_val.tendsto h_lim |>.comp hh_lim
      exact hval.smul hlim_y
    have hdiff : Tendsto (fun j ↦
        dist (f j (g j (ySeq.1 j))) ((φ j ⟨g j, hg_in j⟩ : Y ≃ᵢ Y) (f j (ySeq.1 j))))
        (ω : Filter ℕ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set Rad : ℝ := max My 0 + max Mg 0
      filter_upwards [hev, hMy, hMg, hR_top.eventually (eventually_ge_atTop Rad),
        hε_zero.eventually (gt_mem_nhds hδ)] with j hj hjy hjg hjR hjε
      have hgx_rad : dist ((⟨g j, hg_in j⟩ : Γ j) • x j) (x j) ≤ R j := by
        change dist (g j (x j)) (x j) ≤ R j
        rw [dist_comm]
        have : Mg ≤ Rad := (le_max_left Mg 0).trans (le_add_of_nonneg_left (le_max_right My 0))
        exact hjg.trans (this.trans hjR)
      have hy_in : ySeq.1 j ∈ closedBall (x j) (R j) := by
        rw [mem_closedBall]
        have : My ≤ Rad := (le_max_left My 0).trans (le_add_of_nonneg_right (le_max_right Mg 0))
        exact hjy.trans (this.trans hjR)
      have hgy_in : (⟨g j, hg_in j⟩ : Γ j) • ySeq.1 j ∈ closedBall (x j) (R j) := by
        rw [mem_closedBall]
        calc dist ((⟨g j, hg_in j⟩ : Γ j) • ySeq.1 j) (x j)
            ≤ dist (g j (ySeq.1 j)) (g j (x j)) + dist (g j (x j)) (x j) := dist_triangle _ _ _
          _ = dist (ySeq.1 j) (x j) + dist (x j) (g j (x j)) := by
              rw [IsometryEquiv.dist_eq, dist_comm (x j)]
          _ ≤ Rad := add_le_add (hjy.trans (le_max_left My 0)) (hjg.trans (le_max_left Mg 0))
          _ ≤ R j := hjR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact (hj.2.2.1 ⟨g j, hg_in j⟩ hgx_rad (ySeq.1 j) hy_in hgy_in).trans hjε
    exact dist_eq_zero.mp (tendsto_nhds_unique (hlim_gy.dist hlim_φfy) hdiff)

/-- **Eventual approximations along `ω` (`Prop 4.4(2)`)**: if `MetricUltralimit X x ω` is proper,
then for every `ε > 0`, `ω`-almost every index `j` admits an `ε`-equivariant pointed
Gromov–Hausdorff approximation from `(Γ j, X j, x j)` to
`(ultralimitIsomGroup Γ x ω, MetricUltralimit X x ω, ultralimitBasepoint X x ω)`. -/
theorem eventually_exists_isEquivPointedGHApprox_ultralimit
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j))
    (x : ∀ j, X j) {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    [ProperSpace (Metric.MetricUltralimit X x ω)] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in (ω : Filter ℕ),
      ∃ f φ ψ, IsEquivPointedGHApprox ε (Γ j) (x j) (Metric.ultralimitIsomGroup Γ x ω)
        (Metric.ultralimitBasepoint X x ω) f φ ψ := by
  classical
  let Xω := Metric.MetricUltralimit X x ω
  let xω : Xω := Metric.ultralimitBasepoint X x ω
  let Γω : Subgroup (Xω ≃ᵢ Xω) := Metric.ultralimitIsomGroup Γ x ω
  have hΓω_closed : IsClosed (Γω : Set (Xω ≃ᵢ Xω)) :=
    Metric.isClosed_ultralimitIsomGroup Γ x hω
  set R : ℝ := 1 / ε
  have hR_pos : 0 < R := one_div_pos.mpr hε
  let δ : ℝ := ε / 8
  have hδ_eq : δ = ε / 8 := rfl
  have hδ_pos : 0 < δ := by positivity
  -- Step 1: Finite δ-net `Fpts` of `closedBall xω R` containing `xω`, with sequence reps `yRep`.
  obtain ⟨Fpts_pre, -, ht_cov⟩ :=
    (isCompact_closedBall xω R).elim_nhds_subcover (fun p ↦ ball p δ)
      (fun p _ ↦ Metric.ball_mem_nhds p hδ_pos)
  let Fpts : Finset Xω := insert xω Fpts_pre
  have hFpts_xω : xω ∈ Fpts := Finset.mem_insert_self xω _
  have hFpts_cov : ∀ u ∈ closedBall xω R, ∃ p ∈ Fpts, dist u p < δ := fun u hu ↦ by
    obtain ⟨p, hp_mem, hup⟩ := mem_iUnion₂.mp (ht_cov hu)
    exact ⟨p, Finset.mem_insert_of_mem hp_mem, mem_ball.mp hup⟩
  have hy_ex : ∀ p : Xω, ∃ (y : ∀ j, X j) (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ),
      dist (y j) (x j) ≤ M),
      (p = xω → y = x) ∧ Metric.ultralimitMk y hy = p := fun p ↦ by
    by_cases hp : p = xω
    · subst hp
      exact ⟨x, ⟨0, Eventually.of_forall fun _ ↦ by simp⟩, fun _ ↦ rfl, rfl⟩
    · refine Quotient.inductionOn p (fun s hs ↦ ⟨s.1, s.2, fun h' ↦ False.elim (hs h'), rfl⟩) hp
  choose yRep hyRep_bdd hyRep_base hyRep_mk using hy_ex
  have hy_pair : ∀ᶠ j in (ω : Filter ℕ), ∀ p₁ ∈ Fpts, ∀ p₂ ∈ Fpts,
      |dist (yRep p₁ j) (yRep p₂ j) - dist p₁ p₂| < δ := by
    refine Fpts.finite_toSet.eventually_all.mpr fun p₁ _ ↦
      Fpts.finite_toSet.eventually_all.mpr fun p₂ _ ↦ ?_
    have hlim := Metric.tendsto_dist_ultralimitMk (yRep p₁) (yRep p₂) (hyRep_bdd p₁) (hyRep_bdd p₂)
    rw [hyRep_mk p₁, hyRep_mk p₂] at hlim
    simpa only [Real.dist_eq] using hlim.eventually (Metric.ball_mem_nhds _ hδ_pos)
  -- Step 2: Claim 1 — eventually every `z ∈ closedBall (x j) R` is `< 2 * δ` from some `yRep p j`.
  have hcov_ev : ∀ᶠ j in (ω : Filter ℕ),
      ∀ z ∈ closedBall (x j) R, ∃ p ∈ Fpts, dist z (yRep p j) < 2 * δ := by
    by_contra hnot
    have hbad : {j : ℕ | ∃ z ∈ closedBall (x j) R, ∀ p ∈ Fpts, 2 * δ ≤ dist z (yRep p j)} ∈
        (ω : Filter ℕ) := by
      have hc : {j : ℕ | ∀ z ∈ closedBall (x j) R, ∃ p ∈ Fpts, dist z (yRep p j) < 2 * δ}ᶜ ∈
          (ω : Filter ℕ) := ω.compl_mem_iff_notMem.mpr hnot
      refine mem_of_superset hc fun j hj ↦ ?_
      change ¬ ∀ z ∈ closedBall (x j) R, ∃ p ∈ Fpts, dist z (yRep p j) < 2 * δ at hj
      push Not at hj
      exact hj
    have hex_z : ∀ j : ℕ, ∃ z : X j,
        (∃ w ∈ closedBall (x j) R, ∀ p ∈ Fpts, 2 * δ ≤ dist w (yRep p j)) →
          dist z (x j) ≤ R ∧ ∀ p ∈ Fpts, 2 * δ ≤ dist z (yRep p j) := fun j ↦ by
      by_cases hj : ∃ w ∈ closedBall (x j) R, ∀ p ∈ Fpts, 2 * δ ≤ dist w (yRep p j)
      · obtain ⟨w, hwR, hwp⟩ := hj
        exact ⟨w, fun _ ↦ ⟨mem_closedBall.mp hwR, hwp⟩⟩
      · exact ⟨x j, fun h' ↦ False.elim (hj h')⟩
    choose zBad hzBad using hex_z
    have hz_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (zBad j) (x j) ≤ M := by
      refine ⟨R, ?_⟩
      filter_upwards [hbad] with j hj
      exact (hzBad j hj).1
    let uBad : Xω := Metric.ultralimitMk zBad hz_bdd
    have hu_in : uBad ∈ closedBall xω R := by
      rw [mem_closedBall]
      refine Metric.dist_ultralimitMk_le_of_eventually hz_bdd
        ⟨0, Eventually.of_forall fun _ ↦ by simp⟩ ?_
      filter_upwards [hbad] with j hj
      exact (hzBad j hj).1
    obtain ⟨p₀, hp₀_mem, hup₀⟩ := hFpts_cov uBad hu_in
    have hge : 2 * δ ≤ dist uBad p₀ := by
      rw [← hyRep_mk p₀]
      have hlim := Metric.tendsto_dist_ultralimitMk zBad (yRep p₀) hz_bdd (hyRep_bdd p₀)
      refine ge_of_tendsto hlim ?_
      filter_upwards [hbad] with j hj
      exact (hzBad j hj).2 p₀ hp₀_mem
    linarith
  have hf_choice : ∀ (j : ℕ) (z : X j), ∃ p : Xω,
      p ∈ Fpts ∧ (z = x j → p = xω) ∧
      ((∃ q ∈ Fpts, dist z (yRep q j) < 2 * δ) → dist z (yRep p j) < 2 * δ) := fun j z ↦ by
    by_cases hzx : z = x j
    · subst hzx
      refine ⟨xω, hFpts_xω, fun _ ↦ rfl, fun _ ↦ ?_⟩
      rw [hyRep_base xω rfl, dist_self]
      positivity
    · by_cases hex : ∃ q ∈ Fpts, dist z (yRep q j) < 2 * δ
      · obtain ⟨q, hq_mem, hqz⟩ := hex
        exact ⟨q, hq_mem, fun h' ↦ False.elim (hzx h'), fun _ ↦ hqz⟩
      · exact ⟨xω, hFpts_xω, fun h' ↦ False.elim (hzx h'), fun h' ↦ False.elim (hex h')⟩
  choose f hf_in hf_base hf_close using hf_choice
  have hf_pgh_ev : ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox R ε (x j) xω (f j) := by
    filter_upwards [hy_pair, hcov_ev] with j hpair hcov
    refine isPointedGHApprox_iff.mpr ⟨hf_base j (x j) rfl, fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun w hw ↦ ?_⟩
    · have hc₁ : dist z₁ (yRep (f j z₁) j) < 2 * δ := hf_close j z₁ (hcov z₁ hz₁)
      have hc₂ : dist z₂ (yRep (f j z₂) j) < 2 * δ := hf_close j z₂ (hcov z₂ hz₂)
      have hp := abs_lt.mp (hpair (f j z₁) (hf_in j z₁) (f j z₂) (hf_in j z₂))
      have ht₁ := dist_triangle4 z₁ (yRep (f j z₁) j) (yRep (f j z₂) j) z₂
      have ht₂ := dist_triangle4 (yRep (f j z₁) j) z₁ z₂ (yRep (f j z₂) j)
      rw [dist_comm (yRep (f j z₂) j) z₂] at ht₁
      rw [dist_comm (yRep (f j z₁) j) z₁] at ht₂
      rw [abs_lt]
      exact ⟨by linarith [hδ_eq], by linarith [hδ_eq]⟩
    · have hw_R : w ∈ closedBall xω R :=
        mem_closedBall.mpr ((mem_closedBall.mp hw).trans (by linarith))
      obtain ⟨p, hp_mem, hwp⟩ := hFpts_cov w hw_R
      have hpx : |dist (yRep p j) (x j) - dist p xω| < δ := by
        simpa only [hyRep_base xω rfl] using hpair p hp_mem xω hFpts_xω
      have hd_px := abs_lt.mp hpx
      have htri_p := dist_triangle p w xω
      rw [dist_comm p w] at htri_p
      have hyp_R : yRep p j ∈ closedBall (x j) R :=
        mem_closedBall.mpr (by linarith [mem_closedBall.mp hw, hδ_eq])
      refine ⟨yRep p j, hyp_R, ?_⟩
      have hc_yp : dist (yRep p j) (yRep (f j (yRep p j)) j) < 2 * δ :=
        hf_close j (yRep p j) (hcov (yRep p j) hyp_R)
      have hp_fp := abs_lt.mp (hpair p hp_mem (f j (yRep p j)) (hf_in j (yRep p j)))
      have htri_fw := dist_triangle (f j (yRep p j)) p w
      rw [dist_comm (f j (yRep p j)) p, dist_comm p w] at htri_fw
      linarith [hδ_eq]
  -- Step 3: Claim 2 — `φ j` existence eventually along `ω` by finite pigeonhole on `Fpts × Fpts`!
  have hφ_ev : ∀ᶠ j in (ω : Filter ℕ), ∀ g : Γ j, dist (g • x j) (x j) ≤ R →
      ∃ γ : Γω, ∀ z ∈ closedBall (x j) R, g • z ∈ closedBall (x j) R →
        dist (f j (g • z)) (γ • f j z) < ε := by
    by_contra hnot
    have hbad : {j : ℕ |
        (∀ z ∈ closedBall (x j) R, ∃ p ∈ Fpts, dist z (yRep p j) < 2 * δ) ∧
        ∃ g : Γ j, dist (g • x j) (x j) ≤ R ∧ ∀ γ : Γω, ∃ z ∈ closedBall (x j) R,
          g • z ∈ closedBall (x j) R ∧ ε ≤ dist (f j (g • z)) (γ • f j z)} ∈ (ω : Filter ℕ) := by
      have hc : {j : ℕ | ∀ g : Γ j, dist (g • x j) (x j) ≤ R →
          ∃ γ : Γω, ∀ z ∈ closedBall (x j) R, g • z ∈ closedBall (x j) R →
            dist (f j (g • z)) (γ • f j z) < ε}ᶜ ∈ (ω : Filter ℕ) :=
        ω.compl_mem_iff_notMem.mpr hnot
      filter_upwards [hcov_ev, hc] with j hj₁ hj₂
      refine ⟨hj₁, ?_⟩
      change ¬ ∀ g : Γ j, dist (g • x j) (x j) ≤ R →
        ∃ γ : Γω, ∀ z ∈ closedBall (x j) R, g • z ∈ closedBall (x j) R →
          dist (f j (g • z)) (γ • f j z) < ε at hj₂
      push Not at hj₂
      exact hj₂
    have hex_g : ∀ j : ℕ, ∃ g : Γ j,
        (∃ g' : Γ j, dist (g' • x j) (x j) ≤ R ∧ ∀ γ : Γω, ∃ z ∈ closedBall (x j) R,
          g' • z ∈ closedBall (x j) R ∧ ε ≤ dist (f j (g' • z)) (γ • f j z)) →
          dist (g • x j) (x j) ≤ R ∧ ∀ γ : Γω, ∃ z ∈ closedBall (x j) R,
            g • z ∈ closedBall (x j) R ∧ ε ≤ dist (f j (g • z)) (γ • f j z) := fun j ↦ by
      by_cases hj : ∃ g' : Γ j, dist (g' • x j) (x j) ≤ R ∧ ∀ γ : Γω, ∃ z ∈ closedBall (x j) R,
          g' • z ∈ closedBall (x j) R ∧ ε ≤ dist (f j (g' • z)) (γ • f j z)
      · obtain ⟨g', hg'⟩ := hj
        exact ⟨g', fun _ ↦ hg'⟩
      · exact ⟨1, fun h' ↦ False.elim (hj h')⟩
    choose gBad hgBad using hex_g
    have hg_adm : Metric.IsAdmissibleSeq Γ x ω (fun j ↦ (gBad j : X j ≃ᵢ X j)) := by
      refine ⟨fun j ↦ (gBad j).2, R, ?_⟩
      filter_upwards [hbad] with j hj
      rw [dist_comm]
      exact (hgBad j hj.2).1
    let γ₀ : Γω := ⟨Metric.ultralimitIsom (fun j ↦ (gBad j : X j ≃ᵢ X j)) hg_adm.2, _, hg_adm, rfl⟩
    have hex_z : ∀ j : ℕ, ∃ z : X j,
        (∃ w ∈ closedBall (x j) R, gBad j • w ∈ closedBall (x j) R ∧
          ε ≤ dist (f j (gBad j • w)) (γ₀ • f j w)) →
          z ∈ closedBall (x j) R ∧ gBad j • z ∈ closedBall (x j) R ∧
            ε ≤ dist (f j (gBad j • z)) (γ₀ • f j z) := fun j ↦ by
      by_cases hj : ∃ w ∈ closedBall (x j) R, gBad j • w ∈ closedBall (x j) R ∧
          ε ≤ dist (f j (gBad j • w)) (γ₀ • f j w)
      · obtain ⟨w, hw⟩ := hj
        exact ⟨w, fun _ ↦ hw⟩
      · exact ⟨x j, fun h' ↦ False.elim (hj h')⟩
    choose zBad hzBad using hex_z
    let Pset : Finset (Xω × Xω) := Fpts ×ˢ Fpts
    have hunion : (⋃ pq ∈ (Pset : Set (Xω × Xω)),
        {j : ℕ | (∀ z ∈ closedBall (x j) R, ∃ p ∈ Fpts, dist z (yRep p j) < 2 * δ) ∧
          zBad j ∈ closedBall (x j) R ∧ gBad j • zBad j ∈ closedBall (x j) R ∧
          ε ≤ dist (f j (gBad j • zBad j)) (γ₀ • f j (zBad j)) ∧
          f j (zBad j) = pq.1 ∧ f j (gBad j • zBad j) = pq.2}) ∈ (ω : Filter ℕ) := by
      refine mem_of_superset hbad fun j hj ↦ ?_
      obtain ⟨hz_in, hgz_in, hge_ε⟩ := hzBad j ((hgBad j hj.2).2 γ₀)
      refine mem_iUnion₂.mpr ⟨(f j (zBad j), f j (gBad j • zBad j)),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hf_in j _, hf_in j _⟩),
        hj.1, hz_in, hgz_in, hge_ε, rfl, rfl⟩
    obtain ⟨⟨p₁, p₂⟩, -, hpq_mem⟩ :=
      (ω.finite_biUnion_mem_iff Pset.finite_toSet).mp hunion
    have hgy_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ),
        dist ((gBad j : X j ≃ᵢ X j) (yRep p₁ j)) (x j) ≤ M :=
      Metric.isBoundedIsomSeq_apply_bdd hg_adm.2 (hyRep_bdd p₁)
    have hdist_le : dist (γ₀ • p₁) p₂ ≤ 4 * δ := by
      have heq_p₁ : γ₀ • p₁ =
          Metric.ultralimitMk (fun j ↦ (gBad j : X j ≃ᵢ X j) (yRep p₁ j)) hgy_bdd := by
        change Metric.ultralimitIsom (fun j ↦ (gBad j : X j ≃ᵢ X j)) hg_adm.2 p₁ = _
        conv_lhs => rw [← hyRep_mk p₁]
        exact Metric.ultralimitIsom_mk _ _ _ _
      rw [heq_p₁, ← hyRep_mk p₂]
      refine Metric.dist_ultralimitMk_le_of_eventually hgy_bdd (hyRep_bdd p₂) ?_
      filter_upwards [hpq_mem] with j ⟨hj_cov, hz_in, hgz_in, _, hp₁_eq, hp₂_eq⟩
      have hc₁ : dist (zBad j) (yRep p₁ j) < 2 * δ := by
        rw [← hp₁_eq]
        exact hf_close j (zBad j) (hj_cov (zBad j) hz_in)
      have hc₂ : dist (gBad j • zBad j) (yRep p₂ j) < 2 * δ := by
        rw [← hp₂_eq]
        exact hf_close j (gBad j • zBad j) (hj_cov (gBad j • zBad j) hgz_in)
      have hc₁' : dist ((gBad j : X j ≃ᵢ X j) (zBad j))
          ((gBad j : X j ≃ᵢ X j) (yRep p₁ j)) < 2 * δ := by
        simpa only [IsometryEquiv.dist_eq] using hc₁
      have htri := dist_triangle ((gBad j : X j ≃ᵢ X j) (yRep p₁ j))
        ((gBad j : X j ≃ᵢ X j) (zBad j)) (yRep p₂ j)
      rw [dist_comm ((gBad j : X j ≃ᵢ X j) (yRep p₁ j))
        ((gBad j : X j ≃ᵢ X j) (zBad j))] at htri
      change dist ((gBad j : X j ≃ᵢ X j) (zBad j)) (yRep p₂ j) < 2 * δ at hc₂
      linarith
    obtain ⟨j₀, _, _, _, hge_ε, hp₁_eq, hp₂_eq⟩ := Filter.nonempty_of_mem hpq_mem
    dsimp only at hp₁_eq hp₂_eq
    rw [hp₁_eq, hp₂_eq, dist_comm] at hge_ε
    linarith [hδ_eq]
  -- Step 4: Claim 3 — `ψ j` existence along `ω` by compactness of `{γ : Γω | ... ≤ R - ε}`.
  have hψ_ev : ∀ᶠ j in (ω : Filter ℕ), ∃ ψ : Γω → Γ j,
      ∀ γ : Γω, dist (γ • xω) xω ≤ R - ε →
        dist (ψ γ • x j) (x j) ≤ R ∧
        ∀ z ∈ closedBall (x j) R, ψ γ • z ∈ closedBall (x j) R →
          dist (f j (ψ γ • z)) (γ • f j z) < ε := by
    by_cases hRe : R - ε < 0
    · refine Eventually.of_forall fun j ↦ ⟨fun _ ↦ 1, fun γ hγ ↦ ?_⟩
      exfalso
      linarith [dist_nonneg (x := γ • xω) (y := xω)]
    · push Not at hRe
      let KG : Set Γω := {γ : Γω | dist (γ • xω) xω ≤ R - ε}
      have hKG_comp : IsCompact KG :=
        IsometryEquiv.isCompact_closedBall_smul_of_isClosed hΓω_closed xω (R - ε)
      let U : Γω → Set Γω := fun γ ↦ {γ' : Γω | ∀ p ∈ Fpts, dist (γ' • p) (γ • p) < δ}
      have hU_open : ∀ γ : Γω, IsOpen (U γ) := fun γ ↦ by
        have heq : U γ = ⋂ p ∈ (Fpts : Set Xω), {γ' : Γω | dist (γ' • p) (γ • p) < δ} := by
          ext γ'
          simp [U]
        rw [heq]
        refine Fpts.finite_toSet.isOpen_biInter fun p _ ↦ ?_
        exact isOpen_lt ((continuous_subtype_val.smul continuous_const).dist continuous_const)
          continuous_const
      obtain ⟨Fgrp, hFgrp_sub, hFgrp_cov⟩ :=
        hKG_comp.elim_nhds_subcover U (fun γ _ ↦ (hU_open γ).mem_nhds (by simp [U, hδ_pos]))
      have hFgrp_in_KG : ∀ γ ∈ Fgrp, dist (γ • xω) xω ≤ R - ε :=
        fun γ hγ ↦ hFgrp_sub γ hγ
      have hKG_net : ∀ γ' : Γω, dist (γ' • xω) xω ≤ R - ε →
          ∃ γ ∈ Fgrp, ∀ p ∈ Fpts, dist (γ' • p) (γ • p) < δ := fun γ' hγ' ↦ by
        obtain ⟨γ, hγ_mem, hγ'_in⟩ := mem_iUnion₂.mp (hFgrp_cov hγ')
        exact ⟨γ, hγ_mem, hγ'_in⟩
      have hh_ex : ∀ γ : Γω, ∃ (h : ∀ j, X j ≃ᵢ X j) (hh : Metric.IsAdmissibleSeq Γ x ω h),
          Metric.ultralimitIsom h hh.2 = γ.1 := fun γ ↦ by
        obtain ⟨h, hh, heq⟩ := γ.2
        exact ⟨h, hh, heq.symm⟩
      choose hRep hhRep hhRep_eq using hh_ex
      have hFgrp_rad_ev : ∀ᶠ j in (ω : Filter ℕ),
          ∀ γ ∈ Fgrp, dist (hRep γ j (x j)) (x j) ≤ R := by
        refine Fgrp.finite_toSet.eventually_all.mpr fun γ hγ ↦ ?_
        have hgy_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (hRep γ j (x j)) (x j) ≤ M :=
          Metric.isBoundedIsomSeq_apply_bdd (hhRep γ).2 ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
        have hlim := Metric.tendsto_dist_ultralimitMk (fun j ↦ hRep γ j (x j)) x
          hgy_bdd ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
        have heq_mk : Metric.ultralimitMk (fun j ↦ hRep γ j (x j)) hgy_bdd = γ • xω := by
          have h1 : Metric.ultralimitIsom (hRep γ) (hhRep γ).2 xω = γ • xω := by
            change Metric.ultralimitIsom (hRep γ) (hhRep γ).2 xω = γ.1 xω
            rw [hhRep_eq γ]
          exact (Metric.ultralimitIsom_mk (hRep γ) (hhRep γ).2 x
            ⟨0, Eventually.of_forall fun _ ↦ by simp⟩).symm.trans h1
        have hle_Re : dist (γ • xω) xω ≤ R - ε := hFgrp_in_KG γ hγ
        have hlt_R : dist (Metric.ultralimitMk (fun j ↦ hRep γ j (x j)) hgy_bdd) xω < R := by
          rw [heq_mk]
          linarith
        filter_upwards [hlim.eventually (gt_mem_nhds hlt_R)] with j hj
        exact le_of_lt hj
      have hFgrp_pair_ev : ∀ᶠ j in (ω : Filter ℕ), ∀ γ ∈ Fgrp, ∀ p₁ ∈ Fpts, ∀ p₂ ∈ Fpts,
          |dist (hRep γ j (yRep p₁ j)) (yRep p₂ j) - dist (γ • p₁) p₂| < δ := by
        refine Fgrp.finite_toSet.eventually_all.mpr fun γ _ ↦
          Fpts.finite_toSet.eventually_all.mpr fun p₁ _ ↦
            Fpts.finite_toSet.eventually_all.mpr fun p₂ _ ↦ ?_
        have hgy_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ),
            dist (hRep γ j (yRep p₁ j)) (x j) ≤ M :=
          Metric.isBoundedIsomSeq_apply_bdd (hhRep γ).2 (hyRep_bdd p₁)
        have hlim := Metric.tendsto_dist_ultralimitMk (fun j ↦ hRep γ j (yRep p₁ j))
          (yRep p₂) hgy_bdd (hyRep_bdd p₂)
        have heq_p₁ : Metric.ultralimitMk (fun j ↦ hRep γ j (yRep p₁ j)) hgy_bdd = γ • p₁ := by
          have h1 : Metric.ultralimitIsom (hRep γ) (hhRep γ).2 p₁ = γ • p₁ := by
            change Metric.ultralimitIsom (hRep γ) (hhRep γ).2 p₁ = γ.1 p₁
            rw [hhRep_eq γ]
          have h2 : Metric.ultralimitIsom (hRep γ) (hhRep γ).2 p₁ =
              Metric.ultralimitMk (fun j ↦ hRep γ j (yRep p₁ j)) hgy_bdd := by
            conv_lhs => rw [← hyRep_mk p₁]
            exact Metric.ultralimitIsom_mk _ _ _ _
          exact h2.symm.trans h1
        rw [heq_p₁, hyRep_mk p₂] at hlim
        simpa only [Real.dist_eq] using hlim.eventually (Metric.ball_mem_nhds _ hδ_pos)
      have hγ_pick : ∀ γ' : Γω, ∃ γ : Γω,
          dist (γ' • xω) xω ≤ R - ε → γ ∈ Fgrp ∧ ∀ p ∈ Fpts, dist (γ' • p) (γ • p) < δ :=
        fun γ' ↦ by
          by_cases hγ' : dist (γ' • xω) xω ≤ R - ε
          · obtain ⟨γ, hγ_in, hγ_close⟩ := hKG_net γ' hγ'
            exact ⟨γ, fun _ ↦ ⟨hγ_in, hγ_close⟩⟩
          · exact ⟨1, fun h' ↦ False.elim (hγ' h')⟩
      choose γNear hγNear using hγ_pick
      filter_upwards [hcov_ev, hFgrp_rad_ev, hFgrp_pair_ev] with j hcov hrad hpair
      let ψj : Γω → Γ j := fun γ' ↦ ⟨hRep (γNear γ') j, (hhRep (γNear γ')).1 j⟩
      refine ⟨ψj, fun γ' hγ' ↦ ?_⟩
      obtain ⟨hγ_in, hγ_close⟩ := hγNear γ' hγ'
      refine ⟨hrad (γNear γ') hγ_in, fun z hz hψz ↦ ?_⟩
      let p₁ : Xω := f j z
      let p₂ : Xω := f j (ψj γ' • z)
      have hp₁_in : p₁ ∈ Fpts := hf_in j z
      have hp₂_in : p₂ ∈ Fpts := hf_in j (ψj γ' • z)
      have hc₁ : dist z (yRep p₁ j) < 2 * δ := hf_close j z (hcov z hz)
      have hc₂ : dist (hRep (γNear γ') j z) (yRep p₂ j) < 2 * δ :=
        hf_close j (ψj γ' • z) (hcov (ψj γ' • z) hψz)
      have hc₁' : dist (hRep (γNear γ') j z) (hRep (γNear γ') j (yRep p₁ j)) < 2 * δ := by
        simpa only [IsometryEquiv.dist_eq] using hc₁
      have htri₁ := dist_triangle (hRep (γNear γ') j (yRep p₁ j))
        (hRep (γNear γ') j z) (yRep p₂ j)
      rw [dist_comm (hRep (γNear γ') j (yRep p₁ j)) (hRep (γNear γ') j z)] at htri₁
      have hp_γ := abs_lt.mp (hpair (γNear γ') hγ_in p₁ hp₁_in p₂ hp₂_in)
      have hc_near : dist (γ' • p₁) (γNear γ' • p₁) < δ := hγ_close p₁ hp₁_in
      have htri₂ := dist_triangle p₂ (γNear γ' • p₁) (γ' • p₁)
      rw [dist_comm p₂ (γNear γ' • p₁), dist_comm (γNear γ' • p₁) (γ' • p₁)] at htri₂
      change dist p₂ (γ' • p₁) < ε
      linarith [hδ_eq]
  -- Combine Steps 2, 3, 4 on their intersection!
  filter_upwards [hf_pgh_ev, hφ_ev, hψ_ev] with j hfpgh hφ_ex ⟨ψ, hψ⟩
  have hφ_pick : ∀ g : Γ j, ∃ γ : Γω,
      dist (g • x j) (x j) ≤ R →
        ∀ z ∈ closedBall (x j) R, g • z ∈ closedBall (x j) R →
          dist (f j (g • z)) (γ • f j z) < ε := fun g ↦ by
    by_cases hg : dist (g • x j) (x j) ≤ R
    · obtain ⟨γ, hγ⟩ := hφ_ex g hg
      exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨1, fun h' ↦ False.elim (hg h')⟩
  choose φ hφ using hφ_pick
  exact ⟨f j, φ, ψ, hε, hfpgh, hφ, hψ⟩

/-- **Convergent subsequence extraction (`Prop 4.4(2)`)**: if `ω` is a free ultrafilter on `ℕ` and
`MetricUltralimit X x ω` is proper, there exists a strictly increasing subsequence `k : ℕ → ℕ` such
that `(Γ (k m), X (k m), x (k m))` converges in `TendstoEquivPointedGH` to
`(ultralimitIsomGroup Γ x ω, MetricUltralimit X x ω, ultralimitBasepoint X x ω)`. -/
theorem exists_subseq_tendstoEquivPointedGH_ultralimit
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j))
    (x : ∀ j, X j) {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    [ProperSpace (Metric.MetricUltralimit X x ω)] :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      TendstoEquivPointedGH (fun m ↦ Γ (k m)) (fun m ↦ x (k m))
        (Metric.ultralimitIsomGroup Γ x ω) (Metric.ultralimitBasepoint X x ω) := by
  classical
  let A : ℕ → Set ℕ := fun m ↦
    {j : ℕ | ∃ f φ ψ, IsEquivPointedGHApprox (1 / (2 * ((m : ℝ) + 1))) (Γ j) (x j)
      (Metric.ultralimitIsomGroup Γ x ω) (Metric.ultralimitBasepoint X x ω) f φ ψ}
  have hA_mem : ∀ m : ℕ, A m ∈ (ω : Filter ℕ) := fun m ↦
    eventually_exists_isEquivPointedGHApprox_ultralimit Γ x hω (by positivity)
  have hex_gt : ∀ (m N : ℕ), ∃ j : ℕ, N < j ∧ j ∈ A m := fun m N ↦ by
    have hgt : {j : ℕ | N < j} ∈ (ω : Filter ℕ) := hω.le_atTop (eventually_gt_atTop N)
    exact Filter.nonempty_of_mem (inter_mem hgt (hA_mem m))
  let step : ℕ → ℕ → ℕ := fun m prev ↦ (hex_gt (m + 1) prev).choose
  let k : ℕ → ℕ := fun m ↦ Nat.rec (hex_gt 0 0).choose step m
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
    (hex_gt (m + 1) (k m)).choose_spec.1
  have hk_in : ∀ m : ℕ, k m ∈ A m := fun m ↦ by
    cases m with
    | zero => exact (hex_gt 0 0).choose_spec.2
    | succ n => exact (hex_gt (n + 1) (k n)).choose_spec.2
  refine ⟨k, hk_strict, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop M] with m hm
  obtain ⟨f, φ, ψ, happrox⟩ := hk_in m
  have h2le : 2 * (1 / (2 * ((m : ℝ) + 1))) ≤ ε := by
    have h1 : 2 * (1 / (2 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by
      field_simp
    rw [h1]
    have hm_gt : 1 / ε < (m : ℝ) + 1 := by
      have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    exact (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact ((div_lt_iff₀ hε).mp hm_gt).le)
  exact happrox.mono h2le

/-- Properness transfers across any `IsometryEquiv`. -/
private theorem properSpace_of_isometryEquiv {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [ProperSpace B] (F : A ≃ᵢ B) : ProperSpace A := by
  refine ⟨fun a r ↦ ?_⟩
  have heq : closedBall a r = F.symm '' closedBall (F a) r := by
    ext z
    simp only [mem_closedBall, mem_image]
    refine ⟨fun hz ↦ ⟨F z, by rwa [F.dist_eq], F.symm_apply_apply z⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simpa only [← F.dist_eq, F.apply_symm_apply] using hw
  rw [heq]
  exact (isCompact_closedBall (F a) r).image F.symm.continuous

/-- **Full Equivariant Ultralimit Equivalence (`Prop 4.4`)**: for any sequence `(Γ j, X j, x j)` of
isometric actions on pointed pseudometric spaces and any proper pointed metric space `(Y, y₀)` with
closed subgroup `Λ ≤ (Y ≃ᵢ Y)`, `TendstoEquivPointedGH Γ x Λ y₀` holds if and only if for every
free ultrafilter `ω` on `ℕ`, `(ultralimitIsomGroup Γ x ω, MetricUltralimit X x ω,
ultralimitBasepoint X x ω)` is pointedly equivariantly isometric to `(Λ, Y, y₀)`. -/
theorem tendstoEquivPointedGH_iff_forall_ultrafilter
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j))
    (x : ∀ j, X j) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {Λ : Subgroup (Y ≃ᵢ Y)} (hΛ : IsClosed (Λ : Set (Y ≃ᵢ Y))) (y₀ : Y) :
    TendstoEquivPointedGH Γ x Λ y₀ ↔
      ∀ ω : Ultrafilter ℕ, ω.IsFree →
        ∃ Φ : Metric.MetricUltralimit X x ω ≃ᵢ Y,
          Metric.IsPointedEquivIsometry (Metric.ultralimitIsomGroup Γ x ω)
            (Metric.ultralimitBasepoint X x ω) Λ y₀ Φ := by
  refine ⟨fun h ω hω ↦ h.exists_isPointedEquivIsometry_ultralimit hΛ hω, fun hall ↦ ?_⟩
  by_contra hnot
  rw [tendstoEquivPointedGH_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let S : Set ℕ := {j : ℕ | ¬ ∃ f φ ψ, IsEquivPointedGHApprox ε (Γ j) (x j) Λ y₀ f φ ψ}
  have hS_inf : S.Infinite := by
    rw [Set.infinite_iff_frequently_cofinite, Nat.cofinite_eq_atTop]
    refine hfreq.mono fun j hj ⟨f, φ, ψ, happrox⟩ ↦ hj f φ ψ happrox
  have hne : Filter.NeBot (Filter.cofinite ⊓ Filter.principal S) :=
    hS_inf.cofinite_inf_principal_neBot
  let ω : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal S)
  have hle : (ω : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal S :=
    Ultrafilter.of_le (Filter.cofinite ⊓ Filter.principal S)
  have hω_free : ω.IsFree := (Ultrafilter.isFree_iff ω).mpr (hle.trans inf_le_left)
  have hS_mem : S ∈ (ω : Filter ℕ) :=
    (hle.trans inf_le_right) (Filter.mem_principal_self S)
  obtain ⟨Φ, hΦ⟩ := hall ω hω_free
  have hprop : ProperSpace (Metric.MetricUltralimit X x ω) := properSpace_of_isometryEquiv Φ
  have hev := @eventually_exists_isEquivPointedGHApprox_ultralimit X _ Γ x ω hω_free hprop
    (ε / 6) (by positivity)
  have hiso_approx := isEquivPointedGHApprox_of_isPointedEquivIsometry (ε := ε / 6)
    (by positivity) hΦ
  obtain ⟨j₀, hjS, ⟨f₁, φ₁, ψ₁, hj₁⟩⟩ := Filter.nonempty_of_mem (inter_mem hS_mem hev)
  obtain ⟨f, φ, ψ, hcomp⟩ := hj₁.comp hiso_approx
  have h36 : 3 * (ε / 6 + ε / 6) = ε := by ring
  rw [h36] at hcomp
  exact hjS ⟨f, φ, ψ, hcomp⟩

end UltralimitEquivalence

/-! ### Gromov–Hausdorff Convergence of Cocompact Orbit Quotients (`Lemma 4.6`) -/

section QuotientConvergence

/-- Uniform `D₀`-cocompactness passes from `(Γ j, X j)` along `TendstoEquivPointedGH` to any proper
limit `(Λ, Y)` with `Λ` closed in `Y ≃ᵢ Y`. -/
theorem TendstoEquivPointedGH.isCocompactWith_limit
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)}
    {x : ∀ j, X j} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {Λ : Subgroup (Y ≃ᵢ Y)} {y₀ : Y} {D₀ : ℝ}
    (hΛ : IsClosed (Λ : Set (Y ≃ᵢ Y))) (h : TendstoEquivPointedGH Γ x Λ y₀)
    (hcoc : ∀ᶠ j in atTop, MulAction.IsCocompactWith D₀ (Γ j) (X j)) :
    MulAction.IsCocompactWith D₀ Λ Y := by
  let ω : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hω : ω.IsFree := Ultrafilter.isFree_hyperfilter ℕ
  have hcoc_ω : MulAction.IsCocompactWith D₀ (Metric.ultralimitIsomGroup Γ x ω)
      (Metric.MetricUltralimit X x ω) :=
    Metric.isCocompactWith_ultralimitIsomGroup (x := x) (hω.le_atTop hcoc)
  obtain ⟨Φ, _, hΦ_eqv⟩ := h.exists_isPointedEquivIsometry_ultralimit hΛ hω
  rw [MulAction.isCocompactWith_iff]
  intro p q
  obtain ⟨u, rfl⟩ := Φ.surjective p
  obtain ⟨v, rfl⟩ := Φ.surjective q
  obtain ⟨γ, hγ⟩ := hcoc_ω u v
  refine ⟨hΦ_eqv.mulEquiv γ, ?_⟩
  rw [hΦ_eqv.mulEquiv_apply_smul, Φ.dist_eq]
  exact hγ

/-- **Gromov–Hausdorff convergence of cocompact orbit quotients (`Lemma 4.6`)**: if `(Γ j)` are
closed subgroups acting uniformly `D₀`-cocompactly on proper metric spaces `(X j)` and
`(Γ j, X j, x j)` converges in `TendstoEquivPointedGH` to `(Λ, Y, y₀)` with `ProperSpace Y` and
`Λ` closed, then the compact quotient metric spaces `Γ j \ X j` converge in `ghDist` to `Λ \ Y`. -/
theorem TendstoEquivPointedGH.tendsto_ghDist_quotient
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)] [∀ j, ProperSpace (X j)]
    {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} {x : ∀ j, X j}
    (hΓ : ∀ j, IsClosed (Γ j : Set (X j ≃ᵢ X j)))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {Λ : Subgroup (Y ≃ᵢ Y)} (hΛ : IsClosed (Λ : Set (Y ≃ᵢ Y))) {y₀ : Y} {D₀ : ℝ}
    (hcoc : ∀ j, MulAction.IsCocompactWith D₀ (Γ j) (X j))
    (h : TendstoEquivPointedGH Γ x Λ y₀) :
    Tendsto (fun j ↦
      @GromovHausdorff.ghDist
        (MulAction.orbitRel.Quotient (Γ j) (X j))
        (MulAction.orbitRel.Quotient Λ Y)
        (IsometryEquiv.closedOrbitQuotientMetricSpace (hΓ j))
        ⟨Quotient.mk _ (x j)⟩
        (@MulAction.IsCocompactWith.compactSpace_orbitRelQuotient _ _ _ _ _ _ ⟨x j⟩ _
          ((hcoc j).mono ((le_max_left D₀ 0).trans (by linarith : max D₀ 0 ≤ max D₀ 0 + 1))))
        (IsometryEquiv.closedOrbitQuotientMetricSpace hΛ)
        ⟨Quotient.mk _ y₀⟩
        (@MulAction.IsCocompactWith.compactSpace_orbitRelQuotient _ _ _ _ _ _ ⟨y₀⟩ _
          ((h.isCocompactWith_limit hΛ (Eventually.of_forall hcoc)).mono
            ((le_max_left D₀ 0).trans (by linarith : max D₀ 0 ≤ max D₀ 0 + 1)))))
      atTop (𝓝 0) := by
  classical
  have hcoc_Y : MulAction.IsCocompactWith D₀ Λ Y :=
    h.isCocompactWith_limit hΛ (Eventually.of_forall hcoc)
  set D : ℝ := max D₀ 0 + 1
  have hD_pos : 0 < D := by positivity
  have hD₀_le : D₀ ≤ D := (le_max_left D₀ 0).trans (by linarith)
  have hcocD : ∀ j, MulAction.IsCocompactWith D (Γ j) (X j) := fun j ↦ (hcoc j).mono hD₀_le
  have hcocD_Y : MulAction.IsCocompactWith D Λ Y := hcoc_Y.mono hD₀_le
  let mQ : ∀ j, MetricSpace (MulAction.orbitRel.Quotient (Γ j) (X j)) :=
    fun j ↦ IsometryEquiv.closedOrbitQuotientMetricSpace (hΓ j)
  let mY : MetricSpace (MulAction.orbitRel.Quotient Λ Y) :=
    IsometryEquiv.closedOrbitQuotientMetricSpace hΛ
  have hcomp_Q : ∀ j, CompactSpace (MulAction.orbitRel.Quotient (Γ j) (X j)) :=
    fun j ↦ @MulAction.IsCocompactWith.compactSpace_orbitRelQuotient _ _ _ _ _ _ ⟨x j⟩ _ (hcocD j)
  have hcomp_Y : CompactSpace (MulAction.orbitRel.Quotient Λ Y) :=
    @MulAction.IsCocompactWith.compactSpace_orbitRelQuotient _ _ _ _ _ _ ⟨y₀⟩ _ hcocD_Y
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ : ℝ := min (η / 6) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_η : 3 * δ < η := by
    have : δ ≤ η / 6 := min_le_left _ _
    linarith
  set R : ℝ := 6 * D + 6
  have hR_pos : 0 < R := by positivity
  have htwo := (tendstoEquivPointedGH_iff_forall_twoScale Γ x Λ y₀).mp h R hR_pos δ hδ_pos
  filter_upwards [htwo] with j ⟨f, φ, ψ, hj⟩
  obtain ⟨_, hfj, hφj, hψj⟩ := hj
  obtain ⟨hfxj, hdistj, hsurjj⟩ := isPointedGHApprox_iff.mp hfj
  -- Choose a representative `uRep q ∈ closedBall (x j) D` for each orbit `q : Γ j \ X j`.
  have hu_ex : ∀ q : MulAction.orbitRel.Quotient (Γ j) (X j),
      ∃ u ∈ closedBall (x j) D, Quotient.mk (MulAction.orbitRel (Γ j) (X j)) u = q :=
    fun q ↦ (hcocD j).surjective_quotientMk_closedBall (x j) q
  choose uRep huRep_mem huRep_mk using hu_ex
  let fBar : MulAction.orbitRel.Quotient (Γ j) (X j) → MulAction.orbitRel.Quotient Λ Y :=
    fun q ↦ Quotient.mk (MulAction.orbitRel Λ Y) (f (uRep q))
  have hfu_rad : ∀ q, dist (f (uRep q)) y₀ < D + δ := fun q ↦ by
    have hu_R : uRep q ∈ closedBall (x j) R :=
      closedBall_subset_closedBall (by linarith) (huRep_mem q)
    have hx_R : x j ∈ closedBall (x j) R := mem_closedBall_self hR_pos.le
    have hd := abs_lt.mp (hdistj (uRep q) hu_R (x j) hx_R)
    rw [hfxj] at hd
    linarith [mem_closedBall.mp (huRep_mem q)]
  have hqi : @Metric.IsQuasiIsometry _ _ (mQ j).toPseudoMetricSpace mY.toPseudoMetricSpace
      1 (2 * δ) fBar := by
    rw [@isQuasiIsometry_one_iff _ _ (mQ j).toPseudoMetricSpace mY.toPseudoMetricSpace]
    refine ⟨by positivity, fun q₁ q₂ ↦ ?_, fun q' ↦ ?_⟩
    · change |PaperLib.MulAction.orbitDist Λ (fBar q₁) (fBar q₂) -
        PaperLib.MulAction.orbitDist (Γ j) q₁ q₂| ≤ 2 * δ
      have horb_q_mk : PaperLib.MulAction.orbitDist (Γ j) q₁ q₂ =
          PaperLib.MulAction.orbitDist (Γ j)
            (Quotient.mk (MulAction.orbitRel (Γ j) (X j)) (uRep q₁))
            (Quotient.mk (MulAction.orbitRel (Γ j) (X j)) (uRep q₂)) := by
        rw [huRep_mk, huRep_mk]
      rw [abs_sub_le_iff]
      constructor
      · have horb_q_inf : PaperLib.MulAction.orbitDist (Γ j) q₁ q₂ =
            sInf (Set.range fun g : Γ j ↦ dist (g • uRep q₁) (uRep q₂)) := by
          rw [horb_q_mk, PaperLib.MulAction.orbitDist_mk]
        rw [sub_le_iff_le_add', horb_q_inf]
        have hle_all : ∀ g : Γ j,
            PaperLib.MulAction.orbitDist Λ (fBar q₁) (fBar q₂) - 2 * δ ≤
              dist (g • uRep q₁) (uRep q₂) := fun g ↦ by
          by_cases hg_case : dist (g • uRep q₁) (uRep q₂) ≤ 2 * D + 1
          · have hgx : dist (g • x j) (x j) ≤ R := by
              calc dist (g • x j) (x j)
                  ≤ dist (g • x j) (g • uRep q₁) + dist (g • uRep q₁) (uRep q₂) +
                      dist (uRep q₂) (x j) := dist_triangle4 _ _ _ _
                _ = dist (x j) (uRep q₁) + dist (g • uRep q₁) (uRep q₂) +
                      dist (uRep q₂) (x j) := by rw [dist_smul]
                _ ≤ D + (2 * D + 1) + D := by
                    have h1 : dist (x j) (uRep q₁) ≤ D := by
                      rw [dist_comm]; exact mem_closedBall.mp (huRep_mem q₁)
                    linarith [mem_closedBall.mp (huRep_mem q₂)]
                _ ≤ R := by linarith
            have hu₁_R : uRep q₁ ∈ closedBall (x j) R :=
              closedBall_subset_closedBall (by linarith) (huRep_mem q₁)
            have hu₂_R : uRep q₂ ∈ closedBall (x j) R :=
              closedBall_subset_closedBall (by linarith) (huRep_mem q₂)
            have hgu₁_R : g • uRep q₁ ∈ closedBall (x j) R := by
              rw [mem_closedBall]
              calc dist (g • uRep q₁) (x j)
                  ≤ dist (g • uRep q₁) (uRep q₂) + dist (uRep q₂) (x j) := dist_triangle _ _ _
                _ ≤ R := by linarith [mem_closedBall.mp (huRep_mem q₂)]
            have heqv := hφj g hgx (uRep q₁) hu₁_R hgu₁_R
            have hdf := abs_lt.mp (hdistj (g • uRep q₁) hgu₁_R (uRep q₂) hu₂_R)
            have horb :=
              PaperLib.MulAction.orbitDist_mk_le_dist_smul (φ g) (f (uRep q₁)) (f (uRep q₂))
            have htri := dist_triangle (φ g • f (uRep q₁)) (f (g • uRep q₁)) (f (uRep q₂))
            rw [dist_comm (φ g • f (uRep q₁)) (f (g • uRep q₁))] at htri
            linarith
          · push Not at hg_case
            have hu₁_R : uRep q₁ ∈ closedBall (x j) R :=
              closedBall_subset_closedBall (by linarith) (huRep_mem q₁)
            have hu₂_R : uRep q₂ ∈ closedBall (x j) R :=
              closedBall_subset_closedBall (by linarith) (huRep_mem q₂)
            have hdf := abs_lt.mp (hdistj (uRep q₁) hu₁_R (uRep q₂) hu₂_R)
            have horb :=
              PaperLib.MulAction.orbitDist_mk_le_dist (G := Λ) (f (uRep q₁)) (f (uRep q₂))
            have hu12 : dist (uRep q₁) (uRep q₂) ≤ 2 * D := by
              calc dist (uRep q₁) (uRep q₂)
                  ≤ dist (uRep q₁) (x j) + dist (x j) (uRep q₂) := dist_triangle _ _ _
                _ ≤ 2 * D := by
                    rw [dist_comm (x j) (uRep q₂)]
                    linarith [mem_closedBall.mp (huRep_mem q₁), mem_closedBall.mp (huRep_mem q₂)]
            linarith
        have hcs := le_csInf (Set.range_nonempty fun g : Γ j ↦ dist (g • uRep q₁) (uRep q₂))
          (by rintro _ ⟨g, rfl⟩; exact hle_all g)
        linarith
      · rw [sub_le_iff_le_add', PaperLib.MulAction.orbitDist_mk]
        have hle_all : ∀ γ : Λ,
            PaperLib.MulAction.orbitDist (Γ j) q₁ q₂ - 2 * δ ≤
              dist (γ • f (uRep q₁)) (f (uRep q₂)) := fun γ ↦ by
          by_cases hγ_case : dist (γ • f (uRep q₁)) (f (uRep q₂)) ≤ 2 * D + 1
          · have hγy : dist (γ • y₀) y₀ ≤ R - δ := by
              calc dist (γ • y₀) y₀
                  ≤ dist (γ • y₀) (γ • f (uRep q₁)) + dist (γ • f (uRep q₁)) (f (uRep q₂)) +
                      dist (f (uRep q₂)) y₀ := dist_triangle4 _ _ _ _
                _ = dist y₀ (f (uRep q₁)) + dist (γ • f (uRep q₁)) (f (uRep q₂)) +
                      dist (f (uRep q₂)) y₀ := by rw [dist_smul]
                _ ≤ (D + 1) + (2 * D + 1) + (D + 1) := by
                    rw [dist_comm y₀]
                    linarith [hfu_rad q₁, hfu_rad q₂]
                _ ≤ R - δ := by linarith
            obtain ⟨hψ_rad, hψ_eqv⟩ := hψj γ hγy
            have hx_R : x j ∈ closedBall (x j) R := mem_closedBall_self hR_pos.le
            have hψx_R : ψ γ • x j ∈ closedBall (x j) R := mem_closedBall.mpr hψ_rad
            have heqv_x := hψ_eqv (x j) hx_R hψx_R
            rw [hfxj] at heqv_x
            have hd_x := abs_lt.mp (hdistj (ψ γ • x j) hψx_R (x j) hx_R)
            rw [hfxj] at hd_x
            have htri_x := dist_triangle (f (ψ γ • x j)) (γ • y₀) y₀
            have hψx_bound : dist (ψ γ • x j) (x j) ≤ 4 * D + 5 := by
              have hγy_4 : dist (γ • y₀) y₀ ≤ 4 * D + 3 := by
                calc dist (γ • y₀) y₀
                    ≤ dist (γ • y₀) (γ • f (uRep q₁)) + dist (γ • f (uRep q₁)) (f (uRep q₂)) +
                        dist (f (uRep q₂)) y₀ := dist_triangle4 _ _ _ _
                  _ = dist y₀ (f (uRep q₁)) + dist (γ • f (uRep q₁)) (f (uRep q₂)) +
                        dist (f (uRep q₂)) y₀ := by rw [dist_smul]
                  _ ≤ 4 * D + 3 := by
                      rw [dist_comm y₀]
                      linarith [hfu_rad q₁, hfu_rad q₂]
              linarith
            have hu₁_R : uRep q₁ ∈ closedBall (x j) R :=
              closedBall_subset_closedBall (by linarith) (huRep_mem q₁)
            have hu₂_R : uRep q₂ ∈ closedBall (x j) R :=
              closedBall_subset_closedBall (by linarith) (huRep_mem q₂)
            have hψu₁_R : ψ γ • uRep q₁ ∈ closedBall (x j) R := by
              rw [mem_closedBall]
              calc dist (ψ γ • uRep q₁) (x j)
                  ≤ dist (ψ γ • uRep q₁) (ψ γ • x j) + dist (ψ γ • x j) (x j) :=
                    dist_triangle _ _ _
                _ = dist (uRep q₁) (x j) + dist (ψ γ • x j) (x j) := by rw [dist_smul]
                _ ≤ D + (4 * D + 5) := add_le_add (mem_closedBall.mp (huRep_mem q₁)) hψx_bound
                _ ≤ R := by linarith
            have heqv_u := hψ_eqv (uRep q₁) hu₁_R hψu₁_R
            have hdf := abs_lt.mp (hdistj (ψ γ • uRep q₁) hψu₁_R (uRep q₂) hu₂_R)
            have horb : PaperLib.MulAction.orbitDist (Γ j) q₁ q₂ ≤
                dist (ψ γ • uRep q₁) (uRep q₂) := by
              rw [horb_q_mk]
              exact PaperLib.MulAction.orbitDist_mk_le_dist_smul (ψ γ) (uRep q₁) (uRep q₂)
            have htri := dist_triangle (f (ψ γ • uRep q₁)) (γ • f (uRep q₁)) (f (uRep q₂))
            linarith
          · push Not at hγ_case
            have horb : PaperLib.MulAction.orbitDist (Γ j) q₁ q₂ ≤ dist (uRep q₁) (uRep q₂) := by
              rw [horb_q_mk]
              exact PaperLib.MulAction.orbitDist_mk_le_dist (G := Γ j) (uRep q₁) (uRep q₂)
            have hu12 : dist (uRep q₁) (uRep q₂) ≤ 2 * D := by
              calc dist (uRep q₁) (uRep q₂)
                  ≤ dist (uRep q₁) (x j) + dist (x j) (uRep q₂) := dist_triangle _ _ _
                _ ≤ 2 * D := by
                    rw [dist_comm (x j) (uRep q₂)]
                    linarith [mem_closedBall.mp (huRep_mem q₁), mem_closedBall.mp (huRep_mem q₂)]
            linarith
        have hcs := le_csInf (Set.range_nonempty fun γ : Λ ↦ dist (γ • f (uRep q₁)) (f (uRep q₂)))
          (by rintro _ ⟨γ, rfl⟩; exact hle_all γ)
        linarith
    · obtain ⟨w, hw_D, rfl⟩ := hcocD_Y.surjective_quotientMk_closedBall y₀ q'
      have hw_sub : w ∈ closedBall y₀ (R - δ) :=
        mem_closedBall.mpr ((mem_closedBall.mp hw_D).trans (by linarith))
      obtain ⟨z, hz_R, hzw⟩ := hsurjj w hw_sub
      have hdz := abs_lt.mp (hdistj z hz_R (x j) (mem_closedBall_self hR_pos.le))
      rw [hfxj] at hdz
      have htri_zw := dist_triangle (f z) w y₀
      have hz_rad : dist z (x j) ≤ D + 2 := by
        linarith [mem_closedBall.mp hw_D]
      let qz := Quotient.mk (MulAction.orbitRel (Γ j) (X j)) z
      refine ⟨qz, ?_⟩
      obtain ⟨g, hg_eq⟩ := Quotient.exact (huRep_mk qz)
      change g • z = uRep qz at hg_eq
      have hgx : dist (g • x j) (x j) ≤ R := by
        calc dist (g • x j) (x j)
            ≤ dist (g • x j) (g • z) + dist (g • z) (x j) := dist_triangle _ _ _
          _ = dist (x j) z + dist (uRep qz) (x j) := by rw [dist_smul, hg_eq]
          _ ≤ (D + 2) + D := by
              rw [dist_comm (x j) z]
              exact add_le_add hz_rad (mem_closedBall.mp (huRep_mem qz))
          _ ≤ R := by linarith
      have hgz_R : g • z ∈ closedBall (x j) R := by
        rw [hg_eq]
        exact closedBall_subset_closedBall (by linarith) (huRep_mem qz)
      have heqv := hφj g hgx z hz_R hgz_R
      rw [hg_eq] at heqv
      change PaperLib.MulAction.orbitDist Λ (fBar qz) (Quotient.mk (MulAction.orbitRel Λ Y) w) ≤
        2 * δ
      have horb : PaperLib.MulAction.orbitDist Λ (Quotient.mk (MulAction.orbitRel Λ Y) w)
          (fBar qz) ≤ dist (φ g • w) (f (uRep qz)) :=
        PaperLib.MulAction.orbitDist_mk_le_dist_smul (φ g) w (f (uRep qz))
      rw [PaperLib.MulAction.orbitDist_comm]
      have hφ_zw : dist (φ g • f z) (φ g • w) < δ := by
        simpa only [dist_smul] using hzw
      have htri_f := dist_triangle (φ g • w) (φ g • f z) (f (uRep qz))
      rw [dist_comm (φ g • w) (φ g • f z), dist_comm (φ g • f z) (f (uRep qz))] at htri_f
      linarith
  have hne_Q : Nonempty (MulAction.orbitRel.Quotient (Γ j) (X j)) := ⟨Quotient.mk _ (x j)⟩
  have hne_Y : Nonempty (MulAction.orbitRel.Quotient Λ Y) := ⟨Quotient.mk _ y₀⟩
  have hgh_le := @ghDist_le_three_halves_mul_of_isQuasiIsometry
    (MulAction.orbitRel.Quotient (Γ j) (X j)) (MulAction.orbitRel.Quotient Λ Y)
    (mQ j) (hcomp_Q j) hne_Q mY hcomp_Y hne_Y (2 * δ) fBar hqi
  have hgh_nonneg : 0 ≤ @ghDist _ _ (mQ j) hne_Q (hcomp_Q j) mY hne_Y hcomp_Y := dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgh_nonneg]
  linarith

end QuotientConvergence

end GromovHausdorff

/-! ### Concrete Positive and Negative Separation Witnesses on `ℝ` -/

namespace AddSubgroup

/-- Embedding of `ℝ` into `ℝ ≃ᵢ ℝ` by additive translation `a ↦ (z ↦ a + z)`. -/
def realTransMonoidHom : Multiplicative ℝ →* (ℝ ≃ᵢ ℝ) where
  toFun a := IsometryEquiv.vaddConst (Multiplicative.toAdd a)
  map_one' := by ext z; simp
  map_mul' a b := by
    ext z
    simp
    ring

/-- Any additive subgroup `A : AddSubgroup ℝ` embeds as the translation subgroup
`A.realTransIsomSubgroup ≤ (ℝ ≃ᵢ ℝ)`. -/
def realTransIsomSubgroup (A : AddSubgroup ℝ) : Subgroup (ℝ ≃ᵢ ℝ) :=
  A.toSubgroup.map realTransMonoidHom

@[simp, grind =]
theorem mem_realTransIsomSubgroup_iff {A : AddSubgroup ℝ} {g : ℝ ≃ᵢ ℝ} :
    g ∈ A.realTransIsomSubgroup ↔ ∃ a ∈ A, IsometryEquiv.vaddConst a = g := by
  simp only [realTransIsomSubgroup, Subgroup.mem_map, realTransMonoidHom, MonoidHom.coe_mk,
    OneHom.coe_mk]
  exact ⟨fun ⟨a, ha, hg⟩ ↦ ⟨Multiplicative.toAdd a, ha, hg⟩,
    fun ⟨a, ha, hg⟩ ↦ ⟨Multiplicative.ofAdd a, ha, hg⟩⟩

end AddSubgroup

namespace GromovHausdorff

section RealLatticeWitnesses

/-- Any constant pointed equivariant triple `(Γ, X, x)` converges to itself in
`TendstoEquivPointedGH`. -/
theorem tendstoEquivPointedGH_const {ι : Type*} [Preorder ι] {X : Type*} [PseudoMetricSpace X]
    (Γ : Subgroup (X ≃ᵢ X)) (x : X) :
    TendstoEquivPointedGH (fun _ : ι ↦ Γ) (fun _ : ι ↦ x) Γ x := by
  intro ε hε
  exact Eventually.of_forall fun _ ↦ ⟨id, id, id, isEquivPointedGHApprox_id (ε := ε) hε Γ x⟩

/-- **Positive witness 1**: the constant integer-translation sequence `(ℤ, ℝ, 0)` converges to
`(ℤ, ℝ, 0)` in `TendstoEquivPointedGH`. -/
theorem tendstoEquivPointedGH_const_int_real :
    TendstoEquivPointedGH
      (fun _ : ℕ ↦ (AddSubgroup.zmultiples (1 : ℝ)).realTransIsomSubgroup)
      (fun _ : ℕ ↦ (0 : ℝ))
      (AddSubgroup.zmultiples (1 : ℝ)).realTransIsomSubgroup (0 : ℝ) :=
  tendstoEquivPointedGH_const _ _

/-- **Negative separation witness**: the constant integer-translation sequence `(ℤ, ℝ, 0)` does
*not* converge in `TendstoEquivPointedGH` to the full translation action `(⊤, ℝ, 0)`. -/
theorem not_tendstoEquivPointedGH_const_int_top_real :
    ¬ TendstoEquivPointedGH
      (fun _ : ℕ ↦ (AddSubgroup.zmultiples (1 : ℝ)).realTransIsomSubgroup)
      (fun _ : ℕ ↦ (0 : ℝ))
      (⊤ : AddSubgroup ℝ).realTransIsomSubgroup (0 : ℝ) := by
  intro hconv
  have hev := hconv (1 / 4) (by norm_num)
  obtain ⟨j, f, φ, ψ, hj⟩ := hev.exists
  obtain ⟨_, hfj, _, hψj⟩ := hj
  obtain ⟨hf0, _, _⟩ := isPointedGHApprox_iff.mp hfj
  let hHalf : (⊤ : AddSubgroup ℝ).realTransIsomSubgroup :=
    ⟨IsometryEquiv.vaddConst (1 / 2 : ℝ),
      AddSubgroup.mem_realTransIsomSubgroup_iff.mpr ⟨1 / 2, trivial, rfl⟩⟩
  have hh_rad : dist (hHalf • (0 : ℝ)) (0 : ℝ) ≤ 1 / (1 / 4 : ℝ) - 1 / 4 := by
    have hact : hHalf • (0 : ℝ) = 1 / 2 := by
      change IsometryEquiv.vaddConst (1 / 2 : ℝ) 0 = 1 / 2
      simp
    rw [hact, Real.dist_eq]
    norm_num
  obtain ⟨hψ_rad, hψ_eqv⟩ := hψj hHalf hh_rad
  obtain ⟨a, ha_mem, ha_eq⟩ := AddSubgroup.mem_realTransIsomSubgroup_iff.mp (ψ hHalf).2
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha_mem
  have hz0 : (0 : ℝ) ∈ closedBall (0 : ℝ) (1 / (1 / 4 : ℝ)) :=
    mem_closedBall_self (by norm_num)
  have hψ0_mem : ψ hHalf • (0 : ℝ) ∈ closedBall (0 : ℝ) (1 / (1 / 4 : ℝ)) :=
    mem_closedBall.mpr hψ_rad
  have heqv0 := hψ_eqv 0 hz0 hψ0_mem
  rw [hf0] at heqv0
  have hdist_f := abs_lt.mp ((isPointedGHApprox_iff.mp hfj).2.1
    (ψ hHalf • (0 : ℝ)) hψ0_mem 0 hz0)
  rw [hf0] at hdist_f
  have hact_half : hHalf • (0 : ℝ) = 1 / 2 := by
    change IsometryEquiv.vaddConst (1 / 2 : ℝ) 0 = 1 / 2
    simp
  have hact_n : ψ hHalf • (0 : ℝ) = (n : ℝ) := by
    change ((ψ hHalf : ℝ ≃ᵢ ℝ) (0 : ℝ)) = (n : ℝ)
    rw [← ha_eq]
    simp [zsmul_eq_mul]
  rw [hact_half] at heqv0
  rw [hact_n] at heqv0 hdist_f
  have htri₁ := dist_triangle (f (n : ℝ)) (1 / 2 : ℝ) (0 : ℝ)
  have htri₂ := dist_triangle (1 / 2 : ℝ) (f (n : ℝ)) (0 : ℝ)
  rw [dist_comm (1 / 2 : ℝ) (f (n : ℝ))] at htri₂
  have hd_half : dist (1 / 2 : ℝ) (0 : ℝ) = 1 / 2 := by
    rw [Real.dist_eq]
    norm_num
  have hd_n : dist (n : ℝ) (0 : ℝ) = |(n : ℝ)| := by
    rw [Real.dist_eq, sub_zero]
  rw [hd_half] at htri₁ htri₂
  rw [hd_n] at hdist_f
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := by linarith
  have hn_lt : |(n : ℝ)| < 1 := by linarith
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0] at hn_pos
    norm_num at hn_pos
  have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
    exact_mod_cast this
  linarith

/-- **Positive collapsing witness**: the rescaled lattice actions
`((j + 1)⁻¹ • ℤ, ℝ, 0)` converge in `TendstoEquivPointedGH` to the full transitive translation
group `(⊤, ℝ, 0)`. -/
theorem tendstoEquivPointedGH_rescaledInt_top_real :
    TendstoEquivPointedGH
      (fun j : ℕ ↦ (AddSubgroup.zmultiples (1 / ((j : ℝ) + 1))).realTransIsomSubgroup)
      (fun _ : ℕ ↦ (0 : ℝ))
      (⊤ : AddSubgroup ℝ).realTransIsomSubgroup (0 : ℝ) := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N] with j hj
  set step : ℝ := 1 / ((j : ℝ) + 1)
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < ε := by
    have hgt : 1 / ε < (j : ℝ) + 1 := by
      have : (N : ℝ) ≤ j := Nat.cast_le.mpr hj
      linarith
    exact (div_lt_iff₀ hj1_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hgt)
  let Γj := (AddSubgroup.zmultiples step).realTransIsomSubgroup
  let Λ := (⊤ : AddSubgroup ℝ).realTransIsomSubgroup
  let φ : Γj → Λ := fun g ↦ by
    have hex : ∃ a : ℝ, a ∈ (⊤ : AddSubgroup ℝ) ∧ IsometryEquiv.vaddConst a = g.1 := by
      obtain ⟨a, _, ha⟩ := AddSubgroup.mem_realTransIsomSubgroup_iff.mp g.2
      exact ⟨a, trivial, ha⟩
    exact ⟨g.1, AddSubgroup.mem_realTransIsomSubgroup_iff.mpr hex⟩
  let ψ : Λ → Γj := fun h ↦ by
    let t : ℝ := (h : ℝ ≃ᵢ ℝ) 0
    let k : ℤ := ⌊t / step⌋
    exact ⟨IsometryEquiv.vaddConst (k • step),
      AddSubgroup.mem_realTransIsomSubgroup_iff.mpr
        ⟨k • step, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩, rfl⟩⟩
  refine ⟨id, φ, ψ, hε, isPointedGHApprox_id (1 / ε) hε 0,
    fun g _ z _ _ ↦ ?_, fun h hh ↦ ?_⟩
  · change dist (g • z) (g • z) < ε
    simpa using hε
  · obtain ⟨t, -, ht_eq⟩ := AddSubgroup.mem_realTransIsomSubgroup_iff.mp h.2
    have ht0 : (h : ℝ ≃ᵢ ℝ) 0 = t := by
      rw [← ht_eq]
      simp
    let k : ℤ := ⌊t / step⌋
    have hfloor_le : (k : ℝ) * step ≤ t := by
      have := Int.floor_le (t / step)
      exact (le_div_iff₀ hstep_pos).mp this
    have hlt_succ : t < ((k : ℝ) + 1) * step := by
      have := Int.lt_floor_add_one (t / step)
      exact (div_lt_iff₀ hstep_pos).mp this
    have herr_nonneg : 0 ≤ t - (k : ℝ) * step := by linarith
    have herr_lt : t - (k : ℝ) * step < step := by linarith
    have hψ_act : ∀ z : ℝ, ψ h • z = (k : ℝ) * step + z := fun z ↦ by
      change IsometryEquiv.vaddConst ((⌊((h : ℝ ≃ᵢ ℝ) 0) / step⌋) • step) z = _
      rw [ht0]
      simp [k, zsmul_eq_mul, add_comm]
    have hh_act : ∀ z : ℝ, h • z = t + z := fun z ↦ by
      change (h : ℝ ≃ᵢ ℝ) z = t + z
      rw [← ht_eq]
      simp [add_comm]
    refine ⟨?_, fun z _ _ ↦ ?_⟩
    · rw [hψ_act 0, add_zero, Real.dist_eq, sub_zero]
      have ht_rad : |t| ≤ 1 / ε - ε := by
        simpa [hh_act 0, Real.dist_eq] using hh
      have habs_le : |(k : ℝ) * step| ≤ |t| + step := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      linarith
    · change dist (ψ h • z) (h • z) < ε
      rw [hψ_act z, hh_act z, Real.dist_eq]
      have hsub : (k : ℝ) * step + z - (t + z) = - (t - (k : ℝ) * step) := by ring
      rw [hsub, abs_neg, abs_of_nonneg herr_nonneg]
      exact herr_lt.trans hstep_lt

end RealLatticeWitnesses

end GromovHausdorff
