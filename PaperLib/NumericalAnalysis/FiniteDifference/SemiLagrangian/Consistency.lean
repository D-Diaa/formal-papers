module

public import PaperLib.NumericalAnalysis.FiniteDifference.SemiLagrangian.DiscreteQVI
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First-Order Consistency of the Semi-Lagrangian Continuation Operator

This module proves first-order consistency of the multidimensional semi-Lagrangian continuation
operator `PaperLib.NumericalAnalysis.slContStep` against the continuous Hamilton–Jacobi–Bellman
operator along any mesh ratio $\Delta x \le M_r h$ for $C^1$ test functions, proves
non-degeneracy of the consistency filter when $M_r > 0$, and includes private parabolic-scaling
sharpness counterexamples ($h = \Delta x^2$) showing that the mesh-ratio condition cannot be
dropped, under standard Lean axioms.

## Main definitions

- `PaperLib.NumericalAnalysis.slConsistencyFilter`: filter along `(h, Δx, z, c)` sending
  `(h, Δx, euclidGridNode Δx z, c) → (0⁺, 0⁺, x₀, 0)` subject to the mesh ratio `Δx ≤ M_r * h`.

## Main results

- `PaperLib.NumericalAnalysis.slConsistencyFilter_def`: definitional expansion of
  `slConsistencyFilter`.
- `PaperLib.NumericalAnalysis.neBot_slConsistencyFilter`: non-degeneracy (`NeBot`) of
  `slConsistencyFilter x₀ M_r` whenever `0 < M_r`.
- `PaperLib.NumericalAnalysis.exists_slContStep_consistency_le`: explicit
  $(\varepsilon, \delta)$-consistency bound for `slContStep` on $C^1$ test functions along
  `Δx ≤ M_r * h`.
- `PaperLib.NumericalAnalysis.tendsto_slContStep_consistency`: filter convergence of the
  semi-Lagrangian continuation residual to the continuous Hamilton–Jacobi–Bellman operator.

## References

- Maurizio Falcone and Roberto Ferretti, *Semi-Lagrangian Approximation Schemes for Linear and
  Hamilton-Jacobi Equations*, SIAM, 2013, `doi:10.1137/1.9781611973051`.
- Guy Barles and Panagiotis E. Souganidis, *Convergence of approximation schemes for fully
  nonlinear second order equations*, Asymptotic Analysis (1991), `doi:10.3233/asy-1991-4305`.
-/

public section

namespace PaperLib.NumericalAnalysis

open scoped Gradient InnerProductSpace Topology

section Helpers

private lemma abs_sSup_sub_sSup_le_of_forall {A : Type*} {U : Set A} (hU : U.Nonempty)
    {g₁ g₂ : A → ℝ} (hb₁ : BddAbove { r : ℝ | ∃ a ∈ U, r = g₁ a })
    (hb₂ : BddAbove { r : ℝ | ∃ a ∈ U, r = g₂ a }) {M : ℝ}
    (hM : ∀ a ∈ U, |g₁ a - g₂ a| ≤ M) :
    |sSup { r : ℝ | ∃ a ∈ U, r = g₁ a } - sSup { r : ℝ | ∃ a ∈ U, r = g₂ a }| ≤ M := by
  let S₁ : Set ℝ := { r : ℝ | ∃ a ∈ U, r = g₁ a }
  let S₂ : Set ℝ := { r : ℝ | ∃ a ∈ U, r = g₂ a }
  have hS₁ : S₁.Nonempty := let ⟨a, ha⟩ := hU; ⟨g₁ a, a, ha, rfl⟩
  have hS₂ : S₂.Nonempty := let ⟨a, ha⟩ := hU; ⟨g₂ a, a, ha, rfl⟩
  have h12 : sSup S₁ - sSup S₂ ≤ M := by
    have hle : sSup S₁ ≤ sSup S₂ + M := by
      refine csSup_le hS₁ ?_
      rintro r ⟨a, ha, rfl⟩
      linarith [le_csSup hb₂ (⟨a, ha, rfl⟩ : g₂ a ∈ S₂), (abs_le.mp (hM a ha)).2]
    linarith
  have h21 : sSup S₂ - sSup S₁ ≤ M := by
    have hle : sSup S₂ ≤ sSup S₁ + M := by
      refine csSup_le hS₂ ?_
      rintro r ⟨a, ha, rfl⟩
      linarith [le_csSup hb₁ (⟨a, ha, rfl⟩ : g₁ a ∈ S₁), (abs_le.mp (hM a ha)).1]
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

private lemma slContStep_residual_rewrite {d : ℕ} {A Q : Type*} {Δx h lam : ℝ}
    (hΔx : 0 < Δx) (hh : 0 < h) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : Q) (z : Fin d → ℤ) (c : ℝ)
    (hb : BddBelow { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx
      (fun w ↦ φ (euclidGridNode Δx w))
      (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }) :
    (φ (euclidGridNode Δx z) + c -
      slContStep Δx h lam U f ℓ (fun w ↦ φ (euclidGridNode Δx w) + c) q z) / h =
      ((1 - Real.exp (-lam * h)) / h) * (φ (euclidGridNode Δx z) + c) +
        sSup { r : ℝ | ∃ a ∈ U,
          r = Real.exp (-lam * h) * (φ (euclidGridNode Δx z) -
            euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w))
              (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q)) / h -
            ℓ (euclidGridNode Δx z) } := by
  let x_z := euclidGridNode Δx z
  rw [slContStep_add_const hΔx h lam c hU f ℓ (fun w ↦ φ (euclidGridNode Δx w)) q z hb,
    slContStep_def]
  let S : Set ℝ := { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx
    (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q) }
  have hS_ne : S.Nonempty := let ⟨a, ha⟩ := hU; ⟨_, a, ha, rfl⟩
  let α : ℝ := Real.exp (-lam * h) / h
  have hα : 0 < α := div_pos (Real.exp_pos _) hh
  let Tset : Set ℝ := { r : ℝ | ∃ a ∈ U, r = α * (φ x_z - euclidGridInterp Δx
    (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) - ℓ x_z }
  have hT_eq : { r : ℝ | ∃ a ∈ U, r = Real.exp (-lam * h) * (φ x_z -
      euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h -
      ℓ x_z } = Tset := by
    ext r
    simp only [Tset, α, x_z, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, by ring⟩
  have hsup_eq : sSup Tset = α * (φ x_z - sInf S) - ℓ x_z := by
    apply le_antisymm
    · refine csSup_le (let ⟨a, ha⟩ := hU; ⟨_, a, ha, rfl⟩) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hle : sInf S ≤ euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w))
          (x_z + h • f x_z a q) := csInf_le hb ⟨a, ha, rfl⟩
      nlinarith
    · have hT_bdd : BddAbove Tset := by
        obtain ⟨m, hm⟩ := hb
        refine ⟨α * (φ x_z - m) - ℓ x_z, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        have hm' : m ≤ euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w))
            (x_z + h • f x_z a q) := hm ⟨a, ha, rfl⟩
        nlinarith
      have hle_inf : φ x_z - (sSup Tset + ℓ x_z) / α ≤ sInf S := by
        refine le_csInf hS_ne ?_
        rintro _ ⟨a, ha, rfl⟩
        have ha' : α * (φ x_z - euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w))
            (x_z + h • f x_z a q)) - ℓ x_z ≤ sSup Tset := le_csSup hT_bdd ⟨a, ha, rfl⟩
        have h2 : φ x_z - euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w))
            (x_z + h • f x_z a q) ≤ (sSup Tset + ℓ x_z) / α :=
          (le_div_iff₀ hα).mpr (by linarith)
        linarith
      have h4 : α * (φ x_z - sInf S) ≤ sSup Tset + ℓ x_z := by
        calc α * (φ x_z - sInf S) ≤ α * ((sSup Tset + ℓ x_z) / α) :=
              mul_le_mul_of_nonneg_left (by linarith) hα.le
          _ = sSup Tset + ℓ x_z := mul_div_cancel₀ _ hα.ne'
      linarith
  rw [hT_eq, hsup_eq]
  dsimp [α, S, x_z]
  field_simp [hh.ne']
  ring

end Helpers

section Consistency

variable {d : ℕ} {A Q : Type*}

/-- Filter along `(h, Δx, z, c)` sending `(h, Δx, euclidGridNode Δx z, c) → (0⁺, 0⁺, x₀, 0)`
subject to the mesh ratio `Δx ≤ M_r * h`. -/
noncomputable def slConsistencyFilter (x₀ : EuclideanSpace ℝ (Fin d)) (M_r : ℝ) :
    Filter (ℝ × ℝ × (Fin d → ℤ) × ℝ) :=
  Filter.comap
    (fun p : ℝ × ℝ × (Fin d → ℤ) × ℝ ↦ (p.1, p.2.1, euclidGridNode p.2.1 p.2.2.1, p.2.2.2))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ)) ⊓
    Filter.principal { p : ℝ × ℝ × (Fin d → ℤ) × ℝ | p.2.1 ≤ M_r * p.1 }

/-- Definitional expansion of `slConsistencyFilter`. -/
lemma slConsistencyFilter_def (x₀ : EuclideanSpace ℝ (Fin d)) (M_r : ℝ) :
    slConsistencyFilter x₀ M_r =
      Filter.comap
        (fun p : ℝ × ℝ × (Fin d → ℤ) × ℝ ↦
          (p.1, p.2.1, euclidGridNode p.2.1 p.2.2.1, p.2.2.2))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ)) ⊓
        Filter.principal { p : ℝ × ℝ × (Fin d → ℤ) × ℝ | p.2.1 ≤ M_r * p.1 } := by rfl

/-- Non-degeneracy (`NeBot`) of `slConsistencyFilter x₀ M_r` whenever `0 < M_r`. -/
theorem neBot_slConsistencyFilter (x₀ : EuclideanSpace ℝ (Fin d)) {M_r : ℝ} (hMr : 0 < M_r) :
    (slConsistencyFilter x₀ M_r).NeBot := by
  rw [slConsistencyFilter_def, Filter.neBot_iff]
  intro hbot
  have hempty : ∅ ∈ Filter.comap
      (fun p : ℝ × ℝ × (Fin d → ℤ) × ℝ ↦ (p.1, p.2.1, euclidGridNode p.2.1 p.2.2.1, p.2.2.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ)) ⊓
      Filter.principal { p : ℝ × ℝ × (Fin d → ℤ) × ℝ | p.2.1 ≤ M_r * p.1 } := by
    rw [hbot]; exact Filter.mem_bot
  rw [Filter.mem_inf_principal, Filter.mem_comap] at hempty
  rcases hempty with ⟨S, hS, hsub⟩
  rw [Filter.mem_prod_iff] at hS
  rcases hS with ⟨t₁, ht₁, S₂, hS₂, hprod₁⟩
  rw [Filter.mem_prod_iff] at hS₂
  rcases hS₂ with ⟨t₂, ht₂, S₃, hS₃, hprod₂⟩
  rw [Filter.mem_prod_iff] at hS₃
  rcases hS₃ with ⟨t₃, ht₃, t₄, ht₄, hprod₃⟩
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht₁
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht₂
  obtain ⟨δ₃, hδ₃, hsub₃⟩ := Metric.mem_nhds_iff.mp ht₃
  obtain ⟨δ₄, hδ₄, hsub₄⟩ := Metric.mem_nhds_iff.mp ht₄
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  let h : ℝ := δ / (2 * (Real.sqrt d + 1) * max M_r 1)
  have hh : 0 < h := by positivity
  let Δx : ℝ := M_r * h
  have hΔx : 0 < Δx := mul_pos hMr hh
  have hh_lt : h < δ₁ := by
    have h1 : 1 ≤ max M_r 1 := le_max_right _ _
    have h2 : 1 ≤ Real.sqrt d + 1 := by linarith [Real.sqrt_nonneg d]
    have hden : 2 ≤ 2 * (Real.sqrt d + 1) * max M_r 1 := by nlinarith
    have hhalf : h ≤ δ / 2 := div_le_div_of_nonneg_left hδ.le (by positivity) hden
    linarith [min_le_left (min δ₁ δ₂) (min δ₃ δ₄), min_le_left δ₁ δ₂]
  have hΔx_bound : Δx ≤ δ / (2 * (Real.sqrt d + 1)) := by
    have h1 : M_r ≤ max M_r 1 := le_max_left _ _
    dsimp [Δx, h]
    calc M_r * (δ / (2 * (Real.sqrt d + 1) * max M_r 1))
        ≤ max M_r 1 * (δ / (2 * (Real.sqrt d + 1) * max M_r 1)) := by gcongr
      _ = δ / (2 * (Real.sqrt d + 1)) := by
          have hne : max M_r 1 ≠ 0 := by positivity
          have hne2 : Real.sqrt d + 1 ≠ 0 := by positivity
          field_simp [hne, hne2]
  have hΔx_lt_δ₂ : Δx < δ₂ := by
    have hden : 2 ≤ 2 * (Real.sqrt d + 1) := by linarith [Real.sqrt_nonneg d]
    have h2 : Δx ≤ δ / 2 := hΔx_bound.trans (div_le_div_of_nonneg_left hδ.le (by positivity) hden)
    linarith [min_le_left (min δ₁ δ₂) (min δ₃ δ₄), min_le_right δ₁ δ₂]
  let z : Fin d → ℤ := fun i ↦ ⌊x₀ i / Δx⌋
  have hz_mem : euclidGridNode Δx z ∈ Metric.ball x₀ δ₃ := by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin d, dist (euclidGridNode Δx z i) (x₀ i) ^ 2 ≤ (d : ℝ) * Δx ^ 2 := by
      calc ∑ i : Fin d, dist (euclidGridNode Δx z i) (x₀ i) ^ 2
          ≤ ∑ _ : Fin d, Δx ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |euclidGridNode Δx z i - x₀ i| ≤ Δx := by
              rw [euclidGridNode_apply]
              have hfl : (z i : ℝ) * Δx - x₀ i ≤ 0 := by
                have := mul_le_mul_of_nonneg_right (Int.floor_le (x₀ i / Δx)) hΔx.le
                rw [div_mul_cancel₀ _ hΔx.ne'] at this; linarith
              have hfl1 : -Δx < (z i : ℝ) * Δx - x₀ i := by
                have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x₀ i / Δx)) hΔx
                rw [div_mul_cancel₀ _ hΔx.ne'] at this; linarith
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hp := abs_le.mp hi
            rw [Real.dist_eq, sq_abs]
            exact sq_le_sq' hp.1 hp.2
        _ = (d : ℝ) * Δx ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hδ3 : δ ≤ δ₃ := (min_le_right (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_left δ₃ δ₄)
    calc Real.sqrt (∑ i : Fin d, dist (euclidGridNode Δx z i) (x₀ i) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * Δx ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt d * Δx := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hΔx.le]
      _ ≤ (Real.sqrt d + 1) * Δx := by nlinarith [Real.sqrt_nonneg d]
      _ ≤ (Real.sqrt d + 1) * (δ / (2 * (Real.sqrt d + 1))) := by gcongr
      _ = δ / 2 := by
          have hne : Real.sqrt d + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ < δ₃ := by linarith
  have hS_pre : (h, Δx, z, (0 : ℝ)) ∈
      (fun p : ℝ × ℝ × (Fin d → ℤ) × ℝ ↦ (p.1, p.2.1, euclidGridNode p.2.1 p.2.2.1, p.2.2.2)) ⁻¹'
        S :=
    hprod₁ ⟨hsub₁ ⟨hh, hh_lt⟩, hprod₂ ⟨hsub₂ ⟨hΔx, hΔx_lt_δ₂⟩,
      hprod₃ ⟨hsub₃ hz_mem, hsub₄ (by simp [hδ₄])⟩⟩⟩
  exact Set.notMem_empty _ (hsub hS_pre (by simp [Δx]))

/-- Explicit $(\varepsilon, \delta)$-consistency bound for `slContStep` against the continuous
HJB operator `lam * φ x₀ + sSup { -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ | a ∈ U }` for $C^1$ test
functions along `Δx ≤ M_r * h`. -/
theorem exists_slContStep_consistency_le {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (q : Q) {x₀ : EuclideanSpace ℝ (Fin d)}
    (lam : ℝ) {M_r : ℝ} (hMr : 0 ≤ M_r)
    (hℓ : ContinuousAt ℓ x₀) (hf_bdd : ∃ M_f : ℝ, ∀ a ∈ U, ‖f x₀ a q‖ ≤ M_f)
    (hf_unif : ∀ ε > 0, ∃ r > 0, ∀ x ∈ Metric.ball x₀ r, ∀ a ∈ U, ‖f x a q - f x₀ a q‖ ≤ ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffAt ℝ 1 φ x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {h Δx : ℝ} {z : Fin d → ℤ} {c : ℝ},
      0 < h → h < δ → 0 < Δx → Δx ≤ M_r * h →
      dist (euclidGridNode Δx z) x₀ < δ → |c| < δ →
      |(φ (euclidGridNode Δx z) + c -
        slContStep Δx h lam U f ℓ (fun w ↦ φ (euclidGridNode Δx w) + c) q z) / h -
        (lam * φ x₀ + sSup { r : ℝ | ∃ a ∈ U, r = -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ })| ≤ ε := by
  obtain ⟨M_f0, hMf0⟩ := hf_bdd
  let M_f : ℝ := max M_f0 0 + 1
  have hMf : 0 ≤ M_f := by positivity
  have hMf_bound : ∀ a ∈ U, ‖f x₀ a q‖ ≤ M_f - 1 := fun a ha ↦ by
    dsimp [M_f]
    linarith [hMf0 a ha, le_max_left M_f0 0]
  let G : ℝ := ‖∇ φ x₀‖ * M_f + ε + 1
  have hG : 0 < G := by positivity
  let ε₁ : ℝ := ε / (16 * (M_r + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, hinterp⟩ := exists_euclidGridInterp_sub_le_mul_of_contDiffAt hφ hε₁
  let ε₂ : ℝ := ε / (16 * (M_f + 1))
  have hε₂ : 0 < ε₂ := by positivity
  let ε₃ : ℝ := ε / (16 * (‖∇ φ x₀‖ + 1))
  have hε₃ : 0 < ε₃ := by positivity
  have h_x₀ : ∀ᶠ w in 𝓝 x₀,
      DifferentiableAt ℝ φ w ∧
      dist (fderiv ℝ φ w) (fderiv ℝ φ x₀) < ε₂ ∧
      dist (ℓ w) (ℓ x₀) < ε / 16 ∧
      dist (φ w) (φ x₀) < min 1 (ε / (16 * (|lam| + 1))) ∧
      (∀ a ∈ U, ‖f w a q - f x₀ a q‖ ≤ 1) ∧
      (∀ a ∈ U, ‖f w a q - f x₀ a q‖ ≤ ε₃) := by
    refine (hφ.eventually (by simp)).mono (fun _ hw ↦ hw.differentiableAt_one) |>.and ?_
    refine ((hφ.continuousAt_fderiv one_ne_zero).eventually
      (Metric.ball_mem_nhds _ hε₂)).and ?_
    refine (hℓ.eventually (Metric.ball_mem_nhds _ (by positivity))).and ?_
    refine (hφ.continuousAt.eventually
      (Metric.ball_mem_nhds _ (lt_min one_pos (by positivity)))).and ?_
    exact (Metric.eventually_nhds_iff_ball.mpr (hf_unif 1 one_pos)).and
      (Metric.eventually_nhds_iff_ball.mpr (hf_unif ε₃ hε₃))
  obtain ⟨r₀, hr₀, hx₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp h_x₀
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) lam 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-lam) * t) (-lam) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
      simpa using h1.exp
    have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
    have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - fun t ↦ Real.exp (-lam * t)) =
        fun t ↦ 1 - Real.exp (-lam * t) := rfl
    rw [hfn] at h0
    simpa using h0
  have h_0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (t⁻¹ * (1 - Real.exp (-lam * t))) lam < ε / (16 * (|φ x₀| + 2)) ∧
      dist (Real.exp (-lam * t)) 1 < ε / (16 * G) := by
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - Real.exp (-lam * t)))
        (𝓝[>] (0 : ℝ)) (𝓝 lam) := by
      simpa [smul_eq_mul] using hexp_deriv.tendsto_slope_zero_right
    have hcont_exp : ContinuousAt (fun t : ℝ ↦ Real.exp (-lam * t)) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    have hslope_pos : 0 < ε / (16 * (|φ x₀| + 2)) := by positivity
    have hG_pos : 0 < ε / (16 * G) := by positivity
    have h_exp_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (Real.exp (-lam * t)) 1 < ε / (16 * G) := by
      simpa using Metric.tendsto_nhds.mp (hcont_exp.tendsto.mono_left nhdsWithin_le_nhds)
        (ε / (16 * G)) hG_pos
    exact (hslope.eventually (Metric.ball_mem_nhds _ hslope_pos)).and h_exp_ev
  obtain ⟨r_h, hr_h, hh_ball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h_0
  let R : ℝ := min r₀ (δ₁ / 2)
  have hR : 0 < R := lt_min hr₀ (half_pos hδ₁)
  let δ : ℝ := min (R / (2 * (M_f + M_r + 1))) (min r_h (min 1 (ε / (16 * (|lam| + 1)))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hr_h (lt_min one_pos (by positivity)))
  refine ⟨δ, hδ, fun {h Δx z c} hh hh_lt hΔx hMr_le hz_dist hc_abs ↦ ?_⟩
  let x_z := euclidGridNode Δx z
  have hδ_le_R2 : δ ≤ R / 2 := by
    have h2 : 2 ≤ 2 * (M_f + M_r + 1) := by linarith
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_left hR.le (by norm_num) h2)
  have hxz_R2 : x_z ∈ Metric.ball x₀ (R / 2) := hz_dist.trans_le hδ_le_R2
  have hxz_R : x_z ∈ Metric.ball x₀ R := Metric.ball_subset_ball (half_le_self hR.le) hxz_R2
  have hxz_r₀ : x_z ∈ Metric.ball x₀ r₀ := Metric.ball_subset_ball (min_le_left _ _) hxz_R
  have hf_loc : ∀ a ∈ U, ‖f x_z a q‖ ≤ M_f := fun a ha ↦ by
    have hdiff_f := (hx₀_ball x_z hxz_r₀).2.2.2.2.1 a ha
    have htri := norm_le_norm_sub_add (f x_z a q) (f x₀ a q)
    linarith [hMf_bound a ha]
  have hy_R : ∀ a ∈ U, x_z + h • f x_z a q ∈ Metric.ball x₀ R := fun a ha ↦ by
    rw [Metric.mem_ball]
    have hstep : ‖h • f x_z a q‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      have h1 : h * ‖f x_z a q‖ ≤ (R / (2 * (M_f + M_r + 1))) * M_f :=
        mul_le_mul (hh_lt.le.trans (min_le_left _ _)) (hf_loc a ha) (norm_nonneg _)
          (by positivity)
      have h2 : (R / (2 * (M_f + M_r + 1))) * M_f ≤ R / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hR]
      linarith
    have hdist_y : dist (x_z + h • f x_z a q) x₀ ≤ dist x_z x₀ + ‖h • f x_z a q‖ := by
      rw [dist_eq_norm, show x_z + h • f x_z a q - x₀ = (x_z - x₀) + h • f x_z a q by abel]
      exact (norm_add_le _ _).trans_eq (by rw [dist_eq_norm])
    linarith [show dist x_z x₀ < R / 2 from hxz_R2]
  have hΔx_lt : Δx < δ₁ / 2 := by
    have h1 : Δx ≤ M_r * (R / (2 * (M_f + M_r + 1))) :=
      hMr_le.trans (mul_le_mul_of_nonneg_left (hh_lt.le.trans (min_le_left _ _)) hMr)
    have h2 : M_r * (R / (2 * (M_f + M_r + 1))) ≤ R / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hR]
    have h3 : R / 2 ≤ (δ₁ / 2) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [half_pos hδ₁]
  have hb_phi : BddBelow { r : ℝ | ∃ a ∈ U,
      r = euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q) } := by
    refine ⟨-|φ x₀| - (1 + ε₁ * (δ₁ / 2)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hy_d1 : x_z + h • f x_z a q ∈ Metric.ball x₀ (δ₁ / 2) :=
      Metric.ball_subset_ball (min_le_right _ _) (hy_R a ha)
    have hy_r₀ : x_z + h • f x_z a q ∈ Metric.ball x₀ r₀ :=
      Metric.ball_subset_ball (min_le_left _ _) (hy_R a ha)
    have h1 := hinterp hΔx hΔx_lt hy_d1
    have h2 : dist (φ (x_z + h • f x_z a q)) (φ x₀) < 1 :=
      (hx₀_ball _ hy_r₀).2.2.2.1.trans_le (min_le_left _ _)
    have h3 : ε₁ * Δx ≤ ε₁ * (δ₁ / 2) := mul_le_mul_of_nonneg_left hΔx_lt.le hε₁.le
    rw [Real.dist_eq] at h2
    linarith [(abs_le.mp h1).1, (abs_lt.mp h2).1, neg_abs_le (φ x₀)]
  rw [slContStep_residual_rewrite hΔx hh hU f ℓ φ q z c hb_phi]
  have hh_mem : h ∈ Set.Ioo 0 r_h :=
    ⟨hh, hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hslope_lt, hexp_lt⟩ := hh_ball hh_mem
  have hunif : ∀ a ∈ U,
      |(Real.exp (-lam * h) * (φ x_z - euclidGridInterp Δx
          (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h - ℓ x_z) -
        (-⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀)| ≤ ε / 2 := by
    intro a ha
    let y_a := x_z + h • f x_z a q
    let Q_a := (φ x_z - euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) y_a) / h
    let R_a := -⟪f x₀ a q, ∇ φ x₀⟫_ℝ
    have hy_d1 : y_a ∈ Metric.ball x₀ (δ₁ / 2) :=
      Metric.ball_subset_ball (min_le_right _ _) (hy_R a ha)
    have hI_err : |(φ y_a - euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) y_a) / h| ≤
        ε / 16 := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      calc |φ y_a - euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) y_a|
          = |euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) y_a - φ y_a| := abs_sub_comm _ _
        _ ≤ ε₁ * Δx := hinterp hΔx hΔx_lt hy_d1
        _ ≤ ε₁ * (M_r * h) := mul_le_mul_of_nonneg_left hMr_le hε₁.le
        _ ≤ ε₁ * ((M_r + 1) * h) := by gcongr; linarith
        _ = (ε / 16) * h := by dsimp [ε₁]; field_simp [(show 0 < M_r + 1 by positivity).ne']
    have hmvt_err : |(φ x_z - φ y_a) / h - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ)| ≤ ε / 16 := by
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ φ u - fderiv ℝ φ x₀ u
      have hg_fderiv : ∀ w ∈ Metric.ball x₀ r₀,
          HasFDerivAt g (fderiv ℝ φ w - fderiv ℝ φ x₀) w := fun w hw ↦
        (hx₀_ball w hw).1.hasFDerivAt.sub (fderiv ℝ φ x₀).hasFDerivAt
      have hg_bound : ∀ w ∈ Metric.ball x₀ r₀, ‖fderiv ℝ φ w - fderiv ℝ φ x₀‖ ≤ ε₂ :=
        fun w hw ↦ by simpa [dist_eq_norm] using (hx₀_ball w hw).2.1.le
      have hy_r₀ : y_a ∈ Metric.ball x₀ r₀ := Metric.ball_subset_ball (min_le_left _ _) (hy_R a ha)
      have hmvt := (convex_ball x₀ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw ↦ (hg_fderiv w hw).hasFDerivWithinAt) hg_bound hxz_r₀ hy_r₀
      have hdiff_g : g y_a - g x_z = φ y_a - φ x_z - h * ⟪f x_z a q, ∇ φ x₀⟫_ℝ := by
        have hlin : fderiv ℝ φ x₀ y_a - fderiv ℝ φ x₀ x_z = h * ⟪f x_z a q, ∇ φ x₀⟫_ℝ := by
          rw [← map_sub, show y_a - x_z = h • f x_z a q by simp [y_a], map_smul, smul_eq_mul,
            ← inner_gradient_left, real_inner_comm]
        simp only [g]; linarith
      rw [hdiff_g, Real.norm_eq_abs, show y_a - x_z = h • f x_z a q by simp [y_a],
        norm_smul, Real.norm_of_nonneg hh.le] at hmvt
      have hdiv : |(φ x_z - φ y_a) / h - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ)| ≤ ε₂ * ‖f x_z a q‖ := by
        rw [show (φ x_z - φ y_a) / h - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ) =
            -(φ y_a - φ x_z - h * ⟪f x_z a q, ∇ φ x₀⟫_ℝ) / h by field_simp [hh.ne']; ring,
          abs_div, abs_neg, abs_of_pos hh, div_le_iff₀ hh]
        linarith
      calc |(φ x_z - φ y_a) / h - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ)|
          ≤ ε₂ * ‖f x_z a q‖ := hdiv
        _ ≤ ε₂ * M_f := mul_le_mul_of_nonneg_left (hf_loc a ha) hε₂.le
        _ ≤ ε₂ * (M_f + 1) := by gcongr; linarith
        _ = ε / 16 := by dsimp [ε₂]; field_simp [(show 0 < M_f + 1 by positivity).ne']
    have hf_err : |(-⟪f x_z a q, ∇ φ x₀⟫_ℝ) - R_a| ≤ ε / 16 := by
      have hf3' := (hx₀_ball x_z hxz_r₀).2.2.2.2.2 a ha
      have hlin : (-⟪f x_z a q, ∇ φ x₀⟫_ℝ) - R_a = -⟪f x_z a q - f x₀ a q, ∇ φ x₀⟫_ℝ := by
        dsimp [R_a]
        rw [inner_sub_left]
        ring
      rw [hlin, abs_neg]
      calc |⟪f x_z a q - f x₀ a q, ∇ φ x₀⟫_ℝ|
          ≤ ‖f x_z a q - f x₀ a q‖ * ‖∇ φ x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ε₃ * ‖∇ φ x₀‖ := mul_le_mul_of_nonneg_right hf3' (norm_nonneg _)
        _ ≤ ε₃ * (‖∇ φ x₀‖ + 1) := by gcongr; linarith
        _ = ε / 16 := by dsimp [ε₃]; field_simp [(show 0 < ‖∇ φ x₀‖ + 1 by positivity).ne']
    have hQa_err : |Q_a - R_a| ≤ 3 * (ε / 16) := by
      have hsplit : Q_a - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ) =
          ((φ x_z - φ y_a) / h - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ)) +
          (φ y_a - euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) y_a) / h := by
        dsimp [Q_a]; ring
      have hQa1 : |Q_a - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ)| ≤ ε / 16 + ε / 16 := by
        rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hmvt_err hI_err)
      have htri := abs_add_le (Q_a - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ)) ((-⟪f x_z a q, ∇ φ x₀⟫_ℝ) - R_a)
      rw [show Q_a - (-⟪f x_z a q, ∇ φ x₀⟫_ℝ) + ((-⟪f x_z a q, ∇ φ x₀⟫_ℝ) - R_a) = Q_a - R_a by
        ring] at htri
      linarith
    have hQ_bdd : |Q_a| ≤ G := by
      have hRa : |R_a| ≤ ‖∇ φ x₀‖ * M_f := by
        dsimp [R_a]; rw [abs_neg]
        calc |⟪f x₀ a q, ∇ φ x₀⟫_ℝ| ≤ ‖f x₀ a q‖ * ‖∇ φ x₀‖ := abs_real_inner_le_norm _ _
          _ ≤ (M_f - 1) * ‖∇ φ x₀‖ := mul_le_mul_of_nonneg_right (hMf_bound a ha) (norm_nonneg _)
          _ ≤ ‖∇ φ x₀‖ * M_f := by nlinarith [norm_nonneg (∇ φ x₀)]
      have hQ_abs := abs_add_le (Q_a - R_a) R_a
      rw [show Q_a - R_a + R_a = Q_a by ring] at hQ_abs
      linarith
    have hexp_err : |(Real.exp (-lam * h) - 1) * Q_a| ≤ ε / 16 := by
      rw [abs_mul]
      rw [Real.dist_eq] at hexp_lt
      calc |Real.exp (-lam * h) - 1| * |Q_a|
          ≤ (ε / (16 * G)) * G := mul_le_mul hexp_lt.le hQ_bdd (abs_nonneg _) (by positivity)
        _ = ε / 16 := by field_simp [hG.ne']
    have hℓ_err : |ℓ x_z - ℓ x₀| ≤ ε / 16 := by
      simpa [Real.dist_eq] using (hx₀_ball x_z hxz_r₀).2.2.1.le
    have hfull : Real.exp (-lam * h) * (φ x_z - euclidGridInterp Δx
          (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h - ℓ x_z -
        (-⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀) =
        (Real.exp (-lam * h) - 1) * Q_a + (Q_a - R_a) - (ℓ x_z - ℓ x₀) := by
      dsimp [Q_a, R_a, y_a]; ring
    rw [hfull]
    have htri1 := abs_sub ((Real.exp (-lam * h) - 1) * Q_a + (Q_a - R_a)) (ℓ x_z - ℓ x₀)
    have htri2 := abs_add_le ((Real.exp (-lam * h) - 1) * Q_a) (Q_a - R_a)
    linarith
  have hB_bdd : BddAbove { r : ℝ | ∃ a ∈ U, r = -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ } := by
    refine ⟨M_f * ‖∇ φ x₀‖ + |ℓ x₀|, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h1 : |-⟪f x₀ a q, ∇ φ x₀⟫_ℝ| ≤ M_f * ‖∇ φ x₀‖ := by
      rw [abs_neg]
      calc |⟪f x₀ a q, ∇ φ x₀⟫_ℝ| ≤ ‖f x₀ a q‖ * ‖∇ φ x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ M_f * ‖∇ φ x₀‖ := mul_le_mul_of_nonneg_right (by linarith [hMf_bound a ha])
            (norm_nonneg _)
    linarith [(abs_le.mp h1).2, neg_abs_le (ℓ x₀), le_abs_self (ℓ x₀)]
  have hA_bdd : BddAbove { r : ℝ | ∃ a ∈ U, r = Real.exp (-lam * h) * (φ x_z -
      euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h -
      ℓ x_z } := by
    obtain ⟨MB, hMB⟩ := hB_bdd
    refine ⟨MB + ε / 2, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h1 := (abs_le.mp (hunif a ha)).2
    have h2 := hMB ⟨a, ha, rfl⟩
    linarith
  have hsup_err := abs_sSup_sub_sSup_le_of_forall hU hA_bdd hB_bdd hunif
  have hφ_err : |((1 - Real.exp (-lam * h)) / h) * (φ x_z + c) - lam * φ x₀| ≤ ε / 2 := by
    have hφ_ball := (hx₀_ball x_z hxz_r₀).2.2.2.1
    rw [Real.dist_eq] at hφ_ball hslope_lt
    have hc_small : |c| ≤ min 1 (ε / (16 * (|lam| + 1))) :=
      hc_abs.le.trans ((min_le_right _ _).trans ((min_le_right _ _)))
    have hφ_small : |φ x_z - φ x₀| ≤ min 1 (ε / (16 * (|lam| + 1))) := hφ_ball.le
    have hsum_bdd : |φ x_z + c| ≤ |φ x₀| + 2 := by
      have h1 : |φ x_z| ≤ |φ x₀| + 1 := by
        have htri := abs_add_le (φ x_z - φ x₀) (φ x₀)
        rw [sub_add_cancel] at htri
        linarith [hφ_small.trans (min_le_left _ _)]
      have h2 := abs_add_le (φ x_z) c
      linarith [hc_small.trans (min_le_left _ _)]
    have ht1 : |((1 - Real.exp (-lam * h)) / h - lam) * (φ x_z + c)| ≤ ε / 16 := by
      rw [abs_mul]
      have hslope' : |(1 - Real.exp (-lam * h)) / h - lam| ≤ ε / (16 * (|φ x₀| + 2)) := by
        simpa [div_eq_inv_mul] using hslope_lt.le
      calc |(1 - Real.exp (-lam * h)) / h - lam| * |φ x_z + c|
          ≤ (ε / (16 * (|φ x₀| + 2))) * (|φ x₀| + 2) :=
            mul_le_mul hslope' hsum_bdd (abs_nonneg _) (by positivity)
        _ = ε / 16 := by field_simp [(show 0 < |φ x₀| + 2 by positivity).ne']
    have ht2 : |lam * (φ x_z - φ x₀)| ≤ ε / 16 := by
      rw [abs_mul]
      calc |lam| * |φ x_z - φ x₀|
          ≤ |lam| * (ε / (16 * (|lam| + 1))) :=
            mul_le_mul_of_nonneg_left (hφ_small.trans (min_le_right _ _)) (abs_nonneg _)
        _ ≤ (|lam| + 1) * (ε / (16 * (|lam| + 1))) := by gcongr; linarith
        _ = ε / 16 := by field_simp [(show 0 < |lam| + 1 by positivity).ne']
    have ht3 : |lam * c| ≤ ε / 16 := by
      rw [abs_mul]
      calc |lam| * |c|
          ≤ |lam| * (ε / (16 * (|lam| + 1))) :=
            mul_le_mul_of_nonneg_left (hc_small.trans (min_le_right _ _)) (abs_nonneg _)
        _ ≤ (|lam| + 1) * (ε / (16 * (|lam| + 1))) := by gcongr; linarith
        _ = ε / 16 := by field_simp [(show 0 < |lam| + 1 by positivity).ne']
    have hsplit : ((1 - Real.exp (-lam * h)) / h) * (φ x_z + c) - lam * φ x₀ =
        ((1 - Real.exp (-lam * h)) / h - lam) * (φ x_z + c) + lam * (φ x_z - φ x₀) + lam * c := by
      ring
    rw [hsplit]
    have h1 := abs_add_le
      (((1 - Real.exp (-lam * h)) / h - lam) * (φ x_z + c) + lam * (φ x_z - φ x₀)) (lam * c)
    have h2 := abs_add_le
      (((1 - Real.exp (-lam * h)) / h - lam) * (φ x_z + c)) (lam * (φ x_z - φ x₀))
    linarith
  have hfinal := abs_add_le
    (((1 - Real.exp (-lam * h)) / h) * (φ x_z + c) - lam * φ x₀)
    (sSup { r : ℝ | ∃ a ∈ U, r = Real.exp (-lam * h) * (φ x_z -
      euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h -
      ℓ x_z } -
      sSup { r : ℝ | ∃ a ∈ U, r = -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ })
  have hsum_eq :
      ((1 - Real.exp (-lam * h)) / h) * (φ x_z + c) - lam * φ x₀ +
      (sSup { r : ℝ | ∃ a ∈ U, r = Real.exp (-lam * h) * (φ x_z -
        euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h -
        ℓ x_z } -
        sSup { r : ℝ | ∃ a ∈ U, r = -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ }) =
      ((1 - Real.exp (-lam * h)) / h) * (φ x_z + c) +
      sSup { r : ℝ | ∃ a ∈ U, r = Real.exp (-lam * h) * (φ x_z -
        euclidGridInterp Δx (fun w ↦ φ (euclidGridNode Δx w)) (x_z + h • f x_z a q)) / h -
        ℓ x_z } -
      (lam * φ x₀ + sSup { r : ℝ | ∃ a ∈ U, r = -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ }) := by ring
  rw [hsum_eq] at hfinal
  exact hfinal.trans (by linarith)

/-- Filter convergence of the semi-Lagrangian continuation residual to the continuous HJB
operator for any $C^1$ test function along `Δx ≤ M_r * h`. -/
theorem tendsto_slContStep_consistency {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (q : Q) {x₀ : EuclideanSpace ℝ (Fin d)}
    (lam : ℝ) {M_r : ℝ} (hMr : 0 ≤ M_r)
    (hℓ : ContinuousAt ℓ x₀) (hf_bdd : ∃ M_f : ℝ, ∀ a ∈ U, ‖f x₀ a q‖ ≤ M_f)
    (hf_unif : ∀ ε > 0, ∃ r > 0, ∀ x ∈ Metric.ball x₀ r, ∀ a ∈ U, ‖f x a q - f x₀ a q‖ ≤ ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffAt ℝ 1 φ x₀) :
    Filter.Tendsto
      (fun p : ℝ × ℝ × (Fin d → ℤ) × ℝ ↦
        (φ (euclidGridNode p.2.1 p.2.2.1) + p.2.2.2 -
          slContStep p.2.1 p.1 lam U f ℓ
            (fun w ↦ φ (euclidGridNode p.2.1 w) + p.2.2.2) q p.2.2.1) / p.1)
      (slConsistencyFilter x₀ M_r)
      (𝓝 (lam * φ x₀ + sSup { r : ℝ | ∃ a ∈ U, r = -⟪f x₀ a q, ∇ φ x₀⟫_ℝ - ℓ x₀ })) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_slContStep_consistency_le hU f ℓ q lam hMr hℓ hf_bdd
    hf_unif hφ (half_pos hε)
  rw [slConsistencyFilter_def, Filter.eventually_inf_principal]
  have hmem : { p : ℝ × ℝ × (Fin d → ℤ) × ℝ |
      p.1 ∈ Set.Ioo (0 : ℝ) δ ∧ p.2.1 ∈ Set.Ioo (0 : ℝ) δ ∧
      euclidGridNode p.2.1 p.2.2.1 ∈ Metric.ball x₀ δ ∧ p.2.2.2 ∈ Metric.ball (0 : ℝ) δ } ∈
      Filter.comap
        (fun p : ℝ × ℝ × (Fin d → ℤ) × ℝ ↦
          (p.1, p.2.1, euclidGridNode p.2.1 p.2.2.1, p.2.2.2))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ)) := by
    refine Filter.mem_comap.mpr ⟨Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ ×ˢ Metric.ball x₀ δ ×ˢ Metric.ball 0 δ,
      ?_, fun _ hp ↦ hp⟩
    exact Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ)
      (Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ)
        (Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ) (Metric.ball_mem_nhds _ hδ)))
  filter_upwards [hmem] with p hp hMr_le
  rw [Real.dist_eq]
  have h_le := hbound hp.1.1 hp.1.2 hp.2.1.1 hMr_le hp.2.2.1
    (by simpa [Real.dist_eq] using hp.2.2.2)
  linarith

end Consistency

section Witnesses

private lemma euclidGridInterp_fin2_sq_half_zero {Δx : ℝ} (hΔx : 0 < Δx) :
    euclidGridInterp Δx (fun z ↦ ‖euclidGridNode Δx z‖ ^ 2) (!₂[Δx / 2, 0]) =
      Δx ^ 2 / 2 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[Δx / 2, 0]
  have hx : Fin.append (fun _ : Fin 1 ↦ Δx / 2) (fun _ : Fin 1 ↦ (0 : ℝ)) = x.ofLp := by
    ext i
    fin_cases i
    · change Fin.append (fun _ : Fin 1 ↦ Δx / 2) (fun _ : Fin 1 ↦ (0 : ℝ))
        (Fin.castAdd 1 0) = Δx / 2
      exact Fin.append_left _ _ 0
    · change Fin.append (fun _ : Fin 1 ↦ Δx / 2) (fun _ : Fin 1 ↦ (0 : ℝ))
        (Fin.natAdd 1 0) = 0
      exact Fin.append_right _ _ 0
  rw [euclidGridInterp_def, ← hx, gridTensorInterp_append (r := 1) (s := 1)]
  have hcell : ∀ u : ℝ, activeGridCell (ι := Fin 1) Δx (fun _ ↦ u) =
      {fun _ ↦ ⌊u / Δx⌋, fun _ ↦ ⌊u / Δx⌋ + 1} := fun u ↦ by
    ext z
    rw [mem_activeGridCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      rcases hz 0 with h0 | h1
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h1
    · rintro (rfl | rfl) i <;> simp
  have hf1 : (⌊(Δx / 2) / Δx⌋ : ℤ) = 0 := by
    rw [show (Δx / 2) / Δx = 1 / 2 by field_simp [hΔx.ne']]
    exact Int.floor_eq_iff.mpr (by norm_num)
  have hf2 : (⌊(0 : ℝ) / Δx⌋ : ℤ) = 0 := by simp
  have hcell1 : activeGridCell (ι := Fin 1) Δx (fun _ ↦ Δx / 2) =
      {fun _ ↦ (0 : ℤ), fun _ ↦ (1 : ℤ)} := by rw [hcell, hf1]; rfl
  have hcell2 : activeGridCell (ι := Fin 1) Δx (fun _ ↦ (0 : ℝ)) =
      {fun _ ↦ (0 : ℤ), fun _ ↦ (1 : ℤ)} := by rw [hcell, hf2]; rfl
  have hne : (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ (fun _ : Fin 1 ↦ (1 : ℤ)) := fun hc ↦ by
    have := congr_fun hc 0; omega
  rw [hcell1, hcell2, Finset.sum_pair hne]
  simp only [Finset.sum_pair hne, gridTensorHat_def, Fin.prod_univ_one, hat1D_def,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, euclidGridNode_apply]
  have ha : ∀ a b : ℤ,
      Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (0 : Fin 2) = a ∧
      Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (1 : Fin 2) = b := fun a b ↦
    ⟨by change Fin.append _ _ (Fin.castAdd 1 0) = a; exact Fin.append_left _ _ 0,
     by change Fin.append _ _ (Fin.natAdd 1 0) = b; exact Fin.append_right _ _ 0⟩
  simp only [(ha 0 0).1, (ha 0 0).2, (ha 0 1).1, (ha 0 1).2,
    (ha 1 0).1, (ha 1 0).2, (ha 1 1).1, (ha 1 1).2,
    Int.cast_zero, Int.cast_one, zero_mul, one_mul, sub_zero, zero_sub, zero_div]
  rw [show (Δx / 2) / Δx = 1 / 2 by field_simp [hΔx.ne'],
    show (Δx / 2 - Δx) / Δx = -1 / 2 by field_simp [hΔx.ne']; ring,
    neg_div, div_self hΔx.ne']
  norm_num
  ring

/-- Consistency sharpness witness without `Δx ≤ M_r * h`: for `φ y = ‖y‖^2`, `f = 0`,
`x = (Δx / 2, 0)`, and parabolic scaling `h = Δx^2`, the interpolation-divided residual equals
`1 / 4` identically for all `Δx > 0`. -/
private theorem euclidGridInterp_sharpness_parabolic_scaling {Δx : ℝ} (hΔx : 0 < Δx) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := !₂[Δx / 2, 0]
    |euclidGridInterp Δx (fun z ↦ φ (euclidGridNode Δx z)) x - φ x| / (Δx ^ 2) = 1 / 4 := by
  intro φ x
  have hI := euclidGridInterp_fin2_sq_half_zero hΔx
  have hx : φ x = Δx ^ 2 / 4 := by
    dsimp [φ, x]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      abs_zero, add_zero]
    rw [abs_of_pos (half_pos hΔx)]
    ring
  rw [show (fun z ↦ φ (euclidGridNode Δx z)) = fun z ↦ ‖euclidGridNode Δx z‖ ^ 2 by rfl,
    hI, hx, show Δx ^ 2 / 2 - Δx ^ 2 / 4 = Δx ^ 2 / 4 by ring,
    abs_of_nonneg (by positivity)]
  field_simp [hΔx.ne']

/-- Failure of residual vanishing for the discounted off-grid SL residual when `h = Δx^2`
(`lam = 1`, `f = 0`, `ℓ = 0`, `φ y = ‖y‖^2`): the divided residual converges to `-1 / 4 ≠ 0`
as `Δx → 0⁺`. -/
private theorem slResidual_sharpness_parabolic_scaling :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
    Filter.Tendsto
      (fun Δx : ℝ ↦
        (φ !₂[Δx / 2, 0] -
          Real.exp (-1 * Δx ^ 2) *
            euclidGridInterp Δx (fun z ↦ φ (euclidGridNode Δx z)) !₂[Δx / 2, 0]) /
        (Δx ^ 2))
      (𝓝[>] 0) (𝓝 (-1 / 4 : ℝ)) := by
  intro φ
  have h_eq : ∀ᶠ Δx in 𝓝[>] (0 : ℝ),
      (φ !₂[Δx / 2, 0] -
        Real.exp (-1 * Δx ^ 2) *
          euclidGridInterp Δx (fun z ↦ φ (euclidGridNode Δx z)) !₂[Δx / 2, 0]) /
        (Δx ^ 2) =
      1 / 4 - (1 / 2) * Real.exp (-Δx ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with Δx hΔx
    have hΔx_pos : 0 < Δx := hΔx
    have hI := euclidGridInterp_fin2_sq_half_zero hΔx_pos
    have hx : φ !₂[Δx / 2, 0] = Δx ^ 2 / 4 := by
      dsimp [φ]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        abs_zero, add_zero]
      rw [abs_of_pos (half_pos hΔx_pos)]
      ring
    rw [show (fun z ↦ φ (euclidGridNode Δx z)) = fun z ↦ ‖euclidGridNode Δx z‖ ^ 2 by rfl,
      hI, hx]
    field_simp [hΔx_pos.ne']
  rw [Filter.tendsto_congr' h_eq]
  have hcont : Continuous fun Δx : ℝ ↦ 1 / 4 - (1 / 2) * Real.exp (-Δx ^ 2) := by fun_prop
  have hlim : 1 / 4 - (1 / 2) * Real.exp (-(0 : ℝ) ^ 2) = (-1 / 4 : ℝ) := by norm_num
  rw [← hlim]
  exact (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

end Witnesses

end PaperLib.NumericalAnalysis
