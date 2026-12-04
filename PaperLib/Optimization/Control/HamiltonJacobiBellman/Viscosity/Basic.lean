module

public import PaperLib.Optimization.Control.HamiltonJacobiBellman.Bolza
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Bellman Hamiltonian and Terminal-Value HJB Viscosity Existence

Bellman Hamiltonian calculus, Crandall–Lions terminal-value viscosity subsolutions, supersolutions,
and solutions on `EuclideanSpace ℝ (Fin d) × [t₀, T]`, classical differentiability bridges, and
existence of the discounted Bolza value function `OptimalControl.bolzaValue` as a bounded
viscosity solution via Bellman's Dynamic Programming Principle:

1. Bellman Hamiltonian (`OptimalControl.bellmanHamiltonian`), compact attainment
   (`OptimalControl.exists_mem_argmax_bellmanHamiltonian`), `(x, p)`-Lipschitz estimates, and
   temporal continuity.
2. Crandall–Lions terminal-value viscosity subsolutions, supersolutions, and solutions
   (`OptimalControl.IsTerminalHJBSubsol`, `OptimalControl.IsTerminalHJBSupersol`,
   `OptimalControl.IsTerminalHJBSol`), space-time Fréchet decomposition, and classical bridges.
3. Existence: `OptimalControl.bolzaValue` is a viscosity subsolution
   (`OptimalControl.isTerminalHJBSubsol_bolzaValue`), viscosity supersolution
   (`OptimalControl.isTerminalHJBSupersol_bolzaValue`), and viscosity solution
   (`OptimalControl.isTerminalHJBSol_bolzaValue`).

## Main declarations

* `OptimalControl.bellmanHamiltonian`, `OptimalControl.exists_mem_argmax_bellmanHamiltonian`,
  `OptimalControl.abs_bellmanHamiltonian_sub_le_grad`,
  `OptimalControl.abs_bellmanHamiltonian_sub_le_state`,
  `OptimalControl.abs_bellmanHamiltonian_sub_le_state_grad`,
  `OptimalControl.continuousOn_bellmanHamiltonian_time`.
* `OptimalControl.IsTerminalHJBSubsol`, `OptimalControl.IsTerminalHJBSupersol`,
  `OptimalControl.IsTerminalHJBSol`, `OptimalControl.isTerminalHJBSubsol_iff`,
  `OptimalControl.isTerminalHJBSupersol_iff`, `OptimalControl.isTerminalHJBSol_iff`,
  `OptimalControl.le_of_isTerminalHJBSubsol_differentiableAt`,
  `OptimalControl.ge_of_isTerminalHJBSupersol_differentiableAt`,
  `OptimalControl.eq_of_isTerminalHJBSol_differentiableAt`,
  `OptimalControl.isTerminalHJBSubsol_of_classical`,
  `OptimalControl.isTerminalHJBSupersol_of_classical`,
  `OptimalControl.isTerminalHJBSol_of_classical`.
* `OptimalControl.isTerminalHJBSubsol_bolzaValue`,
  `OptimalControl.isTerminalHJBSupersol_bolzaValue`,
  `OptimalControl.isTerminalHJBSol_bolzaValue`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped Gradient NNReal Topology

namespace OptimalControl

/-! ### Section 1: Bellman Hamiltonian, compact attainment, and regularity -/

section BellmanHamiltonian

private lemma abs_csSup_image_sub_le {U : Type*} {A : Set U} (hA : A.Nonempty)
    {φ₁ φ₂ : U → ℝ} (hb₁ : BddAbove (φ₁ '' A)) (hb₂ : BddAbove (φ₂ '' A)) {C : ℝ}
    (hle : ∀ a ∈ A, |φ₁ a - φ₂ a| ≤ C) :
    |sSup (φ₁ '' A) - sSup (φ₂ '' A)| ≤ C := by
  have hC : 0 ≤ C := let ⟨a, ha⟩ := hA; (abs_nonneg _).trans (hle a ha)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h : sSup (φ₂ '' A) ≤ sSup (φ₁ '' A) + C := by
      refine csSup_le (hA.image φ₂) ?_
      rintro _ ⟨a, ha, rfl⟩
      have h1 := le_csSup hb₁ ⟨a, ha, rfl⟩
      have h2 := (abs_le.mp (hle a ha)).1
      linarith
    linarith
  · have h : sSup (φ₁ '' A) ≤ sSup (φ₂ '' A) + C := by
      refine csSup_le (hA.image φ₁) ?_
      rintro _ ⟨a, ha, rfl⟩
      have h1 := le_csSup hb₂ ⟨a, ha, rfl⟩
      have h2 := (abs_le.mp (hle a ha)).2
      linarith
    linarith

/-- Uniform temporal oscillation control of a jointly continuous map on `K × A × [t₁, t₂]`
for compact `K` and `A`. -/
theorem compact_prod_time_uniform_osc {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    {K : Set X} {A : Set U} (hK : IsCompact K) (hA : IsCompact A) {t₁ t₂ : ℝ}
    {Φ : X → U → ℝ → ℝ}
    (hΦ : Continuous (fun q : X × U × ℝ ↦ Φ q.1 q.2.1 q.2.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ a ∈ A, ∀ s ∈ Icc t₁ t₂, ∀ τ ∈ Icc t₁ t₂,
      |s - τ| < δ → |Φ x a s - Φ x a τ| < ε := by
  let F : ℝ → (X × U) → ℝ := fun t q ↦ Φ q.1 q.2 t
  have hF_cont : Continuous (Function.uncurry F) :=
    hΦ.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  let KA : Set (X × U) := K ×ˢ A
  have hKA : IsCompact KA := hK.prod hA
  have h_pt : ∀ s₀ ∈ Icc t₁ t₂, ∃ δs > 0, ∀ s ∈ Icc t₁ t₂, |s - s₀| < δs →
      ∀ x ∈ K, ∀ a ∈ A, |Φ x a s - Φ x a s₀| < ε / 2 := by
    intro s₀ hs₀
    obtain ⟨v, hv, hv_spec⟩ := hKA.mem_uniformity_of_prod (f := F) (s := Icc t₁ t₂)
      hF_cont.continuousOn hs₀ (Metric.dist_mem_uniformity (half_pos hε))
    rw [Metric.mem_nhdsWithin_iff] at hv
    obtain ⟨δs, hδs, hball⟩ := hv
    refine ⟨δs, hδs, fun s hs hdist x hx a ha ↦ ?_⟩
    have hs_mem : s ∈ v := hball ⟨by simpa only [mem_ball, Real.dist_eq] using hdist, hs⟩
    have hmem := hv_spec s hs_mem (x, a) ⟨hx, ha⟩
    simpa only [F, mem_ofPred_eq, Real.dist_eq] using hmem
  choose δ_fun hδ_pos hδ_spec using h_pt
  obtain ⟨t_fin, ht_sub⟩ := isCompact_Icc.elim_finite_subcover
    (fun s₀ : Icc t₁ t₂ ↦ ball (s₀ : ℝ) (δ_fun s₀ s₀.2 / 2))
    (fun _ ↦ isOpen_ball)
    (fun s₀ hs₀ ↦ mem_iUnion.mpr ⟨⟨s₀, hs₀⟩,
      by simp only [mem_ball, dist_self]; exact half_pos (hδ_pos s₀ hs₀)⟩)
  rcases t_fin.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨1, zero_lt_one, fun _ _ _ _ s hs ↦ ?_⟩
    exfalso; have := ht_sub hs; simp at this
  let δ₀ : ℝ := t_fin.inf' ht_ne (fun s₀ ↦ δ_fun s₀ s₀.2 / 2)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff ht_ne).mpr fun s₀ _ ↦ half_pos (hδ_pos s₀ s₀.2)
  refine ⟨δ₀, hδ₀, fun x hx a ha s hs τ hτ hdist ↦ ?_⟩
  obtain ⟨s₀, hs₀_fin, hs₀_ball⟩ := mem_iUnion₂.mp (ht_sub hs)
  have hδ_le : δ₀ ≤ δ_fun s₀ s₀.2 / 2 := Finset.inf'_le _ hs₀_fin
  rw [mem_ball, Real.dist_eq] at hs₀_ball
  have hs_close : |s - (s₀ : ℝ)| < δ_fun s₀ s₀.2 :=
    hs₀_ball.trans (half_lt_self (hδ_pos s₀ s₀.2))
  have hτ_close : |τ - (s₀ : ℝ)| < δ_fun s₀ s₀.2 := by
    calc |τ - (s₀ : ℝ)| = |(τ - s) + (s - (s₀ : ℝ))| := by ring_nf
      _ ≤ |τ - s| + |s - (s₀ : ℝ)| := abs_add_le _ _
      _ = |s - τ| + |s - (s₀ : ℝ)| := by rw [abs_sub_comm τ s]
      _ < δ₀ + δ_fun s₀ s₀.2 / 2 := add_lt_add hdist hs₀_ball
      _ ≤ δ_fun s₀ s₀.2 / 2 + δ_fun s₀ s₀.2 / 2 := by gcongr
      _ = δ_fun s₀ s₀.2 := add_halves _
  have h1 := hδ_spec s₀ s₀.2 s hs hs_close x hx a ha
  have h2 := hδ_spec s₀ s₀.2 τ hτ hτ_close x hx a ha
  calc |Φ x a s - Φ x a τ| = |(Φ x a s - Φ x a s₀) - (Φ x a τ - Φ x a s₀)| := by ring_nf
    _ ≤ |Φ x a s - Φ x a s₀| + |Φ x a τ - Φ x a s₀| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

section HamiltonianDef

variable {d : ℕ} {U : Type*}

/-- Bellman Hamiltonian `H(x, p, s) = sup_{a ∈ A} {-L(x, a, s) - ⟪p, f(x, a, s)⟫_ℝ}` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def bellmanHamiltonian
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ) (A : Set U)
    (x p : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  sSup ((fun a ↦ -L x a s - inner ℝ p (f x a s)) '' A)

/-- Definitional unfolding of `OptimalControl.bellmanHamiltonian`. -/
theorem bellmanHamiltonian_def
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ) (A : Set U)
    (x p : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    bellmanHamiltonian f L A x p s =
      sSup ((fun a ↦ -L x a s - inner ℝ p (f x a s)) '' A) := rfl

@[simp, grind =]
theorem bellmanHamiltonian_apply
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ) (A : Set U)
    (x p : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    bellmanHamiltonian f L A x p s =
      sSup ((fun a ↦ -L x a s - inner ℝ p (f x a s)) '' A) := rfl

end HamiltonianDef

section HamiltonianProps

variable {d : ℕ} {U : Type*} [TopologicalSpace U]

/-- `BddAbove` of the Bellman Hamiltonian image set on compact `A` under continuous `f` and `L`. -/
theorem bddAbove_bellmanHamiltonian_image_of_isCompact
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {A : Set U}
    (hA_comp : IsCompact A)
    (hf : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hL : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ L q.1 q.2.1 q.2.2))
    (x p : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    BddAbove ((fun a ↦ -L x a s - inner ℝ p (f x a s)) '' A) := by
  have hcont : Continuous (fun a : U ↦ -L x a s - inner ℝ p (f x a s)) :=
    (hL.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).neg.sub
      (continuous_const.inner (hf.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))))
  exact (hA_comp.image hcont).bddAbove

/-- `BddAbove` of the Bellman Hamiltonian image set under `IsBolzaRegularOn` for `s ∈ Icc t₀ T`. -/
theorem IsBolzaRegularOn.bddAbove_bellmanHamiltonian_image
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g s : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hs : s ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun a ↦ -L x a s - inner ℝ p (f x a s)) '' A) := by
  refine ⟨M_L + ‖p‖ * M_f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hL_bd := (abs_le.mp (hreg.abs_L_le x a ha s hs)).1
  have hf_bd : -inner ℝ p (f x a s) ≤ ‖p‖ * M_f := by
    calc -inner ℝ p (f x a s) ≤ |inner ℝ p (f x a s)| := neg_le_abs _
      _ ≤ ‖p‖ * ‖f x a s‖ := abs_real_inner_le_norm p (f x a s)
      _ ≤ ‖p‖ * M_f := mul_le_mul_of_nonneg_left (hreg.norm_f_le x a ha s hs) (norm_nonneg p)
  linarith

/-- Lower bound on `bellmanHamiltonian` at any `a ∈ A` under `IsBolzaRegularOn`. -/
theorem le_bellmanHamiltonian
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g s : ℝ} {a : U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hs : s ∈ Icc t₀ T) (ha : a ∈ A) (x p : EuclideanSpace ℝ (Fin d)) :
    -L x a s - inner ℝ p (f x a s) ≤ bellmanHamiltonian f L A x p s :=
  le_csSup (hreg.bddAbove_bellmanHamiltonian_image hs x p) ⟨a, ha, rfl⟩

/-- Upper bound characterization of `bellmanHamiltonian` under `IsBolzaRegularOn`. -/
theorem bellmanHamiltonian_le_iff
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g s c : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hs : s ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin d)) :
    bellmanHamiltonian f L A x p s ≤ c ↔
      ∀ a ∈ A, -L x a s - inner ℝ p (f x a s) ≤ c := by
  rw [bellmanHamiltonian_def, csSup_le_iff (hreg.bddAbove_bellmanHamiltonian_image hs x p)
    (hA.image _)]
  exact ⟨fun h a ha ↦ h _ ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩

/-- **Attainment of the Bellman Hamiltonian:** on a compact nonempty control set `A`, the supremum
defining `bellmanHamiltonian` is attained at some `a₀ ∈ A`. -/
theorem exists_mem_argmax_bellmanHamiltonian
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {A : Set U}
    (hA_comp : IsCompact A) (hA : A.Nonempty)
    (hf : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hL : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ L q.1 q.2.1 q.2.2))
    (x p : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ∃ a₀ ∈ A, -L x a₀ s - inner ℝ p (f x a₀ s) = bellmanHamiltonian f L A x p s := by
  let φ : U → ℝ := fun a ↦ -L x a s - inner ℝ p (f x a s)
  have hcont : Continuous φ :=
    (hL.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).neg.sub
      (continuous_const.inner (hf.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))))
  obtain ⟨a₀, ha₀, hmax⟩ := hA_comp.exists_isMaxOn hA hcont.continuousOn
  refine ⟨a₀, ha₀, le_antisymm ?_ ?_⟩
  · exact le_csSup (hA_comp.image hcont).bddAbove ⟨a₀, ha₀, rfl⟩
  · rw [bellmanHamiltonian_def]
    refine csSup_le (hA.image φ) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hmax ha

/-- Momentum-Lipschitz bound `|H(x, p₁, s) - H(x, p₂, s)| ≤ M_f * ‖p₁ - p₂‖` on `Icc t₀ T`. -/
theorem abs_bellmanHamiltonian_sub_le_grad
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g s : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hs : s ∈ Icc t₀ T) (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    |bellmanHamiltonian f L A x p₁ s - bellmanHamiltonian f L A x p₂ s| ≤
      M_f * ‖p₁ - p₂‖ := by
  refine abs_csSup_image_sub_le hA (hreg.bddAbove_bellmanHamiltonian_image hs x p₁)
    (hreg.bddAbove_bellmanHamiltonian_image hs x p₂) fun a ha ↦ ?_
  have hdiff : (-L x a s - inner ℝ p₁ (f x a s)) - (-L x a s - inner ℝ p₂ (f x a s)) =
      -inner ℝ (p₁ - p₂) (f x a s) := by rw [inner_sub_left]; ring
  rw [hdiff, abs_neg]
  calc |inner ℝ (p₁ - p₂) (f x a s)|
    _ ≤ ‖p₁ - p₂‖ * ‖f x a s‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖p₁ - p₂‖ * M_f := mul_le_mul_of_nonneg_left (hreg.norm_f_le x a ha s hs) (norm_nonneg _)
    _ = M_f * ‖p₁ - p₂‖ := mul_comm _ _

/-- State-Lipschitz bound `|H(x₁, p, s) - H(x₂, p, s)| ≤ (L_L + L_f * ‖p‖) * ‖x₁ - x₂‖` on
`Icc t₀ T`. -/
theorem abs_bellmanHamiltonian_sub_le_state
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g s : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hs : s ∈ Icc t₀ T) (x₁ x₂ p : EuclideanSpace ℝ (Fin d)) :
    |bellmanHamiltonian f L A x₁ p s - bellmanHamiltonian f L A x₂ p s| ≤
      (L_L + L_f * ‖p‖) * ‖x₁ - x₂‖ := by
  refine abs_csSup_image_sub_le hA (hreg.bddAbove_bellmanHamiltonian_image hs x₁ p)
    (hreg.bddAbove_bellmanHamiltonian_image hs x₂ p) fun a ha ↦ ?_
  have hdiff : (-L x₁ a s - inner ℝ p (f x₁ a s)) - (-L x₂ a s - inner ℝ p (f x₂ a s)) =
      -(L x₁ a s - L x₂ a s) - inner ℝ p (f x₁ a s - f x₂ a s) := by
    rw [inner_sub_right]; ring
  rw [hdiff]
  calc |-(L x₁ a s - L x₂ a s) - inner ℝ p (f x₁ a s - f x₂ a s)|
    _ ≤ |L x₁ a s - L x₂ a s| + |inner ℝ p (f x₁ a s - f x₂ a s)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (-(L x₁ a s - L x₂ a s)) (-inner ℝ p (f x₁ a s - f x₂ a s))
    _ ≤ L_L * ‖x₁ - x₂‖ + ‖p‖ * ‖f x₁ a s - f x₂ a s‖ :=
        add_le_add (hreg.abs_L_sub_le x₁ x₂ a ha s hs) (abs_real_inner_le_norm _ _)
    _ ≤ L_L * ‖x₁ - x₂‖ + ‖p‖ * (L_f * ‖x₁ - x₂‖) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hreg.norm_f_sub_le x₁ x₂ a ha s hs) (norm_nonneg p))
    _ = (L_L + L_f * ‖p‖) * ‖x₁ - x₂‖ := by ring

/-- Combined `(x, p)` perturbation bound for `bellmanHamiltonian` on `Icc t₀ T`. -/
theorem abs_bellmanHamiltonian_sub_le_state_grad
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g s : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hs : s ∈ Icc t₀ T) (x₁ x₂ p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    |bellmanHamiltonian f L A x₁ p₁ s - bellmanHamiltonian f L A x₂ p₂ s| ≤
      (L_L + L_f * ‖p₁‖) * ‖x₁ - x₂‖ + M_f * ‖p₁ - p₂‖ := by
  calc |bellmanHamiltonian f L A x₁ p₁ s - bellmanHamiltonian f L A x₂ p₂ s|
    _ = |(bellmanHamiltonian f L A x₁ p₁ s - bellmanHamiltonian f L A x₂ p₁ s) +
          (bellmanHamiltonian f L A x₂ p₁ s - bellmanHamiltonian f L A x₂ p₂ s)| := by ring_nf
    _ ≤ |bellmanHamiltonian f L A x₁ p₁ s - bellmanHamiltonian f L A x₂ p₁ s| +
          |bellmanHamiltonian f L A x₂ p₁ s - bellmanHamiltonian f L A x₂ p₂ s| := abs_add_le _ _
    _ ≤ (L_L + L_f * ‖p₁‖) * ‖x₁ - x₂‖ + M_f * ‖p₁ - p₂‖ :=
        add_le_add (abs_bellmanHamiltonian_sub_le_state hreg hA hs x₁ x₂ p₁)
          (abs_bellmanHamiltonian_sub_le_grad hreg hA hs x₂ p₁ p₂)

/-- Continuity of `s ↦ bellmanHamiltonian f L A x p s` on `Icc t₀ T` when `A` is compact and
nonempty and `f, L` are continuous. -/
theorem continuousOn_bellmanHamiltonian_time
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ} {A : Set U}
    (hA_comp : IsCompact A) (hA : A.Nonempty)
    (hf : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hL : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ L q.1 q.2.1 q.2.2))
    (x p : EuclideanSpace ℝ (Fin d)) (t₀ T : ℝ) :
    ContinuousOn (fun s ↦ bellmanHamiltonian f L A x p s) (Icc t₀ T) := by
  let Φ : Unit → U → ℝ → ℝ := fun _ a s ↦ -L x a s - inner ℝ p (f x a s)
  have hΦ_cont : Continuous (fun q : Unit × U × ℝ ↦ Φ q.1 q.2.1 q.2.2) :=
    (hL.comp (continuous_const.prodMk continuous_snd)).neg.sub
      (continuous_const.inner (hf.comp (continuous_const.prodMk continuous_snd)))
  rw [Metric.continuousOn_iff]
  intro s₁ hs₁ ε hε
  obtain ⟨δ, hδ, hosc⟩ := compact_prod_time_uniform_osc (K := ({()} : Set Unit))
    isCompact_singleton hA_comp (t₁ := t₀) (t₂ := T) hΦ_cont (half_pos hε)
  refine ⟨δ, hδ, fun s₂ hs₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbd : |bellmanHamiltonian f L A x p s₂ - bellmanHamiltonian f L A x p s₁| ≤ ε / 2 :=
    abs_csSup_image_sub_le hA
      (bddAbove_bellmanHamiltonian_image_of_isCompact hA_comp hf hL x p s₂)
      (bddAbove_bellmanHamiltonian_image_of_isCompact hA_comp hf hL x p s₁)
      fun a ha ↦ (hosc () rfl a ha s₂ hs₂ s₁ hs₁ hdist).le
  linarith

end HamiltonianProps
end BellmanHamiltonian

/-! ### Section 2: Terminal-value HJB viscosity predicates and classical bridges -/

section ViscosityPredicates

section Defs

variable {d : ℕ} {U : Type*}

/-- Crandall–Lions terminal-value HJB viscosity subsolution on
`EuclideanSpace ℝ (Fin d) × [t₀, T]` for
`-∂_s u + lam * u + bellmanHamiltonian f L A x (∇_x u) s = 0` with `u(·, T) ≤ g`. -/
@[expose] def IsTerminalHJBSubsol
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set U) (lam t₀ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ Icc t₀ T) ∧
    (∀ x, u x T ≤ g x) ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ), s₀ ∈ Ioo t₀ T →
      ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), DifferentiableAt ℝ φ (x₀, s₀) →
        IsLocalMax (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - φ p) (x₀, s₀) →
        -deriv (fun s ↦ φ (x₀, s)) s₀ + lam * u x₀ s₀ +
          bellmanHamiltonian f L A x₀ (gradient (fun x ↦ φ (x, s₀)) x₀) s₀ ≤ 0

/-- Definitional unfolding of `OptimalControl.IsTerminalHJBSubsol`. -/
theorem isTerminalHJBSubsol_def
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set U) (lam t₀ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsTerminalHJBSubsol f L g A lam t₀ T u =
      (ContinuousOn (Function.uncurry u) (univ ×ˢ Icc t₀ T) ∧
        (∀ x, u x T ≤ g x) ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ), s₀ ∈ Ioo t₀ T →
          ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), DifferentiableAt ℝ φ (x₀, s₀) →
            IsLocalMax (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - φ p) (x₀, s₀) →
            -deriv (fun s ↦ φ (x₀, s)) s₀ + lam * u x₀ s₀ +
              bellmanHamiltonian f L A x₀ (gradient (fun x ↦ φ (x, s₀)) x₀) s₀ ≤ 0) := rfl

/-- Equivalence unfolding of `OptimalControl.IsTerminalHJBSubsol`. -/
theorem isTerminalHJBSubsol_iff
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsTerminalHJBSubsol f L g A lam t₀ T u ↔
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc t₀ T) ∧
        (∀ x, u x T ≤ g x) ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ), s₀ ∈ Ioo t₀ T →
          ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), DifferentiableAt ℝ φ (x₀, s₀) →
            IsLocalMax (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - φ p) (x₀, s₀) →
            -deriv (fun s ↦ φ (x₀, s)) s₀ + lam * u x₀ s₀ +
              bellmanHamiltonian f L A x₀ (gradient (fun x ↦ φ (x, s₀)) x₀) s₀ ≤ 0 := Iff.rfl

/-- Crandall–Lions terminal-value HJB viscosity supersolution on
`EuclideanSpace ℝ (Fin d) × [t₀, T]` for
`-∂_s u + lam * u + bellmanHamiltonian f L A x (∇_x u) s = 0` with `g ≤ u(·, T)`. -/
@[expose] def IsTerminalHJBSupersol
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set U) (lam t₀ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ Icc t₀ T) ∧
    (∀ x, g x ≤ u x T) ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ), s₀ ∈ Ioo t₀ T →
      ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), DifferentiableAt ℝ φ (x₀, s₀) →
        IsLocalMin (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - φ p) (x₀, s₀) →
        0 ≤ -deriv (fun s ↦ φ (x₀, s)) s₀ + lam * u x₀ s₀ +
          bellmanHamiltonian f L A x₀ (gradient (fun x ↦ φ (x, s₀)) x₀) s₀

/-- Definitional unfolding of `OptimalControl.IsTerminalHJBSupersol`. -/
theorem isTerminalHJBSupersol_def
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set U) (lam t₀ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsTerminalHJBSupersol f L g A lam t₀ T u =
      (ContinuousOn (Function.uncurry u) (univ ×ˢ Icc t₀ T) ∧
        (∀ x, g x ≤ u x T) ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ), s₀ ∈ Ioo t₀ T →
          ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), DifferentiableAt ℝ φ (x₀, s₀) →
            IsLocalMin (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - φ p) (x₀, s₀) →
            0 ≤ -deriv (fun s ↦ φ (x₀, s)) s₀ + lam * u x₀ s₀ +
              bellmanHamiltonian f L A x₀ (gradient (fun x ↦ φ (x, s₀)) x₀) s₀) := rfl

/-- Equivalence unfolding of `OptimalControl.IsTerminalHJBSupersol`. -/
theorem isTerminalHJBSupersol_iff
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsTerminalHJBSupersol f L g A lam t₀ T u ↔
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc t₀ T) ∧
        (∀ x, g x ≤ u x T) ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ), s₀ ∈ Ioo t₀ T →
          ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), DifferentiableAt ℝ φ (x₀, s₀) →
            IsLocalMin (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - φ p) (x₀, s₀) →
            0 ≤ -deriv (fun s ↦ φ (x₀, s)) s₀ + lam * u x₀ s₀ +
              bellmanHamiltonian f L A x₀ (gradient (fun x ↦ φ (x, s₀)) x₀) s₀ := Iff.rfl

/-- Crandall–Lions terminal-value HJB viscosity solution on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`. -/
@[expose] def IsTerminalHJBSol
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set U) (lam t₀ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  IsTerminalHJBSubsol f L g A lam t₀ T u ∧ IsTerminalHJBSupersol f L g A lam t₀ T u

/-- Definitional unfolding of `OptimalControl.IsTerminalHJBSol`. -/
theorem isTerminalHJBSol_def
    (f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set U) (lam t₀ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsTerminalHJBSol f L g A lam t₀ T u =
      (IsTerminalHJBSubsol f L g A lam t₀ T u ∧ IsTerminalHJBSupersol f L g A lam t₀ T u) := rfl

@[simp, grind =]
theorem isTerminalHJBSol_iff
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsTerminalHJBSol f L g A lam t₀ T u ↔
      IsTerminalHJBSubsol f L g A lam t₀ T u ∧ IsTerminalHJBSupersol f L g A lam t₀ T u := Iff.rfl

/-- Every terminal-value HJB viscosity solution matches `g` exactly at time `T`. -/
theorem IsTerminalHJBSol.terminal_eq
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : IsTerminalHJBSol f L g A lam t₀ T u) (x : EuclideanSpace ℝ (Fin d)) :
    u x T = g x :=
  le_antisymm (hu.1.2.1 x) (hu.2.2.1 x)

end Defs

section SpaceTimeCalculus

variable {d : ℕ}

/-- Space-time partial gradient and time-derivative decomposition of the Fréchet derivative
on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem fderiv_prod_decomp {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {s₀ : ℝ} (hφ : DifferentiableAt ℝ φ (x₀, s₀)) :
    HasGradientAt (fun x ↦ φ (x, s₀)) (gradient (fun x ↦ φ (x, s₀)) x₀) x₀ ∧
      HasDerivAt (fun s ↦ φ (x₀, s)) (deriv (fun s ↦ φ (x₀, s)) s₀) s₀ ∧
      ∀ v : EuclideanSpace ℝ (Fin d) × ℝ,
        fderiv ℝ φ (x₀, s₀) v =
          inner ℝ (gradient (fun x ↦ φ (x, s₀)) x₀) v.1 +
            v.2 * deriv (fun s ↦ φ (x₀, s)) s₀ := by
  have hx_mk : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, s₀))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const s₀ x₀)
  have hs_mk : HasDerivAt (fun s : ℝ ↦ (x₀, s)) (0, 1) s₀ :=
    (hasDerivAt_const s₀ x₀).prodMk (hasDerivAt_id s₀)
  have hx_fd : HasFDerivAt (fun x ↦ φ (x, s₀))
      ((fderiv ℝ φ (x₀, s₀)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) x₀ :=
    hφ.hasFDerivAt.comp x₀ hx_mk
  have hs_hd : HasDerivAt (fun s ↦ φ (x₀, s)) (fderiv ℝ φ (x₀, s₀) (0, 1)) s₀ :=
    hφ.hasFDerivAt.comp_hasDerivAt s₀ hs_mk
  refine ⟨hx_fd.differentiableAt.hasGradientAt, hs_hd.differentiableAt.hasDerivAt, fun v ↦ ?_⟩
  have h1 : inner ℝ (gradient (fun x ↦ φ (x, s₀)) x₀) v.1 = fderiv ℝ φ (x₀, s₀) (v.1, 0) := by
    rw [inner_gradient_left, hx_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have h2 : deriv (fun s ↦ φ (x₀, s)) s₀ = fderiv ℝ φ (x₀, s₀) (0, 1) := hs_hd.deriv
  have hv_eq : v = (v.1, 0) + v.2 • ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by
    ext <;> simp
  rw [h1, h2]
  conv_lhs => rw [hv_eq]
  rw [map_add, map_smul, smul_eq_mul]

/-- Differentiability, spatial gradient, and time derivative of a separable sum `X(z.1) + S(z.2)`
on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem separable_test_derivs {X : EuclideanSpace ℝ (Fin d) → ℝ} {S : ℝ → ℝ}
    {x₀ p : EuclideanSpace ℝ (Fin d)} {s₀ q : ℝ}
    (hX : HasGradientAt X p x₀) (hS : HasDerivAt S q s₀) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ X z.1 + S z.2) (x₀, s₀) ∧
      gradient (fun x ↦ X x + S s₀) x₀ = p ∧
      deriv (fun s ↦ X x₀ + S s) s₀ = q := by
  have hdiff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ X z.1 + S z.2)
      (x₀, s₀) :=
    (hX.differentiableAt.comp (x₀, s₀) differentiableAt_fst).add
      (hS.differentiableAt.comp (x₀, s₀) differentiableAt_snd)
  have hgrad : HasGradientAt (fun x ↦ X x + S s₀) p x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hX.hasFDerivAt.add_const (S s₀)
  exact ⟨hdiff, hgrad.gradient, (hS.const_add (X x₀)).deriv⟩

end SpaceTimeCalculus

section ClassicalBridges

variable {d : ℕ} {U : Type*}

/-- Pointwise HJB subsolution inequality at any interior point `(x₀, s₀)` of differentiability. -/
theorem le_of_isTerminalHJBSubsol_differentiableAt
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T s₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : IsTerminalHJBSubsol f L g A lam t₀ T u) (hs₀ : s₀ ∈ Ioo t₀ T)
    (hd : DifferentiableAt ℝ (Function.uncurry u) (x₀, s₀)) :
    -deriv (fun s ↦ u x₀ s) s₀ + lam * u x₀ s₀ +
      bellmanHamiltonian f L A x₀ (gradient (fun x ↦ u x s₀) x₀) s₀ ≤ 0 := by
  have hmax : IsLocalMax (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - Function.uncurry u p)
      (x₀, s₀) := by
    have h0 : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - Function.uncurry u p) =
        fun _ ↦ (0 : ℝ) := funext fun p ↦ sub_self (u p.1 p.2)
    rw [h0]; exact isLocalMax_const
  exact hu.2.2 x₀ s₀ hs₀ (Function.uncurry u) hd hmax

/-- Pointwise HJB supersolution inequality at any interior point `(x₀, s₀)` of differentiability. -/
theorem ge_of_isTerminalHJBSupersol_differentiableAt
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T s₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : IsTerminalHJBSupersol f L g A lam t₀ T u) (hs₀ : s₀ ∈ Ioo t₀ T)
    (hd : DifferentiableAt ℝ (Function.uncurry u) (x₀, s₀)) :
    0 ≤ -deriv (fun s ↦ u x₀ s) s₀ + lam * u x₀ s₀ +
      bellmanHamiltonian f L A x₀ (gradient (fun x ↦ u x s₀) x₀) s₀ := by
  have hmin : IsLocalMin (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - Function.uncurry u p)
      (x₀, s₀) := by
    have h0 : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2 - Function.uncurry u p) =
        fun _ ↦ (0 : ℝ) := funext fun p ↦ sub_self (u p.1 p.2)
    rw [h0]; exact isLocalMin_const
  exact hu.2.2 x₀ s₀ hs₀ (Function.uncurry u) hd hmin

/-- Pointwise HJB equation at any interior point `(x₀, s₀)` where a viscosity solution is
differentiable. -/
theorem eq_of_isTerminalHJBSol_differentiableAt
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T s₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : IsTerminalHJBSol f L g A lam t₀ T u) (hs₀ : s₀ ∈ Ioo t₀ T)
    (hd : DifferentiableAt ℝ (Function.uncurry u) (x₀, s₀)) :
    -deriv (fun s ↦ u x₀ s) s₀ + lam * u x₀ s₀ +
      bellmanHamiltonian f L A x₀ (gradient (fun x ↦ u x s₀) x₀) s₀ = 0 :=
  le_antisymm (le_of_isTerminalHJBSubsol_differentiableAt hu.1 hs₀ hd)
    (ge_of_isTerminalHJBSupersol_differentiableAt hu.2 hs₀ hd)

private lemma classical_test_derivs_eq {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {s₀ : ℝ}
    (hu₀ : DifferentiableAt ℝ (Function.uncurry u) (x₀, s₀)) (hφ : DifferentiableAt ℝ φ (x₀, s₀))
    (hzero : fderiv ℝ (Function.uncurry u - φ) (x₀, s₀) = 0) :
    deriv (fun s ↦ φ (x₀, s)) s₀ = deriv (fun s ↦ u x₀ s) s₀ ∧
      gradient (fun x ↦ φ (x, s₀)) x₀ = gradient (fun x ↦ u x s₀) x₀ := by
  have hfd_eq : fderiv ℝ φ (x₀, s₀) = fderiv ℝ (Function.uncurry u) (x₀, s₀) :=
    (sub_eq_zero.mp ((fderiv_sub hu₀ hφ).symm.trans hzero)).symm
  have ⟨_, _, hdecomp_φ⟩ := fderiv_prod_decomp hφ
  have ⟨_, _, hdecomp_u⟩ := fderiv_prod_decomp hu₀
  refine ⟨?_, ext_inner_right ℝ fun v ↦ ?_⟩
  · have h1 := hdecomp_φ (0, 1)
    have h2 := hdecomp_u (0, 1)
    rw [hfd_eq] at h1
    simp only [inner_zero_right, zero_add, one_mul] at h1 h2
    exact h1.symm.trans h2
  · have h1 := hdecomp_φ (v, 0)
    have h2 := hdecomp_u (v, 0)
    rw [hfd_eq] at h1
    simp only [zero_mul, add_zero] at h1 h2
    exact h1.symm.trans h2

/-- Every differentiable classical subsolution on `univ ×ˢ Icc t₀ T` is a viscosity subsolution. -/
theorem isTerminalHJBSubsol_of_classical
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hdiff : ∀ x, ∀ s ∈ Icc t₀ T, DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hT : ∀ x, u x T ≤ g x)
    (hpde : ∀ x, ∀ s ∈ Ioo t₀ T,
      -deriv (fun r ↦ u x r) s + lam * u x s +
        bellmanHamiltonian f L A x (gradient (fun z ↦ u z s) x) s ≤ 0) :
    IsTerminalHJBSubsol f L g A lam t₀ T u := by
  refine ⟨fun p hp ↦ (hdiff p.1 p.2 hp.2).continuousAt.continuousWithinAt, hT,
    fun x₀ s₀ hs₀ φ hφ hmax ↦ ?_⟩
  have ⟨hd_eq, hg_eq⟩ := classical_test_derivs_eq (hdiff x₀ s₀ (Ioo_subset_Icc_self hs₀)) hφ
    hmax.fderiv_eq_zero
  rw [hd_eq, hg_eq]
  exact hpde x₀ s₀ hs₀

/-- Every differentiable classical supersolution on `univ ×ˢ Icc t₀ T` is a viscosity
supersolution. -/
theorem isTerminalHJBSupersol_of_classical
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hdiff : ∀ x, ∀ s ∈ Icc t₀ T, DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hT : ∀ x, g x ≤ u x T)
    (hpde : ∀ x, ∀ s ∈ Ioo t₀ T,
      0 ≤ -deriv (fun r ↦ u x r) s + lam * u x s +
        bellmanHamiltonian f L A x (gradient (fun z ↦ u z s) x) s) :
    IsTerminalHJBSupersol f L g A lam t₀ T u := by
  refine ⟨fun p hp ↦ (hdiff p.1 p.2 hp.2).continuousAt.continuousWithinAt, hT,
    fun x₀ s₀ hs₀ φ hφ hmin ↦ ?_⟩
  have ⟨hd_eq, hg_eq⟩ := classical_test_derivs_eq (hdiff x₀ s₀ (Ioo_subset_Icc_self hs₀)) hφ
    hmin.fderiv_eq_zero
  rw [hd_eq, hg_eq]
  exact hpde x₀ s₀ hs₀

/-- Every differentiable classical solution on `univ ×ˢ Icc t₀ T` is a viscosity solution. -/
theorem isTerminalHJBSol_of_classical
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set U} {lam t₀ T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hdiff : ∀ x, ∀ s ∈ Icc t₀ T, DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hT : ∀ x, u x T = g x)
    (hpde : ∀ x, ∀ s ∈ Ioo t₀ T,
      -deriv (fun r ↦ u x r) s + lam * u x s +
        bellmanHamiltonian f L A x (gradient (fun z ↦ u z s) x) s = 0) :
    IsTerminalHJBSol f L g A lam t₀ T u :=
  ⟨isTerminalHJBSubsol_of_classical hdiff (fun x ↦ (hT x).le) (fun x s hs ↦ (hpde x s hs).le),
   isTerminalHJBSupersol_of_classical hdiff (fun x ↦ (hT x).ge) (fun x s hs ↦ (hpde x s hs).ge)⟩

end ClassicalBridges
end ViscosityPredicates

/-! ### Section 3: Bolza value function as a bounded viscosity solution -/

section ViscosityExistence

variable {d : ℕ} {U : Type*}
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
  {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ}
  {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}

/-- `bolzaValue` is a terminal-value HJB viscosity subsolution on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`. -/
theorem isTerminalHJBSubsol_bolzaValue
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T) :
    IsTerminalHJBSubsol f L g A lam t₀ T (bolzaValue f L g A lam T) := by
  refine ⟨continuousOn_uncurry_bolzaValue hreg hA hlam ht₀,
    fun x ↦ (bolzaValue_terminal f L g hA lam T x).le,
    fun x₀ s₀ hs₀ φ hφ hmax ↦ ?_⟩
  have hs₀_mem : s₀ ∈ Icc t₀ T := Ioo_subset_Icc_self hs₀
  set p₀ := gradient (fun x ↦ φ (x, s₀)) x₀
  set q₀ := deriv (fun s ↦ φ (x₀, s)) s₀
  have hle_a : ∀ a ∈ A,
      -q₀ + lam * bolzaValue f L g A lam T x₀ s₀ +
        (-L x₀ a s₀ - inner ℝ p₀ (f x₀ a s₀)) ≤ 0 := by
    intro a ha
    let α := constControl a
    have hα : α ∈ admissibleControls A s₀ T := constControl_mem_admissibleControls ha s₀ T
    let y := bolzaTrajectory f α x₀ s₀ T
    have hy₀ : y s₀ = x₀ := bolzaTrajectory_init f α x₀ s₀ T
    have hy_deriv : HasDerivWithinAt y (f x₀ a s₀) (Icc s₀ T) s₀ := by
      simpa only [y, α, hy₀] using
        hasDerivWithinAt_bolzaTrajectory_constControl hreg hs₀_mem ha x₀ ⟨le_rfl, hs₀.2.le⟩
    have ⟨_, _, hdecomp⟩ := fderiv_prod_decomp hφ
    have hφ_within : HasDerivWithinAt (fun s ↦ φ (y s, s))
        (inner ℝ p₀ (f x₀ a s₀) + q₀) (Icc s₀ T) s₀ := by
      have hcurve : HasDerivWithinAt (fun s ↦ (y s, s)) (f x₀ a s₀, 1) (Icc s₀ T) s₀ :=
        hy_deriv.prodMk (hasDerivWithinAt_id s₀ (Icc s₀ T))
      have hcomp := hφ.hasFDerivAt.comp_hasDerivWithinAt_of_eq s₀ hcurve
        (by rw [hy₀])
      refine hcomp.congr_deriv ?_
      simpa only [one_mul] using hdecomp (f x₀ a s₀, 1)
    let G : ℝ → ℝ := fun s ↦ L (y s) a s * Real.exp (-lam * (s - s₀))
    have hG_cont : Continuous G :=
      (hreg.continuous_L.comp ((continuous_bolzaTrajectory f α x₀ s₀ T).prodMk
        (continuous_const.prodMk continuous_id))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    have hI_deriv : HasDerivAt (fun s : ℝ ↦ ∫ r in s₀..s, G r) (L x₀ a s₀) s₀ := by
      simpa only [G, hy₀, sub_self, mul_zero, Real.exp_zero, mul_one] using
        intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable s₀ s₀)
          (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (s - s₀))) (-lam) s₀ := by
      have hd_lin : HasDerivAt (fun s : ℝ ↦ -lam * (s - s₀)) (-lam) s₀ := by
        simpa only [mul_one] using ((hasDerivAt_id' s₀).sub_const s₀).const_mul (-lam)
      simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hd_lin.exp
    have hsub_compl : Ioi s₀ ⊆ ({s₀}ᶜ : Set ℝ) := fun _ hs ↦ ne_of_gt hs
    have hsub_icc : Ioo s₀ T ⊆ Icc s₀ T \ {s₀} := fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hs.1.ne'⟩
    have hnhds : 𝓝[>] s₀ = 𝓝[Ioo s₀ T] s₀ :=
      nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hs₀.2) (by
        ext s
        simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_Ioo, and_self_right])
    have hI_tend : Tendsto (fun τ : ℝ ↦ (τ - s₀)⁻¹ * ∫ r in s₀..τ, G r)
        (𝓝[>] s₀) (𝓝 (L x₀ a s₀)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hI_deriv).mono_left
        (nhdsWithin_mono s₀ hsub_compl)
      refine h1.congr fun τ ↦ ?_
      simp [slope, vsub_eq_sub, smul_eq_mul, intervalIntegral.integral_same]
    have hexp_tend : Tendsto (fun τ : ℝ ↦ (τ - s₀)⁻¹ * (Real.exp (-lam * (τ - s₀)) - 1))
        (𝓝[>] s₀) (𝓝 (-lam)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hexp_deriv).mono_left
        (nhdsWithin_mono s₀ hsub_compl)
      refine h1.congr fun τ ↦ ?_
      simp [slope, vsub_eq_sub, smul_eq_mul]
    have hexp_cont : Tendsto (fun τ : ℝ ↦ Real.exp (-lam * (τ - s₀))) (𝓝[>] s₀) (𝓝 1) := by
      simpa only [sub_self, mul_zero, Real.exp_zero] using
        hexp_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hφ_tend : Tendsto (fun τ : ℝ ↦ (τ - s₀)⁻¹ * (φ (y τ, τ) - φ (x₀, s₀)))
        (𝓝[>] s₀) (𝓝 (inner ℝ p₀ (f x₀ a s₀) + q₀)) := by
      rw [hnhds]
      have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hφ_within).mono_left
        (nhdsWithin_mono s₀ hsub_icc)
      refine h1.congr fun τ ↦ ?_
      simp [slope, vsub_eq_sub, smul_eq_mul, hy₀]
    have hcurve_cont : Tendsto (fun τ : ℝ ↦ (y τ, τ)) (𝓝[>] s₀) (𝓝 (x₀, s₀)) := by
      have hc : Continuous (fun τ : ℝ ↦ (y τ, τ)) :=
        (continuous_bolzaTrajectory f α x₀ s₀ T).prodMk continuous_id
      have ht : ContinuousAt (fun τ : ℝ ↦ (y τ, τ)) s₀ := hc.continuousAt
      have hty : (y s₀, s₀) = (x₀, s₀) := by rw [hy₀]
      rw [← hty]
      exact ht.tendsto.mono_left nhdsWithin_le_nhds
    set v₀ := bolzaValue f L g A lam T x₀ s₀
    have hlim_nonneg : 0 ≤ L x₀ a s₀ + (-lam) * v₀ + 1 * (inner ℝ p₀ (f x₀ a s₀) + q₀) := by
      let _ : (𝓝[>] s₀).NeBot := nhdsWithin_Ioi_neBot le_rfl
      refine ge_of_tendsto ((hI_tend.add (hexp_tend.mul_const v₀)).add
        (hexp_cont.mul hφ_tend)) ?_
      filter_upwards [Ioo_mem_nhdsGT hs₀.2, hcurve_cont.eventually hmax] with τ hτ hloc
      have hτ_mem : τ ∈ Icc s₀ T := Ioo_subset_Icc_self hτ
      have hdpp_eq := bolzaValue_dpp hreg hA hlam hs₀_mem hτ_mem x₀
      let dppObj : (ℝ → U) → ℝ := fun β ↦
        (∫ s in s₀..τ, L (bolzaTrajectory f β x₀ s₀ T s) (β s) s * Real.exp (-lam * (s - s₀))) +
          bolzaValue f L g A lam T (bolzaTrajectory f β x₀ s₀ T τ) τ * Real.exp (-lam * (τ - s₀))
      have hbdd := bddBelow_bolzaDPP_image hreg hA hlam hs₀_mem hτ_mem x₀
      have hv_dpp : v₀ ≤ dppObj α := hdpp_eq.trans_le (csInf_le hbdd ⟨α, hα, rfl⟩)
      have hv_loc : bolzaValue f L g A lam T (y τ) τ ≤ v₀ + (φ (y τ, τ) - φ (x₀, s₀)) := by
        dsimp only [v₀] at hloc ⊢; linarith
      have hstep : 0 ≤ (∫ r in s₀..τ, G r) + (Real.exp (-lam * (τ - s₀)) - 1) * v₀ +
          Real.exp (-lam * (τ - s₀)) * (φ (y τ, τ) - φ (x₀, s₀)) := by
        have hmul := mul_le_mul_of_nonneg_right hv_loc (Real.exp_nonneg (-lam * (τ - s₀)))
        dsimp only [dppObj, y, G, α, constControl_apply] at hv_dpp hmul ⊢
        linarith
      have hpos : 0 ≤ (τ - s₀)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hτ.1.le)
      convert mul_nonneg hpos hstep using 1; ring
    linarith
  have hH_le : bellmanHamiltonian f L A x₀ p₀ s₀ ≤ q₀ - lam * bolzaValue f L g A lam T x₀ s₀ :=
    (bellmanHamiltonian_le_iff hreg hA hs₀_mem x₀ p₀).mpr fun a ha ↦ by linarith [hle_a a ha]
  linarith

private lemma bolza_supersol_step_ineq
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hlam : 0 ≤ lam)
    {x₀ : EuclideanSpace ℝ (Fin d)} {s₀ q₀ v₀ η h : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hη : 0 < η) (hr_pos : 0 < h)
    (hs₀_mem : s₀ ∈ Icc t₀ T) (hh_le_T : s₀ + h ≤ T)
    (hB_pos : 0 < |q₀| + ‖p₀‖ * M_f + M_L + η + 1)
    (hle_B : h ≤ η / ((lam + 1) * (|q₀| + ‖p₀‖ * M_f + M_L + η + 1)))
    (he_v0 : Real.exp (-lam * h) * v₀ - v₀ ≥ (-lam * v₀ - η) * h)
    {α : ℝ → U} (hα : α ∈ admissibleControls A s₀ T)
    (hv_min : v₀ + (φ (bolzaTrajectory f α x₀ s₀ T (s₀ + h), s₀ + h) - φ (x₀, s₀)) ≤
      bolzaValue f L g A lam T (bolzaTrajectory f α x₀ s₀ T (s₀ + h)) (s₀ + h))
    (hφ_tay : inner ℝ p₀ (bolzaTrajectory f α x₀ s₀ T (s₀ + h) - x₀) + h * q₀ - η * h ≤
      φ (bolzaTrajectory f α x₀ s₀ T (s₀ + h), s₀ + h) - φ (x₀, s₀))
    (hy_tau : ‖bolzaTrajectory f α x₀ s₀ T (s₀ + h) - x₀‖ ≤ M_f * h)
    (hpt_bd : ∀ s ∈ Icc s₀ (s₀ + h),
      5 * η - (q₀ - lam * v₀) ≤
        L (bolzaTrajectory f α x₀ s₀ T s) (α s) s +
          inner ℝ p₀ (f (bolzaTrajectory f α x₀ s₀ T s) (α s) s)) :
    v₀ + η * h ≤
      (∫ s in s₀..(s₀ + h),
        L (bolzaTrajectory f α x₀ s₀ T s) (α s) s * Real.exp (-lam * (s - s₀))) +
        bolzaValue f L g A lam T (bolzaTrajectory f α x₀ s₀ T (s₀ + h)) (s₀ + h) *
          Real.exp (-lam * h) := by
  let y := bolzaTrajectory f α x₀ s₀ T
  let B_bnd : ℝ := |q₀| + ‖p₀‖ * M_f + M_L + η + 1
  have hτ_mem : s₀ + h ∈ Icc s₀ T := ⟨by linarith, hh_le_T⟩
  have hf_int : IntervalIntegrable (fun s ↦ f (y s) (α s) s) volume s₀ (s₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (((hreg.isCaratheodoryLipschitzOn hs₀_mem hα).integrableOn_comp
        (continuousOn_bolzaTrajectory f α x₀ s₀ T)).mono_set (Icc_subset_Icc_right hh_le_T))
  have hinner_int_eq : inner ℝ p₀ (y (s₀ + h) - x₀) =
      ∫ s in s₀..(s₀ + h), inner ℝ p₀ (f (y s) (α s) s) := by
    have hy_eq := bolzaTrajectory_eq_add_intervalIntegral hreg hs₀_mem hα x₀ (s₀ + h) hτ_mem
    have hsub_y : y (s₀ + h) - x₀ = ∫ s in s₀..(s₀ + h), f (y s) (α s) s := by
      dsimp only [y]; rw [hy_eq, add_sub_cancel_left]
    rw [hsub_y]
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ p₀).intervalIntegral_comp_comm hf_int).symm
  have hinner_int : IntervalIntegrable (fun s ↦ inner ℝ p₀ (f (y s) (α s) s)) volume s₀
      (s₀ + h) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (innerSL ℝ p₀).integrable_comp
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hf_int)
  have hL_int : IntervalIntegrable (fun s ↦ L (y s) (α s) s * Real.exp (-lam * (s - s₀)))
      volume s₀ (s₀ + h) :=
    intervalIntegrable_bolzaStageCost hreg hs₀_mem hα lam s₀ x₀
      ⟨le_rfl, hs₀_mem.2.trans' (by linarith [hh_le_T])⟩ hτ_mem (by linarith)
  have hL_pt : ∀ s ∈ Icc s₀ (s₀ + h),
      (5 * η - (q₀ - lam * v₀)) - inner ℝ p₀ (f (y s) (α s) s) - M_L * (lam * h) ≤
        L (y s) (α s) s * Real.exp (-lam * (s - s₀)) := fun s hs ↦ by
    have hsT : s ∈ Icc s₀ T := ⟨hs.1, hs.2.trans hh_le_T⟩
    have he_le : 1 - Real.exp (-lam * (s - s₀)) ≤ lam * h := by
      have h_exp : 1 - lam * (s - s₀) ≤ Real.exp (-lam * (s - s₀)) := by
        linarith [Real.add_one_le_exp (-lam * (s - s₀))]
      have h_lam_s : lam * (s - s₀) ≤ lam * h := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hlam
      linarith
    have hdiff_L : |L (y s) (α s) s * (Real.exp (-lam * (s - s₀)) - 1)| ≤ M_L * (lam * h) := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
          (sub_nonneg.mpr hs.1))))]
      exact mul_le_mul (hreg.abs_L_le _ (α s) (hα.2 s hsT) s ⟨hs₀_mem.1.trans hs.1, hsT.2⟩)
        he_le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hlam) (sub_nonneg.mpr hs.1)))) hreg.nonneg_M_L
    have h_pt := hpt_bd s hs
    have h_dl := (abs_le.mp hdiff_L).1
    linarith
  have hint_ge :
      (5 * η - (q₀ - lam * v₀) - M_L * (lam * h)) * h - inner ℝ p₀ (y (s₀ + h) - x₀) ≤
        ∫ s in s₀..(s₀ + h), L (y s) (α s) s * Real.exp (-lam * (s - s₀)) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : s₀ ≤ s₀ + h)
      ((intervalIntegrable_const (c := 5 * η - (q₀ - lam * v₀) - M_L * (lam * h))).sub
        hinner_int) hL_int fun s hs ↦ by linarith [hL_pt s hs]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hinner_int,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, ← hinner_int_eq]
      at hmono
    linarith
  have htail_ge : Real.exp (-lam * h) * (v₀ + inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) ≤
      bolzaValue f L g A lam T (y (s₀ + h)) (s₀ + h) * Real.exp (-lam * h) := by
    rw [mul_comm (Real.exp (-lam * h))]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have h_e_err : (1 - Real.exp (-lam * h)) ≤ lam * h := by
    linarith [Real.add_one_le_exp (-lam * h)]
  have h_p_bnd : |inner ℝ p₀ (y (s₀ + h) - x₀)| ≤ ‖p₀‖ * (M_f * h) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy_tau (norm_nonneg p₀))
  have h_diff_tail :
      (1 - Real.exp (-lam * h)) * |inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h| ≤
        (lam * h) * ((‖p₀‖ * M_f + |q₀| + η) * h) := by
    have h1 : |inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h| ≤
        (‖p₀‖ * M_f + |q₀| + η) * h := by
      have htri1 : |inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h| ≤
          |inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀| + |η * h| := by
        rw [sub_eq_add_neg, ← abs_neg (η * h)]; exact abs_add_le _ _
      have htri2 : |inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀| ≤
          |inner ℝ p₀ (y (s₀ + h) - x₀)| + |h * q₀| := abs_add_le _ _
      have hhq : |h * q₀| = h * |q₀| := by rw [abs_mul, abs_of_pos hr_pos]
      have hηh : |η * h| = η * h := by rw [abs_mul, abs_of_pos hη, abs_of_pos hr_pos]
      linarith
    exact mul_le_mul h_e_err h1 (abs_nonneg _) (by positivity)
  have h_lam_h_bnd : (lam * h) * B_bnd ≤ η := by
    have h_lb_pos : 0 < (lam + 1) * B_bnd := mul_pos (by linarith) hB_pos
    have h1 : h * ((lam + 1) * B_bnd) ≤ η := (le_div_iff₀ h_lb_pos).mp hle_B
    have h_mul_nn : 0 ≤ B_bnd * h := mul_nonneg hB_pos.le hr_pos.le
    calc (lam * h) * B_bnd ≤ (lam * h) * B_bnd + B_bnd * h := le_add_of_nonneg_right h_mul_nn
      _ = h * ((lam + 1) * B_bnd) := by ring
      _ ≤ η := h1
  have h_err_tail :
      (Real.exp (-lam * h) - 1) * (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) ≥ -(η * h) := by
    have h1 : |(Real.exp (-lam * h) - 1) *
        (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h)| ≤ η * h := by
      rw [abs_mul, abs_sub_comm (Real.exp (-lam * h)) 1,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hr_pos.le)))]
      have hB : ‖p₀‖ * M_f + |q₀| + η ≤ B_bnd := by
        dsimp only [B_bnd]; have := hreg.nonneg_M_L; linarith
      have hB' : (‖p₀‖ * M_f + |q₀| + η) * h ≤ B_bnd * h := mul_le_mul_of_nonneg_right hB hr_pos.le
      have h_lh_nn : 0 ≤ lam * h := mul_nonneg hlam hr_pos.le
      have h_step1 := h_diff_tail
      have h_step2 : (lam * h) * ((‖p₀‖ * M_f + |q₀| + η) * h) ≤ (lam * h) * (B_bnd * h) :=
        mul_le_mul_of_nonneg_left hB' h_lh_nn
      have h_step3 : (lam * h) * (B_bnd * h) = ((lam * h) * B_bnd) * h := by ring
      have h_step4 : ((lam * h) * B_bnd) * h ≤ η * h :=
        mul_le_mul_of_nonneg_right h_lam_h_bnd hr_pos.le
      exact h_step1.trans (h_step2.trans (h_step3 ▸ h_step4))
    linarith [(abs_le.mp h1).1]
  have h_M_L_err : M_L * (lam * h) * h ≤ η * h := by
    have hML_le : M_L ≤ B_bnd := by
      dsimp only [B_bnd]
      have hq : 0 ≤ |q₀| := abs_nonneg q₀
      have h_mf : 0 ≤ ‖p₀‖ * M_f := mul_nonneg (norm_nonneg p₀) hreg.nonneg_M_f
      have h1 : M_L ≤ |q₀| + ‖p₀‖ * M_f + M_L := le_add_of_nonneg_left (add_nonneg hq h_mf)
      have h2 : |q₀| + ‖p₀‖ * M_f + M_L ≤ |q₀| + ‖p₀‖ * M_f + M_L + η :=
        le_add_of_nonneg_right hη.le
      have h3 : |q₀| + ‖p₀‖ * M_f + M_L + η ≤ |q₀| + ‖p₀‖ * M_f + M_L + η + 1 :=
        le_add_of_nonneg_right zero_le_one
      exact h1.trans (h2.trans h3)
    have h_lh_nn : 0 ≤ lam * h := mul_nonneg hlam hr_pos.le
    have h1 : M_L * (lam * h) * h ≤ B_bnd * (lam * h) * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hML_le h_lh_nn) hr_pos.le
    have h2 : B_bnd * (lam * h) * h = ((lam * h) * B_bnd) * h := by ring
    have h3 : ((lam * h) * B_bnd) * h ≤ η * h :=
      mul_le_mul_of_nonneg_right h_lam_h_bnd hr_pos.le
    exact h1.trans (h2 ▸ h3)
  have h_res1 : (5 * η - (q₀ - lam * v₀)) * h - η * h - inner ℝ p₀ (y (s₀ + h) - x₀) ≤
      ∫ s in s₀..(s₀ + h), L (y s) (α s) s * Real.exp (-lam * (s - s₀)) := by
    have heq_ml : (5 * η - (q₀ - lam * v₀) - M_L * (lam * h)) * h -
        inner ℝ p₀ (y (s₀ + h) - x₀) =
        (5 * η - (q₀ - lam * v₀)) * h - M_L * (lam * h) * h -
        inner ℝ p₀ (y (s₀ + h) - x₀) := by ring
    have h_s1 : (5 * η - (q₀ - lam * v₀)) * h - M_L * (lam * h) * h -
        inner ℝ p₀ (y (s₀ + h) - x₀) ≤
        ∫ s in s₀..(s₀ + h), L (y s) (α s) s * Real.exp (-lam * (s - s₀)) := by
      rwa [← heq_ml]
    have h_s0 : (5 * η - (q₀ - lam * v₀)) * h - η * h - inner ℝ p₀ (y (s₀ + h) - x₀) ≤
        (5 * η - (q₀ - lam * v₀)) * h - M_L * (lam * h) * h -
        inner ℝ p₀ (y (s₀ + h) - x₀) :=
      sub_le_sub_right (sub_le_sub_left h_M_L_err _) _
    exact h_s0.trans h_s1
  have h_res2 : v₀ + (-lam * v₀ - η) * h - η * h +
      (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) ≤
      bolzaValue f L g A lam T (y (s₀ + h)) (s₀ + h) * Real.exp (-lam * h) := by
    have h_split_tail : Real.exp (-lam * h) * (v₀ + inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) =
        v₀ + (Real.exp (-lam * h) * v₀ - v₀) +
          (Real.exp (-lam * h) - 1) * (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) +
          (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) := by ring
    have h_s1 : v₀ + (-lam * v₀ - η) * h - η * h +
        (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) ≤
        v₀ + (Real.exp (-lam * h) * v₀ - v₀) +
          (Real.exp (-lam * h) - 1) * (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) +
          (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) := by
      have ha : v₀ + (-lam * v₀ - η) * h ≤ v₀ + (Real.exp (-lam * h) * v₀ - v₀) :=
        add_le_add_right he_v0 v₀
      have hb : v₀ + (-lam * v₀ - η) * h - η * h ≤
          v₀ + (Real.exp (-lam * h) * v₀ - v₀) +
            (Real.exp (-lam * h) - 1) * (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h) := by
        rw [sub_eq_add_neg]
        exact add_le_add ha h_err_tail
      exact add_le_add_left hb (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h)
    exact h_s1.trans (h_split_tail ▸ htail_ge)
  have h_alg : ((5 * η - (q₀ - lam * v₀)) * h - η * h - inner ℝ p₀ (y (s₀ + h) - x₀)) +
      (v₀ + (-lam * v₀ - η) * h - η * h + (inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h)) =
      v₀ + η * h := by ring
  have h_add := add_le_add h_res1 h_res2
  rwa [h_alg] at h_add

/-- `bolzaValue` is a terminal-value HJB viscosity supersolution on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`. -/
theorem isTerminalHJBSupersol_bolzaValue
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T) :
    IsTerminalHJBSupersol f L g A lam t₀ T (bolzaValue f L g A lam T) := by
  refine ⟨continuousOn_uncurry_bolzaValue hreg hA hlam ht₀,
    fun x ↦ (bolzaValue_terminal f L g hA lam T x).ge,
    fun x₀ s₀ hs₀ φ hφ hmin ↦ ?_⟩
  have hs₀_mem : s₀ ∈ Icc t₀ T := Ioo_subset_Icc_self hs₀
  set p₀ := gradient (fun x ↦ φ (x, s₀)) x₀
  set q₀ := deriv (fun s ↦ φ (x₀, s)) s₀
  set v₀ := bolzaValue f L g A lam T x₀ s₀
  by_contra hlt; push Not at hlt
  set η : ℝ := (q₀ - lam * v₀ - bellmanHamiltonian f L A x₀ p₀ s₀) / 7
  have hη : 0 < η := by dsimp only [η]; linarith
  have hall_a : ∀ a ∈ A, 7 * η ≤ L x₀ a s₀ + inner ℝ p₀ (f x₀ a s₀) + q₀ - lam * v₀ := by
    intro a ha
    have hle := le_bellmanHamiltonian hreg hs₀_mem ha x₀ p₀
    dsimp only [η]; linarith
  obtain ⟨δ_Lt, hδ_Lt, hL_time⟩ := compact_prod_time_uniform_osc (K := ({x₀} : Set _))
    isCompact_singleton hA_comp (t₁ := t₀) (t₂ := T)
    (Φ := fun _ a s ↦ L x₀ a s)
    (hreg.continuous_L.comp (continuous_const.prodMk continuous_snd)) (half_pos hη)
  obtain ⟨δ_ft, hδ_ft, hf_time⟩ := compact_prod_time_uniform_osc (K := ({x₀} : Set _))
    isCompact_singleton hA_comp (t₁ := t₀) (t₂ := T)
    (Φ := fun _ a s ↦ inner ℝ p₀ (f x₀ a s))
    (continuous_const.inner (hreg.continuous_f.comp (continuous_const.prodMk continuous_snd)))
    (half_pos hη)
  set δ_L : ℝ := min δ_Lt (η / (2 * (L_L + 1)))
  have hδ_L : 0 < δ_L := lt_min hδ_Lt (by have := hreg.nonneg_L_L; positivity)
  set δ_f : ℝ := min δ_ft (η / (2 * (L_f * ‖p₀‖ + 1)))
  have hδ_f : 0 < δ_f := lt_min hδ_ft (by have := hreg.nonneg_L_f; positivity)
  have ⟨_, _, hdecomp⟩ := fderiv_prod_decomp hφ
  obtain ⟨δ_φ, hδ_φ, hφ_o⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hφ.hasFDerivAt).bound
      (show 0 < η / (M_f + 2) by have := hreg.nonneg_M_f; positivity))
  obtain ⟨δ_min, hδ_min, hmin_loc⟩ := Metric.eventually_nhds_iff.mp hmin
  set C_lip : ℝ := M_f + 1
  have hC_pos : 0 < C_lip := by have := hreg.nonneg_M_f; positivity
  set B_bnd : ℝ := |q₀| + ‖p₀‖ * M_f + M_L + η + 1
  have hB_pos : 0 < B_bnd := by have := hreg.nonneg_M_f; have := hreg.nonneg_M_L; positivity
  have hexp_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-lam * h) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (-lam)) := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (-lam * h)) (-lam) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ -lam * h) (-lam) 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-lam)
      simpa only [mul_zero, Real.exp_zero, one_mul] using h1.exp
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))
    refine h1.congr fun h ↦ ?_
    simp [smul_eq_mul]
  have hηv_pos : 0 < η / (|v₀| + 1) := by positivity
  obtain ⟨δ_e, hδ_e, he_spec⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      (((tendsto_order.mp hexp_tend).1 (-lam - η / (|v₀| + 1)) (by linarith)).and
       ((tendsto_order.mp hexp_tend).2 (-lam + η / (|v₀| + 1)) (by linarith))))
  set r_max : ℝ := min (min (1 / (2 * C_lip)) (T - s₀))
    (min (min (δ_L / (2 * C_lip)) (δ_f / (2 * C_lip)))
      (min (min (δ_φ / (2 * C_lip)) (δ_min / (2 * C_lip)))
        (min (δ_e / 2) (η / ((lam + 1) * B_bnd)))))
  have hr_pos : 0 < r_max := by
    have hTs : 0 < T - s₀ := sub_pos.mpr hs₀.2
    refine lt_min (lt_min (by positivity) hTs)
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))))
  set h := r_max
  have hh_le_T : s₀ + h ≤ T := by
    have : h ≤ T - s₀ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hτ_mem : s₀ + h ∈ Icc s₀ T := ⟨by linarith, hh_le_T⟩
  have hCh_lt : ∀ {r : ℝ}, h ≤ r / (2 * C_lip) → 0 < r → C_lip * h < r := fun {r} hle hr ↦ by
    have h1 : 2 * C_lip * h ≤ r := by
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * C_lip by positivity)
      rwa [mul_div_cancel₀ r (by positivity)] at this
    nlinarith
  have he_inv := he_spec (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt (by linarith)) hr_pos
  have he_v0 : Real.exp (-lam * h) * v₀ - v₀ ≥ (-lam * v₀ - η) * h := by
    have h_abs_slope : |h⁻¹ * (Real.exp (-lam * h) - 1) - (-lam)| ≤ η / (|v₀| + 1) := by
      rw [abs_le]; constructor <;> linarith [he_inv.1, he_inv.2]
    have h_abs_diff : |Real.exp (-lam * h) - 1 + lam * h| ≤ (η / (|v₀| + 1)) * h := by
      have hmul := mul_le_mul_of_nonneg_right h_abs_slope hr_pos.le
      have hmul' : |h * (h⁻¹ * (Real.exp (-lam * h) - 1) - (-lam))| ≤ (η / (|v₀| + 1)) * h := by
        rw [abs_mul, abs_of_pos hr_pos]; linarith
      have heq : h * (h⁻¹ * (Real.exp (-lam * h) - 1) - (-lam)) =
          Real.exp (-lam * h) - 1 + lam * h := by
        have hhne : h ≠ 0 := hr_pos.ne'
        field_simp [hhne]; ring
      rwa [heq] at hmul'
    have h_prod_err : |(Real.exp (-lam * h) - 1 + lam * h) * v₀| ≤ η * h := by
      rw [abs_mul]
      have hv_frac : |v₀| / (|v₀| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc |Real.exp (-lam * h) - 1 + lam * h| * |v₀|
        _ ≤ (η / (|v₀| + 1)) * h * |v₀| := mul_le_mul_of_nonneg_right h_abs_diff (abs_nonneg v₀)
        _ = (|v₀| / (|v₀| + 1)) * (η * h) := by ring
        _ ≤ 1 * (η * h) := mul_le_mul_of_nonneg_right hv_frac (by positivity)
        _ = η * h := one_mul _
    linarith [(abs_le.mp h_prod_err).1]
  have hdpp_eq := bolzaValue_dpp hreg hA hlam hs₀_mem hτ_mem x₀
  let dppObj : (ℝ → U) → ℝ := fun α ↦
    (∫ s in s₀..(s₀ + h), L (bolzaTrajectory f α x₀ s₀ T s) (α s) s *
        Real.exp (-lam * (s - s₀))) +
      bolzaValue f L g A lam T (bolzaTrajectory f α x₀ s₀ T (s₀ + h)) (s₀ + h) *
        Real.exp (-lam * h)
  have hle_B : h ≤ η / ((lam + 1) * B_bnd) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hall_α : ∀ α ∈ admissibleControls A s₀ T, v₀ + η * h ≤ dppObj α := by
    intro α hα
    let y := bolzaTrajectory f α x₀ s₀ T
    have hy_bd : ∀ s ∈ Icc s₀ (s₀ + h), ‖y s - x₀‖ ≤ M_f * h := fun s hs ↦
      (norm_bolzaTrajectory_sub_init_le hreg hs₀_mem hα x₀ ⟨hs.1, hs.2.trans hh_le_T⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hreg.nonneg_M_f)
    have hdist_ys : ∀ s ∈ Icc s₀ (s₀ + h), dist (y s, s) (x₀, s₀) ≤ C_lip * h := fun s hs ↦ by
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      refine max_le ?_ ?_
      · exact (hy_bd s hs).trans (by dsimp only [C_lip]; nlinarith)
      · have : s - s₀ ≤ h := by linarith [hs.2]
        exact this.trans (by dsimp only [C_lip]; nlinarith [hreg.nonneg_M_f])
    have hp_τ_φ : dist (y (s₀ + h), s₀ + h) (x₀, s₀) < δ_φ :=
      (hdist_ys (s₀ + h) ⟨by linarith, le_rfl⟩).trans_lt
        (hCh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _)))) hδ_φ)
    have hp_τ_min : dist (y (s₀ + h), s₀ + h) (x₀, s₀) < δ_min :=
      (hdist_ys (s₀ + h) ⟨by linarith, le_rfl⟩).trans_lt
        (hCh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _)))) hδ_min)
    have hv_min : v₀ + (φ (y (s₀ + h), s₀ + h) - φ (x₀, s₀)) ≤
        bolzaValue f L g A lam T (y (s₀ + h)) (s₀ + h) := by
      have hloc := hmin_loc hp_τ_min
      dsimp only [v₀] at hloc ⊢; linarith
    have hφ_tay : inner ℝ p₀ (y (s₀ + h) - x₀) + h * q₀ - η * h ≤
        φ (y (s₀ + h), s₀ + h) - φ (x₀, s₀) := by
      have ho := hφ_o hp_τ_φ
      have hlin := hdecomp (y (s₀ + h) - x₀, (s₀ + h) - s₀)
      simp only [add_sub_cancel_left] at hlin
      have hnorm_le : ‖(y (s₀ + h), s₀ + h) - (x₀, s₀)‖ ≤ C_lip * h := by
        simpa only [dist_eq_norm] using hdist_ys (s₀ + h) ⟨by linarith, le_rfl⟩
      have herr : η / (M_f + 2) * ‖(y (s₀ + h), s₀ + h) - (x₀, s₀)‖ ≤ η * h := by
        have hpos_div : 0 < η / (M_f + 2) := by have := hreg.nonneg_M_f; positivity
        calc η / (M_f + 2) * ‖(y (s₀ + h), s₀ + h) - (x₀, s₀)‖
          _ ≤ η / (M_f + 2) * ((M_f + 1) * h) :=
              mul_le_mul_of_nonneg_left hnorm_le hpos_div.le
          _ ≤ η / (M_f + 2) * ((M_f + 2) * h) := by nlinarith
          _ = η * h := by
              have hne : (M_f + 2 : ℝ) ≠ 0 := by have := hreg.nonneg_M_f; positivity
              field_simp [hne]
      rw [Real.norm_eq_abs] at ho
      have ho1 := (abs_le.mp ho).1
      change -(η / (M_f + 2) * ‖(y (s₀ + h), s₀ + h) - (x₀, s₀)‖) ≤
        φ (y (s₀ + h), s₀ + h) - φ (x₀, s₀) - fderiv ℝ φ (x₀, s₀) (y (s₀ + h) - x₀, s₀ + h - s₀)
        at ho1
      simp only [add_sub_cancel_left] at ho1
      linarith
    have hpt_bd : ∀ s ∈ Icc s₀ (s₀ + h),
        5 * η - (q₀ - lam * v₀) ≤
          L (y s) (α s) s + inner ℝ p₀ (f (y s) (α s) s) := fun s hs ↦ by
      have hsT : s ∈ Icc s₀ T := ⟨hs.1, hs.2.trans hh_le_T⟩
      have hs_t₀T : s ∈ Icc t₀ T := ⟨hs₀_mem.1.trans hs.1, hsT.2⟩
      have h_dist_L : dist (y s, s) (x₀, s₀) < δ_L :=
        (hdist_ys s hs).trans_lt (hCh_lt ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _))) hδ_L)
      have h_dist_f : dist (y s, s) (x₀, s₀) < δ_f :=
        (hdist_ys s hs).trans_lt (hCh_lt ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _))) hδ_f)
      have hL_x : |L (y s) (α s) s - L x₀ (α s) s| < η / 2 := by
        have h1 := hreg.abs_L_sub_le (y s) x₀ (α s) (hα.2 s hsT) s hs_t₀T
        have hdx : ‖y s - x₀‖ < η / (2 * (L_L + 1)) := by
          rw [Prod.dist_eq, dist_eq_norm] at h_dist_L
          exact ((le_max_left _ _).trans_lt h_dist_L).trans_le (min_le_right _ _)
        calc |L (y s) (α s) s - L x₀ (α s) s| ≤ L_L * ‖y s - x₀‖ := h1
          _ ≤ (L_L + 1) * ‖y s - x₀‖ := by nlinarith [norm_nonneg (y s - x₀)]
          _ < (L_L + 1) * (η / (2 * (L_L + 1))) :=
              mul_lt_mul_of_pos_left hdx (by have := hreg.nonneg_L_L; positivity)
          _ = η / 2 := by
              have hne : L_L + 1 ≠ 0 := by have := hreg.nonneg_L_L; positivity
              field_simp [hne]
      have hL_t : |L x₀ (α s) s - L x₀ (α s) s₀| < η / 2 := by
        have hds : |s - s₀| < δ_Lt := by
          rw [Prod.dist_eq, Real.dist_eq] at h_dist_L
          exact ((le_max_right _ _).trans_lt h_dist_L).trans_le (min_le_left _ _)
        exact hL_time x₀ rfl (α s) (hα.2 s hsT) s hs_t₀T s₀ hs₀_mem hds
      have hL_diff : |L (y s) (α s) s - L x₀ (α s) s₀| < η := by
        calc |L (y s) (α s) s - L x₀ (α s) s₀|
          _ = |(L (y s) (α s) s - L x₀ (α s) s) + (L x₀ (α s) s - L x₀ (α s) s₀)| := by ring_nf
          _ ≤ |L (y s) (α s) s - L x₀ (α s) s| + |L x₀ (α s) s - L x₀ (α s) s₀| := abs_add_le _ _
          _ < η / 2 + η / 2 := add_lt_add hL_x hL_t
          _ = η := add_halves η
      have hf_x : |inner ℝ p₀ (f (y s) (α s) s) - inner ℝ p₀ (f x₀ (α s) s)| < η / 2 := by
        rw [← inner_sub_right]
        have h1 := hreg.norm_f_sub_le (y s) x₀ (α s) (hα.2 s hsT) s hs_t₀T
        have hdx : ‖y s - x₀‖ < η / (2 * (L_f * ‖p₀‖ + 1)) := by
          rw [Prod.dist_eq, dist_eq_norm] at h_dist_f
          exact ((le_max_left _ _).trans_lt h_dist_f).trans_le (min_le_right _ _)
        calc |inner ℝ p₀ (f (y s) (α s) s - f x₀ (α s) s)|
          _ ≤ ‖p₀‖ * ‖f (y s) (α s) s - f x₀ (α s) s‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖p₀‖ * (L_f * ‖y s - x₀‖) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg p₀)
          _ ≤ (L_f * ‖p₀‖ + 1) * ‖y s - x₀‖ := by nlinarith [norm_nonneg (y s - x₀)]
          _ < (L_f * ‖p₀‖ + 1) * (η / (2 * (L_f * ‖p₀‖ + 1))) :=
              mul_lt_mul_of_pos_left hdx (by have := hreg.nonneg_L_f; positivity)
          _ = η / 2 := by
              have hne : L_f * ‖p₀‖ + 1 ≠ 0 := by have := hreg.nonneg_L_f; positivity
              field_simp [hne]
      have hf_t : |inner ℝ p₀ (f x₀ (α s) s) - inner ℝ p₀ (f x₀ (α s) s₀)| < η / 2 := by
        have hds : |s - s₀| < δ_ft := by
          rw [Prod.dist_eq, Real.dist_eq] at h_dist_f
          exact ((le_max_right _ _).trans_lt h_dist_f).trans_le (min_le_left _ _)
        exact hf_time x₀ rfl (α s) (hα.2 s hsT) s hs_t₀T s₀ hs₀_mem hds
      have hinner_diff : |inner ℝ p₀ (f (y s) (α s) s) - inner ℝ p₀ (f x₀ (α s) s₀)| < η := by
        calc |inner ℝ p₀ (f (y s) (α s) s) - inner ℝ p₀ (f x₀ (α s) s₀)|
          _ = |(inner ℝ p₀ (f (y s) (α s) s) - inner ℝ p₀ (f x₀ (α s) s)) +
                (inner ℝ p₀ (f x₀ (α s) s) - inner ℝ p₀ (f x₀ (α s) s₀))| := by ring_nf
          _ ≤ |inner ℝ p₀ (f (y s) (α s) s) - inner ℝ p₀ (f x₀ (α s) s)| +
                |inner ℝ p₀ (f x₀ (α s) s) - inner ℝ p₀ (f x₀ (α s) s₀)| := abs_add_le _ _
          _ < η / 2 + η / 2 := add_lt_add hf_x hf_t
          _ = η := add_halves η
      have h_hall : 7 * η ≤ L x₀ (α s) s₀ + inner ℝ p₀ (f x₀ (α s) s₀) + q₀ - lam * v₀ :=
        hall_a (α s) (hα.2 s hsT)
      have h_L1 : -η < L (y s) (α s) s - L x₀ (α s) s₀ := (abs_lt.mp hL_diff).1
      have h_in1 : -η < inner ℝ p₀ (f (y s) (α s) s) - inner ℝ p₀ (f x₀ (α s) s₀) :=
        (abs_lt.mp hinner_diff).1
      linarith [h_hall, h_L1, h_in1]
    exact bolza_supersol_step_ineq hreg hlam hη hr_pos hs₀_mem hh_le_T hB_pos hle_B he_v0 hα
      hv_min hφ_tay (hy_bd (s₀ + h) ⟨by linarith, le_rfl⟩) hpt_bd
  have hle_inf : v₀ + η * h ≤ sInf (dppObj '' admissibleControls A s₀ T) := by
    refine le_csInf ((nonempty_admissibleControls hA s₀ T).image dppObj) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hall_α α hα
  dsimp only [v₀, dppObj] at hle_inf
  have hdpp_eq' : bolzaValue f L g A lam T x₀ s₀ =
      sInf ((fun α ↦ (∫ s in s₀..(s₀ + h), L (bolzaTrajectory f α x₀ s₀ T s) (α s) s *
          Real.exp (-lam * (s - s₀))) +
        bolzaValue f L g A lam T (bolzaTrajectory f α x₀ s₀ T (s₀ + h)) (s₀ + h) *
          Real.exp (-lam * h)) '' admissibleControls A s₀ T) := by
    simpa only [add_sub_cancel_left] using hdpp_eq
  rw [← hdpp_eq'] at hle_inf
  have h_pos_prod : 0 < η * h := mul_pos hη hr_pos
  exact absurd hle_inf (not_le_of_gt (lt_add_of_pos_right v₀ h_pos_prod))

/-- **Theorem 1 (`isTerminalHJBSol_bolzaValue`):** Under `IsBolzaRegularOn`, compact nonempty `A`,
`0 ≤ lam`, and `t₀ ≤ T`, `bolzaValue` is a terminal-value HJB viscosity solution on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`. -/
theorem isTerminalHJBSol_bolzaValue
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T) :
    IsTerminalHJBSol f L g A lam t₀ T (bolzaValue f L g A lam T) :=
  ⟨isTerminalHJBSubsol_bolzaValue hreg hA hlam ht₀,
   isTerminalHJBSupersol_bolzaValue hreg hA_comp hA hlam ht₀⟩

end ViscosityExistence

end OptimalControl
