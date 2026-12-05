module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.MaximalPasting
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maximal Parabolic Continuation from Short-Time Existence and Uniqueness
Constructs the maximal admissible smooth parabolic IBVP solution on `closure Q × [0, T_max)`
(`0 < T_max ≤ ⊤`) from short-time smooth existence (`hshort`) and smooth nonlinear parabolic
uniqueness (`smooth_nonlinear_parabolic_unique`), proving the maximal continuation alternative:
if `T_max < ⊤` and the compact 2-jet, uniform parabolicity, and all-order `iteratedFDeriv`
bounds hold on `closure Q × [0, T_max)`, then `u` extends past `T_max` via endpoint derivative
extension (`endpointDerivExtend`), backward-in-time boundary-preserving Seeley extension
(`exists_backward_boundary_extension`), left-right PDE jet propagation, and smooth time-partition
gluing.

## Main declarations
* `TauCeti.PDE.hasMaximalParabolicContinuationFrom_of_shortTime`: maximal continuation theorem
  reducing `HasMaximalParabolicContinuation` to short-time smooth existence.
* `TauCeti.PDE.hasMaximalParabolicContinuationFrom_of_shortTime_paraboloid_fin2`: proved under
  standard Lean axioms, positive witness on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.PDE
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-! ### Section 2: Maximal continuation from short-time existence and positive witness -/

section MaximalContinuationTheorem

private def IsAdmissibleOn
    (Q : Set (Euc n)) (Ω_jet : Set (Euc n × ℝ × Euc n × Mat n))
    (F : Euc n → ℝ → Euc n → Mat n → ℝ) (g u₀ : Euc n → ℝ)
    (T : ℝ) (u : Euc n → ℝ → ℝ) : Prop :=
  0 < T ∧
  (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
  (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
    (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
  (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
    F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
  (∀ x ∈ closure Q, u x 0 = u₀ x) ∧
  (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) ∧
  (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ∃ lam₁ Lam₁, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
        (hessianMatrix (fun y ↦ u y t) x)))

private lemma extend_beyond_horizon
    {Q U_init : Set (Euc n)} (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q)
    {Ω_jet : Set (Euc n × ℝ × Euc n × Mat n)} (hΩ : IsOpen Ω_jet)
    {F : Euc n → ℝ → Euc n → Mat n → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    {g u₀ : Euc n → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    (hshort : ∀ (U_cur : Set (Euc n)) (u_cur : Euc n → ℝ) (lam_cur Lam_cur : ℝ),
      IsOpen U_cur → closure Q ⊆ U_cur → U_cur ⊆ U_init →
      (∀ x ∈ U_cur, ContDiffAt ℝ ∞ u_cur x) →
      SatisfiesNonlinearParabolicCompatibility Q U_cur F g u_cur →
      (∀ x ∈ closure Q, (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x) ∈ Ω_jet) →
      0 < lam_cur → lam_cur ≤ Lam_cur →
      (∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_cur Lam_cur
        (matrixPartialDeriv (F x (u_cur x) (gradient u_cur x)) (hessianMatrix u_cur x))) →
      ∃ (T : ℝ) (v : Euc n → ℝ → ℝ), 0 < T ∧
        (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω_jet) ∧
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F x (v x t) (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x)) ∧
        (∀ x ∈ closure Q, v x 0 = u_cur x) ∧
        (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ∃ lam' Lam', IsUniformlyParabolicMatrix lam' Lam'
            (matrixPartialDeriv (F x (v x t) (gradient (fun y ↦ v y t) x))
              (hessianMatrix (fun y ↦ v y t) x))))
    {T_star : ℝ} (hT_pos : 0 < T_star) {u : Euc n → ℝ → ℝ}
    (hu_sm : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hu_jet : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hu_pde : ∀ x ∈ Q, ∀ t ∈ Ioo 0 T_star, deriv (u x) t =
      F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x))
    (hu_init : ∀ x ∈ closure Q, u x 0 = u₀ x)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ico 0 T_star, u x t = g x)
    {K_jet : Set (Euc n × ℝ × Euc n × Mat n)} (hK_comp : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    (hK_mem : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet)
    (hpar_mem : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, IsUniformlyParabolicMatrix lam₁ Lam₁
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x)))
    (hCm : ∀ m : ℕ, ∃ C_m ≥ 0, ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      ‖iteratedFDeriv ℝ m (uncurry u) (x, t)‖ ≤ C_m) :
    ∃ (τ : ℝ) (u_ext : Euc n → ℝ → ℝ),
      0 < τ ∧ IsAdmissibleOn Q Ω_jet F g u₀ (T_star + τ) u_ext := by
  have hu_sm' : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) z :=
    fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ hu_sm x hx t ht
  let D := endpointDerivExtend T_star u
  have hD_cont : ∀ m, ContinuousOn (D m) (closure Q ×ˢ Icc 0 T_star) := fun m ↦
    continuousOn_endpointDerivExtend hT_pos hu_sm' hCm m
  have hD_eq : ∀ m, ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D m z = iteratedFDeriv ℝ m (uncurry u) z :=
    fun m _ hz ↦ endpointDerivExtend_eq_iteratedFDeriv m hz
  have hD0 : ∀ z ∈ closure Q ×ˢ Ico 0 T_star, D 0 z ![] = u z.1 z.2 := fun z hz ↦ by
    rw [hD_eq 0 z hz, iteratedFDeriv_zero_apply]; rfl
  obtain ⟨U_star, δ, u_bar, hU_star, hcl_star, hU_sub, hδ_pos, hδT,
      hu_bar_cd, hu_bar_eq, _, hu_bar_bc, _⟩ :=
    exists_backward_boundary_extension hn hQ hU_init hcl_init hg_sm hT_pos
      hD_cont hu_sm' hD_eq hD0 hu_bc
  let u_T : Euc n → ℝ := fun x ↦ u_bar x T_star
  obtain ⟨hu_T_cd, hu_T_jet, hu_T_par, hu_T_compat⟩ :=
    compat_and_bounds_at_terminal hQ hU_star hcl_star hΩ hK_comp hK_sub hF_sm hδ_pos hδT
      hu_bar_cd hu_bar_eq hu_bar_bc hK_mem (fun x hxQ t ht hlt ↦ hu_pde x hxQ t ⟨ht.1, hlt⟩)
      hpar_mem
  obtain ⟨τ, v, hτ_pos, hv_sm, hv_jet, hv_pde, hv_init, hv_bc, hv_par⟩ :=
    hshort U_star u_T lam₁ Lam₁ hU_star hcl_star hU_sub hu_T_cd hu_T_compat hu_T_jet
      hlam₁ hLam₁ hu_T_par
  obtain ⟨u_ext, hu_ext_sm, hu_ext_jet, hu_ext_pde, hu_ext_init, hu_ext_bc, hjet_lt, hjet_ge⟩ :=
    paste_continuation_solution hn hQ hU_star hcl_star hΩ hF_sm hδ_pos hδT hτ_pos
      hu_sm hu_jet hu_pde hu_init hu_bc hu_bar_cd hu_bar_eq hu_T_jet
      hv_sm hv_jet hv_pde hv_init hv_bc
  have hu_ext_par : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_star + τ), ∃ lam' Lam',
      IsUniformlyParabolicMatrix lam' Lam'
        (matrixPartialDeriv (F x (u_ext x t) (gradient (fun y ↦ u_ext y t) x))
          (hessianMatrix (fun y ↦ u_ext y t) x)) := by
    intro x hx t ht
    rcases lt_or_ge t T_star with hlt | hge
    · have hj := hjet_lt x hx t ⟨ht.1, hlt⟩
      have hj1 : u_ext x t = u x t := congrArg (fun q ↦ q.2.1) hj
      have hj2 : gradient (fun y ↦ u_ext y t) x = gradient (fun y ↦ u y t) x :=
        congrArg (fun q ↦ q.2.2.1) hj
      have hj3 : hessianMatrix (fun y ↦ u_ext y t) x = hessianMatrix (fun y ↦ u y t) x :=
        congrArg (fun q ↦ q.2.2.2) hj
      rw [hj1, hj2, hj3]
      exact ⟨lam₁, Lam₁, hpar_mem x hx t ⟨ht.1, hlt⟩⟩
    · have hj := hjet_ge x hx t ⟨hge, ht.2⟩
      have hj1 : u_ext x t = v x (t - T_star) := congrArg (fun q ↦ q.2.1) hj
      have hj2 : gradient (fun y ↦ u_ext y t) x = gradient (fun y ↦ v y (t - T_star)) x :=
        congrArg (fun q ↦ q.2.2.1) hj
      have hj3 : hessianMatrix (fun y ↦ u_ext y t) x =
          hessianMatrix (fun y ↦ v y (t - T_star)) x := congrArg (fun q ↦ q.2.2.2) hj
      rw [hj1, hj2, hj3]
      exact hv_par x hx (t - T_star) ⟨by linarith, by linarith [ht.2]⟩
  exact ⟨τ, u_ext, hτ_pos, by linarith, hu_ext_sm, hu_ext_jet, hu_ext_pde, hu_ext_init,
    hu_ext_bc, hu_ext_par⟩

/-- **Maximal parabolic continuation from short-time existence and uniqueness**: given a short-time
smooth IBVP existence theorem `hshort` for compatible smooth initial data on open neighborhoods of
`closure Q`, there exists a maximal horizon `0 < T_max ≤ ⊤` and a smooth solution
`u ∈ C^∞(closure Q × [0, T_max))` witnessing `HasMaximalParabolicContinuation`.
-/
theorem hasMaximalParabolicContinuationFrom_of_shortTime
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hshort : ∀ (U_cur : Set (EuclideanSpace ℝ (Fin n))) (u_cur : EuclideanSpace ℝ (Fin n) → ℝ)
      (lam_cur Lam_cur : ℝ), IsOpen U_cur → closure Q ⊆ U_cur → U_cur ⊆ U_init →
      (∀ x ∈ U_cur, ContDiffAt ℝ ∞ u_cur x) →
      SatisfiesNonlinearParabolicCompatibility Q U_cur F g u_cur →
      (∀ x ∈ closure Q, (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x) ∈ Ω_jet) →
      0 < lam_cur → lam_cur ≤ Lam_cur →
      (∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_cur Lam_cur
        (matrixPartialDeriv (F x (u_cur x) (gradient u_cur x)) (hessianMatrix u_cur x))) →
      ∃ (T : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), 0 < T ∧
        (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω_jet) ∧
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F x (v x t) (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x)) ∧
        (∀ x ∈ closure Q, v x 0 = u_cur x) ∧
        (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ∃ lam' Lam', IsUniformlyParabolicMatrix lam' Lam'
            (matrixPartialDeriv (F x (v x t) (gradient (fun y ↦ v y t) x))
              (hessianMatrix (fun y ↦ v y t) x)))) :
    HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet}
      (fun x _t z p r ↦ F x z p r) (fun x _t ↦ g x) u₀ := by
  classical
  let S : Set ENNReal :=
    {t | ∃ (T : ℝ) (u : Euc n → ℝ → ℝ), ENNReal.ofReal T = t ∧ IsAdmissibleOn Q Ω_jet F g u₀ T u}
  let T_max : ENNReal := sSup S
  obtain ⟨T₀, u_init_sol, hT₀_pos, hsm₀, hjet₀, hpde₀, hinit₀, hbc₀, hpar₀⟩ :=
    hshort U_init u₀ lam₀ Lam₀ hU_init hcl_init subset_rfl hu₀_sm hcompat hjet_init hlam hLam
      hpar_init
  have hadm₀ : IsAdmissibleOn Q Ω_jet F g u₀ T₀ u_init_sol :=
    ⟨hT₀_pos, hsm₀, hjet₀, hpde₀, hinit₀, hbc₀, hpar₀⟩
  have hS_ne : S.Nonempty := ⟨ENNReal.ofReal T₀, T₀, u_init_sol, rfl, hadm₀⟩
  have hTmax_pos : 0 < T_max :=
    (ENNReal.ofReal_pos.mpr hT₀_pos).trans_le
      (le_sSup (⟨T₀, u_init_sol, rfl, hadm₀⟩ : ENNReal.ofReal T₀ ∈ S))
  have huniq : ∀ {T₁ T₂ : ℝ} {u₁ u₂ : Euc n → ℝ → ℝ},
      IsAdmissibleOn Q Ω_jet F g u₀ T₁ u₁ → IsAdmissibleOn Q Ω_jet F g u₀ T₂ u₂ →
      T₁ ≤ T₂ → ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T₁, u₁ x t = u₂ x t := by
    intro T₁ T₂ u₁ u₂ ha₁ ha₂ hle
    exact smooth_nonlinear_parabolic_unique hQ.isOpen hQ.isBounded ha₁.1 hΩ hF_sm
      ha₁.2.1 (fun z hz ↦ ha₂.2.1 z ⟨hz.1, hz.2.1, hz.2.2.trans hle⟩)
      ha₁.2.2.1 ha₁.2.2.2.1 (fun x hx t ht ↦ ha₂.2.2.2.1 x hx t ⟨ht.1, ht.2.trans hle⟩)
      (fun x hx ↦ (ha₁.2.2.2.2.1 x hx).trans (ha₂.2.2.2.2.1 x hx).symm)
      (fun x hx t ht ↦ (ha₁.2.2.2.2.2.1 x hx t ht).trans
        (ha₂.2.2.2.2.2.1 x hx t ⟨ht.1, ht.2.trans hle⟩).symm)
      ha₁.2.2.2.2.2.2
  have hex_max : ∃ u_max : Euc n → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
        ContDiffAt ℝ ∞ (uncurry u_max) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
        (x, u_max x t, gradient (fun y ↦ u_max y t) x,
          hessianMatrix (fun y ↦ u_max y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → ENNReal.ofReal t < T_max →
        deriv (u_max x) t = F x (u_max x t) (gradient (fun y ↦ u_max y t) x)
          (hessianMatrix (fun y ↦ u_max y t) x)) ∧
      (∀ x ∈ closure Q, u_max x 0 = u₀ x) ∧
      (∀ x ∈ frontier Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max → u_max x t = g x) := by
    by_cases hmem : T_max ∈ S
    · obtain ⟨T_s, u_s, hTs_eq, hadm_s⟩ := hmem
      refine ⟨u_s, ?_, ?_, ?_, hadm_s.2.2.2.2.1, ?_⟩
      · intro x hx t ht0 htlt
        exact hadm_s.2.1 (x, t)
          ⟨hx, ht0, ((ENNReal.ofReal_lt_ofReal_iff hadm_s.1).mp (hTs_eq ▸ htlt)).le⟩
      · intro x hx t ht0 htlt
        exact hadm_s.2.2.1 x hx t
          ⟨ht0, ((ENNReal.ofReal_lt_ofReal_iff hadm_s.1).mp (hTs_eq ▸ htlt)).le⟩
      · intro x hx t ht0 htlt
        exact hadm_s.2.2.2.1 x hx t
          ⟨ht0, ((ENNReal.ofReal_lt_ofReal_iff hadm_s.1).mp (hTs_eq ▸ htlt)).le⟩
      · intro x hx t ht0 htlt
        exact hadm_s.2.2.2.2.2.1 x hx t
          ⟨ht0, ((ENNReal.ofReal_lt_ofReal_iff hadm_s.1).mp (hTs_eq ▸ htlt)).le⟩
    · have hlt_Tmax : ∀ {t : ENNReal}, t ∈ S → t < T_max := fun ht ↦
        lt_of_le_of_ne (le_sSup ht) fun heq ↦ hmem (heq ▸ ht)
      let StepState := Σ' (T : ℝ) (u : Euc n → ℝ → ℝ), ENNReal.ofReal T < T_max ∧
        IsAdmissibleOn Q Ω_jet F g u₀ T u
      let nextStep : (s : StepState) → Σ' (s' : StepState),
          (if T_max = ⊤ then max (s.1 + 1) (T₀ + 1) < s'.1
           else (s.1 + T_max.toReal) / 2 < s'.1) := fun ⟨T, _, hT_lt, _⟩ ↦ by
        let target : ℝ := if T_max = ⊤ then max (T + 1) (T₀ + 1) else (T + T_max.toReal) / 2
        have htarget_lt : ENNReal.ofReal target < T_max := by
          by_cases htop : T_max = ⊤
          · simp [htop]
          · have hT_lt_real : T < T_max.toReal := by
              rw [← ENNReal.ofReal_toReal htop] at hT_lt
              exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hTmax_pos.ne' htop)).mp hT_lt
            have hmid_lt : target < T_max.toReal := by
              dsimp [target]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop]; linarith
            simpa [ENNReal.ofReal_toReal htop] using
              (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hTmax_pos.ne' htop)).mpr hmid_lt
        have hex : ∃ T' u', ENNReal.ofReal target < ENNReal.ofReal T' ∧
            ENNReal.ofReal T' < T_max ∧ IsAdmissibleOn Q Ω_jet F g u₀ T' u' := by
          obtain ⟨s_el, hs_S, hs_gt⟩ := lt_sSup_iff.mp htarget_lt
          obtain ⟨T', u', rfl, hadm'⟩ := hs_S
          exact ⟨T', u', hs_gt, hlt_Tmax ⟨T', u', rfl, hadm'⟩, hadm'⟩
        let T' := Classical.choose hex
        let u' := Classical.choose (Classical.choose_spec hex)
        have hspec' := Classical.choose_spec (Classical.choose_spec hex)
        refine ⟨⟨T', u', hspec'.2.1, hspec'.2.2⟩, ?_⟩
        have hlt' : target < T' := (ENNReal.ofReal_lt_ofReal_iff hspec'.2.2.1).mp hspec'.1
        dsimp [target] at hlt'
        by_cases htop : T_max = ⊤
        · simp only [htop, ↓reduceIte] at hlt' ⊢; exact hlt'
        · simp only [htop, ↓reduceIte] at hlt' ⊢; exact hlt'
      let seq : ℕ → StepState := Nat.rec
        ⟨T₀, u_init_sol, hlt_Tmax ⟨T₀, u_init_sol, rfl, hadm₀⟩, hadm₀⟩
        fun _ cur ↦ (nextStep cur).1
      let T_seq : ℕ → ℝ := fun k ↦ (seq k).1
      let u_seq : ℕ → Euc n → ℝ → ℝ := fun k ↦ (seq k).2.1
      have hadm_seq : ∀ k, IsAdmissibleOn Q Ω_jet F g u₀ (T_seq k) (u_seq k) := fun k ↦
        (seq k).2.2.2
      have hT0_seq : 0 < T_seq 0 := (hadm_seq 0).1
      have hT_succ : ∀ k, T_seq k < T_seq (k + 1) ∧
          (if T_max = ⊤ then max (T_seq k + 1) (T₀ + 1) < T_seq (k + 1)
           else (T_seq k + T_max.toReal) / 2 < T_seq (k + 1)) := fun k ↦ by
        have hspec := (nextStep (seq k)).2
        refine ⟨?_, hspec⟩
        by_cases htop : T_max = ⊤
        · simp only [htop, ↓reduceIte] at hspec
          exact lt_of_lt_of_le (by linarith) (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hspec))
        · simp only [htop, ↓reduceIte] at hspec
          have h1 : ENNReal.ofReal (seq k).1 < ENNReal.ofReal T_max.toReal := by
            rw [ENNReal.ofReal_toReal htop]; exact (seq k).2.2.1
          have hT_lt_real :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hTmax_pos.ne' htop)).mp h1
          linarith
      have hT_mono : StrictMono T_seq := strictMono_nat_of_lt_succ fun k ↦ (hT_succ k).1
      have hcofinal : ∀ t, ENNReal.ofReal t < T_max → ∃ k : ℕ, t < T_seq k := fun t ht ↦ by
        by_cases htop : T_max = ⊤
        · have hlb : ∀ k : ℕ, T₀ + k ≤ T_seq k := fun k ↦ by
            induction k with
            | zero => change T₀ + (0 : ℕ) ≤ T₀; norm_num
            | succ k ih =>
              have hs := (hT_succ k).2; simp only [htop, ↓reduceIte] at hs
              have := lt_of_le_of_lt (le_max_left _ _) hs; push_cast; linarith
          obtain ⟨k, _⟩ := exists_nat_gt (t - T₀); exact ⟨k, by linarith [hlb k]⟩
        · have ht_lt : t < T_max.toReal := by
            by_cases ht0 : 0 ≤ t
            · rw [← ENNReal.ofReal_toReal htop] at ht
              exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hTmax_pos.ne' htop)).mp ht
            · exact lt_trans (not_le.mp ht0) (ENNReal.toReal_pos hTmax_pos.ne' htop)
          have hgap : ∀ k : ℕ, T_max.toReal - T_seq k ≤ (T_max.toReal - T₀) / 2 ^ k := fun k ↦ by
            induction k with
            | zero => change T_max.toReal - T₀ ≤ _; simp
            | succ k ih =>
              have hs := (hT_succ k).2; simp only [htop, ↓reduceIte] at hs
              calc T_max.toReal - T_seq (k + 1)
                  ≤ T_max.toReal - (T_seq k + T_max.toReal) / 2 := by linarith
                _ = (T_max.toReal - T_seq k) / 2 := by ring
                _ ≤ ((T_max.toReal - T₀) / 2 ^ k) / 2 := by linarith
                _ = (T_max.toReal - T₀) / 2 ^ (k + 1) := by rw [pow_succ]; ring
          have htend : Tendsto (fun k : ℕ ↦ (T_max.toReal - T₀) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.div_atTop
              (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
          obtain ⟨k, _⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr ht_lt))).exists
          exact ⟨k, by linarith [hgap k]⟩
      have hagree : ∀ j k, j ≤ k → ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_seq j),
          u_seq j x t = u_seq k x t := fun j k hjk ↦
        huniq (hadm_seq j) (hadm_seq k) (hT_mono.monotone hjk)
      let u_glued := gluedTimeSol T_seq u_seq
      have hug_eq : ∀ k, ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_seq k), u_glued x t = u_seq k x t :=
        fun k x hx t ht ↦ gluedTimeSol_eq_on hT0_seq hT_mono hagree k hx ht
      have hug_sm : ∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
          ContDiffAt ℝ ∞ (uncurry u_glued) (x, t) := fun x hx t ht0 htlt ↦ by
        obtain ⟨k, hk⟩ := hcofinal t htlt
        exact contDiffAt_gluedTimeSol hT0_seq hT_mono (fun m z hz ↦ (hadm_seq m).2.1 z hz) hx ht0 hk
      have hgh_cl_k : ∀ {k : ℕ} {x : Euc n} {t : ℝ}, x ∈ closure Q → t ∈ Icc 0 (T_seq k) →
          gradient (fun y ↦ u_glued y t) x = gradient (fun y ↦ u_seq k y t) x ∧
          hessianMatrix (fun y ↦ u_glued y t) x = hessianMatrix (fun y ↦ u_seq k y t) x :=
        fun {k x t} hx ht ↦ grad_hess_eq_of_eqOn_closure hQ.isOpen hx
          ((hug_sm x hx t ht.1 ((seq k).2.2.1.trans_le' (ENNReal.ofReal_le_ofReal ht.2))).of_le
            (by simp) |>.comp x (contDiffAt_id.prodMk contDiffAt_const))
          (((hadm_seq k).2.1 (x, t) ⟨hx, ht⟩ |>.of_le (by simp)).comp x
            (contDiffAt_id.prodMk contDiffAt_const))
          fun y hy ↦ hug_eq k y hy t ht
      refine ⟨u_glued, hug_sm, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht0 htlt
        obtain ⟨k, hk⟩ := hcofinal t htlt
        obtain ⟨hgr, hhs⟩ := hgh_cl_k hx ⟨ht0, hk.le⟩
        rw [hug_eq k x hx t ⟨ht0, hk.le⟩, hgr, hhs]; exact (hadm_seq k).2.2.1 x hx t ⟨ht0, hk.le⟩
      · intro x hx t ht0 htlt
        obtain ⟨k, hk⟩ := hcofinal t htlt
        have hev_t : u_glued x =ᶠ[𝓝 t] u_seq k x := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, hk⟩] with s hs
          exact hug_eq k x (subset_closure hx) s ⟨hs.1.le, hs.2.le⟩
        obtain ⟨hgr, hhs⟩ := hgh_cl_k (subset_closure hx) ⟨ht0.le, hk.le⟩
        rw [hev_t.deriv_eq, hug_eq k x (subset_closure hx) t ⟨ht0.le, hk.le⟩, hgr, hhs]
        exact (hadm_seq k).2.2.2.1 x hx t ⟨ht0, hk.le⟩
      · intro x hx
        rw [hug_eq 0 x hx 0 (left_mem_Icc.mpr hT0_seq.le)]; exact (hadm_seq 0).2.2.2.2.1 x hx
      · intro x hx t ht0 htlt
        obtain ⟨k, hk⟩ := hcofinal t htlt
        rw [hug_eq k x (frontier_subset_closure hx) t ⟨ht0, hk.le⟩]
        exact (hadm_seq k).2.2.2.2.2.1 x hx t ⟨ht0, hk.le⟩
  obtain ⟨u_max, hu_sm, hu_jet, hu_pde, hu_init, hu_bc⟩ := hex_max
  refine ⟨T_max, u_max, hTmax_pos, hu_sm, hu_jet, hu_pde, hu_init, hu_bc, ?_⟩
  intro hfin
  by_contra hne
  let T_star : ℝ := T_max.toReal
  have hT_star_pos : 0 < T_star := ENNReal.toReal_pos hTmax_pos.ne' hne
  have hTs_star : ENNReal.ofReal T_star = T_max := ENNReal.ofReal_toReal hne
  obtain ⟨⟨K_jet5, hK5_comp, hK5_sub, hK5_mem⟩, ⟨lam₁, Lam₁, hlam₁, hLam₁, hpar_mem⟩, hCm⟩ :=
    hfin T_star hT_star_pos hTs_star
  let π : Euc n × ℝ × ℝ × Euc n × Mat n → Euc n × ℝ × Euc n × Mat n :=
    fun q ↦ (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)
  have hπ_cont : Continuous π := continuous_fst.prodMk
    (continuous_snd.snd.fst.prodMk (continuous_snd.snd.snd.fst.prodMk
      continuous_snd.snd.snd.snd))
  have hlt_of_Ico : ∀ {t : ℝ}, t ∈ Ico 0 T_star → ENNReal.ofReal t < T_max := fun ht ↦
    hTs_star ▸ (ENNReal.ofReal_lt_ofReal_iff hT_star_pos).mpr ht.2
  obtain ⟨τ, u_ext, hτ_pos, hadm_ext⟩ := extend_beyond_horizon hn hQ hΩ hF_sm hU_init hcl_init
    hg_sm hshort hT_star_pos
    (fun x hx t ht ↦ hu_sm x hx t ht.1 (hlt_of_Ico ht))
    (fun x hx t ht ↦ hu_jet x hx t ht.1 (hlt_of_Ico ht))
    (fun x hx t ht ↦ hu_pde x hx t ht.1 (hlt_of_Ico ⟨ht.1.le, ht.2⟩))
    hu_init
    (fun x hx t ht ↦ hu_bc x hx t ht.1 (hlt_of_Ico ht))
    (hK5_comp.image hπ_cont) (by rintro _ ⟨q, hq, rfl⟩; exact hK5_sub hq) hlam₁ hLam₁
    (fun x hx t ht ↦ ⟨_, hK5_mem (x, t) ⟨hx, ht⟩, rfl⟩)
    (fun x hx t ht ↦ hpar_mem (x, t) ⟨hx, ht⟩)
    (fun m ↦ hCm m (mod_cast le_top))
  have hle : ENNReal.ofReal (T_star + τ) ≤ T_max :=
    le_sSup (⟨T_star + τ, u_ext, rfl, hadm_ext⟩ : ENNReal.ofReal (T_star + τ) ∈ S)
  have hlt : T_max < ENNReal.ofReal (T_star + τ) := by
    rw [← hTs_star]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact absurd hle (not_le.mpr hlt)

/-- Positive witness (`n = 2`): on `Metric.ball 0 1 ⊆ ℝ²` with autonomous operator
`F(x, z, p, R) = tr(R) - 2 ⟪x, p⟫ + 3 z`, `g = 0`, and `u₀(x) = 1 - ‖x‖²`, all hypotheses of
`hasMaximalParabolicContinuationFrom_of_shortTime` hold under standard Lean axioms, yielding
`HasMaximalParabolicContinuation` whenever short-time smooth existence is supplied. -/
theorem hasMaximalParabolicContinuationFrom_of_shortTime_paraboloid_fin2
    (hshort : ∀ (U_cur : Set (EuclideanSpace ℝ (Fin 2))) (u_cur : EuclideanSpace ℝ (Fin 2) → ℝ)
      (lam_cur Lam_cur : ℝ),
      IsOpen U_cur → closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆ U_cur →
      U_cur ⊆ Set.univ →
      (∀ x ∈ U_cur, ContDiffAt ℝ ∞ u_cur x) →
      SatisfiesNonlinearParabolicCompatibility (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) U_cur
        (fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)) 0 u_cur →
      (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x) ∈ Set.univ) →
      0 < lam_cur → lam_cur ≤ Lam_cur →
      (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsUniformlyParabolicMatrix lam_cur Lam_cur
          (matrixPartialDeriv
            ((fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)) x
              (u_cur x) (gradient u_cur x))
            (hessianMatrix u_cur x))) →
      ∃ (T : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ), 0 < T ∧
        (∀ z ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Icc 0 T,
          ContDiffAt ℝ ∞ (uncurry v) z) ∧
        (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ∀ t ∈ Icc 0 T,
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Set.univ) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          (∑ k : Fin 2, hessianMatrix (fun y ↦ v y t) x k k) +
            (-2 * inner ℝ x (gradient (fun y ↦ v y t) x) + 3 * v x t)) ∧
        (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), v x 0 = u_cur x) ∧
        (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ∀ t ∈ Icc 0 T, v x t = 0) ∧
        (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ∀ t ∈ Icc 0 T,
          ∃ lam' Lam', IsUniformlyParabolicMatrix lam' Lam'
            (matrixPartialDeriv
              ((fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)) x
                (v x t) (gradient (fun y ↦ v y t) x))
              (hessianMatrix (fun y ↦ v y t) x)))) :
    HasMaximalParabolicContinuation ∞ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      0 (fun x ↦ 1 - ‖x‖ ^ 2) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
    fun x z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z)
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ (1 - ‖x‖ ^ 2) * Real.exp (-t)
  have hQ : IsSmoothBoundedDomain Q := isSmoothBoundedDomain_ball 0 zero_lt_one
  have hF_sm : ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ×
        Matrix (Fin 2) (Fin 2) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Set.univ := by
    let diagEntry : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := fun i ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have htr : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ×
          Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i : Fin 2, q.2.2.2 i i) :=
      ContDiff.sum fun i _ ↦
        (diagEntry i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hlow : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ×
          Matrix (Fin 2) (Fin 2) ℝ ↦ -2 * inner ℝ q.1 q.2.2.1 + 3 * q.2.1) :=
      (contDiff_const.mul
        (contDiff_fst.inner ℝ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).add
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    exact (htr.add hlow).contDiffOn
  have hu₀_cd : ContDiff ℝ ∞ u₀ :=
    contDiff_const.sub (by
      have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x :=
        funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
      rw [hfn]; exact contDiff_id.inner ℝ contDiff_id)
  have hw_cd : ContDiff ℝ ∞ (uncurry w) :=
    (hu₀_cd.comp contDiff_fst).mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hcompat : SatisfiesNonlinearParabolicCompatibility Q Set.univ F 0 u₀ := by
    refine satisfiesNonlinearParabolicCompatibility_of_solution (w := w) zero_lt_one
      (fun _ _ _ _ ↦ hw_cd.contDiffAt)
      (fun x _ ↦ Filter.Eventually.of_forall fun y ↦ by simp [w, u₀])
      (fun x hx t _ ↦ by
        have hfr : ‖x‖ = 1 := by
          simpa [Q, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hx.2
        simp [w, hfr])
      (fun x _ ↦ Filter.Eventually.of_forall fun ⟨y, t⟩ ↦ ?_)
    have hdt : deriv (w y) t = -(1 - ‖y‖ ^ 2) * Real.exp (-t) := by
      have hd : HasDerivAt (w y) (-(1 - ‖y‖ ^ 2) * Real.exp (-t)) t := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - ‖y‖ ^ 2) * Real.exp (-s))
            ((1 - ‖y‖ ^ 2) * (Real.exp (-t) * -1)) t :=
          ((hasDerivAt_id t).neg.exp).const_mul (1 - ‖y‖ ^ 2)
        exact hd1.congr_deriv (by ring)
      exact hd.deriv
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ w z t) =
        fun z ↦ Real.exp (-t) - Real.exp (-t) * inner ℝ z z := funext fun z ↦ by
      simp [w]; ring
    have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ w z t) =
        fun z ↦ (-2 * Real.exp (-t)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z := by
      funext z; rw [hfn]
      have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-t) -
          Real.exp (-t) * inner ℝ z z)
          ((-2 * Real.exp (-t)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z) z := by
        have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul (Real.exp (-t))
        refine ((hasFDerivAt_const (Real.exp (-t)) z).sub h1).congr_fderiv ?_
        ext v; simp [real_inner_comm]; ring
      exact hd.fderiv
    have hgrad : gradient (fun z ↦ w z t) y = (-2 * Real.exp (-t)) • y := by
      ext i; rw [gradient_apply_eq_fderiv, hfd]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, PiLp.smul_apply]
      rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    have hhess : ∀ i : Fin 2, hessianMatrix (fun z ↦ w z t) y i i = -2 * Real.exp (-t) := by
      intro i; rw [hessianMatrix_apply, hfd]
      let L₂ := (-2 * Real.exp (-t)) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
      change (fderiv ℝ L₂ y) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = _
      rw [L₂.hasFDerivAt.fderiv]; simp [L₂]
    rw [hdt]
    dsimp only [F]
    simp_rw [hhess, hgrad, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [Fin.sum_univ_two, w]; ring
  refine hasMaximalParabolicContinuationFrom_of_shortTime (n := 2) (by decide) hQ isOpen_univ
    hF_sm isOpen_univ (subset_univ _) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hu₀_cd.contDiffAt)
    hcompat (fun _ _ ↦ Set.mem_univ _) zero_lt_one le_rfl (fun _ _ ↦ ?_) hshort
  rw [matrixPartialDeriv_trace_add_const]; exact isUniformlyParabolicMatrix_one

end MaximalContinuationTheorem

end TauCeti.PDE
end
