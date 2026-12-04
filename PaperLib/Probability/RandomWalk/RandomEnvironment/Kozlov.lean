module

public import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
public import PaperLib.Probability.RandomWalk.RandomEnvironment.PathIntertwining
public import PaperLib.Probability.RandomWalk.RandomEnvironment.MongeAmpere
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.HittingTime

/-!
# Kozlov's Ergodicity Theorem, Stopped Green-Potential Bounds, and RWRE Conjectures

Ergodic theory of the environment viewed from the particle (Kozlov 1985; Bolthausen & Sznitman
2002, Lemma 1.2), stopped Green-potential bounds for balanced RWRE via the discrete ABP maximum
principle (Lawler 1982), and canonical open conjectures in multi-dimensional RWRE.

## Main definitions

* `PaperLib.ProbabilityTheory.trajShift`, `PaperLib.ProbabilityTheory.localProjTraj`,
  `PaperLib.ProbabilityTheory.latticeBallExitTime`.
* `PaperLib.ProbabilityTheory.rwreVelocityEvent`,
  `PaperLib.ProbabilityTheory.rwreDirectionalEscapeEvent`,
  `PaperLib.ProbabilityTheory.HasQuenchedLimitingVelocity`,
  `PaperLib.ProbabilityTheory.HasAnnealedLimitingVelocity`,
  `PaperLib.ProbabilityTheory.IsUniformlyEllipticIidEnv`.
* `PaperLib.ProbabilityTheory.RwreLawOfLargeNumbersConjecture`,
  `PaperLib.ProbabilityTheory.KalikowZeroOneConjecture`.

## Main results

* `PaperLib.ProbabilityTheory.mutuallyAbsolutelyContinuous_of_envViewKernel_invariant`,
  `PaperLib.ProbabilityTheory.ergodic_shift_envChainLawOfMeasure`,
  `PaperLib.ProbabilityTheory.ergodic_shift_localProcess`,
  `PaperLib.ProbabilityTheory.eq_of_envViewKernel_invariant_of_absolutelyContinuous`.
* `PaperLib.ProbabilityTheory.stoppedGreenPotential_le`,
  `PaperLib.ProbabilityTheory.exists_const_gt_one_stoppedGreenPotential_le_sq`.
* `PaperLib.ProbabilityTheory.hasAnnealedLimitingVelocity_iff_hasQuenchedLimitingVelocity`,
  `PaperLib.ProbabilityTheory.eq_of_hasAnnealedLimitingVelocity`,
  `PaperLib.ProbabilityTheory.annealedJointLaw_directionalEscape_eq_one_of_inner_pos`,
  `PaperLib.ProbabilityTheory.annealedJointLaw_directionalEscape_eq_zero_of_inner_neg`.

## References

* S. M. Kozlov, *Russian Math. Surveys* **40** (1985), 73–145; G. F. Lawler, *Comm. Math. Phys.*
  **87** (1982), 81–87; E. Bolthausen & A.-S. Sznitman (2002); O. Zeitouni, *LNM* **1837** (2004).
-/
public section
noncomputable section
open Filter Finset MeasureTheory Preorder ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace PaperLib.ProbabilityTheory

/-! ### 1. Trajectory Shift, Local Projection, and Kozlov's Ergodicity Theorem -/

/-- Canonical one-step trajectory shift $\theta(w)_n = w_{n+1}$ on sequence spaces. -/
def trajShift {α : Type*} (w : ℕ → α) : ℕ → α := fun n ↦ w (n + 1)
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.trajShift`. -/
theorem trajShift_def {α : Type*} (w : ℕ → α) : trajShift w = fun n ↦ w (n + 1) := by rfl
@[simp, grind =] theorem trajShift_apply {α : Type*} (w : ℕ → α) (n : ℕ) :
    trajShift w n = w (n + 1) := by rfl
/-- Borel measurability of the one-step trajectory shift `trajShift`. -/
theorem measurable_trajShift {α : Type*} [MeasurableSpace α] : Measurable (trajShift (α := α)) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

/-- Origin-projection trajectory map $w \mapsto (w_n(0))_{n \in \mathbb{N}}$. -/
def localProjTraj (d : ℕ) (w : ℕ → EnvSpace d) : ℕ → TransitionSimplex d :=
  fun n ↦ envOriginProj d (w n)
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.localProjTraj`. -/
theorem localProjTraj_def (d : ℕ) (w : ℕ → EnvSpace d) :
    localProjTraj d w = fun n ↦ envOriginProj d (w n) := by rfl
@[simp, grind =] theorem localProjTraj_apply (d : ℕ) (w : ℕ → EnvSpace d) (n : ℕ) :
    localProjTraj d w n = envOriginProj d (w n) := by rfl
/-- Borel measurability of `localProjTraj d`. -/
theorem measurable_localProjTraj (d : ℕ) : Measurable (localProjTraj d) :=
  measurable_pi_iff.mpr fun n ↦ (measurable_envOriginProj d).comp (measurable_pi_apply n)

private lemma trajShift_iterate_apply {α : Type*} (b n : ℕ) (w : ℕ → α) :
    (trajShift^[b] w) n = w (b + n) := by
  induction b generalizing n with
  | zero => simp
  | succ b ih => rw [Function.iterate_succ_apply', trajShift_apply, ih]; congr 1; omega

private lemma preimage_trajShift_iterate {α : Type*} {A : Set (ℕ → α)}
    (hA : trajShift ⁻¹' A = A) : ∀ b : ℕ, trajShift^[b] ⁻¹' A = A
  | 0 => by simp
  | b + 1 => by rw [Function.iterate_succ, Set.preimage_comp, preimage_trajShift_iterate hA b, hA]

private lemma finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : ι → Measure α) {s : Set α} (hs : MeasurableSet s) : (∑ i : ι, μ i) s = ∑ i : ι, μ i s := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → α) {g : α → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ a, 0 ≤ g a ∧ g a ≤ C) :
    ∫ a, g a ∂(∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)) = ∑ i : ι, w i * g (x i) := by
  classical
  have hint : ∀ (s : Finset ι), ∫ a, g a ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ s, w i * g (x i) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert b s' hb ih =>
      have : IsFiniteMeasure (ENNReal.ofReal (w b) • Measure.dirac (x b)) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      have : IsFiniteMeasure (∑ i ∈ s', ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
        Finset.sum_induction _ (fun ν ↦ IsFiniteMeasure ν)
          (fun _ _ _ _ ↦ inferInstance) (by infer_instance) fun i _ ↦
            ⟨by simp [ENNReal.ofReal_lt_top]⟩
      have hub : ∀ ν : Measure α, [IsFiniteMeasure ν] → Integrable g ν := fun ν _ ↦
        Integrable.of_bound hg.aestronglyMeasurable C
          (ae_of_all _ fun a ↦ by rw [Real.norm_of_nonneg (hC a).1]; exact (hC a).2)
      rw [Finset.sum_insert hb, integral_add_measure (hub _) (hub _), integral_smul_measure,
        integral_dirac' g (x b) hg.stronglyMeasurable, ENNReal.toReal_ofReal (hw b),
        smul_eq_mul, ih, Finset.sum_insert hb]
  simpa using hint Finset.univ

private lemma symmDiff_null_of_preimage_sdiff_null {d : ℕ} {μ : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsShiftStationary μ) {B : Set (EnvSpace d)}
    (hB : MeasurableSet B) (x : Fin d → ℤ) (hsub : μ ((envShift x ⁻¹' B) \ B) = 0) :
    μ (symmDiff (envShift x ⁻¹' B) B) = 0 := by
  let A : Set (EnvSpace d) := envShift x ⁻¹' B
  have hA : MeasurableSet A := measurable_envShift x hB
  have heq : μ A = μ B := by
    change μ (envShift x ⁻¹' B) = μ B; rw [← Measure.map_apply (measurable_envShift x) hB, hstat x]
  have h1 : μ (A ∩ B) = μ A := by
    have hsplit := measure_inter_add_sdiff A hB (μ := μ); rwa [hsub, add_zero] at hsplit
  have h2 : μ (A ∩ B) + μ (B \ A) = μ B := by
    have hsplit := measure_inter_add_sdiff B hA (μ := μ); rwa [Set.inter_comm] at hsplit
  have hBA : μ (B \ A) = 0 := ((ENNReal.add_right_inj (measure_ne_top μ (A ∩ B))).mp (by
    calc μ (A ∩ B) + 0 = μ B := by rw [add_zero, h1, heq]
      _ = μ (A ∩ B) + μ (B \ A) := h2.symm)).symm
  rw [symmDiff_def]; exact measure_union_null hsub hBA

private lemma measure_eq_zero_or_one_of_stepVec_symmDiff_null {d : ℕ} {μ : Measure (EnvSpace d)}
    (hμ : IsShiftErgodic μ) {B : Set (EnvSpace d)} (hB : MeasurableSet B)
    (hstep : ∀ k : Fin (2 * d + 1), k ≠ 0 → μ (symmDiff (envShift (stepVec d k) ⁻¹' B) B) = 0) :
    μ B = 0 ∨ μ B = 1 := by
  let S : Set (Fin d → ℤ) := {x | μ (symmDiff (envShift x ⁻¹' B) B) = 0}
  have h0 : (0 : Fin d → ℤ) ∈ S := by
    simp [S, show envShift (0 : Fin d → ℤ) ⁻¹' B = B by ext ω; simp [envShift_zero]]
  have hadd : ∀ {x y : Fin d → ℤ}, x ∈ S → y ∈ S → x + y ∈ S := fun {x y} hx hy ↦ by
    have htri : symmDiff (envShift (x + y) ⁻¹' B) B ⊆
        (envShift x ⁻¹' symmDiff (envShift y ⁻¹' B) B) ∪ symmDiff (envShift x ⁻¹' B) B := by
      rw [show envShift (x + y) ⁻¹' B = envShift x ⁻¹' (envShift y ⁻¹' B) by
        ext ω; simp [envShift_add]]
      exact (symmDiff_triangle (envShift x ⁻¹' (envShift y ⁻¹' B)) (envShift x ⁻¹' B) B).trans
        (Set.union_subset_union_left _ fun _ h ↦ h)
    have h1 : μ (envShift x ⁻¹' symmDiff (envShift y ⁻¹' B) B) = 0 := by
      rw [← Measure.map_apply (measurable_envShift x) ((measurable_envShift y hB).symmDiff hB),
        hμ.1 x]; exact hy
    exact measure_mono_null htri (measure_union_null h1 hx)
  have hunit : ∀ (i : Fin d) (ε : ℤ), ε = 1 ∨ ε = -1 →
      Pi.single (M := fun _ : Fin d ↦ ℤ) i ε ∈ S := by
    rintro i ε (rfl | rfl)
    · rw [← stepVec_pos_idx i]; exact hstep _ (Fin.ne_of_val_ne (by dsimp; omega))
    · rw [← stepVec_neg_idx i]; exact hstep _ (Fin.ne_of_val_ne (by dsimp; omega))
  have hsingle_step : ∀ (i : Fin d) (ε : ℤ) (_ : ε = 1 ∨ ε = -1) (n : ℕ),
      Pi.single (M := fun _ : Fin d ↦ ℤ) i ((n : ℤ) * ε) ∈ S := fun i ε hε n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [show Pi.single (M := fun _ : Fin d ↦ ℤ) i (((n + 1 : ℕ) : ℤ) * ε) =
          Pi.single i ((n : ℤ) * ε) + Pi.single i ε by
        ext j; by_cases hji : j = i <;> simp [hji, Nat.cast_add, add_mul]]
      exact hadd ih (hunit i ε hε)
  have hsingle : ∀ (i : Fin d) (z : ℤ), Pi.single (M := fun _ : Fin d ↦ ℤ) i z ∈ S := fun i z ↦ by
    cases z with
    | ofNat n => simpa using hsingle_step i 1 (Or.inl rfl) n
    | negSucc n =>
      simpa [Int.negSucc_eq, Nat.cast_add] using hsingle_step i (-1) (Or.inr rfl) (n + 1)
  have hall : ∀ x : Fin d → ℤ, x ∈ S := fun x ↦ by
    rw [← Finset.univ_sum_single x]; exact Finset.sum_induction (fun i ↦ Pi.single i (x i))
      (fun s ↦ s ∈ S) (fun _ _ ha hb ↦ hadd ha hb) h0 (fun i _ ↦ hsingle i (x i))
  exact (isShiftErgodic_iff_ae_invariant.mp hμ).2 B hB hall

/-- **Kozlov's mutual absolute continuity theorem** (Kozlov 1985; Bolthausen & Sznitman 2002,
Lemma 1.2): if $\mu$ is an $E$-elliptic shift-ergodic probability measure on $\Omega_d$ and
$\lambda \ll \mu$ is an invariant probability measure for $R_E$, then $\lambda \sim \mu$. -/
theorem mutuallyAbsolutelyContinuous_of_envViewKernel_invariant {d : ℕ}
    {μ lam : Measure (EnvSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure lam]
    (hμ : IsShiftErgodic μ) {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    (hell : IsEllipticEnvOn μ E) (hinv : envViewKernel E hE ∘ₘ lam = lam) (hac : lam ≪ μ) :
    MeasureTheory.MutuallyAbsolutelyContinuous lam μ := by
  let f : EnvSpace d → ℝ≥0∞ := lam.rnDeriv μ
  have hf_meas : Measurable f := Measure.measurable_rnDeriv lam μ
  let N : Set (EnvSpace d) := {ω | f ω = 0}
  have hN_meas : MeasurableSet N := measurableSet_eq_fun hf_meas measurable_const
  have hlam_eq : μ.withDensity f = lam := Measure.withDensity_rnDeriv_eq lam μ hac
  have hlamN : lam N = 0 := by
    rw [← hlam_eq, withDensity_apply _ hN_meas,
      setLIntegral_eq_zero_iff' hN_meas hf_meas.aemeasurable]
    exact ae_of_all _ fun _ hω ↦ hω
  have hker_zero : ∫⁻ ω, f ω * (envViewKernel E hE ω N) ∂μ = 0 := by
    change ∫⁻ ω, (f * fun ω ↦ envViewKernel E hE ω N) ω ∂μ = 0
    rw [← lintegral_withDensity_eq_lintegral_mul (μ := μ) hf_meas
      (Kernel.measurable_coe (envViewKernel E hE) hN_meas), hlam_eq,
      ← Measure.bind_apply hN_meas (Kernel.measurable _).aemeasurable, hinv, hlamN]
  have hae_ker : (fun ω ↦ f ω * (envViewKernel E hE ω N)) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff (hf_meas.mul (Kernel.measurable_coe _ hN_meas))).mp hker_zero
  have hstep : ∀ k : Fin (2 * d + 1), k ≠ 0 →
      μ (symmDiff (envShift (stepVec d k) ⁻¹' N) N) = 0 := fun k hk0 ↦ by
    refine symmDiff_null_of_preimage_sdiff_null hμ.1 hN_meas (stepVec d k) ?_
    rw [show envShift (stepVec d k) ⁻¹' N \ N =
      {ω | ¬ (ω ∈ envShift (stepVec d k) ⁻¹' N → ω ∈ N)} by ext ω; simp [Set.mem_sdiff]]
    refine ae_iff.mp ?_; filter_upwards [hae_ker, hell] with ω hω hellω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, N] at hω ⊢; intro hshiftN
    have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((E (ω 0)).1 k) :=
      ENNReal.ofReal_pos.mpr (hellω 0 k hk0)
    have hterm_le : ENNReal.ofReal ((E (ω 0)).1 k) ≤ envViewKernel E hE ω N := by
      rw [envViewKernel_apply, finset_sum_measure_apply' _ hN_meas]; refine (le_of_eq ?_).trans
        (Finset.single_le_sum (f := fun j ↦ (ENNReal.ofReal ((E (ω 0)).1 j) •
          Measure.dirac (envShift (stepVec d j) ω)) N) (fun _ _ ↦ bot_le) (Finset.mem_univ k))
      simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hN_meas,
        show envShift (stepVec d k) ω ∈ N from hshiftN]
    have hprod0 : f ω * ENNReal.ofReal ((E (ω 0)).1 k) = 0 :=
      le_antisymm ((mul_le_mul_right hterm_le (f ω)).trans_eq hω) bot_le
    exact (mul_eq_zero.mp hprod0).resolve_right hp_pos.ne'
  have hμN : μ N = 0 := by
    rcases measure_eq_zero_or_one_of_stepVec_symmDiff_null hμ hN_meas hstep with h0 | h1
    · exact h0
    · exfalso; have hμNc : μ Nᶜ = 0 := by
        rw [measure_compl hN_meas (measure_ne_top μ N), measure_univ, h1, tsub_self]
      have huniv : lam univ = 0 := by
        rw [← Set.union_compl_self N, measure_union disjoint_compl_right hN_meas.compl, hlamN,
          hac hμNc, add_zero]
      exact zero_ne_one (huniv.symm.trans measure_univ)
  refine ⟨hac, Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  let t : Set (EnvSpace d) := toMeasurable lam s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable lam s
  have hint_t : ∫⁻ ω in t, f ω ∂μ = 0 := by
    rwa [← withDensity_apply _ ht_meas, hlam_eq, measure_toMeasurable s]
  have hdiff_null : μ (t \ N) = 0 := by
    rw [show t \ N = {ω | ¬ (ω ∈ t → f ω = 0)} by ext ω; simp [Set.mem_sdiff, N]]
    exact ae_iff.mp ((ae_restrict_iff' ht_meas).mp ((lintegral_eq_zero_iff hf_meas).mp hint_t))
  exact measure_mono_null
    ((subset_toMeasurable lam s).trans fun ω hω ↦ if hN : ω ∈ N then Or.inr hN else Or.inl ⟨hω, hN⟩)
    (measure_union_null hdiff_null hμN)

private abbrev trajStepKernel {α : Type*} [MeasurableSpace α] (K : Kernel α α) (m : ℕ) :
    Kernel ((i : Finset.Iic m) → α) α :=
  K.comap (fun h : (i : Finset.Iic m) → α ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

private def shiftSlice {α : Type*} (b m : ℕ) (g : (i : Finset.Iic (b + m)) → α) :
    (i : Finset.Iic m) → α :=
  fun i ↦ g ⟨b + i.1, Finset.mem_Iic.mpr (by have hi := Finset.mem_Iic.mp i.2; omega)⟩

private def sliceGlue {α : Type*} (m : ℕ) (p : ((i : Finset.Iic m) → α) × α) :
    (i : Finset.Iic (m + 1)) → α :=
  fun i ↦ if hi : i.1 ≤ m then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2

private lemma measurable_shiftNat {α : Type*} [MeasurableSpace α] (b : ℕ) :
    Measurable fun y : ℕ → α ↦ fun n ↦ y (b + n) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (b + n)

private lemma trajMeasure_dirac_map_zero {α : Type*} [MeasurableSpace α]
    (K : Kernel α α) [IsMarkovKernel K] (x : α) :
    (Kernel.trajMeasure (X := fun _ ↦ α) (Measure.dirac x) (trajStepKernel K)).map
      (fun y : ℕ → α ↦ y 0) = Measure.dirac x := by
  rw [Kernel.trajMeasure, Measure.map_dirac'
      (f := (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α).symm)
      (MeasurableEquiv.piUnique _).symm.measurable x, Measure.dirac_bind (Kernel.measurable _),
    show (fun y : ℕ → α ↦ y 0) = (fun g : (i : Finset.Iic 0) → α ↦
      g ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ frestrictLe (π := fun _ : ℕ ↦ α) 0 from rfl,
    ← Measure.map_map (measurable_pi_apply (X := fun _ : Finset.Iic 0 ↦ α)
      ⟨0, Finset.mem_Iic.mpr le_rfl⟩) (measurable_frestrictLe (X := fun _ : ℕ ↦ α) 0),
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.map_dirac' (measurable_pi_apply _) _]; rfl

private lemma frestrictLe_map_traj_shift {α : Type*} [MeasurableSpace α]
    (K : Kernel α α) [IsMarkovKernel K] (b : ℕ) (x₀ : (i : Finset.Iic b) → α) (m : ℕ) :
    ((Kernel.traj (X := fun _ ↦ α) (trajStepKernel K) b x₀).map (fun y n ↦ y (b + n))).map
      (frestrictLe (π := fun _ ↦ α) m) = (Kernel.trajMeasure (X := fun _ ↦ α)
        (Measure.dirac (x₀ ⟨b, Finset.mem_Iic.mpr le_rfl⟩)) (trajStepKernel K)).map
        (frestrictLe (π := fun _ ↦ α) m) := by
  let P := Kernel.traj (X := fun _ ↦ α) (trajStepKernel K) b x₀
  let Q := Kernel.trajMeasure (X := fun _ ↦ α)
    (Measure.dirac (x₀ ⟨b, Finset.mem_Iic.mpr le_rfl⟩)) (trajStepKernel K)
  induction m with
  | zero =>
    have hpb : P.map (fun y : ℕ → α ↦ y b) = Measure.dirac (x₀ ⟨b, Finset.mem_Iic.mpr le_rfl⟩) := by
      rw [show (fun y : ℕ → α ↦ y b) = (fun g : (i : Finset.Iic b) → α ↦
            g ⟨b, Finset.mem_Iic.mpr le_rfl⟩) ∘ frestrictLe (π := fun _ : ℕ ↦ α) b from rfl,
        ← Measure.map_map (measurable_pi_apply (X := fun _ : Finset.Iic b ↦ α)
          ⟨b, Finset.mem_Iic.mpr le_rfl⟩) (measurable_frestrictLe (X := fun _ : ℕ ↦ α) b)]
      dsimp [P]; rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
        Measure.map_dirac' (measurable_pi_apply _) x₀]
    have hpush : (P.map (fun y n ↦ y (b + n))).map (frestrictLe (π := fun _ ↦ α) 0) =
        (P.map (fun y : ℕ → α ↦ y b)).map
          (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α).symm := by
      rw [Measure.map_map (measurable_frestrictLe 0) (measurable_shiftNat b),
        Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable (measurable_pi_apply b)]
      congr 1; ext y i; rw [Subsingleton.elim i ⟨0, Finset.mem_Iic.mpr le_rfl⟩]; rfl
    have hq0 : Q.map (frestrictLe (π := fun _ ↦ α) 0) =
        (Measure.dirac (x₀ ⟨b, Finset.mem_Iic.mpr le_rfl⟩)).map
          (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α).symm := by
      rw [← trajMeasure_dirac_map_zero K (x₀ ⟨b, Finset.mem_Iic.mpr le_rfl⟩),
        Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable (measurable_pi_apply 0)]
      congr 1; ext y i; rw [Subsingleton.elim i ⟨0, Finset.mem_Iic.mpr le_rfl⟩]; rfl
    rw [hpush, hpb, hq0]
  | succ m ih =>
    have hφ : Measurable (shiftSlice (α := α) b m) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    let ψ : ((i : Finset.Iic (b + m)) → α) × α → ((i : Finset.Iic m) → α) × α :=
      fun p ↦ (shiftSlice b m p.1, p.2)
    have hψ : Measurable ψ := (hφ.comp measurable_fst).prodMk measurable_snd
    have hglue_m : Measurable (sliceGlue (α := α) m) := measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i.1 ≤ m
      · simp only [sliceGlue, hi, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
      · simp only [sliceGlue, hi, ↓reduceDIte]; exact measurable_snd
    have hpref : (Kernel.partialTraj (X := fun _ ↦ α) (trajStepKernel K) b (b + m) x₀).map
        (shiftSlice b m) = Q.map (frestrictLe (π := fun _ ↦ α) m) := by
      rw [← Kernel.traj_map_frestrictLe_apply (X := fun _ ↦ α) (κ := trajStepKernel K) (a := b)
        (b := b + m) (x := x₀), Measure.map_map hφ (measurable_frestrictLe (b + m)), ← ih,
        Measure.map_map (measurable_frestrictLe m) (measurable_shiftNat b)]; rfl
    have hpair : (P.map (fun y n ↦ y (b + n))).map (fun z ↦ (frestrictLe m z, z (m + 1))) =
        Q.map (fun z ↦ (frestrictLe m z, z (m + 1))) := by
      have hpush : (P.map (fun y n ↦ y (b + n))).map (fun z ↦ (frestrictLe m z, z (m + 1))) =
          (P.map (fun y ↦ (frestrictLe (b + m) y, y (b + m + 1)))).map ψ := by
        rw [Measure.map_map ((measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1)))
          (measurable_shiftNat b), Measure.map_map hψ ((measurable_frestrictLe (b + m)).prodMk
          (measurable_pi_apply (b + m + 1)))]; rfl
      rw [hpush, ← Kernel.partialTraj_compProd_eq_map_traj (Nat.le_add_right b m),
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]; ext s hs
      have hrhs : ∫⁻ a₂, trajStepKernel K m a₂ (Prod.mk a₂ ⁻¹' s) ∂(Q.map (frestrictLe m)) =
          ∫⁻ a₁ : (i : Finset.Iic (b + m)) → α, trajStepKernel K m (shiftSlice b m a₁)
            (Prod.mk (shiftSlice b m a₁) ⁻¹' s)
            ∂(Kernel.partialTraj (X := fun _ ↦ α) (trajStepKernel K) b (b + m) x₀) := by
        rw [← hpref]; exact lintegral_map (f := fun a₂ : (i : Finset.Iic m) → α ↦
          trajStepKernel K m a₂ (Prod.mk a₂ ⁻¹' s)) (Kernel.measurable_kernel_prodMk_left hs) hφ
      rw [Measure.map_apply hψ hs, Measure.compProd_apply (hψ hs), Measure.compProd_apply hs, hrhs]
      refine lintegral_congr fun g : (i : Finset.Iic (b + m)) → α ↦ ?_
      rw [Kernel.comap_apply, Kernel.comap_apply]; congr 2
    have hglue : ∀ μ₀ : Measure (ℕ → α), (μ₀.map (frestrictLe (π := fun _ : ℕ ↦ α) (m + 1))) =
        (μ₀.map (fun z ↦ (frestrictLe m z, z (m + 1)))).map (sliceGlue m) := fun μ₀ ↦ by
      rw [Measure.map_map hglue_m ((measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1)))]
      congr 1; ext z i; by_cases hi : i.1 ≤ m
      · simp [sliceGlue, hi]
      · simp [sliceGlue, show i.1 = m + 1 by have hi' := Finset.mem_Iic.mp i.2; omega]
    rw [hglue, hglue, hpair]

private lemma map_traj_shift_eq_trajMeasure {α : Type*} [MeasurableSpace α]
    (K : Kernel α α) [IsMarkovKernel K] (b : ℕ) (x₀ : (i : Finset.Iic b) → α) :
    (Kernel.traj (X := fun _ ↦ α) (trajStepKernel K) b x₀).map (fun y n ↦ y (b + n)) =
      Kernel.trajMeasure (X := fun _ ↦ α)
        (Measure.dirac (x₀ ⟨b, Finset.mem_Iic.mpr le_rfl⟩)) (trajStepKernel K) := by
  have hprob : IsProbabilityMeasure
      ((Kernel.traj (X := fun _ ↦ α) (trajStepKernel K) b x₀).map (fun y n ↦ y (b + n))) :=
    ⟨by rw [Measure.map_apply (measurable_shiftNat b) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  ext s hs; let S : Set (Set (ℕ → α)) :=
    {C | ∃ (m : ℕ) (B : Set ((i : Finset.Iic m) → α)), MeasurableSet B ∧ C = frestrictLe m ⁻¹' B}
  have hpi : IsPiSystem S := by
    rintro _ ⟨m₁, B₁, hB₁, rfl⟩ _ ⟨m₂, B₂, hB₂, rfl⟩ _
    refine ⟨max m₁ m₂, (frestrictLe₂ (π := fun _ : ℕ ↦ α) (le_max_left m₁ m₂) ⁻¹' B₁) ∩
        (frestrictLe₂ (π := fun _ : ℕ ↦ α) (le_max_right m₁ m₂) ⁻¹' B₂),
      (measurable_frestrictLe₂ (le_max_left m₁ m₂) hB₁).inter
        (measurable_frestrictLe₂ (le_max_right m₁ m₂) hB₂), ?_⟩
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_preimage]
    rw [← Function.comp_apply (f := frestrictLe₂ _), frestrictLe₂_comp_frestrictLe,
      ← Function.comp_apply (f := frestrictLe₂ _), frestrictLe₂_comp_frestrictLe]
  have hgen : (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom S := by
    refine le_antisymm (iSup_le fun m ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.comap_eq_generateFrom]; refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨V, hV, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom
        ⟨m, (fun g : (i : Finset.Iic m) → α ↦ g ⟨m, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' V,
          measurable_pi_apply _ hV, rfl⟩
    · rintro _ ⟨m, B, hB, rfl⟩; exact measurable_frestrictLe m hB
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic C hC => rcases hC with ⟨m, B, hB, rfl⟩; rw [← Measure.map_apply (measurable_frestrictLe m)
      hB, ← Measure.map_apply (measurable_frestrictLe m) hB, frestrictLe_map_traj_shift K b x₀ m]
  | compl C hCm ih => rw [measure_compl hCm (measure_ne_top _ _),
      measure_compl hCm (measure_ne_top _ _), measure_univ, measure_univ, ih]
  | iUnion f hfd hfm ih => simp only [measure_iUnion hfd hfm, ih]

private lemma envChainLaw_eq_traj_zero {d : ℕ}
    {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E) (ω : EnvSpace d) :
    envChainLaw E hE ω =
      (Kernel.traj (X := fun _ ↦ EnvSpace d) (trajStepKernel (envViewKernel E hE)) 0)
        ((MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ EnvSpace d).symm ω) := by
  change Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) (Measure.dirac ω)
    (trajStepKernel (envViewKernel E hE)) = _
  rw [Kernel.trajMeasure, Measure.map_dirac'
      (f := (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ EnvSpace d).symm)
      (MeasurableEquiv.piUnique _).symm.measurable ω, Measure.dirac_bind (Kernel.measurable _)]

private lemma iSup_piLE_nat_eq_pi {α : Type*} [MeasurableSpace α] :
    (⨆ n : ℕ, Filtration.piLE (X := fun _ : ℕ ↦ α) n) =
      (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine le_antisymm (iSup_le fun n ↦ (Filtration.piLE (X := fun _ : ℕ ↦ α)).le n)
    (iSup_le fun n ↦ ?_)
  have hev : (fun x : ℕ → α ↦ x n) =
      (fun g : Set.Iic n → α ↦ g ⟨n, Set.mem_Iic.mpr le_rfl⟩) ∘ restrictLe n := rfl
  rw [hev, ← MeasurableSpace.comap_comp]
  exact le_iSup_of_le n (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le)

private lemma condExp_indicator_envChainLaw {d : ℕ}
    {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E) (ω : EnvSpace d)
    {A : Set (ℕ → EnvSpace d)} (hA_meas : MeasurableSet A) (hA_inv : trajShift ⁻¹' A = A) (b : ℕ) :
    (envChainLaw E hE ω)[A.indicator (fun _ ↦ (1 : ℝ)) |
      Filtration.piLE (X := fun _ : ℕ ↦ EnvSpace d) b] =ᵐ[envChainLaw E hE ω]
      fun η ↦ (envChainLaw E hE (η b)).real A := by
  rw [envChainLaw_eq_traj_zero hE ω]
  filter_upwards [Kernel.condExp_traj (Nat.zero_le b)
    ((integrable_const (1 : ℝ)).indicator hA_meas)] with η hη
  rw [hη]; have hcomp : A.indicator (fun _ ↦ (1 : ℝ)) =
      (A.indicator (fun _ ↦ (1 : ℝ))) ∘ fun y : ℕ → EnvSpace d ↦ fun n ↦ y (b + n) := by
    ext y; have hmem : (fun n ↦ y (b + n)) ∈ A ↔ y ∈ A := by
      have h1 : (fun n ↦ y (b + n)) = trajShift^[b] y :=
        funext fun n ↦ (trajShift_iterate_apply b n y).symm
      rw [h1, ← Set.mem_preimage, preimage_trajShift_iterate hA_inv b]
    by_cases hy : y ∈ A
    · simp [hy, hmem.mpr hy]
    · have hy' : (fun n ↦ y (b + n)) ∉ A := fun h ↦ hy (hmem.mp h); simp [hy, hy']
  conv_lhs => { rw [hcomp] }
  change ∫ y : ℕ → EnvSpace d,
    (A.indicator (fun _ ↦ (1 : ℝ))) ((fun z : ℕ → EnvSpace d ↦ fun n ↦ z (b + n)) y) ∂_ = _
  rw [← integral_map (f := A.indicator (fun _ ↦ (1 : ℝ))) (measurable_shiftNat b).aemeasurable
    ((integrable_const (1 : ℝ)).indicator hA_meas).aestronglyMeasurable,
    map_traj_shift_eq_trajMeasure (envViewKernel E hE) b (frestrictLe b η),
    integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one]; rfl

private lemma envChainLawOfMeasure_snd_map_eval_zero {d : ℕ} (ν : Measure (EnvSpace d))
    [IsProbabilityMeasure ν] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    ((envChainLawOfMeasure ν E hE).map Prod.snd).map (fun η : ℕ → EnvSpace d ↦ η 0) = ν := by
  ext t ht; rw [Measure.map_apply (measurable_pi_apply 0) ht,
    Measure.map_apply measurable_snd (measurable_pi_apply 0 ht)]
  change (ν ⊗ₘ envChainKernel E hE) (Prod.snd ⁻¹' ((fun η : ℕ → EnvSpace d ↦ η 0) ⁻¹' t)) = ν t
  rw [Measure.compProd_apply (measurable_snd (measurable_pi_apply 0 ht))]
  have h0 : ∀ ω : EnvSpace d, (envChainKernel E hE ω)
      (Prod.mk ω ⁻¹' (Prod.snd ⁻¹' ((fun η : ℕ → EnvSpace d ↦ η 0) ⁻¹' t))) =
      t.indicator 1 ω := fun ω ↦ by
    rw [envChainKernel_apply]
    change (Kernel.trajMeasure (Measure.dirac ω) (trajStepKernel (envViewKernel E hE)))
      ((fun η : ℕ → EnvSpace d ↦ η 0) ⁻¹' t) = t.indicator 1 ω
    rw [← Measure.map_apply (measurable_pi_apply 0) ht,
      trajMeasure_dirac_map_zero (envViewKernel E hE) ω, Measure.dirac_apply' _ ht]
  simp_rw [h0]; exact lintegral_indicator_one ht

/-- **Bolthausen–Sznitman environment-chain ergodicity theorem** (Kozlov 1985; Bolthausen &
Sznitman 2002, Lemma 1.2): if $\mu$ is an $E$-elliptic shift-ergodic probability measure on
$\Omega_d$ and $\lambda \ll \mu$ satisfies $R_E \circ \lambda = \lambda$, then the trajectory
shift $\theta(\eta)_n = \eta_{n+1}$ is measure-preserving and ergodic under the environment-chain
trajectory law $(\mathbb{Q}_{E,\lambda}) \circ \mathrm{snd}^{-1}$. -/
theorem ergodic_shift_envChainLawOfMeasure {d : ℕ} {μ lam : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure lam] (hμ : IsShiftErgodic μ)
    {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    (hell : IsEllipticEnvOn μ E) (hinv : envViewKernel E hE ∘ₘ lam = lam) (hac : lam ≪ μ) :
    Ergodic trajShift ((envChainLawOfMeasure lam E hE).map Prod.snd) := by
  generalize hPlam_def : (envChainLawOfMeasure lam E hE).map Prod.snd = P_lam
  have hP_prob : IsProbabilityMeasure P_lam := ⟨by rw [← hPlam_def,
    Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp : MeasurePreserving trajShift P_lam P_lam := ⟨measurable_trajShift,
    hPlam_def ▸ (isStationary_envChainLawOfMeasure_iff lam E hE).mpr hinv⟩
  refine Ergodic.of_preimage_eq hmp fun A hA_meas hA_inv ↦ ?_
  let h : EnvSpace d → ℝ := fun ω ↦ (envChainLaw E hE ω).real A
  have hh_meas : Measurable h := by
    simpa only [h, Measure.real, envChainKernel_apply] using
      (Kernel.measurable_coe (envChainKernel E hE) hA_meas).ennreal_toReal
  have hh_nonneg : ∀ ω, 0 ≤ h ω := fun _ ↦ ENNReal.toReal_nonneg
  have hh_le_one : ∀ ω, h ω ≤ 1 := fun _ ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)
  have hPlam_eq : P_lam = envChainKernel E hE ∘ₘ lam := by
    ext s hs; rw [← hPlam_def, Measure.map_apply measurable_snd hs]
    change (lam ⊗ₘ envChainKernel E hE) (Prod.snd ⁻¹' s) = _
    rw [Measure.compProd_apply (measurable_snd hs),
      Measure.bind_apply hs (Kernel.measurable _).aemeasurable]; rfl
  have hconv_Plam : ∀ᵐ η ∂P_lam,
      Tendsto (fun b : ℕ ↦ h (η b)) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) η)) := by
    have hset_eq : {η : ℕ → EnvSpace d |
        Tendsto (fun b : ℕ ↦ h (η b)) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) η))} =
        {η : ℕ → EnvSpace d | Tendsto (fun b : ℕ ↦
          ‖h (η b) - A.indicator (fun _ ↦ (1 : ℝ)) η‖) atTop (𝓝 0)} :=
      Set.ext fun _ ↦ tendsto_iff_norm_sub_tendsto_zero
    rw [hPlam_eq]; refine Measure.ae_comp_of_ae_ae (hset_eq ▸ measurableSet_tendsto (𝓝 0) fun b ↦
      ((hh_meas.comp (measurable_pi_apply b)).sub (measurable_one.indicator hA_meas)).norm)
      (ae_of_all _ fun ω ↦ ?_)
    rw [envChainKernel_apply]; let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ EnvSpace d)
    have htop : (envChainLaw E hE ω)[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ b, ℱ b] =
        A.indicator (fun _ ↦ (1 : ℝ)) := by
      rw [iSup_piLE_nat_eq_pi]; exact condExp_of_stronglyMeasurable le_rfl
        (stronglyMeasurable_one.indicator hA_meas) ((integrable_const (1 : ℝ)).indicator hA_meas)
    filter_upwards [MeasureTheory.tendsto_ae_condExp (μ := envChainLaw E hE ω) (ℱ := ℱ)
      (A.indicator (fun _ ↦ (1 : ℝ))),
      ae_all_iff.mpr fun b ↦ condExp_indicator_envChainLaw hE ω hA_meas hA_inv b] with η hlim hb
    rw [htop] at hlim; exact hlim.congr fun b ↦ hb b
  have hbnd2 : ∀ (b : ℕ) (η : ℕ → EnvSpace d),
      ‖|h (η b) - A.indicator (fun _ ↦ (1 : ℝ)) η|‖ ≤ 2 := fun b η ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1 : |h (η b)| ≤ 1 := (abs_of_nonneg (hh_nonneg _)).trans_le (hh_le_one _)
    have h2 : |A.indicator (fun _ ↦ (1 : ℝ)) η| ≤ 1 := by by_cases hηA : η ∈ A <;> simp [hηA]
    have htri := abs_sub_le (h (η b)) 0 (A.indicator (fun _ ↦ (1 : ℝ)) η)
    rw [sub_zero, zero_sub, abs_neg] at htri; linarith
  have hd_meas : ∀ b : ℕ,
      Measurable fun η : ℕ → EnvSpace d ↦ |h (η b) - A.indicator (fun _ ↦ (1 : ℝ)) η| :=
    fun b ↦ ((hh_meas.comp (measurable_pi_apply b)).sub (measurable_one.indicator hA_meas)).norm
  have hdct : Tendsto
      (fun b : ℕ ↦ ∫ η, |h (η b) - A.indicator (fun _ ↦ (1 : ℝ)) η| ∂P_lam) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂P_lam by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun b ↦ (hd_meas b).aestronglyMeasurable) (integrable_const 2)
      (fun b ↦ ae_of_all _ (hbnd2 b)) ?_
    filter_upwards [hconv_Plam] with η hη
    simpa only [sub_self, abs_zero] using
      (hη.sub (tendsto_const_nhds (x := A.indicator (fun _ ↦ (1 : ℝ)) η))).abs
  have hconst_int : ∀ b : ℕ, ∫ η, |h (η b) - A.indicator (fun _ ↦ (1 : ℝ)) η| ∂P_lam =
      ∫ η, |h (η 0) - A.indicator (fun _ ↦ (1 : ℝ)) η| ∂P_lam := fun b ↦ by
    induction b with
    | zero => rfl
    | succ b ih =>
      have hrew : (fun η : ℕ → EnvSpace d ↦ |h (η (b + 1)) - A.indicator (fun _ ↦ (1 : ℝ)) η|) =
          fun η ↦ |h ((trajShift η) b) - A.indicator (fun _ ↦ (1 : ℝ)) (trajShift η)| := by
        ext η; simp only [trajShift_apply]; by_cases hηA : η ∈ A
        · have h1 : trajShift η ∈ A := by rwa [← Set.mem_preimage, hA_inv]
          simp [hηA, h1]
        · have h1 : trajShift η ∉ A := fun h1 ↦ hηA (by rwa [← Set.mem_preimage, hA_inv] at h1)
          simp [hηA, h1]
      rw [hrew, ← integral_map measurable_trajShift.aemeasurable (hd_meas b).aestronglyMeasurable,
        hmp.map_eq, ih]
  have hint_zero : ∫ η, |h (η 0) - A.indicator (fun _ ↦ (1 : ℝ)) η| ∂P_lam = 0 :=
    (tendsto_nhds_unique (hdct.congr fun b ↦ hconst_int b)
      (tendsto_const_nhds (x := ∫ η, |h (η 0) - A.indicator (fun _ ↦ (1 : ℝ)) η| ∂P_lam))).symm
  have hae_eq0 : ∀ᵐ η ∂P_lam, h (η 0) = A.indicator (fun _ ↦ (1 : ℝ)) η := by
    have hae_abs := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (Integrable.of_bound (hd_meas 0).aestronglyMeasurable 2 (ae_of_all _ (hbnd2 0)))).mp hint_zero
    filter_upwards [hae_abs] with η hη; exact sub_eq_zero.mp (abs_eq_zero.mp hη)
  have hae_01 : ∀ᵐ ω ∂lam, h ω = 0 ∨ h ω = 1 := by
    have hset01 : MeasurableSet {ω : EnvSpace d | h ω = 0 ∨ h ω = 1} :=
      (measurableSet_eq_fun hh_meas measurable_const).union
        (measurableSet_eq_fun hh_meas measurable_const)
    rw [← envChainLawOfMeasure_snd_map_eval_zero lam E hE, hPlam_def,
      ae_map_iff (p := fun ω : EnvSpace d ↦ h ω = 0 ∨ h ω = 1)
        (measurable_pi_apply (X := fun _ : ℕ ↦ EnvSpace d) 0).aemeasurable hset01]
    filter_upwards [hae_eq0] with η hη; by_cases hηA : η ∈ A <;> simp [hη, hηA]
  have hmac := mutuallyAbsolutelyContinuous_of_envViewKernel_invariant hμ hE hell hinv hac
  let B : Set (EnvSpace d) := {ω | h ω = 1}
  have hB_meas : MeasurableSet B := measurableSet_eq_fun hh_meas measurable_const
  have hstepB : ∀ k : Fin (2 * d + 1), k ≠ 0 →
      μ (symmDiff (envShift (stepVec d k) ⁻¹' B) B) = 0 := fun k hk0 ↦ by
    refine symmDiff_null_of_preimage_sdiff_null hμ.1 hB_meas (stepVec d k) ?_
    have hae_shift01 : ∀ᵐ ω ∂μ, ∀ j : Fin (2 * d + 1),
        h (envShift (stepVec d j) ω) = 0 ∨ h (envShift (stepVec d j) ω) = 1 := by
      rw [ae_all_iff]; intro j
      have hac_j : μ.map (envShift (stepVec d j)) ≪ lam := by rw [hμ.1 (stepVec d j)]; exact hmac.2
      exact ae_map_iff (measurable_envShift (stepVec d j)).aemeasurable
        ((measurableSet_eq_fun hh_meas measurable_const).union
          (measurableSet_eq_fun hh_meas measurable_const)) |>.mp (hac_j.ae_le hae_01)
    rw [show envShift (stepVec d k) ⁻¹' B \ B =
      {ω | ¬ (ω ∈ envShift (stepVec d k) ⁻¹' B → ω ∈ B)} by ext ω; simp [Set.mem_sdiff]]
    refine ae_iff.mp ?_
    filter_upwards [hmac.2.ae_le hae_01, hae_shift01, hell] with ω hω0 _ hellω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B] at hω0 ⊢
    intro hshiftB; by_contra hnotB; have hhω : h ω = 0 := hω0.resolve_right hnotB
    have hharm : h ω = ∑ j : Fin (2 * d + 1), (E (ω 0)).1 j * h (envShift (stepVec d j) ω) := by
      let P := envChainLaw E hE ω; have hint1 : ∫ η, (P[A.indicator (fun _ ↦ (1 : ℝ)) |
          Filtration.piLE (X := fun _ ↦ EnvSpace d) 1]) η ∂P =
          ∫ η, A.indicator (fun _ ↦ (1 : ℝ)) η ∂P := integral_condExp (Filtration.le _ 1)
      have hmap1 : P.map (fun η : ℕ → EnvSpace d ↦ η 1) = envViewKernel E hE ω := by
        dsimp [P]; rw [envChainLaw_eq_traj_zero hE ω, ← Kernel.map_apply _ (measurable_pi_apply 1),
          Kernel.map_traj_succ_self (a := 0), Kernel.comap_apply]; rfl
      have hmap_h : ∫ z, h z ∂(P.map fun η : ℕ → EnvSpace d ↦ η 1) = ∫ η, h (η 1) ∂P :=
        integral_map (measurable_pi_apply 1).aemeasurable hh_meas.aestronglyMeasurable
      rw [show h ω = ∫ η, A.indicator (fun _ ↦ (1 : ℝ)) η ∂P by
            rw [integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one],
        ← hint1, integral_congr_ae (condExp_indicator_envChainLaw hE ω hA_meas hA_inv 1),
        show ∫ η, (envChainLaw E hE (η 1)).real A ∂P = ∫ η, h (η 1) ∂P from rfl,
        ← hmap_h, hmap1, envViewKernel_apply]
      exact integral_finset_sum_dirac (fun j ↦ (E (ω 0)).1 j) (fun j ↦ (E (ω 0)).nonneg j)
        (fun j ↦ envShift (stepVec d j) ω) hh_meas fun ω' ↦ ⟨hh_nonneg ω', hh_le_one ω'⟩
    rw [hhω] at hharm; have hk_zero : (E (ω 0)).1 k * h (envShift (stepVec d k) ω) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun j : Fin (2 * d + 1) ↦
          (E (ω 0)).1 j * h (envShift (stepVec d j) ω))
        (fun j _ ↦ mul_nonneg ((E (ω 0)).nonneg j) (hh_nonneg _))
        (Finset.mem_univ k)).trans_eq hharm.symm) (mul_nonneg ((E (ω 0)).nonneg k) (hh_nonneg _))
    rw [hshiftB, mul_one] at hk_zero; exact (hellω 0 k hk0).ne' hk_zero
  have hlamB : lam B = 0 ∨ lam B = 1 := by
    rcases measure_eq_zero_or_one_of_stepVec_symmDiff_null hμ hB_meas hstepB with h0 | h1
    · exact Or.inl (hmac.1 h0)
    · refine Or.inr ?_
      have hcomp := measure_compl hB_meas (measure_ne_top lam B); rw [measure_univ, hmac.1 (by
        rw [measure_compl hB_meas (measure_ne_top μ B), measure_univ, h1, tsub_self])] at hcomp
      exact (prob_le_one (μ := lam) (s := B)).antisymm (tsub_eq_zero_iff_le.mp hcomp.symm)
  have hPA_eq : P_lam A = lam B := by
    have hker_ofReal : ∀ ω, (envChainKernel E hE ω) A = ENNReal.ofReal (h ω) := fun ω ↦ by
      rw [envChainKernel_apply]; exact (ENNReal.ofReal_toReal (measure_ne_top _ A)).symm
    have hreal : P_lam.real A = lam.real B := by
      rw [show P_lam.real A = ∫ ω, h ω ∂lam by
            rw [Measure.real, hPlam_eq,
              Measure.bind_apply hA_meas (Kernel.measurable _).aemeasurable]
            simp_rw [hker_ofReal]
            rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh_nonneg)
              hh_meas.aestronglyMeasurable],
        ← integral_indicator_one hB_meas]
      refine integral_congr_ae (hae_01.mono fun ω hω ↦ ?_)
      rcases hω with h | h <;> simp [B, h]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P_lam A) (measure_ne_top lam B)).mp hreal
  rw [eventuallyEmptyOrUniv_iff']; rcases hlamB with hB0 | hB1
  · exact Or.inl (ae_iff.mpr (by simpa [hPA_eq] using hB0))
  · refine Or.inr (Filter.eventuallyEqSet_univ.mpr (ae_iff.mpr ?_))
    rw [show {a | ¬ A.Mem a} = Aᶜ from rfl, measure_compl hA_meas (measure_ne_top P_lam A),
      measure_univ, hPA_eq, hB1, tsub_self]

/-- **Ergodicity of the local environment sequence** (Kozlov 1985; Bolthausen & Sznitman 2002):
under the hypotheses of `ergodic_shift_envChainLawOfMeasure`, $(\omega_n(0))_{n \in \mathbb{N}}$ is
strictly stationary and shift-ergodic on $\Delta_d^{\mathbb{N}}$. -/
theorem ergodic_shift_localProcess {d : ℕ} {μ lam : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure lam] (hμ : IsShiftErgodic μ)
    {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    (hell : IsEllipticEnvOn μ E) (hinv : envViewKernel E hE ∘ₘ lam = lam) (hac : lam ≪ μ) :
    Ergodic trajShift (((envChainLawOfMeasure lam E hE).map Prod.snd).map (localProjTraj d)) :=
  (⟨measurable_localProjTraj d, rfl⟩ : MeasurePreserving (localProjTraj d)
    ((envChainLawOfMeasure lam E hE).map Prod.snd) _).ergodic_of_ergodic_semiconj
    (ergodic_shift_envChainLawOfMeasure hμ hE hell hinv hac) measurable_trajShift fun _ ↦ rfl

/-- **Uniqueness of absolutely continuous invariant environment laws** (Kozlov 1985; Bolthausen &
Sznitman 2002): if $\mu$ is an $E$-elliptic shift-ergodic probability measure on $\Omega_d$, then
there is at most one $R_E$-invariant probability measure $\lambda \ll \mu$. -/
theorem eq_of_envViewKernel_invariant_of_absolutelyContinuous {d : ℕ}
    {μ lam₁ lam₂ : Measure (EnvSpace d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure lam₁] [IsProbabilityMeasure lam₂]
    (hμ : IsShiftErgodic μ) {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    (hell : IsEllipticEnvOn μ E) (hinv₁ : envViewKernel E hE ∘ₘ lam₁ = lam₁)
    (hinv₂ : envViewKernel E hE ∘ₘ lam₂ = lam₂) (hac₁ : lam₁ ≪ μ) (hac₂ : lam₂ ≪ μ) :
    lam₁ = lam₂ := by
  let lam : Measure (EnvSpace d) := (1 / 2 : ℝ≥0∞) • lam₁ + (1 / 2 : ℝ≥0∞) • lam₂
  have hlam_prob : IsProbabilityMeasure lam := ⟨by
    simp only [lam, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]; exact ENNReal.add_halves 1⟩
  have hlam_inv : envViewKernel E hE ∘ₘ lam = lam := by
    ext s hs; simp only [lam, Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lintegral_add_measure, lintegral_smul_measure]
    rw [← Measure.bind_apply hs (Kernel.measurable _).aemeasurable, hinv₁,
      ← Measure.bind_apply hs (Kernel.measurable _).aemeasurable, hinv₂]
  have herg := ergodic_shift_envChainLawOfMeasure hμ hE hell hlam_inv
    ((hac₁.smul_left _).add_left (hac₂.smul_left _))
  let P₁ := (envChainLawOfMeasure lam₁ E hE).map Prod.snd
  let P := (envChainLawOfMeasure lam E hE).map Prod.snd
  have : IsProbabilityMeasure P₁ := ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure P := ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  have : P₁.HaveLebesgueDecomposition P := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hP₁_le : P₁ ≤ (2 : ℝ≥0∞) • P := by
    have hlam₁_le : lam₁ ≤ (2 : ℝ≥0∞) • lam := Measure.le_iff.2 fun s _ ↦ by
      simp only [lam, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc lam₁ s = (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * lam₁ s) := by
            rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
        _ ≤ (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * lam₁ s + (1 / 2 : ℝ≥0∞) * lam₂ s) :=
            mul_le_mul_right le_self_add _
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply measurable_snd hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_snd hs]
    change (lam₁ ⊗ₘ envChainKernel E hE) (Prod.snd ⁻¹' s) ≤
      (2 : ℝ≥0∞) * (lam ⊗ₘ envChainKernel E hE) (Prod.snd ⁻¹' s)
    rw [Measure.compProd_apply (measurable_snd hs), Measure.compProd_apply (measurable_snd hs)]
    exact (lintegral_mono' hlam₁_le le_rfl).trans_eq (lintegral_smul_measure _ _)
  have hP₁_ac_P : P₁ ≪ P := Measure.absolutelyContinuous_of_le_smul hP₁_le
  have hP₁_stat : P₁.map trajShift = P₁ :=
    (isStationary_envChainLawOfMeasure_iff lam₁ E hE).mpr hinv₁
  let g : (ℕ → EnvSpace d) → ℝ≥0∞ := P₁.rnDeriv P
  let φ : (ℕ → EnvSpace d) → ℝ := fun η ↦ (g η).toReal
  have hφ_meas : Measurable φ := (Measure.measurable_rnDeriv P₁ P).ennreal_toReal
  have hφ_bnd : ∀ᵐ η ∂P, ‖φ η‖ ≤ 2 := by
    filter_upwards [rnDeriv_le_of_le_smul hP₁_le] with η hη
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hη)
  have hφ_int : Integrable φ P := Integrable.of_bound hφ_meas.aestronglyMeasurable 2 hφ_bnd
  have hφs_bnd : ∀ᵐ η ∂P, ‖φ (trajShift η)‖ ≤ 2 := (ae_map_iff measurable_trajShift.aemeasurable
    (measurableSet_le hφ_meas.norm measurable_const)).mp
    (by rw [herg.toMeasurePreserving.map_eq]; exact hφ_bnd)
  have hφ_shift_int : Integrable (fun η ↦ φ (trajShift η)) P :=
    Integrable.of_bound (hφ_meas.comp measurable_trajShift).aestronglyMeasurable 2 hφs_bnd
  have hset_φ : ∀ {B : Set (ℕ → EnvSpace d)}, MeasurableSet B →
      ∫ η in B, φ η ∂P = P₁.real B := fun {B} hB ↦ by
    have hint_ind : ENNReal.ofReal (∫ η, B.indicator φ η ∂P) = ∫⁻ η, B.indicator g η ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal (hφ_int.indicator hB)
        (ae_of_all _ fun η ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) η)]
      refine lintegral_congr_ae ((Measure.rnDeriv_ne_top P₁ P).mono fun η h ↦ ?_)
      by_cases hη : η ∈ B
      · simp only [Set.indicator_of_mem hη]; dsimp only [φ]; exact ENNReal.ofReal_toReal h
      · simp [hη]
    rw [Measure.real, ← Measure.withDensity_rnDeriv_eq P₁ P hP₁_ac_P, withDensity_apply _ hB,
      ← integral_indicator hB, ← lintegral_indicator hB, ← hint_ind,
      ENNReal.toReal_ofReal (integral_nonneg fun η ↦
        Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) η)]
  have hm₀ : MeasurableSpace.comap trajShift
      (inferInstance : MeasurableSpace (ℕ → EnvSpace d)) ≤
      (inferInstance : MeasurableSpace (ℕ → EnvSpace d)) := measurable_trajShift.comap_le
  have hφ_shift_meas : StronglyMeasurable[MeasurableSpace.comap trajShift inferInstance]
      (fun η ↦ φ (trajShift η)) := hφ_meas.stronglyMeasurable.comp_measurable
    (@comap_measurable _ _ (inferInstance : MeasurableSpace (ℕ → EnvSpace d)) trajShift)
  have hcond_eq : P[φ | MeasurableSpace.comap trajShift inferInstance] =ᵐ[P]
      fun η ↦ φ (trajShift η) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀ hφ_int
      (fun s _ _ ↦ hφ_shift_int.integrableOn) ?_
      (StronglyMeasurable.aestronglyMeasurable
        (m := MeasurableSpace.comap trajShift inferInstance) (μ := P) hφ_shift_meas)).symm
    rintro _ ⟨A, hA, rfl⟩ _
    rw [← setIntegral_map hA hφ_meas.aestronglyMeasurable measurable_trajShift.aemeasurable,
      herg.toMeasurePreserving.map_eq, hset_φ hA, hset_φ (measurable_trajShift hA),
      Measure.real, Measure.real, ← Measure.map_apply measurable_trajShift hA, hP₁_stat]
  have hφ_sq_int : Integrable (fun η ↦ φ η ^ 2) P :=
    Integrable.of_bound (hφ_meas.pow_const 2).aestronglyMeasurable 4 (hφ_bnd.mono fun η h ↦ by
      rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]; nlinarith [norm_nonneg (φ η)])
  have hφs_sq_int : Integrable (fun η ↦ φ (trajShift η) ^ 2) P :=
    Integrable.of_bound ((hφ_meas.comp measurable_trajShift).pow_const 2).aestronglyMeasurable 4
      (hφs_bnd.mono fun η h ↦ by
        rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
        nlinarith [norm_nonneg (φ (trajShift η))])
  have hprod_int : Integrable ((fun η ↦ φ (trajShift η)) * φ) P :=
    Integrable.of_bound ((hφ_meas.comp measurable_trajShift).mul hφ_meas).aestronglyMeasurable 4
      (by filter_upwards [hφs_bnd, hφ_bnd] with η h1 h2
          rw [Pi.mul_apply, norm_mul]; nlinarith [norm_nonneg (φ (trajShift η)), norm_nonneg (φ η)])
  have hmul_int_eq : ∫ η, φ (trajShift η) * φ η ∂P = ∫ η, φ (trajShift η) ^ 2 ∂P := by
    change ∫ η, ((fun η ↦ φ (trajShift η)) * φ) η ∂P = _; rw [← integral_condExp hm₀,
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hφ_shift_meas hprod_int hφ_int)]
    refine integral_congr_ae (hcond_eq.mono fun η hη ↦ ?_); simp [Pi.mul_apply, hη, sq]
  have hexp : (fun η ↦ (φ (trajShift η) - φ η) ^ 2) = fun η ↦
      (φ (trajShift η) ^ 2 + φ η ^ 2) - 2 * (φ (trajShift η) * φ η) := funext fun _ ↦ by ring
  have hsq_zero : ∫ η, (φ (trajShift η) - φ η) ^ 2 ∂P = 0 := by
    rw [hexp, integral_sub (f := fun η ↦ φ (trajShift η) ^ 2 + φ η ^ 2)
      (g := fun η ↦ 2 * (φ (trajShift η) * φ η)) (hφs_sq_int.add hφ_sq_int) (hprod_int.const_mul 2),
      integral_add (f := fun η ↦ φ (trajShift η) ^ 2) (g := fun η ↦ φ η ^ 2) hφs_sq_int hφ_sq_int,
      integral_const_mul, hmul_int_eq,
      ← integral_map measurable_trajShift.aemeasurable (hφ_meas.pow_const 2).aestronglyMeasurable,
      herg.toMeasurePreserving.map_eq]; ring
  have hφ_shift_ae : (fun η ↦ φ (trajShift η)) =ᵐ[P] φ := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hexp ▸ (hφs_sq_int.add hφ_sq_int).sub (hprod_int.const_mul 2))).mp hsq_zero
    filter_upwards [hae] with η hη; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hη)
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hφ_meas.aestronglyMeasurable hφ_shift_ae
  have hc1 : c = 1 := by
    have h1 : ∫ η, φ η ∂P = 1 := by
      have hu := hset_φ MeasurableSet.univ
      rwa [Measure.real, measure_univ, ENNReal.toReal_one, setIntegral_univ] at hu
    rw [integral_congr_ae hc] at h1
    simpa only [Function.const_apply, integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul] using h1
  have hP₁_eq_P : P₁ = P := by
    ext s hs; have hreal : P₁.real s = P.real s := by
      rw [← hset_φ hs, integral_congr_ae (ae_restrict_of_ae (hc.mono fun _ h ↦ h.trans hc1))]
      simp [Measure.real, P]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P₁ s) (measure_ne_top P s)).mp hreal
  have hlam₁_eq_lam : lam₁ = lam := by
    simpa only [P₁, P, envChainLawOfMeasure_snd_map_eval_zero] using
      congrArg (Measure.map fun η : ℕ → EnvSpace d ↦ η 0) hP₁_eq_P
  ext t _; have h := congrArg (fun m : Measure (EnvSpace d) ↦ m t) hlam₁_eq_lam
  simp only [lam, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have hmul := congrArg ((2 : ℝ≥0∞) * ·) h
  rw [mul_add, ← mul_assoc, ← mul_assoc, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul] at hmul
  exact (ENNReal.add_left_inj (measure_ne_top lam₁ t)).mp (by simpa [two_mul] using hmul)

/-! ### 2. Lattice-Ball Exit Time and Stopped Green-Potential Bound for Balanced Walks -/

/-- First hitting time of $\partial D_n = \{y \in \mathbb{Z}^d : \|y\|_1 = n\}$ by $X$. -/
def latticeBallExitTime (d n : ℕ) (X : ℕ → Fin d → ℤ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = m ∧ X k ∈ latticeSphere d n}
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.latticeBallExitTime`. -/
theorem latticeBallExitTime_def (d n : ℕ) (X : ℕ → Fin d → ℤ) : latticeBallExitTime d n X =
    sInf {m : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = m ∧ X k ∈ latticeSphere d n} := by rfl

private lemma latticeBallExitTime_le_coe_iff {d n k : ℕ} {X : ℕ → Fin d → ℤ} :
    latticeBallExitTime d n X ≤ (k : ℕ∞) ↔ ∃ j ≤ k, X j ∈ latticeSphere d n := by
  rw [latticeBallExitTime_def]
  refine ⟨fun h ↦ ?_, fun ⟨j, hjk, hj⟩ ↦ (sInf_le (s := {m : ℕ∞ | ∃ i : ℕ,
    (i : ℕ∞) = m ∧ X i ∈ latticeSphere d n}) ⟨j, rfl, hj⟩).trans (Nat.cast_le.mpr hjk)⟩
  by_contra hnot; push Not at hnot
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ sInf {m : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = m ∧ X j ∈ latticeSphere d n} :=
    le_sInf fun _ ⟨j, hj_eq, hj⟩ ↦ hj_eq ▸
      Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hjk ↦ hnot j hjk hj))
  exact not_lt_of_ge (hle.trans h) (Nat.cast_lt.mpr (Nat.lt_succ_self k))

private lemma coe_lt_latticeBallExitTime_iff {d n k : ℕ} {X : ℕ → Fin d → ℤ} :
    (k : ℕ∞) < latticeBallExitTime d n X ↔ ∀ j ≤ k, X j ∉ latticeSphere d n := by
  rw [← not_le, latticeBallExitTime_le_coe_iff]; push Not; rfl

private lemma mem_latticeSphere_of_latticeBallExitTime_eq {d n k : ℕ} {X : ℕ → Fin d → ℤ}
    (h : latticeBallExitTime d n X = (k : ℕ∞)) : X k ∈ latticeSphere d n := by
  obtain ⟨j, hjk, hj⟩ := latticeBallExitTime_le_coe_iff.mp h.le
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hj
  · have hle := latticeBallExitTime_le_coe_iff.mpr ⟨j, le_rfl, hj⟩; rw [h] at hle
    exact (not_lt_of_ge (Nat.cast_le.mp hle) hlt).elim

private lemma measurableSet_coe_lt_latticeBallExitTime (d n k : ℕ) :
    MeasurableSet {X : ℕ → Fin d → ℤ | (k : ℕ∞) < latticeBallExitTime d n X} := by
  rw [show {X : ℕ → Fin d → ℤ | (k : ℕ∞) < latticeBallExitTime d n X} =
      ⋂ j ∈ Finset.Iic k, {X : ℕ → Fin d → ℤ | X j ∉ latticeSphere d n} by
    ext X; simp [coe_lt_latticeBallExitTime_iff]]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    (measurable_pi_apply j) (Set.to_countable _).measurableSet.compl

/-- Borel measurability of `latticeBallExitTime d n`. -/
theorem measurable_latticeBallExitTime (d n : ℕ) : Measurable (latticeBallExitTime d n) :=
  fun s _ ↦ by
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ ?_
    cases y with
    | top =>
      rw [show latticeBallExitTime d n ⁻¹' {⊤} =
          ⋂ k : ℕ, {X : ℕ → Fin d → ℤ | (k : ℕ∞) < latticeBallExitTime d n X} by
        ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
          Set.mem_ofPred_eq]
        refine ⟨fun h k ↦ h ▸ ENat.natCast_lt_top k, fun h ↦ ?_⟩
        cases hX : latticeBallExitTime d n X with
        | top => rfl
        | coe j => have hj := h j; rw [hX] at hj; exact (lt_irrefl _ hj).elim]
      exact MeasurableSet.iInter fun k ↦ measurableSet_coe_lt_latticeBallExitTime d n k
    | coe k =>
      rw [show latticeBallExitTime d n ⁻¹' {(k : ℕ∞)} =
          {X : ℕ → Fin d → ℤ | ¬ ((k : ℕ∞) < latticeBallExitTime d n X)} \ (⋃ j ∈ Finset.Iio k,
              {X : ℕ → Fin d → ℤ | ¬ ((j : ℕ∞) < latticeBallExitTime d n X)}) by
        ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
          not_lt, Set.mem_iUnion, Finset.mem_Iio, exists_prop]
        refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hk, hnot⟩ ↦ ?_⟩
        · rintro ⟨j, hjk, hj⟩; rw [h] at hj; exact not_lt_of_ge (Nat.cast_le.mp hj) hjk
        · refine le_antisymm hk (le_of_not_gt fun hlt ↦ ?_)
          cases hX : latticeBallExitTime d n X with
          | top => rw [hX] at hk; simp at hk
          | coe j => rw [hX] at hlt; exact hnot ⟨j, Nat.cast_lt.mp hlt, hX.le⟩]
      exact (measurableSet_coe_lt_latticeBallExitTime d n k).compl.diff
        (Finset.measurableSet_biUnion _ fun j _ ↦
          (measurableSet_coe_lt_latticeBallExitTime d n j).compl)

private lemma ae_quenchedPathLaw_valid_steps {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x : Fin d → ℤ) :
    ∀ᵐ X ∂quenchedPathLaw E ω x, X 0 = x ∧ ∀ j : ℕ, X (j + 1) - X j ∈ rwreStepSet d := by
  let P := Kernel.trajMeasure (X := fun _ ↦ Fin d → ℤ) (Measure.dirac x)
    (trajStepKernel (quenchedStepKernel E ω))
  have h0 : ∀ᵐ X ∂P, X 0 = x := by
    rw [ae_iff, show {X : ℕ → Fin d → ℤ | ¬ X 0 = x} = (fun X ↦ X 0) ⁻¹' {x}ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x).compl,
      trajMeasure_dirac_map_zero (quenchedStepKernel E ω) x]; simp
  have hstep : ∀ j : ℕ, ∀ᵐ X ∂P, X (j + 1) - X j ∈ rwreStepSet d := fun j ↦ by
    rw [ae_iff]; let B : Set ((Finset.Iic j → Fin d → ℤ) × (Fin d → ℤ)) :=
      {p | p.2 - p.1 ⟨j, Finset.mem_Iic.mpr le_rfl⟩ ∉ rwreStepSet d}
    have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
    rw [show {X : ℕ → Fin d → ℤ | ¬ X (j + 1) - X j ∈ rwreStepSet d} =
        (fun X ↦ (frestrictLe j X, X (j + 1))) ⁻¹' B from rfl,
      ← Measure.map_apply ((measurable_frestrictLe j).prodMk (measurable_pi_apply (j + 1))) hB_meas,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply hB_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun g ↦ ?_)
    dsimp only; rw [Kernel.comap_apply]
    change (∑ k : Fin (2 * d + 1), ENNReal.ofReal ((E (ω _)).1 k) •
      Measure.dirac (_ + stepVec d k)) (Prod.mk g ⁻¹' B) = 0
    rw [finset_sum_measure_apply' _ (measurable_prodMk_left hB_meas)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_prodMk_left hB_meas),
      show g ⟨j, Finset.mem_Iic.mpr le_rfl⟩ + stepVec d k ∉ Prod.mk g ⁻¹' B by
        simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, not_not, add_sub_cancel_left]
        exact mem_rwreStepSet_iff.mpr ⟨k, rfl⟩,
      Set.indicator_of_notMem, not_false_eq_true, mul_zero]
  filter_upwards [h0, ae_all_iff.mpr hstep] with X hx0 hxj; exact ⟨hx0, hxj⟩

private lemma mem_latticeBallInterior_of_lt_exitTime {d n : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBallInterior d n) {X : ℕ → Fin d → ℤ} (hX0 : X 0 = x)
    (hstep : ∀ j : ℕ, X (j + 1) - X j ∈ rwreStepSet d) :
    ∀ k : ℕ, (k : ℕ∞) < latticeBallExitTime d n X → X k ∈ latticeBallInterior d n
  | 0, _ => hX0 ▸ hx
  | k + 1, hk => by
    have hXk := mem_latticeBallInterior_of_lt_exitTime hx hX0 hstep k
      (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk.le)
    rw [mem_latticeBallInterior] at hXk ⊢; obtain ⟨idx, hidx⟩ := mem_rwreStepSet_iff.mp (hstep k)
    have hstep_le : latticeL1Norm (stepVec d idx) ≤ 1 := by
      by_cases hi0 : idx.1 = 0
      · obtain rfl : idx = 0 := Fin.ext hi0; simp
      · by_cases hid : idx.1 ≤ d
        · rw [show idx = ⟨(⟨idx.1 - 1, by omega⟩ : Fin d).1 + 1, by omega⟩ by ext; dsimp; omega,
            stepVec_pos_idx, latticeL1Norm_single]; norm_num
        · rw [show idx = ⟨(⟨idx.1 - d - 1, by omega⟩ : Fin d).1 + d + 1, by omega⟩ by
              ext; dsimp; omega, stepVec_neg_idx, latticeL1Norm_single]; norm_num
    have hle : latticeL1Norm (X (k + 1)) ≤ n := by
      rw [show X (k + 1) = X k + stepVec d idx by rw [hidx]; abel]
      exact (latticeL1Norm_add_le _ _).trans (by omega)
    have hne : latticeL1Norm (X (k + 1)) ≠ n := fun heq ↦
      (coe_lt_latticeBallExitTime_iff.mp hk (k + 1) le_rfl) (mem_latticeSphere.mpr heq)
    omega

private lemma balanced_generator_perronSol_le {d n : ℕ} (hd : 1 ≤ d)
    {E : TransitionSimplex d → TransitionSimplex d} (hbal : IsBalancedEnvMap E)
    {ω : EnvSpace d} (hgm : ∀ y ∈ latticeBallInterior d n, 0 < geomMeanEllipticity E ω y)
    {f : (Fin d → ℤ) → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    {y : Fin d → ℤ} (hy : y ∈ latticeBallInterior d n) :
    let u := perronSol d n fun z ↦ f z / geomMeanEllipticity E ω z
    (∑ k : Fin (2 * d + 1), (E (ω y)).1 k * u (y + stepVec d k)) + f y ≤ u y := by
  intro u; let rhs : (Fin d → ℤ) → ℝ := fun z ↦ f z / geomMeanEllipticity E ω z
  have hrhs_nonneg : ∀ z ∈ latticeBallInterior d n, 0 ≤ rhs z := fun z _ ↦
    div_nonneg (hf_nonneg z) (geomMeanEllipticity_nonneg E ω z)
  let posI (i : Fin d) : Fin (2 * d + 1) := ⟨i.1 + 1, by omega⟩
  let negI (i : Fin d) : Fin (2 * d + 1) := ⟨i.1 + d + 1, by omega⟩
  have hpos_inj : Function.Injective posI := fun _ _ h ↦
    Fin.ext (by have := congr_arg Fin.val h; simp only [posI] at this; omega)
  have hneg_inj : Function.Injective negI := fun _ _ h ↦
    Fin.ext (by have := congr_arg Fin.val h; simp only [negI] at this; omega)
  have herase : Finset.univ.erase (0 : Fin (2 * d + 1)) =
      Finset.univ.image posI ∪ Finset.univ.image negI := by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_image, true_and]
    refine ⟨fun hk0 ↦ ?_, ?_⟩
    · have hv : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      by_cases hkd : k.1 ≤ d
      · exact Or.inl ⟨⟨k.1 - 1, by omega⟩, by ext; simp only [posI]; omega⟩
      · exact Or.inr ⟨⟨k.1 - d - 1, by omega⟩, by ext; simp only [negI]; omega⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> intro h0 <;> rw [← hi] at h0 <;>
        have := congr_arg Fin.val h0 <;> simp only [posI, negI, Fin.val_zero] at this <;> omega
  have hdisj : Disjoint (Finset.univ.image posI) (Finset.univ.image negI) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; have := congr_arg Fin.val hj; simp only [posI, negI] at this; omega
  have hdiff_sum : u y - ∑ k : Fin (2 * d + 1), (E (ω y)).1 k * u (y + stepVec d k) =
      ∑ i : Fin d, (E (ω y)).1 (posI i) * (-latticeSecondDiff i u y) := by
    rw [show u y = ∑ k : Fin (2 * d + 1), (E (ω y)).1 k * u y by
          rw [← Finset.sum_mul, (E (ω y)).sum_eq_one, one_mul],
      ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), stepVec_zero, add_zero, sub_self,
      mul_zero, zero_add, herase, Finset.sum_union hdisj,
      Finset.sum_image (fun i _ j _ hij ↦ hpos_inj hij),
      Finset.sum_image (fun i _ j _ hij ↦ hneg_inj hij), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbal_i : (E (ω y)).1 (negI i) = (E (ω y)).1 (posI i) := by
      dsimp [negI, posI]; rw [← negStepIdx_pos_idx i, hbal]
    have hneg_vec : y + stepVec d (negI i) = y - Pi.single i 1 := by
      dsimp [negI]; rw [stepVec_neg_idx, sub_eq_add_neg, Pi.single_neg]
    dsimp [posI]; rw [hbal_i, stepVec_pos_idx, hneg_vec, latticeSecondDiff_def]; ring
  have hamgm := sum_mul_neg_secondDiff_ge_geomMean hd
    (fun i : Fin d ↦ (E (ω y)).nonneg (posI i))
    ((isDiscreteConcaveOnBall_iff.mp
      (isMongeAmpereSupersolOnBall_iff.mp (isMongeAmpereSupersolOnBall_perronSol hd n rhs)).1).2
      y hy)
  rw [← geomMeanEllipticity_of_isBalancedEnvMap hbal ω y,
    abs_discreteMongeAmpere_perronSol_rpow_eq hd hrhs_nonneg y hy] at hamgm
  have hgm_cancel : geomMeanEllipticity E ω y * rhs y = f y := mul_div_cancel₀ (f y) (hgm y hy).ne'
  linarith

private lemma integral_trajMeasure_next_step {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (K : Kernel α α) [IsMarkovKernel K] (x : α) (N : ℕ)
    (B_N : Set (Π _ : Finset.Iic N, α)) {u : α → ℝ}
    (hint : Integrable (fun X : ℕ → α ↦
      (frestrictLe N ⁻¹' B_N).indicator (fun Y ↦ u (Y (N + 1))) X)
      (Kernel.trajMeasure (X := fun _ ↦ α) (Measure.dirac x) (trajStepKernel K))) :
    ∫ X, (frestrictLe N ⁻¹' B_N).indicator (fun Y : ℕ → α ↦ u (Y (N + 1))) X
        ∂Kernel.trajMeasure (X := fun _ ↦ α) (Measure.dirac x) (trajStepKernel K) =
      ∫ X, (frestrictLe N ⁻¹' B_N).indicator (fun Y : ℕ → α ↦ ∫ z, u z ∂K (Y N)) X
        ∂Kernel.trajMeasure (X := fun _ ↦ α) (Measure.dirac x) (trajStepKernel K) := by
  let P := Kernel.trajMeasure (X := fun _ ↦ α) (Measure.dirac x) (trajStepKernel K)
  let φ (p : (Π _ : Finset.Iic N, α) × α) : ℝ := B_N.indicator (fun _ ↦ u p.2) p.1
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hcomp_eq : (fun X : ℕ → α ↦
      (frestrictLe N ⁻¹' B_N).indicator (fun Y ↦ u (Y (N + 1))) X) =
      φ ∘ fun X ↦ (frestrictLe N X, X (N + 1)) := by
    ext X; by_cases hX : frestrictLe N X ∈ B_N <;> simp [hX, φ]
  have hφ_int : Integrable φ ((P.map (frestrictLe N)) ⊗ₘ trajStepKernel K N) := by
    dsimp [P]; rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    refine (integrable_map_measure hφ_meas.aestronglyMeasurable
      ((measurable_frestrictLe N).prodMk (measurable_pi_apply (N + 1))).aemeasurable).mpr ?_
    rw [← hcomp_eq]; exact hint
  change ∫ X, (frestrictLe N ⁻¹' B_N).indicator (fun Y ↦ u (Y (N + 1))) X ∂P = _
  rw [hcomp_eq]; change ∫ X, φ (frestrictLe N X, X (N + 1)) ∂P = _
  rw [← integral_map ((measurable_frestrictLe N).prodMk (measurable_pi_apply (N + 1))).aemeasurable
    hφ_meas.aestronglyMeasurable]
  dsimp [P]; rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.integral_compProd hφ_int]
  have hinner : ∀ g : Π _ : Finset.Iic N, α,
      ∫ z, φ (g, z) ∂(trajStepKernel K N g) =
        B_N.indicator (fun g' ↦ ∫ z, u z ∂K (g' ⟨N, Finset.mem_Iic.mpr le_rfl⟩)) g := fun g ↦ by
    by_cases hg : g ∈ B_N <;> simp [φ, hg, Kernel.comap_apply]
  simp_rw [hinner]
  let ψ : (Π _ : Finset.Iic N, α) → ℝ :=
    B_N.indicator fun g' ↦ ∫ z, u z ∂K (g' ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
  change ∫ a, ψ a ∂_ = _
  exact integral_map (measurable_frestrictLe N).aemeasurable
    (measurable_of_countable ψ).aestronglyMeasurable

private lemma expected_stopped_sum_le_superharmonic {d n : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d)
    {f u : (Fin d → ℤ) → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_sph : ∀ y ∈ latticeSphere d n, f y = 0)
    (hu_nonneg : ∀ y, 0 ≤ u y) (hu_out : ∀ y ∉ latticeBall d n, u y = 0)
    (hsuper : ∀ y ∈ latticeBallInterior d n,
      (∑ k : Fin (2 * d + 1), (E (ω y)).1 k * u (y + stepVec d k)) + f y ≤ u y)
    {x : Fin d → ℤ} (hx : x ∈ latticeBall d n) :
    ∫ X, ∑' k : ℕ, (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0)
      ∂quenchedPathLaw E ω x ≤ u x := by
  let P := quenchedPathLaw E ω x
  rcases Finset.mem_union.mp (by rwa [latticeBallInterior_union_latticeSphere]) with hxInt | hxSph
  · have hterm_eq : ∀ (k : ℕ) (X : ℕ → Fin d → ℤ),
        (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0) =
          if (k : ℕ∞) < latticeBallExitTime d n X then f (X k) else 0 := fun k X ↦ by
      rcases lt_trichotomy (k : ℕ∞) (latticeBallExitTime d n X) with hlt | heq | hgt
      · simp [hlt, hlt.le]
      · simp [heq, hf_sph (X k) (mem_latticeSphere_of_latticeBallExitTime_eq heq.symm)]
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
    let B_set (k : ℕ) : Set (Π _ : Finset.Iic k, Fin d → ℤ) := {g | ∀ j, g j ∉ latticeSphere d n}
    let E_set (k : ℕ) : Set (ℕ → Fin d → ℤ) := {X | (k : ℕ∞) < latticeBallExitTime d n X}
    have hE_eq : ∀ k : ℕ, E_set k = frestrictLe k ⁻¹' B_set k := fun k ↦ by
      ext X; simp only [E_set, B_set, Set.mem_ofPred_eq, coe_lt_latticeBallExitTime_iff,
        Set.mem_preimage, frestrictLe_apply]
      exact ⟨fun h j ↦ h j.1 (Finset.mem_Iic.mp j.2), fun h j hj ↦ h ⟨j, Finset.mem_Iic.mpr hj⟩⟩
    have hE_meas : ∀ k : ℕ, MeasurableSet (E_set k) := measurableSet_coe_lt_latticeBallExitTime d n
    let Cf : ℝ := ∑ y ∈ latticeBall d n, f y; let Cu : ℝ := ∑ y ∈ latticeBall d n, u y
    have hCf0 : 0 ≤ Cf := Finset.sum_nonneg fun y _ ↦ hf_nonneg y
    have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun y _ ↦ hu_nonneg y
    have hCu : ∀ y : Fin d → ℤ, u y ≤ Cu := fun y ↦ by
      by_cases hy : y ∈ latticeBall d n
      · exact Finset.single_le_sum (fun z _ ↦ hu_nonneg z) hy
      · rw [hu_out y hy]; exact hCu0
    have hint_ae : ∀ {g : (ℕ → Fin d → ℤ) → ℝ} (C : ℝ), 0 ≤ C → Measurable g →
        (∀ᵐ X ∂P, 0 ≤ g X ∧ g X ≤ C) → Integrable g P := fun C _ hg hb ↦
      Integrable.of_bound hg.aestronglyMeasurable C
        (hb.mono fun _ h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)
    have hint_f : ∀ k : ℕ, Integrable (fun X ↦ (E_set k).indicator (fun Y ↦ f (Y k)) X) P := fun k ↦
      hint_ae Cf hCf0
        (((measurable_of_countable f).comp (measurable_pi_apply k)).indicator (hE_meas k))
        ((ae_quenchedPathLaw_valid_steps E ω x).mono fun X ⟨hX0, hstep⟩ ↦ by
          by_cases hXk : X ∈ E_set k
          · simp only [Set.indicator_of_mem hXk, hf_nonneg (X k), true_and]
            have h := mem_latticeBallInterior_of_lt_exitTime hxInt hX0 hstep k hXk
            rw [mem_latticeBallInterior] at h
            exact Finset.single_le_sum (fun z _ ↦ hf_nonneg z) (mem_latticeBall.mpr (by omega))
          · simp [hXk, hCf0])
    have hint_u : ∀ (S : Set (ℕ → Fin d → ℤ)) (k : ℕ), MeasurableSet S →
        Integrable (fun X ↦ S.indicator (fun Y ↦ u (Y k)) X) P := fun S k hS ↦
      hint_ae Cu hCu0 (((measurable_of_countable u).comp (measurable_pi_apply k)).indicator hS)
        (ae_of_all _ fun X ↦ by by_cases hXS : X ∈ S <;> simp [hXS, hu_nonneg _, hCu _, hCu0])
    let genU (z : Fin d → ℤ) : ℝ := ∑ k : Fin (2 * d + 1), (E (ω z)).1 k * u (z + stepVec d k)
    have hint_gen : ∀ N : ℕ, Integrable (fun X ↦ (E_set N).indicator (fun Y ↦ genU (Y N)) X) P :=
      fun N ↦ hint_ae Cu hCu0
        (((measurable_of_countable genU).comp (measurable_pi_apply N)).indicator (hE_meas N))
        (ae_of_all _ fun X ↦ by
          by_cases h0 : X ∈ E_set N <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
            h0, not_false_eq_true, le_rfl, hCu0, and_self]
          exact ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg ((E (ω _)).nonneg k) (hu_nonneg _),
            (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hCu _)
              ((E (ω _)).nonneg k)).trans_eq
              (by rw [← Finset.sum_mul, (E (ω _)).sum_eq_one, one_mul])⟩)
    have hint_sum : ∀ N : ℕ,
        Integrable (fun X ↦ ∑ k ∈ Finset.range N, (E_set k).indicator (fun Y ↦ f (Y k)) X) P :=
      fun N ↦ by induction N with | zero => simp | succ N ih =>
        have hrew : ((fun X ↦ ∑ k ∈ Finset.range N, (E_set k).indicator (fun Y ↦ f (Y k)) X) +
            fun X ↦ (E_set N).indicator (fun Y ↦ f (Y N)) X) =
            fun X ↦ ∑ k ∈ Finset.range (N + 1), (E_set k).indicator (fun Y ↦ f (Y k)) X :=
          funext fun _ ↦ (Finset.sum_range_succ _ _).symm
        exact hrew ▸ ih.add (hint_f N)
    let M (N : ℕ) (X : ℕ → Fin d → ℤ) : ℝ :=
      (∑ k ∈ Finset.range N, (E_set k).indicator (fun Y ↦ f (Y k)) X) +
        (E_set N).indicator (fun Y ↦ u (Y N)) X
    have hint_M : ∀ N : ℕ, Integrable (M N) P := fun N ↦ (hint_sum N).add (hint_u _ N (hE_meas N))
    have hM_step : ∀ N : ℕ, ∫ X, M (N + 1) X ∂P ≤ ∫ X, M N X ∂P := fun N ↦ by
      let inc (X : ℕ → Fin d → ℤ) : ℝ := (E_set N).indicator (fun Y ↦ f (Y N)) X +
        (E_set N).indicator (fun Y ↦ u (Y (N + 1))) X - (E_set N).indicator (fun Y ↦ u (Y N)) X
      have hint_inc : Integrable inc P :=
        ((hint_f N).add (hint_u (E_set N) (N + 1) (hE_meas N))).sub (hint_u (E_set N) N (hE_meas N))
      have hM_diff : ∀ X, M (N + 1) X ≤ M N X + inc X := fun X ↦ by
        dsimp only [M, inc]; rw [Finset.sum_range_succ]
        have hsub : (E_set (N + 1)).indicator (fun Y ↦ u (Y (N + 1))) X ≤
            (E_set N).indicator (fun Y ↦ u (Y (N + 1))) X := by
          by_cases h1 : X ∈ E_set (N + 1)
          · have h0 : X ∈ E_set N := show (N : ℕ∞) < latticeBallExitTime d n X from
              lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N)) (le_of_lt h1)
            simp [h1, h0]
          · by_cases h0 : X ∈ E_set N <;> simp [h1, h0, hu_nonneg _]
        by_cases h0 : X ∈ E_set N
        · simp only [Set.indicator_of_mem h0] at hsub ⊢; linarith
        · simp only [Set.indicator_of_notMem h0] at hsub ⊢; linarith
      have hmarkov_next : ∫ X, (E_set N).indicator (fun Y ↦ u (Y (N + 1))) X ∂P =
          ∫ X, (E_set N).indicator (fun Y ↦ genU (Y N)) X ∂P := by
        have hu1 : Integrable (fun X : ℕ → Fin d → ℤ ↦
            (frestrictLe N ⁻¹' B_set N).indicator (fun Y ↦ u (Y (N + 1))) X)
            (Kernel.trajMeasure (X := fun _ ↦ Fin d → ℤ) (Measure.dirac x)
              (trajStepKernel (quenchedStepKernel E ω))) := by
          rw [← hE_eq N]; exact hint_u (E_set N) (N + 1) (hE_meas N)
        rw [hE_eq N]
        change ∫ X, (frestrictLe N ⁻¹' B_set N).indicator (fun Y ↦ u (Y (N + 1))) X
          ∂Kernel.trajMeasure (X := fun _ ↦ Fin d → ℤ) (Measure.dirac x)
            (trajStepKernel (quenchedStepKernel E ω)) = _
        rw [integral_trajMeasure_next_step (quenchedStepKernel E ω) x N (B_set N) hu1]
        congr 1; ext X; by_cases hX : frestrictLe N X ∈ B_set N
        · simp only [Set.mem_preimage, hX, Set.indicator_of_mem, genU]
          change ∫ z, u z ∂∑ k : Fin (2 * d + 1), ENNReal.ofReal ((E (ω (X N))).1 k) •
            Measure.dirac (X N + stepVec d k) = _
          exact integral_finset_sum_dirac _ (fun k ↦ (E (ω _)).nonneg k) _
            (measurable_of_countable u) fun z ↦ ⟨hu_nonneg z, hCu z⟩
        · simp [Set.mem_preimage, hX]
      have hdrift_nonpos : ∫ X, inc X ∂P ≤ 0 := by
        dsimp only [inc]; rw [integral_sub (f := fun X ↦ (E_set N).indicator (fun Y ↦ f (Y N)) X +
            (E_set N).indicator (fun Y ↦ u (Y (N + 1))) X)
          ((hint_f N).add (hint_u (E_set N) (N + 1) (hE_meas N))) (hint_u (E_set N) N (hE_meas N)),
          integral_add (hint_f N) (hint_u (E_set N) (N + 1) (hE_meas N)),
          hmarkov_next, sub_nonpos, ← integral_add (hint_f N) (hint_gen N)]
        refine integral_mono_ae ((hint_f N).add (hint_gen N)) (hint_u (E_set N) N (hE_meas N)) ?_
        filter_upwards [ae_quenchedPathLaw_valid_steps E ω x] with X ⟨hX0, hstep⟩
        by_cases h0 : X ∈ E_set N
        · simp only [Set.indicator_of_mem h0]
          exact add_comm (f (X N)) (genU (X N)) ▸
            hsuper _ (mem_latticeBallInterior_of_lt_exitTime hxInt hX0 hstep N h0)
        · simp [h0]
      calc ∫ X, M (N + 1) X ∂P ≤ ∫ X, (M N X + inc X) ∂P :=
            integral_mono_ae (hint_M (N + 1)) ((hint_M N).add hint_inc) (ae_of_all _ hM_diff)
        _ = ∫ X, M N X ∂P + ∫ X, inc X ∂P := integral_add (hint_M N) hint_inc
        _ ≤ ∫ X, M N X ∂P + 0 := add_le_add_right hdrift_nonpos _
        _ = ∫ X, M N X ∂P := add_zero _
    have hM_le_M0 : ∀ N : ℕ, ∫ X, M N X ∂P ≤ ∫ X, M 0 X ∂P := fun N ↦ by
      induction N with | zero => exact le_rfl | succ N ih => exact (hM_step N).trans ih
    have hM0_eq : ∫ X, M 0 X ∂P = u x := by
      rw [integral_congr_ae (by
        filter_upwards [ae_quenchedPathLaw_valid_steps E ω x] with X ⟨hX0, _⟩
        have h0 : X ∈ E_set 0 := by
          change ((0 : ℕ) : ℕ∞) < latticeBallExitTime d n X; rw [coe_lt_latticeBallExitTime_iff]
          intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; rw [hX0]
          exact Finset.disjoint_left.mp (disjoint_latticeBallInterior_latticeSphere d n) hxInt
        simp [M, h0, hX0] : M 0 =ᵐ[P] fun _ ↦ u x)]; simp
    have hpartial_le : ∀ N : ℕ,
        ∫ X, (∑ k ∈ Finset.range N, (E_set k).indicator (fun Y ↦ f (Y k)) X) ∂P ≤ u x := fun N ↦
      (integral_mono_ae (hint_sum N) (hint_M N) (ae_of_all _ fun X ↦ by
        dsimp only [M]; refine le_add_of_nonneg_right ?_
        by_cases hN : X ∈ E_set N <;> simp [hN, hu_nonneg _])).trans ((hM_le_M0 N).trans_eq hM0_eq)
    let g_term (k : ℕ) (X : ℕ → Fin d → ℤ) : ℝ≥0∞ :=
      ENNReal.ofReal ((E_set k).indicator (fun Y ↦ f (Y k)) X)
    have hg_meas : ∀ k : ℕ, Measurable (g_term k) := fun k ↦
      (((measurable_of_countable f).comp (measurable_pi_apply k)).indicator
        (hE_meas k)).ennreal_ofReal
    have hsup_lintegral : ∫⁻ X, (∑' k : ℕ, g_term k X) ∂P ≤ ENNReal.ofReal (u x) := by
      rw [show (fun X ↦ ∑' k : ℕ, g_term k X) = fun X ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, g_term k X
          from funext fun _ ↦ ENNReal.tsum_eq_iSup_nat,
        lintegral_iSup (fun N ↦ Finset.measurable_fun_sum _ fun k _ ↦ hg_meas k)
          (fun m n hmn X ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn))]
      refine iSup_le fun N ↦ ?_
      rw [show (fun X ↦ ∑ k ∈ Finset.range N, g_term k X) = fun X ↦ ENNReal.ofReal
            (∑ k ∈ Finset.range N, (E_set k).indicator (fun Y ↦ f (Y k)) X) by
          ext X; dsimp only [g_term]; rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
            by_cases hk : X ∈ E_set k <;> simp [hk, hf_nonneg (X k)]],
        ← ofReal_integral_eq_lintegral_ofReal (hint_sum N) (ae_of_all _ fun X ↦
          Finset.sum_nonneg fun k _ ↦ by by_cases hk : X ∈ E_set k <;> simp [hk, hf_nonneg (X k)])]
      exact ENNReal.ofReal_le_ofReal (hpartial_le N)
    have hae_ne_top : ∀ᵐ X ∂P, (∑' k : ℕ, g_term k X) ≠ ⊤ := (ae_lt_top (Measurable.tsum hg_meas)
      (hsup_lintegral.trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ h.ne
    have hae_ofReal : (fun X ↦ ENNReal.ofReal (∑' k : ℕ,
        (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0))) =ᵐ[P]
        fun X ↦ ∑' k : ℕ, g_term k X := by
      filter_upwards [hae_ne_top] with X hX
      have hind_eq : (fun k : ℕ ↦ if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0) =
          fun k : ℕ ↦ (E_set k).indicator (fun Y ↦ f (Y k)) X := by
        ext k; rw [hterm_eq k X]; by_cases hk : X ∈ E_set k
        · simp only [Set.indicator_of_mem hk]; dsimp only [E_set, Set.mem_ofPred_eq] at hk
          simp [hk]
        · simp only [Set.indicator_of_notMem hk]; dsimp only [E_set, Set.mem_ofPred_eq] at hk
          simp [hk]
      have hnonneg_k : ∀ k : ℕ, 0 ≤ (E_set k).indicator (fun Y ↦ f (Y k)) X := fun k ↦ by
        by_cases hk : X ∈ E_set k <;> simp [hk, hf_nonneg (X k)]
      let fn (k : ℕ) : ℝ≥0 := ⟨(E_set k).indicator (fun Y ↦ f (Y k)) X, hnonneg_k k⟩
      rw [hind_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg_k ((NNReal.summable_coe (f := fn)).mpr
        (ENNReal.tsum_coe_ne_top_iff_summable.mp
          ((tsum_congr fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (hnonneg_k k)).symm).symm ▸ hX)))]
    have hint_eq_lint : ENNReal.ofReal (∫ X, ∑' k : ℕ,
        (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0) ∂P) =
        ∫⁻ X, (∑' k : ℕ, g_term k X) ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ by
            split_ifs <;> [exact hf_nonneg _; exact le_rfl])
          ((Measurable.tsum hg_meas).ennreal_toReal.aemeasurable.congr (hae_ofReal.mono fun X
            h1 ↦ by dsimp only at h1 ⊢; rw [← h1, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by
              split_ifs <;> [exact hf_nonneg _; exact le_rfl])]) |>.aestronglyMeasurable),
        lintegral_congr_ae hae_ofReal]
      exact ENNReal.ofReal_toReal (hsup_lintegral.trans_lt ENNReal.ofReal_lt_top).ne
    exact (ENNReal.ofReal_le_ofReal_iff (hu_nonneg x)).mp (hint_eq_lint.trans_le hsup_lintegral)
  · have hae_zero : (fun X : ℕ → Fin d → ℤ ↦ ∑' k : ℕ,
        (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0)) =ᵐ[P] 0 := by
      filter_upwards [ae_quenchedPathLaw_valid_steps E ω x] with X ⟨hX0, _⟩
      have hexit0 : latticeBallExitTime d n X = 0 :=
        le_antisymm (latticeBallExitTime_le_coe_iff.mpr ⟨0, le_rfl, hX0 ▸ hxSph⟩) zero_le
      have hfun : (fun k : ℕ ↦ if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0) =
          fun _ ↦ 0 := by
        ext k; rw [hexit0]; cases k with | zero => simp [hX0, hf_sph x hxSph] | succ k => simp
      dsimp only [Pi.zero_apply]; rw [hfun, tsum_zero]
    rw [integral_congr_ae hae_zero]; simpa using hu_nonneg x

/-- **Stopped Green-potential bound for balanced RWRE** (Lawler 1982, Theorem 1 / discrete ABP
maximum principle): for $d \ge 1$, balanced $E$, $\omega$ with positive geometric-mean ellipticity
on $D_n^\circ$, nonnegative $f$ vanishing on $\partial D_n$, and $x \in D_n$,
$\mathbb{E}_{E,\omega}^x[\sum_{k=0}^{\tau_n} f(X_k)] \le
2 n (\sum_{y \in D_n^\circ} (f(y) / \Lambda_E(\omega, y))^d)^{1/d}$. -/
theorem stoppedGreenPotential_le {d n : ℕ} (hd : 1 ≤ d)
    {E : TransitionSimplex d → TransitionSimplex d} (hbal : IsBalancedEnvMap E)
    {ω : EnvSpace d} (hgm : ∀ y ∈ latticeBallInterior d n, 0 < geomMeanEllipticity E ω y)
    {f : (Fin d → ℤ) → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_sph : ∀ y ∈ latticeSphere d n, f y = 0) {x : Fin d → ℤ} (hx : x ∈ latticeBall d n) :
    ∫ X, ∑' k : ℕ, (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0)
        ∂quenchedPathLaw E ω x ≤
      2 * (n : ℝ) * (∑ y ∈ latticeBallInterior d n, (f y / geomMeanEllipticity E ω y) ^ d) ^
        (1 / (d : ℝ)) := by
  let rhs : (Fin d → ℤ) → ℝ := fun y ↦ f y / geomMeanEllipticity E ω y
  have hrhs_nonneg : ∀ y ∈ latticeBallInterior d n, 0 ≤ rhs y := fun y _ ↦
    div_nonneg (hf_nonneg y) (geomMeanEllipticity_nonneg E ω y)
  have hu_nonneg : ∀ y : Fin d → ℤ, 0 ≤ perronSol d n rhs y := fun y ↦ by
    rw [perronSol_def]; split_ifs with hy
    · obtain ⟨u₀, hu₀⟩ := exists_mongeAmpereSupersolOnBall hd n rhs
      refine le_csInf ⟨u₀ y, ⟨u₀, hu₀, rfl⟩⟩ fun _ ⟨v, hv, h⟩ ↦
        h ▸ (isDiscreteConcaveOnBall_iff.mp (isMongeAmpereSupersolOnBall_iff.mp hv).1).1 y hy
    · exact le_rfl
  exact (expected_stopped_sum_le_superharmonic E ω hf_nonneg hf_sph hu_nonneg
    (fun y hy ↦ by rw [perronSol_def, ite_eq_right_iff.mpr fun h ↦ (hy h).elim])
    (fun _ hy ↦ balanced_generator_perronSol_le hd hbal hgm hf_nonneg hy) hx).trans
    (perronSol_le_two_mul_radius_mul_lpNorm hd hrhs_nonneg x hx)

/-- **Normalized $D_n$-average stopped Green-potential bound** (Lawler 1982, Theorem 1): for
$d \ge 1$, there exists $c_2 > 1$ such that for all $n \ge 1$, balanced $E$, elliptic $\omega$,
nonnegative $f$ vanishing on $\partial D_n$, and $x \in D_n$,
$\mathbb{E}_{E,\omega}^x[\sum_{k=0}^{\tau_n} f(X_k)] \le c_2 n^2 (|D_n|^{-1} \sum_{y \in D_n^\circ}
(f(y)/\Lambda_E(\omega, y))^d)^{1/d}$. -/
theorem exists_const_gt_one_stoppedGreenPotential_le_sq {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₂ : ℝ, 1 < c₂ ∧ ∀ n ≥ 1, ∀ (E : TransitionSimplex d → TransitionSimplex d),
      IsBalancedEnvMap E → ∀ ω : EnvSpace d,
      (∀ y ∈ latticeBallInterior d n, 0 < geomMeanEllipticity E ω y) →
      ∀ f : (Fin d → ℤ) → ℝ, (∀ y, 0 ≤ f y) → (∀ y ∈ latticeSphere d n, f y = 0) →
      ∀ x ∈ latticeBall d n,
        ∫ X, ∑' k : ℕ, (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0)
            ∂quenchedPathLaw E ω x ≤ c₂ * (n : ℝ) ^ 2 * (((latticeBall d n).card : ℝ)⁻¹ *
            ∑ y ∈ latticeBallInterior d n, (f y / geomMeanEllipticity E ω y) ^ d) ^
              (1 / (d : ℝ)) := by
  refine ⟨6, by norm_num, fun n hn E hbal ω hgm f hf_nonneg hf_sph x hx ↦ ?_⟩
  let rhs : (Fin d → ℤ) → ℝ := fun y ↦ f y / geomMeanEllipticity E ω y
  have hcard_pos : (0 : ℝ) < ((latticeBall d n).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, by simp⟩)
  have hS_nonneg : 0 ≤ ∑ y ∈ latticeBallInterior d n, rhs y ^ d := Finset.sum_nonneg fun y _ ↦
    pow_nonneg (div_nonneg (hf_nonneg y) (geomMeanEllipticity_nonneg E ω y)) d
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_le : ((latticeBall d n).card : ℝ) ≤ (3 * (n : ℝ)) ^ d := by
    have h1 : (latticeBall d n).card ≤ (2 * n + 1) ^ d := by
      rw [latticeBall_def]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Int.card_Icc]; congr 1; omega)
    exact_mod_cast h1.trans (Nat.pow_le_pow_left (by omega) d)
  have hinv_ge : (3 * (n : ℝ))⁻¹ ≤ (((latticeBall d n).card : ℝ)⁻¹) ^ (1 / (d : ℝ)) := by
    have hrpow : ((3 * (n : ℝ))⁻¹ ^ d) ^ (1 / (d : ℝ)) = (3 * (n : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [← hrpow]; exact Real.rpow_le_rpow (by positivity)
      (by rw [inv_pow]; exact inv_anti₀ hcard_pos hcard_le) (by positivity)
  calc ∫ X, ∑' k : ℕ, (if (k : ℕ∞) ≤ latticeBallExitTime d n X then f (X k) else 0)
        ∂quenchedPathLaw E ω x ≤ 2 * (n : ℝ) * (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^
          (1 / (d : ℝ)) := stoppedGreenPotential_le hd hbal hgm hf_nonneg hf_sph hx
    _ = 6 * (n : ℝ) ^ 2 * (3 * (n : ℝ))⁻¹ * (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^
          (1 / (d : ℝ)) := by congr 1; field_simp [hn_pos.ne']; ring
    _ ≤ 6 * (n : ℝ) ^ 2 * (((latticeBall d n).card : ℝ)⁻¹) ^ (1 / (d : ℝ)) *
          (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_ge (by positivity : 0 ≤ 6 * (n : ℝ) ^ 2))
          (Real.rpow_nonneg hS_nonneg _)
    _ = 6 * (n : ℝ) ^ 2 * (((latticeBall d n).card : ℝ)⁻¹ *
          ∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) := by
        rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hS_nonneg]

/-! ### 3. Canonical Open Conjectures in Multi-Dimensional RWRE and Unconditional Reductions -/

/-- Event that a lattice path $X : \mathbb{N} \to \mathbb{Z}^d$ has asymptotic velocity $v$. -/
def rwreVelocityEvent (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : Set (ℕ → Fin d → ℤ) :=
  {X | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • toLp 2 fun i : Fin d ↦ (X n i : ℝ)) atTop (𝓝 v)}
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rwreVelocityEvent`. -/
theorem rwreVelocityEvent_def (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    rwreVelocityEvent d v = {X |
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • toLp 2 fun i : Fin d ↦ (X n i : ℝ)) atTop (𝓝 v)} := by rfl

private lemma measurable_pathToReal (d n : ℕ) :
    Measurable fun X : ℕ → Fin d → ℤ ↦ fun i : Fin d ↦ (X n i : ℝ) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_of_countable _).comp ((measurable_pi_apply i).comp (measurable_pi_apply n))

/-- Borel measurability of `rwreVelocityEvent d v`. -/
theorem measurableSet_rwreVelocityEvent (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (rwreVelocityEvent d v) := by
  rw [show rwreVelocityEvent d v = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {X : ℕ → Fin d → ℤ |
      dist ((n : ℝ)⁻¹ • toLp 2 fun i : Fin d ↦ (X n i : ℝ)) v < 1 / ((m : ℝ) + 1)} by
    ext X; simp only [rwreVelocityEvent_def, Set.mem_ofPred_eq, Metric.tendsto_atTop, gt_iff_lt,
      Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun h m ↦ h (1 / ((m : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε); obtain ⟨N, hN⟩ := h m
    refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; have h1 : 1 < ε * (m : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hm hε; rwa [mul_one_div_cancel hε.ne'] at h2
    linarith]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt ?_ measurable_const
  exact (((continuous_const_smul (n : ℝ)⁻¹).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).dist
    (continuous_const : Continuous fun _ : Fin d → ℝ ↦ v)).measurable.comp
    (measurable_pathToReal d n)

/-- Event that a path $X : \mathbb{N} \to \mathbb{Z}^d$ escapes to $+\infty$ in direction $\ell$. -/
def rwreDirectionalEscapeEvent (d : ℕ) (ℓ : EuclideanSpace ℝ (Fin d)) : Set (ℕ → Fin d → ℤ) :=
  {X | Tendsto (fun n : ℕ ↦ inner ℝ (toLp 2 fun i : Fin d ↦ (X n i : ℝ)) ℓ) atTop atTop}
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rwreDirectionalEscapeEvent`. -/
theorem rwreDirectionalEscapeEvent_def (d : ℕ) (ℓ : EuclideanSpace ℝ (Fin d)) :
    rwreDirectionalEscapeEvent d ℓ = {X |
      Tendsto (fun n : ℕ ↦ inner ℝ (toLp 2 fun i : Fin d ↦ (X n i : ℝ)) ℓ) atTop atTop} := by rfl

/-- Borel measurability of `rwreDirectionalEscapeEvent d ℓ`. -/
theorem measurableSet_rwreDirectionalEscapeEvent (d : ℕ) (ℓ : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (rwreDirectionalEscapeEvent d ℓ) := by
  rw [show rwreDirectionalEscapeEvent d ℓ = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
      {X : ℕ → Fin d → ℤ | (m : ℝ) ≤ inner ℝ (toLp 2 fun i : Fin d ↦ (X n i : ℝ)) ℓ} by
    ext X; simp only [rwreDirectionalEscapeEvent_def, Set.mem_ofPred_eq, tendsto_atTop_atTop,
      Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun h m ↦ h (m : ℝ), fun h b ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge b; obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun n hn ↦ hm.trans (hN n hn)⟩]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const ?_
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).inner
    (continuous_const : Continuous fun _ : Fin d → ℝ ↦ ℓ)).measurable.comp
    (measurable_pathToReal d n)

/-- Quenched limiting velocity $v$ under environment law $\mu$ and transition map $E$. -/
def HasQuenchedLimitingVelocity {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ ω ∂μ, quenchedPathLaw E ω 0 (rwreVelocityEvent d v) = 1
@[grind =] theorem hasQuenchedLimitingVelocity_iff {d : ℕ} {μ : Measure (EnvSpace d)}
    {E : TransitionSimplex d → TransitionSimplex d} {v : EuclideanSpace ℝ (Fin d)} :
    HasQuenchedLimitingVelocity μ E v ↔
      ∀ᵐ ω ∂μ, quenchedPathLaw E ω 0 (rwreVelocityEvent d v) = 1 := by rfl

/-- Annealed limiting velocity $v$ under environment law $\mu$ and transition map $E$. -/
def HasAnnealedLimitingVelocity {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E)
    (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  annealedJointLaw μ E hE 0 (Set.univ ×ˢ rwreVelocityEvent d v) = 1
@[simp, grind =] theorem hasAnnealedLimitingVelocity_iff {d : ℕ} {μ : Measure (EnvSpace d)}
    {E : TransitionSimplex d → TransitionSimplex d} {hE : Measurable E}
    {v : EuclideanSpace ℝ (Fin d)} : HasAnnealedLimitingVelocity μ E hE v ↔
      annealedJointLaw μ E hE 0 (Set.univ ×ˢ rwreVelocityEvent d v) = 1 := by rfl

/-- Uniformly elliptic i.i.d. environment law $\mu = \nu^{\otimes \mathbb{Z}^d}$ on $\Omega_d$. -/
def IsUniformlyEllipticIidEnv {d : ℕ} (μ : Measure (EnvSpace d)) : Prop :=
  ∃ (ν : Measure (TransitionSimplex d)) (_ : IsProbabilityMeasure ν) (κ : ℝ),
    μ = Measure.infinitePi (fun _ : Fin d → ℤ ↦ ν) ∧ IsUniformlyEllipticEnvOn μ id κ
@[grind =] theorem isUniformlyEllipticIidEnv_iff {d : ℕ} {μ : Measure (EnvSpace d)} :
    IsUniformlyEllipticIidEnv μ ↔ ∃ (ν : Measure (TransitionSimplex d)) (_ : IsProbabilityMeasure ν)
      (κ : ℝ), μ = Measure.infinitePi (fun _ : Fin d → ℤ ↦ ν) ∧ IsUniformlyEllipticEnvOn μ id κ :=
  by rfl

/-- **Law of Large Numbers Conjecture for i.i.d. uniformly elliptic RWRE** (Solomon 1975;
Sznitman & Zerner 1999; Zerner & Merkl 2001; Zeitouni 2004; Bramson–Zeitouni–Zerner 2006). -/
def RwreLawOfLargeNumbersConjecture : Prop := ∀ (d : ℕ) (_ : 1 ≤ d) (μ : Measure (EnvSpace d)),
  IsUniformlyEllipticIidEnv μ → ∃ v : EuclideanSpace ℝ (Fin d), HasQuenchedLimitingVelocity μ id v
theorem rwreLawOfLargeNumbersConjecture_def : RwreLawOfLargeNumbersConjecture ↔
    ∀ (d : ℕ) (_ : 1 ≤ d) (μ : Measure (EnvSpace d)), IsUniformlyEllipticIidEnv μ →
      ∃ v : EuclideanSpace ℝ (Fin d), HasQuenchedLimitingVelocity μ id v := by rfl

/-- **Kalikow's Zero–One Law Conjecture for Directional Transience** (Kalikow 1981;
Sznitman & Zerner 1999; Zerner & Merkl 2001; Zeitouni 2004). -/
def KalikowZeroOneConjecture : Prop := ∀ (d : ℕ) (_ : 1 ≤ d) (μ : Measure (EnvSpace d)),
  IsUniformlyEllipticIidEnv μ → ∀ ℓ : EuclideanSpace ℝ (Fin d), ℓ ≠ 0 →
    annealedJointLaw μ id measurable_id 0 (Set.univ ×ˢ rwreDirectionalEscapeEvent d ℓ) = 0 ∨
      annealedJointLaw μ id measurable_id 0 (Set.univ ×ˢ rwreDirectionalEscapeEvent d ℓ) = 1
theorem kalikowZeroOneConjecture_def : KalikowZeroOneConjecture ↔
    ∀ (d : ℕ) (_ : 1 ≤ d) (μ : Measure (EnvSpace d)), IsUniformlyEllipticIidEnv μ →
      ∀ ℓ : EuclideanSpace ℝ (Fin d), ℓ ≠ 0 →
        annealedJointLaw μ id measurable_id 0 (Set.univ ×ˢ rwreDirectionalEscapeEvent d ℓ) = 0 ∨
          annealedJointLaw μ id measurable_id 0 (Set.univ ×ˢ rwreDirectionalEscapeEvent d ℓ) = 1 :=
  by rfl

/-- Equivalence between annealed and $\mu$-almost-sure quenched limiting velocity. -/
theorem hasAnnealedLimitingVelocity_iff_hasQuenchedLimitingVelocity {d : ℕ}
    {μ : Measure (EnvSpace d)} [IsProbabilityMeasure μ]
    {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    {v : EuclideanSpace ℝ (Fin d)} :
    HasAnnealedLimitingVelocity μ E hE v ↔ HasQuenchedLimitingVelocity μ E v := by
  have hform : annealedJointLaw μ E hE 0 (Set.univ ×ˢ rwreVelocityEvent d v) =
      ∫⁻ ω, quenchedPathLaw E ω 0 (rwreVelocityEvent d v) ∂μ := by
    change (μ ⊗ₘ quenchedPathKernel E hE 0) (Set.univ ×ˢ rwreVelocityEvent d v) = _
    rw [Measure.compProd_apply (MeasurableSet.univ.prod (measurableSet_rwreVelocityEvent d v))]
    exact lintegral_congr fun ω ↦ by
      rw [show Prod.mk ω ⁻¹' ((Set.univ : Set (EnvSpace d)) ×ˢ rwreVelocityEvent d v) =
        rwreVelocityEvent d v by ext; simp, quenchedPathKernel_apply]
  rw [hasAnnealedLimitingVelocity_iff, hasQuenchedLimitingVelocity_iff, hform]
  let g : EnvSpace d → ℝ≥0∞ := fun ω ↦ quenchedPathLaw E ω 0 (rwreVelocityEvent d v)
  have hg_meas : Measurable g := by
    simpa only [g, quenchedPathKernel_apply] using
      Kernel.measurable_coe (quenchedPathKernel E hE 0) (measurableSet_rwreVelocityEvent d v)
  have hg_le : ∀ ω, g ω ≤ 1 := fun _ ↦ prob_le_one
  refine ⟨fun h1 ↦ ?_, fun hae ↦ by rw [lintegral_congr_ae hae]; simp⟩
  let h : EnvSpace d → ℝ := fun ω ↦ 1 - (g ω).toReal
  have hh_nonneg : ∀ ω, 0 ≤ h ω := fun ω ↦
    sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ hg_le ω))
  have hh_int : Integrable h μ := Integrable.of_bound
    (measurable_const.sub hg_meas.ennreal_toReal).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hh_nonneg ω)]; linarith [ENNReal.toReal_nonneg (a := g ω)])
  have hh_zero : ∫ ω, h ω ∂μ = 0 := by
    have hg_eq1 : ∫ ω, (g ω).toReal ∂μ = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        hg_meas.ennreal_toReal.aestronglyMeasurable, lintegral_congr fun ω ↦
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le ω)),
        h1, ENNReal.toReal_one]
    rw [integral_sub (integrable_const (1 : ℝ)) (Integrable.of_bound
      hg_meas.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; linarith [hh_nonneg ω])),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      hg_eq1, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hh_nonneg hh_int).mp hh_zero] with ω hω
  change g ω = 1; rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le ω)),
    (sub_eq_zero.mp hω).symm, ENNReal.ofReal_one]

/-- Uniqueness of the annealed limiting velocity when it exists. -/
theorem eq_of_hasAnnealedLimitingVelocity {d : ℕ} {μ : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv₁ : HasAnnealedLimitingVelocity μ E hE v₁)
    (hv₂ : HasAnnealedLimitingVelocity μ E hE v₂) : v₁ = v₂ := by
  by_contra hne
  have hdisj : Disjoint ((Set.univ : Set (EnvSpace d)) ×ˢ rwreVelocityEvent d v₁)
      ((Set.univ : Set (EnvSpace d)) ×ˢ rwreVelocityEvent d v₂) := by
    rw [Set.disjoint_left]; rintro ⟨_, X⟩ ⟨_, hX₁⟩ ⟨_, hX₂⟩; exact hne (tendsto_nhds_unique hX₁ hX₂)
  have hunion := measure_union (μ := annealedJointLaw μ E hE 0) hdisj
    (MeasurableSet.univ.prod (measurableSet_rwreVelocityEvent d v₂))
  rw [hv₁, hv₂, show (1 : ℝ≥0∞) + 1 = 2 by norm_num] at hunion
  exact not_le_of_gt (by norm_num : (1 : ℝ≥0∞) < 2) (hunion ▸ prob_le_one)

/-- Directional escape with annealed probability $1$ when $\langle v, \ell\rangle > 0$. -/
theorem annealedJointLaw_directionalEscape_eq_one_of_inner_pos {d : ℕ} {μ : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    {v ℓ : EuclideanSpace ℝ (Fin d)} (hv : HasAnnealedLimitingVelocity μ E hE v)
    (hpos : 0 < inner ℝ v ℓ) :
    annealedJointLaw μ E hE 0 (Set.univ ×ˢ rwreDirectionalEscapeEvent d ℓ) = 1 := by
  have hsub : (Set.univ : Set (EnvSpace d)) ×ˢ rwreVelocityEvent d v ⊆
      (Set.univ : Set (EnvSpace d)) ×ˢ rwreDirectionalEscapeEvent d ℓ := by
    rintro ⟨_, X⟩ ⟨_, hX⟩; refine ⟨Set.mem_univ _, ?_⟩
    let Y (n : ℕ) : EuclideanSpace ℝ (Fin d) := toLp 2 fun i : Fin d ↦ (X n i : ℝ)
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * inner ℝ (Y n) ℓ) atTop (𝓝 (inner ℝ v ℓ)) :=
      (((Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := ℓ))).tendsto v).comp
        hX).congr fun n ↦ by simp [Function.comp_apply, Y, inner_smul_left]
    have hev : ∀ᶠ n : ℕ in atTop, (inner ℝ v ℓ / 2) * (n : ℝ) ≤ inner ℝ (Y n) ℓ := by
      filter_upwards [(tendsto_order.mp hlim).1 (inner ℝ v ℓ / 2) (by linarith),
        Filter.eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      calc (inner ℝ v ℓ / 2) * (n : ℝ) ≤ ((n : ℝ)⁻¹ * inner ℝ (Y n) ℓ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hn.le hn_pos.le
        _ = inner ℝ (Y n) ℓ := by field_simp [hn_pos.ne']
    exact tendsto_atTop_mono' atTop hev
      (Filter.Tendsto.const_mul_atTop (half_pos hpos) tendsto_natCast_atTop_atTop)
  exact le_antisymm prob_le_one (hv ▸ measure_mono hsub)

/-- Directional escape with annealed probability $0$ when $\langle v, \ell\rangle < 0$. -/
theorem annealedJointLaw_directionalEscape_eq_zero_of_inner_neg {d : ℕ} {μ : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] {E : TransitionSimplex d → TransitionSimplex d} (hE : Measurable E)
    {v ℓ : EuclideanSpace ℝ (Fin d)} (hv : HasAnnealedLimitingVelocity μ E hE v)
    (hneg : inner ℝ v ℓ < 0) :
    annealedJointLaw μ E hE 0 (Set.univ ×ˢ rwreDirectionalEscapeEvent d ℓ) = 0 := by
  have hone := annealedJointLaw_directionalEscape_eq_one_of_inner_pos hE hv
    (by rw [inner_neg_right]; linarith : 0 < inner ℝ v (-ℓ))
  have hdisj : Disjoint ((Set.univ : Set (EnvSpace d)) ×ˢ rwreDirectionalEscapeEvent d ℓ)
      ((Set.univ : Set (EnvSpace d)) ×ˢ rwreDirectionalEscapeEvent d (-ℓ)) := by
    rw [Set.disjoint_left]; rintro ⟨_, X⟩ ⟨_, hX1⟩ ⟨_, hX2⟩
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hX1 1
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hX2 1
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _); have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    simp only [inner_neg_right] at h2; linarith
  exact measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj) (by
    rw [measure_compl (MeasurableSet.univ.prod (measurableSet_rwreDirectionalEscapeEvent d (-ℓ)))
      (measure_ne_top _ _), measure_univ, hone, tsub_self])

/-! ### 4. Concrete Multi-Dimensional Stationary Ergodic Witness -/

private theorem exists_kozlov_stationary_ergodic_witness (d : ℕ) :
    ∃ (μ lam : Measure (EnvSpace d)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure lam),
      IsShiftErgodic μ ∧ IsEllipticEnvOn μ id ∧ envViewKernel id measurable_id ∘ₘ lam = lam ∧
        lam ≪ μ ∧ MeasureTheory.MutuallyAbsolutelyContinuous lam μ ∧
        Ergodic trajShift ((envChainLawOfMeasure lam id measurable_id).map Prod.snd) ∧
        Ergodic trajShift
          (((envChainLawOfMeasure lam id measurable_id).map Prod.snd).map (localProjTraj d)) := by
  let ω₀ : EnvSpace d := fun _ ↦ uniformTransitionSimplex d; let μ := Measure.dirac ω₀
  have hμ_erg : IsShiftErgodic μ :=
    ⟨fun x ↦ by rw [Measure.map_dirac' (measurable_envShift x) ω₀]; rfl,
     fun A hA _ ↦ by by_cases hω : ω₀ ∈ A <;> simp [μ, Measure.dirac_apply' _ hA, hω]⟩
  have hell : IsEllipticEnvOn μ id := by
    rw [isEllipticEnvOn_iff, ae_dirac_iff (by
      rw [show {ω : EnvSpace d | ∀ x (k : Fin (2 * d + 1)), k ≠ 0 → 0 < (id (ω x)).1 k} =
          ⋂ (x : Fin d → ℤ) (k : Fin (2 * d + 1)) (_ : k ≠ 0), {ω : EnvSpace d | 0 < (ω x).1 k}
          by ext ω; simp]
      exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun k ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const
          ((measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_pi_apply x))))]
    exact fun _ _ _ ↦ show (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ)⁻¹ by positivity
  have hinv : envViewKernel id measurable_id ∘ₘ μ = μ := by
    ext s hs; rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, lintegral_dirac,
      envViewKernel_apply, finset_sum_measure_apply' _ hs]
    simp_rw [show ∀ x : Fin d → ℤ, envShift x ω₀ = ω₀ from fun _ ↦ rfl, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (id (ω₀ 0)).nonneg k),
      (id (ω₀ 0)).sum_eq_one, ENNReal.ofReal_one, one_mul]
    by_cases hω : ω₀ ∈ s <;> simp [μ, Measure.dirac_apply' _ hs, hω]
  have hac := Measure.AbsolutelyContinuous.rfl (μ := μ)
  exact ⟨μ, μ, Measure.dirac.isProbabilityMeasure, Measure.dirac.isProbabilityMeasure, hμ_erg, hell,
    hinv, hac,
    mutuallyAbsolutelyContinuous_of_envViewKernel_invariant hμ_erg measurable_id hell hinv hac,
    ergodic_shift_envChainLawOfMeasure hμ_erg measurable_id hell hinv hac,
    ergodic_shift_localProcess hμ_erg measurable_id hell hinv hac⟩

end PaperLib.ProbabilityTheory
