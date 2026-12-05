module

public import PaperLib.Dynamics.InfiniteDimensional.CompleteTrajectory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Determining Observers, Foias–Prodi Estimates, and Continuous Data Assimilation

Dissipative partial differential equations exhibit asymptotically finite-dimensional behavior in the
sense of Foias and Prodi: whenever two forward trajectories agree asymptotically on a coarse
observation map, a finite family of continuous linear functionals, or a Type-I approximating
interpolant, their full states synchronize as $t \to +\infty$. Coupling the coarse interpolant
discrepancy into an auxiliary evolution with gain $\mu$ yields the Azouani–Olson–Titi continuous
data assimilation (feedback nudging) algorithm, synchronizing exponentially in the noise-free regime
and up to an explicit noise floor under bounded measurement error.

## Main declarations

- `Dynamics.Semigroup.IsDeterminingObserver`, `Dynamics.Semigroup.IsDeterminingFunctionalFamily`,
  `Dynamics.Semigroup.functionalFamilyEval`, `Dynamics.Semigroup.IsTypeOneInterpolant`.
- `Dynamics.Semigroup.isDeterminingFunctionalFamily_iff_isDeterminingObserver_functionalFamilyEval`,
  `Dynamics.Semigroup.IsDeterminingObserver.injOn_stationarySet_inter`,
  `Dynamics.Semigroup.tendsto_zero_of_le_mul_add`,
  `Dynamics.Semigroup.isDeterminingObserver_of_foiasProdi`,
  `Dynamics.Semigroup.eq_of_isCompleteTrajectory_of_foiasProdi`.
- `Dynamics.Semigroup.le_exp_neg_mul_add_one_sub_of_hasDerivAt`,
  `Dynamics.Semigroup.foiasProdi_deriv_add_le`,
  `Dynamics.Semigroup.tendsto_norm_zero_of_foiasProdi_energy`,
  `Dynamics.Semigroup.norm_sq_le_of_aot_nudging`, `Dynamics.Semigroup.tendsto_zero_of_aot_nudging`,
  `Dynamics.Semigroup.norm_sq_le_of_aot_nudging_noisy`.
- `Dynamics.Semigroup.planarSaddleFlow`, `Dynamics.Semigroup.euclideanLowModeProj`,
  `Dynamics.Semigroup.planarNudgedField`, `Dynamics.Semigroup.planarNudgedSol`,
  `Dynamics.Semigroup.isDeterminingObserver_fst_planarSaddleFlow`,
  `Dynamics.Semigroup.not_isDeterminingObserver_snd_planarSaddleFlow`,
  `Dynamics.Semigroup.tendsto_zero_of_hasDerivAt_planarNudgedField_two`,
  `Dynamics.Semigroup.not_tendsto_planarNudgedSol_zero_e0`.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Determining observers and stationary-point injectivity -/

section DeterminingObservers
open Set Filter Topology
variable {H Y Z : Type*} [PseudoMetricSpace H] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- An observation map $L : H \to Y$ between pseudometric spaces is a determining observer for
$S : \mathbb{R} \to H \to H$ on $B \subseteq H$ if
$\lim_{t \to +\infty} d_Y(L(S_t x), L(S_t y)) = 0$ implies
$\lim_{t \to +\infty} d(S_t x, S_t y) = 0$ for all $x, y \in B$. -/
def IsDeterminingObserver (S : ℝ → H → H) (B : Set H) (L : H → Y) : Prop :=
  ∀ ⦃x y : H⦄, x ∈ B → y ∈ B →
    Tendsto (fun t ↦ dist (L (S t x)) (L (S t y))) atTop (𝓝 0) →
      Tendsto (fun t ↦ dist (S t x) (S t y)) atTop (𝓝 0)

lemma isDeterminingObserver_def :
    IsDeterminingObserver (H := H) (Y := Y) = fun S B L ↦ ∀ ⦃x y : H⦄, x ∈ B → y ∈ B →
      Tendsto (fun t ↦ dist (L (S t x)) (L (S t y))) atTop (𝓝 0) →
        Tendsto (fun t ↦ dist (S t x) (S t y)) atTop (𝓝 0) := rfl

@[simp, grind =]
lemma isDeterminingObserver_iff {S : ℝ → H → H} {B : Set H} {L : H → Y} :
    IsDeterminingObserver S B L ↔ ∀ ⦃x y : H⦄, x ∈ B → y ∈ B →
      Tendsto (fun t ↦ dist (L (S t x)) (L (S t y))) atTop (𝓝 0) →
        Tendsto (fun t ↦ dist (S t x) (S t y)) atTop (𝓝 0) := Iff.rfl

lemma IsDeterminingObserver.tendsto_dist_zero {S : ℝ → H → H} {B : Set H} {L : H → Y}
    (hL : IsDeterminingObserver S B L) {x y : H} (hx : x ∈ B) (hy : y ∈ B)
    (hobs : Tendsto (fun t ↦ dist (L (S t x)) (L (S t y))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ dist (S t x) (S t y)) atTop (𝓝 0) := hL hx hy hobs

/-- Every observation map is vacuously a determining observer on $\emptyset$. -/
lemma isDeterminingObserver_empty (S : ℝ → H → H) (L : H → Y) :
    IsDeterminingObserver S (∅ : Set H) L := fun _ _ hx ↦ False.elim hx

/-- The identity map on $H$ is a determining observer on any $B \subseteq H$. -/
lemma isDeterminingObserver_id (S : ℝ → H → H) (B : Set H) :
    IsDeterminingObserver S B (id : H → H) := fun _ _ _ _ hobs ↦ hobs

/-- Subset monotonicity of `Dynamics.Semigroup.IsDeterminingObserver`. -/
lemma IsDeterminingObserver.mono {S : ℝ → H → H} {B₁ B₂ : Set H} {L : H → Y}
    (hL : IsDeterminingObserver S B₂ L) (hsub : B₁ ⊆ B₂) : IsDeterminingObserver S B₁ L :=
  fun _ _ hx hy ↦ hL (hsub hx) (hsub hy)

/-- Comparison principle: if $L_1$ is determining on $B$ and
$d_Y(L_1 u, L_1 v) \le C\,d_Z(L_2 u, L_2 v)$ for all $u, v \in H$, then $L_2$ is determining. -/
lemma IsDeterminingObserver.of_dist_le_mul {S : ℝ → H → H} {B : Set H} {L₁ : H → Y} {L₂ : H → Z}
    {C : ℝ} (hL₁ : IsDeterminingObserver S B L₁)
    (hle : ∀ u v : H, dist (L₁ u) (L₁ v) ≤ C * dist (L₂ u) (L₂ v)) :
    IsDeterminingObserver S B L₂ := fun x y hx hy hobs ↦
  hL₁ hx hy (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hobs.const_mul C) (fun _ ↦ dist_nonneg) fun _ ↦ hle _ _)

/-- Every antilipschitz map $L : H \to Y$ is a determining observer on any $B \subseteq H$. -/
lemma _root_.AntilipschitzWith.isDeterminingObserver {K : NNReal} {L : H → Y}
    (hL : AntilipschitzWith K L) (S : ℝ → H → H) (B : Set H) : IsDeterminingObserver S B L :=
  (isDeterminingObserver_id S B).of_dist_le_mul fun u v ↦ hL.le_mul_dist u v

/-- Congruence of `Dynamics.Semigroup.IsDeterminingObserver` on a forward-invariant set $B$. -/
lemma IsDeterminingObserver.congr {S : ℝ → H → H} {B : Set H} (hB : IsForwardInvariant S B)
    {L₁ L₂ : H → Y} (hL₁ : IsDeterminingObserver S B L₁) (heq : EqOn L₁ L₂ B) :
    IsDeterminingObserver S B L₂ := fun x y hx hy hobs ↦
  hL₁ hx hy (hobs.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [heq (IsForwardInvariant.mem_of_mem hB ht hx),
      heq (IsForwardInvariant.mem_of_mem hB ht hy)]))

end DeterminingObservers

section MetricDeterminingObservers
open Set Filter Topology
variable {H Y : Type*} [MetricSpace H] [PseudoMetricSpace Y]

/-- **Stationary-point injectivity**: on a metric space $H$, any determining observer $L : H \to Y$
for $S$ on $B \subseteq H$ is injective on $\mathcal{E}(S) \cap B$. -/
theorem IsDeterminingObserver.injOn_stationarySet_inter {S : ℝ → H → H} {B : Set H} {L : H → Y}
    (hL : IsDeterminingObserver S B L) : InjOn L (stationarySet S ∩ B) := by
  rintro x ⟨hxS, hxB⟩ y ⟨hyS, hyB⟩ hxy
  rw [mem_stationarySet_iff, isStationaryPoint_iff] at hxS hyS
  have hobs : Tendsto (fun t ↦ dist (L (S t x)) (L (S t y))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [hxS ht, hyS ht, hxy, dist_self])
  have hstate : Tendsto (fun _ : ℝ ↦ dist x y) atTop (𝓝 0) :=
    (hL.tendsto_dist_zero hxB hyB hobs).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [hxS ht, hyS ht])
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hstate)

/-- Non-tautology witness: on any nontrivial metric space $H$ and nonempty pseudometric space $Y$,
a constant map is not a determining observer for the identity dynamics on `Set.univ`. -/
theorem exists_not_isDeterminingObserver [Nontrivial H] [Nonempty Y] :
    ∃ L : H → Y, ¬ IsDeterminingObserver (fun _ : ℝ ↦ (id : H → H)) univ L := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩; rcases ‹Nonempty Y› with ⟨y₀⟩
  exact ⟨fun _ ↦ y₀, fun hL ↦ hxy (hL.injOn_stationarySet_inter
    ⟨isStationaryPoint_iff.mpr fun _ _ ↦ rfl, mem_univ x⟩
    ⟨isStationaryPoint_iff.mpr fun _ _ ↦ rfl, mem_univ y⟩ rfl)⟩

end MetricDeterminingObservers

/-! ### Determining families of functionals and finite evaluation equivalence -/

section DeterminingFunctionalFamilies
open Set Filter Topology
variable {H ι κ : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A family $(\ell_i)_{i \in \iota}$ in $H \to_L \mathbb{R}$ on a real seminormed space $H$ is a
determining family of functionals for $S$ on $B \subseteq H$ if
$(\forall i,\; \lim_{t \to +\infty} |\ell_i(S_t x) - \ell_i(S_t y)| = 0)$ implies
$\lim_{t \to +\infty} \|S_t x - S_t y\| = 0$ for all $x, y \in B$. -/
def IsDeterminingFunctionalFamily (S : ℝ → H → H) (B : Set H) (ℓ : ι → H →L[ℝ] ℝ) : Prop :=
  ∀ ⦃x y : H⦄, x ∈ B → y ∈ B →
    (∀ i : ι, Tendsto (fun t ↦ |ℓ i (S t x) - ℓ i (S t y)|) atTop (𝓝 0)) →
      Tendsto (fun t ↦ ‖S t x - S t y‖) atTop (𝓝 0)

lemma isDeterminingFunctionalFamily_def :
    IsDeterminingFunctionalFamily (H := H) (ι := ι) = fun S B ℓ ↦ ∀ ⦃x y : H⦄, x ∈ B → y ∈ B →
      (∀ i : ι, Tendsto (fun t ↦ |ℓ i (S t x) - ℓ i (S t y)|) atTop (𝓝 0)) →
        Tendsto (fun t ↦ ‖S t x - S t y‖) atTop (𝓝 0) := rfl

@[simp, grind =]
lemma isDeterminingFunctionalFamily_iff {S : ℝ → H → H} {B : Set H} {ℓ : ι → H →L[ℝ] ℝ} :
    IsDeterminingFunctionalFamily S B ℓ ↔ ∀ ⦃x y : H⦄, x ∈ B → y ∈ B →
      (∀ i : ι, Tendsto (fun t ↦ |ℓ i (S t x) - ℓ i (S t y)|) atTop (𝓝 0)) →
        Tendsto (fun t ↦ ‖S t x - S t y‖) atTop (𝓝 0) := Iff.rfl

lemma IsDeterminingFunctionalFamily.tendsto_norm_sub_zero {S : ℝ → H → H} {B : Set H}
    {ℓ : ι → H →L[ℝ] ℝ} (hℓ : IsDeterminingFunctionalFamily S B ℓ) {x y : H}
    (hx : x ∈ B) (hy : y ∈ B)
    (hobs : ∀ i : ι, Tendsto (fun t ↦ |ℓ i (S t x) - ℓ i (S t y)|) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖S t x - S t y‖) atTop (𝓝 0) := hℓ hx hy hobs

/-- Every functional family is vacuously determining on $\emptyset$. -/
lemma isDeterminingFunctionalFamily_empty (S : ℝ → H → H) (ℓ : ι → H →L[ℝ] ℝ) :
    IsDeterminingFunctionalFamily S (∅ : Set H) ℓ := fun _ _ hx ↦ False.elim hx

/-- Subset monotonicity of `Dynamics.Semigroup.IsDeterminingFunctionalFamily`. -/
lemma IsDeterminingFunctionalFamily.mono {S : ℝ → H → H} {B₁ B₂ : Set H} {ℓ : ι → H →L[ℝ] ℝ}
    (hℓ : IsDeterminingFunctionalFamily S B₂ ℓ) (hsub : B₁ ⊆ B₂) :
    IsDeterminingFunctionalFamily S B₁ ℓ := fun _ _ hx hy ↦ hℓ (hsub hx) (hsub hy)

/-- If a subfamily $\ell \circ f$ is determining on $B$, then $\ell$ is determining on $B$. -/
lemma IsDeterminingFunctionalFamily.of_comp {S : ℝ → H → H} {B : Set H} {ℓ : κ → H →L[ℝ] ℝ}
    (f : ι → κ) (h : IsDeterminingFunctionalFamily S B (ℓ ∘ f)) :
    IsDeterminingFunctionalFamily S B ℓ := fun _ _ hx hy hobs ↦ h hx hy fun i ↦ hobs (f i)

/-- Reindexing invariance of `IsDeterminingFunctionalFamily` along an index equivalence. -/
theorem isDeterminingFunctionalFamily_comp_equiv_iff {S : ℝ → H → H} {B : Set H}
    {ℓ : κ → H →L[ℝ] ℝ} (e : ι ≃ κ) :
    IsDeterminingFunctionalFamily S B (ℓ ∘ e) ↔ IsDeterminingFunctionalFamily S B ℓ :=
  ⟨fun h _ _ hx hy hobs ↦ h hx hy fun i ↦ hobs (e i),
    fun h _ _ hx hy hobs ↦ h hx hy fun k ↦ by simpa using hobs (e.symm k)⟩

/-- Coordinate evaluation map $L_{\mathcal{F}} : H \to \mathbb{R}^\iota$,
$L_{\mathcal{F}}(x)_i = \ell_i(x)$. -/
def functionalFamilyEval (ℓ : ι → H →L[ℝ] ℝ) (x : H) (i : ι) : ℝ := ℓ i x

lemma functionalFamilyEval_def (ℓ : ι → H →L[ℝ] ℝ) : functionalFamilyEval ℓ = fun x i ↦ ℓ i x := rfl

@[simp, grind =]
lemma functionalFamilyEval_apply (ℓ : ι → H →L[ℝ] ℝ) (x : H) (i : ι) :
    functionalFamilyEval ℓ x i = ℓ i x := rfl

@[simp] lemma functionalFamilyEval_zero (ℓ : ι → H →L[ℝ] ℝ) :
    functionalFamilyEval ℓ 0 = 0 := funext fun i ↦ map_zero (ℓ i)

@[simp] lemma functionalFamilyEval_add (ℓ : ι → H →L[ℝ] ℝ) (x y : H) :
    functionalFamilyEval ℓ (x + y) = functionalFamilyEval ℓ x + functionalFamilyEval ℓ y :=
  funext fun i ↦ map_add (ℓ i) x y

@[simp] lemma functionalFamilyEval_sub (ℓ : ι → H →L[ℝ] ℝ) (x y : H) :
    functionalFamilyEval ℓ (x - y) = functionalFamilyEval ℓ x - functionalFamilyEval ℓ y :=
  funext fun i ↦ map_sub (ℓ i) x y

@[simp] lemma functionalFamilyEval_smul (ℓ : ι → H →L[ℝ] ℝ) (c : ℝ) (x : H) :
    functionalFamilyEval ℓ (c • x) = c • functionalFamilyEval ℓ x :=
  funext fun i ↦ map_smul (ℓ i) c x

/-- **Finite functional-family equivalence**: when $\iota$ is finite and $\mathbb{R}^\iota$ carries
the supremum norm, $(\ell_i)_{i \in \iota}$ is a determining family of functionals for $S$ on $B$
iff $L_{\mathcal{F}} : H \to \mathbb{R}^\iota$ is a determining observer for $S$ on $B$. -/
theorem isDeterminingFunctionalFamily_iff_isDeterminingObserver_functionalFamilyEval [Fintype ι]
    {S : ℝ → H → H} {B : Set H} {ℓ : ι → H →L[ℝ] ℝ} :
    IsDeterminingFunctionalFamily S B ℓ ↔
      IsDeterminingObserver S B (functionalFamilyEval ℓ) := by
  have hobs_iff : ∀ x y : H,
      (∀ i : ι, Tendsto (fun t ↦ |ℓ i (S t x) - ℓ i (S t y)|) atTop (𝓝 0)) ↔
        Tendsto (fun t ↦ dist (functionalFamilyEval ℓ (S t x)) (functionalFamilyEval ℓ (S t y)))
          atTop (𝓝 0) := fun x y ↦
    (forall_congr' fun i ↦ by
        simpa only [Real.norm_eq_abs] using
          (tendsto_zero_iff_norm_tendsto_zero (f := fun t ↦ ℓ i (S t x) - ℓ i (S t y))).symm).trans
      (tendsto_pi_nhds.symm.trans
        (by simp_rw [dist_eq_norm]; exact tendsto_zero_iff_norm_tendsto_zero))
  simp only [isDeterminingFunctionalFamily_iff, isDeterminingObserver_iff]
  refine forall₂_congr fun x y ↦ forall₂_congr fun _ _ ↦ imp_congr (hobs_iff x y) ?_
  simp_rw [dist_eq_norm]

end DeterminingFunctionalFamilies

section NormedDeterminingFunctionalFamilies
open Set Filter Topology
variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Positive witness: for $\gamma > 0$, any family of continuous linear functionals on $H$ is
determining for `PaperLib.Dynamics.Semigroup.expContractionFlow` on any $B \subseteq H$. -/
theorem isDeterminingFunctionalFamily_expContractionFlow {γ : ℝ} (hγ : 0 < γ) (B : Set H)
    (ℓ : ι → H →L[ℝ] ℝ) : IsDeterminingFunctionalFamily (expContractionFlow γ) B ℓ :=
  fun x y _ _ _ ↦ by
    have heq : (fun t ↦ ‖expContractionFlow γ t x - expContractionFlow γ t y‖) =
        fun t ↦ ‖x - y‖ * Real.exp (-γ * t) := by
      ext t; rw [← dist_eq_norm, dist_expContractionFlow, dist_eq_norm, mul_comm]
    rw [heq]; exact tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ ‖x - y‖

/-- Non-tautology witness: on any nontrivial real normed space $H$, the zero functional family is
not determining for the stationary identity dynamics on `Set.univ`. -/
theorem exists_not_isDeterminingFunctionalFamily [Nontrivial H] :
    ∃ ℓ : ι → H →L[ℝ] ℝ, ¬ IsDeterminingFunctionalFamily (fun _ : ℝ ↦ (id : H → H)) univ ℓ := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  refine ⟨fun _ ↦ 0, fun hℓ ↦ hxy ?_⟩
  have hlim := hℓ (mem_univ x) (mem_univ y) fun _ ↦ by simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim))

end NormedDeterminingFunctionalFamilies

/-! ### Type-I approximating interpolants -/

section TypeOneInterpolants
variable {H : Type*} [SeminormedAddCommGroup H]

/-- An operator $I_h : H \to H$ on a seminormed group is a Type-I approximating interpolant
relative to $(D, c_h)$ if $c_h \ge 0$ and $\|w - I_h(w)\| \le c_h\,D(w)$ for all $w \in H$. -/
def IsTypeOneInterpolant (D : H → ℝ) (c_h : ℝ) (I_h : H → H) : Prop :=
  0 ≤ c_h ∧ ∀ w : H, ‖w - I_h w‖ ≤ c_h * D w

lemma isTypeOneInterpolant_def :
    IsTypeOneInterpolant (H := H) = fun D c_h I_h ↦ 0 ≤ c_h ∧ ∀ w : H, ‖w - I_h w‖ ≤ c_h * D w :=
  rfl

@[simp, grind =]
lemma isTypeOneInterpolant_iff {D : H → ℝ} {c_h : ℝ} {I_h : H → H} :
    IsTypeOneInterpolant D c_h I_h ↔ 0 ≤ c_h ∧ ∀ w : H, ‖w - I_h w‖ ≤ c_h * D w := Iff.rfl

lemma IsTypeOneInterpolant.nonneg {D : H → ℝ} {c_h : ℝ} {I_h : H → H}
    (hI : IsTypeOneInterpolant D c_h I_h) : 0 ≤ c_h := hI.1

lemma IsTypeOneInterpolant.norm_sub_le {D : H → ℝ} {c_h : ℝ} {I_h : H → H}
    (hI : IsTypeOneInterpolant D c_h I_h) (w : H) : ‖w - I_h w‖ ≤ c_h * D w := hI.2 w

/-- Squared approximation bound $\|w - I_h(w)\|^2 \le c_h^2\,D(w)^2$ for a Type-I interpolant. -/
lemma IsTypeOneInterpolant.norm_sub_sq_le {D : H → ℝ} {c_h : ℝ} {I_h : H → H}
    (hI : IsTypeOneInterpolant D c_h I_h) (w : H) : ‖w - I_h w‖ ^ 2 ≤ c_h ^ 2 * D w ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (hI.norm_sub_le w) 2).trans_eq (mul_pow c_h (D w) 2)

lemma IsTypeOneInterpolant.apply_nonneg_of_pos {D : H → ℝ} {c_h : ℝ} {I_h : H → H}
    (hI : IsTypeOneInterpolant D c_h I_h) (hc : 0 < c_h) (w : H) : 0 ≤ D w :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hI.norm_sub_le w)) hc

/-- Quadratic norm splitting bound $\|w\|^2 \le 2 c_h^2 D(w)^2 + 2\|I_h(w)\|^2$ for any Type-I
approximating interpolant $I_h$. -/
lemma IsTypeOneInterpolant.norm_sq_le {D : H → ℝ} {c_h : ℝ} {I_h : H → H}
    (hI : IsTypeOneInterpolant D c_h I_h) (w : H) :
    ‖w‖ ^ 2 ≤ 2 * c_h ^ 2 * D w ^ 2 + 2 * ‖I_h w‖ ^ 2 := by
  have htri : ‖w‖ ≤ ‖w - I_h w‖ + ‖I_h w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - I_h w) (I_h w)
  have hsq : ‖w‖ ^ 2 ≤ (‖w - I_h w‖ + ‖I_h w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) htri 2
  nlinarith [sq_nonneg (‖w - I_h w‖ - ‖I_h w‖), hI.norm_sub_sq_le w]

/-- The identity map is a Type-I approximating interpolant with constant $c_h = 0$ for any $D$. -/
lemma isTypeOneInterpolant_id_zero (D : H → ℝ) : IsTypeOneInterpolant D 0 (id : H → H) :=
  ⟨le_rfl, fun w ↦ by simp⟩

/-- The zero operator is a Type-I approximating interpolant relative to `(norm, 1)`. -/
lemma isTypeOneInterpolant_zero_map :
    IsTypeOneInterpolant (norm : H → ℝ) 1 (fun _ : H ↦ (0 : H)) := ⟨zero_le_one, fun w ↦ by simp⟩

lemma IsTypeOneInterpolant.mono_const {D : H → ℝ} {c₁ c₂ : ℝ} {I_h : H → H}
    (hI : IsTypeOneInterpolant D c₁ I_h) (hc : c₁ ≤ c₂) (hD : ∀ w : H, 0 ≤ D w) :
    IsTypeOneInterpolant D c₂ I_h :=
  ⟨hI.nonneg.trans hc, fun w ↦ (hI.norm_sub_le w).trans (mul_le_mul_of_nonneg_right hc (hD w))⟩

end TypeOneInterpolants

section NormedTypeOneInterpolants
variable {H : Type*} [NormedAddCommGroup H]

/-- Non-tautology witness: on any nontrivial normed group $H$, the zero operator is not a Type-I
approximating interpolant relative to `(norm, 1 / 2)`. -/
theorem exists_not_isTypeOneInterpolant [Nontrivial H] :
    ∃ I_h : H → H, ¬ IsTypeOneInterpolant (norm : H → ℝ) (1 / 2) I_h := by
  rcases exists_ne (0 : H) with ⟨v, hv⟩; refine ⟨fun _ ↦ 0, fun hI ↦ ?_⟩
  have hle := hI.norm_sub_le v; rw [sub_zero] at hle; linarith [norm_pos_iff.mpr hv]

end NormedTypeOneInterpolants

/-! ### Perturbed geometric decay, semiflow Foias–Prodi determination, and trajectory rigidity -/

section FoiasProdiDetermination
open Set Filter Topology Bornology

/-- **Perturbed geometric decay**: if real sequences $(a_n)_{n \in \mathbb{N}}$ and
$(e_n)_{n \in \mathbb{N}}$ satisfy $0 \le a_n$ and $a_{n + 1} \le q\,a_n + e_n$ for all
$n \in \mathbb{N}$ with $q < 1$ and $\lim_{n \to \infty} e_n = 0$, then
$\lim_{n \to \infty} a_n = 0$. -/
theorem tendsto_zero_of_le_mul_add {a e : ℕ → ℝ} {q : ℝ}
    (ha : ∀ n : ℕ, 0 ≤ a n) (hstep : ∀ n : ℕ, a (n + 1) ≤ q * a n + e n)
    (hq : q < 1) (he : Tendsto e atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  let r : ℝ := max q 0
  have hr0 : 0 ≤ r := le_max_right q 0
  have hr1 : r < 1 := max_lt hq zero_lt_one
  have hstep_r : ∀ n : ℕ, a (n + 1) ≤ r * a n + e n := fun n ↦ by
    linarith [hstep n, mul_le_mul_of_nonneg_right (le_max_left q 0) (ha n)]
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases (Metric.tendsto_atTop.mp he) ((1 - r) / 2 * ε) (mul_pos (by linarith) hε) with ⟨N, hN⟩
  have he_le : ∀ m ≥ N, e m ≤ (1 - r) / 2 * ε := fun m hm ↦ by
    have hm' := hN m hm; rw [Real.dist_eq, sub_zero] at hm'; exact (le_abs_self (e m)).trans hm'.le
  have hind : ∀ k : ℕ, a (N + k) ≤ r ^ k * a N + (1 - r ^ k) * (ε / 2) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a (N + (k + 1)) ≤ r * a (N + k) + e (N + k) := by
        simpa only [Nat.add_assoc] using hstep_r (N + k)
      calc
        a (N + (k + 1)) ≤ r * (r ^ k * a N + (1 - r ^ k) * (ε / 2)) + (1 - r) / 2 * ε := by
          linarith [mul_le_mul_of_nonneg_left ih hr0, he_le (N + k) (Nat.le_add_right N k)]
        _ = r ^ (k + 1) * a N + (1 - r ^ (k + 1)) * (ε / 2) := by ring
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k * a N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (a N)
  rcases (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε) with ⟨K, hK⟩
  refine ⟨N + K, fun n hn ↦ ?_⟩
  have hk_bound : r ^ (n - N) * a N < ε / 2 := by
    have hk' := hK (n - N) (Nat.le_sub_of_add_le' hn)
    rw [Real.dist_eq, sub_zero] at hk'; exact (le_abs_self _).trans_lt hk'
  have hbound := hind (n - N); rw [Nat.add_sub_of_le (le_trans (Nat.le_add_right N K) hn)] at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]; nlinarith [pow_nonneg hr0 (n - N)]

section SemiflowFoiasProdi
variable {H Y : Type*} [PseudoMetricSpace H] [PseudoMetricSpace Y]

/-- **Semiflow Foias–Prodi determination theorem**: suppose $S_{t + s}(x) = S_t(S_s(x))$ for all
$t, s \ge 0$ and $x \in H$, $B \subseteq H$ is forward-invariant under $S$, $T > 0$, $q < 1$, and
for all $x, y \in B$: (1) $d(S_\tau x, S_\tau y) \le M\,d(x, y) + C\,d_Y(L(S_\tau x), L(S_\tau y))$
for $\tau \in [0, T]$; and (2) for every $\delta > 0$, some $\tau \in [0, T]$ satisfies
$d(S_T x, S_T y) \le q\,d(x, y) + C\,d_Y(L(S_\tau x), L(S_\tau y)) + \delta$. Then $L$ is a
determining observer for $S$ on $B$. -/
theorem isDeterminingObserver_of_foiasProdi {S : ℝ → H → H} {B : Set H} {L : H → Y} {T q C M : ℝ}
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (hB : IsForwardInvariant S B) (hT : 0 < T) (hq : q < 1)
    (hcont : ∀ x ∈ B, ∀ y ∈ B, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      dist (S τ x) (S τ y) ≤ M * dist x y + C * dist (L (S τ x)) (L (S τ y)))
    (hstep : ∀ x ∈ B, ∀ y ∈ B, ∀ ⦃δ : ℝ⦄, 0 < δ → ∃ τ ∈ Icc 0 T,
      dist (S T x) (S T y) ≤ q * dist x y + C * dist (L (S τ x)) (L (S τ y)) + δ) :
    IsDeterminingObserver S B L := by
  intro x y hx hy hobs
  let xSeq : ℕ → H := fun n ↦ S ((n : ℝ) * T) x
  let ySeq : ℕ → H := fun n ↦ S ((n : ℝ) * T) y
  have hx_mem : ∀ n : ℕ, xSeq n ∈ B := fun n ↦
    IsForwardInvariant.mem_of_mem hB (mul_nonneg n.cast_nonneg hT.le) hx
  have hy_mem : ∀ n : ℕ, ySeq n ∈ B := fun n ↦
    IsForwardInvariant.mem_of_mem hB (mul_nonneg n.cast_nonneg hT.le) hy
  let a : ℕ → ℝ := fun n ↦ dist (xSeq n) (ySeq n)
  have hchoice : ∀ n : ℕ, ∃ τ ∈ Icc 0 T, dist (S T (xSeq n)) (S T (ySeq n)) ≤
      q * a n + C * dist (L (S τ (xSeq n))) (L (S τ (ySeq n))) + ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ hstep (xSeq n) (hx_mem n) (ySeq n) (hy_mem n) (inv_pos.mpr (by positivity))
  choose τ hτ_mem hτ_le using hchoice
  let e : ℕ → ℝ := fun n ↦
    C * dist (L (S (τ n + (n : ℝ) * T) x)) (L (S (τ n + (n : ℝ) * T) y)) + ((n : ℝ) + 1)⁻¹
  have ha_step : ∀ n : ℕ, a (n + 1) ≤ q * a n + e n := fun n ↦ by
    have hnn : 0 ≤ (n : ℝ) * T := mul_nonneg n.cast_nonneg hT.le
    have hsplit : ((n + 1 : ℕ) : ℝ) * T = T + (n : ℝ) * T := by push_cast; ring
    have h := hτ_le n
    rw [← hadd hT.le hnn x, ← hadd hT.le hnn y, ← hsplit,
      ← hadd (hτ_mem n).1 hnn x, ← hadd (hτ_mem n).1 hnn y] at h
    dsimp only [a, xSeq, ySeq, e] at h ⊢; linarith
  have htime_atTop : Tendsto (fun n : ℕ ↦ τ n + (n : ℝ) * T) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [(hτ_mem n).1])
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have he : Tendsto e atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n : ℕ ↦
        dist (L (S (τ n + (n : ℝ) * T) x)) (L (S (τ n + (n : ℝ) * T) y))) atTop (𝓝 0) :=
      hobs.comp htime_atTop
    simpa only [e, mul_zero, add_zero] using (hcomp.const_mul C).add hinv
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_add (fun _ ↦ dist_nonneg) ha_step hq he
  have hfloor_atTop : Tendsto (fun t : ℝ ↦ ⌊t / T⌋₊) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ by
      filter_upwards [eventually_ge_atTop ((N : ℝ) * T)] with t ht
      exact Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  have hupper : Tendsto (fun t : ℝ ↦ M * a ⌊t / T⌋₊ + C * dist (L (S t x)) (L (S t y)))
      atTop (𝓝 0) := by
    have ha_comp : Tendsto (fun t : ℝ ↦ a ⌊t / T⌋₊) atTop (𝓝 0) := ha_zero.comp hfloor_atTop
    simpa only [mul_zero, add_zero] using (ha_comp.const_mul M).add (hobs.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let n : ℕ := ⌊t / T⌋₊; let r : ℝ := t - (n : ℝ) * T
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)))
  have hrT : r ≤ T := by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hdecomp : t = r + (n : ℝ) * T := by ring
  have hxt : S t x = S r (xSeq n) := by
    conv_lhs => rw [hdecomp]; exact hadd hr0 (mul_nonneg n.cast_nonneg hT.le) x
  have hyt : S t y = S r (ySeq n) := by
    conv_lhs => rw [hdecomp]; exact hadd hr0 (mul_nonneg n.cast_nonneg hT.le) y
  simpa only [← hxt, ← hyt] using hcont (xSeq n) (hx_mem n) (ySeq n) (hy_mem n) ⟨hr0, hrT⟩

end SemiflowFoiasProdi

section CompleteTrajectoryRigidity
variable {H Y : Type*} [MetricSpace H] [PseudoMetricSpace Y]

/-- **Complete-trajectory Foias–Prodi rigidity**: on a metric space $H$, suppose $T \ge 0$, $q < 1$,
and for all $x, y \in B$ and $\delta > 0$ some $\tau \in [0, T]$ satisfies
$d(S_T x, S_T y) \le q\,d(x, y) + C\,d_Y(L(S_\tau x), L(S_\tau y)) + \delta$. Any two bounded
complete trajectories $\gamma_1, \gamma_2$ of $S$ in $B$ with $L \circ \gamma_1 = L \circ \gamma_2$
are equal. -/
theorem eq_of_isCompleteTrajectory_of_foiasProdi {S : ℝ → H → H} {B : Set H} {L : H → Y}
    {T q C : ℝ} (hT : 0 ≤ T) (hq : q < 1)
    (hstep : ∀ x ∈ B, ∀ y ∈ B, ∀ ⦃δ : ℝ⦄, 0 < δ → ∃ τ ∈ Icc 0 T,
      dist (S T x) (S T y) ≤ q * dist x y + C * dist (L (S τ x)) (L (S τ y)) + δ)
    {γ₁ γ₂ : ℝ → H} (hγ₁ : IsCompleteTrajectory S γ₁) (hγ₂ : IsCompleteTrajectory S γ₂)
    (hγ₁_bdd : IsBounded (range γ₁)) (hγ₂_bdd : IsBounded (range γ₂))
    (hγ₁_mem : range γ₁ ⊆ B) (hγ₂_mem : range γ₂ ⊆ B)
    (hL_eq : ∀ t : ℝ, L (γ₁ t) = L (γ₂ t)) : γ₁ = γ₂ := by
  let r : ℝ := max q 0
  have hr0 : 0 ≤ r := le_max_right q 0
  have hr1 : r < 1 := max_lt hq zero_lt_one
  have hone_step : ∀ u : ℝ, dist (γ₁ (u + T)) (γ₂ (u + T)) ≤ r * dist (γ₁ u) (γ₂ u) := fun u ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases hstep (γ₁ u) (hγ₁_mem ⟨u, rfl⟩) (γ₂ u) (hγ₂_mem ⟨u, rfl⟩) hδ with ⟨τ, hτ, hbound⟩
    rw [← hγ₁.map_add_apply u hT, ← hγ₂.map_add_apply u hT, ← hγ₁.map_add_apply u hτ.1,
      ← hγ₂.map_add_apply u hτ.1, hL_eq (u + τ), dist_self, mul_zero, add_zero] at hbound
    linarith [mul_le_mul_of_nonneg_right (le_max_left q 0) (dist_nonneg (x := γ₁ u) (y := γ₂ u))]
  have hgen : ∀ k : ℕ, ∀ u : ℝ, dist (γ₁ (u + (k : ℝ) * T)) (γ₂ (u + (k : ℝ) * T)) ≤
      r ^ k * dist (γ₁ u) (γ₂ u) := fun k ↦ by
    induction k with
    | zero => intro u; simp
    | succ k ihk =>
      intro u
      have hsplit : u + ((k + 1 : ℕ) : ℝ) * T = (u + T) + (k : ℝ) * T := by push_cast; ring
      calc
        dist (γ₁ (u + ((k + 1 : ℕ) : ℝ) * T)) (γ₂ (u + ((k + 1 : ℕ) : ℝ) * T)) =
            dist (γ₁ ((u + T) + (k : ℝ) * T)) (γ₂ ((u + T) + (k : ℝ) * T)) := by rw [hsplit]
        _ ≤ r ^ k * (r * dist (γ₁ u) (γ₂ u)) :=
          (ihk (u + T)).trans (mul_le_mul_of_nonneg_left (hone_step u) (pow_nonneg hr0 k))
        _ = r ^ (k + 1) * dist (γ₁ u) (γ₂ u) := by ring
  rcases Metric.isBounded_iff.mp (hγ₁_bdd.union hγ₂_bdd) with ⟨R, hR⟩
  have hdist_le : ∀ u : ℝ, dist (γ₁ u) (γ₂ u) ≤ R := fun u ↦
    hR (mem_union_left _ ⟨u, rfl⟩) (mem_union_right _ ⟨u, rfl⟩)
  funext s
  have hiter : ∀ n : ℕ, dist (γ₁ s) (γ₂ s) ≤ r ^ n * R := fun n ↦ by
    have hs_eq : (s - (n : ℝ) * T) + (n : ℝ) * T = s := sub_add_cancel _ _
    calc
      dist (γ₁ s) (γ₂ s) = dist (γ₁ ((s - (n : ℝ) * T) + (n : ℝ) * T))
          (γ₂ ((s - (n : ℝ) * T) + (n : ℝ) * T)) := by rw [hs_eq]
      _ ≤ r ^ n * R := (hgen n _).trans (mul_le_mul_of_nonneg_left (hdist_le _) (pow_nonneg hr0 n))
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const R
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim hiter) dist_nonneg)

end CompleteTrajectoryRigidity
end FoiasProdiDetermination

/-! ### Continuous-time Foias–Prodi decay and Azouani–Olson–Titi data assimilation -/

section ContinuousDataAssimilation
open Set Filter Topology

private lemma tendsto_exp_neg_mul_sub_mul_const {γ : ℝ} (hγ : 0 < γ) (t₀ C : ℝ) :
    Tendsto (fun t ↦ Real.exp (-γ * (t - t₀)) * C) atTop (𝓝 0) := by
  have heq : (fun t ↦ Real.exp (-γ * (t - t₀)) * C) =
      fun t ↦ (C * Real.exp (γ * t₀)) * Real.exp (-γ * t) :=
    funext fun t ↦ by rw [show -γ * (t - t₀) = γ * t₀ + -γ * t by ring, Real.exp_add]; ring
  rw [heq]; exact tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ _

private lemma tendsto_norm_zero_of_sq {H : Type*} [SeminormedAddCommGroup H] {w : ℝ → H}
    (hsq : Tendsto (fun t ↦ ‖w t‖ ^ 2) atTop (𝓝 0)) : Tendsto (fun t ↦ ‖w t‖) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma tendsto_zero_of_norm_sq_le_exp {H : Type*} [SeminormedAddCommGroup H] {w : ℝ → H}
    {γ t₀ : ℝ} (hγ : 0 < γ)
    (hle : ∀ ⦃t : ℝ⦄, t₀ ≤ t → ‖w t‖ ^ 2 ≤ Real.exp (-γ * (t - t₀)) * ‖w t₀‖ ^ 2) :
    Tendsto w atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_zero_of_sq ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_sub_mul_const hγ t₀ (‖w t₀‖ ^ 2))
    (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht; exact hle ht

/-- **Differential Gronwall decay lemma**: if $E : \mathbb{R} \to \mathbb{R}$ has derivative
$E'(s)$ at every $s \ge t_0$ satisfying $E'(s) + \gamma\,E(s) \le \gamma\,M$, then for all
$t \ge t_0$, $E(t) \le e^{-\gamma(t - t_0)} E(t_0) + \bigl(1 - e^{-\gamma(t - t_0)}\bigr) M$. -/
theorem le_exp_neg_mul_add_one_sub_of_hasDerivAt {E E' : ℝ → ℝ} {t₀ γ M : ℝ}
    (hderiv : ∀ s ≥ t₀, HasDerivAt E (E' s) s)
    (hineq : ∀ s ≥ t₀, E' s + γ * E s ≤ γ * M) {t : ℝ} (ht : t₀ ≤ t) :
    E t ≤ Real.exp (-γ * (t - t₀)) * E t₀ + (1 - Real.exp (-γ * (t - t₀))) * M := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (γ * (s - t₀)) * (E s - M)
  let g' : ℝ → ℝ := fun s ↦ Real.exp (γ * (s - t₀)) * (E' s + γ * E s - γ * M)
  have hg_deriv : ∀ s ≥ t₀, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (γ * (u - t₀)))
        (Real.exp (γ * (s - t₀)) * γ) s :=
      (((hasDerivAt_id' s).sub_const t₀).const_mul γ).exp.congr_deriv (by ring)
    exact (hexp.mul ((hderiv s hs).sub_const M)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [hineq s (interior_subset hs)])
  have hle : g t ≤ E t₀ - M := by simpa [g] using hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-γ * (t - t₀))).le
  have hcancel : Real.exp (-γ * (t - t₀)) * g t = E t - M := by
    dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]
    have hzero : -γ * (t - t₀) + γ * (t - t₀) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hcancel] at hmul; linarith

section ContinuousFoiasProdi
variable {H : Type*} [SeminormedAddCommGroup H]

/-- **Continuous-time Foias–Prodi differential inequality**: for a Type-I interpolant $I_h$
relative to $(D, c_h)$ with $c_h > 0$ and $\nu \ge 0$, $\frac{1}{2} E' + \nu D(w)^2 \le
\frac{\beta}{2}\|w\|^2$ implies $E' + (\nu c_h^{-2} - \beta)\|w\|^2 \le
\frac{2\nu}{c_h^2}\|I_h(w)\|^2$. -/
theorem foiasProdi_deriv_add_le {D : H → ℝ} {c_h ν β E'_t : ℝ} {I_h : H → H} {w_t : H}
    (hI : IsTypeOneInterpolant D c_h I_h) (hc : 0 < c_h) (hν : 0 ≤ ν)
    (hineq : 1 / 2 * E'_t + ν * D w_t ^ 2 ≤ β / 2 * ‖w_t‖ ^ 2) :
    E'_t + (ν / c_h ^ 2 - β) * ‖w_t‖ ^ 2 ≤ 2 * ν / c_h ^ 2 * ‖I_h w_t‖ ^ 2 := by
  have hc2 : 0 < c_h ^ 2 := sq_pos_of_pos hc
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hI.norm_sq_le w_t) hν) hc2.le
  have h2 : ν * ‖w_t‖ ^ 2 / c_h ^ 2 = ν / c_h ^ 2 * ‖w_t‖ ^ 2 := by ring
  have h3 : ν * (2 * c_h ^ 2 * D w_t ^ 2 + 2 * ‖I_h w_t‖ ^ 2) / c_h ^ 2 =
      2 * ν * D w_t ^ 2 + 2 * ν / c_h ^ 2 * ‖I_h w_t‖ ^ 2 := by field_simp [hc2.ne']
  linarith

/-- **Continuous-time Foias–Prodi synchronization**: for a Type-I interpolant $I_h$ relative to
$(D, c_h)$ with $c_h > 0$, $\nu \ge 0$, and $\beta c_h^2 < \nu$, if $t \mapsto \|w(t)\|^2$ has
derivative $E'(t)$ on $[t_0, \infty)$ satisfying $\frac{1}{2} E'(t) + \nu D(w(t))^2 \le
\frac{\beta}{2}\|w(t)\|^2$, then $\|I_h(w(t))\| \to 0$ implies $\|w(t)\| \to 0$. -/
theorem tendsto_norm_zero_of_foiasProdi_energy {D : H → ℝ} {c_h ν β t₀ : ℝ} {I_h : H → H}
    {w : ℝ → H} {E' : ℝ → ℝ} (hI : IsTypeOneInterpolant D c_h I_h) (hc : 0 < c_h)
    (hν : 0 ≤ ν) (hβ : β * c_h ^ 2 < ν)
    (hderiv : ∀ t ≥ t₀, HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (E' t) t)
    (hineq : ∀ t ≥ t₀, 1 / 2 * E' t + ν * D (w t) ^ 2 ≤ β / 2 * ‖w t‖ ^ 2)
    (hobs : Tendsto (fun t ↦ ‖I_h (w t)‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖w t‖) atTop (𝓝 0) := by
  let γ : ℝ := ν / c_h ^ 2 - β
  have hγ : 0 < γ := sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos hc)).mpr hβ)
  have hfp : ∀ t ≥ t₀, E' t + γ * ‖w t‖ ^ 2 ≤ 2 * ν / c_h ^ 2 * ‖I_h (w t)‖ ^ 2 :=
    fun t ht ↦ foiasProdi_deriv_add_le hI hc hν (hineq t ht)
  have hrhs : Tendsto (fun t ↦ 2 * ν / c_h ^ 2 * ‖I_h (w t)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hobs.pow 2).const_mul (2 * ν / c_h ^ 2)
  refine tendsto_norm_zero_of_sq (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
  rcases (Metric.tendsto_atTop.mp hrhs) (γ * (δ / 2)) (mul_pos hγ (half_pos hδ)) with ⟨T₁', hT₁'⟩
  let T₁ : ℝ := max t₀ T₁'
  have hT₁_t₀ : t₀ ≤ T₁ := le_max_left t₀ T₁'
  have hM_step : ∀ s ≥ T₁, E' s + γ * ‖w s‖ ^ 2 ≤ γ * (δ / 2) := fun s hs ↦ by
    have hdist := hT₁' s ((le_max_right t₀ T₁').trans hs); rw [Real.dist_eq, sub_zero] at hdist
    exact (hfp s (hT₁_t₀.trans hs)).trans ((le_abs_self _).trans hdist.le)
  rcases (Metric.tendsto_atTop.mp (tendsto_exp_neg_mul_sub_mul_const hγ T₁ (‖w T₁‖ ^ 2)))
      (δ / 2) (half_pos hδ) with ⟨T₂, hT₂⟩
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have hgron := le_exp_neg_mul_add_one_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (hT₁_t₀.trans hs)) hM_step ((le_max_left T₁ T₂).trans ht)
  have hexp_lt : Real.exp (-γ * (t - T₁)) * ‖w T₁‖ ^ 2 < δ / 2 := by
    have h := hT₂ t ((le_max_right T₁ T₂).trans ht)
    rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans_lt h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖w t‖)]
  nlinarith [Real.exp_pos (-γ * (t - T₁))]

end ContinuousFoiasProdi

section AzouaniOlsonTitiNudging
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Azouani–Olson–Titi interpolant absorption inequality**: for a Type-I interpolant $I_h$
relative to $(D, c_h)$ with $\mu \ge 0$ and $\mu c_h^2 \le 2\nu$,
$\frac{1}{2} E' + \nu D(w)^2 \le \frac{\beta}{2}\|w\|^2 - \mu\langle I_h(w) + \eta, w \rangle$
implies $E' + (\mu - \beta)\|w\|^2 \le -2\mu\langle \eta, w \rangle$. -/
theorem aot_deriv_add_le {D : H → ℝ} {c_h ν β μ E'_t : ℝ} {I_h : H → H} {w_t η_t : H}
    (hI : IsTypeOneInterpolant D c_h I_h) (hμ : 0 ≤ μ) (hμc : μ * c_h ^ 2 ≤ 2 * ν)
    (hineq : 1 / 2 * E'_t + ν * D w_t ^ 2 ≤
      β / 2 * ‖w_t‖ ^ 2 - μ * inner ℝ (I_h w_t + η_t) w_t) :
    E'_t + (μ - β) * ‖w_t‖ ^ 2 ≤ -2 * μ * inner ℝ η_t w_t := by
  have hinner_split : inner ℝ (I_h w_t + η_t) w_t =
      ‖w_t‖ ^ 2 - inner ℝ (w_t - I_h w_t) w_t + inner ℝ η_t w_t := by
    conv_lhs => rw [(sub_sub_cancel w_t (I_h w_t)).symm]
    rw [inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have hyoung : 2 * inner ℝ (w_t - I_h w_t) w_t ≤ ‖w_t - I_h w_t‖ ^ 2 + ‖w_t‖ ^ 2 := by
    have h0 : 0 ≤ ‖(w_t - I_h w_t) - w_t‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0; linarith
  have hμ_young : μ * inner ℝ (w_t - I_h w_t) w_t ≤
      μ / 2 * ‖w_t‖ ^ 2 + μ * c_h ^ 2 / 2 * D w_t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hyoung hμ,
      mul_le_mul_of_nonneg_left (hI.norm_sub_sq_le w_t) hμ]
  have habsorb : μ * c_h ^ 2 / 2 * D w_t ^ 2 ≤ ν * D w_t ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (D w_t))
  rw [hinner_split] at hineq; linarith

/-- **Azouani–Olson–Titi noise-free synchronization bound**: for $\mu \ge 0$ and
$\mu c_h^2 \le 2\nu$, the noise-free nudging energy inequality implies
$\|w(t)\|^2 \le e^{-(\mu - \beta)(t - t_0)}\|w(t_0)\|^2$ for all $t \ge t_0$. -/
theorem norm_sq_le_of_aot_nudging {D : H → ℝ} {c_h ν β μ t₀ : ℝ} {I_h : H → H}
    {w : ℝ → H} {E' : ℝ → ℝ} (hI : IsTypeOneInterpolant D c_h I_h)
    (hμ : 0 ≤ μ) (hμc : μ * c_h ^ 2 ≤ 2 * ν)
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun u ↦ ‖w u‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (w s) ^ 2 ≤
      β / 2 * ‖w s‖ ^ 2 - μ * inner ℝ (I_h (w s)) (w s)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖w t‖ ^ 2 ≤ Real.exp (-(μ - β) * (t - t₀)) * ‖w t₀‖ ^ 2 := by
  have hstep : ∀ s ≥ t₀, E' s + (μ - β) * ‖w s‖ ^ 2 ≤ (μ - β) * 0 := fun s hs ↦ by
    simpa using aot_deriv_add_le hI hμ hμc (η_t := 0) (by simpa using hineq s hs)
  simpa using le_exp_neg_mul_add_one_sub_of_hasDerivAt hderiv hstep ht

/-- **Azouani–Olson–Titi noise-free synchronization ($\eta = 0$ on $[t_0, \infty)$)**: when
$\eta(s) = 0$ for all $s \ge t_0$, $\|w(t)\|^2 \le e^{-(\mu - \beta)(t - t_0)}\|w(t_0)\|^2$. -/
theorem norm_sq_le_of_aot_nudging_of_eq_zero {D : H → ℝ} {c_h ν β μ t₀ : ℝ} {I_h : H → H}
    {w η : ℝ → H} {E' : ℝ → ℝ} (hI : IsTypeOneInterpolant D c_h I_h)
    (hμ : 0 ≤ μ) (hμc : μ * c_h ^ 2 ≤ 2 * ν)
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun u ↦ ‖w u‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (w s) ^ 2 ≤
      β / 2 * ‖w s‖ ^ 2 - μ * inner ℝ (I_h (w s) + η s) (w s))
    (hη : ∀ s ≥ t₀, η s = 0) {t : ℝ} (ht : t₀ ≤ t) :
    ‖w t‖ ^ 2 ≤ Real.exp (-(μ - β) * (t - t₀)) * ‖w t₀‖ ^ 2 :=
  norm_sq_le_of_aot_nudging hI hμ hμc hderiv
    (fun s hs ↦ by simpa only [hη s hs, add_zero] using hineq s hs) ht

/-- Exponential synchronization $\lim_{t \to +\infty} w(t) = 0$ in the noise-free AOT window
$\beta < \mu$, $\mu \ge 0$, $\mu c_h^2 \le 2\nu$. -/
theorem tendsto_zero_of_aot_nudging {D : H → ℝ} {c_h ν β μ t₀ : ℝ} {I_h : H → H}
    {w : ℝ → H} {E' : ℝ → ℝ} (hI : IsTypeOneInterpolant D c_h I_h)
    (hβμ : β < μ) (hμ : 0 ≤ μ) (hμc : μ * c_h ^ 2 ≤ 2 * ν)
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun u ↦ ‖w u‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (w s) ^ 2 ≤
      β / 2 * ‖w s‖ ^ 2 - μ * inner ℝ (I_h (w s)) (w s)) : Tendsto w atTop (𝓝 0) :=
  tendsto_zero_of_norm_sq_le_exp (sub_pos.mpr hβμ) fun _ ht ↦
    norm_sq_le_of_aot_nudging hI hμ hμc hderiv hineq ht

/-- **Azouani–Olson–Titi bounded-noise synchronization**: under $\beta < \mu$, $\mu \ge 0$,
$\mu c_h^2 \le 2\nu$, and $\|\eta(s)\| \le \varepsilon$ on $[t_0, \infty)$, every $t \ge t_0$
satisfies $\|w(t)\|^2 \le e^{-\frac{\mu - \beta}{2}(t - t_0)}\|w(t_0)\|^2 +
\frac{4\mu^2}{(\mu - \beta)^2}\,\varepsilon^2$. -/
theorem norm_sq_le_of_aot_nudging_noisy {D : H → ℝ} {c_h ν β μ ε t₀ : ℝ} {I_h : H → H}
    {w η : ℝ → H} {E' : ℝ → ℝ} (hI : IsTypeOneInterpolant D c_h I_h)
    (hβμ : β < μ) (hμ : 0 ≤ μ) (hμc : μ * c_h ^ 2 ≤ 2 * ν)
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun u ↦ ‖w u‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (w s) ^ 2 ≤
      β / 2 * ‖w s‖ ^ 2 - μ * inner ℝ (I_h (w s) + η s) (w s))
    (hη : ∀ s ≥ t₀, ‖η s‖ ≤ ε) {t : ℝ} (ht : t₀ ≤ t) :
    ‖w t‖ ^ 2 ≤ Real.exp (-((μ - β) / 2) * (t - t₀)) * ‖w t₀‖ ^ 2 +
      4 * μ ^ 2 / (μ - β) ^ 2 * ε ^ 2 := by
  have hγ : 0 < μ - β := sub_pos.mpr hβμ
  let M : ℝ := 4 * μ ^ 2 / (μ - β) ^ 2 * ε ^ 2
  have hM_nonneg : 0 ≤ M := by positivity
  have hstep : ∀ s ≥ t₀, E' s + (μ - β) / 2 * ‖w s‖ ^ 2 ≤ (μ - β) / 2 * M := fun s hs ↦ by
    have hbase := aot_deriv_add_le hI hμ hμc (hineq s hs)
    have hcs : -inner ℝ (η s) (w s) ≤ ‖η s‖ * ‖w s‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (η s) (w s))
    have hηw : -2 * μ * inner ℝ (η s) (w s) ≤ 2 * μ * ε * ‖w s‖ := by
      linarith [mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * μ),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη s hs) (norm_nonneg (w s)))
          (by positivity : (0 : ℝ) ≤ 2 * μ)]
    have hyoung : 2 * μ * ε * ‖w s‖ ≤
        (μ - β) / 2 * ‖w s‖ ^ 2 + 2 * μ ^ 2 / (μ - β) * ε ^ 2 := by
      have hsq_nn : 0 ≤ ((μ - β) * ‖w s‖ - 2 * μ * ε) ^ 2 / (2 * (μ - β)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (μ - β) / 2 * ‖w s‖ ^ 2 + 2 * μ ^ 2 / (μ - β) * ε ^ 2 - 2 * μ * ε * ‖w s‖ =
          ((μ - β) * ‖w s‖ - 2 * μ * ε) ^ 2 / (2 * (μ - β)) := by field_simp [hγ.ne']; ring
      linarith
    have hM_id : 2 * μ ^ 2 / (μ - β) * ε ^ 2 = (μ - β) / 2 * M := by
      dsimp only [M]; field_simp [hγ.ne']; ring
    linarith
  have hgron := le_exp_neg_mul_add_one_sub_of_hasDerivAt hderiv hstep ht
  nlinarith [Real.exp_pos (-((μ - β) / 2) * (t - t₀))]

end AzouaniOlsonTitiNudging
end ContinuousDataAssimilation

/-! ### Planar saddle determining-mode and Euclidean feedback-nudging witnesses -/

section PlanarDeterminingWitnesses
open Set Filter Topology

/-- Hyperbolic planar saddle flow $S(t)(p, q) = (e^t p, e^{-t} q)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarSaddleFlow (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp t * z.1, Real.exp (-t) * z.2)

lemma planarSaddleFlow_def :
    planarSaddleFlow = fun t z ↦ (Real.exp t * z.1, Real.exp (-t) * z.2) := rfl

@[simp, grind =] lemma planarSaddleFlow_apply (t : ℝ) (z : ℝ × ℝ) :
    planarSaddleFlow t z = (Real.exp t * z.1, Real.exp (-t) * z.2) := rfl

lemma planarSaddleFlow_fst (t : ℝ) (z : ℝ × ℝ) :
    (planarSaddleFlow t z).1 = Real.exp t * z.1 := rfl

lemma planarSaddleFlow_snd (t : ℝ) (z : ℝ × ℝ) :
    (planarSaddleFlow t z).2 = Real.exp (-t) * z.2 := rfl

lemma planarSaddleFlow_zero (z : ℝ × ℝ) : planarSaddleFlow 0 z = z := by ext <;> simp

lemma planarSaddleFlow_add (t s : ℝ) (z : ℝ × ℝ) :
    planarSaddleFlow (t + s) z = planarSaddleFlow t (planarSaddleFlow s z) :=
  Prod.ext (by simp [Real.exp_add, mul_assoc])
    (by simp only [planarSaddleFlow_snd, neg_add_rev, Real.exp_add]; ring)

/-- `Dynamics.Semigroup.planarSaddleFlow` is a continuous dynamical semigroup on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isContinuousSemigroup_planarSaddleFlow : IsContinuousSemigroup planarSaddleFlow :=
  isContinuousSemigroup_iff.mpr ⟨planarSaddleFlow_zero,
    fun t s _ _ z ↦ planarSaddleFlow_add t s z, fun _ _ ↦ by rw [planarSaddleFlow_def]; fun_prop⟩

/-- The stationary set of `Dynamics.Semigroup.planarSaddleFlow` is $\{(0, 0)\}$. -/
theorem stationarySet_planarSaddleFlow : stationarySet planarSaddleFlow = {(0, 0)} := by
  ext z; simp only [mem_stationarySet_iff, isStationaryPoint_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz _ _ ↦ by rw [hz]; ext <;> simp⟩
  have h1 := hz zero_le_one
  have hsub1 : (Real.exp 1 - 1) * z.1 = 0 := by
    linarith [show Real.exp 1 * z.1 = z.1 from congr_arg Prod.fst h1]
  have hsub2 : (Real.exp (-1) - 1) * z.2 = 0 := by
    linarith [show Real.exp (-1) * z.2 = z.2 from congr_arg Prod.snd h1]
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp_neg1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact Prod.ext ((mul_eq_zero.mp hsub1).resolve_left (by linarith))
    ((mul_eq_zero.mp hsub2).resolve_left (by linarith))

/-- **Planar unstable-mode determination**: $\pi_1 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
is a determining observer for `planarSaddleFlow` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isDeterminingObserver_fst_planarSaddleFlow :
    IsDeterminingObserver planarSaddleFlow univ Prod.fst := by
  intro z₁ z₂ _ _ hobs
  have hp_le : |z₁.1 - z₂.1| ≤ 0 := ge_of_tendsto hobs (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [planarSaddleFlow_fst, planarSaddleFlow_fst, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos t)]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ht))
  have hp_eq : z₁.1 = z₂.1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hp_le (abs_nonneg _)))
  have hdist_eq : (fun t ↦ dist (planarSaddleFlow t z₁) (planarSaddleFlow t z₂)) =
      fun t ↦ |z₁.2 - z₂.2| * Real.exp (-1 * t) := by
    ext t
    rw [Prod.dist_eq, planarSaddleFlow_fst, planarSaddleFlow_fst, hp_eq, dist_self,
      planarSaddleFlow_snd, planarSaddleFlow_snd, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos (-t)), max_eq_right (by positivity), neg_one_mul, mul_comm]
  rw [hdist_eq]; exact tendsto_const_mul_exp_neg_mul_atTop_nhds_zero zero_lt_one |z₁.2 - z₂.2|

/-- **Planar stable-mode non-determination**: $\pi_2 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
is not a determining observer for `planarSaddleFlow` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isDeterminingObserver_snd_planarSaddleFlow :
    ¬ IsDeterminingObserver planarSaddleFlow univ Prod.snd := by
  intro hL
  have hstate := hL.tendsto_dist_zero (mem_univ (1, 0)) (mem_univ (0, 0)) (by simp)
  have hge_one : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ dist (planarSaddleFlow t (1, 0))
      (planarSaddleFlow t (0, 0)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Prod.dist_eq]; refine (Real.one_le_exp ht).trans ?_
    have hd1 : dist (planarSaddleFlow t (1, 0)).1 (planarSaddleFlow t (0, 0)).1 = Real.exp t := by
      simp [abs_of_pos (Real.exp_pos t)]
    rw [← hd1]; exact le_max_left _ _
  linarith [ge_of_tendsto hstate hge_one]

/-- Singleton functional-family form: `ContinuousLinearMap.fst` is determining for
`planarSaddleFlow` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isDeterminingFunctionalFamily_fst_planarSaddleFlow :
    IsDeterminingFunctionalFamily planarSaddleFlow univ
      (fun _ : Fin 1 ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  rw [isDeterminingFunctionalFamily_iff_isDeterminingObserver_functionalFamilyEval]
  refine isDeterminingObserver_fst_planarSaddleFlow.of_dist_le_mul (C := 1) fun u v ↦ ?_
  rw [one_mul]
  exact dist_le_pi_dist (functionalFamilyEval (fun _ : Fin 1 ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) u)
    (functionalFamilyEval (fun _ : Fin 1 ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) v) 0

/-- Singleton functional-family separation: `ContinuousLinearMap.snd` is not determining for
`planarSaddleFlow` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isDeterminingFunctionalFamily_snd_planarSaddleFlow :
    ¬ IsDeterminingFunctionalFamily planarSaddleFlow univ
      (fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  rw [isDeterminingFunctionalFamily_iff_isDeterminingObserver_functionalFamilyEval]
  refine fun h ↦ not_isDeterminingObserver_snd_planarSaddleFlow
    (h.of_dist_le_mul (C := 1) fun u v ↦ ?_)
  rw [one_mul, dist_pi_le_iff dist_nonneg]; intro _; simp

section EuclideanLowModeNudgingWitness

/-- Orthogonal low-mode projection $P_1(p, q) = (p, 0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanLowModeProj (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := !₂[w 0, 0]

lemma euclideanLowModeProj_def (w : EuclideanSpace ℝ (Fin 2)) :
    euclideanLowModeProj w = !₂[w 0, 0] := rfl

@[simp, grind =] lemma euclideanLowModeProj_apply_zero (w : EuclideanSpace ℝ (Fin 2)) :
    euclideanLowModeProj w 0 = w 0 := by simp [euclideanLowModeProj_def]

@[simp, grind =] lemma euclideanLowModeProj_apply_one (w : EuclideanSpace ℝ (Fin 2)) :
    euclideanLowModeProj w 1 = 0 := by simp [euclideanLowModeProj_def]

@[simp] lemma euclideanLowModeProj_zero : euclideanLowModeProj 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp] lemma euclideanLowModeProj_idem (w : EuclideanSpace ℝ (Fin 2)) :
    euclideanLowModeProj (euclideanLowModeProj w) = euclideanLowModeProj w := by
  ext i; fin_cases i <;> simp

lemma inner_euclideanLowModeProj_self (w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (euclideanLowModeProj w) w = (w 0) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

lemma norm_sub_euclideanLowModeProj (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w - euclideanLowModeProj w‖ = |w 1| := by
  have hsq : ‖w - euclideanLowModeProj w‖ ^ 2 = |w 1| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- `Dynamics.Semigroup.euclideanLowModeProj` is a Type-I approximating interpolant relative to
$(w \mapsto |w_1|, 1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTypeOneInterpolant_euclideanLowModeProj :
    IsTypeOneInterpolant (fun w : EuclideanSpace ℝ (Fin 2) ↦ |w 1|) 1 euclideanLowModeProj :=
  ⟨zero_le_one, fun w ↦ by rw [norm_sub_euclideanLowModeProj, one_mul]⟩

/-- Nudged planar linear vector field $F_\mu(w) = (w_0 - \mu w_0, -w_1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarNudgedField (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := !₂[w 0 - μ * w 0, -w 1]

lemma planarNudgedField_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarNudgedField μ w = !₂[w 0 - μ * w 0, -w 1] := rfl

@[simp, grind =] lemma planarNudgedField_apply_zero (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarNudgedField μ w 0 = w 0 - μ * w 0 := by simp [planarNudgedField_def]

@[simp, grind =] lemma planarNudgedField_apply_one (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarNudgedField μ w 1 = -w 1 := by simp [planarNudgedField_def]

/-- Explicit solution $w(t) = (e^{(1 - \mu)t} w_0(0), e^{-t} w_0(1))$ of $w'(t) = F_\mu(w(t))$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarNudgedSol (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := !₂[Real.exp ((1 - μ) * t) * w₀ 0, Real.exp (-t) * w₀ 1]

lemma planarNudgedSol_def (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    planarNudgedSol μ w₀ = fun t ↦ !₂[Real.exp ((1 - μ) * t) * w₀ 0, Real.exp (-t) * w₀ 1] := rfl

@[simp, grind =] lemma planarNudgedSol_apply_zero (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarNudgedSol μ w₀ t 0 = Real.exp ((1 - μ) * t) * w₀ 0 := by simp [planarNudgedSol_def]

@[simp, grind =] lemma planarNudgedSol_apply_one (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarNudgedSol μ w₀ t 1 = Real.exp (-t) * w₀ 1 := by simp [planarNudgedSol_def]

@[simp] lemma planarNudgedSol_zero (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    planarNudgedSol μ w₀ 0 = w₀ := by ext i; fin_cases i <;> simp

private lemma hasDerivAt_euclideanFinTwo {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) (!₂[f', g']) t := by
  have heq : (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f s • EuclideanSpace.single 0 (1 : ℝ) + g s • EuclideanSpace.single 1 (1 : ℝ) := by
    ext s i; fin_cases i <;> simp
  have hderiv : (!₂[f', g'] : EuclideanSpace ℝ (Fin 2)) =
      f' • EuclideanSpace.single 0 (1 : ℝ) + g' • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [heq, hderiv]; exact (hf.smul_const _).add (hg.smul_const _)

/-- Every curve `planarNudgedSol μ w₀` solves $w'(t) = F_\mu(w(t))$ on $\mathbb{R}$. -/
theorem hasDerivAt_planarNudgedSol (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (planarNudgedSol μ w₀) (planarNudgedField μ (planarNudgedSol μ w₀ t)) t := by
  have hf : HasDerivAt (fun s ↦ Real.exp ((1 - μ) * s) * w₀ 0)
      (Real.exp ((1 - μ) * t) * w₀ 0 - μ * (Real.exp ((1 - μ) * t) * w₀ 0)) t :=
    ((((hasDerivAt_id' t).const_mul (1 - μ)).exp).mul_const (w₀ 0)).congr_deriv (by ring)
  have hg : HasDerivAt (fun s ↦ Real.exp (-s) * w₀ 1) (-(Real.exp (-t) * w₀ 1)) t :=
    (((hasDerivAt_neg t).exp).mul_const (w₀ 1)).congr_deriv (by ring)
  have hvec := hasDerivAt_euclideanFinTwo hf hg
  rwa [← planarNudgedSol_def, ← planarNudgedSol_apply_zero, ← planarNudgedSol_apply_one,
    ← planarNudgedField_def] at hvec

/-- At feedback gain $\mu = 2$, every solution $w$ of $w'(s) = F_2(w(s))$ on $[t_0, \infty)$
satisfies $\|w(t)\|_2^2 \le e^{-2(t - t_0)}\|w(t_0)\|_2^2$. -/
theorem norm_sq_planarNudgedField_two_le {w : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hw : ∀ s ≥ t₀, HasDerivAt w (planarNudgedField 2 (w s)) s) {t : ℝ} (ht : t₀ ≤ t) :
    ‖w t‖ ^ 2 ≤ Real.exp (-2 * (t - t₀)) * ‖w t₀‖ ^ 2 := by
  have hineq : ∀ s ≥ t₀,
      2 * inner ℝ (w s) (planarNudgedField 2 (w s)) + 2 * ‖w s‖ ^ 2 ≤ 2 * 0 := fun s _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [planarNudgedField_apply_zero, planarNudgedField_apply_one, RCLike.inner_apply,
      conj_trivial]
    linarith
  simpa using le_exp_neg_mul_add_one_sub_of_hasDerivAt (fun s hs ↦ (hw s hs).norm_sq) hineq ht

/-- At feedback gain $\mu = 2$, the Azouani–Olson–Titi window ($1 < 2$ and $2 \cdot 1^2 \le 2$)
holds and every solution $w$ of $w'(s) = F_2(w(s))$ on $[t_0, \infty)$ converges to $0$. -/
theorem tendsto_zero_of_hasDerivAt_planarNudgedField_two {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t₀ : ℝ} (hw : ∀ s ≥ t₀, HasDerivAt w (planarNudgedField 2 (w s)) s) :
    ((1 : ℝ) < 2 ∧ (2 : ℝ) * 1 ^ 2 ≤ 2 * 1) ∧ Tendsto w atTop (𝓝 0) :=
  ⟨⟨by norm_num, by norm_num⟩,
    tendsto_zero_of_norm_sq_le_exp two_pos fun _ ht ↦ norm_sq_planarNudgedField_two_le hw ht⟩

/-- Exact squared Euclidean norm $\|w(t)\|_2^2 = e^{-2t}\|w_0\|_2^2$ and convergence to $0$ of
`planarNudgedSol 2 w₀`. -/
theorem norm_sq_planarNudgedSol_two (w₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ t : ℝ, ‖planarNudgedSol 2 w₀ t‖ ^ 2 = Real.exp (-2 * t) * ‖w₀‖ ^ 2) ∧
      Tendsto (planarNudgedSol 2 w₀) atTop (𝓝 0) := by
  refine ⟨fun t ↦ ?_, (tendsto_zero_of_hasDerivAt_planarNudgedField_two (t₀ := 0)
    fun s _ ↦ hasDerivAt_planarNudgedSol 2 w₀ s).2⟩
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, planarNudgedSol_apply_zero, planarNudgedSol_apply_one]
  have hexp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : (1 - (2 : ℝ)) * t = -t := by ring
  rw [h1, mul_pow, mul_pow, hexp_sq]; ring

/-- At zero feedback gain $\mu = 0$, $w(t) = (e^t, 0)$ satisfies $\|w(t)\|_2 = e^t$. -/
theorem norm_planarNudgedSol_zero_e0 (t : ℝ) : ‖planarNudgedSol 0 !₂[1, 0] t‖ = Real.exp t :=
  (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos t).le).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)

/-- For all $t \ge 0$, $w(t) = (e^t, 0)$ satisfies $\|w(t)\|_2 \ge 1$. -/
theorem one_le_norm_planarNudgedSol_zero_e0 {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ‖planarNudgedSol 0 !₂[1, 0] t‖ :=
  norm_planarNudgedSol_zero_e0 t ▸ Real.one_le_exp ht

/-- At zero feedback gain $\mu = 0$, $w(t) = (e^t, 0)$ does not converge to $0$. -/
theorem not_tendsto_planarNudgedSol_zero_e0 :
    ¬ Tendsto (planarNudgedSol 0 !₂[1, 0]) atTop (𝓝 0) := fun hlim ↦ by
  have hge : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ ‖planarNudgedSol 0 !₂[1, 0] t‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact one_le_norm_planarNudgedSol_zero_e0 ht
  linarith [ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp hlim) hge]

/-- Separation witness at $\mu = 0$: there exists a global differentiable solution of
$w'(t) = F_0(w(t))$ on `EuclideanSpace ℝ (Fin 2)` that does not converge to $0$. -/
theorem exists_hasDerivAt_planarNudgedField_zero_not_tendsto :
    ∃ w : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, HasDerivAt w (planarNudgedField 0 (w t)) t) ∧ ¬ Tendsto w atTop (𝓝 0) :=
  ⟨planarNudgedSol 0 !₂[1, 0], hasDerivAt_planarNudgedSol 0 !₂[1, 0],
    not_tendsto_planarNudgedSol_zero_e0⟩

/-- Active non-vacuity instantiation of `Dynamics.Semigroup.norm_sq_le_of_aot_nudging` on
`EuclideanSpace ℝ (Fin 2)` with `euclideanLowModeProj` at
$(\beta, \nu, c_h, \mu) = (1, 1, 1, 2)$. -/
theorem norm_sq_planarNudgedSol_five_halves_le (w₀ : EuclideanSpace ℝ (Fin 2)) {t₀ t : ℝ}
    (ht : t₀ ≤ t) :
    ‖planarNudgedSol (5 / 2) w₀ t‖ ^ 2 ≤
      Real.exp (-(2 - 1 : ℝ) * (t - t₀)) * ‖planarNudgedSol (5 / 2) w₀ t₀‖ ^ 2 := by
  refine norm_sq_le_of_aot_nudging isTypeOneInterpolant_euclideanLowModeProj
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) * 1 ^ 2 ≤ 2 * 1)
    (fun s _ ↦ (hasDerivAt_planarNudgedSol (5 / 2) w₀ s).norm_sq) (fun s _ ↦ ?_) ht
  rw [inner_euclideanLowModeProj_self, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [planarNudgedField_apply_zero, planarNudgedField_apply_one, RCLike.inner_apply,
    conj_trivial, sq_abs]
  nlinarith [sq_nonneg (planarNudgedSol (5 / 2) w₀ s 1)]

end EuclideanLowModeNudgingWitness
end PlanarDeterminingWitnesses

end Dynamics.Semigroup
