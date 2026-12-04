module

public import PaperLib.Dynamics.NonautonomousDichotomy.AdaptedNorm
public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import PaperLib.Dynamics.NonautonomousDichotomy.Discrete
public import PaperLib.Dynamics.NonautonomousDichotomy.GreenOperator
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance

import PaperLib.Dynamics.NonautonomousDichotomy.Admissibility
import PaperLib.Dynamics.NonautonomousDichotomy.ExponentialRobustness
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Nonautonomous Evolution Processes, Pullback Attractors, and Exponential Dichotomies

Unified framework connecting two-parameter evolution processes, pullback $\omega$-limit sets and
pullback attractors, continuous and discrete uniform exponential dichotomies, Green-operator
BIBO admissibility, and roughness under small perturbations, proved under standard Lean axioms.

## Main declarations

1. `Dynamics.NonautonomousRandom.EvolutionProcess`, `ofContinuousSemigroup`, `skewProductSemiflow`,
   `expContractionProcess`, `shiftedExpContractionProcess`, and non-cocycle witness.
2. `Dynamics.NonautonomousRandom.pullbackOmegaLimit`, `mem_pullbackOmegaLimit_iff_exists_seq`,
   `pullbackOmegaLimit_subset_closure_of_absorbing`, and positive/negative witnesses.
3. `Dynamics.NonautonomousRandom.PullbackAttracts`, `IsInvariantFamily`, `IsPullbackAbsorbing`,
   `IsPullbackAsymptoticallyCompact`, `IsPullbackAttractor`, minimality, and uniqueness.
4. `Dynamics.NonautonomousRandom.isPullbackAttractor_pullbackOmegaLimit`,
   `existsUnique_pullbackAttractor_of_dissipative`, `nonempty_pullbackOmegaLimit`, and witnesses.
5. `Dynamics.NonautonomousRandom.HasExponentialDichotomy`,
   `hasExponentialDichotomy_iff_exp_bounds`, `hasExponentialDichotomy_iff_isAdmissibleOnBCF`,
   `HasDiscreteExponentialDichotomy`,
   `HasDiscreteExponentialDichotomy.existsUnique_bounded_mild_sol`.
6. `Dynamics.NonautonomousRandom.norm_le_of_isPerturbedWholeLineEvol`,
   `roughness_boundedSolution_unique`, and positive/negative perturbation witnesses.
-/

public section

open BoundedContinuousFunction Filter Function Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace Dynamics.NonautonomousRandom

private lemma tendsto_const_sub_natCast_atBot (t : ℝ) :
    Tendsto (fun n : ℕ ↦ t - (n : ℝ)) atTop atBot := by
  rw [tendsto_atBot]; intro b; rw [eventually_atTop]
  exact ⟨Nat.ceil (t - b), fun n hn ↦ by
    linarith [Nat.le_ceil (t - b), (Nat.cast_le (α := ℝ)).mpr hn]⟩

private lemma tendsto_const_sub_atBot_atTop {α : Type*} {l : Filter α} {s : α → ℝ}
    (hs : Tendsto s l atBot) (t : ℝ) : Tendsto (fun n ↦ t - s n) l atTop := by
  rw [tendsto_atTop]; intro b
  filter_upwards [hs (Iic_mem_atBot (t - b))] with n hsn
  simp only [mem_preimage, mem_Iic] at hsn; linarith

private lemma tendsto_natCast_sub_const_atTop (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) - (m : ℝ)) atTop atTop := by
  rw [tendsto_atTop]; intro b; rw [eventually_atTop]
  exact ⟨Nat.ceil (b + m), fun k hk ↦ by
    linarith [Nat.le_ceil (b + m), (Nat.cast_le (α := ℝ)).mpr hk]⟩

/-! ### 1. Two-parameter evolution processes and skew-product semiflows -/

section EvolutionProcess

/-- A continuous-time two-parameter evolution process $U(t, s) : X \to X$ ($s \le t$) on a
topological space $X$, satisfying $U(t, t) = \mathrm{Id}$, $U(t, r) \circ U(r, s) = U(t, s)$
for $s \le r \le t$, and continuity of $U(t, s)$ for each $s \le t$. -/
structure EvolutionProcess (X : Type*) [TopologicalSpace X] where
  /-- Underlying two-parameter transition map `(t, s, x) ↦ U(t, s) x`. -/
  toFun : ℝ → ℝ → X → X
  /-- Identity property at equal times: `U(t, t) x = x`. -/
  map_self : ∀ (t : ℝ) (x : X), toFun t t x = x
  /-- Cocycle (semigroup composition) law for `s ≤ r ≤ t`. -/
  map_comp : ∀ ⦃t r s : ℝ⦄, s ≤ r → r ≤ t → ∀ x : X, toFun t r (toFun r s x) = toFun t s x
  /-- Continuity of the transition map `x ↦ U(t, s) x` whenever `s ≤ t`. -/
  continuous_map : ∀ ⦃t s : ℝ⦄, s ≤ t → Continuous (toFun t s)

variable {X : Type*} [TopologicalSpace X]

/-- Function coercion for `EvolutionProcess X`. -/
@[expose, instance_reducible] def instCoeFunEvolutionProcess :
    CoeFun (EvolutionProcess X) (fun _ ↦ ℝ → ℝ → X → X) := ⟨EvolutionProcess.toFun⟩

attribute [instance] instCoeFunEvolutionProcess

namespace EvolutionProcess

/-- Extensionality for `EvolutionProcess X`. -/
@[ext] theorem ext {U V : EvolutionProcess X} (h : ∀ t s x, U t s x = V t s x) : U = V := by
  cases U; cases V; simp only [EvolutionProcess.mk.injEq]; funext t s x; exact h t s x

@[simp] lemma coe_mk (f : ℝ → ℝ → X → X) (h1 : ∀ t x, f t t x = x)
    (h2 : ∀ ⦃t r s : ℝ⦄, s ≤ r → r ≤ t → ∀ x, f t r (f r s x) = f t s x)
    (h3 : ∀ ⦃t s : ℝ⦄, s ≤ t → Continuous (f t s)) :
    ((⟨f, h1, h2, h3⟩ : EvolutionProcess X) : ℝ → ℝ → X → X) = f := rfl

@[simp] lemma apply_self (U : EvolutionProcess X) (t : ℝ) (x : X) : U t t x = x := U.map_self t x

lemma apply_comp (U : EvolutionProcess X) ⦃t r s : ℝ⦄ (hsr : s ≤ r) (hrt : r ≤ t) (x : X) :
    U t r (U r s x) = U t s x := U.map_comp hsr hrt x

lemma image_self (U : EvolutionProcess X) (t : ℝ) (S : Set X) : U t t '' S = S := by
  ext x; simp only [mem_image, apply_self, exists_eq_right]

@[simp] lemma image_comp (U : EvolutionProcess X) ⦃t r s : ℝ⦄ (hsr : s ≤ r) (hrt : r ≤ t)
    (D : Set X) : U t r '' (U r s '' D) = U t s '' D := by
  ext y; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (U.apply_comp hsr hrt x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨U r s x, ⟨x, hx, rfl⟩, U.apply_comp hsr hrt x⟩

lemma continuous_apply (U : EvolutionProcess X) ⦃t s : ℝ⦄ (hst : s ≤ t) : Continuous (U t s) :=
  U.continuous_map hst

end EvolutionProcess

/-- Every continuous autonomous semigroup `S : ℝ → X → X` induces an evolution process via
`(t, s, x) ↦ S (t - s) x`. -/
def ofContinuousSemigroup (S : ℝ → X → X)
    (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S) : EvolutionProcess X where
  toFun t s x := S (t - s) x
  map_self t x := by simpa only [sub_self] using hS.map_zero x
  map_comp t r s hsr hrt x := by
    rw [← show (t - r) + (r - s) = t - s by ring,
      hS.map_add (sub_nonneg.mpr hrt) (sub_nonneg.mpr hsr) x]
  continuous_map _ _ hst := hS.continuous_map (sub_nonneg.mpr hst)

lemma ofContinuousSemigroup_def (S : ℝ → X → X)
    (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S) :
    (ofContinuousSemigroup S hS : ℝ → ℝ → X → X) = fun t s x ↦ S (t - s) x := by
  rw [ofContinuousSemigroup]

@[simp] lemma ofContinuousSemigroup_apply (S : ℝ → X → X)
    (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S) (t s : ℝ) (x : X) :
    ofContinuousSemigroup S hS t s x = S (t - s) x := by rw [ofContinuousSemigroup]

/-- The skew-product semiflow $\Theta_\tau(t, x) = (t + \tau, U(t + \tau, t) x)$ on
$\mathbb{R} \times X$. -/
def skewProductSemiflow (U : EvolutionProcess X) (τ : ℝ) (p : ℝ × X) : ℝ × X :=
  (p.1 + τ, U (p.1 + τ) p.1 p.2)

lemma skewProductSemiflow_def (U : EvolutionProcess X) :
    skewProductSemiflow U = fun τ p ↦ (p.1 + τ, U (p.1 + τ) p.1 p.2) := by
  funext τ p; rw [skewProductSemiflow]

@[simp] lemma skewProductSemiflow_apply (U : EvolutionProcess X) (τ t : ℝ) (x : X) :
    skewProductSemiflow U τ (t, x) = (t + τ, U (t + τ) t x) := by rw [skewProductSemiflow]

@[simp] theorem skewProductSemiflow_zero (U : EvolutionProcess X) (p : ℝ × X) :
    skewProductSemiflow U 0 p = p := by rcases p with ⟨t, x⟩; simp [skewProductSemiflow]

theorem skewProductSemiflow_add (U : EvolutionProcess X) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ₂ : 0 ≤ τ₂) (p : ℝ × X) :
    skewProductSemiflow U (τ₁ + τ₂) p = skewProductSemiflow U τ₁ (skewProductSemiflow U τ₂ p) := by
  rcases p with ⟨t, x⟩; simp only [skewProductSemiflow_apply, Prod.mk.injEq]; refine ⟨by ring, ?_⟩
  rw [U.apply_comp (le_add_of_nonneg_right hτ₂) (le_add_of_nonneg_right hτ₁) x,
    show (t + τ₂) + τ₁ = t + (τ₁ + τ₂) by ring]

theorem skewProductSemiflow_ofContinuousSemigroup (S : ℝ → X → X)
    (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S) (τ t : ℝ) (x : X) :
    skewProductSemiflow (ofContinuousSemigroup S hS) τ (t, x) = (t + τ, S τ x) := by
  simp [skewProductSemiflow, ofContinuousSemigroup_apply]

end EvolutionProcess

section ConcreteProcesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential contraction evolution process $U(t, s) x = e^{-\gamma (t - s)} x$. -/
noncomputable def expContractionProcess (γ : ℝ) : EvolutionProcess E :=
  ofContinuousSemigroup (PaperLib.Dynamics.Semigroup.expContractionFlow γ)
    (PaperLib.Dynamics.Semigroup.isContinuousSemigroup_expContractionFlow γ)

lemma expContractionProcess_def (γ : ℝ) : (expContractionProcess (E := E) γ : ℝ → ℝ → E → E) =
    fun t s x ↦ Real.exp (-γ * (t - s)) • x := by
  rw [expContractionProcess, ofContinuousSemigroup_def]; rfl

@[simp] lemma expContractionProcess_apply (γ t s : ℝ) (x : E) :
    expContractionProcess γ t s x = Real.exp (-γ * (t - s)) • x := by
  rw [expContractionProcess, ofContinuousSemigroup_apply]; rfl

lemma dist_expContractionProcess (γ t s : ℝ) (x y : E) :
    dist (expContractionProcess γ t s x) (expContractionProcess γ t s y) =
      Real.exp (-γ * (t - s)) * dist x y := by
  rw [expContractionProcess_apply, expContractionProcess_apply]
  exact PaperLib.Dynamics.Semigroup.dist_expContractionFlow γ (t - s) x y

/-- Nonautonomous shifted exponential contraction process
$U(t, s) x = e^{-\gamma (t - s)} (x - c(s)) + c(t)$. -/
noncomputable def shiftedExpContractionProcess (γ : ℝ) (c : ℝ → E) : EvolutionProcess E where
  toFun t s x := Real.exp (-γ * (t - s)) • (x - c s) + c t
  map_self t x := by simp
  map_comp t r s _ _ x := by
    simp only [add_sub_cancel_right, smul_smul, ← Real.exp_add]
    rw [show -γ * (t - r) + -γ * (r - s) = -γ * (t - s) by ring]
  continuous_map _ _ _ :=
    (continuous_const.smul (continuous_id.sub continuous_const)).add continuous_const

lemma shiftedExpContractionProcess_def (γ : ℝ) (c : ℝ → E) :
    (shiftedExpContractionProcess γ c : ℝ → ℝ → E → E) =
      fun t s x ↦ Real.exp (-γ * (t - s)) • (x - c s) + c t := by
  rw [shiftedExpContractionProcess]

@[simp] lemma shiftedExpContractionProcess_apply (γ : ℝ) (c : ℝ → E) (t s : ℝ) (x : E) :
    shiftedExpContractionProcess γ c t s x = Real.exp (-γ * (t - s)) • (x - c s) + c t := by
  rw [shiftedExpContractionProcess]

lemma dist_shiftedExpContractionProcess (γ : ℝ) (c : ℝ → E) (t s : ℝ) (x y : E) :
    dist (shiftedExpContractionProcess γ c t s x) (shiftedExpContractionProcess γ c t s y) =
      Real.exp (-γ * (t - s)) * dist x y := by
  simp only [shiftedExpContractionProcess_apply, dist_eq_norm, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Negative witness: `(t, s, x) ↦ (1 + (t - s)) • x` fails the cocycle law. -/
theorem not_exists_evolutionProcess_noncocycle [Nontrivial E] :
    ¬ ∃ U : EvolutionProcess E, (U : ℝ → ℝ → E → E) = fun t s x ↦ (1 + (t - s)) • x := by
  rintro ⟨U, hU⟩; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hcomp := U.apply_comp (t := 2) (r := 1) (s := 0) zero_le_one one_le_two v
  have hval : (1 + ((2 : ℝ) - 1)) • ((1 + ((1 : ℝ) - 0)) • v) = (1 + ((2 : ℝ) - 0)) • v := by
    simpa [hU] using hcomp
  rw [smul_smul, show (1 + ((2 : ℝ) - 1)) * (1 + ((1 : ℝ) - 0)) = (4 : ℝ) by norm_num,
    show (1 + ((2 : ℝ) - 0)) = (3 : ℝ) by norm_num] at hval
  have hdiff := sub_eq_zero.mpr hval
  rw [← sub_smul, show (4 : ℝ) - 3 = 1 by norm_num, one_smul] at hdiff; exact hv hdiff

end ConcreteProcesses

/-! ### 2. Pullback omega-limit sets -/

section PullbackOmegaLimit

variable {X : Type*} [TopologicalSpace X]

/-- The pullback $\omega$-limit set $\omega(D, t) = \bigcap_{s \le t} \overline{\bigcup_{r \le s}
U(t, r)(D(r))}$. -/
def pullbackOmegaLimit (U : EvolutionProcess X) (D : ℝ → Set X) (t : ℝ) : Set X :=
  ⋂ s ∈ Set.Iic t, closure (⋃ r ∈ Set.Iic s, U t r '' D r)

lemma pullbackOmegaLimit_def (U : EvolutionProcess X) (D : ℝ → Set X) (t : ℝ) :
    pullbackOmegaLimit U D t = ⋂ s ∈ Set.Iic t, closure (⋃ r ∈ Set.Iic s, U t r '' D r) := by
  rw [pullbackOmegaLimit]

lemma mem_pullbackOmegaLimit_iff {U : EvolutionProcess X} {D : ℝ → Set X} {t : ℝ} {x : X} :
    x ∈ pullbackOmegaLimit U D t ↔ ∀ s ≤ t, x ∈ closure (⋃ r ∈ Set.Iic s, U t r '' D r) := by
  rw [pullbackOmegaLimit_def]; simp only [mem_iInter, mem_Iic]

theorem isClosed_pullbackOmegaLimit (U : EvolutionProcess X) (D : ℝ → Set X) (t : ℝ) :
    IsClosed (pullbackOmegaLimit U D t) := by
  rw [pullbackOmegaLimit_def]; exact isClosed_biInter fun _ _ ↦ isClosed_closure

lemma pullbackOmegaLimit_subset_closure_union (U : EvolutionProcess X) (D : ℝ → Set X)
    {s t : ℝ} (hst : s ≤ t) :
    pullbackOmegaLimit U D t ⊆ closure (⋃ r ∈ Set.Iic s, U t r '' D r) :=
  fun _ hx ↦ mem_pullbackOmegaLimit_iff.mp hx s hst

theorem pullbackOmegaLimit_mono (U : EvolutionProcess X) {D₁ D₂ : ℝ → Set X} {t : ℝ}
    (hsub : ∀ r ≤ t, D₁ r ⊆ D₂ r) :
    pullbackOmegaLimit U D₁ t ⊆ pullbackOmegaLimit U D₂ t := fun _ hx ↦
  mem_pullbackOmegaLimit_iff.mpr fun s hst ↦ closure_mono
    (iUnion₂_mono fun r hr ↦ image_mono (hsub r (hr.trans hst)))
    (mem_pullbackOmegaLimit_iff.mp hx s hst)

@[simp] lemma pullbackOmegaLimit_empty (U : EvolutionProcess X) (t : ℝ) :
    pullbackOmegaLimit U (fun _ ↦ (∅ : Set X)) t = ∅ := by
  ext x; simp only [mem_pullbackOmegaLimit_iff, image_empty, iUnion_empty, closure_empty,
    mem_empty_iff_false, imp_false, not_forall, not_not, iff_false]
  exact ⟨t, le_rfl⟩

/-- Forward semi-invariance: $U(t, s)(\omega(D, s)) \subseteq \omega(D, t)$ for $s \le t$. -/
theorem pullbackOmegaLimit_map_subset (U : EvolutionProcess X) (D : ℝ → Set X)
    {s t : ℝ} (hst : s ≤ t) : U t s '' pullbackOmegaLimit U D s ⊆ pullbackOmegaLimit U D t := by
  rintro _ ⟨x, hx, rfl⟩; rw [mem_pullbackOmegaLimit_iff]; intro s₀ _
  refine closure_mono ?_ (image_closure_subset_closure_image (U.continuous_apply hst)
    ⟨x, mem_pullbackOmegaLimit_iff.mp hx (min s s₀) (min_le_left s s₀), rfl⟩)
  rintro _ ⟨_, hmem, rfl⟩; rcases mem_iUnion₂.mp hmem with ⟨r, hr, y, hy, rfl⟩
  rw [U.apply_comp (hr.trans (min_le_left s s₀)) hst y]
  exact mem_iUnion₂.mpr ⟨r, hr.trans (min_le_right s s₀), y, hy, rfl⟩

/-- Sufficient sequential condition for membership in `pullbackOmegaLimit`. -/
theorem mem_pullbackOmegaLimit_of_tendsto {U : EvolutionProcess X} {D : ℝ → Set X} {t : ℝ} {x : X}
    {s : ℕ → ℝ} {y : ℕ → X} (hs_top : Tendsto s atTop atBot)
    (hy : ∀ᶠ n in atTop, y n ∈ D (s n))
    (hlim : Tendsto (fun n ↦ U t (s n) (y n)) atTop (𝓝 x)) : x ∈ pullbackOmegaLimit U D t := by
  rw [mem_pullbackOmegaLimit_iff]; intro s₀ _; refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hs_top (Iic_mem_atBot s₀), hy] with n hsn hyn
  exact mem_iUnion₂.mpr ⟨s n, hsn, y n, hyn, rfl⟩

/-- Sequential characterization of `pullbackOmegaLimit` on first-countable spaces. -/
theorem mem_pullbackOmegaLimit_iff_exists_seq [FirstCountableTopology X]
    {U : EvolutionProcess X} {D : ℝ → Set X} {t : ℝ} {x : X} :
    x ∈ pullbackOmegaLimit U D t ↔
      ∃ (s : ℕ → ℝ) (y : ℕ → X), (∀ n, s n ≤ t) ∧ Tendsto s atTop atBot ∧
        (∀ n, y n ∈ D (s n)) ∧ Tendsto (fun n ↦ U t (s n) (y n)) atTop (𝓝 x) := by
  constructor
  · intro hx; obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (𝓝 x)
    have h_ex : ∀ n : ℕ, ∃ r ≤ t - (n : ℝ), ∃ y ∈ D r, U t r y ∈ V n := fun n ↦ by
      obtain ⟨z, hzV, hzu⟩ := mem_closure_iff_nhds.mp
        (mem_pullbackOmegaLimit_iff.mp hx (t - n) (sub_le_self t (Nat.cast_nonneg n)))
        (V n) (hV.mem n)
      rcases mem_iUnion₂.mp hzu with ⟨r, hr, y, hy, rfl⟩; exact ⟨r, hr, y, hy, hzV⟩
    choose s hs_le y hyD hsV using h_ex
    refine ⟨s, y, fun n ↦ (hs_le n).trans (sub_le_self t (Nat.cast_nonneg n)),
      tendsto_atBot_mono hs_le (tendsto_const_sub_natCast_atBot t), hyD, ?_⟩
    exact hV.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      eventually_atTop.mpr ⟨n, fun m hm ↦ hV.antitone hm (hsV m)⟩
  · rintro ⟨s, y, _, hs_bot, hyD, hlim⟩
    exact mem_pullbackOmegaLimit_of_tendsto hs_bot (Eventually.of_forall hyD) hlim

/-- If `K` pullback-absorbs `D` at time `t`, then `pullbackOmegaLimit U D t ⊆ closure K`. -/
theorem pullbackOmegaLimit_subset_closure_of_absorbing (U : EvolutionProcess X)
    (D : ℝ → Set X) {t : ℝ} {K : Set X} (habs : ∃ s₀ ≤ t, ∀ r ≤ s₀, U t r '' D r ⊆ K) :
    pullbackOmegaLimit U D t ⊆ closure K :=
  let ⟨_, hs₀t, hsub⟩ := habs
  (pullbackOmegaLimit_subset_closure_union U D hs₀t).trans (closure_mono (iUnion₂_subset hsub))

theorem pullbackOmegaLimit_subset_of_isClosed_of_absorbing (U : EvolutionProcess X)
    (D : ℝ → Set X) {t : ℝ} {K : Set X} (hK : IsClosed K)
    (habs : ∃ s₀ ≤ t, ∀ r ≤ s₀, U t r '' D r ⊆ K) : pullbackOmegaLimit U D t ⊆ K :=
  (pullbackOmegaLimit_subset_closure_of_absorbing U D habs).trans hK.closure_eq.subset

end PullbackOmegaLimit

section PullbackOmegaLimitWitnesses

/-- Positive witness: `pullbackOmegaLimit` of `closedBall 0 R` under `expContractionProcess γ`
($\gamma > 0$, $R \ge 0$) is `{0}`. -/
theorem pullbackOmegaLimit_closedBall_expContractionProcess
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ R : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R)
    (t : ℝ) :
    pullbackOmegaLimit (expContractionProcess (E := E) γ)
      (fun _ ↦ Metric.closedBall 0 R) t = {0} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases mem_pullbackOmegaLimit_iff_exists_seq.mp hx with ⟨s, y, _, hs_bot, hy, hlim⟩
    have hnorm : Tendsto (fun n ↦ ‖expContractionProcess γ t (s n) (y n)‖) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ Real.exp (-γ * (t - s n)) * R) (fun n ↦ norm_nonneg _)
        (fun n ↦ by
          rw [expContractionProcess_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hy n) (Real.exp_nonneg _))
        (by simpa [neg_mul] using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr hγ) (tendsto_const_sub_atBot_atTop hs_bot t))).mul_const R)
    exact mem_singleton_iff.mpr (norm_eq_zero.mp (tendsto_nhds_unique hlim.norm hnorm))
  · rw [mem_singleton_iff.mp hx]
    refine mem_pullbackOmegaLimit_of_tendsto (s := fun n : ℕ ↦ t - (n : ℝ))
      (y := fun _ ↦ (0 : E)) (tendsto_const_sub_natCast_atBot t)
      (Eventually.of_forall fun _ ↦ Metric.mem_closedBall_self hR) ?_
    simpa only [expContractionProcess_apply, smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 0))

/-- Positive nonautonomous witness: `pullbackOmegaLimit` of `r ↦ Metric.closedBall (c r) R` under
`shiftedExpContractionProcess γ c` ($\gamma > 0$, $R \ge 0$) is `{c t}`. -/
theorem pullbackOmegaLimit_closedBall_shiftedExpContractionProcess
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ → E) {γ R : ℝ} (hγ : 0 < γ)
    (hR : 0 ≤ R) (t : ℝ) :
    pullbackOmegaLimit (shiftedExpContractionProcess γ c)
      (fun r ↦ Metric.closedBall (c r) R) t = {c t} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases mem_pullbackOmegaLimit_iff_exists_seq.mp hx with ⟨s, y, _, hs_bot, hy, hlim⟩
    have hdist :
        Tendsto (fun n ↦ dist (shiftedExpContractionProcess γ c t (s n) (y n)) (c t))
          atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ Real.exp (-γ * (t - s n)) * R) (fun _ ↦ dist_nonneg)
        (fun n ↦ by
          rw [shiftedExpContractionProcess_apply, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy n) (Real.exp_nonneg _))
        (by simpa [neg_mul] using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr hγ) (tendsto_const_sub_atBot_atTop hs_bot t))).mul_const R)
    exact mem_singleton_iff.mpr (dist_eq_zero.mp (tendsto_nhds_unique (hlim.dist tendsto_const_nhds)
      hdist))
  · rw [mem_singleton_iff.mp hx]
    exact mem_pullbackOmegaLimit_of_tendsto (s := fun n : ℕ ↦ t - (n : ℝ))
      (y := fun n ↦ c (t - (n : ℝ))) (tendsto_const_sub_natCast_atBot t)
      (Eventually.of_forall fun _ ↦ Metric.mem_closedBall_self hR)
      (by simpa only [shiftedExpContractionProcess_apply, sub_self, smul_zero, zero_add] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c t) atTop (𝓝 (c t))))

/-- Negative witness: for $\gamma < 0$, any nonzero `{x₀}` has empty `pullbackOmegaLimit`. -/
theorem pullbackOmegaLimit_expanding_singleton_eq_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E} (hx₀ : x₀ ≠ 0) {γ : ℝ}
    (hγ : γ < 0) (t : ℝ) :
    pullbackOmegaLimit (expContractionProcess (E := E) γ) (fun _ ↦ {x₀}) t = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
  rcases mem_pullbackOmegaLimit_iff_exists_seq.mp hx with ⟨s, y, _, hs_bot, hy, hlim⟩
  have heq : (fun n ↦ ‖expContractionProcess γ t (s n) (y n)‖) =
      fun n ↦ Real.exp (-γ * (t - s n)) * ‖x₀‖ := funext fun n ↦ by
    rw [mem_singleton_iff.mp (hy n), expContractionProcess_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  have htop : Tendsto (fun n ↦ ‖expContractionProcess γ t (s n) (y n)‖) atTop atTop := by
    rw [heq]; exact (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (neg_pos.mpr hγ)
      (tendsto_const_sub_atBot_atTop hs_bot t))).atTop_mul_const (norm_pos_iff.mpr hx₀)
  exact not_tendsto_nhds_of_tendsto_atTop htop ‖x‖ hlim.norm

end PullbackOmegaLimitWitnesses

/-! ### 3. Pullback attraction, invariance, absorption, and pullback attractors -/

section PullbackAttractorDefs

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- `PullbackAttracts U A D`: `hausdorffESemidist (U t s '' D s) (A t) → 0` as `s → -∞`. -/
def PullbackAttracts (U : EvolutionProcess X) (A D : ℝ → Set X) : Prop :=
  ∀ t : ℝ, Tendsto (fun s : ℝ ↦ Metric.hausdorffESemidist (U t s '' D s) (A t)) atBot (𝓝 0)

lemma pullbackAttracts_def (U : EvolutionProcess X) (A D : ℝ → Set X) :
    PullbackAttracts U A D =
      ∀ t : ℝ, Tendsto (fun s : ℝ ↦ Metric.hausdorffESemidist (U t s '' D s) (A t))
        atBot (𝓝 0) := by rw [PullbackAttracts]

lemma pullbackAttracts_iff {U : EvolutionProcess X} {A D : ℝ → Set X} :
    PullbackAttracts U A D ↔
      ∀ t : ℝ, Tendsto (fun s : ℝ ↦ Metric.hausdorffESemidist (U t s '' D s) (A t))
        atBot (𝓝 0) := by rw [pullbackAttracts_def]

lemma pullbackAttracts_empty (U : EvolutionProcess X) (A : ℝ → Set X) :
    PullbackAttracts U A (fun _ ↦ ∅) := pullbackAttracts_iff.mpr fun _ ↦ by simp

lemma PullbackAttracts.mono_right {U : EvolutionProcess X} {A D₁ D₂ : ℝ → Set X}
    (h : PullbackAttracts U A D₂) (hsub : ∀ t, D₁ t ⊆ D₂ t) : PullbackAttracts U A D₁ :=
  pullbackAttracts_iff.mpr fun t ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (pullbackAttracts_iff.mp h t)
      (fun _ ↦ bot_le) (fun s ↦ Metric.hausdorffESemidist_mono_left (image_mono (hsub s)))

lemma PullbackAttracts.mono_left {U : EvolutionProcess X} {A₁ A₂ D : ℝ → Set X}
    (h : PullbackAttracts U A₁ D) (hsub : ∀ t, A₁ t ⊆ A₂ t) : PullbackAttracts U A₂ D :=
  pullbackAttracts_iff.mpr fun t ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (pullbackAttracts_iff.mp h t)
      (fun _ ↦ bot_le) (fun _ ↦ Metric.hausdorffESemidist_anti_right (hsub t))

lemma PullbackAttracts.nonempty_of_nonempty {U : EvolutionProcess X} {A D : ℝ → Set X}
    (h : PullbackAttracts U A D) {t : ℝ} (hD : ∃ s₀ ≤ t, ∀ r ≤ s₀, (D r).Nonempty) :
    (A t).Nonempty := by
  rcases hD with ⟨s₀, _, hDne⟩; by_contra hA; rw [Set.not_nonempty_iff_eq_empty] at hA
  have hev : ∀ᶠ s in atBot, Metric.hausdorffESemidist (U t s '' D s) (A t) = ⊤ := by
    filter_upwards [eventually_le_atBot s₀] with s hs
    rw [hA, Metric.hausdorffESemidist_empty_right ((hDne s hs).image _)]
  exact ENNReal.top_ne_zero
    (tendsto_nhds_unique tendsto_const_nhds ((pullbackAttracts_iff.mp h t).congr' hev))

end PseudoEMetric

section TopologicalFamilies

variable {X : Type*} [TopologicalSpace X]

/-- Strict invariance of `A : ℝ → Set X` under `U`: `U t s '' A s = A t` for `s ≤ t`. -/
def IsInvariantFamily (U : EvolutionProcess X) (A : ℝ → Set X) : Prop :=
  ∀ ⦃t s : ℝ⦄, s ≤ t → U t s '' A s = A t

lemma isInvariantFamily_def (U : EvolutionProcess X) (A : ℝ → Set X) :
    IsInvariantFamily U A = ∀ ⦃t s : ℝ⦄, s ≤ t → U t s '' A s = A t := by rw [IsInvariantFamily]

lemma isInvariantFamily_iff {U : EvolutionProcess X} {A : ℝ → Set X} :
    IsInvariantFamily U A ↔ ∀ ⦃t s : ℝ⦄, s ≤ t → U t s '' A s = A t := by
  rw [isInvariantFamily_def]

lemma IsInvariantFamily.image_eq {U : EvolutionProcess X} {A : ℝ → Set X}
    (h : IsInvariantFamily U A) {t s : ℝ} (hst : s ≤ t) : U t s '' A s = A t :=
  isInvariantFamily_iff.mp h hst

lemma IsInvariantFamily.image_subset {U : EvolutionProcess X} {A : ℝ → Set X}
    (h : IsInvariantFamily U A) {t s : ℝ} (hst : s ≤ t) : U t s '' A s ⊆ A t :=
  (h.image_eq hst).subset

lemma IsInvariantFamily.subset_image {U : EvolutionProcess X} {A : ℝ → Set X}
    (h : IsInvariantFamily U A) {t s : ℝ} (hst : s ≤ t) : A t ⊆ U t s '' A s :=
  (h.image_eq hst).superset

/-- `B` is `𝒟`-pullback absorbing for `U`. -/
def IsPullbackAbsorbing (U : EvolutionProcess X) (𝒟 : Set (ℝ → Set X)) (B : ℝ → Set X) : Prop :=
  ∀ D ∈ 𝒟, ∀ t : ℝ, ∃ s₀ ≤ t, ∀ r ≤ s₀, U t r '' D r ⊆ B t

lemma isPullbackAbsorbing_def (U : EvolutionProcess X) (𝒟 : Set (ℝ → Set X)) (B : ℝ → Set X) :
    IsPullbackAbsorbing U 𝒟 B =
      ∀ D ∈ 𝒟, ∀ t : ℝ, ∃ s₀ ≤ t, ∀ r ≤ s₀, U t r '' D r ⊆ B t := by rw [IsPullbackAbsorbing]

lemma isPullbackAbsorbing_iff {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)}
    {B : ℝ → Set X} :
    IsPullbackAbsorbing U 𝒟 B ↔ ∀ D ∈ 𝒟, ∀ t : ℝ, ∃ s₀ ≤ t, ∀ r ≤ s₀, U t r '' D r ⊆ B t := by
  rw [isPullbackAbsorbing_def]

lemma IsPullbackAbsorbing.anti_universe {U : EvolutionProcess X} {𝒟₁ 𝒟₂ : Set (ℝ → Set X)}
    {B : ℝ → Set X} (h : IsPullbackAbsorbing U 𝒟₂ B) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    IsPullbackAbsorbing U 𝒟₁ B :=
  isPullbackAbsorbing_iff.mpr fun D hD t ↦ isPullbackAbsorbing_iff.mp h D (hsub hD) t

lemma IsPullbackAbsorbing.mono_target {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)}
    {B₁ B₂ : ℝ → Set X} (h : IsPullbackAbsorbing U 𝒟 B₁) (hsub : ∀ t, B₁ t ⊆ B₂ t) :
    IsPullbackAbsorbing U 𝒟 B₂ :=
  isPullbackAbsorbing_iff.mpr fun D hD t ↦
    let ⟨s₀, hs₀t, hsub₀⟩ := isPullbackAbsorbing_iff.mp h D hD t
    ⟨s₀, hs₀t, fun r hr ↦ (hsub₀ r hr).trans (hsub t)⟩

lemma IsPullbackAbsorbing.pullbackOmegaLimit_subset_closure {U : EvolutionProcess X}
    {𝒟 : Set (ℝ → Set X)} {B : ℝ → Set X} (habs : IsPullbackAbsorbing U 𝒟 B)
    {D : ℝ → Set X} (hD : D ∈ 𝒟) (t : ℝ) : pullbackOmegaLimit U D t ⊆ closure (B t) :=
  pullbackOmegaLimit_subset_closure_of_absorbing U D (isPullbackAbsorbing_iff.mp habs D hD t)

/-- `U` is pullback asymptotically compact with respect to `B`. -/
def IsPullbackAsymptoticallyCompact (U : EvolutionProcess X) (B : ℝ → Set X) : Prop :=
  ∀ (t : ℝ) (s : ℕ → ℝ) (y : ℕ → X), (∀ n, s n ≤ t) → Tendsto s atTop atBot →
    (∀ n, y n ∈ B (s n)) →
    ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ U t (s (φ n)) (y (φ n))) atTop (𝓝 a)

lemma isPullbackAsymptoticallyCompact_def (U : EvolutionProcess X) (B : ℝ → Set X) :
    IsPullbackAsymptoticallyCompact U B =
      (∀ (t : ℝ) (s : ℕ → ℝ) (y : ℕ → X), (∀ n, s n ≤ t) → Tendsto s atTop atBot →
        (∀ n, y n ∈ B (s n)) →
        ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n ↦ U t (s (φ n)) (y (φ n))) atTop (𝓝 a)) := by
  rw [IsPullbackAsymptoticallyCompact]

lemma isPullbackAsymptoticallyCompact_iff {U : EvolutionProcess X} {B : ℝ → Set X} :
    IsPullbackAsymptoticallyCompact U B ↔
      ∀ (t : ℝ) (s : ℕ → ℝ) (y : ℕ → X), (∀ n, s n ≤ t) → Tendsto s atTop atBot →
        (∀ n, y n ∈ B (s n)) →
        ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n ↦ U t (s (φ n)) (y (φ n))) atTop (𝓝 a) := by
  rw [isPullbackAsymptoticallyCompact_def]

lemma IsPullbackAsymptoticallyCompact.anti {U : EvolutionProcess X} {B₁ B₂ : ℝ → Set X}
    (h : IsPullbackAsymptoticallyCompact U B₂) (hsub : ∀ t, B₁ t ⊆ B₂ t) :
    IsPullbackAsymptoticallyCompact U B₁ :=
  isPullbackAsymptoticallyCompact_iff.mpr fun t s y hst hs_bot hy ↦
    isPullbackAsymptoticallyCompact_iff.mp h t s y hst hs_bot fun n ↦ hsub (s n) (hy n)

/-- Compact fiber absorption implies pullback asymptotic compactness. -/
theorem isPullbackAsymptoticallyCompact_of_absorbing_isCompact [FirstCountableTopology X]
    {U : EvolutionProcess X} {B K : ℝ → Set X} (hK_cpt : ∀ t, IsCompact (K t))
    (habs : ∀ t, ∃ s₀ ≤ t, ∀ r ≤ s₀, U t r '' B r ⊆ K t) :
    IsPullbackAsymptoticallyCompact U B := by
  rw [isPullbackAsymptoticallyCompact_iff]; intro t s y _ hs_bot hy
  rcases habs t with ⟨s₀, _, hsub⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hs_bot (Iic_mem_atBot s₀))
  obtain ⟨a, _, ψ, hψ_mono, hψ_lim⟩ := (hK_cpt t).isSeqCompact fun n ↦
    hsub (s (n + N₀)) (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) ⟨y (n + N₀), hy _, rfl⟩
  exact ⟨a, fun n ↦ ψ n + N₀, fun m n hmn ↦ Nat.add_lt_add_right (hψ_mono hmn) N₀, hψ_lim⟩

end TopologicalFamilies

section PullbackAttractorPredicate

variable {X : Type*} [PseudoEMetricSpace X]

/-- A family `A : ℝ → Set X` is a `𝒟`-pullback attractor for `U` if each fiber `A t` is compact,
`A` is strictly invariant, `A` pullback-attracts every `D ∈ 𝒟`, and `A ∈ 𝒟`. -/
def IsPullbackAttractor (U : EvolutionProcess X) (𝒟 : Set (ℝ → Set X)) (A : ℝ → Set X) : Prop :=
  (∀ t, IsCompact (A t)) ∧ IsInvariantFamily U A ∧ (∀ D ∈ 𝒟, PullbackAttracts U A D) ∧ A ∈ 𝒟

lemma isPullbackAttractor_def (U : EvolutionProcess X) (𝒟 : Set (ℝ → Set X)) (A : ℝ → Set X) :
    IsPullbackAttractor U 𝒟 A = ((∀ t, IsCompact (A t)) ∧ IsInvariantFamily U A ∧
      (∀ D ∈ 𝒟, PullbackAttracts U A D) ∧ A ∈ 𝒟) := by rw [IsPullbackAttractor]

lemma isPullbackAttractor_iff {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)}
    {A : ℝ → Set X} : IsPullbackAttractor U 𝒟 A ↔
      (∀ t, IsCompact (A t)) ∧ IsInvariantFamily U A ∧
        (∀ D ∈ 𝒟, PullbackAttracts U A D) ∧ A ∈ 𝒟 := by rw [isPullbackAttractor_def]

lemma IsPullbackAttractor.isCompact {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {A : ℝ → Set X}
    (h : IsPullbackAttractor U 𝒟 A) (t : ℝ) : IsCompact (A t) := (isPullbackAttractor_iff.mp h).1 t

lemma IsPullbackAttractor.isInvariantFamily {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)}
    {A : ℝ → Set X} (h : IsPullbackAttractor U 𝒟 A) : IsInvariantFamily U A :=
  (isPullbackAttractor_iff.mp h).2.1

lemma IsPullbackAttractor.attracts {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {A : ℝ → Set X}
    (h : IsPullbackAttractor U 𝒟 A) {D : ℝ → Set X} (hD : D ∈ 𝒟) : PullbackAttracts U A D :=
  (isPullbackAttractor_iff.mp h).2.2.1 D hD

lemma IsPullbackAttractor.mem {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {A : ℝ → Set X}
    (h : IsPullbackAttractor U 𝒟 A) : A ∈ 𝒟 := (isPullbackAttractor_iff.mp h).2.2.2

lemma IsPullbackAttractor.anti_universe {U : EvolutionProcess X} {𝒟₁ 𝒟₂ : Set (ℝ → Set X)}
    {A : ℝ → Set X} (h : IsPullbackAttractor U 𝒟₂ A) (hsub : 𝒟₁ ⊆ 𝒟₂) (hA₁ : A ∈ 𝒟₁) :
    IsPullbackAttractor U 𝒟₁ A :=
  isPullbackAttractor_iff.mpr ⟨h.isCompact, h.isInvariantFamily,
    fun _ hD ↦ h.attracts (hsub hD), hA₁⟩

/-- Minimality of a pullback attractor among closed pullback-attracting families. -/
theorem IsPullbackAttractor.subset_of_isClosed_attracts {U : EvolutionProcess X}
    {𝒟 : Set (ℝ → Set X)} {A C : ℝ → Set X} (hA : IsPullbackAttractor U 𝒟 A)
    (hC_closed : ∀ t, IsClosed (C t)) (hC_attr : PullbackAttracts U C A) :
    ∀ t, A t ⊆ C t := fun t ↦ by
  have hlim : Tendsto (fun _ : ℝ ↦ Metric.hausdorffESemidist (A t) (C t)) atBot (𝓝 0) := by
    refine (pullbackAttracts_iff.mp hC_attr t).congr' ?_
    filter_upwards [eventually_le_atBot t] with s hst
    rw [hA.isInvariantFamily.image_eq hst]
  exact (hC_closed t).hausdorffESemidist_eq_zero_iff.mp
    (tendsto_nhds_unique tendsto_const_nhds hlim)

theorem IsPullbackAttractor.subset_of_isClosed_attracts_mem {U : EvolutionProcess X}
    {𝒟 : Set (ℝ → Set X)} {A C : ℝ → Set X} (hA : IsPullbackAttractor U 𝒟 A)
    (hC_closed : ∀ t, IsClosed (C t)) (hC_attr : ∀ D ∈ 𝒟, PullbackAttracts U C D) :
    ∀ t, A t ⊆ C t :=
  hA.subset_of_isClosed_attracts hC_closed (hC_attr A hA.mem)

/-- Uniqueness of `𝒟`-pullback attractors on Hausdorff extended-pseudometric spaces. -/
theorem IsPullbackAttractor.eq_of_isPullbackAttractor [T2Space X] {U : EvolutionProcess X}
    {𝒟 : Set (ℝ → Set X)} {A₁ A₂ : ℝ → Set X}
    (hA₁ : IsPullbackAttractor U 𝒟 A₁) (hA₂ : IsPullbackAttractor U 𝒟 A₂) : A₁ = A₂ :=
  funext fun t ↦ Subset.antisymm
    (hA₁.subset_of_isClosed_attracts (fun s ↦ (hA₂.isCompact s).isClosed)
      (hA₂.attracts hA₁.mem) t)
    (hA₂.subset_of_isClosed_attracts (fun s ↦ (hA₁.isCompact s).isClosed)
      (hA₁.attracts hA₂.mem) t)

end PullbackAttractorPredicate

end PullbackAttractorDefs

/-! ### 4. Crauel--Flandoli--Kloeden--Rasmussen existence and uniqueness theorem -/

section PullbackAttractorExistence

section GeneralExistence

variable {X : Type*}

/-- Nonemptiness of `pullbackOmegaLimit U B` when all `B t` are nonempty. -/
theorem nonempty_pullbackOmegaLimit [TopologicalSpace X] {U : EvolutionProcess X}
    {B : ℝ → Set X} (hB_ac : IsPullbackAsymptoticallyCompact U B)
    (hB_ne : ∀ t, (B t).Nonempty) (t : ℝ) : (pullbackOmegaLimit U B t).Nonempty := by
  let s : ℕ → ℝ := fun n ↦ t - (n : ℝ)
  have hs_bot : Tendsto s atTop atBot := tendsto_const_sub_natCast_atBot t
  obtain ⟨a, φ, hφ_mono, hφ_lim⟩ := isPullbackAsymptoticallyCompact_iff.mp hB_ac t s
    (fun n ↦ (hB_ne (s n)).some) (fun n ↦ sub_le_self t (Nat.cast_nonneg n)) hs_bot
    (fun n ↦ (hB_ne (s n)).some_mem)
  exact ⟨a, mem_pullbackOmegaLimit_of_tendsto (hs_bot.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall fun n ↦ (hB_ne (s (φ n))).some_mem) hφ_lim⟩

/-- Compactness of `pullbackOmegaLimit U B t` under `IsPullbackAsymptoticallyCompact U B`. -/
theorem isCompact_pullbackOmegaLimit_of_isPullbackAsymptoticallyCompact [PseudoMetricSpace X]
    {U : EvolutionProcess X} {B : ℝ → Set X} (hB_ac : IsPullbackAsymptoticallyCompact U B)
    (t : ℝ) : IsCompact (pullbackOmegaLimit U B t) := by
  rw [isCompact_iff_isSeqCompact]; intro x hx
  have h_approx : ∀ n : ℕ, ∃ s ≤ t - (n : ℝ), ∃ y ∈ B s,
      dist (U t s y) (x n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨z, hzu, hz_dist⟩ := Metric.mem_closure_iff.mp
      (mem_pullbackOmegaLimit_iff.mp (hx n) (t - n) (sub_le_self t (Nat.cast_nonneg n)))
      (1 / ((n : ℝ) + 1)) (by positivity)
    rcases mem_iUnion₂.mp hzu with ⟨r, hr, y, hy, rfl⟩
    exact ⟨r, hr, y, hy, by simpa only [dist_comm] using hz_dist⟩
  choose s hs_le y hy h_dist using h_approx
  have hs_bot : Tendsto s atTop atBot :=
    tendsto_atBot_mono hs_le (tendsto_const_sub_natCast_atBot t)
  obtain ⟨a, φ, hφ_mono, hφ_lim⟩ := isPullbackAsymptoticallyCompact_iff.mp hB_ac t s y
    (fun n ↦ (hs_le n).trans (sub_le_self t (Nat.cast_nonneg n))) hs_bot hy
  refine ⟨a, mem_pullbackOmegaLimit_of_tendsto (hs_bot.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall fun n ↦ hy (φ n)) hφ_lim, φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_nhds] at hφ_lim ⊢; intro ε hε
  have h_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hφ_mono.tendsto_atTop
  filter_upwards [hφ_lim (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp h_inv) (ε / 2) (half_pos hε)] with k hk₁ hk₂
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk₂
  change dist (x (φ k)) a < ε
  calc dist (x (φ k)) a ≤ dist (U t (s (φ k)) (y (φ k))) (x (φ k)) +
        dist (U t (s (φ k)) (y (φ k))) a := by rw [dist_comm (U t _ _)]; exact dist_triangle _ _ _
    _ < 1 / ((φ k : ℝ) + 1) + ε / 2 := add_lt_add (h_dist (φ k)) hk₁
    _ < ε / 2 + ε / 2 := add_lt_add_left hk₂ (ε / 2)
    _ = ε := add_halves ε

/-- `pullbackOmegaLimit U B` pullback-attracts `B` under `IsPullbackAsymptoticallyCompact U B`. -/
theorem pullbackAttracts_pullbackOmegaLimit_self [PseudoMetricSpace X]
    {U : EvolutionProcess X} {B : ℝ → Set X} (hB_ac : IsPullbackAsymptoticallyCompact U B) :
    PullbackAttracts U (pullbackOmegaLimit U B) B := by
  rw [pullbackAttracts_iff]; intro t; rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  by_contra h_not; rw [eventually_atBot] at h_not; push Not at h_not
  have h_ex : ∀ n : ℕ, ∃ s ≤ min t (-(n : ℝ)), ∃ y ∈ B s,
      ε < Metric.infEDist (U t s y) (pullbackOmegaLimit U B t) := fun n ↦ by
    rcases h_not (min t (-(n : ℝ))) with ⟨s, hs_le, hs_dist⟩
    rcases Metric.lt_hausdorffESemidist_iff.mp hs_dist with ⟨_, ⟨y, hy, rfl⟩, hlt⟩
    exact ⟨s, hs_le, y, hy, hlt⟩
  choose s hs_le y hy h_inf_gt using h_ex
  have hs_bot : Tendsto s atTop atBot := tendsto_atBot_mono
    (fun n ↦ (hs_le n).trans (min_le_right _ _))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨a, φ, hφ_mono, hφ_lim⟩ := isPullbackAsymptoticallyCompact_iff.mp hB_ac t s y
    (fun n ↦ (hs_le n).trans (min_le_left _ _)) hs_bot hy
  rcases ((EMetric.tendsto_nhds.mp hφ_lim) ε hε).exists with ⟨k, hk⟩
  exact not_lt_of_ge (Metric.infEDist_le_edist_of_mem <| mem_pullbackOmegaLimit_of_tendsto
    (hs_bot.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun n ↦ hy (φ n)) hφ_lim)
    (hk.trans (h_inf_gt (φ k)))

/-- Upgrading pullback attraction from a `𝒟`-pullback absorbing family `B` to all `D ∈ 𝒟`. -/
theorem pullbackAttracts_of_isPullbackAbsorbing [PseudoEMetricSpace X]
    {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {A B : ℝ → Set X}
    (hB_abs : IsPullbackAbsorbing U 𝒟 B) (hA_attr : PullbackAttracts U A B) :
    ∀ D ∈ 𝒟, PullbackAttracts U A D := by
  rw [pullbackAttracts_iff] at hA_attr; intro D hD
  rw [pullbackAttracts_iff]; intro t; rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eventually_atBot.mp ((ENNReal.tendsto_nhds_zero.mp (hA_attr t)) ε hε) with ⟨s₁', hs₁'⟩
  let s₁ := min s₁' t
  rcases isPullbackAbsorbing_iff.mp hB_abs D hD s₁ with ⟨s₀, hs₀_le_s₁, hsub⟩
  rw [eventually_atBot]
  refine ⟨s₀, fun r hr ↦ (Metric.hausdorffESemidist_mono_left ?_).trans
    (hs₁' s₁ (min_le_left _ _))⟩
  rw [← U.image_comp (hr.trans hs₀_le_s₁) (min_le_right _ _) (D r)]
  exact image_mono (hsub r hr)

/-- Strict invariance of `pullbackOmegaLimit U B` under `IsPullbackAsymptoticallyCompact U B`. -/
theorem isInvariantFamily_pullbackOmegaLimit [TopologicalSpace X] [FirstCountableTopology X]
    [T2Space X] {U : EvolutionProcess X} {B : ℝ → Set X}
    (hB_ac : IsPullbackAsymptoticallyCompact U B) :
    IsInvariantFamily U (pullbackOmegaLimit U B) := by
  rw [isInvariantFamily_iff]; intro t s hst
  refine Subset.antisymm (pullbackOmegaLimit_map_subset U B hst) fun x hx ↦ ?_
  obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (𝓝 x)
  have h_ex : ∀ n : ℕ, ∃ r ≤ s - (n : ℝ), ∃ y ∈ B r, U t r y ∈ V n := fun n ↦ by
    obtain ⟨z, hzV, hzu⟩ := mem_closure_iff_nhds.mp (mem_pullbackOmegaLimit_iff.mp hx (s - n)
      ((sub_le_self s (Nat.cast_nonneg n)).trans hst)) (V n) (hV.mem n)
    rcases mem_iUnion₂.mp hzu with ⟨r, hr, y, hy, rfl⟩; exact ⟨r, hr, y, hy, hzV⟩
  choose r hr_le y hy hVmem using h_ex
  have hr_s : ∀ n, r n ≤ s := fun n ↦ (hr_le n).trans (sub_le_self s (Nat.cast_nonneg n))
  have hr_bot : Tendsto r atTop atBot :=
    tendsto_atBot_mono hr_le (tendsto_const_sub_natCast_atBot s)
  obtain ⟨b, φ, hφ_mono, hφ_lim⟩ :=
    isPullbackAsymptoticallyCompact_iff.mp hB_ac s r y hr_s hr_bot hy
  have hUt_lim : Tendsto (fun n ↦ U t (r (φ n)) (y (φ n))) atTop (𝓝 (U t s b)) :=
    (((U.continuous_apply hst).tendsto b).comp hφ_lim).congr'
      (Eventually.of_forall fun n ↦ U.apply_comp (hr_s (φ n)) hst (y (φ n)))
  have hx_lim : Tendsto (fun n ↦ U t (r (φ n)) (y (φ n))) atTop (𝓝 x) :=
    hV.toHasBasis.tendsto_right_iff.mpr fun n _ ↦ eventually_atTop.mpr
      ⟨n, fun m hm ↦ hV.antitone (hm.trans (hφ_mono.id_le m)) (hVmem (φ m))⟩
  exact ⟨b, mem_pullbackOmegaLimit_of_tendsto (hr_bot.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall fun n ↦ hy (φ n)) hφ_lim, tendsto_nhds_unique hUt_lim hx_lim⟩

/-- Under Crauel--Flandoli--Kloeden--Rasmussen dissipativity hypotheses, `pullbackOmegaLimit U B`
is a `𝒟`-pullback attractor for `U`. -/
theorem isPullbackAttractor_pullbackOmegaLimit [PseudoMetricSpace X] [T2Space X]
    {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {B : ℝ → Set X}
    (hdown : ∀ D₁ D₂, D₂ ∈ 𝒟 → (∀ t, D₁ t ⊆ D₂ t) → D₁ ∈ 𝒟)
    (hB_mem : B ∈ 𝒟) (hB_closed : ∀ t, IsClosed (B t))
    (hB_abs : IsPullbackAbsorbing U 𝒟 B) (hB_ac : IsPullbackAsymptoticallyCompact U B) :
    IsPullbackAttractor U 𝒟 (pullbackOmegaLimit U B) :=
  isPullbackAttractor_iff.mpr
    ⟨isCompact_pullbackOmegaLimit_of_isPullbackAsymptoticallyCompact hB_ac,
      isInvariantFamily_pullbackOmegaLimit hB_ac,
      pullbackAttracts_of_isPullbackAbsorbing hB_abs
        (pullbackAttracts_pullbackOmegaLimit_self hB_ac),
      hdown _ B hB_mem fun t ↦
        (hB_abs.pullbackOmegaLimit_subset_closure hB_mem t).trans (hB_closed t).closure_eq.subset⟩

/-- Crauel--Flandoli--Kloeden--Rasmussen existence and uniqueness theorem for pullback attractors.
-/
theorem existsUnique_pullbackAttractor_of_dissipative [PseudoMetricSpace X] [T2Space X]
    {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {B : ℝ → Set X}
    (hdown : ∀ D₁ D₂, D₂ ∈ 𝒟 → (∀ t, D₁ t ⊆ D₂ t) → D₁ ∈ 𝒟)
    (hB_mem : B ∈ 𝒟) (hB_closed : ∀ t, IsClosed (B t))
    (hB_abs : IsPullbackAbsorbing U 𝒟 B) (hB_ac : IsPullbackAsymptoticallyCompact U B) :
    ∃! A : ℝ → Set X, IsPullbackAttractor U 𝒟 A :=
  ⟨pullbackOmegaLimit U B,
    isPullbackAttractor_pullbackOmegaLimit hdown hB_mem hB_closed hB_abs hB_ac,
    fun _ hA ↦ hA.eq_of_isPullbackAttractor
      (isPullbackAttractor_pullbackOmegaLimit hdown hB_mem hB_closed hB_abs hB_ac)⟩

theorem IsPullbackAttractor.eq_pullbackOmegaLimit [PseudoMetricSpace X] [T2Space X]
    {U : EvolutionProcess X} {𝒟 : Set (ℝ → Set X)} {A B : ℝ → Set X}
    (hA : IsPullbackAttractor U 𝒟 A) (hdown : ∀ D₁ D₂, D₂ ∈ 𝒟 → (∀ t, D₁ t ⊆ D₂ t) → D₁ ∈ 𝒟)
    (hB_mem : B ∈ 𝒟) (hB_closed : ∀ t, IsClosed (B t))
    (hB_abs : IsPullbackAbsorbing U 𝒟 B) (hB_ac : IsPullbackAsymptoticallyCompact U B) :
    A = pullbackOmegaLimit U B :=
  hA.eq_of_isPullbackAttractor
    (isPullbackAttractor_pullbackOmegaLimit hdown hB_mem hB_closed hB_abs hB_ac)

end GeneralExistence

section PullbackAttractorWitnesses

/-- The universe of uniformly bounded nonautonomous set families in a normed space `E`. -/
def boundedFamilySet (E : Type*) [NormedAddCommGroup E] : Set (ℝ → Set E) :=
  { D | ∃ R : ℝ, ∀ t : ℝ, D t ⊆ Metric.closedBall 0 R }

lemma mem_boundedFamilySet_iff {E : Type*} [NormedAddCommGroup E] {D : ℝ → Set E} :
    D ∈ boundedFamilySet E ↔ ∃ R : ℝ, ∀ t : ℝ, D t ⊆ Metric.closedBall 0 R := by
  rw [boundedFamilySet]; rfl

lemma boundedFamilySet_downward_closed (E : Type*) [NormedAddCommGroup E] :
    ∀ D₁ D₂ : ℝ → Set E, D₂ ∈ boundedFamilySet E → (∀ t, D₁ t ⊆ D₂ t) → D₁ ∈ boundedFamilySet E :=
  fun _ _ hD₂ hsub ↦ let ⟨R, hR⟩ := mem_boundedFamilySet_iff.mp hD₂
    mem_boundedFamilySet_iff.mpr ⟨R, fun t ↦ (hsub t).trans (hR t)⟩

private lemma exp_neg_mul_le_inv_pos {γ t r R' : ℝ} (hγ : 0 < γ) (hR' : 0 < R')
    (hr : r ≤ t - Real.log R' / γ) : Real.exp (-γ * (t - r)) ≤ 1 / R' := by
  rw [one_div, ← Real.exp_log hR', ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by nlinarith [(div_le_iff₀' hγ).mp (by linarith : Real.log R' / γ ≤
    t - r)])

/-- Positive witness (autonomous): for $\gamma > 0$ on a proper normed space `E`, `fun _ ↦ {0}` is
the unique `boundedFamilySet E`-pullback attractor for `expContractionProcess γ`. -/
theorem isPullbackAttractor_singleton_zero_expContractionProcess
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {γ : ℝ} (hγ : 0 < γ) :
    IsPullbackAttractor (expContractionProcess (E := E) γ) (boundedFamilySet E) (fun _ ↦ {0}) := by
  let U := expContractionProcess (E := E) γ; let B : ℝ → Set E := fun _ ↦ Metric.closedBall 0 1
  have hB_mem : B ∈ boundedFamilySet E := mem_boundedFamilySet_iff.mpr ⟨1, fun _ ↦ Subset.rfl⟩
  have hB_abs : IsPullbackAbsorbing U (boundedFamilySet E) B :=
    isPullbackAbsorbing_iff.mpr fun D hD t ↦ by
    rcases mem_boundedFamilySet_iff.mp hD with ⟨R, hR⟩
    let R' := max R 1; have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    refine ⟨t - Real.log R' / γ, sub_le_self t (div_nonneg (Real.log_nonneg (le_max_right R 1))
      hγ.le), fun r hr y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    simp only [B, Metric.mem_closedBall, dist_zero_right, U, expContractionProcess_apply,
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hx' : ‖x‖ ≤ R' :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR r hx : ‖x‖ ≤ R).trans
        (le_max_left R 1)
    exact ((mul_le_mul (exp_neg_mul_le_inv_pos hγ hR' hr) hx' (norm_nonneg _)
      (by positivity)).trans_eq (one_div_mul_cancel hR'.ne'))
  have h_att := isPullbackAttractor_pullbackOmegaLimit (boundedFamilySet_downward_closed E) hB_mem
    (fun _ ↦ Metric.isClosed_closedBall) hB_abs
    (isPullbackAsymptoticallyCompact_of_absorbing_isCompact
      (fun _ ↦ isCompact_closedBall (0 : E) 1)
        (fun t ↦ isPullbackAbsorbing_iff.mp hB_abs B hB_mem t))
  rwa [funext (pullbackOmegaLimit_closedBall_expContractionProcess hγ zero_le_one)] at h_att

/-- Positive nonautonomous witness on `ℝ`: `shiftedExpContractionProcess 1 Real.sin` admits the
non-constant moving singleton `t ↦ {Real.sin t}` as its unique pullback attractor. -/
theorem isPullbackAttractor_shiftedExpContractionProcess_sin :
    IsPullbackAttractor (shiftedExpContractionProcess (E := ℝ) 1 Real.sin)
      (boundedFamilySet ℝ) (fun t ↦ {Real.sin t}) ∧
    ¬ ∃ c : Set ℝ, ∀ t : ℝ, ({Real.sin t} : Set ℝ) = c := by
  let U := shiftedExpContractionProcess (E := ℝ) 1 Real.sin
  let B : ℝ → Set ℝ := fun _ ↦ Metric.closedBall 0 2
  have hB_mem : B ∈ boundedFamilySet ℝ := mem_boundedFamilySet_iff.mpr ⟨2, fun _ ↦ Subset.rfl⟩
  have hB_abs : IsPullbackAbsorbing U (boundedFamilySet ℝ) B :=
    isPullbackAbsorbing_iff.mpr fun D hD t ↦ by
    rcases mem_boundedFamilySet_iff.mp hD with ⟨R, hR⟩
    let R' := max R 0 + 1; have hR' : 0 < R' := by positivity
    refine ⟨t - Real.log R', sub_le_self t (Real.log_nonneg (by linarith [le_max_right R 0])),
      fun r hr y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    have hx_abs : |x| ≤ max R 0 :=
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR r hx : |x| ≤ R).trans
        (le_max_left R 0)
    have hexp := exp_neg_mul_le_inv_pos zero_lt_one hR' (by simpa only [div_one] using hr)
    simp only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero, U,
      shiftedExpContractionProcess_apply, smul_eq_mul]
    calc |Real.exp (-(1 : ℝ) * (t - r)) * (x - Real.sin r) + Real.sin t|
      _ ≤ Real.exp (-(1 : ℝ) * (t - r)) * |x - Real.sin r| + |Real.sin t| := by
        simpa only [abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using
          abs_add_le (Real.exp (-(1 : ℝ) * (t - r)) * (x - Real.sin r)) (Real.sin t)
      _ ≤ (1 / R') * R' + 1 := add_le_add (mul_le_mul hexp
          ((abs_sub _ _).trans (add_le_add hx_abs (Real.abs_sin_le_one r)))
          (abs_nonneg _) (by positivity)) (Real.abs_sin_le_one t)
      _ = 2 := by rw [one_div_mul_cancel hR'.ne']; norm_num
  have h_att := isPullbackAttractor_pullbackOmegaLimit (boundedFamilySet_downward_closed ℝ) hB_mem
    (fun _ ↦ Metric.isClosed_closedBall) hB_abs
    (isPullbackAsymptoticallyCompact_of_absorbing_isCompact
      (fun _ ↦ isCompact_closedBall (0 : ℝ) 2)
        (fun t ↦ isPullbackAbsorbing_iff.mp hB_abs B hB_mem t))
  have h_eq : pullbackOmegaLimit U B = fun t ↦ {Real.sin t} := funext fun t ↦ Subset.antisymm
    ((pullbackOmegaLimit_mono U fun r _ x hx ↦ by
        simp only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
        simp only [Metric.mem_closedBall, Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add hx (Real.abs_sin_le_one r)).trans
          (by norm_num))).trans
      (pullbackOmegaLimit_closedBall_shiftedExpContractionProcess Real.sin zero_lt_one
        (R := 3) (by norm_num) t).subset)
    ((pullbackOmegaLimit_closedBall_shiftedExpContractionProcess Real.sin zero_lt_one
        (R := 1) zero_le_one t).superset.trans
      (pullbackOmegaLimit_mono U fun r _ x hx ↦ by
        simp only [Metric.mem_closedBall, Real.dist_eq] at hx
        simp only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have htri : |x| ≤ |x - Real.sin r| + |Real.sin r| := by
          simpa only [sub_add_cancel] using abs_add_le (x - Real.sin r) (Real.sin r)
        exact htri.trans (by linarith [Real.abs_sin_le_one r])))
  refine ⟨h_eq ▸ h_att, fun ⟨c, hc⟩ ↦ ?_⟩
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := by
    have hmem : (1 : ℝ) ∈ c := by rw [← hc (Real.pi / 2)]; simp
    simp [← hc 0] at hmem
  norm_num at h1

private lemma two_le_infEDist_of_subset_closedBall {A : Set ℝ} {M x : ℝ}
    (hA : A ⊆ Metric.closedBall 0 M) (hx : M + 2 ≤ x) : (2 : ℝ≥0∞) ≤ Metric.infEDist x A :=
  Metric.le_infEDist.mpr fun a ha ↦ by
    have haM : |a| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hA ha
    have hreal : (2 : ℝ) ≤ dist x a := by
      rw [Real.dist_eq]; linarith [le_abs_self (x - a), abs_le.mp haM]
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (dist x a) := ENNReal.ofReal_le_ofReal hreal
      _ = edist x a := (edist_dist _ _).symm

/-- Negative witness: `expContractionProcess γ` ($\gamma < 0$) on `ℝ` has no pullback attractor. -/
theorem not_exists_isPullbackAttractor_expContractionProcess_neg {γ : ℝ} (hγ : γ < 0) :
    ¬ ∃ A : ℝ → Set ℝ,
      IsPullbackAttractor (expContractionProcess (E := ℝ) γ) (boundedFamilySet ℝ) A := by
  rintro ⟨A, hA⟩; let D : ℝ → Set ℝ := fun _ ↦ {1}
  have hD : D ∈ boundedFamilySet ℝ := mem_boundedFamilySet_iff.mpr ⟨1, fun _ x hx ↦ by
    simp only [D, mem_singleton_iff] at hx; simp [hx, Metric.mem_closedBall]⟩
  obtain ⟨M, hM⟩ := (hA.isCompact 0).isBounded.subset_closedBall 0
  rcases eventually_atBot.mp ((ENNReal.tendsto_nhds_zero.mp
    (pullbackAttracts_iff.mp (hA.attracts hD) 0)) (1 : ℝ≥0∞) one_pos) with ⟨s₀, hs₀⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.mp ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop
    (neg_pos.mpr hγ) (tendsto_const_sub_atBot_atTop tendsto_id 0))) (Ioi_mem_atTop (M + 2)))
  let s := min s₁ (min s₀ 0)
  have hgt : M + 2 < Real.exp (-γ * (0 - s)) := hs₁ s (min_le_left s₁ (min s₀ 0))
  have h2 := two_le_infEDist_of_subset_closedBall hM hgt.le
  have hmem : Real.exp (-γ * (0 - s)) ∈ expContractionProcess (E := ℝ) γ 0 s '' D s :=
    ⟨1, mem_singleton 1, by simp [expContractionProcess_apply]⟩
  exact not_lt_of_ge (h2.trans ((Metric.infEDist_le_hausdorffESemidist hmem).trans
    (hs₀ s ((min_le_right _ _).trans (min_le_left _ _))))) (by norm_num : (1 : ℝ≥0∞) < 2)

/-- Negative witness: `expContractionProcess 0` on `ℝ` has no pullback attractor. -/
theorem not_exists_isPullbackAttractor_expContractionProcess_zero :
    ¬ ∃ A : ℝ → Set ℝ,
      IsPullbackAttractor (expContractionProcess (E := ℝ) 0) (boundedFamilySet ℝ) A := by
  rintro ⟨A, hA⟩; obtain ⟨M, hM⟩ := (hA.isCompact 0).isBounded.subset_closedBall 0
  let M' := max M 0 + 2; let D : ℝ → Set ℝ := fun _ ↦ {M'}
  have hD : D ∈ boundedFamilySet ℝ := mem_boundedFamilySet_iff.mpr ⟨M', fun _ x hx ↦ by
    simp only [D, mem_singleton_iff] at hx
    simp only [hx, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact le_of_eq (abs_of_nonneg (by positivity))⟩
  rcases eventually_atBot.mp ((ENNReal.tendsto_nhds_zero.mp
    (pullbackAttracts_iff.mp (hA.attracts hD) 0)) (1 : ℝ≥0∞) one_pos) with ⟨s₀, hs₀⟩
  have h2 := two_le_infEDist_of_subset_closedBall hM (by linarith [le_max_left M 0] : M + 2 ≤ M')
  have hmem : M' ∈ expContractionProcess (E := ℝ) 0 0 s₀ '' D s₀ :=
    ⟨M', mem_singleton M', by simp [expContractionProcess_apply]⟩
  exact not_lt_of_ge (h2.trans ((Metric.infEDist_le_hausdorffESemidist hmem).trans
    (hs₀ s₀ le_rfl))) (by norm_num : (1 : ℝ≥0∞) < 2)

end PullbackAttractorWitnesses

end PullbackAttractorExistence

/-! ### 5. Continuous and discrete exponential dichotomies and admissibility -/

section ExponentialDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform continuous-time exponential dichotomy on $\mathbb{R}$ for `T : ℝ → ℝ → X →L[ℝ] X`. -/
def HasExponentialDichotomy (T : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  Dynamics.HasUniformContMuDichotomyOn Set.univ T Real.exp

lemma hasExponentialDichotomy_def (T : ℝ → ℝ → X →L[ℝ] X) :
    HasExponentialDichotomy T = Dynamics.HasUniformContMuDichotomyOn Set.univ T Real.exp := by
  rw [HasExponentialDichotomy]

@[simp] lemma hasExponentialDichotomy_iff {T : ℝ → ℝ → X →L[ℝ] X} :
    HasExponentialDichotomy T ↔ Dynamics.HasUniformContMuDichotomyOn Set.univ T Real.exp := by
  rw [hasExponentialDichotomy_def]

private lemma exp_div_exp_rpow_neg {ν t s u : ℝ} :
    (Real.exp t / Real.exp s) ^ (-ν) * Real.exp u ^ (0 : ℝ) = Real.exp (-ν * (t - s)) := by
  rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s) (-ν)]

/-- Explicit exponential-bound equivalence for `HasExponentialDichotomy T`. -/
theorem hasExponentialDichotomy_iff_exp_bounds {T : ℝ → ℝ → X →L[ℝ] X} :
    HasExponentialDichotomy T ↔
      ∃ (ν N : ℝ) (P : ℝ → X →L[ℝ] X),
        0 < ν ∧ 1 ≤ N ∧ (∀ t : ℝ, IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, s ≤ t → (T t s).comp (P s) = (P t).comp (T t s)) ∧
        (∀ t s : ℝ, s ≤ t → Dynamics.RestrictsToKerEquiv (T t s) (P s) (P t)) ∧
        (∀ t s : ℝ, s ≤ t → ‖(T t s).comp (P s)‖ ≤ N * Real.exp (-ν * (t - s))) ∧
        (∀ t s : ℝ, t ≤ s →
          ‖(Dynamics.contEvolBack T P t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
            N * Real.exp (-ν * (s - t))) := by
  rw [hasExponentialDichotomy_iff, Dynamics.hasUniformContMuDichotomyOn_iff]
  simp_rw [Dynamics.hasContMuDichotomyOn_iff, Dynamics.hasContMuDichotomyOnWith_iff]; constructor
  · rintro ⟨ν, N, P, hν, _, hN, hidem, hcomm, hker, hfwd, hbwd⟩
    exact ⟨ν, N, P, hν, hN, fun t ↦ hidem t (mem_univ t),
      fun t s hst ↦ hcomm t (mem_univ t) s (mem_univ s) hst,
      fun t s hst ↦ hker t (mem_univ t) s (mem_univ s) hst,
      fun t s hst ↦ by
        simpa only [mul_assoc, exp_div_exp_rpow_neg] using hfwd t (mem_univ t) s (mem_univ s) hst,
      fun t s hts ↦ by
        simpa only [mul_assoc, exp_div_exp_rpow_neg] using hbwd t (mem_univ t) s (mem_univ s) hts⟩
  · rintro ⟨ν, N, P, hν, hN, hidem, hcomm, hker, hfwd, hbwd⟩
    exact ⟨ν, N, P, hν, le_rfl, hN, fun t _ ↦ hidem t, fun t _ s _ hst ↦ hcomm t s hst,
      fun t _ s _ hst ↦ hker t s hst,
      fun t _ s _ hst ↦ by rw [mul_assoc, exp_div_exp_rpow_neg]; exact hfwd t s hst,
      fun t _ s _ hts ↦ by rw [mul_assoc, exp_div_exp_rpow_neg]; exact hbwd t s hts⟩

/-- Equivalence between `HasExponentialDichotomy T` and $C_b(\mathbb{R}, X)$-admissibility. -/
theorem hasExponentialDichotomy_iff_isAdmissibleOnBCF [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : Dynamics.IsWholeLineEvolutionFamily T)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s))) :
    HasExponentialDichotomy T ↔ Dynamics.IsAdmissibleOnBCF T := by
  rw [hasExponentialDichotomy_iff]
  exact Dynamics.hasUniformContMuDichotomyOn_univ_exp_iff_isAdmissibleOnBCF hT hK ha hbound

theorem HasExponentialDichotomy.isAdmissibleOnBCF [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : Dynamics.IsWholeLineEvolutionFamily T)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hdich : HasExponentialDichotomy T) : Dynamics.IsAdmissibleOnBCF T :=
  (hasExponentialDichotomy_iff_isAdmissibleOnBCF hT hK ha hbound).mp hdich

/-- Green operator `Dynamics.greenSolCLM` for an evolution family with `HasExponentialDichotomy`. -/
theorem HasExponentialDichotomy.greenSolCLM_isMildWholeLineSol [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : Dynamics.IsWholeLineEvolutionFamily T)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hdich : HasExponentialDichotomy T) :
    let hadm := hdich.isAdmissibleOnBCF hT hK ha hbound
    let Γ := Dynamics.greenSolCLM hT hK.le ha.le hbound hadm
    (∀ y : ℝ →ᵇ X, Dynamics.IsMildWholeLineSol T y (Γ y)) ∧
      (∀ y x : ℝ →ᵇ X, Dynamics.IsMildWholeLineSol T y x → x = Γ y) := by
  intro hadm Γ; exact ⟨fun y ↦ Dynamics.isMildWholeLineSol_iff.mpr fun t s hst ↦
      by rw [Dynamics.greenSolCLM_apply]; exact Dynamics.greenSolFun_spec hadm y hst,
    fun y x hx ↦ by
      rw [Dynamics.greenSolCLM_apply]
      exact Dynamics.greenSolFun_unique hadm (Dynamics.isMildWholeLineSol_iff.mp hx)⟩

/-- Positive witness: `Dynamics.expContractionEvol` admits `HasExponentialDichotomy`. -/
theorem hasExponentialDichotomy_expContractionEvol :
    HasExponentialDichotomy (Dynamics.expContractionEvol (X := X)) := by
  rw [hasExponentialDichotomy_iff, Dynamics.hasUniformContMuDichotomyOn_iff]
  exact ⟨1, 1, fun _ ↦ ContinuousLinearMap.id ℝ X,
    Dynamics.hasContMuDichotomyOnWith_expContractionEvol⟩

/-- Negative witness: `fun _ _ ↦ ContinuousLinearMap.id ℝ X` fails `HasExponentialDichotomy`. -/
theorem not_hasExponentialDichotomy_id [Nontrivial X] :
    ¬ HasExponentialDichotomy (fun _ _ ↦ ContinuousLinearMap.id ℝ X) := by
  rw [hasExponentialDichotomy_iff, Dynamics.hasUniformContMuDichotomyOn_iff]
  simp_rw [Dynamics.hasContMuDichotomyOn_iff, Dynamics.hasContMuDichotomyOnWith_iff]
  rintro ⟨ν, N, P, hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  exact Dynamics.not_hasContMuDichotomyOn_id_of_lt hν
    ⟨N, P, hν, hε, hN, fun t _ ↦ hidem t (mem_univ t),
      fun t _ s _ hst ↦ hcomm t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hst ↦ hker t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hst ↦ hfwd t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hts ↦ hbwd t (mem_univ t) s (mem_univ s) hts⟩

/-! #### Discrete-time exponential dichotomy and discrete Green-kernel BIBO invertibility -/

/-- Uniform discrete-time exponential dichotomy on $\mathbb{N}$ for $x_{n+1} = A_n x_n$. -/
def HasDiscreteExponentialDichotomy (A : ℕ → X →L[ℝ] X) : Prop :=
  ∃ ν : ℝ, Dynamics.HasDiscreteMuDichotomy A Dynamics.discreteExpRate ν 0

lemma hasDiscreteExponentialDichotomy_def (A : ℕ → X →L[ℝ] X) : HasDiscreteExponentialDichotomy A =
    ∃ ν : ℝ, Dynamics.HasDiscreteMuDichotomy A Dynamics.discreteExpRate ν 0 := by
  rw [HasDiscreteExponentialDichotomy]

@[simp] lemma hasDiscreteExponentialDichotomy_iff {A : ℕ → X →L[ℝ] X} :
    HasDiscreteExponentialDichotomy A ↔
      ∃ ν : ℝ, Dynamics.HasDiscreteMuDichotomy A Dynamics.discreteExpRate ν 0 := by
  rw [hasDiscreteExponentialDichotomy_def]

private lemma discreteExpRate_div_rpow_neg {ν : ℝ} {m k j : ℕ} :
    (Dynamics.discreteExpRate m / Dynamics.discreteExpRate k) ^ (-ν) *
        (Dynamics.discreteExpRate j) ^ (0 : ℝ) = Real.exp (-ν * ((m : ℝ) - (k : ℝ))) := by
  simp only [Dynamics.discreteExpRate_apply, Real.rpow_zero, mul_one, ← Real.exp_sub,
    ← Real.exp_mul, mul_comm ((m : ℝ) - (k : ℝ)) (-ν)]

/-- Explicit exponential decay characterization of `HasDiscreteExponentialDichotomy A`. -/
theorem hasDiscreteExponentialDichotomy_iff_exp_bounds {A : ℕ → X →L[ℝ] X} :
    HasDiscreteExponentialDichotomy A ↔
      ∃ (ν N : ℝ) (P : ℕ → X →L[ℝ] X),
        0 < ν ∧ 1 ≤ N ∧ (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
        (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
        (∀ k : ℕ, 1 ≤ k → Dynamics.IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
        (∀ m k : ℕ, 1 ≤ k → k ≤ m →
          ‖(Dynamics.discreteEvol A m k).comp (P k)‖ ≤ N * Real.exp (-ν * ((m : ℝ) - (k : ℝ)))) ∧
        (∀ m k : ℕ, 1 ≤ m → m ≤ k →
          ‖Dynamics.discreteEvolBack A P m k‖ ≤ N * Real.exp (-ν * ((k : ℝ) - (m : ℝ)))) := by
  rw [hasDiscreteExponentialDichotomy_iff]
  simp_rw [Dynamics.hasDiscreteMuDichotomy_iff, Dynamics.hasDiscreteMuDichotomyRel_iff,
    Dynamics.hasDiscreteMuDichotomyWith_iff]; constructor
  · rintro ⟨ν, P, N, hν, _, hN, hidem, hcomm, hiso, hfwd, hbwd⟩
    exact ⟨ν, N, P, hν, hN, hidem, hcomm, hiso,
      fun m k hk hkm ↦ by simpa only [mul_assoc,
        discreteExpRate_div_rpow_neg] using hfwd m k hk hkm,
      fun m k hm hmk ↦ by simpa only [mul_assoc,
        discreteExpRate_div_rpow_neg] using hbwd m k hm hmk⟩
  · rintro ⟨ν, N, P, hν, hN, hidem, hcomm, hiso, hfwd, hbwd⟩
    exact ⟨ν, P, N, hν, le_rfl, hN, hidem, hcomm, hiso,
      fun m k hk hkm ↦ by rw [mul_assoc, discreteExpRate_div_rpow_neg]; exact hfwd m k hk hkm,
      fun m k hm hmk ↦ by rw [mul_assoc, discreteExpRate_div_rpow_neg]; exact hbwd m k hm hmk⟩

private lemma discreteEvolBack_apply_discreteEvol_of_mem_ker
    {A P : ℕ → X →L[ℝ] X} {m k : ℕ} (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hcomm : (Dynamics.discreteEvol A k m).comp (P m) = (P k).comp (Dynamics.discreteEvol A k m))
    (hiso : Dynamics.IsKerIsomorphism (Dynamics.discreteEvol A k m) (P m) (P k))
    {v : X} (hv : v ∈ LinearMap.ker (P m : X →ₗ[ℝ] X)) :
    Dynamics.discreteEvolBack A P m k (Dynamics.discreteEvol A k m v) = v := by
  let v₀ := Dynamics.discreteEvol A k m v; let w := Dynamics.discreteEvolBack A P m k v₀
  have hw_ker := Dynamics.discreteEvolBack_apply_mem_ker hmk hPk hiso v₀
  have hcomp_v : Dynamics.discreteEvol A k m w = v₀ := by
    have hc := DFunLike.congr_fun (Dynamics.discreteEvol_comp_discreteEvolBack hmk hPk hiso) v₀
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at hc
    have hPkv : P k v₀ = 0 := by
      have hc' := DFunLike.congr_fun hcomm v; simp only [ContinuousLinearMap.comp_apply] at hc'
      have hPm0 : P m v = 0 := LinearMap.mem_ker.mp hv
      rw [← hc', hPm0, map_zero]
    rw [hc, hPkv, sub_zero]
  rcases Dynamics.isKerIsomorphism_iff.mp hiso with ⟨e, he⟩
  have hcomp_sub : (e ⟨w, hw_ker⟩ : X) = (e ⟨v, hv⟩ : X) := by
    rw [he ⟨w, hw_ker⟩, he ⟨v, hv⟩, hcomp_v]
  exact congrArg Subtype.val (e.injective (Subtype.ext hcomp_sub))

private lemma discreteGreenFwd_step (A P : ℕ → X →L[ℝ] X) (y : ℕ → X) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ico 1 (n + 1), Dynamics.discreteEvol A (n + 1) (k + 1) (P (k + 1) (y k))) =
      A n (∑ k ∈ Finset.Ico 1 n, Dynamics.discreteEvol A n (k + 1) (P (k + 1) (y k))) +
        P (n + 1) (y n) := by
  rw [Finset.sum_Ico_succ_top hn, Dynamics.discreteEvol_self, ContinuousLinearMap.id_apply, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← ContinuousLinearMap.comp_apply (A n),
    ← Dynamics.discreteEvol_succ_left A (Finset.mem_Ico.mp hk).2]

private lemma discreteGreenBwd_step {A P : ℕ → X →L[ℝ] X}
    (hidem : ∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k))
    (hiso_ev : ∀ m n : ℕ, 1 ≤ n → n ≤ m →
      Dynamics.IsKerIsomorphism (Dynamics.discreteEvol A m n) (P n) (P m))
    {y : ℕ → X} {n : ℕ} (hn : 1 ≤ n)
    (hs : Summable (fun d : ℕ ↦ Dynamics.discreteEvolBack A P n (n + 1 + d) (y (n + d)))) :
    A n (∑' d : ℕ, Dynamics.discreteEvolBack A P n (n + 1 + d) (y (n + d))) =
      (ContinuousLinearMap.id ℝ X - P (n + 1)) (y n) +
        ∑' d : ℕ, Dynamics.discreteEvolBack A P (n + 1) (n + 1 + 1 + d) (y (n + 1 + d)) := by
  rw [(A n).map_tsum hs, ((A n).summable hs).tsum_eq_zero_add]; congr 1
  · rw [add_zero, add_zero, ← Dynamics.discreteEvol_succ_self A n, ← ContinuousLinearMap.comp_apply,
      Dynamics.discreteEvol_comp_discreteEvolBack (by omega) (hidem (n + 1) (by omega))
        (hiso_ev (n + 1) n hn (by omega))]
  · refine tsum_congr fun d ↦ ?_
    have hback := Dynamics.discreteEvolBack_comp (A := A) (P := P) (m := n) (n := n + 1)
      (k := n + 1 + (d + 1)) (by omega) (by omega) (hidem (n + 1) (by omega))
      (hidem (n + 1 + (d + 1)) (by omega)) (hiso_ev (n + 1) n hn (by omega))
      (hiso_ev (n + 1 + (d + 1)) (n + 1) (by omega) (by omega))
    have hmem := Dynamics.discreteEvolBack_apply_mem_ker (A := A) (P := P) (m := n + 1)
      (k := n + 1 + (d + 1)) (by omega) (hidem (n + 1 + (d + 1)) (by omega))
      (hiso_ev (n + 1 + (d + 1)) (n + 1) (by omega) (by omega)) (y (n + (d + 1)))
    have hA_back : (A n).comp (Dynamics.discreteEvolBack A P n (n + 1)) =
        ContinuousLinearMap.id ℝ X - P (n + 1) := by
      rw [← Dynamics.discreteEvol_succ_self A n]
      exact Dynamics.discreteEvol_comp_discreteEvolBack (by omega) (hidem (n + 1) (by omega))
        (hiso_ev (n + 1) n hn (by omega))
    have hstep : A n (Dynamics.discreteEvolBack A P n (n + 1 + (d + 1)) (y (n + (d + 1)))) =
        (ContinuousLinearMap.id ℝ X - P (n + 1))
          (Dynamics.discreteEvolBack A P (n + 1) (n + 1 + (d + 1)) (y (n + (d + 1)))) := by
      rw [← hback, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (A n), hA_back]
    have hP0 : P (n + 1)
        (Dynamics.discreteEvolBack A P (n + 1) (n + 1 + (d + 1)) (y (n + (d + 1)))) = 0 :=
      LinearMap.mem_ker.mp hmem
    rw [hstep, sub_apply, ContinuousLinearMap.id_apply, hP0, sub_zero,
      show n + 1 + (d + 1) = n + 1 + 1 + d by omega, show n + (d + 1) = n + 1 + d by omega]

private lemma discreteGreenFwd_norm_le {A P : ℕ → X →L[ℝ] X} {ν N C : ℝ}
    (hν : 0 < ν) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hfwd : ∀ m k : ℕ, 1 ≤ k → k ≤ m →
      ‖(Dynamics.discreteEvol A m k).comp (P k)‖ ≤ N * Real.exp (-ν * ((m : ℝ) - (k : ℝ))))
    {y : ℕ → X} (hy : ∀ k : ℕ, ‖y k‖ ≤ C) (n : ℕ) :
    ‖∑ k ∈ Finset.Ico 1 n, Dynamics.discreteEvol A n (k + 1) (P (k + 1) (y k))‖ ≤
      N * (1 / (1 - Real.exp (-ν))) * C := by
  let r := Real.exp (-ν); have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν)
  have hsum_le :
      ‖∑ k ∈ Finset.Ico 1 n, Dynamics.discreteEvol A n (k + 1) (P (k + 1) (y k))‖ ≤
        ∑ k ∈ Finset.Ico 1 n, N * Real.exp (-ν * ((n : ℝ) - ((k + 1 : ℕ) : ℝ))) * C :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
      rw [← ContinuousLinearMap.comp_apply (Dynamics.discreteEvol A n (k + 1))]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hfwd n (k + 1) (by omega) (Finset.mem_Ico.mp hk).2) (hy k) (norm_nonneg _)
        (by positivity)))
  have hrew : (∑ k ∈ Finset.Ico 1 n, N * Real.exp (-ν * ((n : ℝ) - ((k + 1 : ℕ) : ℝ))) * C) =
      N * C * ∑ k ∈ Finset.Ico 1 n, r ^ (n - (k + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show Real.exp (-ν * ((n : ℝ) - ((k + 1 : ℕ) : ℝ))) = r ^ (n - (k + 1)) by
      rw [← Nat.cast_sub (Finset.mem_Ico.mp hk).2, mul_comm (-ν), Real.exp_nat_mul]]; ring
  have h_inj : ∑ k ∈ Finset.Ico 1 n, r ^ (n - (k + 1)) ≤ ∑ d ∈ Finset.range n, r ^ d :=
    Finset.sum_le_sum_of_injOn (fun k ↦ n - (k + 1))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        dsimp only at heq
        have h₁ := (Finset.mem_Ico.mp hk₁).2; have h₂ := (Finset.mem_Ico.mp hk₂).2; omega)
      (fun d hd ↦ by
        rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
        have hk1 := (Finset.mem_Ico.mp hk).1; have hk2 := (Finset.mem_Ico.mp hk).2
        exact Finset.mem_range.mpr (by omega))
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ pow_nonneg hr_nn _)
  have h_tsum : ∑ d ∈ Finset.range n, r ^ d ≤ 1 / (1 - r) := by
    rw [one_div, ← tsum_geometric_of_lt_one hr_nn hr_lt]
    exact (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum (Finset.range n)
      fun _ _ ↦ pow_nonneg hr_nn _
  exact (hsum_le.trans (hrew ▸ mul_le_mul_of_nonneg_left (h_inj.trans h_tsum)
    (mul_nonneg hN hC))).trans_eq (by ring)

/-- Discrete Green-kernel BIBO existence and uniqueness on $\mathbb{N}$. -/
theorem HasDiscreteExponentialDichotomy.existsUnique_bounded_mild_sol [CompleteSpace X]
    {A : ℕ → X →L[ℝ] X} (hdich : HasDiscreteExponentialDichotomy A) :
    ∃ (P : ℕ → X →L[ℝ] X) (L : ℝ), 0 ≤ L ∧ (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
      ∀ {C : ℝ} {y : ℕ → X}, 0 ≤ C → (∀ n : ℕ, ‖y n‖ ≤ C) →
        ∃! x : ℕ → X, x 0 = 0 ∧ P 1 (x 1) = 0 ∧ (∀ n : ℕ, ‖x n‖ ≤ L * C) ∧
          ∀ n : ℕ, 1 ≤ n → x (n + 1) = A n (x n) + y n := by
  rcases hasDiscreteExponentialDichotomy_iff_exp_bounds.mp hdich with
    ⟨ν, N, P, hν, hN, hidem, hcomm, hiso, hfwd, hbwd⟩
  have hcomm_ev := (Dynamics.discreteEvol_commute_proj_iff A P).mp hcomm
  have hiso_ev := (Dynamics.discreteEvol_isKerIsomorphism_iff A P).mp hiso
  let r : ℝ := Real.exp (-ν); have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν)
  have hsum_geom : Summable (fun d : ℕ ↦ r ^ d) := summable_geometric_of_lt_one hr_nn hr_lt
  have hL_nn : 0 ≤ N * ((1 + r) / (1 - r)) := by have : 0 < 1 - r := sub_pos.mpr hr_lt; positivity
  refine ⟨P, N * ((1 + r) / (1 - r)), hL_nn, hidem, fun {C} {y} hC hy ↦ ?_⟩
  have hbwd_le : ∀ (n d : ℕ), 1 ≤ n →
      ‖Dynamics.discreteEvolBack A P n (n + 1 + d) (y (n + d))‖ ≤ N * C * r * r ^ d :=
        fun n d hn ↦ by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hb := hbwd n (n + 1 + d) hn (by omega)
    rw [show Real.exp (-ν * (((n + 1 + d : ℕ) : ℝ) - (n : ℝ))) = r * r ^ d by
      rw [show (((n + 1 + d : ℕ) : ℝ) - (n : ℝ)) = 1 + (d : ℝ) by push_cast; ring,
        mul_add, mul_one, Real.exp_add, mul_comm (-ν), Real.exp_nat_mul]] at hb
    exact (mul_le_mul hb (hy (n + d)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h_sum : ∀ n : ℕ, 1 ≤ n →
      Summable (fun d : ℕ ↦ Dynamics.discreteEvolBack A P n (n + 1 + d) (y (n + d))) :=
    fun n hn ↦ Summable.of_norm_bounded (hsum_geom.mul_left (N * C * r))
      fun d ↦ by simpa only [mul_assoc] using hbwd_le n d hn
  let xS : ℕ → X := fun n ↦
    ∑ k ∈ Finset.Ico 1 n, Dynamics.discreteEvol A n (k + 1) (P (k + 1) (y k))
  let xU : ℕ → X := fun n ↦ ∑' d : ℕ, Dynamics.discreteEvolBack A P n (n + 1 + d) (y (n + d))
  let x : ℕ → X := fun n ↦ if n = 0 then 0 else xS n - xU n
  have hx_eq : ∀ n : ℕ, 1 ≤ n → x (n + 1) = A n (x n) + y n := fun n hn ↦ by
    simp only [x, Nat.ne_of_gt hn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    dsimp only [xS, xU]
    rw [discreteGreenFwd_step A P y hn, map_sub,
      discreteGreenBwd_step hidem hiso_ev hn (h_sum n hn)]
    simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
  have hx_bd : ∀ n : ℕ, ‖x n‖ ≤ N * ((1 + r) / (1 - r)) * C := fun n ↦ by
    by_cases hn0 : n = 0
    · simp only [x, hn0, ↓reduceIte, norm_zero]; exact mul_nonneg hL_nn hC
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0; simp only [x, hn0, ↓reduceIte]
      have h_norm_sum : Summable (fun d : ℕ ↦
          ‖Dynamics.discreteEvolBack A P n (n + 1 + d) (y (n + d))‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ hbwd_le n d hn)
          (hsum_geom.mul_left (N * C * r))
      have hxU_bd : ‖xU n‖ ≤ N * (r / (1 - r)) * C :=
        (norm_tsum_le_tsum_norm h_norm_sum).trans <| (h_norm_sum.tsum_le_tsum
          (fun d ↦ hbwd_le n d hn) (hsum_geom.mul_left (N * C * r))).trans_eq <| by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]; ring
      calc ‖xS n - xU n‖ ≤ ‖xS n‖ + ‖xU n‖ := norm_sub_le _ _
        _ ≤ N * (1 / (1 - r)) * C + N * (r / (1 - r)) * C :=
          add_le_add (discreteGreenFwd_norm_le hν (zero_le_one.trans hN) hC hfwd hy n) hxU_bd
        _ = N * ((1 + r) / (1 - r)) * C := by ring
  have hx_P1 : P 1 (x 1) = 0 := by
    have hxU1 : P 1 (xU 1) = 0 := by
      simp only [xU]; rw [(P 1).map_tsum (h_sum 1 le_rfl)]
      have hzero : (fun d : ℕ ↦ P 1 (Dynamics.discreteEvolBack A P 1 (1 + 1 + d) (y (1 + d)))) =
          fun _ ↦ 0 := funext fun d ↦ LinearMap.mem_ker.mp
        (Dynamics.discreteEvolBack_apply_mem_ker (by omega) (hidem (1 + 1 + d) (by omega))
          (hiso_ev (1 + 1 + d) 1 le_rfl (by omega)) (y (1 + d)))
      simp [hzero]
    simp [x, xS, hxU1]
  refine ⟨x, ⟨rfl, hx_P1, hx_bd, hx_eq⟩, fun z ⟨hz0, hzP1, hz_bd, hz_eq⟩ ↦ ?_⟩
  funext m; by_cases hm0 : m = 0
  · have hx0 : x 0 = 0 := rfl; rw [hm0, hz0, hx0]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h_diff_evol : ∀ k m₀ : ℕ, 1 ≤ m₀ → m₀ ≤ k →
        z k - x k = Dynamics.discreteEvol A k m₀ (z m₀ - x m₀) := fun k m₀ hm₀ hmk ↦ by
      induction k, hmk using Nat.le_induction with
      | base => simp [Dynamics.discreteEvol_self]
      | succ k hk ih =>
        rw [hz_eq k (hm₀.trans hk), hx_eq k (hm₀.trans hk), add_sub_add_right_eq_sub, ← map_sub,
          ih, ← ContinuousLinearMap.comp_apply (A k), ← Dynamics.discreteEvol_succ_left A hk]
    have h_diff_ker : P m (z m - x m) = 0 := by
      rw [h_diff_evol m 1 le_rfl hm, ← ContinuousLinearMap.comp_apply (P m),
        ← hcomm_ev m 1 le_rfl hm, ContinuousLinearMap.comp_apply, map_sub, hzP1, hx_P1, sub_zero,
        map_zero]
    have h_norm_le : ∀ k ≥ m, ‖z m - x m‖ ≤ N * Real.exp (-ν * ((k : ℝ) - (m : ℝ))) *
        (2 * (N * ((1 + r) / (1 - r)) * C)) := fun k hmk ↦ by
      have hback_eq := discreteEvolBack_apply_discreteEvol_of_mem_ker hmk
        (hidem k (hm.trans hmk)) (hcomm_ev k m hm hmk) (hiso_ev k m hm hmk)
        (LinearMap.mem_ker.mpr h_diff_ker)
      rw [← h_diff_evol k m hm hmk] at hback_eq; rw [← hback_eq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hbwd m k hm hmk)
        ((norm_sub_le _ _).trans ((add_le_add (hz_bd k) (hx_bd k)).trans_eq (by ring)))
        (norm_nonneg _) (by positivity))
    have h_lim := ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hν) (tendsto_natCast_sub_const_atTop m))).const_mul N).mul_const
      (2 * (N * ((1 + r) / (1 - r)) * C))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto (by simpa using h_lim)
      (eventually_atTop.mpr ⟨m, h_norm_le⟩)))

/-- Positive discrete dichotomy witness on `ℝ`: `A_n = (1 / 2) • Id`. -/
theorem hasDiscreteExponentialDichotomy_half_id_real :
    HasDiscreteExponentialDichotomy (fun _ : ℕ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
  hasDiscreteExponentialDichotomy_iff.mpr ⟨Real.log 2, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, 1,
    Dynamics.exists_hasDiscreteMuDichotomyWith_real⟩

/-- Negative discrete dichotomy witness on `ℝ`: `A_n = Id`. -/
theorem not_hasDiscreteExponentialDichotomy_id_real :
    ¬ HasDiscreteExponentialDichotomy (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) := by
  rw [hasDiscreteExponentialDichotomy_iff]
  exact fun ⟨ν, h⟩ ↦ Dynamics.not_hasDiscreteMuDichotomy_id_real ν h

end ExponentialDichotomy

/-! ### 6. Roughness of exponential dichotomies and unique bounded solutions -/

section RoughnessAndBIBO

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential growth bound for a perturbed evolution family `T_B` via Gronwall's inequality. -/
theorem norm_le_of_isPerturbedWholeLineEvol
    {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X}
    (hT : Dynamics.IsWholeLineEvolutionFamily T) (hTB : Dynamics.IsWholeLineEvolutionFamily T_B)
    (hpert : Dynamics.IsPerturbedWholeLineEvol T B T_B) {K a c : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hB_cont : Continuous B) (hB_bound : ∀ t : ℝ, ‖B t‖ ≤ c) :
    ∀ t s : ℝ, s ≤ t → ‖T_B t s‖ ≤ K * Real.exp ((a + K * c) * (t - s)) := by
  have hc : 0 ≤ c := (norm_nonneg (B 0)).trans (hB_bound 0)
  intro t₁ s hst₁
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (Real.exp_nonneg _)) fun v ↦ ?_
  have hTB_cont : ContinuousOn (fun t ↦ T_B t s v) (Ici s) := by
    simpa only [univ_inter] using hTB.continuousOn (mem_univ s) v
  have hg_cont := hB_cont.clm_apply (hTB_cont.comp_continuous
    (continuous_id.max continuous_const) fun r ↦ le_max_right r s)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * ‖T_B t s v‖
  have hφ_cont : ContinuousOn φ (Icc s t₁) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hTB_cont.mono Icc_subset_Ici_self).norm
  have hφ_le : ∀ t ∈ Icc s t₁, φ t ≤ K * Real.exp (-a * s) * ‖v‖ + (K * c) * ∫ r in s..t, φ r := by
    intro t ht
    have hint_TB : MeasureTheory.IntegrableOn (fun r ↦ T t r (B r (T_B r s v)))
        (Ioc s t) MeasureTheory.volume :=
      (Dynamics.integrableOn_Ioc_evol_apply hT hK ha hbound hg_cont ht.1).congr_fun
        (fun r hr ↦ by dsimp only [Function.comp_apply, id_eq]; rw [max_eq_left hr.1.le])
        measurableSet_Ioc
    have hint_bd : MeasureTheory.IntegrableOn
        (fun r ↦ K * Real.exp (a * (t - r)) * c * ‖T_B r s v‖) (Ioc s t) MeasureTheory.volume :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).const_mul K |>.mul_const c).continuousOn.mul
        (hTB_cont.mono Icc_subset_Ici_self).norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm_rhs : ‖T_B t s v‖ ≤
        ‖T t s v‖ + ∫ r in s..t, K * Real.exp (a * (t - r)) * c * ‖T_B r s v‖ := by
      rw [hpert.eq_add_integral ht.1 v]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_ae hint_TB.norm hint_bd ?_)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
        ((mul_le_mul (hbound t r hr.2) (mul_le_mul_of_nonneg_right (hB_bound r) (norm_nonneg _))
          (by positivity) (by positivity)).trans_eq (by ring))
    have h_scaled := mul_le_mul_of_nonneg_left hnorm_rhs (Real.exp_nonneg (-a * t))
    rw [mul_add, ← intervalIntegral.integral_const_mul] at h_scaled
    have h_init : Real.exp (-a * t) * ‖T t s v‖ ≤ K * Real.exp (-a * s) * ‖v‖ := by
      have hTs := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound t s ht.1) (norm_nonneg v))
      exact (mul_le_mul_of_nonneg_left hTs (Real.exp_nonneg _)).trans_eq <| by
        rw [show Real.exp (-a * t) * (K * Real.exp (a * (t - s)) * ‖v‖) =
          K * (Real.exp (-a * t) * Real.exp (a * (t - s))) * ‖v‖ by ring, ← Real.exp_add,
          show -a * t + a * (t - s) = -a * s by ring]
    have h_int_eq : (∫ r in s..t, Real.exp (-a * t) * (K * Real.exp (a * (t - r)) * c *
        ‖T_B r s v‖)) = (K * c) * ∫ r in s..t, φ r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_; dsimp only [φ]
      rw [show Real.exp (-a * t) * (K * Real.exp (a * (t - r)) * c * ‖T_B r s v‖) =
        (K * c) * ((Real.exp (-a * t) * Real.exp (a * (t - r))) * ‖T_B r s v‖) by ring,
        ← Real.exp_add, show -a * t + a * (t - r) = -a * r by ring]
    rw [h_int_eq] at h_scaled; exact h_scaled.trans (add_le_add h_init le_rfl)
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (mul_nonneg hK hc) hφ_le t₁
    ⟨hst₁, le_rfl⟩
  calc ‖T_B t₁ s v‖ = Real.exp (a * t₁) * (Real.exp (-a * t₁) * ‖T_B t₁ s v‖) := by
        rw [← mul_assoc, ← Real.exp_add, show a * t₁ + -a * t₁ = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (a * t₁) * (K * Real.exp (-a * s) * ‖v‖ * Real.exp (K * c * (t₁ - s))) :=
        mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg _)
    _ = K * Real.exp ((a + K * c) * (t₁ - s)) * ‖v‖ := by
        rw [show Real.exp (a * t₁) * (K * Real.exp (-a * s) * ‖v‖ * Real.exp (K * c * (t₁ - s))) =
          K * (Real.exp (a * t₁) * Real.exp (-a * s) * Real.exp (K * c * (t₁ - s))) * ‖v‖ by ring,
          ← Real.exp_add, ← Real.exp_add,
          show a * t₁ + -a * s + K * c * (t₁ - s) = (a + K * c) * (t₁ - s) by ring]

/-- Roughness of continuous-time exponential dichotomies and BIBO uniqueness of bounded continuous
mild solutions under small continuous perturbations `B`. -/
theorem roughness_boundedSolution_unique [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : Dynamics.IsWholeLineEvolutionFamily T)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hdich : HasExponentialDichotomy T) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ → ∀ {B : ℝ → X →L[ℝ] X} {T_B : ℝ → ℝ → X →L[ℝ] X},
      Dynamics.IsWholeLineEvolutionFamily T_B → Dynamics.IsPerturbedWholeLineEvol T B T_B →
      Continuous B → (∀ t : ℝ, ‖B t‖ ≤ c) →
      HasExponentialDichotomy T_B ∧
        ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X, Dynamics.IsMildWholeLineSol T_B y x := by
  rw [hasExponentialDichotomy_iff, Dynamics.hasUniformContMuDichotomyOn_iff] at hdich
  obtain ⟨ν, N, P, hNP⟩ := hdich
  obtain ⟨c₀, hc₀, hrob⟩ := Dynamics.exists_small_perturbation_hasContMuDichotomyOn_univ_exp hT
    ⟨N, P, hNP⟩ (half_pos hNP.1) (half_lt_self hNP.1)
  refine ⟨c₀, hc₀, fun {c} hc {B} {T_B} hTB hpert hB_cont hB_bd ↦ ?_⟩
  have hB_exp : ∀ t : ℝ, ‖B t‖ ≤ c * Real.exp (-(0 : ℝ) * t) := fun t ↦ by
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hB_bd t
  have hTB_dich : HasExponentialDichotomy T_B := by
    rw [hasExponentialDichotomy_iff, Dynamics.hasUniformContMuDichotomyOn_iff]
    exact ⟨ν / 2, hrob hc hTB hpert hB_cont hB_exp⟩
  have hc_nn : 0 ≤ c := (norm_nonneg (B 0)).trans (hB_bd 0)
  have hTB_bound :=
    norm_le_of_isPerturbedWholeLineEvol hT hTB hpert hK.le ha.le hbound hB_cont hB_bd
  have hTB_adm := Dynamics.HasUniformContMuDichotomyOn.isAdmissibleOnBCF hTB hK
    (add_pos_of_pos_of_nonneg ha (mul_nonneg hK.le hc_nn)) hTB_bound
    (hasExponentialDichotomy_iff.mp hTB_dich)
  exact ⟨hTB_dich, Dynamics.isAdmissibleOnBCF_iff.mp hTB_adm⟩

/-- Positive roughness witness: perturbing `Dynamics.expContractionEvol` by `(1 / 16) • Id`
preserves `HasExponentialDichotomy` and `Dynamics.IsAdmissibleOnBCF`. -/
theorem hasExponentialDichotomy_expContractionEvol_perturbed [CompleteSpace X] :
    let T_B : ℝ → ℝ → X →L[ℝ] X :=
      fun t s ↦ Real.exp (-(1 - (1 / 16 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X
    HasExponentialDichotomy T_B ∧ Dynamics.IsAdmissibleOnBCF T_B := by
  intro T_B
  have hTB : Dynamics.IsWholeLineEvolutionFamily T_B := by
    refine ⟨fun t _ ↦ by simp [T_B], fun t _ s _ r _ _ _ ↦ ?_, fun s _ v ↦ ?_⟩
    · ext v; simp only [T_B, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]; congr 2; ring
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).smul
          continuous_const).continuousOn
  have hdich : HasExponentialDichotomy T_B :=
    hasExponentialDichotomy_iff.mpr (Dynamics.hasUniformContMuDichotomyOn_iff.mpr
      ⟨1 / 2, Dynamics.hasContMuDichotomyOn_expContractionEvol_perturbed⟩)
  have hbound : ∀ t s : ℝ, s ≤ t → ‖T_B t s‖ ≤ 1 * Real.exp (1 * (t - s)) := fun t s hst ↦ by
    simp only [T_B, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  exact ⟨hdich, hdich.isAdmissibleOnBCF hTB zero_lt_one zero_lt_one hbound⟩

/-- Negative sharpness witness: perturbing `Dynamics.expContractionEvol` by `1 • Id` destroys
`HasExponentialDichotomy` on any nontrivial Banach space. -/
theorem not_hasExponentialDichotomy_expContractionEvol_add_id [CompleteSpace X] [Nontrivial X] :
    Dynamics.IsPerturbedWholeLineEvol (Dynamics.expContractionEvol (X := X))
      (fun _ ↦ (1 : ℝ) • ContinuousLinearMap.id ℝ X)
      (fun t s ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) ∧
    ¬ HasExponentialDichotomy
      (fun t s ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) := by
  refine ⟨Dynamics.isPerturbedWholeLineEvol_expContractionEvol 1, ?_⟩
  rw [hasExponentialDichotomy_iff, Dynamics.hasUniformContMuDichotomyOn_iff]
  simp_rw [Dynamics.hasContMuDichotomyOn_iff, Dynamics.hasContMuDichotomyOnWith_iff]
  rintro ⟨ν, N, P, hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  exact Dynamics.not_hasContMuDichotomyOn_expContractionEvol_add_id.2 hν
    ⟨N, P, hν, hε, hN, fun t _ ↦ hidem t (mem_univ t),
      fun t _ s _ hst ↦ hcomm t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hst ↦ hker t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hst ↦ hfwd t (mem_univ t) s (mem_univ s) hst,
      fun t _ s _ hts ↦ hbwd t (mem_univ t) s (mem_univ s) hts⟩

end RoughnessAndBIBO

end Dynamics.NonautonomousRandom
