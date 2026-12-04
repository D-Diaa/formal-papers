module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Caratheodory

import PaperLib.Dynamics.HybridSystem.RobustStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Order.Lemmas

/-!
# Reachable Sets, Omega-Limit Sets, and Strict Comparison Upgrades for Hybrid Inclusions

Initial-set and maximal Carathéodory hybrid solutions, infinite-horizon reachable sets,
$\Omega$-limit sets from initial subsets, strict class-$\mathcal{KL}$ comparison upgrades, and
semiglobal practical robust asymptotic stability for hybrid inclusions under standard Lean axioms
(following Goebel, Sanfelice, and Teel, *Hybrid Dynamical Systems: Modeling, Stability, and
Robustness*, Chapters 2, 6, and 7):

1. **Initial-set and maximal Carathéodory solutions**:
   `Dynamics.HybridInclusion.IsCaratheodorySolutionFrom` and
   `Dynamics.HybridInclusion.IsMaximalCaratheodorySolution` formalize Carathéodory solutions
   originating in a subset $K \subseteq E$ inside $\overline{C} \cup D$ and domain-maximal
   Carathéodory trajectories, together with trivial zero-horizon solutions, closed flow-set
   confinement under jump invariance, perturbation enlargement monotonicity, and pure-flow
   maximality when $D = \emptyset$.
2. **Infinite-horizon reachable set $R(K)$**:
   `Dynamics.HybridInclusion.reachableSet` collects all states visited along Carathéodory solutions
   originating in $K$, commuting with arbitrary unions and containing every subset of
   $\overline{C} \cup D$.
3. **$\Omega$-limit set $\Omega(K)$**:
   `Dynamics.HybridInclusion.omegaLimitSet` collects all asymptotic cluster points along sequences
   of Carathéodory solutions from $K$ as hybrid horizon $t_n + j_n \to \infty$, proving sequential
   closedness via diagonal extraction, finite-union distributivity, containment in
   $\overline{R(K)}$, and containment in compact/closed attractors under `IsCaratheodoryUGpAS`.
4. **Strict class-$\mathcal{KL}$ upgrades and semiglobal practical robust stability**:
   `Dynamics.IsRelaxedClassKL.exists_strict_isClassKL_ge` upgrades any jointly continuous relaxed
   class-$\mathcal{KL}$ function to a jointly continuous strict `ODE.IsClassKL` majorant, yielding
   `Dynamics.HybridInclusion.exists_strict_classKL_enlarge_infDist_sgpas` on finite-dimensional
   spaces under `SatisfiesBasicConditions`.
5. **Concrete scalar witnesses**:
   Closed-form reachable-set and $\Omega$-limit computations on $\mathbb{R}$ for $\dot{x} = -x$
   separating $R([-1, 1]) = [-1, 1]$ from $\Omega([-1, 1]) = \{0\}$ and separating maximal from
   non-maximal Carathéodory solutions.

## Main declarations

- `Dynamics.HybridInclusion.IsCaratheodorySolutionFrom`
- `Dynamics.HybridInclusion.mem_flowSet_of_closed_invariant_jump`
- `Dynamics.HybridInclusion.IsMaximalCaratheodorySolution`
- `Dynamics.HybridInclusion.reachableSet`
- `Dynamics.HybridInclusion.omegaLimitSet`
- `Dynamics.HybridInclusion.isClosed_omegaLimitSet`
- `Dynamics.HybridInclusion.omegaLimitSet_subset_of_isCaratheodoryUGpAS`
- `Dynamics.IsRelaxedClassKL.exists_strict_isClassKL_ge`
- `Dynamics.HybridInclusion.exists_strict_classKL_enlarge_infDist_sgpas`
- `Dynamics.HybridInclusion.omegaLimitSet_dampedLinear_Icc`
-/

public section

open Filter Metric Set
open scoped Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Strict class-$\mathcal{KL}$ majorant of a relaxed class-$\mathcal{KL}$ function -/

/-- Any relaxed class-$\mathcal{KL}$ function `β₀` that is jointly continuous on `[0, ∞) × [0, ∞)`
admits a jointly continuous strict `ODE.IsClassKL` majorant `β` on `[0, ∞) × [0, ∞)`, constructed
explicitly via `β r s = β₀ r s + max r 0 * exp (-s)`. -/
theorem IsRelaxedClassKL.exists_strict_isClassKL_ge {β₀ : ℝ → ℝ → ℝ}
    (hβ₀ : IsRelaxedClassKL β₀)
    (hcont : ContinuousOn (Function.uncurry β₀) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      ∀ ⦃r s : ℝ⦄, 0 ≤ r → 0 ≤ s → β₀ r s ≤ β r s := by
  let β : ℝ → ℝ → ℝ := fun r s ↦ β₀ r s + max r 0 * Real.exp (-s)
  have hpert_cont : Continuous (fun p : ℝ × ℝ ↦ max p.1 0 * Real.exp (-p.2)) :=
    (continuous_fst.max continuous_const).mul (Real.continuous_exp.comp continuous_snd.neg)
  have hβ_cont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    hcont.add hpert_cont.continuousOn
  refine ⟨β, ODE.isClassKL_iff.mpr ⟨fun s hs ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩, hβ_cont,
    fun r s _ _ ↦ le_add_of_nonneg_right (mul_nonneg (le_max_right r 0) (Real.exp_pos (-s)).le)⟩
  · have hslice : ContinuousOn (fun r : ℝ ↦ Function.uncurry β (r, s)) (Set.Ici 0) :=
      hβ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, hs⟩
    exact hslice
  · simp [β, hβ₀.map_zero_left hs]
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hmono := hβ₀.monotoneOn_left hs hr₁ hr₂ hlt.le
    have hstrict : max r₁ 0 * Real.exp (-s) < max r₂ 0 * Real.exp (-s) := by
      rw [max_eq_left hr₁, max_eq_left hr₂]
      exact mul_lt_mul_of_pos_right hlt (Real.exp_pos (-s))
    exact add_lt_add_of_le_of_lt hmono hstrict
  · intro s₁ hs₁ s₂ hs₂ hle
    exact add_le_add (hβ₀.antitoneOn_right hr hs₁ hs₂ hle)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) (le_max_right r 0))
  · have hexp : Tendsto (fun s : ℝ ↦ max r 0 * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (max r 0)
    simpa [β] using (hβ₀.tendsto_atTop_right hr).add hexp

namespace HybridInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Initial-set and maximal Carathéodory solutions -/

/-- A Carathéodory hybrid solution `(E_dom, φ)` of `H` *originating in `K`* starts at hybrid instant
`(0, 0) ∈ E_dom` with `φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet` and `φ (0, 0) ∈ K`. -/
def IsCaratheodorySolutionFrom (H : HybridInclusion E) (K : Set E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : Prop :=
  (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet ∧ φ (0, 0) ∈ K ∧
    H.IsCaratheodorySolution E_dom φ

lemma isCaratheodorySolutionFrom_def (H : HybridInclusion E) (K : Set E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) :
    H.IsCaratheodorySolutionFrom K E_dom φ =
      ((0, 0) ∈ E_dom ∧ φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet ∧ φ (0, 0) ∈ K ∧
        H.IsCaratheodorySolution E_dom φ) := by rfl

@[simp, grind =] lemma isCaratheodorySolutionFrom_iff {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsCaratheodorySolutionFrom K E_dom φ ↔
      (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet ∧ φ (0, 0) ∈ K ∧
        H.IsCaratheodorySolution E_dom φ := by rfl

lemma IsCaratheodorySolutionFrom.zero_mem {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolutionFrom K E_dom φ) :
    (0, 0) ∈ E_dom := h.1

lemma IsCaratheodorySolutionFrom.init_mem_domain {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolutionFrom K E_dom φ) :
    φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet := h.2.1

lemma IsCaratheodorySolutionFrom.init_mem {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolutionFrom K E_dom φ) :
    φ (0, 0) ∈ K := h.2.2.1

lemma IsCaratheodorySolutionFrom.isCaratheodorySolution {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolutionFrom K E_dom φ) :
    H.IsCaratheodorySolution E_dom φ := h.2.2.2

lemma IsCaratheodorySolutionFrom.mono {H : HybridInclusion E} {K₁ K₂ : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolutionFrom K₁ E_dom φ)
    (hK : K₁ ⊆ K₂) : H.IsCaratheodorySolutionFrom K₂ E_dom φ :=
  ⟨h.zero_mem, h.init_mem_domain, hK h.init_mem, h.isCaratheodorySolution⟩

private lemma isHybridTimeDomain_singleton_zero :
    IsHybridTimeDomain ({(0, 0)} : Set (ℝ × ℕ)) := by
  have hτ : IsEventSchedule (fun _ : ℕ ↦ (0 : ℝ)) := ⟨rfl, monotone_const⟩
  have heq : compactHybridTimeDomain (fun _ : ℕ ↦ (0 : ℝ)) 0 0 = {(0, 0)} := by
    ext ⟨t, j⟩
    simp only [mem_compactHybridTimeDomain_iff, not_lt_zero, false_and, false_or,
      Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hj, h1, h2⟩ ↦ ⟨le_antisymm h2 h1, hj⟩,
      fun ⟨ht, hj⟩ ↦ ⟨hj, ht.ge, ht.le⟩⟩
  exact heq ▸ hτ.isHybridTimeDomain_compactHybridTimeDomain le_rfl

/-- Any point `x₀ ∈ (closure H.flowSet ∪ H.jumpSet) ∩ K` admits the trivial zero-horizon
Carathéodory solution `({(0, 0)}, fun _ ↦ x₀)` originating in `K`. -/
theorem isCaratheodorySolutionFrom_singleton_zero_time {H : HybridInclusion E} {K : Set E}
    {x₀ : E} (hx₀_dom : x₀ ∈ closure H.flowSet ∪ H.jumpSet) (hx₀ : x₀ ∈ K) :
    H.IsCaratheodorySolutionFrom K {(0, 0)} (fun _ ↦ x₀) := by
  refine ⟨Set.mem_singleton _, hx₀_dom, hx₀, isCaratheodorySolution_iff.mpr
    ⟨⟨isHybridTimeDomain_singleton_zero, fun _ ↦ continuousOn_const⟩, fun j hnt ↦ ?_,
      fun t j htj htj1 ↦ ?_⟩⟩
  · exfalso
    refine hnt.not_subsingleton fun a ha b hb ↦ ?_
    have ha0 : a = 0 := (Prod.mk.inj (Set.mem_singleton_iff.mp ha)).1
    have hb0 : b = 0 := (Prod.mk.inj (Set.mem_singleton_iff.mp hb)).1
    exact ha0.trans hb0.symm
  · exfalso
    have hj0 : j = 0 := (Prod.mk.inj (Set.mem_singleton_iff.mp htj)).2
    have hj1 : j + 1 = 0 := (Prod.mk.inj (Set.mem_singleton_iff.mp htj1)).2
    omega

/-- If `H.flowSet` is closed, `H.jumpSet ⊆ H.flowSet`, and `H.jumpMap` maps `H.jumpSet` into
`H.flowSet`, then every Carathéodory solution originating in `K` remains in `H.flowSet` at all
points of its hybrid time domain. -/
theorem mem_flowSet_of_closed_invariant_jump {H : HybridInclusion E}
    (hC : IsClosed H.flowSet) (hDC : H.jumpSet ⊆ H.flowSet)
    (hGD : ∀ x ∈ H.jumpSet, H.jumpMap x ⊆ H.flowSet)
    {K : Set E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsCaratheodorySolutionFrom K E_dom φ) {p : ℝ × ℕ} (hp : p ∈ E_dom) :
    φ p ∈ H.flowSet := by
  have hsol := h.isCaratheodorySolution
  refine hsol.isHybridTimeDomain.prop_of_mem (P := fun q ↦ φ q ∈ H.flowSet)
    (fun _ ↦ ?_) (fun j a b hab ha hb hpa ↦ ?_) (fun t j htj htj1 _ ↦ ?_) hp
  · rcases h.init_mem_domain with hcl | hjp
    · rwa [hC.closure_eq] at hcl
    · exact hDC hjp
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hpa
    · have hIcc := hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice ha hb
      have hIoo := hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ha hb hlt
      have hcont : ContinuousWithinAt (fun t ↦ φ (t, j)) (Set.Ioo a b) b :=
        ((hsol.isHybridArc.continuousOn_slice j).mono hIcc b ⟨hlt.le, le_rfl⟩).mono
          Set.Ioo_subset_Icc_self
      have hb_cl : b ∈ closure (Set.Ioo a b) := by
        rw [closure_Ioo hlt.ne]
        exact ⟨hlt.le, le_rfl⟩
      have hne : (𝓝[Set.Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_cl
      exact hC.mem_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun t ht ↦ hsol.mem_flowSet (hIoo ht))
  · exact hGD (φ (t, j)) (hsol.mem_jumpSet htj htj1) (hsol.mem_jumpMap htj htj1)

/-- Nonnegative outer perturbation enlargement preserves `IsCaratheodorySolutionFrom`. -/
theorem IsCaratheodorySolutionFrom.enlarge {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolutionFrom K E_dom φ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (H.enlarge ρ).IsCaratheodorySolutionFrom K E_dom φ := by
  refine ⟨h.zero_mem, ?_, h.init_mem, h.isCaratheodorySolution.enlarge hρ⟩
  rcases h.init_mem_domain with hcl | hjp
  · exact Or.inl (closure_mono (H.subset_enlarge_flowSet hρ) hcl)
  · exact Or.inr (H.subset_enlarge_jumpSet hρ hjp)

/-- Perturbation enlargement radius is monotone for `IsCaratheodorySolutionFrom`. -/
theorem IsCaratheodorySolutionFrom.enlarge_mono {H : HybridInclusion E} {K : Set E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} {ρ₁ ρ₂ : ℝ}
    (h : (H.enlarge ρ₁).IsCaratheodorySolutionFrom K E_dom φ) (hρ : ρ₁ ≤ ρ₂) :
    (H.enlarge ρ₂).IsCaratheodorySolutionFrom K E_dom φ := by
  refine ⟨h.zero_mem, ?_, h.init_mem, h.isCaratheodorySolution.enlarge_mono hρ⟩
  rcases h.init_mem_domain with hcl | hjp
  · exact Or.inl (closure_mono (H.enlarge_flowSet_mono hρ) hcl)
  · exact Or.inr (H.enlarge_jumpSet_mono hρ hjp)

/-- A Carathéodory solution `(E_dom, φ)` of `H` is *maximal* if it originates in
`closure H.flowSet ∪ H.jumpSet` and admits no proper hybrid-time domain extension agreeing with
`φ` on `E_dom`. -/
def IsMaximalCaratheodorySolution (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : Prop :=
  H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E_dom φ ∧
    ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E' ψ →
        E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom

lemma isMaximalCaratheodorySolution_def (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) :
    H.IsMaximalCaratheodorySolution E_dom φ =
      (H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E_dom φ ∧
        ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
          H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E' ψ →
            E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom) := by rfl

lemma isMaximalCaratheodorySolution_iff {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsMaximalCaratheodorySolution E_dom φ ↔
      H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E_dom φ ∧
        ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
          H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E' ψ →
            E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom := by rfl

lemma IsMaximalCaratheodorySolution.isCaratheodorySolutionFrom {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsMaximalCaratheodorySolution E_dom φ) :
    H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E_dom φ := h.1

lemma IsMaximalCaratheodorySolution.isCaratheodorySolution {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsMaximalCaratheodorySolution E_dom φ) :
    H.IsCaratheodorySolution E_dom φ := h.1.isCaratheodorySolution

lemma IsMaximalCaratheodorySolution.eq_of_subset {H : HybridInclusion E}
    {E_dom E' : Set (ℝ × ℕ)} {φ ψ : ℝ × ℕ → E} (h : H.IsMaximalCaratheodorySolution E_dom φ)
    (h' : H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E' ψ)
    (hsub : E_dom ⊆ E') (heq : ∀ p ∈ E_dom, ψ p = φ p) : E' = E_dom :=
  h.2 h' hsub heq

/-- When `H.jumpSet = ∅`, every Carathéodory solution defined on `pureFlowTimeDomain = [0, ∞) × {0}`
with initial state in `closure H.flowSet` is maximal. -/
theorem isMaximalCaratheodorySolution_pureFlowTimeDomain_of_jumpSet_empty {H : HybridInclusion E}
    (hD : H.jumpSet = ∅) {φ : ℝ × ℕ → E} (h0 : φ (0, 0) ∈ closure H.flowSet)
    (hsol : H.IsCaratheodorySolution pureFlowTimeDomain φ) :
    H.IsMaximalCaratheodorySolution pureFlowTimeDomain φ := by
  have hfrom : H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet)
      pureFlowTimeDomain φ :=
    ⟨mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩, Or.inl h0, Or.inl h0, hsol⟩
  refine ⟨hfrom, fun E' ψ h' hsub _ ↦ Subset.antisymm (fun p hp ↦ ?_) hsub⟩
  have ht : 0 ≤ p.1 := h'.isCaratheodorySolution.isHybridTimeDomain.nonneg_of_mem hp
  have hj : p.2 = 0 :=
    h'.isCaratheodorySolution.isHybridTimeDomain.prop_of_mem (P := fun q ↦ q.2 = 0)
      (fun _ ↦ rfl) (fun _ _ _ _ _ _ hj0 ↦ hj0)
      (fun t j htj htj1 _ ↦ False.elim (by
        have hmem := h'.isCaratheodorySolution.mem_jumpSet htj htj1
        rw [hD] at hmem
        exact hmem)) hp
  exact mem_pureFlowTimeDomain_iff.mpr ⟨ht, hj⟩

/-! ### Infinite-horizon reachable set $R(K)$ -/

/-- Infinite-horizon reachable set $R(K)$ of `H` from an initial subset `K ⊆ E`: all states visited
by Carathéodory solutions originating in `K`. -/
def reachableSet (H : HybridInclusion E) (K : Set E) : Set E :=
  {z : E | ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E),
    H.IsCaratheodorySolutionFrom K E_dom φ ∧ ∃ p ∈ E_dom, z = φ p}

lemma reachableSet_def (H : HybridInclusion E) (K : Set E) :
    H.reachableSet K =
      {z : E | ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E),
        H.IsCaratheodorySolutionFrom K E_dom φ ∧ ∃ p ∈ E_dom, z = φ p} := by rfl

lemma mem_reachableSet_iff {H : HybridInclusion E} {K : Set E} {z : E} :
    z ∈ H.reachableSet K ↔
      ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E),
        H.IsCaratheodorySolutionFrom K E_dom φ ∧ ∃ p ∈ E_dom, z = φ p := by rfl

@[simp] theorem reachableSet_empty (H : HybridInclusion E) : H.reachableSet ∅ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h, _⟩ ↦ h.init_mem

theorem reachableSet_mono {H : HybridInclusion E} {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) :
    H.reachableSet K₁ ⊆ H.reachableSet K₂ :=
  fun _ ⟨E_dom, φ, hsol, hp⟩ ↦ ⟨E_dom, φ, hsol.mono h, hp⟩

theorem reachableSet_union (H : HybridInclusion E) (K₁ K₂ : Set E) :
    H.reachableSet (K₁ ∪ K₂) = H.reachableSet K₁ ∪ H.reachableSet K₂ := by
  refine Subset.antisymm (fun z ⟨E_dom, φ, hsol, p, hp, hz⟩ ↦ ?_)
    (Set.union_subset (H.reachableSet_mono Set.subset_union_left)
      (H.reachableSet_mono Set.subset_union_right))
  rcases hsol.init_mem with h1 | h2
  · exact Or.inl ⟨E_dom, φ,
      ⟨hsol.zero_mem, hsol.init_mem_domain, h1, hsol.isCaratheodorySolution⟩, p, hp, hz⟩
  · exact Or.inr ⟨E_dom, φ,
      ⟨hsol.zero_mem, hsol.init_mem_domain, h2, hsol.isCaratheodorySolution⟩, p, hp, hz⟩

theorem reachableSet_iUnion {ι : Sort*} (H : HybridInclusion E) (K : ι → Set E) :
    H.reachableSet (⋃ i, K i) = ⋃ i, H.reachableSet (K i) := by
  refine Subset.antisymm (fun z ⟨E_dom, φ, hsol, p, hp, hz⟩ ↦ ?_)
    (Set.iUnion_subset fun i ↦ H.reachableSet_mono (Set.subset_iUnion K i))
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hsol.init_mem
  exact Set.mem_iUnion.mpr ⟨i, E_dom, φ,
    ⟨hsol.zero_mem, hsol.init_mem_domain, hi, hsol.isCaratheodorySolution⟩, p, hp, hz⟩

/-- Every subset `K ⊆ closure H.flowSet ∪ H.jumpSet` is contained in its reachable set `R(K)`. -/
theorem subset_reachableSet_of_subset {H : HybridInclusion E} {K : Set E}
    (hK : K ⊆ closure H.flowSet ∪ H.jumpSet) : K ⊆ H.reachableSet K :=
  fun x₀ hx₀ ↦ ⟨{(0, 0)}, fun _ ↦ x₀,
    isCaratheodorySolutionFrom_singleton_zero_time (hK hx₀) hx₀,
    (0, 0), Set.mem_singleton _, rfl⟩

/-- Under closed `H.flowSet` and jump-map invariance into `H.flowSet`, `R(K) ⊆ H.flowSet`. -/
theorem reachableSet_subset_flowSet_of_closed_invariant_jump {H : HybridInclusion E}
    (hC : IsClosed H.flowSet) (hDC : H.jumpSet ⊆ H.flowSet)
    (hGD : ∀ x ∈ H.jumpSet, H.jumpMap x ⊆ H.flowSet) (K : Set E) :
    H.reachableSet K ⊆ H.flowSet := by
  rintro _ ⟨E_dom, φ, hsol, p, hp, rfl⟩
  exact mem_flowSet_of_closed_invariant_jump hC hDC hGD hsol hp

theorem reachableSet_enlarge {H : HybridInclusion E} (K : Set E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    H.reachableSet K ⊆ (H.enlarge ρ).reachableSet K :=
  fun _ ⟨E_dom, φ, hsol, hp⟩ ↦ ⟨E_dom, φ, hsol.enlarge hρ, hp⟩

/-! ### $\Omega$-limit set $\Omega(K)$ -/

/-- The $\Omega$-limit set $\Omega(K)$ of `H` from an initial set `K ⊆ E`: the set of all limits
`lim_{n → ∞} φ_n(t_n, j_n)` along sequences of Carathéodory solutions originating in `K` with
diverging hybrid horizon `t_n + j_n → +∞`. -/
def omegaLimitSet (H : HybridInclusion E) (K : Set E) : Set E :=
  {z : E | ∃ (En : ℕ → Set (ℝ × ℕ)) (φn : ℕ → ℝ × ℕ → E) (pn : ℕ → ℝ × ℕ),
    (∀ n, H.IsCaratheodorySolutionFrom K (En n) (φn n) ∧ pn n ∈ En n) ∧
    Filter.Tendsto (fun n ↦ (pn n).1 + ((pn n).2 : ℝ)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n ↦ φn n (pn n)) Filter.atTop (nhds z)}

lemma omegaLimitSet_def (H : HybridInclusion E) (K : Set E) :
    H.omegaLimitSet K =
      {z : E | ∃ (En : ℕ → Set (ℝ × ℕ)) (φn : ℕ → ℝ × ℕ → E) (pn : ℕ → ℝ × ℕ),
        (∀ n, H.IsCaratheodorySolutionFrom K (En n) (φn n) ∧ pn n ∈ En n) ∧
        Filter.Tendsto (fun n ↦ (pn n).1 + ((pn n).2 : ℝ)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ φn n (pn n)) Filter.atTop (nhds z)} := by rfl

lemma mem_omegaLimitSet_iff {H : HybridInclusion E} {K : Set E} {z : E} :
    z ∈ H.omegaLimitSet K ↔
      ∃ (En : ℕ → Set (ℝ × ℕ)) (φn : ℕ → ℝ × ℕ → E) (pn : ℕ → ℝ × ℕ),
        (∀ n, H.IsCaratheodorySolutionFrom K (En n) (φn n) ∧ pn n ∈ En n) ∧
        Filter.Tendsto (fun n ↦ (pn n).1 + ((pn n).2 : ℝ)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ φn n (pn n)) Filter.atTop (nhds z) := by rfl

@[simp] theorem omegaLimitSet_empty (H : HybridInclusion E) : H.omegaLimitSet ∅ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, h, _⟩ ↦ (h 0).1.init_mem

theorem omegaLimitSet_mono {H : HybridInclusion E} {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) :
    H.omegaLimitSet K₁ ⊆ H.omegaLimitSet K₂ :=
  fun _ ⟨En, φn, pn, hsol, ht, hlim⟩ ↦
    ⟨En, φn, pn, fun n ↦ ⟨(hsol n).1.mono h, (hsol n).2⟩, ht, hlim⟩

/-- The $\Omega$-limit set distributes over binary unions of initial sets. -/
theorem omegaLimitSet_union (H : HybridInclusion E) (K₁ K₂ : Set E) :
    H.omegaLimitSet (K₁ ∪ K₂) = H.omegaLimitSet K₁ ∪ H.omegaLimitSet K₂ := by
  refine Subset.antisymm (fun z ⟨En, φn, pn, hsol, ht, hlim⟩ ↦ ?_)
    (Set.union_subset (H.omegaLimitSet_mono Set.subset_union_left)
      (H.omegaLimitSet_mono Set.subset_union_right))
  obtain ⟨sub, hsub₁ | hsub₂⟩ :=
    Nat.exists_subseq_of_forall_mem_union (fun n ↦ φn n (0, 0)) fun n ↦ (hsol n).1.init_mem
  · exact Or.inl ⟨fun k ↦ En (sub k), fun k ↦ φn (sub k), fun k ↦ pn (sub k),
      fun k ↦ ⟨⟨(hsol (sub k)).1.zero_mem, (hsol (sub k)).1.init_mem_domain, hsub₁ k,
        (hsol (sub k)).1.isCaratheodorySolution⟩, (hsol (sub k)).2⟩,
      ht.comp sub.strictMono.tendsto_atTop, hlim.comp sub.strictMono.tendsto_atTop⟩
  · exact Or.inr ⟨fun k ↦ En (sub k), fun k ↦ φn (sub k), fun k ↦ pn (sub k),
      fun k ↦ ⟨⟨(hsol (sub k)).1.zero_mem, (hsol (sub k)).1.init_mem_domain, hsub₂ k,
        (hsol (sub k)).1.isCaratheodorySolution⟩, (hsol (sub k)).2⟩,
      ht.comp sub.strictMono.tendsto_atTop, hlim.comp sub.strictMono.tendsto_atTop⟩

/-- Every $\Omega$-limit point from `K` belongs to the closure of the reachable set `R(K)`. -/
theorem omegaLimitSet_subset_closure_reachableSet (H : HybridInclusion E) (K : Set E) :
    H.omegaLimitSet K ⊆ closure (H.reachableSet K) := by
  rintro z ⟨En, φn, pn, hsol, _, hlim⟩
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ ⟨En n, φn n, (hsol n).1, pn n, (hsol n).2, rfl⟩)

/-- For every hybrid inclusion `H` and initial subset `K ⊆ E`, `H.omegaLimitSet K` is closed. -/
theorem isClosed_omegaLimitSet (H : HybridInclusion E) (K : Set E) :
    IsClosed (H.omegaLimitSet K) := by
  refine IsSeqClosed.isClosed fun zk z hmem hzk ↦ ?_
  choose En φn pn hsol ht hlim using hmem
  have hex : ∀ k : ℕ, ∃ m : ℕ,
      (k : ℝ) ≤ (pn k m).1 + ((pn k m).2 : ℝ) ∧
        dist (φn k m (pn k m)) (zk k) < 1 / ((k : ℝ) + 1) := by
    intro k
    have h1 := (ht k).eventually_ge_atTop (k : ℝ)
    have h2 := (Metric.tendsto_atTop.mp (hlim k) (1 / ((k : ℝ) + 1)) (by positivity))
    obtain ⟨N, hN⟩ := h2
    obtain ⟨M, hM⟩ := eventually_atTop.mp h1
    exact ⟨max N M, hM (max N M) (le_max_right N M), hN (max N M) (le_max_left N M)⟩
  choose m hm_time hm_dist using hex
  refine ⟨fun k ↦ En k (m k), fun k ↦ φn k (m k), fun k ↦ pn k (m k),
    fun k ↦ hsol k (m k),
    tendsto_atTop_mono hm_time tendsto_natCast_atTop_atTop,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinv (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hzk (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk₁ := hN₁ k ((le_max_left N₁ N₂).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk₁
  have hk₂ := hN₂ k ((le_max_right N₁ N₂).trans hk)
  calc dist (φn k (m k) (pn k (m k))) z
      ≤ dist (φn k (m k) (pn k (m k))) (zk k) + dist (zk k) z := dist_triangle _ _ _
    _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add (hm_dist k) hk₂
    _ < ε / 2 + ε / 2 := add_lt_add_left hk₁ _
    _ = ε := add_halves ε

/-- Under closed `H.flowSet` and jump-map invariance into `H.flowSet`, `Ω(K) ⊆ H.flowSet`. -/
theorem omegaLimitSet_subset_flowSet_of_closed_invariant_jump {H : HybridInclusion E}
    (hC : IsClosed H.flowSet) (hDC : H.jumpSet ⊆ H.flowSet)
    (hGD : ∀ x ∈ H.jumpSet, H.jumpMap x ⊆ H.flowSet) (K : Set E) :
    H.omegaLimitSet K ⊆ H.flowSet :=
  (H.omegaLimitSet_subset_closure_reachableSet K).trans
    (hC.closure_subset_iff.mpr (reachableSet_subset_flowSet_of_closed_invariant_jump hC hDC hGD K))

/-- If a closed nonempty set `A ⊆ E` is `IsCaratheodoryUGpAS` for `H`, then for every bounded
initial subset `K ⊆ E`, `H.omegaLimitSet K ⊆ A`. -/
theorem omegaLimitSet_subset_of_isCaratheodoryUGpAS {H : HybridInclusion E} {A : Set E}
    (hA_cl : IsClosed A) (hA_ne : A.Nonempty) (hug : H.IsCaratheodoryUGpAS A)
    {K : Set E} (hK : Bornology.IsBounded K) :
    H.omegaLimitSet K ⊆ A := by
  rintro z ⟨En, φn, pn, hsol, ht, hlim⟩
  have ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨R, hR⟩ := hK.subset_closedBall a₀
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  obtain ⟨β, hβ, _, hbd⟩ := hug.exists_continuousOn_isRelaxedClassKL
  have hdist_le : ∀ n, Metric.infDist (φn n (pn n)) A ≤ β R' ((pn n).1 + ((pn n).2 : ℝ)) := by
    intro n
    have hinit_le : Metric.infDist (φn n (0, 0)) A ≤ R' :=
      (Metric.infDist_le_dist_of_mem ha₀).trans
        ((Metric.mem_closedBall.mp (hR (hsol n).1.init_mem)).trans (le_max_left R 0))
    have ht_nn : 0 ≤ (pn n).1 + ((pn n).2 : ℝ) :=
      add_nonneg ((hsol n).1.isCaratheodorySolution.isHybridTimeDomain.nonneg_of_mem (hsol n).2)
        (Nat.cast_nonneg _)
    exact (hbd (hsol n).1.isCaratheodorySolution (hsol n).1.zero_mem (hsol n).2).trans
      (hβ.mono_left Metric.infDist_nonneg hinit_le ht_nn)
  have hβ_lim : Tendsto (fun n ↦ β R' ((pn n).1 + ((pn n).2 : ℝ))) atTop (𝓝 0) :=
    (hβ.tendsto_atTop_right hR'_nn).comp ht
  have hinf_zero : Tendsto (fun n ↦ Metric.infDist (φn n (pn n)) A) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hdist_le hβ_lim
  have hinf_z : Tendsto (fun n ↦ Metric.infDist (φn n (pn n)) A) atTop (𝓝 (Metric.infDist z A)) :=
    (Metric.continuous_infDist_pt A).continuousAt.tendsto.comp hlim
  exact (hA_cl.mem_iff_infDist_zero hA_ne).mpr (tendsto_nhds_unique hinf_z hinf_zero)

/-! ### Semiglobal practical robust stability with strict `ODE.IsClassKL` comparison bound -/

/-- **Semiglobal practical robust $\mathcal{KL}$-stability with strict `ODE.IsClassKL` bound**:
on a finite-dimensional real normed space `E`, if `H` satisfies the hybrid basic conditions and a
nonempty compact set `A` is `IsCaratheodoryUGpAS` for `H`, then there exists a strict
`ODE.IsClassKL` function `β` such that for every initial distance radius `μ > 0` and practical
margin `ν > 0`, there exists `δ_star > 0` so that for all `δ ∈ (0, δ_star)`, every Carathéodory
solution of `H.enlarge δ` starting within distance `μ` of `A` satisfies
`infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + j) + ν`. -/
theorem exists_strict_classKL_enlarge_infDist_sgpas [FiniteDimensional ℝ E]
    {H : HybridInclusion E} (hH : H.SatisfiesBasicConditions)
    {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hug : H.IsCaratheodoryUGpAS A) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ ⦃μ ν : ℝ⦄, 0 < μ → 0 < ν →
        ∃ δ_star > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
            (H.enlarge δ).IsCaratheodorySolution E_dom φ →
            (0, 0) ∈ E_dom → Metric.infDist (φ (0, 0)) A ≤ μ →
              ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
                Metric.infDist (φ (t, j)) A ≤
                  β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν := by
  obtain ⟨β₀, hβ₀_kl, hβ₀_cont, hrob⟩ :=
    exists_pos_delta_enlarge_infDist_kl_bound hH hA_comp hA_ne hug
  obtain ⟨β, hβ, _, hle⟩ := hβ₀_kl.exists_strict_isClassKL_ge hβ₀_cont
  refine ⟨β, hβ, fun {μ ν} _ hν ↦ ?_⟩
  have hK : IsCompact {x ∈ (Set.univ : Set E) | Metric.infDist x A ≤ μ} :=
    (isProperIndicatorOn_infDist_univ hA_comp hA_ne).isCompact_sublevel μ
  obtain ⟨δ_star, hδ_star, hbd⟩ := hrob hK hν
  refine ⟨δ_star, hδ_star, fun δ hδ E_dom φ hsol h0 hinit t j hp ↦ ?_⟩
  have h1 := hbd (hsol.enlarge_mono hδ.2.le) h0 ⟨Set.mem_univ _, hinit⟩ hp
  have ht_nn : 0 ≤ t + (j : ℝ) :=
    add_nonneg (hsol.isHybridTimeDomain.nonneg_of_mem hp) (Nat.cast_nonneg j)
  have h2 := hle (Metric.infDist_nonneg : 0 ≤ Metric.infDist (φ (0, 0)) A) ht_nn
  linarith

/-- Classical deterministic specialization of `exists_strict_classKL_enlarge_infDist_sgpas`. -/
theorem exists_strict_classKL_enlarge_infDist_sgpas_ofDeterministic [FiniteDimensional ℝ E]
    {C D : Set E} {f g : E → E}
    (hC : IsClosed C) (hD : IsClosed D) (hf : ContinuousOn f C) (hg : ContinuousOn g D)
    {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hug : (ofDeterministic C f D g).IsUGpAS A) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ ⦃μ ν : ℝ⦄, 0 < μ → 0 < ν →
        ∃ δ_star > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
            ((ofDeterministic C f D g).enlarge δ).IsSolution E_dom φ →
            (0, 0) ∈ E_dom → Metric.infDist (φ (0, 0)) A ≤ μ →
              ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
                Metric.infDist (φ (t, j)) A ≤
                  β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν := by
  have hH := satisfiesBasicConditions_ofDeterministic hC hD hf hg
  have hcar_ug := (isCaratheodoryUGpAS_ofDeterministic_iff hC hf).mpr hug
  obtain ⟨β, hβ, hsg⟩ := exists_strict_classKL_enlarge_infDist_sgpas hH hA_comp hA_ne hcar_ug
  refine ⟨β, hβ, fun {μ ν} hμ hν ↦ ?_⟩
  obtain ⟨δ_star, hδ_star, hbd⟩ := hsg hμ hν
  exact ⟨δ_star, hδ_star, fun δ hδ _ _ hsol h0 hinit _ _ hp ↦
    hbd δ hδ (hsol.isCaratheodorySolution_enlarge hδ.1.le hH.isClosed_flowSet
      hH.isLocallyBoundedSetValuedOn_flowMap) h0 hinit hp⟩

/-! ### Concrete scalar witnesses on `ℝ` -/

section Witnesses

private lemma dampedLinear_apply_eq {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → ℝ}
    (hsol : (ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)).IsCaratheodorySolution
      E_dom φ)
    (h0 : (0, 0) ∈ E_dom) {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E_dom) :
    j = 0 ∧ φ (t, j) = φ (0, 0) * Real.exp (-t) := by
  have hsol_cl :=
    (isCaratheodorySolution_ofDeterministic_iff isClosed_univ continuous_neg.continuousOn).mp hsol
  have hj0 : j = 0 :=
    hsol.isHybridTimeDomain.prop_of_mem (P := fun q ↦ q.2 = 0)
      (fun _ ↦ rfl) (fun _ _ _ _ _ _ hj ↦ hj)
      (fun s k hsk hsk1 _ ↦ False.elim (hsol.mem_jumpSet hsk hsk1)) hp
  subst hj0
  refine ⟨rfl, ?_⟩
  have ht_nn : 0 ≤ t := hsol.isHybridTimeDomain.nonneg_of_mem hp
  rcases eq_or_lt_of_le ht_nn with rfl | hlt
  · simp
  · have hIcc := hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice h0 hp
    have hIoo := hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice h0 hp hlt
    have hnt := hsol.isHybridTimeDomain.nontrivial_hybridTimeSlice_of_lt h0 hp hlt
    let g : ℝ → ℝ := fun s ↦ Real.exp s * φ (s, 0)
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      Real.continuous_exp.continuousOn.mul ((hsol.isHybridArc.continuousOn_slice 0).mono hIcc)
    have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := by
      intro s hs
      have hd := ((isSolution_ofDeterministic_iff.mp hsol_cl).2.1 0 hnt s (hIoo hs)).2
      convert (Real.hasDerivAt_exp s).mul hd using 1
      ring
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv
    have hge : g t = g 0 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
    have hexp_eq : Real.exp t * φ (t, 0) = φ (0, 0) := by simpa [g] using hge
    calc φ (t, 0) = Real.exp (-t) * (Real.exp t * φ (t, 0)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = φ (0, 0) * Real.exp (-t) := by rw [hexp_eq, mul_comm]

private lemma isCaratheodorySolution_dampedLinear_exp (x₀ : ℝ) :
    (ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)).IsCaratheodorySolution
      pureFlowTimeDomain (pureFlowArc (fun t ↦ x₀ * Real.exp (-t))) := by
  rw [isCaratheodorySolution_ofDeterministic_iff isClosed_univ continuous_neg.continuousOn]
  refine isSolution_ofDeterministic_iff.mpr
    ⟨isHybridArc_pureFlowArc
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn,
    fun j hj t _ ↦ ⟨Set.mem_univ _, ?_⟩,
    fun _ _ _ htj1 ↦ False.elim (by have := (mem_pureFlowTimeDomain_iff.mp htj1).2; omega)⟩
  have hj0 : j = 0 := by
    by_contra hne; simp [hybridTimeSlice_pureFlowTimeDomain, hne] at hj
  subst hj0
  convert (hasDerivAt_neg t).exp.const_mul x₀ using 1 <;> simp [pureFlowArc_apply]

/-- For the damped scalar flow `ẋ = -x` with empty jump set, the reachable set from `[-1, 1]` is
exactly `[-1, 1]`. -/
theorem reachableSet_dampedLinear_Icc :
    (ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)).reachableSet (Set.Icc (-1) 1) =
      Set.Icc (-1) 1 := by
  refine Subset.antisymm ?_ (subset_reachableSet_of_subset fun x _ ↦ Or.inl (by simp))
  rintro z ⟨E_dom, φ, hsol, ⟨t, j⟩, hp, rfl⟩
  obtain ⟨rfl, heq⟩ := dampedLinear_apply_eq hsol.isCaratheodorySolution hsol.zero_mem hp
  have ht_nn : 0 ≤ t := hsol.isCaratheodorySolution.isHybridTimeDomain.nonneg_of_mem hp
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  rcases hsol.init_mem with ⟨hlo, hhi⟩
  rw [heq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For the damped scalar flow `ẋ = -x` with empty jump set, the $\Omega$-limit set from `[-1, 1]`
is the singleton `{0}`. -/
theorem omegaLimitSet_dampedLinear_Icc :
    (ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)).omegaLimitSet (Set.Icc (-1) 1) =
      {0} := by
  refine Subset.antisymm (fun z ⟨En, φn, pn, hsol, ht, hlim⟩ ↦ ?_) (fun z hz ↦ ?_)
  · have hzero : Tendsto (fun n ↦ φn n (pn n)) atTop (𝓝 0) := by
      have habs_le : ∀ n, |φn n (pn n)| ≤ Real.exp (-(pn n).1) := by
        intro n
        obtain ⟨hj, heq⟩ :=
          dampedLinear_apply_eq (hsol n).1.isCaratheodorySolution (hsol n).1.zero_mem (hsol n).2
        have h1 : |φn n (0, 0)| ≤ 1 := abs_le.mpr (hsol n).1.init_mem
        rw [show pn n = ((pn n).1, (pn n).2) from rfl, heq, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        calc |φn n (0, 0)| * Real.exp (-(pn n).1) ≤ 1 * Real.exp (-(pn n).1) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-(pn n).1) := one_mul _
      have ht1 : Tendsto (fun n ↦ (pn n).1) atTop atTop := by
        refine ht.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
        obtain ⟨hj, _⟩ :=
          dampedLinear_apply_eq (hsol n).1.isCaratheodorySolution (hsol n).1.zero_mem (hsol n).2
        simp [hj]
      have hexp : Tendsto (fun n ↦ Real.exp (-(pn n).1)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht1)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ abs_nonneg _) habs_le hexp)
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hlim hzero)
  · rw [Set.mem_singleton_iff.mp hz]
    refine ⟨fun _ ↦ pureFlowTimeDomain, fun _ ↦ pureFlowArc (fun _ ↦ 0), fun n ↦ ((n : ℝ), 0),
      fun n ↦ ⟨⟨mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩, Or.inl (by simp),
        by norm_num, ?_⟩, mem_pureFlowTimeDomain_iff.mpr ⟨Nat.cast_nonneg n, rfl⟩⟩,
      by simpa using tendsto_natCast_atTop_atTop,
      by simp [pureFlowArc_apply]⟩
    simpa [zero_mul] using isCaratheodorySolution_dampedLinear_exp 0

/-- Strict separation witness between `reachableSet` and `omegaLimitSet`: for `ẋ = -x`,
`1 ∈ R([-1, 1])` whereas `1 ∉ Ω([-1, 1])`. -/
theorem mem_reachableSet_and_notMem_omegaLimitSet_dampedLinear :
    (1 : ℝ) ∈ (ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)).reachableSet
        (Set.Icc (-1) 1) ∧
      (1 : ℝ) ∉ (ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)).omegaLimitSet
        (Set.Icc (-1) 1) := by
  rw [reachableSet_dampedLinear_Icc, omegaLimitSet_dampedLinear_Icc]
  exact ⟨by norm_num, by norm_num⟩

/-- Positive and negative witnesses on `ℝ` for `IsMaximalCaratheodorySolution`: the complete flow
`t ↦ e^{-t}` on `[0, ∞) × {0}` is maximal for `ẋ = -x`, whereas its zero-horizon truncation on
`{(0, 0)}` is a valid `IsCaratheodorySolutionFrom` that is not maximal. -/
theorem exists_isMaximalCaratheodorySolution_witnesses :
    ∃ (H : HybridInclusion ℝ) (E₁ E₂ : Set (ℝ × ℕ)) (φ₁ φ₂ : ℝ × ℕ → ℝ),
      H.IsMaximalCaratheodorySolution E₁ φ₁ ∧
      H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet) E₂ φ₂ ∧
      ¬ H.IsMaximalCaratheodorySolution E₂ φ₂ := by
  let H : HybridInclusion ℝ := ofDeterministic Set.univ (fun x : ℝ ↦ -x) ∅ (fun x ↦ x)
  let φ₁ : ℝ × ℕ → ℝ := pureFlowArc (fun t ↦ Real.exp (-t))
  have hsol₁ : H.IsCaratheodorySolution pureFlowTimeDomain φ₁ := by
    simpa [H, φ₁, one_mul] using isCaratheodorySolution_dampedLinear_exp 1
  have hmax₁ : H.IsMaximalCaratheodorySolution pureFlowTimeDomain φ₁ :=
    isMaximalCaratheodorySolution_pureFlowTimeDomain_of_jumpSet_empty rfl (by simp [H]) hsol₁
  have hfrom₂ : H.IsCaratheodorySolutionFrom (closure H.flowSet ∪ H.jumpSet)
      {(0, 0)} (fun _ ↦ 1) :=
    isCaratheodorySolutionFrom_singleton_zero_time (by simp [H]) (by simp [H])
  refine ⟨H, pureFlowTimeDomain, {(0, 0)}, φ₁, fun _ ↦ 1, hmax₁, hfrom₂, fun hmax₂ ↦ ?_⟩
  have heq := hmax₂.eq_of_subset hmax₁.isCaratheodorySolutionFrom
    (Set.singleton_subset_iff.mpr (mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩))
    (fun p hp ↦ by
      rw [Set.mem_singleton_iff.mp hp]
      simp [φ₁, pureFlowArc_apply])
  have hmem : ((1 : ℝ), 0) ∈ ({(0, 0)} : Set (ℝ × ℕ)) :=
    heq ▸ mem_pureFlowTimeDomain_iff.mpr ⟨zero_le_one, rfl⟩
  norm_num at hmem

end Witnesses

end HybridInclusion

end Dynamics
