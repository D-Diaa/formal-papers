module

public import PaperLib.Optimization.Combinatorial.TrafficAssignment.Beckmann

/-!
# Wardrop–Beckmann Equivalence, Existence, and Link-Flow Uniqueness

Main optimization theorems for static multi-commodity traffic assignment:

1. **Wardrop–Beckmann equivalence**: `isWardropEquilibrium_iff_variationalInequality` and
   `isMinOn_beckmannObj_iff_isWardropEquilibrium` (under `ContinuousOn` and `MonotoneOn` link
   latencies on `[0, ∞)`).
2. **Existence**: `exists_isMinOn_beckmannObj` and `exists_isWardropEquilibrium` under
   nonnegative demands, reachability for positive demands, and `ContinuousOn` link latencies on
   `[0, ∞)`.
3. **Link-flow uniqueness**: `inducedLinkFlow_eq_of_isMinOn_beckmannObj` and
   `inducedLinkFlow_eq_of_isWardropEquilibrium` under `ContinuousOn` and `StrictMonoOn` link
   latencies on `[0, ∞)`.

## Main declarations

* `PaperLib.TrafficAssignment.sum_cost_mul_sub_inducedLinkFlow_eq`,
  `PaperLib.TrafficAssignment.isWardropEquilibrium_iff_variationalInequality`,
  `PaperLib.TrafficAssignment.isMinOn_beckmannObj_iff_isWardropEquilibrium`.
* `PaperLib.TrafficAssignment.exists_isMinOn_beckmannObj`,
  `PaperLib.TrafficAssignment.exists_isWardropEquilibrium`.
* `PaperLib.TrafficAssignment.inducedLinkFlow_eq_of_isMinOn_beckmannObj`,
  `PaperLib.TrafficAssignment.inducedLinkFlow_eq_of_isWardropEquilibrium`.

## References

* M. Beckmann, C. B. McGuire, and C. B. Winsten, *Studies in the Economics of Transportation*,
  Yale University Press, New Haven, CT, 1956.
* G. Carlier, C. Jimenez, and F. Santambrogio, "Optimal Transportation with Traffic Congestion
  and Wardrop Equilibria," *SIAM Journal on Control and Optimization* **47** (2008), 1330–1350,
  `doi:10.1137/060672832`.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, `doi:10.1007/b97544`, ISBN 9780387955810.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Society for Industrial and Applied Mathematics, 2000,
  `doi:10.1137/1.9780898719451`, ISBN 9780898714661.
* D. Paccagnan, B. Gentile, F. Parise, M. Kamgarpour, and J. Lygeros, "Nash and Wardrop
  Equilibria in Aggregative Games With Coupling Constraints," *IEEE Transactions on Automatic
  Control* **64** (2018), 1373–1388, `doi:10.1109/tac.2018.2849946`.
* T. Roughgarden, *Selfish Routing and the Price of Anarchy*, MIT Press, Cambridge, MA, 2005.

## Tags

traffic assignment, Wardrop equilibrium, Beckmann potential, variational inequality
-/

public section

namespace PaperLib.TrafficAssignment

open Finset TauCeti

/-! ### Wardrop–Beckmann equivalence, existence, and link-flow uniqueness -/

section EquivalenceExistenceUniqueness

variable {V ι : Type*} {Q : V → V → Type*} [Fintype ι] [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Path-sum expansion of the variational pairing `∑ u v e, costFn e (x e) * (x' e - x e)`
for link flows `x = inducedLinkFlow h` and `x' = inducedLinkFlow h'`. -/
theorem sum_cost_mul_sub_inducedLinkFlow_eq (costFn : Assignment Q (ℝ → ℝ)) {s t : ι → V}
    (h h' : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    (∑ u, ∑ v, ∑ e : Q u v,
        costFn e (inducedLinkFlow h e) * (inducedLinkFlow h' e - inducedLinkFlow h e)) =
      (∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        h' k p * pathTravelTime costFn (inducedLinkFlow h) p) -
      (∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        h k p * pathTravelTime costFn (inducedLinkFlow h) p) := by
  have hdiff : (∑ u, ∑ v, ∑ e : Q u v,
      costFn e (inducedLinkFlow h e) * (inducedLinkFlow h' e - inducedLinkFlow h e)) =
      assignmentCost (linkTravelTime costFn (inducedLinkFlow h))
        (inducedLinkFlow h' - inducedLinkFlow h) := by
    rw [assignmentCost_def]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rw [smul_eq_mul, linkTravelTime_apply, mul_comm]
    rfl
  rw [hdiff, assignmentCost_sub_right, assignmentCost_inducedLinkFlow,
    assignmentCost_inducedLinkFlow]
  simp only [pathTravelTime_def]

/-- **Variational-inequality characterization of Wardrop equilibrium.** A path flow `h` is a
Wardrop equilibrium if and only if it is feasible and solves the path-flow variational inequality
for `linkTravelTime costFn (inducedLinkFlow h)`. -/
theorem isWardropEquilibrium_iff_variationalInequality {costFn : Assignment Q (ℝ → ℝ)}
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} :
    IsWardropEquilibrium costFn s t d h ↔
      IsFeasiblePathFlow Q s t d h ∧
        ∀ h' ∈ feasiblePathFlowSet Q s t d,
          0 ≤ ∑ u, ∑ v, ∑ e : Q u v,
            costFn e (inducedLinkFlow h e) * (inducedLinkFlow h' e - inducedLinkFlow h e) := by
  classical
  constructor
  · intro hw
    refine ⟨hw.feasible, fun h' hh' ↦ ?_⟩
    have h'feas := mem_feasiblePathFlowSet_iff.mp hh'
    rw [sum_cost_mul_sub_inducedLinkFlow_eq, sub_nonneg]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hne : (simplePathFinset Q (s k) (t k)).Nonempty
    · obtain ⟨q₀, _, hq₀⟩ :=
        Finset.exists_min_image (simplePathFinset Q (s k) (t k))
          (fun q ↦ pathTravelTime costFn (inducedLinkFlow h) q) hne
      have heq_p : ∀ p ∈ simplePathFinset Q (s k) (t k),
          h k p * pathTravelTime costFn (inducedLinkFlow h) p =
            h k p * pathTravelTime costFn (inducedLinkFlow h) q₀ := by
        intro p hp
        rcases (hw.feasible.nonneg k p).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact congrArg (h k p * ·)
            (le_antisymm (hw.le_of_pos hpos q₀) (hq₀ p hp))
      have hle_q : ∀ q ∈ simplePathFinset Q (s k) (t k),
          h' k q * pathTravelTime costFn (inducedLinkFlow h) q₀ ≤
            h' k q * pathTravelTime costFn (inducedLinkFlow h) q := fun q hq ↦
        mul_le_mul_of_nonneg_left (hq₀ q hq) (h'feas.nonneg k q)
      calc (∑ p ∈ simplePathFinset Q (s k) (t k),
              h k p * pathTravelTime costFn (inducedLinkFlow h) p)
          = ∑ p ∈ simplePathFinset Q (s k) (t k),
              h k p * pathTravelTime costFn (inducedLinkFlow h) q₀ :=
            Finset.sum_congr rfl heq_p
        _ = d k * pathTravelTime costFn (inducedLinkFlow h) q₀ := by
            rw [← Finset.sum_mul, hw.feasible.sum_eq k]
        _ = (∑ q ∈ simplePathFinset Q (s k) (t k), h' k q) *
              pathTravelTime costFn (inducedLinkFlow h) q₀ := by
            rw [h'feas.sum_eq k]
        _ = ∑ q ∈ simplePathFinset Q (s k) (t k),
              h' k q * pathTravelTime costFn (inducedLinkFlow h) q₀ :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ q ∈ simplePathFinset Q (s k) (t k),
              h' k q * pathTravelTime costFn (inducedLinkFlow h) q :=
            Finset.sum_le_sum hle_q
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty]
  · rintro ⟨hfeas, hvi⟩
    refine ⟨hfeas, fun k₀ p₀ hp₀ q₀ ↦ ?_⟩
    by_cases hpq : p₀ = q₀
    · rw [hpq]
    · let h' : ∀ k, SimplePath Q (s k) (t k) → ℝ := fun k ↦
        if hk : k = k₀ then
          by subst hk; exact fun p ↦ if p = q₀ then h k q₀ + h k p₀ else if p = p₀ then 0 else h k p
        else h k
      have hh'k₀ : ∀ p, h' k₀ p =
          if p = q₀ then h k₀ q₀ + h k₀ p₀ else if p = p₀ then 0 else h k₀ p := fun p ↦ by
        simp [h']
      have hh'ne : ∀ k, k ≠ k₀ → ∀ p, h' k p = h k p := fun k hk p ↦ by
        simp [h', hk]
      have hh' : h' ∈ feasiblePathFlowSet Q s t d := by
        rw [mem_feasiblePathFlowSet_iff, isFeasiblePathFlow_iff]
        refine ⟨fun k p ↦ ?_, fun k ↦ ?_⟩
        · by_cases hk : k = k₀
          · subst hk
            rw [hh'k₀ p]
            split_ifs
            · exact add_nonneg (hfeas.nonneg k q₀) (hfeas.nonneg k p₀)
            · exact le_rfl
            · exact hfeas.nonneg k p
          · rw [hh'ne k hk p]
            exact hfeas.nonneg k p
        · by_cases hk : k = k₀
          · subst hk
            have hdiff : ∑ p ∈ simplePathFinset Q (s k) (t k), (h' k p - h k p) = 0 := by
              have hterm : ∀ p ∈ simplePathFinset Q (s k) (t k),
                  h' k p - h k p =
                    (if p = q₀ then h k p₀ else 0) - (if p = p₀ then h k p₀ else 0) := by
                intro p _
                rw [hh'k₀ p]
                by_cases h1 : p = q₀
                · subst h1; simp [Ne.symm hpq]
                · by_cases h2 : p = p₀
                  · subst h2; simp [hpq]
                  · simp [h1, h2]
              rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
                Finset.sum_ite_eq']
              simp [mem_simplePathFinset p₀, mem_simplePathFinset q₀]
            linarith [Finset.sum_sub_distrib (f := fun p ↦ h' k p) (g := fun p ↦ h k p)
              (s := simplePathFinset Q (s k) (t k)), hfeas.sum_eq k]
          · have hcongr : ∀ p ∈ simplePathFinset Q (s k) (t k), h' k p = h k p :=
              fun p _ ↦ hh'ne k hk p
            rw [Finset.sum_congr rfl hcongr, hfeas.sum_eq k]
      have hvi' := hvi h' hh'
      rw [sum_cost_mul_sub_inducedLinkFlow_eq, sub_nonneg] at hvi'
      have hsub_eq : (∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
            h' k p * pathTravelTime costFn (inducedLinkFlow h) p) -
          (∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
            h k p * pathTravelTime costFn (inducedLinkFlow h) p) =
          h k₀ p₀ * (pathTravelTime costFn (inducedLinkFlow h) q₀ -
            pathTravelTime costFn (inducedLinkFlow h) p₀) := by
        rw [← Finset.sum_sub_distrib]
        have hzero : ∀ k ∈ (Finset.univ : Finset ι), k ≠ k₀ →
            (∑ p ∈ simplePathFinset Q (s k) (t k),
              h' k p * pathTravelTime costFn (inducedLinkFlow h) p) -
            (∑ p ∈ simplePathFinset Q (s k) (t k),
              h k p * pathTravelTime costFn (inducedLinkFlow h) p) = 0 := by
          intro k _ hk
          have hcongr : ∀ p ∈ simplePathFinset Q (s k) (t k),
              h' k p * pathTravelTime costFn (inducedLinkFlow h) p =
                h k p * pathTravelTime costFn (inducedLinkFlow h) p :=
            fun p _ ↦ by rw [hh'ne k hk p]
          rw [Finset.sum_congr rfl hcongr, sub_self]
        rw [Finset.sum_eq_single k₀ hzero (fun hmem ↦ False.elim (hmem (Finset.mem_univ k₀))),
          ← Finset.sum_sub_distrib]
        have hterm : ∀ p ∈ simplePathFinset Q (s k₀) (t k₀),
            h' k₀ p * pathTravelTime costFn (inducedLinkFlow h) p -
              h k₀ p * pathTravelTime costFn (inducedLinkFlow h) p =
              (if p = q₀ then h k₀ p₀ * pathTravelTime costFn (inducedLinkFlow h) q₀ else 0) -
              (if p = p₀ then h k₀ p₀ * pathTravelTime costFn (inducedLinkFlow h) p₀ else 0) := by
          intro p _
          rw [hh'k₀ p]
          by_cases h1 : p = q₀
          · subst h1; simp [Ne.symm hpq]; ring
          · by_cases h2 : p = p₀
            · subst h2; simp [hpq]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [mem_simplePathFinset p₀, mem_simplePathFinset q₀, ↓reduceIte, mul_sub]
      have hprod : 0 ≤ h k₀ p₀ * (pathTravelTime costFn (inducedLinkFlow h) q₀ -
          pathTravelTime costFn (inducedLinkFlow h) p₀) := by
        rw [← hsub_eq]
        exact sub_nonneg.mpr hvi'
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hp₀)

/-- **Wardrop–Beckmann equivalence theorem.** Under continuous, monotone nondecreasing link cost
functions on `[0, ∞)`, a feasible path flow `h` minimizes the Beckmann objective over
`feasiblePathFlowSet Q s t d` if and only if `h` is a Wardrop equilibrium. -/
theorem isMinOn_beckmannObj_iff_isWardropEquilibrium {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hm : ∀ u v (e : Q u v), MonotoneOn (costFn e) (Set.Ici 0))
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hfeas : IsFeasiblePathFlow Q s t d h) :
    IsMinOn (beckmannObj costFn ∘ inducedLinkFlow) (feasiblePathFlowSet Q s t d) h ↔
      IsWardropEquilibrium costFn s t d h := by
  rw [isWardropEquilibrium_iff_variationalInequality]
  constructor
  · intro hmin
    exact ⟨hfeas, variationalInequality_of_isMinOn_beckmannObj hc hfeas hmin⟩
  · rintro ⟨-, hvi⟩ h' hh'
    have h'feas := mem_feasiblePathFlowSet_iff.mp hh'
    have hle := sum_cost_mul_sub_le_beckmannObj_sub hc hm
      (inducedLinkFlow_nonneg hfeas.nonneg) (inducedLinkFlow_nonneg h'feas.nonneg)
    have hnonneg := hvi h' hh'
    simp only [Function.comp_apply]
    exact sub_nonneg.mp (le_trans hnonneg hle)

/-- **Existence of a Beckmann minimizer.** Whenever all demands are nonnegative, every strictly
positive demand has a simple path, and all link cost functions are continuous on `[0, ∞)`, the
Beckmann objective attains its minimum on `feasiblePathFlowSet Q s t d`. -/
theorem exists_isMinOn_beckmannObj {costFn : Assignment Q (ℝ → ℝ)} {s t : ι → V} {d : ι → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hreach : ∀ k, 0 < d k → Nonempty (SimplePath Q (s k) (t k)))
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0)) :
    ∃ h ∈ feasiblePathFlowSet Q s t d,
      IsMinOn (beckmannObj costFn ∘ inducedLinkFlow) (feasiblePathFlowSet Q s t d) h :=
  (isCompact_feasiblePathFlowSet s t d).exists_isMinOn
    ((nonempty_feasiblePathFlowSet_iff s t d).mpr ⟨hd, hreach⟩)
    (continuousOn_beckmannObj_inducedLinkFlow s t d hc)

/-- **Uniqueness of link flows for Beckmann minimizers.** When every link cost function is
continuous and strictly monotone on `[0, ∞)`, any two feasible minimizers of the Beckmann
objective induce identical aggregate link flows. -/
theorem inducedLinkFlow_eq_of_isMinOn_beckmannObj {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hsm : ∀ u v (e : Q u v), StrictMonoOn (costFn e) (Set.Ici 0))
    {s t : ι → V} {d : ι → ℝ} {h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (h₁feas : IsFeasiblePathFlow Q s t d h₁) (h₂feas : IsFeasiblePathFlow Q s t d h₂)
    (h₁min : IsMinOn (beckmannObj costFn ∘ inducedLinkFlow) (feasiblePathFlowSet Q s t d) h₁)
    (h₂min : IsMinOn (beckmannObj costFn ∘ inducedLinkFlow) (feasiblePathFlowSet Q s t d) h₂) :
    inducedLinkFlow h₁ = inducedLinkFlow h₂ := by
  by_contra hne
  have hvi := variationalInequality_of_isMinOn_beckmannObj hc h₁feas h₁min h₂
    (mem_feasiblePathFlowSet_iff.mpr h₂feas)
  have hlt := sum_cost_mul_sub_lt_beckmannObj_sub hc hsm
    (inducedLinkFlow_nonneg h₁feas.nonneg) (inducedLinkFlow_nonneg h₂feas.nonneg) hne
  have heq : beckmannObj costFn (inducedLinkFlow h₂) = beckmannObj costFn (inducedLinkFlow h₁) :=
    le_antisymm (h₂min (mem_feasiblePathFlowSet_iff.mpr h₁feas))
      (h₁min (mem_feasiblePathFlowSet_iff.mpr h₂feas))
  have hzero : (0 : ℝ) < 0 := by
    calc (0 : ℝ) ≤ ∑ u, ∑ v, ∑ e : Q u v,
          costFn e (inducedLinkFlow h₁ e) * (inducedLinkFlow h₂ e - inducedLinkFlow h₁ e) := hvi
      _ < beckmannObj costFn (inducedLinkFlow h₂) - beckmannObj costFn (inducedLinkFlow h₁) := hlt
      _ = 0 := by rw [heq, sub_self]
  exact lt_irrefl 0 hzero

end EquivalenceExistenceUniqueness

section FiniteEquilibrium

variable {V ι : Type*} {Q : V → V → Type*} [Fintype ι] [Finite V] [∀ u v, Finite (Q u v)]

/-- **Existence of a Wardrop equilibrium.** Under nonnegative demands, reachability for positive
demands, and `ContinuousOn` link cost functions on `[0, ∞)`, there exists a Wardrop equilibrium
(proved by taking a Beckmann minimizer and applying the directional variational inequality). -/
theorem exists_isWardropEquilibrium {costFn : Assignment Q (ℝ → ℝ)} {s t : ι → V} {d : ι → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hreach : ∀ k, 0 < d k → Nonempty (SimplePath Q (s k) (t k)))
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0)) :
    ∃ h, IsWardropEquilibrium costFn s t d h := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
  obtain ⟨h, hh, hmin⟩ := exists_isMinOn_beckmannObj hd hreach hc
  have hfeas := mem_feasiblePathFlowSet_iff.mp hh
  exact ⟨h, isWardropEquilibrium_iff_variationalInequality.mpr
    ⟨hfeas, variationalInequality_of_isMinOn_beckmannObj hc hfeas hmin⟩⟩

/-- **Uniqueness of equilibrium link flows.** When every link cost function is continuous and
strictly monotone on `[0, ∞)`, any two Wardrop equilibria induce identical aggregate link flows.
-/
theorem inducedLinkFlow_eq_of_isWardropEquilibrium {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hsm : ∀ u v (e : Q u v), StrictMonoOn (costFn e) (Set.Ici 0))
    {s t : ι → V} {d : ι → ℝ} {h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hw₁ : IsWardropEquilibrium costFn s t d h₁) (hw₂ : IsWardropEquilibrium costFn s t d h₂) :
    inducedLinkFlow h₁ = inducedLinkFlow h₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
  have hm : ∀ u v (e : Q u v), MonotoneOn (costFn e) (Set.Ici 0) :=
    fun u v e ↦ (hsm u v e).monotoneOn
  have h₁min := (isMinOn_beckmannObj_iff_isWardropEquilibrium hc hm hw₁.feasible).mpr hw₁
  have h₂min := (isMinOn_beckmannObj_iff_isWardropEquilibrium hc hm hw₂.feasible).mpr hw₂
  exact inducedLinkFlow_eq_of_isMinOn_beckmannObj hc hsm hw₁.feasible hw₂.feasible h₁min h₂min

end FiniteEquilibrium

end PaperLib.TrafficAssignment
