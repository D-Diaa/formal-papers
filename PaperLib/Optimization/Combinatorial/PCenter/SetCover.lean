module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.Combinatorial.PCenter.Basic

/-!
# Threshold Set-Cover Duality, Binary Search, and LP Relaxations for p-Center

Reusable optimization infrastructure connecting the discrete $p$-center problem
(`Optimization.Combinatorial.PCenter.Basic`) to threshold set-cover subproblems, exact binary
search over the sorted pairwise distance spectrum, and inequality-form linear programming
relaxations (`Optimization.LinearProgramming.StrongDuality`):

1. **Threshold set-cover predicates and $p$-center equivalence
   (`PaperLib.PCenter.IsThresholdCover`, `PaperLib.PCenter.IsMinThresholdCover`,
   `PaperLib.PCenter.pCenterVal_le_iff_isThresholdCover`,
   `PaperLib.PCenter.exists_isPCenterOptimalOn_radius_le_iff`)**: threshold coverage of `R` within
   `D`, monotonicity/antitonicity, minimum-cardinality threshold covers, and exact equivalence with
   $p$-center radius bounds.
2. **Sorted pairwise distance spectrum and exact binary search (`PaperLib.PCenter.sortedDists`,
   `PaperLib.PCenter.binSearchLoop`, `PaperLib.PCenter.binSearchPCenter`,
   `PaperLib.PCenter.binSearchEarlyPCenter`)**: strictly increasing order embedding of
   `distSet d R J`, bisection loop with `Nat.clog 2 (ub - lb + 1)` iteration bound
   (`PaperLib.PCenter.binSearchLoop_steps_le`), and global optimality on `(R, J)` for standard and
   lower-bound-first binary search.
3. **Inequality-form LP relaxation $(LP\text{-}SC(D))$ (`PaperLib.PCenter.setCoverLPMatrix`,
   `PaperLib.PCenter.IsSetCoverLPFeasible`, `PaperLib.PCenter.IsSetCoverLPOptimal`,
   `PaperLib.PCenter.setCoverLP_clamp_one`,
   `PaperLib.PCenter.exists_isSetCoverLPOptimal_of_feasible`,
   `PaperLib.PCenter.relaxedBinSearchLB`)**: binary incidence matrix `A(D) ∈ ℝ^{R × J}`, primal
   feasibility and optimality via `LinearProgramming.IsIneqPrimalFeasible` /
   `IsIneqPrimalOptimal`, indicator feasibility, $[0, 1]$-clamping without objective increase,
   unconditional strong LP duality and attainment, LP infeasibility certificates
   (`PaperLib.PCenter.not_exists_isThresholdCover_of_lp_gt`), and relaxed binary search lower
   bounds on `pCenterRadius`.
4. **Concrete `Fin 2` witnesses**: non-vacuity and sharpness witnesses on `Fin 2` verifying
   `pCenterVal_le_iff_isThresholdCover`, `binSearchPCenter`, `IsSetCoverLPFeasible`,
   $[0, 1]$-clamping, and LP-certified infeasibility.

All results are proved under standard Lean axioms.

## Main definitions

- **Threshold set-cover predicates**: `PaperLib.PCenter.IsThresholdCover`,
  `PaperLib.PCenter.IsMinThresholdCover`.
- **Sorted distance spectrum & binary search**: `PaperLib.PCenter.sortedDists`,
  `PaperLib.PCenter.sortedDistAt`, `PaperLib.PCenter.binSearchLoop`,
  `PaperLib.PCenter.binSearchSteps`, `PaperLib.PCenter.binSearchPCenter`,
  `PaperLib.PCenter.binSearchEarlyPCenter`, `PaperLib.PCenter.binSearchEarlyPCenterSteps`.
- **Set-cover LP relaxation & relaxed search**: `PaperLib.PCenter.setCoverLPMatrix`,
  `PaperLib.PCenter.IsSetCoverLPFeasible`, `PaperLib.PCenter.IsSetCoverLPOptimal`,
  `PaperLib.PCenter.relaxedBinSearchIdx`, `PaperLib.PCenter.relaxedBinSearchLB`.
- **Concrete witnesses**: `PaperLib.PCenter.witnessSolveCover2`,
  `PaperLib.PCenter.witnessDist2Real`.

## Main results

- **Threshold cover & $p$-center equivalence**: `PaperLib.PCenter.isThresholdCover_def`,
  `PaperLib.PCenter.isThresholdCover_iff`, `PaperLib.PCenter.isThresholdCover_mono_threshold`,
  `PaperLib.PCenter.isThresholdCover_anti_clients`, `PaperLib.PCenter.isThresholdCover_mono_sites`,
  `PaperLib.PCenter.nonempty_of_isThresholdCover`,
  `PaperLib.PCenter.pCenterVal_le_iff_isThresholdCover`,
  `PaperLib.PCenter.pCenterRadius_le_coe_iff_isThresholdCover`,
  `PaperLib.PCenter.isMinThresholdCover_def`, `PaperLib.PCenter.isMinThresholdCover_iff`,
  `PaperLib.PCenter.IsMinThresholdCover.subset`,
  `PaperLib.PCenter.IsMinThresholdCover.isThresholdCover`,
  `PaperLib.PCenter.IsMinThresholdCover.card_le`,
  `PaperLib.PCenter.IsMinThresholdCover.nonempty`,
  `PaperLib.PCenter.exists_isMinThresholdCover_of_exists`,
  `PaperLib.PCenter.exists_isPCenterFeasibleOn_radius_le_iff`,
  `PaperLib.PCenter.exists_isPCenterOptimalOn_radius_le_iff`,
  `PaperLib.PCenter.IsPCenterOptimalOn.radius_le_coe_iff`.
- **Sorted spectrum & binary search**: `PaperLib.PCenter.sortedDists_def`,
  `PaperLib.PCenter.sortedDists_strictMono`, `PaperLib.PCenter.sortedDists_le_iff`,
  `PaperLib.PCenter.sortedDists_lt_iff`, `PaperLib.PCenter.sortedDists_mem_distSet`,
  `PaperLib.PCenter.mem_range_sortedDists_iff`, `PaperLib.PCenter.exists_sortedDists_eq_iff`,
  `PaperLib.PCenter.exists_sortedDists_eq_pCenterVal`, `PaperLib.PCenter.card_distSet_pos`,
  `PaperLib.PCenter.isThresholdCover_sortedDists_last`, `PaperLib.PCenter.sortedDistAt_def`,
  `PaperLib.PCenter.sortedDistAt_of_lt`, `PaperLib.PCenter.binSearchLoop_steps_le`,
  `PaperLib.PCenter.binSearchLoop_spec`, `PaperLib.PCenter.isPCenterOptimalOn_binSearchPCenter`,
  `PaperLib.PCenter.binSearchEarlyPCenter_eq_of_some`,
  `PaperLib.PCenter.binSearchEarlyPCenterSteps_eq_one_of_some`,
  `PaperLib.PCenter.binSearchEarlyPCenter_steps_le`,
  `PaperLib.PCenter.isPCenterOptimalOn_binSearchEarlyPCenter`.
- **Set-cover LP duality & relaxed bounds**: `PaperLib.PCenter.setCoverLPMatrix_def`,
  `PaperLib.PCenter.setCoverLPMatrix_apply`, `PaperLib.PCenter.isSetCoverLPFeasible_def`,
  `PaperLib.PCenter.isSetCoverLPFeasible_iff`, `PaperLib.PCenter.IsSetCoverLPFeasible.le_mulVec`,
  `PaperLib.PCenter.IsSetCoverLPFeasible.nonneg`,
  `PaperLib.PCenter.IsSetCoverLPFeasible.to_isIneqPrimalFeasible`,
  `PaperLib.PCenter.isSetCoverLPOptimal_def`, `PaperLib.PCenter.isSetCoverLPOptimal_iff`,
  `PaperLib.PCenter.IsSetCoverLPOptimal.feasible`,
  `PaperLib.PCenter.IsSetCoverLPOptimal.le_dotProduct`,
  `PaperLib.PCenter.IsSetCoverLPOptimal.to_isIneqPrimalOptimal`,
  `PaperLib.PCenter.isSetCoverLPFeasible_mono_threshold`,
  `PaperLib.PCenter.isSetCoverLPFeasible_indicator`, `PaperLib.PCenter.setCoverLP_clamp_one`,
  `PaperLib.PCenter.exists_isSetCoverLPOptimal_of_feasible`,
  `PaperLib.PCenter.not_exists_isThresholdCover_of_lp_gt`,
  `PaperLib.PCenter.relaxedBinSearchLB_mem_distSet`,
  `PaperLib.PCenter.relaxedBinSearchLB_le_pCenterRadius`.
- **Concrete witnesses**: `PaperLib.PCenter.isThresholdCover_witnessDist2_singleton_zero_two`,
  `PaperLib.PCenter.pCenterVal_witnessDist2_le_two_via_cover`,
  `PaperLib.PCenter.not_isThresholdCover_witnessDist2_singleton_zero_one`,
  `PaperLib.PCenter.binSearchPCenter_witnessDist2_eq`,
  `PaperLib.PCenter.isPCenterOptimalOn_binSearchPCenter_witnessDist2`,
  `PaperLib.PCenter.isSetCoverLPOptimal_witnessDist2Real_two`,
  `PaperLib.PCenter.not_isSetCoverLPFeasible_witnessDist2Real_one_half`,
  `PaperLib.PCenter.not_exists_isThresholdCover_witnessDist2Real_one`.

## References

- D. S. Hochbaum and D. B. Shmoys, *A best possible heuristic for the $k$-center problem*,
  Math. Oper. Res. 10 (1985), no. 2, 180–184. DOI `10.1287/moor.10.2.180`.
- S. Elloumi, M. Labbé, and Y. Pochet, *A new formulation and resolution method for the
  $p$-center problem*, INFORMS J. Comput. 16 (2004), no. 1, 84–94.
  DOI `10.1287/ijoc.1030.0028`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics, Springer, 2012. DOI `10.1007/978-3-642-24488-9`.
- D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed.,
  International Series in Operations Research & Management Science, Springer, 2008.
  DOI `10.1007/978-0-387-74503-9`.
-/

public section

namespace PaperLib.PCenter

/-! ### 1. Threshold set-cover predicates and p-center equivalence -/

section ThresholdCover

variable {ι κ α : Type*}

/-- Predicate stating that facility subset `S` covers every client `i ∈ R` within threshold
distance `D`. -/
def IsThresholdCover [Preorder α] (d : ι → κ → α) (R : Finset ι) (D : α) (S : Finset κ) :
    Prop :=
  ∀ i ∈ R, ∃ j ∈ S, d i j ≤ D

/-- Definitional expansion of `PaperLib.PCenter.IsThresholdCover`. -/
theorem isThresholdCover_def [Preorder α] (d : ι → κ → α) (R : Finset ι) (D : α)
    (S : Finset κ) : IsThresholdCover d R D S = (∀ i ∈ R, ∃ j ∈ S, d i j ≤ D) := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsThresholdCover`. -/
theorem isThresholdCover_iff [Preorder α] (d : ι → κ → α) (R : Finset ι) (D : α)
    (S : Finset κ) : IsThresholdCover d R D S ↔ ∀ i ∈ R, ∃ j ∈ S, d i j ≤ D := Iff.rfl

/-- Threshold coverage is monotone in the threshold distance `D`. -/
theorem isThresholdCover_mono_threshold [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {D₁ D₂ : α} {S : Finset κ} (hD : D₁ ≤ D₂) (h : IsThresholdCover d R D₁ S) :
    IsThresholdCover d R D₂ S :=
  fun i hi ↦ let ⟨j, hj, hd⟩ := h i hi; ⟨j, hj, le_trans hd hD⟩

/-- Threshold coverage is antitone in the client set `R`. -/
theorem isThresholdCover_anti_clients [Preorder α] {d : ι → κ → α} {R₁ R₂ : Finset ι}
    {D : α} {S : Finset κ} (hR : R₁ ⊆ R₂) (h : IsThresholdCover d R₂ D S) :
    IsThresholdCover d R₁ D S :=
  fun i hi ↦ h i (hR hi)

/-- Threshold coverage is monotone in the opened facility set `S`. -/
theorem isThresholdCover_mono_sites [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {D : α} {S₁ S₂ : Finset κ} (hS : S₁ ⊆ S₂) (h : IsThresholdCover d R D S₁) :
    IsThresholdCover d R D S₂ :=
  fun i hi ↦ let ⟨j, hj, hd⟩ := h i hi; ⟨j, hS hj, hd⟩

/-- Any threshold cover of a nonempty client set `R` is nonempty. -/
theorem nonempty_of_isThresholdCover [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {D : α} {S : Finset κ} (hR : R.Nonempty) (h : IsThresholdCover d R D S) : S.Nonempty := by
  obtain ⟨i, hi⟩ := hR; obtain ⟨j, hj, -⟩ := h i hi; exact ⟨j, hj⟩

/-- On nonempty `R` and `S`, `pCenterVal d R S hR hS ≤ D` is equivalent to
`IsThresholdCover d R D S`. -/
theorem pCenterVal_le_iff_isThresholdCover [LinearOrder α] (d : ι → κ → α)
    {R : Finset ι} {S : Finset κ} (hR : R.Nonempty) (hS : S.Nonempty) (D : α) :
    pCenterVal d R S hR hS ≤ D ↔ IsThresholdCover d R D S :=
  pCenterVal_le_iff d hR hS D

/-- On a nonempty client set `R`, `pCenterRadius d R S ≤ (D : WithTop α)` is equivalent to
`IsThresholdCover d R D S` for every facility subset `S`. -/
theorem pCenterRadius_le_coe_iff_isThresholdCover [LinearOrder α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) (D : α) (S : Finset κ) :
    pCenterRadius d R S ≤ (D : WithTop α) ↔ IsThresholdCover d R D S := by
  by_cases hS : S.Nonempty
  · rw [pCenterRadius_eq_coe_pCenterVal d hR hS, WithTop.coe_le_coe,
      pCenterVal_le_iff_isThresholdCover d hR hS D]
  · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hS_empty
    refine ⟨fun hrad ↦ ?_, fun hcov ↦ absurd (nonempty_of_isThresholdCover hR hcov) hS⟩
    rw [pCenterRadius_of_nonempty d hR] at hrad
    obtain ⟨i, hi⟩ := hR
    have htop : (⊤ : WithTop α) ≤ (D : WithTop α) := by
      simpa [allocDist_empty] using le_trans (Finset.le_sup' (allocDist d ∅) hi) hrad
    exact absurd htop (not_le_of_gt (WithTop.coe_lt_top D))

/-- A facility subset `S` is a minimum-cardinality threshold `D`-cover on `(R, J)` if `S ⊆ J`,
`S` covers `R` within `D`, and `S.card ≤ S'.card` for every `S' ⊆ J` covering `R` within `D`. -/
def IsMinThresholdCover [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (S : Finset κ) : Prop :=
  S ⊆ J ∧ IsThresholdCover d R D S ∧ ∀ S', S' ⊆ J → IsThresholdCover d R D S' → S.card ≤ S'.card

/-- Definitional expansion of `PaperLib.PCenter.IsMinThresholdCover`. -/
theorem isMinThresholdCover_def [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (S : Finset κ) :
    IsMinThresholdCover d R J D S =
      (S ⊆ J ∧ IsThresholdCover d R D S ∧
        ∀ S', S' ⊆ J → IsThresholdCover d R D S' → S.card ≤ S'.card) := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsMinThresholdCover`. -/
theorem isMinThresholdCover_iff [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) (D : α) (S : Finset κ) :
    IsMinThresholdCover d R J D S ↔
      S ⊆ J ∧ IsThresholdCover d R D S ∧
        ∀ S', S' ⊆ J → IsThresholdCover d R D S' → S.card ≤ S'.card := Iff.rfl

/-- A minimum threshold cover on `(R, J)` is contained in `J`. -/
theorem IsMinThresholdCover.subset [Preorder α] {d : ι → κ → α} {R : Finset ι} {J : Finset κ}
    {D : α} {S : Finset κ} (h : IsMinThresholdCover d R J D S) : S ⊆ J := h.1

/-- A minimum threshold cover on `(R, J)` is a threshold cover of `R` within `D`. -/
theorem IsMinThresholdCover.isThresholdCover [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {S : Finset κ} (h : IsMinThresholdCover d R J D S) :
    IsThresholdCover d R D S := h.2.1

/-- A minimum threshold cover minimizes cardinality among all subsets of `J` covering `R`. -/
theorem IsMinThresholdCover.card_le [Preorder α] {d : ι → κ → α} {R : Finset ι} {J : Finset κ}
    {D : α} {S S' : Finset κ} (h : IsMinThresholdCover d R J D S) (hS' : S' ⊆ J)
    (hcov : IsThresholdCover d R D S') : S.card ≤ S'.card := h.2.2 S' hS' hcov

/-- Any minimum threshold cover of a nonempty client set `R` is nonempty. -/
theorem IsMinThresholdCover.nonempty [Preorder α] {d : ι → κ → α} {R : Finset ι} {J : Finset κ}
    {D : α} {S : Finset κ} (hR : R.Nonempty) (h : IsMinThresholdCover d R J D S) : S.Nonempty :=
  nonempty_of_isThresholdCover hR h.isThresholdCover

/-- Whenever at least one subset of `J` covers `R` within `D`, there exists a minimum-cardinality
threshold cover on `(R, J)`. -/
theorem exists_isMinThresholdCover_of_exists [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) (D : α) (h : ∃ S, S ⊆ J ∧ IsThresholdCover d R D S) :
    ∃ S, IsMinThresholdCover d R J D S := by
  classical
  let covers : Finset (Finset κ) := J.powerset.filter (fun S ↦ IsThresholdCover d R D S)
  have hne : covers.Nonempty := by
    obtain ⟨S₀, hS₀J, hcov₀⟩ := h
    exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀J, hcov₀⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image covers Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, fun S' hS'J hcov' ↦
    hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'J, hcov'⟩)⟩

/-- For nonempty `R`, there exists a `(J, p)`-feasible facility subset achieving radius `≤ D` if
and only if there exists a subset `S ⊆ J` of cardinality `≤ p` covering `R` within `D`. -/
theorem exists_isPCenterFeasibleOn_radius_le_iff [LinearOrder α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) (J : Finset κ) (p : ℕ) (D : α) :
    (∃ S, IsPCenterFeasibleOn J p S ∧ pCenterRadius d R S ≤ (D : WithTop α)) ↔
      ∃ S, S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S :=
  ⟨fun ⟨S, hS, hrad⟩ ↦ ⟨S, hS.subset, hS.card_le,
      (pCenterRadius_le_coe_iff_isThresholdCover d hR D S).mp hrad⟩,
    fun ⟨S, hSJ, hSp, hcov⟩ ↦
      ⟨S, (isPCenterFeasibleOn_iff J p S).mpr ⟨hSJ, nonempty_of_isThresholdCover hR hcov, hSp⟩,
        (pCenterRadius_le_coe_iff_isThresholdCover d hR D S).mpr hcov⟩⟩

/-- For nonempty `R`, nonempty `J`, and `1 ≤ p`, there exists an optimal `p`-center solution on
`(R, J)` with radius `≤ D` if and only if there exists `S ⊆ J` with `S.card ≤ p` and
`IsThresholdCover d R D S`. -/
theorem exists_isPCenterOptimalOn_radius_le_iff [LinearOrder α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) {p : ℕ} (hp : 1 ≤ p)
    (D : α) :
    (∃ S, IsPCenterOptimalOn d R J p S ∧ pCenterRadius d R S ≤ (D : WithTop α)) ↔
      ∃ S, S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S := by
  refine ⟨fun ⟨S, hopt, hrad⟩ ↦
      (exists_isPCenterFeasibleOn_radius_le_iff d hR J p D).mp ⟨S, hopt.feasible, hrad⟩,
    fun hex ↦ ?_⟩
  obtain ⟨S, hS_feas, hrad⟩ := (exists_isPCenterFeasibleOn_radius_le_iff d hR J p D).mpr hex
  obtain ⟨S_opt, hopt⟩ := exists_isPCenterOptimalOn d R hJ hp
  exact ⟨S_opt, hopt, le_trans (hopt.radius_le hS_feas) hrad⟩

/-- For any optimal `p`-center solution `S` on `(R, J)` with `R.Nonempty`, `pCenterRadius d R S ≤ D`
if and only if there exists a subset `S' ⊆ J` of cardinality `≤ p` covering `R` within `D`. -/
theorem IsPCenterOptimalOn.radius_le_coe_iff [LinearOrder α] {d : ι → κ → α}
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} {p : ℕ} {S : Finset κ}
    (hopt : IsPCenterOptimalOn d R J p S) (D : α) :
    pCenterRadius d R S ≤ (D : WithTop α) ↔
      ∃ S', S' ⊆ J ∧ S'.card ≤ p ∧ IsThresholdCover d R D S' := by
  rw [← exists_isPCenterFeasibleOn_radius_le_iff d hR J p D]
  exact ⟨fun hrad ↦ ⟨S, hopt.feasible, hrad⟩,
    fun ⟨S', hS', hrad'⟩ ↦ le_trans (hopt.radius_le hS') hrad'⟩

end ThresholdCover

/-! ### 2. Sorted pairwise distance spectrum and exact binary search -/

section BinarySearch

variable {ι κ α : Type*}

/-- Strictly increasing order embedding `Fin (distSet d R J).card ↪o α` enumerating the distinct
pairwise distances between `R` and `J`. -/
def sortedDists [LinearOrder α] [DecidableEq α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) : Fin (distSet d R J).card ↪o α :=
  (distSet d R J).orderEmbOfFin rfl

/-- Definitional expansion of `PaperLib.PCenter.sortedDists`. -/
theorem sortedDists_def [LinearOrder α] [DecidableEq α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) : sortedDists d R J = (distSet d R J).orderEmbOfFin rfl := by rfl

/-- The sorted distance enumeration `sortedDists d R J` is strictly monotone. -/
theorem sortedDists_strictMono [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    (R : Finset ι) (J : Finset κ) : StrictMono (sortedDists d R J) :=
  (sortedDists d R J).strictMono

/-- Order comparison on `sortedDists d R J` reduces to index comparison. -/
theorem sortedDists_le_iff [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    (R : Finset ι) (J : Finset κ) (k₁ k₂ : Fin (distSet d R J).card) :
    sortedDists d R J k₁ ≤ sortedDists d R J k₂ ↔ k₁ ≤ k₂ := (sortedDists d R J).le_iff_le

/-- Strict order comparison on `sortedDists d R J` reduces to strict index comparison. -/
theorem sortedDists_lt_iff [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    (R : Finset ι) (J : Finset κ) (k₁ k₂ : Fin (distSet d R J).card) :
    sortedDists d R J k₁ < sortedDists d R J k₂ ↔ k₁ < k₂ := (sortedDists d R J).lt_iff_lt

/-- Every entry of `sortedDists d R J` belongs to `distSet d R J`. -/
theorem sortedDists_mem_distSet [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    (R : Finset ι) (J : Finset κ) (k : Fin (distSet d R J).card) :
    sortedDists d R J k ∈ distSet d R J := Finset.orderEmbOfFin_mem (distSet d R J) rfl k

/-- The range of `sortedDists d R J` coincides with `distSet d R J`. -/
theorem mem_range_sortedDists_iff [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    (R : Finset ι) (J : Finset κ) (v : α) :
    v ∈ Set.range (sortedDists d R J) ↔ v ∈ distSet d R J := by
  rw [sortedDists_def, Finset.range_orderEmbOfFin, Finset.mem_coe]

/-- A value `v` is attained by `sortedDists d R J` if and only if `v ∈ distSet d R J`. -/
theorem exists_sortedDists_eq_iff [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    (R : Finset ι) (J : Finset κ) (v : α) :
    (∃ k : Fin (distSet d R J).card, sortedDists d R J k = v) ↔ v ∈ distSet d R J :=
  mem_range_sortedDists_iff d R J v

/-- For nonempty `R` and `S ⊆ J`, `pCenterVal d R S hR hS` equals `sortedDists d R J k` for some
index `k`. -/
theorem exists_sortedDists_eq_pCenterVal [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} {J S : Finset κ} (hR : R.Nonempty) (hS : S.Nonempty) (hSJ : S ⊆ J) :
    ∃ k : Fin (distSet d R J).card, sortedDists d R J k = pCenterVal d R S hR hS :=
  (exists_sortedDists_eq_iff d R J _).mpr (pCenterVal_mem_distSet d hR hS hSJ)

/-- When `R` and `J` are nonempty, `distSet d R J` has positive cardinality. -/
theorem card_distSet_pos [DecidableEq α] (d : ι → κ → α) {R : Finset ι} (hR : R.Nonempty)
    {J : Finset κ} (hJ : J.Nonempty) : 0 < (distSet d R J).card := by
  obtain ⟨i, hi⟩ := hR; obtain ⟨j, hj⟩ := hJ
  exact Finset.card_pos.mpr ⟨d i j, (mem_distSet_iff d R J _).mpr ⟨i, hi, j, hj, rfl⟩⟩

/-- Any singleton site `{j}` with `j ∈ J` covers `R` within the maximum distance in
`sortedDists d R J`. -/
theorem isThresholdCover_sortedDists_last [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) {j : κ} (hj : j ∈ J) :
    IsThresholdCover d R
      (sortedDists d R J ⟨(distSet d R J).card - 1,
        Nat.sub_lt (card_distSet_pos d hR hJ) Nat.zero_lt_one⟩) {j} := by
  intro i hi
  refine ⟨j, Finset.mem_singleton_self j, ?_⟩
  rw [sortedDists_def, Finset.orderEmbOfFin_last rfl (card_distSet_pos d hR hJ)]
  exact Finset.le_max' (distSet d R J) (d i j)
    ((mem_distSet_iff d R J (d i j)).mpr ⟨i, hi, j, hj, rfl⟩)

/-- Natural-number-indexed distance lookup into `sortedDists d R J`, clamped at the maximum
distance for indices `k ≥ (distSet d R J).card`. -/
def sortedDistAt [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) (k : ℕ) : α :=
  if hk : k < (distSet d R J).card then sortedDists d R J ⟨k, hk⟩
  else sortedDists d R J ⟨(distSet d R J).card - 1,
    Nat.sub_lt (card_distSet_pos d hR hJ) Nat.zero_lt_one⟩

/-- Definitional expansion of `PaperLib.PCenter.sortedDistAt`. -/
theorem sortedDistAt_def [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) (k : ℕ) :
    sortedDistAt d hR hJ k =
      if hk : k < (distSet d R J).card then sortedDists d R J ⟨k, hk⟩
      else sortedDists d R J ⟨(distSet d R J).card - 1,
        Nat.sub_lt (card_distSet_pos d hR hJ) Nat.zero_lt_one⟩ := by rfl

/-- Evaluation of `sortedDistAt` on in-bounds indices `k < (distSet d R J).card`. -/
@[simp]
theorem sortedDistAt_of_lt [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    {k : ℕ} (hk : k < (distSet d R J).card) :
    sortedDistAt d hR hJ k = sortedDists d R J ⟨k, hk⟩ := by
  rw [sortedDistAt_def, dite_eq_left hk]

private lemma sortedDistAt_mono_on [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ (distSet d R J).card - 1) :
    sortedDistAt d hR hJ k₁ ≤ sortedDistAt d hR hJ k₂ := by
  have hK : 0 < (distSet d R J).card := card_distSet_pos d hR hJ
  have hk₂_lt : k₂ < (distSet d R J).card := by omega
  have hk₁_lt : k₁ < (distSet d R J).card := lt_of_le_of_lt hk₁₂ hk₂_lt
  rw [sortedDistAt_of_lt d hR hJ hk₁_lt, sortedDistAt_of_lt d hR hJ hk₂_lt, sortedDists_le_iff]
  exact hk₁₂

/-- Binary search loop bisecting `mid = (lb + ub) / 2` over a threshold sequence `dist : ℕ → α`
while `lb < ub`, returning `(lb_final, sol)`. -/
def binSearchLoop (dist : ℕ → α) (solveCover : α → Option (Finset κ))
    (lb ub : ℕ) (cur : Finset κ) : ℕ × Finset κ :=
  if lb < ub then
    match solveCover (dist ((lb + ub) / 2)) with
    | some S => binSearchLoop dist solveCover lb ((lb + ub) / 2) S
    | none => binSearchLoop dist solveCover ((lb + ub) / 2 + 1) ub cur
  else
    (lb, cur)
termination_by ub - lb
decreasing_by all_goals omega

/-- Number of `solveCover` evaluations executed by `binSearchLoop` on bracket `[lb, ub]`. -/
def binSearchSteps (dist : ℕ → α) (solveCover : α → Option (Finset κ))
    (lb ub : ℕ) : ℕ :=
  if lb < ub then
    match solveCover (dist ((lb + ub) / 2)) with
    | some _ => binSearchSteps dist solveCover lb ((lb + ub) / 2) + 1
    | none => binSearchSteps dist solveCover ((lb + ub) / 2 + 1) ub + 1
  else
    0
termination_by ub - lb
decreasing_by all_goals omega

/-- Exact logarithmic iteration bound: `binSearchSteps` performs at most `Nat.clog 2 (ub - lb + 1)`
threshold evaluations. -/
theorem binSearchLoop_steps_le (dist : ℕ → α) (solveCover : α → Option (Finset κ))
    (lb ub : ℕ) :
    binSearchSteps dist solveCover lb ub ≤ Nat.clog 2 (ub - lb + 1) := by
  conv_lhs => rw [binSearchSteps]
  split_ifs with h
  · have hW : 2 ≤ ub - lb + 1 := by omega
    rw [Nat.clog_of_two_le Nat.one_lt_two hW]
    have h1 : (lb + ub) / 2 - lb + 1 ≤ (ub - lb + 1 + 2 - 1) / 2 := by omega
    have h2 : ub - ((lb + ub) / 2 + 1) + 1 ≤ (ub - lb + 1 + 2 - 1) / 2 := by omega
    cases solveCover (dist ((lb + ub) / 2)) with
    | some S =>
      exact Nat.add_le_add_right
        ((binSearchLoop_steps_le dist solveCover lb ((lb + ub) / 2)).trans
          (Nat.clog_mono_right 2 h1)) 1
    | none =>
      exact Nat.add_le_add_right
        ((binSearchLoop_steps_le dist solveCover ((lb + ub) / 2 + 1) ub).trans
          (Nat.clog_mono_right 2 h2)) 1
  · exact Nat.zero_le _
termination_by ub - lb
decreasing_by
  · omega
  · omega

/-- Invariant characterization of `binSearchLoop` for any threshold-monotone feasibility predicate
`P : α → Finset κ → Prop` and sound/complete oracle `solveCover`. -/
theorem binSearchLoop_spec [Preorder α] {dist : ℕ → α}
    {solveCover : α → Option (Finset κ)} {P : α → Finset κ → Prop}
    (hP_mono : ∀ D₁ D₂ S, D₁ ≤ D₂ → P D₁ S → P D₂ S)
    (hsound : ∀ D S, solveCover D = some S → P D S)
    (hcomplete : ∀ D, solveCover D = none → ∀ S, ¬ P D S)
    {lb ub : ℕ} {cur : Finset κ} (hlb_ub : lb ≤ ub)
    (hmono : ∀ k₁ k₂, lb ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ ub → dist k₁ ≤ dist k₂)
    (hcur : P (dist ub) cur) :
    let res := binSearchLoop dist solveCover lb ub cur
    lb ≤ res.1 ∧ res.1 ≤ ub ∧ P (dist res.1) res.2 ∧
      ∀ k, lb ≤ k → k < res.1 → ∀ S, ¬ P (dist k) S := by
  dsimp only
  rw [binSearchLoop]
  split_ifs with hlt
  · have hmid_lb : lb ≤ (lb + ub) / 2 := by omega
    have hmid_ub : (lb + ub) / 2 < ub := by omega
    cases hcov : solveCover (dist ((lb + ub) / 2)) with
    | some S =>
      have ih := binSearchLoop_spec hP_mono hsound hcomplete hmid_lb
        (fun k₁ k₂ hk₁ hk₁₂ hk₂ ↦ hmono k₁ k₂ hk₁ hk₁₂ (hk₂.trans hmid_ub.le))
        (hsound (dist ((lb + ub) / 2)) S hcov)
      exact ⟨ih.1, ih.2.1.trans hmid_ub.le, ih.2.2.1, ih.2.2.2⟩
    | none =>
      have ih := binSearchLoop_spec hP_mono hsound hcomplete (Nat.succ_le_of_lt hmid_ub)
        (fun k₁ k₂ hk₁ hk₁₂ hk₂ ↦
          hmono k₁ k₂ (le_trans hmid_lb (le_trans (Nat.le_succ _) hk₁)) hk₁₂ hk₂)
        hcur
      refine ⟨le_trans hmid_lb (le_trans (Nat.le_succ _) ih.1), ih.2.1, ih.2.2.1, ?_⟩
      intro k hk_lb hk_lt S' hPk
      by_cases hk_mid : (lb + ub) / 2 + 1 ≤ k
      · exact ih.2.2.2 k hk_mid hk_lt S' hPk
      · have hk_le : k ≤ (lb + ub) / 2 := by omega
        exact hcomplete (dist ((lb + ub) / 2)) hcov S'
          (hP_mono (dist k) (dist ((lb + ub) / 2)) S'
            (hmono k ((lb + ub) / 2) hk_lb hk_le hmid_ub.le) hPk)
  · have h_eq : lb = ub := by omega
    subst h_eq
    exact ⟨le_rfl, le_rfl, hcur, fun k hk_lb hk_lt ↦ absurd hk_lt (not_lt_of_ge hk_lb)⟩
termination_by ub - lb
decreasing_by
  · omega
  · omega

private theorem isPCenterOptimalOn_of_bracket_cert [LinearOrder α] [DecidableEq α]
    (d : ι → κ → α) {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} {p : ℕ}
    {idx : ℕ} (hidx : idx < (distSet d R J).card) {S : Finset κ}
    (hSJ : S ⊆ J) (hSp : S.card ≤ p)
    (hcov : IsThresholdCover d R (sortedDists d R J ⟨idx, hidx⟩) S)
    (hmin : ∀ k, (hk : k < idx) → ∀ S', S' ⊆ J → S'.card ≤ p →
      ¬ IsThresholdCover d R (sortedDists d R J ⟨k, hk.trans hidx⟩) S') :
    IsPCenterOptimalOn d R J p S := by
  have hS_ne : S.Nonempty := nonempty_of_isThresholdCover hR hcov
  rw [isPCenterOptimalOn_iff]
  refine ⟨(isPCenterFeasibleOn_iff J p S).mpr ⟨hSJ, hS_ne, hSp⟩, fun S' hS' ↦ ?_⟩
  obtain ⟨k', hk'_eq⟩ := exists_sortedDists_eq_pCenterVal d hR hS'.nonempty hS'.subset
  have hcov' : IsThresholdCover d R (sortedDists d R J k') S' := by
    rw [hk'_eq, ← pCenterVal_le_iff_isThresholdCover d hR hS'.nonempty]
  have hidx_le : idx ≤ k'.1 := by
    by_contra hlt
    exact hmin k'.1 (Nat.lt_of_not_ge hlt) S' hS'.subset hS'.card_le hcov'
  have hval_le : pCenterVal d R S hR hS_ne ≤ pCenterVal d R S' hR hS'.nonempty := by
    calc
      pCenterVal d R S hR hS_ne ≤ sortedDists d R J ⟨idx, hidx⟩ :=
        (pCenterVal_le_iff_isThresholdCover d hR hS_ne _).mpr hcov
      _ ≤ sortedDists d R J k' := (sortedDists_le_iff d R J _ _).mpr hidx_le
      _ = pCenterVal d R S' hR hS'.nonempty := hk'_eq
  rw [pCenterRadius_eq_coe_pCenterVal d hR hS_ne,
    pCenterRadius_eq_coe_pCenterVal d hR hS'.nonempty, WithTop.coe_le_coe]
  exact hval_le

private lemma singleton_choose_valid_last [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) {p : ℕ} (hp : 1 ≤ p) :
    ({hJ.choose} : Finset κ) ⊆ J ∧ ({hJ.choose} : Finset κ).card ≤ p ∧
      IsThresholdCover d R (sortedDistAt d hR hJ ((distSet d R J).card - 1))
        ({hJ.choose} : Finset κ) := by
  refine ⟨Finset.singleton_subset_iff.mpr hJ.choose_spec, by simpa using hp, ?_⟩
  rw [sortedDistAt_of_lt d hR hJ (Nat.sub_lt (card_distSet_pos d hR hJ) Nat.zero_lt_one)]
  exact isThresholdCover_sortedDists_last d hR hJ hJ.choose_spec

/-- Exact binary search solver for the restricted `p`-center problem on `(R, J)` over
`sortedDists d R J`, returning `(k_opt, S_opt)`. -/
noncomputable def binSearchPCenter [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveCover : α → Option (Finset κ)) : ℕ × Finset κ :=
  binSearchLoop (sortedDistAt d hR hJ) solveCover 0 ((distSet d R J).card - 1)
    ({hJ.choose} : Finset κ)

/-- Exact global optimality of `binSearchPCenter` on `(R, J)` whenever `solveCover` soundly and
completely decides threshold covers of cardinality `≤ p`. -/
theorem isPCenterOptimalOn_binSearchPCenter [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) {p : ℕ} (hp : 1 ≤ p)
    {solveCover : α → Option (Finset κ)}
    (hsound : ∀ D S, solveCover D = some S → S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S)
    (hcomplete : ∀ D, solveCover D = none → ∀ S, S ⊆ J → S.card ≤ p →
      ¬ IsThresholdCover d R D S) :
    IsPCenterOptimalOn d R J p (binSearchPCenter d hR hJ solveCover).2 := by
  have hK : 0 < (distSet d R J).card := card_distSet_pos d hR hJ
  have hlast_lt : (distSet d R J).card - 1 < (distSet d R J).card := Nat.sub_lt hK Nat.zero_lt_one
  have hspec := binSearchLoop_spec
    (dist := sortedDistAt d hR hJ)
    (P := fun D S ↦ S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S)
    (fun D₁ D₂ S hD ⟨hSJ, hSp, hcov⟩ ↦ ⟨hSJ, hSp, isThresholdCover_mono_threshold hD hcov⟩)
    hsound
    (fun D hnone S ⟨hSJ, hSp, hcov⟩ ↦ hcomplete D hnone S hSJ hSp hcov)
    (Nat.zero_le _)
    (fun k₁ k₂ _ hk₁₂ hk₂ ↦ sortedDistAt_mono_on d hR hJ hk₁₂ hk₂)
    (singleton_choose_valid_last d hR hJ hp)
  obtain ⟨-, hres_ub, ⟨hSJ, hSp, hcov⟩, hmin⟩ := hspec
  have hres_lt : (binSearchLoop (sortedDistAt d hR hJ) solveCover 0
      ((distSet d R J).card - 1) ({hJ.choose} : Finset κ)).1 < (distSet d R J).card :=
    lt_of_le_of_lt hres_ub hlast_lt
  rw [binSearchPCenter]
  rw [sortedDistAt_of_lt d hR hJ hres_lt] at hcov
  refine isPCenterOptimalOn_of_bracket_cert d hR hres_lt hSJ hSp hcov ?_
  intro k hk S' hS'J hS'p hcov'
  have hk_lt : k < (distSet d R J).card := hk.trans hres_lt
  refine hmin k (Nat.zero_le k) hk S' ⟨hS'J, hS'p, ?_⟩
  rwa [sortedDistAt_of_lt d hR hJ hk_lt]

/-- Lower-bound-first binary search solver for the restricted `p`-center problem on `(R, J)`:
tests the lower-bound index `lb` first before bisecting `[lb + 1, K - 1]`. -/
noncomputable def binSearchEarlyPCenter [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveCover : α → Option (Finset κ)) (lb : ℕ) : ℕ × Finset κ :=
  match solveCover (sortedDistAt d hR hJ lb) with
  | some S => (lb, S)
  | none =>
    if lb < (distSet d R J).card - 1 then
      binSearchLoop (sortedDistAt d hR hJ) solveCover (lb + 1) ((distSet d R J).card - 1)
        ({hJ.choose} : Finset κ)
    else
      (lb, ({hJ.choose} : Finset κ))

/-- Number of `solveCover` evaluations executed by `binSearchEarlyPCenter` starting at `lb`. -/
noncomputable def binSearchEarlyPCenterSteps [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveCover : α → Option (Finset κ)) (lb : ℕ) : ℕ :=
  match solveCover (sortedDistAt d hR hJ lb) with
  | some _ => 1
  | none =>
    if lb < (distSet d R J).card - 1 then
      1 + binSearchSteps (sortedDistAt d hR hJ) solveCover (lb + 1) ((distSet d R J).card - 1)
    else
      1

/-- When `solveCover` succeeds on the initial probe `lb`, `binSearchEarlyPCenter` terminates
immediately and returns `(lb, S)`. -/
theorem binSearchEarlyPCenter_eq_of_some [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    {solveCover : α → Option (Finset κ)} {lb : ℕ} {S : Finset κ}
    (hprobe : solveCover (sortedDistAt d hR hJ lb) = some S) :
    binSearchEarlyPCenter d hR hJ solveCover lb = (lb, S) := by
  simp [binSearchEarlyPCenter, hprobe]

/-- When `solveCover` succeeds on the initial probe `lb`, `binSearchEarlyPCenterSteps` equals `1`.
-/
theorem binSearchEarlyPCenterSteps_eq_one_of_some [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    {solveCover : α → Option (Finset κ)} {lb : ℕ} {S : Finset κ}
    (hprobe : solveCover (sortedDistAt d hR hJ lb) = some S) :
    binSearchEarlyPCenterSteps d hR hJ solveCover lb = 1 := by
  simp [binSearchEarlyPCenterSteps, hprobe]

/-- Iteration bound for `binSearchEarlyPCenter`: at most
`1 + Nat.clog 2 ((distSet d R J).card - 1 - lb)` evaluations. -/
theorem binSearchEarlyPCenter_steps_le [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveCover : α → Option (Finset κ)) (lb : ℕ) :
    binSearchEarlyPCenterSteps d hR hJ solveCover lb ≤
      1 + Nat.clog 2 ((distSet d R J).card - 1 - lb) := by
  rw [binSearchEarlyPCenterSteps]
  cases solveCover (sortedDistAt d hR hJ lb) with
  | some _ => exact Nat.le_add_right 1 _
  | none =>
    split_ifs with hlt
    · have hwidth : (distSet d R J).card - 1 - (lb + 1) + 1 = (distSet d R J).card - 1 - lb := by
        omega
      exact Nat.add_le_add_left
        ((binSearchLoop_steps_le (sortedDistAt d hR hJ) solveCover (lb + 1)
          ((distSet d R J).card - 1)).trans_eq (by rw [hwidth])) 1
    · exact Nat.le_add_right 1 _

/-- Exact global optimality of `binSearchEarlyPCenter` on `(R, J)` whenever `lb` is a valid lower
bound index and `solveCover` soundly and completely decides threshold covers of size `≤ p`. -/
theorem isPCenterOptimalOn_binSearchEarlyPCenter [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) {p : ℕ} (hp : 1 ≤ p)
    {solveCover : α → Option (Finset κ)} {lb : ℕ} (hlb : lb < (distSet d R J).card)
    (hlb_infeas : ∀ k, (hk : k < lb) → ∀ S', S' ⊆ J → S'.card ≤ p →
      ¬ IsThresholdCover d R (sortedDists d R J ⟨k, hk.trans hlb⟩) S')
    (hsound : ∀ D S, solveCover D = some S → S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S)
    (hcomplete : ∀ D, solveCover D = none → ∀ S, S ⊆ J → S.card ≤ p →
      ¬ IsThresholdCover d R D S) :
    IsPCenterOptimalOn d R J p (binSearchEarlyPCenter d hR hJ solveCover lb).2 := by
  have hK : 0 < (distSet d R J).card := card_distSet_pos d hR hJ
  have hlast_lt : (distSet d R J).card - 1 < (distSet d R J).card := Nat.sub_lt hK Nat.zero_lt_one
  rw [binSearchEarlyPCenter]
  cases hfirst : solveCover (sortedDistAt d hR hJ lb) with
  | some S =>
    obtain ⟨hSJ, hSp, hcov⟩ := hsound _ S hfirst
    rw [sortedDistAt_of_lt d hR hJ hlb] at hcov
    exact isPCenterOptimalOn_of_bracket_cert d hR hlb hSJ hSp hcov hlb_infeas
  | none =>
    have hcur := singleton_choose_valid_last d hR hJ hp
    have hlt : lb < (distSet d R J).card - 1 := by
      by_contra hge
      have h_eq : lb = (distSet d R J).card - 1 := by omega
      rw [h_eq] at hfirst
      exact hcomplete _ hfirst ({hJ.choose} : Finset κ) hcur.1 hcur.2.1 hcur.2.2
    rw [ite_eq_left hlt]
    have hspec := binSearchLoop_spec
      (P := fun D S ↦ S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S)
      (fun D₁ D₂ S hD ⟨hSJ, hSp, hcov⟩ ↦ ⟨hSJ, hSp, isThresholdCover_mono_threshold hD hcov⟩)
      hsound
      (fun D hnone S ⟨hSJ, hSp, hcov⟩ ↦ hcomplete D hnone S hSJ hSp hcov)
      (Nat.succ_le_of_lt hlt)
      (fun k₁ k₂ _ hk₁₂ hk₂ ↦ sortedDistAt_mono_on d hR hJ hk₁₂ hk₂)
      hcur
    obtain ⟨-, hres_ub, ⟨hSJ, hSp, hcov⟩, hmin⟩ := hspec
    set res := binSearchLoop (sortedDistAt d hR hJ) solveCover (lb + 1)
      ((distSet d R J).card - 1) ({hJ.choose} : Finset κ)
    have hres_lt : res.1 < (distSet d R J).card := lt_of_le_of_lt hres_ub hlast_lt
    rw [sortedDistAt_of_lt d hR hJ hres_lt] at hcov
    refine isPCenterOptimalOn_of_bracket_cert d hR hres_lt hSJ hSp hcov ?_
    intro k hk S' hS'J hS'p hcov'
    rcases lt_trichotomy k lb with hk_lt | rfl | hk_gt
    · exact hlb_infeas k hk_lt S' hS'J hS'p hcov'
    · apply hcomplete _ hfirst S' hS'J hS'p
      rwa [sortedDistAt_of_lt d hR hJ hlb]
    · have hk_lt_res : k < (distSet d R J).card := hk.trans hres_lt
      refine hmin k (Nat.succ_le_of_lt hk_gt) hk S' ⟨hS'J, hS'p, ?_⟩
      rwa [sortedDistAt_of_lt d hR hJ hk_lt_res]

end BinarySearch

/-! ### 3. Inequality-form LP relaxation and relaxed binary search -/

section SetCoverLP

open scoped Matrix

variable {ι κ α : Type*}

/-- Threshold set-cover incidence matrix `A(D) ∈ ℝ^{R × J}` with entry `1` if `d i j ≤ D` and `0`
otherwise. -/
noncomputable def setCoverLPMatrix [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) : Matrix {i // i ∈ R} {j // j ∈ J} ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun i j ↦ if d i.1 j.1 ≤ D then 1 else 0

/-- Definitional expansion of `PaperLib.PCenter.setCoverLPMatrix`. -/
theorem setCoverLPMatrix_def [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) :
    setCoverLPMatrix d R J D =
      let _ := Classical.propDecidable
      Matrix.of fun i j ↦ if d i.1 j.1 ≤ D then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `PaperLib.PCenter.setCoverLPMatrix`. -/
@[simp, grind =]
theorem setCoverLPMatrix_apply [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (i : {i // i ∈ R}) (j : {j // j ∈ J}) [Decidable (d i.1 j.1 ≤ D)] :
    setCoverLPMatrix d R J D i j = if d i.1 j.1 ≤ D then 1 else 0 := by
  simp only [setCoverLPMatrix, Matrix.of_apply]
  split_ifs <;> rfl

private lemma setCoverLPMatrix_apply_of_le [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {i : {i // i ∈ R}} {j : {j // j ∈ J}} (h : d i.1 j.1 ≤ D) :
    setCoverLPMatrix d R J D i j = 1 :=
  let _ := Classical.propDecidable; by simp [setCoverLPMatrix_apply, h]

private lemma setCoverLPMatrix_apply_of_not_le [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {i : {i // i ∈ R}} {j : {j // j ∈ J}} (h : ¬ d i.1 j.1 ≤ D) :
    setCoverLPMatrix d R J D i j = 0 :=
  let _ := Classical.propDecidable; by simp [setCoverLPMatrix_apply, h]

private lemma setCoverLPMatrix_nonneg [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (i : {i // i ∈ R}) (j : {j // j ∈ J}) : 0 ≤ setCoverLPMatrix d R J D i j :=
  let _ := Classical.propDecidable; by rw [setCoverLPMatrix_apply]; split_ifs <;> norm_num

private lemma setCoverLPMatrix_le_one [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (i : {i // i ∈ R}) (j : {j // j ∈ J}) : setCoverLPMatrix d R J D i j ≤ 1 :=
  let _ := Classical.propDecidable; by rw [setCoverLPMatrix_apply]; split_ifs <;> norm_num

/-- Primal feasibility for the threshold set-cover linear program `(LP-SC(D))` on `(R, J)`:
`1 ≤ (setCoverLPMatrix d R J D *ᵥ x) i` for all `i ∈ R` and `0 ≤ x j` for all `j ∈ J`. -/
def IsSetCoverLPFeasible [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ) (D : α)
    (x : {j // j ∈ J} → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible (setCoverLPMatrix d R J D) 1 x

/-- Definitional expansion of `PaperLib.PCenter.IsSetCoverLPFeasible`. -/
theorem isSetCoverLPFeasible_def [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (x : {j // j ∈ J} → ℝ) :
    IsSetCoverLPFeasible d R J D x =
      LinearProgramming.IsIneqPrimalFeasible (setCoverLPMatrix d R J D) 1 x := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsSetCoverLPFeasible`. -/
@[grind =]
theorem isSetCoverLPFeasible_iff [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) (D : α) (x : {j // j ∈ J} → ℝ) :
    IsSetCoverLPFeasible d R J D x ↔
      (∀ i : {i // i ∈ R}, 1 ≤ (setCoverLPMatrix d R J D *ᵥ x) i) ∧
        ∀ j : {j // j ∈ J}, 0 ≤ x j :=
  LinearProgramming.isIneqPrimalFeasible_iff

/-- A set-cover LP feasible vector satisfies `1 ≤ (A(D) *ᵥ x) i` for every client `i ∈ R`. -/
theorem IsSetCoverLPFeasible.le_mulVec [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {x : {j // j ∈ J} → ℝ} (hx : IsSetCoverLPFeasible d R J D x)
    (i : {i // i ∈ R}) : 1 ≤ (setCoverLPMatrix d R J D *ᵥ x) i :=
  LinearProgramming.IsIneqPrimalFeasible.le_mulVec hx i

/-- Every coordinate of a set-cover LP feasible vector is nonnegative. -/
theorem IsSetCoverLPFeasible.nonneg [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {x : {j // j ∈ J} → ℝ} (hx : IsSetCoverLPFeasible d R J D x)
    (j : {j // j ∈ J}) : 0 ≤ x j :=
  LinearProgramming.IsIneqPrimalFeasible.nonneg hx j

/-- Conversion from `IsSetCoverLPFeasible` to `LinearProgramming.IsIneqPrimalFeasible`. -/
theorem IsSetCoverLPFeasible.to_isIneqPrimalFeasible [Preorder α] {d : ι → κ → α}
    {R : Finset ι} {J : Finset κ} {D : α} {x : {j // j ∈ J} → ℝ}
    (hx : IsSetCoverLPFeasible d R J D x) :
    LinearProgramming.IsIneqPrimalFeasible (setCoverLPMatrix d R J D) 1 x := hx

/-- Primal optimality for the threshold set-cover linear program `(LP-SC(D))` on `(R, J)`:
`x` is LP-feasible and minimizes `1 ⬝ᵥ x` over all LP-feasible vectors. -/
def IsSetCoverLPOptimal [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ) (D : α)
    (x : {j // j ∈ J} → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalOptimal (setCoverLPMatrix d R J D) 1 1 x

/-- Definitional expansion of `PaperLib.PCenter.IsSetCoverLPOptimal`. -/
theorem isSetCoverLPOptimal_def [Preorder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (D : α) (x : {j // j ∈ J} → ℝ) :
    IsSetCoverLPOptimal d R J D x =
      LinearProgramming.IsIneqPrimalOptimal (setCoverLPMatrix d R J D) 1 1 x := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsSetCoverLPOptimal`. -/
@[grind =]
theorem isSetCoverLPOptimal_iff [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) (D : α) (x : {j // j ∈ J} → ℝ) :
    IsSetCoverLPOptimal d R J D x ↔
      IsSetCoverLPFeasible d R J D x ∧
        ∀ x', IsSetCoverLPFeasible d R J D x' → 1 ⬝ᵥ x ≤ 1 ⬝ᵥ x' :=
  LinearProgramming.isIneqPrimalOptimal_iff

/-- A set-cover LP optimal vector is LP-feasible. -/
theorem IsSetCoverLPOptimal.feasible [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {x : {j // j ∈ J} → ℝ} (hx : IsSetCoverLPOptimal d R J D x) :
    IsSetCoverLPFeasible d R J D x :=
  LinearProgramming.IsIneqPrimalOptimal.isIneqPrimalFeasible hx

/-- A set-cover LP optimal vector minimizes `1 ⬝ᵥ x` over all LP-feasible vectors. -/
theorem IsSetCoverLPOptimal.le_dotProduct [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {x : {j // j ∈ J} → ℝ} (hx : IsSetCoverLPOptimal d R J D x)
    {x' : {j // j ∈ J} → ℝ} (hx' : IsSetCoverLPFeasible d R J D x') : 1 ⬝ᵥ x ≤ 1 ⬝ᵥ x' :=
  LinearProgramming.IsIneqPrimalOptimal.le_dotProduct hx hx'

/-- Conversion from `IsSetCoverLPOptimal` to `LinearProgramming.IsIneqPrimalOptimal`. -/
theorem IsSetCoverLPOptimal.to_isIneqPrimalOptimal [Preorder α] {d : ι → κ → α}
    {R : Finset ι} {J : Finset κ} {D : α} {x : {j // j ∈ J} → ℝ}
    (hx : IsSetCoverLPOptimal d R J D x) :
    LinearProgramming.IsIneqPrimalOptimal (setCoverLPMatrix d R J D) 1 1 x := hx

/-- Set-cover LP feasibility is monotone in the threshold distance `D`. -/
theorem isSetCoverLPFeasible_mono_threshold [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D₁ D₂ : α} {x : {j // j ∈ J} → ℝ} (hD : D₁ ≤ D₂)
    (hx : IsSetCoverLPFeasible d R J D₁ x) :
    IsSetCoverLPFeasible d R J D₂ x := by
  classical
  rw [isSetCoverLPFeasible_iff]
  refine ⟨fun i ↦ le_trans (hx.le_mulVec i) ?_, hx.nonneg⟩
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hx.nonneg j)
  dsimp only
  rw [setCoverLPMatrix_apply, setCoverLPMatrix_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_trans h1 hD) h2
  · exact zero_le_one
  · exact le_rfl

/-- Any subset `S ⊆ J` covering `R` within `D` induces a binary LP-feasible vector `x` with
objective `1 ⬝ᵥ x = (S.card : ℝ)`. -/
theorem isSetCoverLPFeasible_indicator [Preorder α] (d : ι → κ → α) {R : Finset ι}
    {J S : Finset κ} {D : α} (hSJ : S ⊆ J) (hcov : IsThresholdCover d R D S) :
    ∃ x : {j // j ∈ J} → ℝ, IsSetCoverLPFeasible d R J D x ∧ 1 ⬝ᵥ x = (S.card : ℝ) := by
  classical
  let x : {j // j ∈ J} → ℝ := fun j ↦ if j.1 ∈ S then 1 else 0
  have hx_nonneg : ∀ j : {j // j ∈ J}, 0 ≤ x j := fun j ↦ by
    dsimp only [x]; split_ifs <;> norm_num
  refine ⟨x, ?_, ?_⟩
  · rw [isSetCoverLPFeasible_iff]
    refine ⟨fun i ↦ ?_, hx_nonneg⟩
    obtain ⟨j₀, hj₀S, hd₀⟩ := hcov i.1 i.2
    let j₀' : {j // j ∈ J} := ⟨j₀, hSJ hj₀S⟩
    have hterm : setCoverLPMatrix d R J D i j₀' * x j₀' = 1 := by
      rw [setCoverLPMatrix_apply_of_le hd₀]; simp [x, j₀', hj₀S]
    exact hterm.symm.trans_le (Finset.single_le_sum (fun j _ ↦ mul_nonneg
      (setCoverLPMatrix_nonneg d R J D i j) (hx_nonneg j)) (Finset.mem_univ j₀'))
  · have hsum : (1 : {j // j ∈ J} → ℝ) ⬝ᵥ x =
        ∑ j : {j // j ∈ J}, if j.1 ∈ S then (1 : ℝ) else 0 := by simp [dotProduct, x]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact Finset.card_bij (fun (j : {j // j ∈ J}) _ ↦ j.1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, hSJ hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)

/-- Coordinatewise `[0, 1]`-clamping `fun j ↦ min (x j) 1` preserves `IsSetCoverLPFeasible` and
does not increase the objective `1 ⬝ᵥ x`. -/
theorem setCoverLP_clamp_one [Preorder α] {d : ι → κ → α} {R : Finset ι} {J : Finset κ}
    {D : α} {x : {j // j ∈ J} → ℝ} (hx : IsSetCoverLPFeasible d R J D x) :
    IsSetCoverLPFeasible d R J D (fun j ↦ min (x j) 1) ∧
      1 ⬝ᵥ (fun j ↦ min (x j) 1) ≤ 1 ⬝ᵥ x := by
  classical
  let x' : {j // j ∈ J} → ℝ := fun j ↦ min (x j) 1
  have hx'_nonneg : ∀ j : {j // j ∈ J}, 0 ≤ x' j := fun j ↦ le_min (hx.nonneg j) zero_le_one
  refine ⟨?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · rw [isSetCoverLPFeasible_iff]
    refine ⟨fun i ↦ ?_, hx'_nonneg⟩
    by_cases hbig : ∃ j : {j // j ∈ J}, d i.1 j.1 ≤ D ∧ 1 ≤ x j
    · obtain ⟨j₀, hd₀, hx₀⟩ := hbig
      have hterm : setCoverLPMatrix d R J D i j₀ * x' j₀ = 1 := by
        rw [setCoverLPMatrix_apply_of_le hd₀]; simp [x', min_eq_right hx₀]
      exact hterm.symm.trans_le (Finset.single_le_sum (fun j _ ↦ mul_nonneg
        (setCoverLPMatrix_nonneg d R J D i j) (hx'_nonneg j)) (Finset.mem_univ j₀))
    · push Not at hbig
      have heq : (setCoverLPMatrix d R J D *ᵥ x') i = (setCoverLPMatrix d R J D *ᵥ x) i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only
        by_cases hd : d i.1 j.1 ≤ D
        · simp [x', min_eq_left (le_of_lt (hbig j hd))]
        · rw [setCoverLPMatrix_apply_of_not_le hd, zero_mul, zero_mul]
      rw [heq]; exact hx.le_mulVec i
  · simp only [Pi.one_apply, one_mul]; exact min_le_left _ _

/-- Unconditional strong LP duality and primal/dual attainment for `(LP-SC(D))` whenever the primal
LP is feasible. -/
theorem exists_isSetCoverLPOptimal_of_feasible [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (J : Finset κ) (D : α) (hfeas : ∃ x, IsSetCoverLPFeasible d R J D x) :
    ∃ x y, IsSetCoverLPOptimal d R J D x ∧
      LinearProgramming.IsIneqDualOptimal (setCoverLPMatrix d R J D) 1 1 y ∧
      1 ⬝ᵥ x = 1 ⬝ᵥ y := by
  have hdual : ∃ y : {i // i ∈ R} → ℝ,
      LinearProgramming.IsIneqDualFeasible (setCoverLPMatrix d R J D) 1 y := by
    refine ⟨0, ?_⟩
    rw [LinearProgramming.isIneqDualFeasible_iff]
    exact ⟨fun _ ↦ by rw [Matrix.mulVec_zero]; exact zero_le_one, fun _ ↦ le_rfl⟩
  exact LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hfeas hdual

/-- LP-based infeasibility certificate: if every LP-feasible vector `x` has `p < 1 ⬝ᵥ x`, then no
subset `S ⊆ J` with `S.card ≤ p` covers `R` within `D`. -/
theorem not_exists_isThresholdCover_of_lp_gt [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {D : α} {p : ℕ}
    (hgt : ∀ x, IsSetCoverLPFeasible d R J D x → (p : ℝ) < 1 ⬝ᵥ x) :
    ¬ ∃ S, S ⊆ J ∧ S.card ≤ p ∧ IsThresholdCover d R D S := by
  rintro ⟨S, hSJ, hSp, hcov⟩
  obtain ⟨x, hx, hobj⟩ := isSetCoverLPFeasible_indicator d hSJ hcov
  have hlt := hgt x hx
  rw [hobj] at hlt
  exact not_le_of_gt hlt (Nat.cast_le.mpr hSp)

/-- Index in `0, ..., K - 1` returned by relaxed binary search using an LP-budget oracle
`solveLP : α → Bool`. -/
noncomputable def relaxedBinSearchIdx [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveLP : α → Bool) : ℕ :=
  (binSearchLoop (sortedDistAt d hR hJ)
    (fun D ↦ if solveLP D then some (∅ : Finset κ) else none)
    0 ((distSet d R J).card - 1) (∅ : Finset κ)).1

/-- Relaxed binary search lower bound `D_lp : α` on the `p`-center radius over `sortedDists d R J`,
using an LP-budget decision oracle `solveLP : α → Bool`. -/
noncomputable def relaxedBinSearchLB [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveLP : α → Bool) : α :=
  sortedDistAt d hR hJ (relaxedBinSearchIdx d hR hJ solveLP)

/-- The threshold returned by `relaxedBinSearchLB` belongs to `distSet d R J`. -/
theorem relaxedBinSearchLB_mem_distSet [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    (solveLP : α → Bool) :
    relaxedBinSearchLB d hR hJ solveLP ∈ distSet d R J := by
  rw [relaxedBinSearchLB, sortedDistAt_def]
  split_ifs
  · exact sortedDists_mem_distSet d R J _
  · exact sortedDists_mem_distSet d R J _

/-- Lower bound property of `relaxedBinSearchLB`: whenever `solveLP` soundly and completely
decides whether `(LP-SC(D))` admits a feasible solution of cost `≤ p`, the returned threshold
`D_lp` lower-bounds `pCenterRadius d R S` for every `(J, p)`-feasible subset `S`. -/
theorem relaxedBinSearchLB_le_pCenterRadius [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty) {p : ℕ} (hp : 1 ≤ p)
    {solveLP : α → Bool}
    (hsound : ∀ D, solveLP D = true → ∃ x, IsSetCoverLPFeasible d R J D x ∧ 1 ⬝ᵥ x ≤ (p : ℝ))
    (hcomplete : ∀ D, solveLP D = false → ∀ x, IsSetCoverLPFeasible d R J D x → (p : ℝ) < 1 ⬝ᵥ x)
    (S : Finset κ) (hS : IsPCenterFeasibleOn J p S) :
    ((relaxedBinSearchLB d hR hJ solveLP : α) : WithTop α) ≤ pCenterRadius d R S := by
  have hK : 0 < (distSet d R J).card := card_distSet_pos d hR hJ
  have hlast_lt : (distSet d R J).card - 1 < (distSet d R J).card := Nat.sub_lt hK Nat.zero_lt_one
  have hcur : ∃ x, IsSetCoverLPFeasible d R J (sortedDistAt d hR hJ ((distSet d R J).card - 1)) x ∧
      1 ⬝ᵥ x ≤ (p : ℝ) := by
    have hcov_last : IsThresholdCover d R (sortedDistAt d hR hJ ((distSet d R J).card - 1))
        ({hJ.choose} : Finset κ) := by
      rw [sortedDistAt_of_lt d hR hJ hlast_lt]
      exact isThresholdCover_sortedDists_last d hR hJ hJ.choose_spec
    obtain ⟨x, hx, hobj⟩ := isSetCoverLPFeasible_indicator d
      (Finset.singleton_subset_iff.mpr hJ.choose_spec) hcov_last
    refine ⟨x, hx, ?_⟩
    rw [hobj]
    exact_mod_cast hp
  have hspec := binSearchLoop_spec
    (dist := sortedDistAt d hR hJ)
    (solveCover := fun D ↦ if solveLP D then some (∅ : Finset κ) else none)
    (P := fun D _ ↦ ∃ x, IsSetCoverLPFeasible d R J D x ∧ 1 ⬝ᵥ x ≤ (p : ℝ))
    (cur := (∅ : Finset κ))
    (fun D₁ D₂ _ hD ⟨x, hx, hle⟩ ↦ ⟨x, isSetCoverLPFeasible_mono_threshold hD hx, hle⟩)
    (fun D _ hif ↦ by split_ifs at hif with hslp; exact hsound D hslp)
    (fun D hif _ ⟨x, hx, hle⟩ ↦ by
      split_ifs at hif with hslp
      exact not_lt_of_ge hle (hcomplete D (Bool.eq_false_of_ne_true hslp) x hx))
    (Nat.zero_le _)
    (fun k₁ k₂ _ hk₁₂ hk₂ ↦ sortedDistAt_mono_on d hR hJ hk₁₂ hk₂)
    hcur
  obtain ⟨-, hidx_ub, -, hmin⟩ := hspec
  have hidx_lt : relaxedBinSearchIdx d hR hJ solveLP < (distSet d R J).card :=
    lt_of_le_of_lt hidx_ub hlast_lt
  obtain ⟨k_S, hk_S_eq⟩ := exists_sortedDists_eq_pCenterVal d hR hS.nonempty hS.subset
  have hcov_S : IsThresholdCover d R (sortedDists d R J k_S) S := by
    rw [hk_S_eq, ← pCenterVal_le_iff_isThresholdCover d hR hS.nonempty]
  have hidx_le : relaxedBinSearchIdx d hR hJ solveLP ≤ k_S.1 := by
    by_contra hlt
    have hk_lt : k_S.1 < relaxedBinSearchIdx d hR hJ solveLP := Nat.lt_of_not_ge hlt
    have hgt : ∀ x, IsSetCoverLPFeasible d R J (sortedDistAt d hR hJ k_S.1) x →
        (p : ℝ) < 1 ⬝ᵥ x := by
      intro x hx
      by_contra hle
      exact hmin k_S.1 (Nat.zero_le _) hk_lt (∅ : Finset κ) ⟨x, hx, not_lt.mp hle⟩
    rw [sortedDistAt_of_lt d hR hJ k_S.2] at hgt
    exact not_exists_isThresholdCover_of_lp_gt hgt ⟨S, hS.subset, hS.card_le, hcov_S⟩
  have hval_le : relaxedBinSearchLB d hR hJ solveLP ≤ pCenterVal d R S hR hS.nonempty := by
    rw [relaxedBinSearchLB, sortedDistAt_of_lt d hR hJ hidx_lt, ← hk_S_eq, sortedDists_le_iff]
    exact hidx_le
  rw [pCenterRadius_eq_coe_pCenterVal d hR hS.nonempty, WithTop.coe_le_coe]
  exact hval_le

end SetCoverLP

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix

/-- On `witnessDist2`, `{0}` is a threshold cover of `Finset.univ` within distance `2`. -/
theorem isThresholdCover_witnessDist2_singleton_zero_two :
    IsThresholdCover witnessDist2 Finset.univ 2 ({0} : Finset (Fin 2)) := by
  intro i _
  fin_cases i <;> exact ⟨0, Finset.mem_singleton_self 0, by simp [witnessDist2_apply]⟩

/-- Verification of `pCenterVal_le_iff_isThresholdCover` on `witnessDist2`: `pCenterVal ≤ 2`. -/
theorem pCenterVal_witnessDist2_le_two_via_cover :
    pCenterVal witnessDist2 Finset.univ ({0} : Finset (Fin 2))
      Finset.univ_nonempty (Finset.singleton_nonempty 0) ≤ 2 :=
  (pCenterVal_le_iff_isThresholdCover witnessDist2 Finset.univ_nonempty
    (Finset.singleton_nonempty 0) 2).mpr isThresholdCover_witnessDist2_singleton_zero_two

/-- On `witnessDist2`, `{0}` is not a threshold cover within distance `1`. -/
theorem not_isThresholdCover_witnessDist2_singleton_zero_one :
    ¬ IsThresholdCover witnessDist2 Finset.univ 1 ({0} : Finset (Fin 2)) := by
  intro hcov
  obtain ⟨j, hj, hd⟩ := hcov 1 (Finset.mem_univ (1 : Fin 2))
  rw [Finset.mem_singleton.mp hj] at hd
  simp [witnessDist2_apply] at hd

/-- Exact `1`-center threshold cover oracle for `witnessDist2`: returns `some {0}` iff `2 ≤ D`. -/
def witnessSolveCover2 (D : ℕ) : Option (Finset (Fin 2)) :=
  if 2 ≤ D then some ({0} : Finset (Fin 2)) else none

private lemma witnessSolveCover2_sound (D : ℕ) (S : Finset (Fin 2))
    (h : witnessSolveCover2 D = some S) :
    S ⊆ Finset.univ ∧ S.card ≤ 1 ∧ IsThresholdCover witnessDist2 Finset.univ D S := by
  rw [witnessSolveCover2] at h; split_ifs at h with hD; cases h
  exact ⟨Finset.subset_univ _, by simp,
    isThresholdCover_mono_threshold hD isThresholdCover_witnessDist2_singleton_zero_two⟩

private lemma witnessSolveCover2_complete (D : ℕ) (h : witnessSolveCover2 D = none)
    (S : Finset (Fin 2)) (_hSJ : S ⊆ Finset.univ) (hSp : S.card ≤ 1) :
    ¬ IsThresholdCover witnessDist2 Finset.univ D S := by
  rw [witnessSolveCover2] at h; split_ifs at h with hD; intro hcov
  obtain ⟨j, hj⟩ := nonempty_of_isThresholdCover Finset.univ_nonempty hcov
  have hS : S = {j} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hj) (by simpa using hSp)).symm
  subst hS
  fin_cases j
  · obtain ⟨j', hj', hd⟩ := hcov 1 (Finset.mem_univ (1 : Fin 2))
    rw [Finset.mem_singleton.mp hj'] at hd; simp [witnessDist2_apply] at hd; omega
  · obtain ⟨j', hj', hd⟩ := hcov 0 (Finset.mem_univ (0 : Fin 2))
    rw [Finset.mem_singleton.mp hj'] at hd; simp [witnessDist2_apply] at hd; omega

/-- Concrete evaluation of `binSearchPCenter` on `witnessDist2`: returns `(1, {0})`. -/
theorem binSearchPCenter_witnessDist2_eq :
    binSearchPCenter witnessDist2 Finset.univ_nonempty Finset.univ_nonempty
      witnessSolveCover2 = (1, ({0} : Finset (Fin 2))) := by
  have hdist : distSet witnessDist2 Finset.univ Finset.univ = ({1, 2, 3} : Finset ℕ) := by
    ext v
    rw [mem_distSet_iff]
    constructor
    · rintro ⟨i, -, j, -, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [witnessDist2_apply]
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _, by simp [witnessDist2_apply]⟩
      · exact ⟨1, Finset.mem_univ _, 0, Finset.mem_univ _, by simp [witnessDist2_apply]⟩
      · exact ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by simp [witnessDist2_apply]⟩
  have hcard : (distSet witnessDist2 Finset.univ Finset.univ).card = 3 := by
    rw [hdist]; decide
  have hmem : ∀ k : Fin (distSet witnessDist2 Finset.univ Finset.univ).card,
      sortedDists witnessDist2 Finset.univ Finset.univ k ∈ ({1, 2, 3} : Finset ℕ) := by
    intro k
    rw [← hdist]
    exact sortedDists_mem_distSet witnessDist2 Finset.univ Finset.univ k
  have h0 : 0 < (distSet witnessDist2 Finset.univ Finset.univ).card := by omega
  have h1 : 1 < (distSet witnessDist2 Finset.univ Finset.univ).card := by omega
  have h2 : 2 < (distSet witnessDist2 Finset.univ Finset.univ).card := by omega
  have hlt01 := sortedDists_strictMono witnessDist2 Finset.univ Finset.univ
    (show (⟨0, h0⟩ : Fin _) < ⟨1, h1⟩ by simp)
  have hlt12 := sortedDists_strictMono witnessDist2 Finset.univ Finset.univ
    (show (⟨1, h1⟩ : Fin _) < ⟨2, h2⟩ by simp)
  have hm0 := hmem ⟨0, h0⟩; have hm1 := hmem ⟨1, h1⟩; have hm2 := hmem ⟨2, h2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hd0 : sortedDistAt witnessDist2 Finset.univ_nonempty Finset.univ_nonempty 0 = 1 := by
    rw [sortedDistAt_of_lt _ _ _ h0]; omega
  have hd1 : sortedDistAt witnessDist2 Finset.univ_nonempty Finset.univ_nonempty 1 = 2 := by
    rw [sortedDistAt_of_lt _ _ _ h1]; omega
  rw [binSearchPCenter, hcard]
  conv_lhs => rw [binSearchLoop]
  simp only [Nat.reduceSub, Nat.zero_lt_succ, ↓reduceIte, Nat.reduceAdd, Nat.reduceDiv, hd1,
    witnessSolveCover2, le_refl]
  conv_lhs => rw [binSearchLoop]
  simp only [Nat.zero_lt_one, ↓reduceIte, Nat.reduceAdd, Nat.reduceDiv, hd0, witnessSolveCover2,
    Nat.not_ofNat_le_one]
  conv_lhs => rw [binSearchLoop]; simp

/-- Verification of `isPCenterOptimalOn_binSearchPCenter` on `witnessDist2` for `p = 1`. -/
theorem isPCenterOptimalOn_binSearchPCenter_witnessDist2 :
    IsPCenterOptimalOn witnessDist2 Finset.univ Finset.univ 1
      (binSearchPCenter witnessDist2 Finset.univ_nonempty Finset.univ_nonempty
        witnessSolveCover2).2 :=
  isPCenterOptimalOn_binSearchPCenter witnessDist2 Finset.univ_nonempty Finset.univ_nonempty
    le_rfl witnessSolveCover2_sound witnessSolveCover2_complete

/-- Real-valued version of `witnessDist2` for LP relaxation witnesses on `Fin 2`. -/
def witnessDist2Real (i j : Fin 2) : ℝ :=
  (witnessDist2 i j : ℝ)

private lemma witnessDist2Real_le_one_iff (i j : Fin 2) : witnessDist2Real i j ≤ 1 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [witnessDist2Real, witnessDist2_apply]

/-- Positive `Fin 2` witness for `IsSetCoverLPFeasible` and `IsSetCoverLPOptimal` on
`witnessDist2Real` at threshold `D = 2`. -/
theorem isSetCoverLPOptimal_witnessDist2Real_two :
    IsSetCoverLPOptimal witnessDist2Real Finset.univ Finset.univ 2
      (fun j : {j : Fin 2 // j ∈ Finset.univ} ↦ if j.1 = 0 then 1 else 0) := by
  let x : {j : Fin 2 // j ∈ Finset.univ} → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  let y : {i : Fin 2 // i ∈ Finset.univ} → ℝ := fun i ↦ if i.1 = 1 then 1 else 0
  have hx_nonneg : ∀ j, 0 ≤ x j := fun j ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hx : IsSetCoverLPFeasible witnessDist2Real Finset.univ Finset.univ 2 x := by
    rw [isSetCoverLPFeasible_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, hx_nonneg⟩
    let j₀ : {j : Fin 2 // j ∈ Finset.univ} := ⟨0, Finset.mem_univ (0 : Fin 2)⟩
    have h0 : witnessDist2Real i 0 ≤ 2 := by
      fin_cases i <;> simp [witnessDist2Real, witnessDist2_apply]
    have hterm : setCoverLPMatrix witnessDist2Real Finset.univ Finset.univ 2 ⟨i, hi⟩ j₀ * x j₀ =
        1 := by rw [setCoverLPMatrix_apply_of_le h0]; simp [x, j₀]
    exact hterm.symm.trans_le (Finset.single_le_sum (fun j _ ↦ mul_nonneg
      (setCoverLPMatrix_nonneg witnessDist2Real Finset.univ Finset.univ 2 ⟨i, hi⟩ j)
      (hx_nonneg j)) (Finset.mem_univ j₀))
  have hy : LinearProgramming.IsIneqDualFeasible
      (setCoverLPMatrix witnessDist2Real Finset.univ Finset.univ 2) 1 y := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun i ↦ by dsimp only [y]; split_ifs <;> norm_num⟩
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm]
    simpa [y, Matrix.transpose_apply] using setCoverLPMatrix_le_one witnessDist2Real
      Finset.univ Finset.univ 2 ⟨1, Finset.mem_univ (1 : Fin 2)⟩ ⟨j, hj⟩
  have hobj : (1 : {j : Fin 2 // j ∈ Finset.univ} → ℝ) ⬝ᵥ x =
      (1 : {i : Fin 2 // i ∈ Finset.univ} → ℝ) ⬝ᵥ y := by
    simp only [dotProduct]
    rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm,
      ← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm]
    simp [x, y]
  rw [isSetCoverLPOptimal_iff]
  exact ⟨hx, fun x' hx' ↦ hobj.trans_le
    (LinearProgramming.ineq_weak_duality hx'.to_isIneqPrimalFeasible hy)⟩

/-- Negative `Fin 2` witness for `IsSetCoverLPFeasible`: at threshold `D = 1`, `x ≡ 1 / 2`
violates client `0`'s coverage constraint (`1 / 2 < 1`). -/
theorem not_isSetCoverLPFeasible_witnessDist2Real_one_half :
    ¬ IsSetCoverLPFeasible witnessDist2Real Finset.univ Finset.univ 1
      (fun _ : {j : Fin 2 // j ∈ Finset.univ} ↦ (1 / 2 : ℝ)) := by
  intro hx
  have h0 := hx.le_mulVec ⟨0, Finset.mem_univ (0 : Fin 2)⟩
  rw [Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm] at h0
  simp only [Fin.sum_univ_two, Equiv.subtypeUnivEquiv_symm_apply] at h0
  rw [setCoverLPMatrix_apply_of_le ((witnessDist2Real_le_one_iff 0 0).mpr rfl),
    setCoverLPMatrix_apply_of_not_le (by simp [witnessDist2Real_le_one_iff])] at h0
  norm_num at h0

/-- Sharpness witness for `not_exists_isThresholdCover_of_lp_gt`: at `D = 1` on
`witnessDist2Real`, `y ≡ 1` has dual objective `2 > 1`, certifying no `1`-site cover exists. -/
theorem not_exists_isThresholdCover_witnessDist2Real_one :
    ¬ ∃ S : Finset (Fin 2), S ⊆ Finset.univ ∧ S.card ≤ 1 ∧
      IsThresholdCover witnessDist2Real Finset.univ 1 S := by
  let y : {i : Fin 2 // i ∈ Finset.univ} → ℝ := fun _ ↦ 1
  have hy : LinearProgramming.IsIneqDualFeasible
      (setCoverLPMatrix witnessDist2Real Finset.univ Finset.univ 1) 1 y := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun _ ↦ zero_le_one⟩
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm]
    simp only [Fin.sum_univ_two, Equiv.subtypeUnivEquiv_symm_apply, Matrix.transpose_apply, y,
      mul_one, Pi.one_apply]
    fin_cases j
    · rw [setCoverLPMatrix_apply_of_le ((witnessDist2Real_le_one_iff 0 0).mpr rfl),
        setCoverLPMatrix_apply_of_not_le (by simp [witnessDist2Real_le_one_iff])]; norm_num
    · rw [setCoverLPMatrix_apply_of_not_le (by simp [witnessDist2Real_le_one_iff]),
        setCoverLPMatrix_apply_of_le ((witnessDist2Real_le_one_iff 1 1).mpr rfl)]; norm_num
  have hgt : ((1 : ℕ) : ℝ) < (1 : {i : Fin 2 // i ∈ Finset.univ} → ℝ) ⬝ᵥ y := by
    rw [dotProduct, ← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm]; simp [y]
  exact not_exists_isThresholdCover_of_lp_gt fun _ hx ↦
    lt_of_lt_of_le hgt (LinearProgramming.ineq_weak_duality hx.to_isIneqPrimalFeasible hy)

end Witnesses

end PaperLib.PCenter
