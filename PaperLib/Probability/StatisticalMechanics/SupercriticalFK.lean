module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.StatisticalMechanics.RandomCurrent
public import PaperLib.Probability.StatisticalMechanics.WeightedFK

/-!
# Supercritical Lattice Random-Cluster Surface Connectivity and Collapsed-Box Mixing

Finite-volume nearest-neighbor subgraphs of $\mathbb{Z}^d$ (`Fin d → ℤ`), edge-weighted
Fortuin–Kasteleyn ($q = 2$) surface-order box-to-box connectivity, collapsed-core vertex quotients
of $\ell_\infty$ boxes, and collapsed-box weak-weak mixing for the ferromagnetic Ising model.

## Main declarations

- `ProbabilityTheory.latticeSubgraphEdges`, `ProbabilityTheory.latticeSubgraphEnds`,
  `ProbabilityTheory.multiOpenGraph_latticeSubgraphEnds_true_adj`: finite-volume nearest-neighbor
  edge sets and endpoint maps on subsets of $\mathbb{Z}^d$.
- `ProbabilityTheory.latticeSetsConnected`, `ProbabilityTheory.latticeSetsConnected_mono`:
  open-cluster connectivity between subsets of $\mathbb{Z}^d$ and monotonicity as an upper event.
- `ProbabilityTheory.weightedFKMeasure_real_const_bool`: Dirac-mass evaluation of the weighted
  Fortuin–Kasteleyn measure at constant edge parameters $p \equiv 0$ or $p \equiv 1$.
- `ProbabilityTheory.HasLatticeFKSurfaceConnectivity`,
  `ProbabilityTheory.HasLatticeFKSurfaceConnectivity.mono`,
  `ProbabilityTheory.hasLatticeFKSurfaceConnectivity_one`,
  `ProbabilityTheory.not_hasLatticeFKSurfaceConnectivity_zero`: surface-order FK connectivity
  predicate, Holley/FKG monotonicity in $p \in [0, 1]$, unconditional truth at $p = 1$, and sharp
  refutation at $p = 0$ for $d \ge 1$.
- `ProbabilityTheory.latticeHalfCore`, `ProbabilityTheory.LatticeCollapsedVert`,
  `ProbabilityTheory.latticeCollapseVert`, `ProbabilityTheory.latticeCollapsedEnds`: collapsed-core
  quotient multigraph of the $\ell_\infty$ box $B^\infty_n(0) \subseteq \mathbb{Z}^d$.
- `ProbabilityTheory.multigraphIsingExpect_path_with_loops`: exact endpoint spin correlation
  $\tanh(\beta)^m$ on a 1D Ising path of length $m$ with arbitrary self-loops.
- `ProbabilityTheory.HasLatticeCollapsedWeakMixing`,
  `ProbabilityTheory.hasLatticeCollapsedWeakMixing_zero`,
  `ProbabilityTheory.not_hasLatticeCollapsedWeakMixing_one_of_pos`: collapsed-box weak-weak mixing
  predicate, unconditional truth at $\beta = 0$, and sharp refutation in dimension $d = 1$ for
  every $\beta > 0$ via exact 1D path correlations.
-/

public section

namespace ProbabilityTheory

open Finset MeasureTheory SimpleGraph Combinatorics.Grid
open scoped ENNReal

/-! ### Finite-volume lattice subgraphs and FK surface connectivity -/

section LatticeSubgraphsAndSurfaceConnectivity

/-- Unordered nearest-neighbor edges of `SimpleGraph.intLatticeGraph d` whose endpoints lie in a
finite subset $\Lambda \subseteq \mathbb{Z}^d$. -/
@[expose]
def latticeSubgraphEdges (d : ℕ) (Λ : Finset (Fin d → ℤ)) : Finset (Sym2 Λ) :=
  Finset.univ.filter fun e ↦
    Sym2.lift ⟨fun u v : Λ ↦ decide ((intLatticeGraph d).Adj u.1 v.1),
      fun _ _ ↦ by simp only [(intLatticeGraph d).adj_comm]⟩ e = true

/-- Definitional unfolding of `latticeSubgraphEdges`. -/
theorem latticeSubgraphEdges_def (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    latticeSubgraphEdges d Λ =
      Finset.univ.filter fun e ↦
        Sym2.lift ⟨fun u v : Λ ↦ decide ((intLatticeGraph d).Adj u.1 v.1),
          fun _ _ ↦ by simp only [(intLatticeGraph d).adj_comm]⟩ e = true := rfl

@[simp, grind =]
theorem mem_latticeSubgraphEdges_mk {d : ℕ} {Λ : Finset (Fin d → ℤ)} (u v : Λ) :
    s(u, v) ∈ latticeSubgraphEdges d Λ ↔ (intLatticeGraph d).Adj u.1 v.1 := by
  simp [latticeSubgraphEdges_def]

/-- Endpoint map `latticeSubgraphEdges d Λ → Sym2 Λ` sending each finite-volume lattice edge to
its unordered pair of endpoints. -/
@[expose]
def latticeSubgraphEnds (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    latticeSubgraphEdges d Λ → Sym2 Λ := Subtype.val

/-- Definitional unfolding of `latticeSubgraphEnds`. -/
theorem latticeSubgraphEnds_def (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    latticeSubgraphEnds d Λ = Subtype.val := rfl

@[simp, grind =]
theorem latticeSubgraphEnds_apply (d : ℕ) (Λ : Finset (Fin d → ℤ))
    (e : latticeSubgraphEdges d Λ) :
    latticeSubgraphEnds d Λ e = e.1 := rfl

/-- Under the all-open bond configuration, `multiOpenGraph (latticeSubgraphEnds d Λ)` coincides
with the induced nearest-neighbor lattice graph on $\Lambda$. -/
theorem multiOpenGraph_latticeSubgraphEnds_true_adj {d : ℕ} {Λ : Finset (Fin d → ℤ)} (u v : Λ) :
    (multiOpenGraph (latticeSubgraphEnds d Λ) (fun _ ↦ true)).Adj u v ↔
      (intLatticeGraph d).Adj u.1 v.1 := by
  rw [multiOpenGraph_adj]
  refine ⟨fun ⟨_, e, he, _⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · have hmem : s(u, v) ∈ latticeSubgraphEdges d Λ := he ▸ e.2
    exact (mem_latticeSubgraphEdges_mk u v).mp hmem
  · exact ⟨fun h ↦ (intLatticeGraph d).ne_of_adj hadj (congrArg Subtype.val h),
      ⟨s(u, v), (mem_latticeSubgraphEdges_mk u v).mpr hadj⟩, rfl, rfl⟩

/-- Open-cluster connectivity between subsets $X, Y \subseteq \mathbb{Z}^d$ inside a finite-volume
bond configuration $\omega$ on $\Lambda$. -/
@[expose]
def latticeSetsConnected {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    (ω : latticeSubgraphEdges d Λ → Bool) (X Y : Set (Fin d → ℤ)) : Prop :=
  ∃ u v : Λ, u.1 ∈ X ∧ v.1 ∈ Y ∧ (multiOpenGraph (latticeSubgraphEnds d Λ) ω).Reachable u v

/-- Definitional unfolding of `latticeSetsConnected`. -/
theorem latticeSetsConnected_def {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    (ω : latticeSubgraphEdges d Λ → Bool) (X Y : Set (Fin d → ℤ)) :
    latticeSetsConnected ω X Y =
      (∃ u v : Λ, u.1 ∈ X ∧ v.1 ∈ Y ∧
        (multiOpenGraph (latticeSubgraphEnds d Λ) ω).Reachable u v) := rfl

/-- Characterization of `latticeSetsConnected` in terms of reachability in `multiOpenGraph`. -/
theorem latticeSetsConnected_iff {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    (ω : latticeSubgraphEdges d Λ → Bool) (X Y : Set (Fin d → ℤ)) :
    latticeSetsConnected ω X Y ↔
      ∃ u v : Λ, u.1 ∈ X ∧ v.1 ∈ Y ∧
        (multiOpenGraph (latticeSubgraphEnds d Λ) ω).Reachable u v := Iff.rfl

/-- Connectivity between two sets is an increasing (upper) event in the bond configuration. -/
theorem latticeSetsConnected_mono {d : ℕ} {Λ : Finset (Fin d → ℤ)} (X Y : Set (Fin d → ℤ)) :
    IsUpperSet {ω : latticeSubgraphEdges d Λ → Bool | latticeSetsConnected ω X Y} := by
  intro ω₁ ω₂ hle ⟨u, v, hu, hv, hreach⟩
  exact ⟨u, v, hu, hv, hreach.mono (multiOpenGraph_mono (latticeSubgraphEnds d Λ) hle)⟩

/-- Surface-order box-to-box connectivity for the $q = 2$ Fortuin–Kasteleyn random-cluster measure
on $\mathbb{Z}^d$ at edge parameter $p \in \mathbb{R}$: there exists $c > 0$ such that for all
$N, r \in \mathbb{N}$ with $1 \le r$ and $2r \le N$ and all $x, y \in B^\infty_N(0)$,
$\phi_{B^\infty_N(0), 2, p}(B^\infty_r(x) \leftrightarrow B^\infty_r(y)) \ge 1 - e^{-c r^{d-1}}$. -/
@[expose]
def HasLatticeFKSurfaceConnectivity (d : ℕ) (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ), 1 ≤ r → 2 * r ≤ N →
    ∀ x y : Fin d → ℤ,
      x ∈ intLInfBall 0 N →
      y ∈ intLInfBall 0 N →
      1 - Real.exp (-c * (r : ℝ) ^ (d - 1)) ≤
        (weightedFKMeasure (latticeSubgraphEnds d (intLInfBall 0 N)) 2
          (fun _ ↦ p)).real
          {ω | latticeSetsConnected ω (intLInfBall x r) (intLInfBall y r)}

/-- Definitional unfolding of `HasLatticeFKSurfaceConnectivity`. -/
theorem hasLatticeFKSurfaceConnectivity_def (d : ℕ) (p : ℝ) :
    HasLatticeFKSurfaceConnectivity d p =
      (∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ), 1 ≤ r → 2 * r ≤ N →
        ∀ x y : Fin d → ℤ,
          x ∈ intLInfBall 0 N →
          y ∈ intLInfBall 0 N →
          1 - Real.exp (-c * (r : ℝ) ^ (d - 1)) ≤
            (weightedFKMeasure (latticeSubgraphEnds d (intLInfBall 0 N)) 2
              (fun _ ↦ p)).real
              {ω | latticeSetsConnected ω (intLInfBall x r) (intLInfBall y r)}) := rfl

/-- Characterization of `HasLatticeFKSurfaceConnectivity`. -/
theorem hasLatticeFKSurfaceConnectivity_iff (d : ℕ) (p : ℝ) :
    HasLatticeFKSurfaceConnectivity d p ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ), 1 ≤ r → 2 * r ≤ N →
        ∀ x y : Fin d → ℤ,
          x ∈ intLInfBall 0 N →
          y ∈ intLInfBall 0 N →
          1 - Real.exp (-c * (r : ℝ) ^ (d - 1)) ≤
            (weightedFKMeasure (latticeSubgraphEnds d (intLInfBall 0 N)) 2
              (fun _ ↦ p)).real
              {ω | latticeSetsConnected ω (intLInfBall x r) (intLInfBall y r)} := Iff.rfl

private lemma weightedFKMeasure_real_eq_integral_indicator {V E : Type*} [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ} (hq : 0 ≤ q)
    (hp : ∀ e, p e ∈ Set.Icc 0 1) (U : Set (E → Bool)) :
    (weightedFKMeasure ends q p).real U =
      ∫ ω, U.indicator (fun _ ↦ (1 : ℝ)) ω ∂weightedFKMeasure ends q p := by
  rw [weightedFKMeasure_real_apply ends hq hp, integral_weightedFKMeasure ends hq hp]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ U <;> simp [hω]

/-- For constant edge parameter $p \equiv 1$ (`b = true`) or $p \equiv 0$ (`b = false`) and
positive cluster weight $q > 0$, the weighted Fortuin–Kasteleyn measure concentrates as a Dirac
mass on the constant bond configuration `fun _ ↦ b`. -/
theorem weightedFKMeasure_real_const_bool {V E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {q : ℝ} (hq : 0 < q) (b : Bool) (U : Set (E → Bool)) :
    (weightedFKMeasure ends q (fun _ ↦ if b then (1 : ℝ) else 0)).real U =
      U.indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ b) := by
  have hp : ∀ _ : E, (if b then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := fun _ ↦ by cases b <;> simp
  have hwt_zero : ∀ ω : E → Bool, ω ≠ (fun _ ↦ b) →
      weightedFKWeight ends q (fun _ ↦ if b then (1 : ℝ) else 0) ω = 0 := by
    intro ω hne
    have hex : ∃ e : E, ω e ≠ b := by
      by_contra! hall; exact hne (funext hall)
    obtain ⟨e, he⟩ := hex
    rw [weightedFKWeight_def, Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    cases b <;> cases hωe : ω e <;> simp_all
  have hwt_pos : 0 < weightedFKWeight ends q (fun _ ↦ if b then (1 : ℝ) else 0) (fun _ ↦ b) := by
    rw [weightedFKWeight_def]
    refine mul_pos ?_ (pow_pos hq _)
    have h1 : (∏ _e : E, if b then (if b then (1 : ℝ) else 0) else 1 - if b then 1 else 0) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by cases b <;> simp
    exact h1.symm ▸ zero_lt_one
  rw [weightedFKMeasure_real_apply ends hq.le hp, weightedFKPartition_def,
    Finset.sum_eq_single (fun _ ↦ b) (fun ω _ hne ↦ by simp [hwt_zero ω hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single (fun _ ↦ b) (fun ω _ hne ↦ hwt_zero ω hne)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hmem : (fun _ ↦ b) ∈ U
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, div_self hwt_pos.ne']
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_div]

private lemma reachable_zero_intLInfBall_true {d N : ℕ} (u : intLInfBall (0 : Fin d → ℤ) N) :
    (multiOpenGraph (latticeSubgraphEnds d (intLInfBall 0 N)) (fun _ ↦ true)).Reachable
      u ⟨0, self_mem_intLInfBall 0 N⟩ := by
  suffices ∀ k : ℕ, ∀ v : intLInfBall (0 : Fin d → ℤ) N, intL1Norm v.1 = k →
      (multiOpenGraph (latticeSubgraphEnds d (intLInfBall 0 N)) (fun _ ↦ true)).Reachable
        v ⟨0, self_mem_intLInfBall 0 N⟩ from this (intL1Norm u.1) u rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    have hv0 : v.1 = 0 := intL1Norm_eq_zero_iff.mp hv
    have : v = ⟨0, self_mem_intLInfBall 0 N⟩ := Subtype.ext hv0
    exact this ▸ Reachable.refl _
  | succ k ih =>
    intro v hv
    have hne : v.1 ≠ 0 := fun h0 ↦ by simp [h0] at hv
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v.1 i ≠ 0 := by
      by_contra! hall; exact hne (funext hall)
    let δ : ℤ := if 0 < v.1 i then -1 else 1
    let w : Fin d → ℤ := v.1 + intAxisPoint d i δ
    have hw_ball : w ∈ intLInfBall 0 N := by
      have hv_le := intLInfDist_le_iff.mp (mem_intLInfBall.mp v.2)
      rw [mem_intLInfBall, intLInfDist_le_iff]
      intro j
      have hj := hv_le j
      simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp only [w, δ, Pi.add_apply, intAxisPoint_apply, ↓reduceIte]
        split_ifs <;> omega
      · simpa [w, hji] using hj
    have hadj : (intLatticeGraph d).Adj v.1 w := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [w, hj], ?_⟩
      simp only [w, δ, Pi.add_apply, intAxisPoint_apply, ↓reduceIte]
      split_ifs <;> norm_num
    have hw_norm : intL1Norm w = k := by
      have hv_split : intL1Norm v.1 = (v.1 i).natAbs +
          ∑ j ∈ Finset.univ.erase i, (v.1 j).natAbs := by
        rw [intL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hw_split : intL1Norm w = (w i).natAbs +
          ∑ j ∈ Finset.univ.erase i, (w j).natAbs := by
        rw [intL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, (w j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (v.1 j).natAbs :=
        Finset.sum_congr rfl fun j hj ↦ by simp [w, (Finset.mem_erase.mp hj).1]
      have hcoord : (w i).natAbs + 1 = (v.1 i).natAbs := by
        simp only [w, δ, Pi.add_apply, intAxisPoint_apply, ↓reduceIte]
        split_ifs <;> omega
      omega
    exact ((multiOpenGraph_latticeSubgraphEnds_true_adj v ⟨w, hw_ball⟩).mpr hadj).reachable.trans
      (ih ⟨w, hw_ball⟩ hw_norm)

/-- **Monotonicity of FK surface connectivity in $p$**: by Holley/FKG stochastic domination for
$q = 2$, increasing $p_1 \le p_2$ inside $[0, 1]$ preserves `HasLatticeFKSurfaceConnectivity`. -/
theorem HasLatticeFKSurfaceConnectivity.mono {d : ℕ} {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) (hle : p₁ ≤ p₂)
    (h : HasLatticeFKSurfaceConnectivity d p₁) :
    HasLatticeFKSurfaceConnectivity d p₂ := by
  obtain ⟨c, hc, hbound⟩ := h
  refine ⟨c, hc, fun N r hr h2r x y hx hy ↦ (hbound N r hr h2r x y hx hy).trans ?_⟩
  let ends := latticeSubgraphEnds d (intLInfBall 0 N)
  let U : Set (latticeSubgraphEdges d (intLInfBall 0 N) → Bool) :=
    {ω | latticeSetsConnected ω (intLInfBall x r) (intLInfBall y r)}
  have hU : IsUpperSet U := latticeSetsConnected_mono _ _
  have hmono : Monotone (U.indicator fun _ ↦ (1 : ℝ)) := fun ω₁ ω₂ hω ↦ by
    by_cases h1 : ω₁ ∈ U
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hU hω h1)]
    · rw [Set.indicator_of_notMem h1]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [weightedFKMeasure_real_eq_integral_indicator ends zero_le_two (fun _ ↦ hp₁),
    weightedFKMeasure_real_eq_integral_indicator ends zero_le_two (fun _ ↦ hp₂)]
  exact holley_integral_weightedFKMeasure ends (by norm_num) zero_lt_two le_rfl
    (fun _ ↦ hp₁) (fun _ ↦ hp₂) (fun _ ↦ hle) hmono

/-- **Unconditional positive case at $p = 1$**: for every dimension $d \in \mathbb{N}$,
`HasLatticeFKSurfaceConnectivity d 1` holds (with $c = 1$), since the $p = 1$ measure is
concentrated on the all-open configuration and every $\ell_\infty$ box is lattice-connected. -/
theorem hasLatticeFKSurfaceConnectivity_one (d : ℕ) :
    HasLatticeFKSurfaceConnectivity d 1 := by
  refine ⟨1, zero_lt_one, fun N r _ _ x y hx hy ↦ ?_⟩
  let ends := latticeSubgraphEnds d (intLInfBall 0 N)
  let U : Set (latticeSubgraphEdges d (intLInfBall 0 N) → Bool) :=
    {ω | latticeSetsConnected ω (intLInfBall x r) (intLInfBall y r)}
  have hmem : (fun _ ↦ true) ∈ U :=
    ⟨⟨x, hx⟩, ⟨y, hy⟩, self_mem_intLInfBall x r, self_mem_intLInfBall y r,
      (reachable_zero_intLInfBall_true ⟨x, hx⟩).trans
        (reachable_zero_intLInfBall_true ⟨y, hy⟩).symm⟩
  have hprob : (weightedFKMeasure ends 2 (fun _ ↦ (1 : ℝ))).real U = 1 := by
    simpa [Set.indicator_of_mem hmem] using
      weightedFKMeasure_real_const_bool ends zero_lt_two true U
  rw [hprob]
  linarith [Real.exp_pos (-1 * (r : ℝ) ^ (d - 1))]

/-- **Sharp refutation at $p = 0$**: for every dimension $d \ge 1$,
`¬ HasLatticeFKSurfaceConnectivity d 0`, witnessed by $r = 1$, $N = 3$, $x = 0$, and $y = 3 e_0$,
whose radius-$1$ boxes are disjoint while the $p = 0$ measure puts full mass on the empty graph. -/
theorem not_hasLatticeFKSurfaceConnectivity_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasLatticeFKSurfaceConnectivity d 0 := by
  intro h
  obtain ⟨c, hc, hbound⟩ := h
  let i₀ : Fin d := ⟨0, hd⟩
  let y : Fin d → ℤ := intAxisPoint d i₀ 3
  have hx : (0 : Fin d → ℤ) ∈ intLInfBall 0 3 := self_mem_intLInfBall 0 3
  have hy : y ∈ intLInfBall 0 3 := by simp [y]
  have hspec := hbound 3 1 le_rfl (by omega) 0 y hx hy
  let ends := latticeSubgraphEnds d (intLInfBall (0 : Fin d → ℤ) 3)
  let U : Set (latticeSubgraphEdges d (intLInfBall (0 : Fin d → ℤ) 3) → Bool) :=
    {ω | latticeSetsConnected ω (intLInfBall (0 : Fin d → ℤ) 1) (intLInfBall y 1)}
  have hnotmem : (fun _ ↦ false) ∉ U := by
    rintro ⟨u, v, hu, hv, hreach⟩
    rw [multiOpenGraph_false, reachable_bot] at hreach
    subst hreach
    have h0u : intLInfDist 0 u.1 ≤ 1 := mem_intLInfBall.mp hu
    have hyu : intLInfDist y u.1 ≤ 1 := mem_intLInfBall.mp hv
    have htri : intLInfDist 0 y ≤ intLInfDist 0 u.1 + intLInfDist u.1 y :=
      intLInfDist_triangle 0 u.1 y
    rw [intLInfDist_comm u.1 y] at htri
    have h0y : intLInfDist 0 y = 3 := by simp [y]
    omega
  have hprob : (weightedFKMeasure ends 2 (fun _ ↦ (0 : ℝ))).real U = 0 := by
    simpa [Set.indicator_of_notMem hnotmem] using
      weightedFKMeasure_real_const_bool ends zero_lt_two false U
  rw [hprob, Nat.cast_one, one_pow, mul_one] at hspec
  have hexp : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  linarith

/-- Surface-order FK connectivity holds on $\mathbb{Z}^2$ at $p = 1$. -/
theorem hasLatticeFKSurfaceConnectivity_two_one : HasLatticeFKSurfaceConnectivity 2 1 :=
  hasLatticeFKSurfaceConnectivity_one 2

/-- Surface-order FK connectivity fails on $\mathbb{Z}^2$ at $p = 0$. -/
theorem not_hasLatticeFKSurfaceConnectivity_two_zero : ¬ HasLatticeFKSurfaceConnectivity 2 0 :=
  not_hasLatticeFKSurfaceConnectivity_zero (by omega)

end LatticeSubgraphsAndSurfaceConnectivity

/-! ### Collapsed-box vertex quotient and weak-weak mixing -/

section CollapsedBoxWeakMixing

/-- Inner half-core $B^\infty_{\lfloor n/2 \rfloor}(0)$ inside the $\ell_\infty$ box
$B^\infty_n(0) \subseteq \mathbb{Z}^d$. -/
@[expose]
def latticeHalfCore (d n : ℕ) : Finset (intLInfBall (0 : Fin d → ℤ) n) :=
  Finset.univ.filter fun v ↦ v.1 ∈ intLInfBall 0 (n / 2)

/-- Definitional unfolding of `latticeHalfCore`. -/
theorem latticeHalfCore_def (d n : ℕ) :
    latticeHalfCore d n = Finset.univ.filter fun v ↦ v.1 ∈ intLInfBall 0 (n / 2) := rfl

@[simp, grind =]
theorem mem_latticeHalfCore {d n : ℕ} {v : intLInfBall (0 : Fin d → ℤ) n} :
    v ∈ latticeHalfCore d n ↔ v.1 ∈ intLInfBall 0 (n / 2) := by
  simp [latticeHalfCore_def]

/-- Collapsed vertex set obtained from $B^\infty_n(0) \subseteq \mathbb{Z}^d$ by contracting the
inner half-core $B^\infty_{\lfloor n/2 \rfloor}(0)$ to a single vertex `none` and keeping all
exterior vertices as `some`. -/
abbrev LatticeCollapsedVert (d n : ℕ) : Type :=
  Option (Finset.univ \ latticeHalfCore d n : Finset (intLInfBall (0 : Fin d → ℤ) n))

/-- Quotient projection from $B^\infty_n(0)$ onto `LatticeCollapsedVert d n`, mapping the half-core
to `none` and every exterior vertex to `some`. -/
@[expose]
def latticeCollapseVert {d n : ℕ} (v : intLInfBall (0 : Fin d → ℤ) n) :
    LatticeCollapsedVert d n :=
  if hv : v ∈ latticeHalfCore d n then none
  else some ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩

/-- Definitional unfolding of `latticeCollapseVert`. -/
theorem latticeCollapseVert_def {d n : ℕ} (v : intLInfBall (0 : Fin d → ℤ) n) :
    latticeCollapseVert v =
      if hv : v ∈ latticeHalfCore d n then none
      else some ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := rfl

/-- On vertices in `latticeHalfCore d n`, `latticeCollapseVert` evaluates to `none`. -/
theorem latticeCollapseVert_of_mem {d n : ℕ} {v : intLInfBall (0 : Fin d → ℤ) n}
    (hv : v ∈ latticeHalfCore d n) : latticeCollapseVert v = none := by
  simp only [latticeCollapseVert_def, hv, ↓reduceDIte]

/-- On vertices outside `latticeHalfCore d n`, `latticeCollapseVert` evaluates to `some`. -/
theorem latticeCollapseVert_of_notMem {d n : ℕ} {v : intLInfBall (0 : Fin d → ℤ) n}
    (hv : v ∉ latticeHalfCore d n) :
    latticeCollapseVert v = some ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := by
  simp only [latticeCollapseVert_def, hv, ↓reduceDIte]

@[simp, grind =]
theorem latticeCollapseVert_eq_none_iff {d n : ℕ} (v : intLInfBall (0 : Fin d → ℤ) n) :
    latticeCollapseVert v = none ↔ v ∈ latticeHalfCore d n := by
  by_cases hv : v ∈ latticeHalfCore d n
  · exact ⟨fun _ ↦ hv, fun _ ↦ latticeCollapseVert_of_mem hv⟩
  · simp [latticeCollapseVert_of_notMem hv, hv]

/-- Endpoint map of the collapsed-core multigraph on $B^\infty_n(0)$: each nearest-neighbor edge
of $B^\infty_n(0)$ has its endpoints mapped under `latticeCollapseVert`. -/
@[expose]
def latticeCollapsedEnds (d n : ℕ) :
    latticeSubgraphEdges d (intLInfBall (0 : Fin d → ℤ) n) → Sym2 (LatticeCollapsedVert d n) :=
  fun e ↦ Sym2.map latticeCollapseVert (latticeSubgraphEnds d (intLInfBall 0 n) e)

/-- Definitional unfolding of `latticeCollapsedEnds`. -/
theorem latticeCollapsedEnds_def (d n : ℕ) :
    latticeCollapsedEnds d n =
      fun e ↦ Sym2.map latticeCollapseVert (latticeSubgraphEnds d (intLInfBall 0 n) e) := rfl

@[simp, grind =]
theorem latticeCollapsedEnds_apply (d n : ℕ)
    (e : latticeSubgraphEdges d (intLInfBall (0 : Fin d → ℤ) n)) :
    latticeCollapsedEnds d n e = Sym2.map latticeCollapseVert e.1 := rfl

/-- Collapsed-box weak-weak mixing for the $d$-dimensional ferromagnetic Ising model at inverse
temperature $\beta \in \mathbb{R}$: for every $\varepsilon > 0$ there exists $n_0 \in \mathbb{N}$
such that for all $n \ge n_0$ and all even-cardinality boundary subsets
$A \subseteq S^\infty_n(0) \subseteq B^\infty_n(0)$, the collapsed-core correlation satisfies
$\langle \sigma_{\pi(A)} \rangle^{\mathrm{coll}}_{B^\infty_n(0), \beta} \le
e^{\varepsilon n^{d-1}} \langle \sigma_A \rangle^{\mathrm{free}}_{B^\infty_n(0), \beta}$. -/
@[expose]
def HasLatticeCollapsedWeakMixing (d : ℕ) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ A : Finset (intLInfBall (0 : Fin d → ℤ) n),
      Even A.card →
      (∀ a ∈ A, a.1 ∈ intLInfSphere 0 n) →
      multigraphIsingExpect (latticeCollapsedEnds d n) (fun _ ↦ β)
        (isingSpinProd (A.image latticeCollapseVert)) ≤
      Real.exp (ε * (n : ℝ) ^ (d - 1)) *
        multigraphIsingExpect
          (latticeSubgraphEnds d (intLInfBall 0 n))
          (fun _ ↦ β) (isingSpinProd A)

/-- Definitional unfolding of `HasLatticeCollapsedWeakMixing`. -/
theorem hasLatticeCollapsedWeakMixing_def (d : ℕ) (β : ℝ) :
    HasLatticeCollapsedWeakMixing d β =
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ A : Finset (intLInfBall (0 : Fin d → ℤ) n),
          Even A.card →
          (∀ a ∈ A, a.1 ∈ intLInfSphere 0 n) →
          multigraphIsingExpect (latticeCollapsedEnds d n) (fun _ ↦ β)
            (isingSpinProd (A.image latticeCollapseVert)) ≤
          Real.exp (ε * (n : ℝ) ^ (d - 1)) *
            multigraphIsingExpect
              (latticeSubgraphEnds d (intLInfBall 0 n))
              (fun _ ↦ β) (isingSpinProd A)) := rfl

/-- Characterization of `HasLatticeCollapsedWeakMixing`. -/
theorem hasLatticeCollapsedWeakMixing_iff (d : ℕ) (β : ℝ) :
    HasLatticeCollapsedWeakMixing d β ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ A : Finset (intLInfBall (0 : Fin d → ℤ) n),
          Even A.card →
          (∀ a ∈ A, a.1 ∈ intLInfSphere 0 n) →
          multigraphIsingExpect (latticeCollapsedEnds d n) (fun _ ↦ β)
            (isingSpinProd (A.image latticeCollapseVert)) ≤
          Real.exp (ε * (n : ℝ) ^ (d - 1)) *
            multigraphIsingExpect
              (latticeSubgraphEnds d (intLInfBall 0 n))
              (fun _ ↦ β) (isingSpinProd A) := Iff.rfl

private lemma multigraphIsingExpect_zero_isingSpinProd {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (ends : E → Sym2 V) (A : Finset V) :
    multigraphIsingExpect ends (fun _ ↦ (0 : ℝ)) (isingSpinProd A) =
      if A = ∅ then 1 else 0 := by
  have hcw : ∀ n : E → ℕ, n ≠ 0 → currentWeight (fun _ ↦ (0 : ℝ)) n = 0 := by
    intro n hn
    have hex : ∃ e : E, n e ≠ 0 := by
      by_contra! hall; exact hn (funext hall)
    obtain ⟨e, he⟩ := hex
    rw [currentWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [zero_pow he])
  have hpart : ∀ B : Finset V, currentPartition ends (fun _ ↦ (0 : ℝ)) B =
      if B = ∅ then 1 else 0 := by
    intro B
    rw [currentPartition_def,
      tsum_eq_single (0 : E → ℕ) (fun n hn ↦ by simp [hcw n hn])]
    by_cases hB : B = ∅
    · subst hB; simp
    · simp [hB, Ne.symm hB]
  rw [multigraphIsingExpect_isingSpinProd_eq_div, hpart A, hpart ∅]
  simp only [↓reduceIte, div_one]

/-- **Unconditional positive case at $\beta = 0$**: for every dimension $d \in \mathbb{N}$,
`HasLatticeCollapsedWeakMixing d 0` holds, since at zero coupling every nonempty spin product has
vanishing expectation while the empty product equals $1 \le e^{\varepsilon n^{d-1}}$. -/
theorem hasLatticeCollapsedWeakMixing_zero (d : ℕ) :
    HasLatticeCollapsedWeakMixing d 0 := by
  intro ε hε
  refine ⟨0, fun n _ A _ _ ↦ ?_⟩
  rw [multigraphIsingExpect_zero_isingSpinProd, multigraphIsingExpect_zero_isingSpinProd]
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.image_empty, ↓reduceIte, mul_one]
    exact Real.one_le_exp (mul_nonneg hε.le (pow_nonneg (Nat.cast_nonneg n) _))
  · have him : A.image (latticeCollapseVert (d := d) (n := n)) ≠ ∅ :=
      ((Finset.nonempty_iff_ne_empty.mpr hA).image _).ne_empty
    simp [hA, him]

/-! #### Exact 1D path correlation and dimension-$1$ refutation -/

private lemma bool_beq_cancel (a b : Bool) : (a == (a == b)) = b := by
  cases a <;> cases b <;> rfl

private lemma isingSpin_beq (a b : Bool) :
    isingSpin (a == b) = isingSpin a * isingSpin b := by
  cases a <;> cases b <;> norm_num

private def pathSpinRec {m : ℕ} (b₀ : Bool) (τ : Fin m → Bool) : (k : ℕ) → k ≤ m → Bool
  | 0, _ => b₀
  | k + 1, hk => (pathSpinRec b₀ τ k (Nat.le_of_succ_le hk) == τ ⟨k, hk⟩)

private def pathSpinEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun σ := (σ 0, fun i ↦ σ i.castSucc == σ i.succ)
  invFun p j := pathSpinRec p.1 p.2 j.1 (Nat.le_of_lt_succ j.2)
  left_inv σ := funext fun j ↦ by
    suffices ∀ (k : ℕ) (hk : k ≤ m),
        pathSpinRec (σ 0) (fun i : Fin m ↦ σ i.castSucc == σ i.succ) k hk =
          σ ⟨k, Nat.lt_succ_of_le hk⟩ from this j.1 (Nat.le_of_lt_succ j.2)
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change (pathSpinRec (σ 0) (fun i : Fin m ↦ σ i.castSucc == σ i.succ) k
          (Nat.le_of_succ_le hk) == (σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ==
          σ ⟨k + 1, Nat.lt_succ_of_le hk⟩)) = σ ⟨k + 1, Nat.lt_succ_of_le hk⟩
      rw [ih (Nat.le_of_succ_le hk), bool_beq_cancel]
  right_inv := fun ⟨b₀, τ⟩ ↦ Prod.ext rfl (funext fun i ↦ by
    change (pathSpinRec b₀ τ i.1 (Nat.le_of_lt i.2) ==
      (pathSpinRec b₀ τ i.1 (Nat.le_of_lt i.2) == τ i)) = τ i
    exact bool_beq_cancel _ _)

private lemma isingSpin_zero_mul_last : ∀ {m : ℕ} (σ : Fin (m + 1) → Bool),
    isingSpin (σ 0) * isingSpin (σ (Fin.last m)) =
      ∏ i : Fin m, (isingSpin (σ i.castSucc) * isingSpin (σ i.succ))
  | 0, σ => by rw [Fin.last_zero, ← sq, isingSpin_sq]; simp
  | m + 1, σ => by
    rw [Fin.prod_univ_castSucc]
    have ih := isingSpin_zero_mul_last (fun j : Fin (m + 1) ↦ σ j.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih
    rw [← ih, mul_assoc, ← mul_assoc (isingSpin (σ (Fin.last m).castSucc)), ← sq,
      isingSpin_sq, one_mul]
    rfl

private lemma multigraphIsingExpect_path_with_loops {V E L : Type*} [Fintype V] [Fintype E]
    [Finite L] {m : ℕ} (ends : E → Sym2 V) (β : ℝ)
    (eV : V ≃ Fin (m + 1)) (eE : E ≃ Fin m ⊕ L)
    (hpath : ∀ i : Fin m, ends (eE.symm (Sum.inl i)) = s(eV.symm i.castSucc, eV.symm i.succ))
    (hloop : ∀ l : L, ∃ v : V, ends (eE.symm (Sum.inr l)) = s(v, v)) :
    multigraphIsingExpect ends (fun _ ↦ β)
      (fun σ ↦ isingSpin (σ (eV.symm 0)) * isingSpin (σ (eV.symm (Fin.last m)))) =
      Real.tanh β ^ m := by
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Fintype (V → Bool) := Fintype.ofFinite _
  let eSpin : (V → Bool) ≃ Bool × (Fin m → Bool) :=
    (Equiv.arrowCongr eV (Equiv.refl Bool)).trans (pathSpinEquiv m)
  have hbw : ∀ p : Bool × (Fin m → Bool),
      multigraphBoltzmannWeight ends (fun _ ↦ β) (eSpin.symm p) =
        Real.exp ((Fintype.card L : ℝ) * β) *
          ∏ i : Fin m, Real.exp (β * isingSpin (p.2 i)) := by
    intro p
    let σ' : Fin (m + 1) → Bool := (pathSpinEquiv m).symm p
    have hσ : ∀ v : V, eSpin.symm p v = σ' (eV v) := fun _ ↦ rfl
    rw [multigraphBoltzmannWeight_def, ← eE.symm.sum_comp, Fintype.sum_sum_type, Real.exp_add,
      mul_comm]
    congr 1
    · have hL : ∑ l : L, β * Sym2.lift
          ⟨fun x y ↦ isingSpin (eSpin.symm p x) * isingSpin (eSpin.symm p y),
            fun _ _ ↦ mul_comm _ _⟩ (ends (eE.symm (Sum.inr l))) =
          (Fintype.card L : ℝ) * β := by
        have hterm : ∀ l : L, β * Sym2.lift
            ⟨fun x y ↦ isingSpin (eSpin.symm p x) * isingSpin (eSpin.symm p y),
              fun _ _ ↦ mul_comm _ _⟩ (ends (eE.symm (Sum.inr l))) = β := fun l ↦ by
          obtain ⟨v, hv⟩ := hloop l
          rw [hv, Sym2.lift_mk]
          change β * (isingSpin (eSpin.symm p v) * isingSpin (eSpin.symm p v)) = β
          rw [← sq, isingSpin_sq, mul_one]
        simp [hterm]
      rw [hL]
    · rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hpath i, Sym2.lift_mk]
      change Real.exp (β * (isingSpin (eSpin.symm p (eV.symm i.castSucc)) *
        isingSpin (eSpin.symm p (eV.symm i.succ)))) = _
      rw [hσ, hσ, eV.apply_symm_apply, eV.apply_symm_apply]
      have hi : (σ' i.castSucc == σ' i.succ) = p.2 i :=
        congr_fun (congrArg Prod.snd ((pathSpinEquiv m).apply_symm_apply p)) i
      rw [← isingSpin_beq, hi]
  have hobs : ∀ p : Bool × (Fin m → Bool),
      isingSpin (eSpin.symm p (eV.symm 0)) * isingSpin (eSpin.symm p (eV.symm (Fin.last m))) =
        ∏ i : Fin m, isingSpin (p.2 i) := by
    intro p
    let σ' : Fin (m + 1) → Bool := (pathSpinEquiv m).symm p
    change isingSpin (σ' (eV (eV.symm 0))) * isingSpin (σ' (eV (eV.symm (Fin.last m)))) = _
    rw [eV.apply_symm_apply, eV.apply_symm_apply, isingSpin_zero_mul_last]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (σ' i.castSucc == σ' i.succ) = p.2 i :=
      congr_fun (congrArg Prod.snd ((pathSpinEquiv m).apply_symm_apply p)) i
    rw [← isingSpin_beq, hi]
  have hnum : (∑ σ : V → Bool, (isingSpin (σ (eV.symm 0)) * isingSpin (σ (eV.symm (Fin.last m)))) *
        multigraphBoltzmannWeight ends (fun _ ↦ β) σ) =
      Real.exp ((Fintype.card L : ℝ) * β) * 2 * (2 * Real.sinh β) ^ m := by
    rw [← eSpin.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hobs, hbw, ← mul_assoc, mul_comm (∏ i : Fin m, isingSpin _) (Real.exp _),
      mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum, Fintype.sum_bool,
      ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ isingSpin b * Real.exp (β * isingSpin b))]
    have hsinh : (∑ b : Bool, isingSpin b * Real.exp (β * isingSpin b)) = 2 * Real.sinh β := by
      rw [Fintype.sum_bool, Real.sinh_eq]; simp; ring
    simp only [hsinh, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hden : (∑ σ : V → Bool, multigraphBoltzmannWeight ends (fun _ ↦ β) σ) =
      Real.exp ((Fintype.card L : ℝ) * β) * 2 * (2 * Real.cosh β) ^ m := by
    rw [← eSpin.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hbw, ← Finset.mul_sum, Fintype.sum_bool,
      ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ Real.exp (β * isingSpin b))]
    have hcosh : (∑ b : Bool, Real.exp (β * isingSpin b)) = 2 * Real.cosh β := by
      rw [Fintype.sum_bool, Real.cosh_eq]; simp; ring
    simp only [hcosh, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [multigraphIsingExpect_def]
  change (∑ σ : V → Bool, _) / (∑ σ : V → Bool, _) = _
  rw [hnum, hden, mul_div_mul_left _ _
    (mul_ne_zero (Real.exp_pos _).ne' two_ne_zero), ← div_pow,
    mul_div_mul_left _ _ two_ne_zero, Real.tanh_eq_sinh_div_cosh]

private lemma mem_intLInfBall_one_iff {x : Fin 1 → ℤ} {r : ℕ} :
    x ∈ intLInfBall 0 r ↔ (x 0).natAbs ≤ r := by
  rw [mem_intLInfBall, intLInfDist_le_iff]
  exact ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩

private lemma finOne_ext {x y : Fin 1 → ℤ} (h : x 0 = y 0) : x = y :=
  funext fun i ↦ by fin_cases i; exact h

private def intLInfBallOneEquiv (k : ℕ) :
    intLInfBall (0 : Fin 1 → ℤ) (2 * k) ≃ Fin (4 * k + 1) where
  toFun v := ⟨(v.1 0 + (2 * k : ℤ)).toNat, by have := mem_intLInfBall_one_iff.mp v.2; omega⟩
  invFun j := ⟨fun _ ↦ (j.1 : ℤ) - (2 * k : ℤ), mem_intLInfBall_one_iff.mpr (by omega)⟩
  left_inv v := Subtype.ext (finOne_ext (by
    have := mem_intLInfBall_one_iff.mp v.2
    change (((v.1 0 + (2 * k : ℤ)).toNat : ℤ) - (2 * k : ℤ)) = v.1 0; omega))
  right_inv j := Fin.ext (by dsimp only; omega)

private def latticeSubgraphEdgesOneEquiv (k : ℕ) :
    latticeSubgraphEdges 1 (intLInfBall (0 : Fin 1 → ℤ) (2 * k)) ≃ Fin (4 * k) where
  toFun e := ⟨(Sym2.lift ⟨fun u v : intLInfBall (0 : Fin 1 → ℤ) (2 * k) ↦ min (u.1 0) (v.1 0),
      fun _ _ ↦ min_comm _ _⟩ e.1 + (2 * k : ℤ)).toNat, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_latticeSubgraphEdges_mk, intLatticeGraph_adj, Fin.sum_univ_one,
        abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at he
      have hu := mem_intLInfBall_one_iff.mp u.2
      have hv := mem_intLInfBall_one_iff.mp v.2
      simp only [Sym2.lift_mk]; omega⟩
  invFun i := ⟨s((intLInfBallOneEquiv k).symm i.castSucc, (intLInfBallOneEquiv k).symm i.succ), by
    rw [mem_latticeSubgraphEdges_mk, intLatticeGraph_adj, Fin.sum_univ_one]
    simp only [intLInfBallOneEquiv, Equiv.coe_fn_symm_mk, Fin.val_castSucc, Fin.val_succ]
    rw [show ((i.1 : ℤ) - (2 * k : ℤ)) - (((i.1 + 1 : ℕ) : ℤ) - (2 * k : ℤ)) = -1 by
      push_cast; ring]
    norm_num⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_latticeSubgraphEdges_mk, intLatticeGraph_adj, Fin.sum_univ_one,
        abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at he
      have hu := mem_intLInfBall_one_iff.mp u.2
      have hv := mem_intLInfBall_one_iff.mp v.2
      have hmk : ∀ (w : intLInfBall (0 : Fin 1 → ℤ) (2 * k)) (m : ℕ) (hm : m < 4 * k + 1),
          (m : ℤ) - (2 * k : ℤ) = w.1 0 → (intLInfBallOneEquiv k).symm ⟨m, hm⟩ = w :=
        fun _ _ _ h ↦ Subtype.ext (finOne_ext h)
      change s((intLInfBallOneEquiv k).symm ⟨(min (u.1 0) (v.1 0) + (2 * k : ℤ)).toNat, by omega⟩,
        (intLInfBallOneEquiv k).symm ⟨(min (u.1 0) (v.1 0) + (2 * k : ℤ)).toNat + 1, by omega⟩) =
        s(u, v)
      rcases (show v.1 0 = u.1 0 + 1 ∨ u.1 0 = v.1 0 + 1 by omega) with huv | hvu
      · exact congrArg₂ (s(·, ·)) (hmk u _ _ (by omega)) (hmk v _ _ (by omega))
      · exact (congrArg₂ (s(·, ·)) (hmk v _ _ (by omega)) (hmk u _ _ (by omega))).trans Sym2.eq_swap
  right_inv i := Fin.ext (by
    simp only [intLInfBallOneEquiv, Equiv.coe_fn_symm_mk, Sym2.lift_mk, Fin.val_castSucc,
      Fin.val_succ]
    omega)

private def latticeCollapsedVertOneEquiv (k : ℕ) :
    LatticeCollapsedVert 1 (2 * k) ≃ Fin (2 * k + 1) where
  toFun
    | none => ⟨k, by omega⟩
    | some ⟨v, _⟩ =>
      if hneg : v.1 0 < 0 then
        ⟨(v.1 0 + (2 * k : ℤ)).toNat, by have := mem_intLInfBall_one_iff.mp v.2; omega⟩
      else ⟨(v.1 0).toNat, by have := mem_intLInfBall_one_iff.mp v.2; omega⟩
  invFun j :=
    if hj : j.1 < k then
      some ⟨⟨fun _ ↦ (j.1 : ℤ) - (2 * k : ℤ), mem_intLInfBall_one_iff.mpr (by omega)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
          have := mem_intLInfBall_one_iff.mp (mem_latticeHalfCore.mp h); dsimp only at this; omega⟩⟩
    else if hj' : j.1 = k then none
    else
      some ⟨⟨fun _ ↦ (j.1 : ℤ), mem_intLInfBall_one_iff.mpr (by omega)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
          have := mem_intLInfBall_one_iff.mp (mem_latticeHalfCore.mp h); dsimp only at this; omega⟩⟩
  left_inv x := by
    cases x with
    | none => simp only [lt_irrefl, ↓reduceDIte]
    | some w =>
      rcases w with ⟨v, hv⟩
      have hv1 := mem_intLInfBall_one_iff.mp v.2
      have hv2 : ¬ (v.1 0).natAbs ≤ (2 * k) / 2 := fun hle ↦
        (Finset.mem_sdiff.mp hv).2 (mem_latticeHalfCore.mpr (mem_intLInfBall_one_iff.mpr hle))
      by_cases hneg : v.1 0 < 0
      · have hlt : (v.1 0 + (2 * k : ℤ)).toNat < k := by omega
        simp only [hneg, ↓reduceDIte, hlt]
        exact congrArg some (Subtype.ext (Subtype.ext (finOne_ext (by
          change (((v.1 0 + (2 * k : ℤ)).toNat : ℤ) - (2 * k : ℤ)) = v.1 0; omega))))
      · have hgt : ¬ (v.1 0).toNat < k := by omega
        have hne : (v.1 0).toNat ≠ k := by omega
        simp only [hneg, ↓reduceDIte, hgt, hne]
        exact congrArg some (Subtype.ext (Subtype.ext (finOne_ext (by
          change ((v.1 0).toNat : ℤ) = v.1 0; omega))))
  right_inv j := by
    by_cases hj : j.1 < k
    · have hneg : ((j.1 : ℤ) - (2 * k : ℤ)) < 0 := by omega
      apply Fin.ext; simp [hj, hneg]
    · by_cases hj' : j.1 = k
      · apply Fin.ext; simp [hj']
      · have hnn : ¬ ((j.1 : ℤ) < 0) := by omega
        apply Fin.ext; simp [hj, hj', hnn]

private def finFourMulEquivSum (k : ℕ) : Fin (4 * k) ≃ Fin (2 * k) ⊕ Fin (2 * k) where
  toFun t :=
    if ht : t.1 < k then Sum.inl ⟨t.1, by omega⟩
    else if ht' : t.1 < 3 * k then Sum.inr ⟨t.1 - k, by omega⟩
    else Sum.inl ⟨t.1 - 2 * k, by omega⟩
  invFun
    | Sum.inl i => if i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + 2 * k, by omega⟩
    | Sum.inr l => ⟨l.1 + k, by omega⟩
  left_inv t := by
    by_cases ht : t.1 < k
    · apply Fin.ext; simp [ht]
    · by_cases ht' : t.1 < 3 * k
      · apply Fin.ext; simp [ht, ht']; omega
      · have hge : ¬ (t.1 - 2 * k < k) := by omega
        apply Fin.ext; simp [ht, ht', hge]; omega
  right_inv x := by
    cases x with
    | inl i =>
      by_cases hi : i.1 < k
      · simp [hi]
      · have h1 : ¬ (i.1 + 2 * k < k) := by omega
        have h2 : ¬ (i.1 + 2 * k < 3 * k) := by omega
        simp only [hi, ↓reduceIte, h1, h2, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext (by dsimp only; omega)
    | inr l =>
      have h1 : ¬ (l.1 + k < k) := by omega
      have h2 : l.1 + k < 3 * k := by omega
      simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp only; omega)

private lemma latticeCollapseVert_intLInfBallOneEquiv_symm (k : ℕ) (j : Fin (4 * k + 1)) :
    latticeCollapseVert ((intLInfBallOneEquiv k).symm j) =
      if hj : j.1 < k then (latticeCollapsedVertOneEquiv k).symm ⟨j.1, by omega⟩
      else if hj' : j.1 ≤ 3 * k then none
      else (latticeCollapsedVertOneEquiv k).symm ⟨j.1 - 2 * k, by omega⟩ := by
  by_cases hj : j.1 < k
  · have hnot : (intLInfBallOneEquiv k).symm j ∉ latticeHalfCore 1 (2 * k) := fun h ↦ by
      have := mem_intLInfBall_one_iff.mp (mem_latticeHalfCore.mp h)
      simp only [intLInfBallOneEquiv, Equiv.coe_fn_symm_mk] at this; omega
    rw [latticeCollapseVert_of_notMem hnot]
    simp only [latticeCollapsedVertOneEquiv, intLInfBallOneEquiv, Equiv.coe_fn_symm_mk, hj,
      ↓reduceDIte]
  · by_cases hj' : j.1 ≤ 3 * k
    · have hmem : (intLInfBallOneEquiv k).symm j ∈ latticeHalfCore 1 (2 * k) :=
        mem_latticeHalfCore.mpr (mem_intLInfBall_one_iff.mpr (by
          simp only [intLInfBallOneEquiv, Equiv.coe_fn_symm_mk]; omega))
      rw [latticeCollapseVert_of_mem hmem]
      simp only [hj, hj', ↓reduceDIte]
    · have hnot : (intLInfBallOneEquiv k).symm j ∉ latticeHalfCore 1 (2 * k) := fun h ↦ by
        have := mem_intLInfBall_one_iff.mp (mem_latticeHalfCore.mp h)
        simp only [intLInfBallOneEquiv, Equiv.coe_fn_symm_mk] at this; omega
      have h1 : ¬ (j.1 - 2 * k < k) := by omega
      have h2 : j.1 - 2 * k ≠ k := by omega
      rw [latticeCollapseVert_of_notMem hnot]
      simp only [hj, hj', latticeCollapsedVertOneEquiv, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte,
        Option.some.injEq]
      exact Subtype.ext (Subtype.ext (finOne_ext (by
        simp only [intLInfBallOneEquiv, Equiv.coe_fn_symm_mk]; omega)))

private lemma multigraphIsingExpect_one_uncollapsed_endpoints {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    let xNeg : intLInfBall (0 : Fin 1 → ℤ) (2 * k) := (intLInfBallOneEquiv k).symm 0
    let xPos : intLInfBall (0 : Fin 1 → ℤ) (2 * k) :=
      (intLInfBallOneEquiv k).symm (Fin.last (4 * k))
    multigraphIsingExpect (latticeSubgraphEnds 1 (intLInfBall 0 (2 * k))) (fun _ ↦ β)
      (isingSpinProd ({xNeg, xPos} : Finset (intLInfBall (0 : Fin 1 → ℤ) (2 * k)))) =
      Real.tanh β ^ (4 * k) := by
  intro xNeg xPos
  have hne : xNeg ≠ xPos := fun h ↦ by
    have : (0 : ℕ) = 4 * k := congrArg Fin.val ((intLInfBallOneEquiv k).symm.injective h)
    omega
  have hfn : isingSpinProd ({xNeg, xPos} : Finset _) =
      fun σ ↦ isingSpin (σ xNeg) * isingSpin (σ xPos) := by
    ext σ; rw [isingSpinProd_def, Finset.prod_pair hne]
  rw [hfn]
  let eE : latticeSubgraphEdges 1 (intLInfBall 0 (2 * k)) ≃ Fin (4 * k) ⊕ Empty :=
    (latticeSubgraphEdgesOneEquiv k).trans (Equiv.sumEmpty (Fin (4 * k)) Empty).symm
  exact multigraphIsingExpect_path_with_loops
    (latticeSubgraphEnds 1 (intLInfBall 0 (2 * k))) β (intLInfBallOneEquiv k) eE
    (fun _ ↦ rfl) (fun l ↦ l.elim)

private lemma multigraphIsingExpect_one_collapsed_endpoints {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    let xNeg : intLInfBall (0 : Fin 1 → ℤ) (2 * k) := (intLInfBallOneEquiv k).symm 0
    let xPos : intLInfBall (0 : Fin 1 → ℤ) (2 * k) :=
      (intLInfBallOneEquiv k).symm (Fin.last (4 * k))
    multigraphIsingExpect (latticeCollapsedEnds 1 (2 * k)) (fun _ ↦ β)
      (isingSpinProd (({xNeg, xPos} : Finset _).image latticeCollapseVert)) =
      Real.tanh β ^ (2 * k) := by
  intro xNeg xPos
  have hk0 : 0 < k := by omega
  have hcol_neg : latticeCollapseVert xNeg = (latticeCollapsedVertOneEquiv k).symm 0 := by
    simpa [xNeg, hk0] using latticeCollapseVert_intLInfBallOneEquiv_symm k 0
  have hcol_pos : latticeCollapseVert xPos =
      (latticeCollapsedVertOneEquiv k).symm (Fin.last (2 * k)) := by
    have h1 : ¬ (4 * k < k) := by omega
    have h2 : ¬ (4 * k ≤ 3 * k) := by omega
    have h := latticeCollapseVert_intLInfBallOneEquiv_symm k (Fin.last (4 * k))
    simp only [Fin.val_last, h1, h2, ↓reduceDIte] at h
    exact h.trans (congrArg (latticeCollapsedVertOneEquiv k).symm (Fin.ext (by simp; omega)))
  have hne : latticeCollapseVert xNeg ≠ latticeCollapseVert xPos := by
    rw [hcol_neg, hcol_pos]
    intro h
    have := congrArg Fin.val ((latticeCollapsedVertOneEquiv k).symm.injective h)
    simp at this; omega
  have hfn : isingSpinProd (({xNeg, xPos} : Finset _).image latticeCollapseVert) =
      fun σ ↦ isingSpin (σ ((latticeCollapsedVertOneEquiv k).symm 0)) *
        isingSpin (σ ((latticeCollapsedVertOneEquiv k).symm (Fin.last (2 * k)))) := by
    ext σ
    rw [Finset.image_insert, Finset.image_singleton, isingSpinProd_def, Finset.prod_pair hne,
      hcol_neg, hcol_pos]
  rw [hfn]
  let eE : latticeSubgraphEdges 1 (intLInfBall 0 (2 * k)) ≃ Fin (2 * k) ⊕ Fin (2 * k) :=
    (latticeSubgraphEdgesOneEquiv k).trans (finFourMulEquivSum k)
  refine multigraphIsingExpect_path_with_loops
    (latticeCollapsedEnds 1 (2 * k)) β (latticeCollapsedVertOneEquiv k) eE ?_ ?_
  · intro i
    change s(latticeCollapseVert
        ((intLInfBallOneEquiv k).symm (((finFourMulEquivSum k).symm (Sum.inl i)).castSucc)),
      latticeCollapseVert
        ((intLInfBallOneEquiv k).symm (((finFourMulEquivSum k).symm (Sum.inl i)).succ))) = _
    rw [latticeCollapseVert_intLInfBallOneEquiv_symm, latticeCollapseVert_intLInfBallOneEquiv_symm]
    by_cases hi : i.1 < k
    · have h1 : ((finFourMulEquivSum k).symm (Sum.inl i)).1 = i.1 := by
        simp [finFourMulEquivSum, hi]
      simp only [Fin.val_castSucc, Fin.val_succ, h1, hi, ↓reduceDIte]
      by_cases hi1 : i.1 + 1 < k
      · simp only [hi1, ↓reduceDIte]; rfl
      · have heq : i.1 + 1 = k := by omega
        have hle : i.1 + 1 ≤ 3 * k := by omega
        simp only [hi1, hle, ↓reduceDIte]
        congr 2
        exact (show (latticeCollapsedVertOneEquiv k).symm i.succ = none by
          simp only [latticeCollapsedVertOneEquiv, Equiv.coe_fn_symm_mk, Fin.val_succ, heq,
            lt_irrefl, ↓reduceDIte]).symm
    · have h1 : ((finFourMulEquivSum k).symm (Sum.inl i)).1 = i.1 + 2 * k := by
        simp [finFourMulEquivSum, hi]
      have hge1 : ¬ (i.1 + 2 * k < k) := by omega
      have hge2 : ¬ (i.1 + 2 * k + 1 < k) := by omega
      have hgt2 : ¬ (i.1 + 2 * k + 1 ≤ 3 * k) := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, hge1, hge2, hgt2, ↓reduceDIte]
      have hsucc : (⟨i.1 + 2 * k + 1 - 2 * k, by omega⟩ : Fin (2 * k + 1)) = i.succ :=
        Fin.ext (by simp; omega)
      by_cases hik : i.1 = k
      · have hle : i.1 + 2 * k ≤ 3 * k := by omega
        simp only [hle, ↓reduceDIte]
        rw [show (latticeCollapsedVertOneEquiv k).symm i.castSucc = none by
          simp only [latticeCollapsedVertOneEquiv, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hik,
            lt_irrefl, ↓reduceDIte], hsucc]
      · have hgt1 : ¬ (i.1 + 2 * k ≤ 3 * k) := by omega
        simp only [hgt1, ↓reduceDIte]
        rw [show (⟨i.1 + 2 * k - 2 * k, by omega⟩ : Fin (2 * k + 1)) = i.castSucc from
          Fin.ext (by simp), hsucc]
  · intro l
    refine ⟨none, ?_⟩
    change s(latticeCollapseVert
        ((intLInfBallOneEquiv k).symm (((finFourMulEquivSum k).symm (Sum.inr l)).castSucc)),
      latticeCollapseVert
        ((intLInfBallOneEquiv k).symm (((finFourMulEquivSum k).symm (Sum.inr l)).succ))) = _
    have h1 : ((finFourMulEquivSum k).symm (Sum.inr l)).1 = l.1 + k := rfl
    rw [latticeCollapseVert_intLInfBallOneEquiv_symm, latticeCollapseVert_intLInfBallOneEquiv_symm]
    have ha1 : ¬ (l.1 + k < k) := by omega
    have ha2 : l.1 + k ≤ 3 * k := by omega
    have hb1 : ¬ (l.1 + k + 1 < k) := by omega
    have hb2 : l.1 + k + 1 ≤ 3 * k := by omega
    simp [Fin.val_castSucc, Fin.val_succ, h1, ha1, ha2, hb1, hb2]

private lemma intLInfNorm_const_finOne (m : ℤ) :
    intLInfNorm (fun _ : Fin 1 ↦ m) = m.natAbs := by
  refine le_antisymm (intLInfNorm_le_iff.mpr fun _ ↦ le_rfl) ?_
  simpa using natAbs_le_intLInfNorm (fun _ : Fin 1 ↦ m) 0

/-- **Sharp refutation in dimension $d = 1$**: for every $\beta > 0$,
`¬ HasLatticeCollapsedWeakMixing 1 β`. On $[-2k, 2k] \subseteq \mathbb{Z}$, the free endpoint
correlation equals $\tanh(\beta)^{4k}$ whereas collapsing $[-k, k]$ yields $\tanh(\beta)^{2k}$,
whose ratio $\tanh(\beta)^{-2k}$ grows exponentially in $k$ while $e^{\varepsilon (2k)^{1-1}} =
e^\varepsilon$ stays bounded. -/
theorem not_hasLatticeCollapsedWeakMixing_one_of_pos {β : ℝ} (hβ : 0 < β) :
    ¬ HasLatticeCollapsedWeakMixing 1 β := by
  intro h
  obtain ⟨n₀, hn₀⟩ := h 1 zero_lt_one
  have hsinh_pos : 0 < Real.sinh β := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (show -β < β by linarith)]
  have ht0 : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh_pos (Real.cosh_pos β)
  have ht1 : Real.tanh β < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos β)]
    linarith [Real.cosh_sub_sinh β, Real.exp_pos (-β)]
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (Real.exp_pos 1)) ht1
  let k : ℕ := max 1 (max n₀ M)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkn : n₀ ≤ 2 * k := (le_trans (le_max_left n₀ M) (le_max_right 1 _)).trans (by omega)
  have hkM : M ≤ 2 * k := (le_trans (le_max_right n₀ M) (le_max_right 1 _)).trans (by omega)
  let xNeg : intLInfBall (0 : Fin 1 → ℤ) (2 * k) := (intLInfBallOneEquiv k).symm 0
  let xPos : intLInfBall (0 : Fin 1 → ℤ) (2 * k) := (intLInfBallOneEquiv k).symm (Fin.last (4 * k))
  let A : Finset (intLInfBall (0 : Fin 1 → ℤ) (2 * k)) := {xNeg, xPos}
  have hne : xNeg ≠ xPos := fun heq ↦ by
    have := congrArg Fin.val ((intLInfBallOneEquiv k).symm.injective heq)
    simp at this; omega
  have hcard : Even A.card := by rw [Finset.card_pair hne]; exact even_two
  have hsph : ∀ a ∈ A, a.1 ∈ intLInfSphere 0 (2 * k) := by
    intro a ha
    rw [mem_intLInfSphere, intLInfDist_zero_left]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · change intLInfNorm (fun _ : Fin 1 ↦ (0 : ℤ) - (2 * k : ℤ)) = 2 * k
      rw [intLInfNorm_const_finOne]; omega
    · rw [Finset.mem_singleton.mp ha']
      change intLInfNorm (fun _ : Fin 1 ↦ ((4 * k : ℕ) : ℤ) - (2 * k : ℤ)) = 2 * k
      rw [intLInfNorm_const_finOne]; omega
  have hspec := hn₀ (2 * k) hkn A hcard hsph
  rw [multigraphIsingExpect_one_collapsed_endpoints hk1 β,
    multigraphIsingExpect_one_uncollapsed_endpoints hk1 β] at hspec
  simp only [Nat.sub_self, pow_zero, mul_one] at hspec
  have hpow_lt : Real.tanh β ^ (2 * k) < (Real.exp 1)⁻¹ :=
    (pow_le_pow_of_le_one ht0.le ht1.le hkM).trans_lt hM
  have hmul_lt : Real.exp 1 * Real.tanh β ^ (2 * k) < 1 := by
    calc Real.exp 1 * Real.tanh β ^ (2 * k)
        < Real.exp 1 * (Real.exp 1)⁻¹ := mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos 1)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
  have h4k : Real.tanh β ^ (4 * k) = Real.tanh β ^ (2 * k) * Real.tanh β ^ (2 * k) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
  rw [h4k, ← mul_assoc] at hspec
  have hpos : 0 < Real.tanh β ^ (2 * k) := pow_pos ht0 _
  have hlt : Real.exp 1 * Real.tanh β ^ (2 * k) * Real.tanh β ^ (2 * k) <
      1 * Real.tanh β ^ (2 * k) := mul_lt_mul_of_pos_right hmul_lt hpos
  linarith

/-- Concrete `[Nontrivial]` positive witness on $\mathbb{Z}^2$:
`HasLatticeCollapsedWeakMixing 2 0`. -/
theorem hasLatticeCollapsedWeakMixing_two_zero : HasLatticeCollapsedWeakMixing 2 0 :=
  hasLatticeCollapsedWeakMixing_zero 2

/-- Concrete `[Nontrivial]` negative witness on $\mathbb{Z}^1$:
`¬ HasLatticeCollapsedWeakMixing 1 1`. -/
theorem not_hasLatticeCollapsedWeakMixing_one_one : ¬ HasLatticeCollapsedWeakMixing 1 1 :=
  not_hasLatticeCollapsedWeakMixing_one_of_pos zero_lt_one

end CollapsedBoxWeakMixing

end ProbabilityTheory
