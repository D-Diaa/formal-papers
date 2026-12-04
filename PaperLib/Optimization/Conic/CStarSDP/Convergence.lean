module

public import PaperLib.Optimization.Conic.CStarSDP.Basic

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Base Property, Dense Sum-of-Squares Approximation, and Hierarchy Convergence

This module establishes the approximation and convergence theory for hierarchies of
finite-dimensional sum-of-squares relaxations of C*-algebra semidefinite programs, proved under
standard Lean axioms:

- **Base property and separability**: `PaperLib.Optimization.CStarSDP.HasBaseProperty` for a
  sequence $(\gamma_k)_{k \in \mathbb{N}}$ in a C*-algebra $\mathcal{A}$ (every $a \in \mathcal{A}$
  is approximated arbitrarily closely in norm by elements of
  $V_n = \mathrm{span}_{\mathbb{C}}\{\gamma_0, \dots, \gamma_n\}$ for all sufficiently large $n$),
  its equivalence with norm-density of $\bigcup_n V_n$, and its equivalence with
  `TopologicalSpace.SeparableSpace A`.
- **Density of sum-of-squares cones**: under `HasBaseProperty γ`, every positive element
  $x \in \mathcal{P}_+(\mathcal{A})$ is the norm limit of elements $y_n y_n^* \in \Sigma_2^{(n)}$
  (`PaperLib.Optimization.CStarSDP.HasBaseProperty.closure_iUnion_levelSosCone_eq_posCone`), and
  the intersection $\bigcap_n (\Sigma_2^{(n)})^*$ of continuous linear functionals equals the
  positive dual cone.
- **Hierarchy convergence under strong duality and dual-feasible density**: when strong duality
  holds at every level and for the full C*-SDP, and $\bigcup_n \Omega^{(n)}$ is dense in the dual
  feasible set $\Omega$, the monotone relaxation values converge: $c^n \to c^*$ in `EReal` (and
  $|c^* - c^n| \to 0$ when finite).

## Main definitions

- `PaperLib.Optimization.CStarSDP.levelSpan`, `PaperLib.Optimization.CStarSDP.levelSosCone`,
  `PaperLib.Optimization.CStarSDP.HasBaseProperty`: level spanning subspaces, level sum-of-squares
  cones, and the base property for a sequence in a C*-algebra.
- `PaperLib.Optimization.CStarSDP.Program.levelRelaxVal`,
  `PaperLib.Optimization.CStarSDP.Program.dualAffineMap`,
  `PaperLib.Optimization.CStarSDP.Program.levelDualFeasible`,
  `PaperLib.Optimization.CStarSDP.Program.levelDualVal`: level relaxation values, dual affine map,
  level dual feasible sets, and level dual optimal values.

## Main results

- `PaperLib.Optimization.CStarSDP.hasBaseProperty_iff_dense_iUnion_levelSpan`,
  `PaperLib.Optimization.CStarSDP.HasBaseProperty.separableSpace`,
  `PaperLib.Optimization.CStarSDP.exists_hasBaseProperty_of_separableSpace`: equivalence between the
  base property, norm-density of $\bigcup_n V_n$, and topological separability.
- `PaperLib.Optimization.CStarSDP.HasBaseProperty.exists_levelSosCone_norm_sub_lt`,
  `PaperLib.Optimization.CStarSDP.HasBaseProperty.closure_iUnion_levelSosCone_eq_posCone`,
  `PaperLib.Optimization.CStarSDP.dualPosCone_eq_iInter_levelSosDualCone_continuous`: norm-density
  of $\bigcup_n \Sigma_2^{(n)}$ in $\mathcal{P}_+(\mathcal{A})$ and dual intersection
  characterization.
- `PaperLib.Optimization.CStarSDP.Program.levelDualVal_le_levelRelaxVal`,
  `PaperLib.Optimization.CStarSDP.Program.monotone_levelRelaxVal`,
  `PaperLib.Optimization.CStarSDP.Program.monotone_levelDualVal`,
  `PaperLib.Optimization.CStarSDP.Program.tendsto_levelRelaxVal_of_dense_dualFeasible`,
  `PaperLib.Optimization.CStarSDP.Program.tendsto_abs_sub_of_dense_dualFeasible`: level weak
  duality, monotonicity, and hierarchy convergence under dense dual feasibility.

## References

- S. Pironio, M. Navascués, and A. Acín, *Convergent Relaxations of Polynomial Optimization
  Problems with Noncommuting Variables*, SIAM J. Optim. 20 (2010), 2157–2180,
  `doi:10.1137/090760155`.
- J. B. Lasserre, *Global Optimization with Polynomials and the Problem of Moments*, SIAM J.
  Optim. 11 (2001), 796–817, `doi:10.1137/s1052623400366802`.
- P. A. Parrilo, *Semidefinite programming relaxations for semialgebraic problems*, Math. Program.
  96 (2003), 293–320, `doi:10.1007/s10107-003-0387-5`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College Press
  (2009), `doi:10.1142/p665`.
- K. R. Davidson, *C*-Algebras by Example*, Fields Inst. Monogr. 6, Amer. Math. Soc. (1996),
  `doi:10.1090/fim/006`.
- D. Henrion and J.-B. Lasserre, *Detecting Global Optimality and Extracting Solutions in
  GloptiPoly*, in *Positive Polynomials in Control*, Springer (2005),
  `doi:10.1007/10997703_15`.
-/

public section

open scoped ComplexOrder BigOperators Topology
open Filter

namespace PaperLib.Optimization.CStarSDP

section BasePropertyBasic

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The $n$-th spanning subspace
$V_n = \mathrm{span}_{\mathbb{C}}\{\gamma_0, \dots, \gamma_n\}$ associated to a sequence
$\gamma : \mathbb{N} \to \mathcal{A}$ (so level $0$ spans $\{\gamma_0\}$). -/
def levelSpan (γ : ℕ → A) (n : ℕ) : Submodule ℂ A :=
  genSubspace (fun i : Fin (n + 1) ↦ γ i)

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.levelSpan`. -/
lemma levelSpan_def (γ : ℕ → A) (n : ℕ) :
    levelSpan γ n = genSubspace (fun i : Fin (n + 1) ↦ γ i) := by rfl

/-- The spanning subspaces $V_n$ are monotone in $n$. -/
theorem levelSpan_mono (γ : ℕ → A) : Monotone (levelSpan γ) := by
  intro m n hmn
  rw [levelSpan_def, levelSpan_def, genSubspace_def, genSubspace_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castLE (Nat.add_le_add_right hmn 1) i, rfl⟩

/-- The $n$-th sum-of-squares cone $\Sigma_2^{(n)} = \Sigma_2(\gamma_0, \dots, \gamma_n)$. -/
noncomputable def levelSosCone (γ : ℕ → A) (n : ℕ) : Set A :=
  sosCone (fun i : Fin (n + 1) ↦ γ i)

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.levelSosCone`. -/
lemma levelSosCone_def (γ : ℕ → A) (n : ℕ) :
    levelSosCone γ n = sosCone (fun i : Fin (n + 1) ↦ γ i) := by rfl

/-- The cones $\Sigma_2^{(n)}$ form an ascending chain. -/
theorem levelSosCone_mono (γ : ℕ → A) : Monotone (levelSosCone γ) :=
  fun _ _ hmn ↦ sosCone_mono (levelSpan_mono γ hmn)

/-- Every square $y y^*$ with $y \in V_n$ belongs to $\Sigma_2^{(n)}$. -/
theorem mul_star_mem_levelSosCone {γ : ℕ → A} {n : ℕ} {y : A} (hy : y ∈ levelSpan γ n) :
    y * star y ∈ levelSosCone γ n :=
  mul_star_mem_sosCone (fun i : Fin (n + 1) ↦ γ i) hy

/-- **Base Property**: A sequence $(\gamma_k)_{k \in \mathbb{N}}$ in a C*-algebra $\mathcal{A}$
has the base property if for every $\varepsilon > 0$ and every $a \in \mathcal{A}$ there exists
$n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ there is $b \in V_n$ with $\|a - b\| <
\varepsilon$. -/
def HasBaseProperty (γ : ℕ → A) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ a : A, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ b ∈ levelSpan γ n, ‖a - b‖ < ε

/-- Definitional characterization of `PaperLib.Optimization.CStarSDP.HasBaseProperty`. -/
lemma hasBaseProperty_def (γ : ℕ → A) :
    HasBaseProperty γ ↔
      ∀ (ε : ℝ), 0 < ε → ∀ a : A, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ b ∈ levelSpan γ n, ‖a - b‖ < ε := by
  rfl

/-- A sequence has the base property iff $\bigcup_n V_n$ is dense in $\mathcal{A}$. -/
theorem hasBaseProperty_iff_dense_iUnion_levelSpan (γ : ℕ → A) :
    HasBaseProperty γ ↔ Dense (⋃ n : ℕ, (levelSpan γ n : Set A)) := by
  rw [Metric.dense_iff]
  constructor
  · intro h a ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε a
    obtain ⟨b, hb, hdist⟩ := hn₀ n₀ le_rfl
    refine ⟨b, ?_, Set.mem_iUnion.mpr ⟨n₀, hb⟩⟩
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  · intro h ε hε a
    obtain ⟨b, hbBall, hbMem⟩ := h a ε hε
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hbMem
    refine ⟨n₀, fun n hn ↦ ⟨b, levelSpan_mono γ hn hn₀, ?_⟩⟩
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hbBall

/-- A sequence with the base property witnesses separability of $\mathcal{A}$ (via
$\mathbb{Q}(i)$-linear combinations of $\{\gamma_k\}$). -/
theorem HasBaseProperty.separableSpace {γ : ℕ → A} (hγ : HasBaseProperty γ) :
    TopologicalSpace.SeparableSpace A := by
  have hdense : Dense (⋃ n : ℕ, (levelSpan γ n : Set A)) :=
    (hasBaseProperty_iff_dense_iUnion_levelSpan γ).mp hγ
  let S : Set A :=
    Set.range (fun p : (n : ℕ) × (Fin (n + 1) → ℚ × ℚ) ↦
      ∑ i : Fin (p.1 + 1), (((p.2 i).1 : ℝ) + ((p.2 i).2 : ℝ) * Complex.I) • γ i)
  have hcount : S.Countable := Set.countable_range _
  refine ⟨⟨S, hcount, ?_⟩⟩
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨b, hba, hb⟩ := Metric.dense_iff.mp hdense a (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
  rw [levelSpan_def, genSubspace_def, SetLike.mem_coe,
    Submodule.mem_span_range_iff_exists_fun] at hn
  rcases hn with ⟨c, rfl⟩
  let M : ℝ := ∑ i : Fin (n + 1), ‖γ i‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by positivity
  have hq : ∀ i : Fin (n + 1), ∃ q : ℚ × ℚ,
      ‖((q.1 : ℝ) + (q.2 : ℝ) * Complex.I) - c i‖ < δ := by
    intro i
    obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (sub_lt_self (c i).re (half_pos hδ))
    obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (sub_lt_self (c i).im (half_pos hδ))
    refine ⟨(q₁, q₂), ?_⟩
    have h1 : |(q₁ : ℝ) - (c i).re| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2 : |(q₂ : ℝ) - (c i).im| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hnorm : ‖((q₁ : ℝ) + (q₂ : ℝ) * Complex.I) - c i‖ ≤
        |((q₁ : ℝ) + (q₂ : ℝ) * Complex.I - c i).re| +
        |((q₁ : ℝ) + (q₂ : ℝ) * Complex.I - c i).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hre : (((q₁ : ℝ) + (q₂ : ℝ) * Complex.I) - c i).re = (q₁ : ℝ) - (c i).re := by simp
    have him : (((q₁ : ℝ) + (q₂ : ℝ) * Complex.I) - c i).im = (q₂ : ℝ) - (c i).im := by simp
    rw [hre, him] at hnorm
    dsimp only
    linarith
  choose q hq using hq
  refine ⟨∑ i : Fin (n + 1), (((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) • γ i, ?_,
    ⟨⟨n, q⟩, rfl⟩⟩
  rw [Metric.mem_ball]
  have hdiff : dist (∑ i : Fin (n + 1), (((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) • γ i)
      (∑ i : Fin (n + 1), c i • γ i) < ε / 2 := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : Fin (n + 1), ((((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) • γ i - c i • γ i)‖
          ≤ ∑ i : Fin (n + 1),
              ‖((((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) - c i) • γ i‖ := by
            simpa only [sub_smul] using norm_sum_le _ _
      _ = ∑ i : Fin (n + 1),
            ‖(((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) - c i‖ * ‖γ i‖ := by
            simp_rw [norm_smul]
      _ ≤ ∑ i : Fin (n + 1), δ * ‖γ i‖ := by
            refine Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hq i).le (norm_nonneg _)
      _ = δ * ∑ i : Fin (n + 1), ‖γ i‖ := (Finset.mul_sum _ _ _).symm
      _ < δ * M := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε / 4 := by
            dsimp only [δ]
            field_simp [hM.ne']
      _ < ε / 2 := by linarith
  calc
    dist (∑ i : Fin (n + 1), (((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) • γ i) a
        ≤ dist (∑ i : Fin (n + 1), (((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I) • γ i)
            (∑ i : Fin (n + 1), c i • γ i) +
          dist (∑ i : Fin (n + 1), c i • γ i) a := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff (Metric.mem_ball.mp hba)
    _ = ε := add_halves ε

/-- Conversely, every separable C*-algebra admits a sequence with the base property. -/
theorem exists_hasBaseProperty_of_separableSpace [TopologicalSpace.SeparableSpace A] :
    ∃ γ : ℕ → A, HasBaseProperty γ := by
  obtain ⟨γ, hγ⟩ := TopologicalSpace.exists_dense_seq A
  refine ⟨γ, (hasBaseProperty_iff_dense_iUnion_levelSpan γ).mpr ?_⟩
  refine hγ.mono ?_
  rintro _ ⟨k, rfl⟩
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  rw [levelSpan_def, genSubspace_def]
  exact Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩

end BasePropertyBasic

section BasePropertyOrdered

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every cone $\Sigma_2^{(n)}$ is contained in $\mathcal{P}_+(\mathcal{A})$. -/
theorem levelSosCone_subset_posCone (γ : ℕ → A) (n : ℕ) :
    levelSosCone γ n ⊆ posCone A :=
  sosCone_subset_posCone (fun i : Fin (n + 1) ↦ γ i)

/-- **Norm approximation of positive elements by $\Sigma_2^{(n)}$**: If $(\gamma_k)$ has the
base property, then for every $x \in \mathcal{P}_+(\mathcal{A})$ and every $\varepsilon > 0$
there exists $n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ there is $s \in \Sigma_2^{(n)}$
with $\|s - x\| < \varepsilon$. -/
theorem HasBaseProperty.exists_levelSosCone_norm_sub_lt {γ : ℕ → A} (hγ : HasBaseProperty γ)
    {x : A} (hx : x ∈ posCone A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ s ∈ levelSosCone γ n, ‖s - x‖ < ε := by
  obtain ⟨z, rfl⟩ := mem_posCone_iff_exists_mul_star.mp hx
  let δ : ℝ := min 1 (ε / (2 * ‖z‖ + 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  obtain ⟨n₀, hn₀⟩ := hγ δ hδ_pos z
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨y, hy, hyd⟩ := hn₀ n hn
  refine ⟨y * star y, mul_star_mem_levelSosCone hy, ?_⟩
  set d : A := z - y
  have hy_eq : y = z - d := by simp [d]
  have hdiff : y * star y - z * star z = -(d * star z) - z * star d + d * star d := by
    rw [hy_eq, star_sub, sub_mul, mul_sub, mul_sub]
    abel
  have hd_lt : ‖d‖ < δ := hyd
  have hnorm_bound : ‖y * star y - z * star z‖ ≤
      ‖d‖ * ‖z‖ + ‖z‖ * ‖d‖ + ‖d‖ * ‖d‖ := by
    rw [hdiff]
    calc
      ‖-(d * star z) - z * star d + d * star d‖
          ≤ ‖-(d * star z) - z * star d‖ + ‖d * star d‖ := norm_add_le _ _
      _ ≤ (‖-(d * star z)‖ + ‖z * star d‖) + ‖d * star d‖ :=
            add_le_add_left (norm_sub_le _ _) _
      _ = ‖d * star z‖ + ‖z * star d‖ + ‖d * star d‖ := by simp [norm_neg]
      _ ≤ ‖d‖ * ‖star z‖ + ‖z‖ * ‖star d‖ + ‖d‖ * ‖star d‖ :=
            add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)
      _ = ‖d‖ * ‖z‖ + ‖z‖ * ‖d‖ + ‖d‖ * ‖d‖ := by simp [norm_star]
  have hd_sq : ‖d‖ * ‖d‖ ≤ ‖d‖ := by
    nlinarith [norm_nonneg d, hd_lt, hδ_le_one]
  have hfinal : ‖d‖ * ‖z‖ + ‖z‖ * ‖d‖ + ‖d‖ * ‖d‖ < ε := by
    calc
      ‖d‖ * ‖z‖ + ‖z‖ * ‖d‖ + ‖d‖ * ‖d‖ ≤ (2 * ‖z‖ + 1) * ‖d‖ := by linarith [hd_sq]
      _ ≤ (2 * ‖z‖ + 2) * ‖d‖ := by nlinarith [norm_nonneg d]
      _ < (2 * ‖z‖ + 2) * δ := mul_lt_mul_of_pos_left hd_lt (by positivity)
      _ ≤ ε := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * ‖z‖ + 2)).mp (min_le_right _ _)
  exact hnorm_bound.trans_lt hfinal

/-- Under the base property, $\bigcup_n \Sigma_2^{(n)}$ is norm-dense in
$\mathcal{P}_+(\mathcal{A})$, i.e., $\overline{\bigcup_n \Sigma_2^{(n)}} =
\mathcal{P}_+(\mathcal{A})$. -/
theorem HasBaseProperty.closure_iUnion_levelSosCone_eq_posCone {γ : ℕ → A}
    (hγ : HasBaseProperty γ) :
    closure (⋃ n : ℕ, levelSosCone γ n) = posCone A := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_posCone
    exact Set.iUnion_subset (levelSosCone_subset_posCone γ)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hγ.exists_levelSosCone_norm_sub_lt hx hε
    obtain ⟨s, hs, hdist⟩ := hn₀ n₀ le_rfl
    refine ⟨s, Set.mem_iUnion.mpr ⟨n₀, hs⟩, ?_⟩
    rwa [dist_comm, dist_eq_norm]

/-- For continuous linear functionals on $\mathcal{A}$, membership in the positive dual cone
$\mathcal{P}_+(\mathcal{A})^*$ is equivalent to membership in $\bigcap_n (\Sigma_2^{(n)})^*$
whenever $(\gamma_k)$ has the base property. -/
theorem dualPosCone_eq_iInter_levelSosDualCone_continuous {γ : ℕ → A}
    (hγ : HasBaseProperty γ) {ω : A →L[ℂ] ℂ} :
    (ω : A →ₗ[ℂ] ℂ) ∈ dualPosCone A ↔
      ∀ n : ℕ, (ω : A →ₗ[ℂ] ℂ) ∈ sosDualCone (fun i : Fin (n + 1) ↦ γ i) := by
  constructor
  · intro hω n
    exact dualPosCone_subset_sosDualCone (fun i : Fin (n + 1) ↦ γ i) hω
  · intro hω
    rw [mem_dualPosCone_iff_forall_nonneg]
    intro a ha
    have ha' : a ∈ closure (⋃ n : ℕ, levelSosCone γ n) := by
      rw [hγ.closure_iUnion_levelSosCone_eq_posCone]
      exact mem_posCone_iff.mpr ha
    have hclosed : IsClosed {x : A | 0 ≤ ω x} :=
      isClosed_Ici.preimage ω.continuous
    have hsub : (⋃ n : ℕ, levelSosCone γ n) ⊆ {x : A | 0 ≤ ω x} := by
      refine Set.iUnion_subset fun n x hx ↦ ?_
      rw [levelSosCone_def] at hx
      exact (mem_sosDualCone_iff.mp (hω n)) x hx
    exact hclosed.closure_subset_iff.mpr hsub ha'

end BasePropertyOrdered

namespace Program

section LevelRelaxBasic

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {ι : Type*} (P : Program A ι)

/-- The $n$-th level relaxation value $c^n$ for a sequence $\gamma : \mathbb{N} \to \mathcal{A}$
(using the prefix $(\gamma_0, \dots, \gamma_n)$). -/
noncomputable def levelRelaxVal (γ : ℕ → A) (n : ℕ) : EReal :=
  P.relaxVal (fun i : Fin (n + 1) ↦ γ i)

/-- Definitional formula for `Program.levelRelaxVal`. -/
lemma levelRelaxVal_def (γ : ℕ → A) (n : ℕ) :
    P.levelRelaxVal γ n = P.relaxVal (fun i : Fin (n + 1) ↦ γ i) := by rfl

/-- The level relaxations are monotonically non-decreasing: $c^m \le c^n$ for $m \le n$. -/
theorem monotone_levelRelaxVal (γ : ℕ → A) : Monotone (P.levelRelaxVal γ) :=
  fun _ _ hmn ↦ P.relaxVal_mono (levelSpan_mono γ hmn)

/-- Every level relaxation bounds the true optimal value from below: $c^n \le c^*$. -/
theorem levelRelaxVal_le_val [PartialOrder A] [StarOrderedRing A] (γ : ℕ → A) (n : ℕ) :
    P.levelRelaxVal γ n ≤ P.val :=
  P.relaxVal_le_val (fun i : Fin (n + 1) ↦ γ i)

end LevelRelaxBasic

section LevelDualBasic

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {ι : Type*} [Fintype ι] (P : Program A ι)

/-- The dual affine map $L : (\iota \to \mathbb{R}) \to \mathcal{A}$,
$L(\mu) = F_0 - \sum_i \mu_i F_i$ (corresponding to primal constraints $\omega(F_i) \le f_i$
with multipliers $\mu_i \le 0$). -/
def dualAffineMap (μ : ι → ℝ) : A :=
  P.obj - ∑ i, (μ i : ℂ) • P.constr i

/-- Definitional formula for `Program.dualAffineMap`. -/
lemma dualAffineMap_def (μ : ι → ℝ) :
    P.dualAffineMap μ = P.obj - ∑ i, (μ i : ℂ) • P.constr i := by rfl

/-- The dual affine map $L$ is continuous. -/
theorem continuous_dualAffineMap : Continuous P.dualAffineMap := by
  unfold dualAffineMap
  fun_prop

/-- The $n$-th level dual feasible set $\Omega^{(n)} = \{\mu \le 0 \mid L(\mu) \in
\Sigma_2^{(n)}\}$. -/
def levelDualFeasible (γ : ℕ → A) (n : ℕ) : Set (ι → ℝ) :=
  {μ : ι → ℝ | (∀ i, μ i ≤ 0) ∧ P.dualAffineMap μ ∈ levelSosCone γ n}

/-- Definitional formula for `Program.levelDualFeasible`. -/
lemma levelDualFeasible_def (γ : ℕ → A) (n : ℕ) :
    P.levelDualFeasible γ n =
      {μ : ι → ℝ | (∀ i, μ i ≤ 0) ∧ P.dualAffineMap μ ∈ levelSosCone γ n} := by rfl

/-- Membership in `Program.levelDualFeasible`. -/
@[grind =]
lemma mem_levelDualFeasible_iff {γ : ℕ → A} {n : ℕ} {μ : ι → ℝ} :
    μ ∈ P.levelDualFeasible γ n ↔
      (∀ i, μ i ≤ 0) ∧ P.dualAffineMap μ ∈ levelSosCone γ n := by rfl

/-- The level dual feasible sets form an ascending chain. -/
theorem levelDualFeasible_mono (γ : ℕ → A) : Monotone (P.levelDualFeasible γ) :=
  fun _ _ hmn _ ⟨hμ, hL⟩ ↦ ⟨hμ, levelSosCone_mono γ hmn hL⟩

/-- The $n$-th level dual optimal value:
$\sup \{\sum_i f_i \mu_i \mid \mu \in \Omega^{(n)}\} \in [-\infty, \infty]$. -/
noncomputable def levelDualVal (γ : ℕ → A) (n : ℕ) : EReal :=
  sSup ((fun μ : ι → ℝ ↦ ((∑ i, P.rhs i * μ i : ℝ) : EReal)) '' P.levelDualFeasible γ n)

/-- Definitional formula for `Program.levelDualVal`. -/
lemma levelDualVal_def (γ : ℕ → A) (n : ℕ) :
    P.levelDualVal γ n =
      sSup ((fun μ : ι → ℝ ↦ ((∑ i, P.rhs i * μ i : ℝ) : EReal)) ''
        P.levelDualFeasible γ n) := by rfl

/-- Level weak duality: for every level $n$, `P.levelDualVal γ n ≤ P.levelRelaxVal γ n`. -/
theorem levelDualVal_le_levelRelaxVal (γ : ℕ → A) (n : ℕ) :
    P.levelDualVal γ n ≤ P.levelRelaxVal γ n := by
  rw [levelDualVal_def, levelRelaxVal_def, relaxVal_def]
  refine sSup_le ?_
  rintro _ ⟨μ, ⟨hμ, hL⟩, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨hω, hle⟩, rfl⟩
  have hpos : 0 ≤ ω (P.dualAffineMap μ) := (mem_sosDualCone_iff.mp hω) _ hL
  have hre : 0 ≤ (ω (P.dualAffineMap μ)).re := (Complex.nonneg_iff.mp hpos).1
  rw [dualAffineMap_def, map_sub, map_sum, Complex.sub_re, Complex.re_sum] at hre
  have hterm : ∀ i, (ω ((μ i : ℂ) • P.constr i)).re = μ i * (ω (P.constr i)).re := fun i ↦ by
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [hterm] at hre
  have hsum : ∑ i, P.rhs i * μ i ≤ ∑ i, μ i * (ω (P.constr i)).re := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (P.rhs i) (μ i)]
    exact mul_le_mul_of_nonpos_left (hle i) (hμ i)
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Monotonicity of level dual values. -/
theorem monotone_levelDualVal (γ : ℕ → A) : Monotone (P.levelDualVal γ) := by
  intro m n hmn
  rw [levelDualVal_def, levelDualVal_def]
  exact sSup_le_sSup (Set.image_mono (P.levelDualFeasible_mono γ hmn))

/-- The supremum of the level dual values equals the supremum of the dual objective over
$\bigcup_n \Omega^{(n)}$. -/
theorem iSup_levelDualVal_eq_sSup_iUnion (γ : ℕ → A) :
    (⨆ n : ℕ, P.levelDualVal γ n) =
      sSup ((fun μ : ι → ℝ ↦ ((∑ i, P.rhs i * μ i : ℝ) : EReal)) ''
        ⋃ n : ℕ, P.levelDualFeasible γ n) := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    rw [levelDualVal_def]
    exact sSup_le_sSup (Set.image_mono (Set.subset_iUnion _ n))
  · refine sSup_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hμ
    refine le_trans ?_ (le_iSup (P.levelDualVal γ) n)
    rw [levelDualVal_def]
    exact le_sSup ⟨μ, hn, rfl⟩

end LevelDualBasic

section ConvergenceOrdered

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] (P : Program A ι)

/-- Every level dual feasible set is contained in the full dual feasible set `P.dualFeasible`. -/
theorem levelDualFeasible_subset_dualFeasible (γ : ℕ → A) (n : ℕ) :
    P.levelDualFeasible γ n ⊆ P.dualFeasible := by
  intro μ hμ
  rw [P.mem_levelDualFeasible_iff, P.dualAffineMap_def] at hμ
  exact P.mem_dualFeasible_iff.mpr ⟨hμ.1, levelSosCone_subset_posCone γ n hμ.2⟩

/-- Every level dual value bounds the full dual value from below. -/
theorem levelDualVal_le_dualVal (γ : ℕ → A) (n : ℕ) :
    P.levelDualVal γ n ≤ P.dualVal := by
  rw [levelDualVal_def, dualVal_def]
  exact sSup_le_sSup (Set.image_mono (P.levelDualFeasible_subset_dualFeasible γ n))

/-- **Convergence of the relaxation hierarchy (density criterion)**:
If strong duality holds at every level ($c^n = d^n$) and for the full program ($c^* = d^*$),
and the union of level dual feasible sets $\bigcup_n \Omega^{(n)}$ is dense in $\Omega$
(i.e. $\Omega \subseteq \overline{\bigcup_n \Omega^{(n)}}$), then the monotone sequence of
relaxation values converges to the true optimal value: $c^n \to c^*$ in `EReal`. -/
theorem tendsto_levelRelaxVal_of_dense_dualFeasible (γ : ℕ → A)
    (hstrong_level : ∀ n, P.levelRelaxVal γ n = P.levelDualVal γ n)
    (hstrong : P.val = P.dualVal)
    (hdense : P.dualFeasible ⊆ closure (⋃ n : ℕ, P.levelDualFeasible γ n)) :
    Tendsto (P.levelRelaxVal γ) atTop (𝓝 P.val) := by
  have hsup : (⨆ n : ℕ, P.levelRelaxVal γ n) = P.val := by
    apply le_antisymm
    · exact iSup_le (P.levelRelaxVal_le_val γ)
    · rw [hstrong, dualVal_def]
      simp_rw [hstrong_level]
      rw [P.iSup_levelDualVal_eq_sSup_iUnion γ]
      refine sSup_le ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hμcl : μ ∈ closure (⋃ n : ℕ, P.levelDualFeasible γ n) := hdense hμ
      have hcont : Continuous (fun ν : ι → ℝ ↦ ((∑ i, P.rhs i * ν i : ℝ) : EReal)) := by
        refine EReal.continuous_coe_iff.mpr ?_
        fun_prop
      have hmem_cl : ((∑ i, P.rhs i * μ i : ℝ) : EReal) ∈
          closure ((fun ν : ι → ℝ ↦ ((∑ i, P.rhs i * ν i : ℝ) : EReal)) ''
            ⋃ n : ℕ, P.levelDualFeasible γ n) :=
        image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hμcl)
      have hle_cl : ∀ x ∈ closure ((fun ν : ι → ℝ ↦ ((∑ i, P.rhs i * ν i : ℝ) : EReal)) ''
          ⋃ n : ℕ, P.levelDualFeasible γ n),
          x ≤ sSup ((fun ν : ι → ℝ ↦ ((∑ i, P.rhs i * ν i : ℝ) : EReal)) ''
            ⋃ n : ℕ, P.levelDualFeasible γ n) := by
        intro x hx
        exact isClosed_Iic.closure_subset_iff.mpr (fun y hy ↦ le_sSup hy) hx
      exact hle_cl _ hmem_cl
  rw [← hsup]
  exact tendsto_atTop_iSup (P.monotone_levelRelaxVal γ)

/-- Finite-valued form of convergence: when $c^* = (c_0 : \mathrm{EReal})$ is finite and
$c^n = (c_n : \mathrm{EReal})$ for all $n$, under the hypotheses of
`tendsto_levelRelaxVal_of_dense_dualFeasible`, $|c_0 - c_n| \to 0$ as $n \to \infty$. -/
theorem tendsto_abs_sub_of_dense_dualFeasible (γ : ℕ → A)
    {cStar : ℝ} {cLevel : ℕ → ℝ}
    (hcStar : P.val = (cStar : EReal))
    (hcLevel : ∀ n, P.levelRelaxVal γ n = (cLevel n : EReal))
    (hstrong_level : ∀ n, P.levelRelaxVal γ n = P.levelDualVal γ n)
    (hstrong : P.val = P.dualVal)
    (hdense : P.dualFeasible ⊆ closure (⋃ n : ℕ, P.levelDualFeasible γ n)) :
    Tendsto (fun n ↦ |cStar - cLevel n|) atTop (𝓝 0) := by
  have ht := P.tendsto_levelRelaxVal_of_dense_dualFeasible γ hstrong_level hstrong hdense
  have hfun : P.levelRelaxVal γ = fun n ↦ (cLevel n : EReal) := funext hcLevel
  rw [hfun, hcStar] at ht
  have htR : Tendsto cLevel atTop (𝓝 cStar) := EReal.tendsto_coe.mp ht
  have hsub : Tendsto (fun n ↦ cStar - cLevel n) atTop (𝓝 (cStar - cStar)) :=
    tendsto_const_nhds.sub htR
  have habs := hsub.abs
  simpa only [sub_self, abs_zero] using habs

end ConvergenceOrdered

end Program

end PaperLib.Optimization.CStarSDP
