module

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.FixedPoint.PresicSequence

/-!
# Multi-Step Comparison Contractions and Generalized Matkowski Fixed Points

This module develops finite supremum closure of Matkowski–Rus comparison functions, multi-step
$\varphi$-contractions (generalized Matkowski contractions of order $m$) on pseudometric spaces,
concrete nonlinear non-Banach witnesses and projection counterexamples on $\mathbb{R}$, and the
Mihail–Miculescu / Strobin–Swaczyna multi-step fixed-point and iterative convergence theorem with
explicit block error bounds.

## Main declarations

- `IsComparisonFunction.sup`, `IsComparisonFunction.max`, `supComparison`,
  `IsComparisonFunction.supComparison`: closure of Matkowski–Rus comparison functions under binary
  and nonempty finite suprema.
- `IsMultiStepPhiContraction`, `IsGenMatkowskiContraction`, `absDivMultiStepMap`,
  `evalZeroMultiStepMap`: multi-step $\varphi$-contractions and generalized Matkowski contractions
  of order $m$ on pseudometric spaces, together with nonlinear non-Banach positive and projection
  negative witnesses on $\mathbb{R}$.
- `IsMultiStepPhiContraction.existsUnique_isPresicFixedPoint`,
  `IsMultiStepPhiContraction.fixedPoint`, `IsMultiStepPhiContraction.tendsto_presicSeq`,
  `IsMultiStepPhiContraction.dist_presicSeq_fixedPoint_le`: multi-step fixed-point existence,
  uniqueness, and global $m$-step iterative convergence with block error bounds.
-/

@[expose] public section

section ComparisonSupremumClosure

open Set Filter
open scoped Topology

/-- Every Matkowski–Rus comparison function is right-continuous at $0$ on $[0, \infty)$. -/
theorem IsComparisonFunction.continuousWithinAt_zero {φ : ℝ → ℝ}
    (hφ : IsComparisonFunction φ) : ContinuousWithinAt φ (Ici 0) 0 := by
  rw [ContinuousWithinAt, hφ.map_zero]
  exact hφ.tendsto_nhdsWithin_zero

private lemma exists_gt_apply_le_of_isComparisonFunction {φ : ℝ → ℝ}
    (hφ : IsComparisonFunction φ) {L : ℝ} (hL : 0 < L) :
    ∃ s > L, φ s ≤ L := by
  by_contra h_all
  push Not at h_all
  have hiter : ∀ k : ℕ, L < (φ^[k]) (L + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact h_all _ ih
  have hle : L ≤ 0 :=
    ge_of_tendsto (hφ.tendsto_iterate_of_pos (t := L + 1) (by linarith))
      (Eventually.of_forall fun k ↦ (hiter k).le)
  linarith

/-- Binary pointwise supremum closure: if $\varphi_1, \varphi_2$ are Matkowski–Rus comparison
functions, then $\varphi_1 \sqcup \varphi_2$ is a Matkowski–Rus comparison function. -/
theorem IsComparisonFunction.sup {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsComparisonFunction φ₁)
    (h₂ : IsComparisonFunction φ₂) : IsComparisonFunction (φ₁ ⊔ φ₂) := by
  let ψ : ℝ → ℝ := φ₁ ⊔ φ₂
  have h₁_mono := h₁.monotoneOn
  have h₂_mono := h₂.monotoneOn
  have hmaps : MapsTo ψ (Ici 0) (Ici 0) :=
    fun t ht ↦ le_max_of_le_left (h₁.apply_nonneg ht)
  have hmono : MonotoneOn ψ (Ici 0) :=
    fun x hx y hy hxy ↦ max_le_max (h₁_mono hx hy hxy) (h₂_mono hx hy hxy)
  refine isComparisonFunction_iff.mpr ⟨hmaps, hmono, fun t ht ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ (ψ^[n]) t
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ (hmaps.iterate n) ht.le
  have hψ_le : ∀ s ≥ 0, ψ s ≤ s :=
    fun s hs ↦ max_le (h₁.apply_le_self hs) (h₂.apply_le_self hs)
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact hψ_le (u n) (hu_nonneg n)
  have hbdd : BddBelow (range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nonneg n⟩
  have htend : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hbdd
  suffices hL0 : (⨅ n, u n) = 0 by exact hL0 ▸ htend
  set L : ℝ := ⨅ n, u n
  have hL_nonneg : 0 ≤ L := le_ciInf hu_nonneg
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  obtain ⟨s₁, hs₁_gt, hs₁_le⟩ := exists_gt_apply_le_of_isComparisonFunction h₁ hL_pos
  obtain ⟨s₂, hs₂_gt, hs₂_le⟩ := exists_gt_apply_le_of_isComparisonFunction h₂ hL_pos
  let s : ℝ := min s₁ s₂
  have hs_gt : L < s := lt_min hs₁_gt hs₂_gt
  have hs_nonneg : 0 ≤ s := by linarith
  have hs₁_nonneg : 0 ≤ s₁ := (hL_pos.trans hs₁_gt).le
  have hs₂_nonneg : 0 ≤ s₂ := (hL_pos.trans hs₂_gt).le
  have hψ_s : ψ s ≤ L := max_le
    ((h₁_mono hs_nonneg hs₁_nonneg (min_le_left s₁ s₂)).trans hs₁_le)
    ((h₂_mono hs_nonneg hs₂_nonneg (min_le_right s₁ s₂)).trans hs₂_le)
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hs_gt)).exists
  have huN1_le : u (N + 1) ≤ L := by
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact (hmono (hu_nonneg N) hs_nonneg (le_of_lt hN)).trans hψ_s
  have huN1_eq : u (N + 1) = L := le_antisymm huN1_le (ciInf_le hbdd (N + 1))
  have huN2_lt : u (N + 1 + 1) < L := by
    have hstep : u (N + 1 + 1) = ψ (u (N + 1)) := Function.iterate_succ_apply' ψ (N + 1) t
    rw [hstep, huN1_eq]
    exact max_lt (h₁.apply_lt_self hL_pos) (h₂.apply_lt_self hL_pos)
  exact lt_irrefl L (lt_of_le_of_lt (ciInf_le hbdd (N + 1 + 1)) huN2_lt)

/-- If $\varphi_1, \varphi_2$ are Matkowski–Rus comparison functions, then the pointwise maximum
$t \mapsto \max(\varphi_1(t), \varphi_2(t))$ is a Matkowski–Rus comparison function. -/
theorem IsComparisonFunction.max {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsComparisonFunction φ₁)
    (h₂ : IsComparisonFunction φ₂) : IsComparisonFunction (fun t ↦ max (φ₁ t) (φ₂ t)) :=
  h₁.sup h₂

/-- Closure of `IsComparisonFunction` under nonempty `Finset.sup'`. -/
theorem IsComparisonFunction.finsetSup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i ∈ s, IsComparisonFunction (φ i)) :
    IsComparisonFunction (fun t ↦ s.sup' hs (fun i ↦ φ i t)) := by
  have heq : (fun t ↦ s.sup' hs (fun i ↦ φ i t)) = s.sup' hs φ :=
    funext fun t ↦ (Finset.sup'_apply hs φ t).symm
  rw [heq]
  exact Finset.sup'_induction (p := IsComparisonFunction) hs φ
    (fun _ hf _ hg ↦ hf.sup hg) hφ

/-- Pointwise finite supremum $\Phi(t) = \max_{i \in \iota} \varphi_i(t)$ of a nonempty finite
family of real functions $\varphi : \iota \to \mathbb{R} \to \mathbb{R}$ indexed by a nonempty
finite type $\iota$. -/
noncomputable def supComparison {ι : Type*} [Finite ι] [Nonempty ι]
    (φ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  have : Fintype ι := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t)

/-- Unfolding identity for `supComparison φ`. -/
lemma supComparison_def {ι : Type*} [Finite ι] [Nonempty ι] (φ : ι → ℝ → ℝ) :
    supComparison φ = fun t ↦
      have : Fintype ι := Fintype.ofFinite ι
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t) := rfl

/-- Over a `Fintype` index set, `supComparison φ t` equals `Finset.univ.sup'`. -/
lemma supComparison_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (φ : ι → ℝ → ℝ) (t : ℝ) :
    supComparison φ t = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t) := by
  rw [supComparison]
  exact le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' (fun j ↦ φ j t) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦
      Finset.le_sup' (fun j ↦ φ j t) (@Finset.mem_univ ι (Fintype.ofFinite ι) i))

/-- Each member $\varphi_i(t)$ is bounded above by `supComparison φ t`. -/
lemma le_supComparison {ι : Type*} [Finite ι] [Nonempty ι] (φ : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    φ i t ≤ supComparison φ t := by
  cases nonempty_fintype ι
  rw [supComparison_eq_sup']
  exact Finset.le_sup' (fun j ↦ φ j t) (Finset.mem_univ i)

/-- `supComparison φ t ≤ c` holds if and only if $\varphi_i(t) \le c$ for every $i$. -/
lemma supComparison_le_iff {ι : Type*} [Finite ι] [Nonempty ι] {φ : ι → ℝ → ℝ} {t c : ℝ} :
    supComparison φ t ≤ c ↔ ∀ i, φ i t ≤ c := by
  cases nonempty_fintype ι
  simp [supComparison_eq_sup']

/-- Evaluation of `supComparison φ t` as the supremum of the range `fun i ↦ φ i t`. -/
@[simp, grind =]
lemma supComparison_apply {ι : Type*} [Finite ι] [Nonempty ι] (φ : ι → ℝ → ℝ) (t : ℝ) :
    supComparison φ t = sSup (Set.range fun i ↦ φ i t) := by
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
  · rw [supComparison_le_iff]
    exact fun i ↦ le_csSup (Set.Finite.bddAbove (Set.finite_range _)) (Set.mem_range_self i)
  · rintro _ ⟨i, rfl⟩
    exact le_supComparison φ i t

/-- Pointwise monotonicity of `supComparison` with respect to the family of functions. -/
lemma supComparison_mono {ι : Type*} [Finite ι] [Nonempty ι] {φ ψ : ι → ℝ → ℝ} {t : ℝ}
    (h : ∀ i, φ i t ≤ ψ i t) : supComparison φ t ≤ supComparison ψ t :=
  supComparison_le_iff.mpr fun i ↦ (h i).trans (le_supComparison ψ i t)

/-- The finite supremum of a constant family of functions equals that function. -/
lemma supComparison_const {ι : Type*} [Finite ι] [Nonempty ι] (φ₀ : ℝ → ℝ) (t : ℝ) :
    supComparison (fun _ : ι ↦ φ₀) t = φ₀ t := by
  simp

/-- Nonempty finite supremum closure: if $(\varphi_i)_{i \in \iota}$ is a nonempty finite family of
Matkowski–Rus comparison functions, then `supComparison` of $\varphi$ is a Matkowski–Rus comparison
function. -/
theorem IsComparisonFunction.supComparison {ι : Type*} [Finite ι] [Nonempty ι]
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsComparisonFunction (φ i)) :
    IsComparisonFunction (_root_.supComparison φ) := by
  cases nonempty_fintype ι
  have heq : _root_.supComparison φ =
      fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t) :=
    funext fun t ↦ supComparison_eq_sup' φ t
  rw [heq]
  exact IsComparisonFunction.finsetSup' Finset.univ_nonempty fun i _ ↦ hφ i

end ComparisonSupremumClosure

section MultiStepPhiContractions

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] {m : ℕ}

/-- An operator $T : (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space $X$ is a *multi-step
$\varphi$-contraction* (or *generalized Matkowski $\varphi$-contraction of order $m$*) if $\varphi$
is a Matkowski–Rus comparison function and $d(T(x), T(y)) \le \varphi(d(x, y))$ for all tuples
$x, y : \mathrm{Fin}\,m \to X$ equipped with the supremum pseudometric. -/
def IsMultiStepPhiContraction (φ : ℝ → ℝ) (T : (Fin m → X) → X) : Prop :=
  IsComparisonFunction φ ∧ ∀ x y : Fin m → X, dist (T x) (T y) ≤ φ (dist x y)

/-- Unfolding identity for `IsMultiStepPhiContraction φ T`. -/
lemma isMultiStepPhiContraction_def (φ : ℝ → ℝ) (T : (Fin m → X) → X) :
    IsMultiStepPhiContraction φ T =
      (IsComparisonFunction φ ∧ ∀ x y : Fin m → X, dist (T x) (T y) ≤ φ (dist x y)) := rfl

/-- Unfolding characterization of `IsMultiStepPhiContraction φ T`. -/
@[grind =]
lemma isMultiStepPhiContraction_iff {φ : ℝ → ℝ} {T : (Fin m → X) → X} :
    IsMultiStepPhiContraction φ T ↔
      IsComparisonFunction φ ∧ ∀ x y : Fin m → X, dist (T x) (T y) ≤ φ (dist x y) := Iff.rfl

/-- An operator $T : (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space $X$ is a *generalized
Matkowski contraction of order $m$* if it is a multi-step $\varphi$-contraction with respect to at
least one Matkowski–Rus comparison function $\varphi$. -/
def IsGenMatkowskiContraction (T : (Fin m → X) → X) : Prop :=
  ∃ φ, IsMultiStepPhiContraction φ T

/-- Unfolding identity for `IsGenMatkowskiContraction T`. -/
lemma isGenMatkowskiContraction_def (T : (Fin m → X) → X) :
    IsGenMatkowskiContraction T = (∃ φ, IsMultiStepPhiContraction φ T) := rfl

/-- Unfolding characterization of `IsGenMatkowskiContraction T`. -/
@[grind =]
lemma isGenMatkowskiContraction_iff {T : (Fin m → X) → X} :
    IsGenMatkowskiContraction T ↔ ∃ φ, IsMultiStepPhiContraction φ T := Iff.rfl

/-- The control function $\varphi$ of a multi-step $\varphi$-contraction is a Matkowski–Rus
comparison function. -/
lemma IsMultiStepPhiContraction.isComparisonFunction {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) : IsComparisonFunction φ := hT.1

/-- Distance contraction bound $d(T(x), T(y)) \le \varphi(d(x, y))$ for a multi-step
$\varphi$-contraction. -/
lemma IsMultiStepPhiContraction.dist_le {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) (x y : Fin m → X) :
    dist (T x) (T y) ≤ φ (dist x y) := hT.2 x y

/-- Every multi-step $\varphi$-contraction witnesses `IsGenMatkowskiContraction`. -/
theorem IsMultiStepPhiContraction.isGenMatkowskiContraction {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) : IsGenMatkowskiContraction T :=
  isGenMatkowskiContraction_iff.mpr ⟨φ, hT⟩

/-- Comparison-function monotonicity: if $T$ is a multi-step $\varphi$-contraction, $\psi$ is a
comparison function, and $\varphi(t) \le \psi(t)$ for all $t \ge 0$, then $T$ is a multi-step
$\psi$-contraction. -/
theorem IsMultiStepPhiContraction.mono {φ ψ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) (hψ : IsComparisonFunction ψ)
    (hle : ∀ t ≥ 0, φ t ≤ ψ t) : IsMultiStepPhiContraction ψ T :=
  ⟨hψ, fun x y ↦ (hT.dist_le x y).trans (hle (dist x y) dist_nonneg)⟩

/-- On a nonempty finite product $\mathrm{Fin}\,m \to X$ ($m \ge 1$) of a pseudometric space $X$,
the supremum pseudometric equals the finite maximum $\max_{i \in \mathrm{Fin}\,m} d(x_i, y_i)$. -/
theorem dist_fin_pi_eq_sup' [NeZero m] (x y : Fin m → X) :
    dist x y = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ dist (x i) (y i)) := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (le_trans dist_nonneg (Finset.le_sup'
      (fun i : Fin m ↦ dist (x i) (y i)) (Finset.mem_univ 0)))]
    exact fun i ↦ Finset.le_sup' (fun j : Fin m ↦ dist (x j) (y j)) (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ dist_le_pi_dist x y i

/-- For $m \ge 1$, `IsMultiStepPhiContraction` is equivalent to the explicit coordinate-maximum
contraction inequality $d(T(x), T(y)) \le \varphi(\max_{i \in \mathrm{Fin}\,m} d(x_i, y_i))$. -/
theorem isMultiStepPhiContraction_iff_sup' [NeZero m] {φ : ℝ → ℝ} {T : (Fin m → X) → X} :
    IsMultiStepPhiContraction φ T ↔
      IsComparisonFunction φ ∧ ∀ x y : Fin m → X,
        dist (T x) (T y) ≤
          φ (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ dist (x i) (y i))) := by
  simp_rw [isMultiStepPhiContraction_iff, ← dist_fin_pi_eq_sup']

/-- Coordinatewise contraction bound: if $d(x_i, y_i) \le r$ ($r \ge 0$) for every coordinate $i$,
then $d(T(x), T(y)) \le \varphi(r)$. -/
lemma IsMultiStepPhiContraction.dist_le_of_forall_dist_le {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) {x y : Fin m → X} {r : ℝ} (hr : 0 ≤ r)
    (hxy : ∀ i : Fin m, dist (x i) (y i) ≤ r) : dist (T x) (T y) ≤ φ r :=
  (hT.dist_le x y).trans
    (hT.isComparisonFunction.monotoneOn dist_nonneg hr ((dist_pi_le_iff hr).mpr hxy))

/-- Every multi-step $\varphi$-contraction $T : (\mathrm{Fin}\,m \to X) \to X$ is nonexpansive:
$d(T(x), T(y)) \le d(x, y)$ for all tuples $x, y : \mathrm{Fin}\,m \to X$. -/
theorem IsMultiStepPhiContraction.dist_le_dist {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) (x y : Fin m → X) :
    dist (T x) (T y) ≤ dist x y :=
  (hT.dist_le x y).trans (hT.isComparisonFunction.apply_le_self dist_nonneg)

/-- Every multi-step $\varphi$-contraction is $1$-Lipschitz with respect to the supremum
pseudometric on $\mathrm{Fin}\,m \to X$. -/
theorem IsMultiStepPhiContraction.lipschitzWith_one {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) : LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using hT.dist_le_dist x y

/-- Every multi-step $\varphi$-contraction is uniformly continuous on $\mathrm{Fin}\,m \to X$. -/
theorem IsMultiStepPhiContraction.uniformContinuous {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) : UniformContinuous T :=
  hT.lipschitzWith_one.uniformContinuous

/-- Every multi-step $\varphi$-contraction is continuous on $\mathrm{Fin}\,m \to X$. -/
theorem IsMultiStepPhiContraction.continuous {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- Every generalized Matkowski contraction of order $m$ is uniformly continuous on
$\mathrm{Fin}\,m \to X$. -/
theorem IsGenMatkowskiContraction.uniformContinuous {T : (Fin m → X) → X}
    (hT : IsGenMatkowskiContraction T) : UniformContinuous T :=
  let ⟨_, hφ⟩ := isGenMatkowskiContraction_iff.mp hT
  hφ.uniformContinuous

/-- Every generalized Matkowski contraction of order $m$ is continuous on
$\mathrm{Fin}\,m \to X$. -/
theorem IsGenMatkowskiContraction.continuous {T : (Fin m → X) → X}
    (hT : IsGenMatkowskiContraction T) : Continuous T :=
  let ⟨_, hφ⟩ := isGenMatkowskiContraction_iff.mp hT
  hφ.continuous

/-- **Diagonal Reduction**: if $T : (\mathrm{Fin}\,m \to X) \to X$ is a multi-step
$\varphi$-contraction, then its diagonal self-map `presicDiag` $x \mapsto T(x, \dots, x)$ is a
Matkowski $\varphi$-contraction on $X$. -/
theorem IsMultiStepPhiContraction.isPhiContraction_presicDiag {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) : IsPhiContraction φ (presicDiag T) := by
  refine isPhiContraction_iff.mpr ⟨hT.isComparisonFunction, fun x y ↦ ?_⟩
  rw [presicDiag_apply, presicDiag_apply]
  exact hT.dist_le_of_forall_dist_le dist_nonneg fun _ ↦ le_rfl

/-- Generalized Banach contraction specialization: if $0 \le q < 1$ and
$d(T(x), T(y)) \le q \, d(x, y)$ for all $x, y : \mathrm{Fin}\,m \to X$, then $T$ is a multi-step
$\varphi$-contraction with linear comparison function $t \mapsto q t$. -/
theorem isMultiStepPhiContraction_const_mul_of_dist_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {T : (Fin m → X) → X} (hT : ∀ x y : Fin m → X, dist (T x) (T y) ≤ q * dist x y) :
    IsMultiStepPhiContraction (fun t ↦ q * t) T :=
  ⟨isComparisonFunction_const_mul hq0 hq1, hT⟩

/-- Every $q$-Lipschitz map $T : (\mathrm{Fin}\,m \to X) \to X$ with $q < 1$ is a multi-step
$\varphi$-contraction with comparison function $t \mapsto q t$. -/
theorem _root_.LipschitzWith.isMultiStepPhiContraction {q : ℝ≥0} {T : (Fin m → X) → X}
    (hT : LipschitzWith q T) (hq : q < 1) :
    IsMultiStepPhiContraction (fun t ↦ (q : ℝ) * t) T :=
  isMultiStepPhiContraction_const_mul_of_dist_le q.coe_nonneg (by exact_mod_cast hq) hT.dist_le_mul

/-- Every $q$-Lipschitz map $T : (\mathrm{Fin}\,m \to X) \to X$ with $q < 1$ is a generalized
Matkowski contraction of order $m$. -/
theorem _root_.LipschitzWith.isGenMatkowskiContraction {q : ℝ≥0} {T : (Fin m → X) → X}
    (hT : LipschitzWith q T) (hq : q < 1) :
    IsGenMatkowskiContraction T :=
  (hT.isMultiStepPhiContraction hq).isGenMatkowskiContraction

/-- **Bridge to $m = 1$**: an operator $T : (\mathrm{Fin}\,1 \to X) \to X$ is a multi-step
$\varphi$-contraction if and only if its diagonal map `presicDiag` is a Matkowski
$\varphi$-contraction on $X$. -/
theorem isMultiStepPhiContraction_one_iff {φ : ℝ → ℝ} {T : (Fin 1 → X) → X} :
    IsMultiStepPhiContraction φ T ↔ IsPhiContraction φ (presicDiag T) := by
  refine ⟨fun hT ↦ hT.isPhiContraction_presicDiag, fun hdiag ↦ ?_⟩
  rw [isPhiContraction_iff] at hdiag
  refine ⟨hdiag.1, fun x y ↦ ?_⟩
  have hx : T x = presicDiag T (x 0) := by
    rw [presicDiag_apply]
    exact congrArg T (funext fun i ↦ by rw [Fin.eq_zero i])
  have hy : T y = presicDiag T (y 0) := by
    rw [presicDiag_apply]
    exact congrArg T (funext fun i ↦ by rw [Fin.eq_zero i])
  have hdist : dist (x 0) (y 0) = dist x y := by
    refine le_antisymm (dist_le_pi_dist x y 0)
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_)
    rw [Fin.eq_zero i]
  rw [hx, hy, ← hdist]
  exact hdiag.2 (x 0) (y 0)

/-- A self-map $f : X \to X$ is a Matkowski $\varphi$-contraction if and only if its $1$-ary lift
$u \mapsto f(u_0)$ is a $1$-step $\varphi$-contraction. -/
theorem isPhiContraction_iff_isMultiStepPhiContraction_one {φ : ℝ → ℝ} {f : X → X} :
    IsPhiContraction φ f ↔ IsMultiStepPhiContraction φ (fun u : Fin 1 → X ↦ f (u 0)) := by
  rw [isMultiStepPhiContraction_one_iff]
  have hdiag : presicDiag (fun u : Fin 1 → X ↦ f (u 0)) = f := funext fun _ ↦ presicDiag_apply _ _
  rw [hdiag]

/-- For $m = 1$, `IsGenMatkowskiContraction` holds if and only if `presicDiag` is a Matkowski
$\varphi$-contraction for some comparison function $\varphi$. -/
theorem isGenMatkowskiContraction_one_iff {T : (Fin 1 → X) → X} :
    IsGenMatkowskiContraction T ↔ ∃ φ, IsPhiContraction φ (presicDiag T) :=
  exists_congr fun _ ↦ isMultiStepPhiContraction_one_iff

end MultiStepPhiContractions

section MultiStepWitnesses

open scoped NNReal

/-- Canonical nonlinear two-step operator $T_{\mathrm{rat}} : (\mathrm{Fin}\,2 \to \mathbb{R}) \to
\mathbb{R}$ defined by
$T_{\mathrm{rat}}(u_0, u_1) = \max\bigl(\lvert u_0 \rvert / (\lvert u_0 \rvert + 1),\,
\lvert u_1 \rvert / (\lvert u_1 \rvert + 1)\bigr)$. -/
noncomputable def absDivMultiStepMap (u : Fin 2 → ℝ) : ℝ :=
  max (absDivMap (u 0)) (absDivMap (u 1))

/-- Unfolding identity for `absDivMultiStepMap`. -/
lemma absDivMultiStepMap_def :
    absDivMultiStepMap = fun u : Fin 2 → ℝ ↦ max (absDivMap (u 0)) (absDivMap (u 1)) := rfl

/-- Evaluation formula for `absDivMultiStepMap u`. -/
@[simp, grind =]
lemma absDivMultiStepMap_apply (u : Fin 2 → ℝ) :
    absDivMultiStepMap u = max (absDivMap (u 0)) (absDivMap (u 1)) := rfl

/-- The nonlinear two-step operator `absDivMultiStepMap` on $\mathbb{R}$ is a multi-step
$\varphi$-contraction with rational comparison function `ratComparison` $\varphi_1(t) = t / (t +
1)$. -/
theorem isMultiStepPhiContraction_absDivMultiStepMap :
    IsMultiStepPhiContraction ratComparison absDivMultiStepMap := by
  have hmono := isComparisonFunction_ratComparison.monotoneOn
  have hphi := isPhiContraction_iff.mp isPhiContraction_ratComparison_absDivMap
  refine ⟨isComparisonFunction_ratComparison, fun x y ↦ ?_⟩
  rw [absDivMultiStepMap_apply, absDivMultiStepMap_apply]
  have h0 : dist (absDivMap (x 0)) (absDivMap (y 0)) ≤ ratComparison (dist x y) :=
    (hphi.2 (x 0) (y 0)).trans (hmono dist_nonneg dist_nonneg (dist_le_pi_dist x y 0))
  have h1 : dist (absDivMap (x 1)) (absDivMap (y 1)) ≤ ratComparison (dist x y) :=
    (hphi.2 (x 1) (y 1)).trans (hmono dist_nonneg dist_nonneg (dist_le_pi_dist x y 1))
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [← Real.dist_eq, ← Real.dist_eq]
  exact max_le h0 h1

/-- Positive witness on $\mathbb{R}$: `absDivMultiStepMap` is a generalized Matkowski contraction of
order $2$ on $\mathbb{R}$. -/
theorem isGenMatkowskiContraction_absDivMultiStepMap :
    IsGenMatkowskiContraction absDivMultiStepMap :=
  isMultiStepPhiContraction_absDivMultiStepMap.isGenMatkowskiContraction

/-- Genuine nonlinearity witness: `absDivMultiStepMap` is not $q$-Lipschitz on
$\mathrm{Fin}\,2 \to \mathbb{R}$ for any contraction factor $q < 1$. -/
theorem not_exists_lt_one_lipschitzWith_absDivMultiStepMap :
    ¬ ∃ q : ℝ≥0, q < 1 ∧ LipschitzWith q absDivMultiStepMap := by
  rintro ⟨q, hq, hlip⟩
  refine not_exists_lt_one_dist_absDivMap_le_mul ⟨(q : ℝ), by exact_mod_cast hq, fun x y ↦ ?_⟩
  have h := hlip.dist_le_mul (fun _ : Fin 2 ↦ x) (fun _ : Fin 2 ↦ y)
  simpa [absDivMultiStepMap_apply, dist_pi_const] using h

/-- Coordinate-projection two-step operator $\pi_0(u_0, u_1) = u_0$ on $\mathbb{R}$ serving as a
negative non-tautology witness. -/
def evalZeroMultiStepMap (u : Fin 2 → ℝ) : ℝ := u 0

/-- Unfolding identity for `evalZeroMultiStepMap`. -/
lemma evalZeroMultiStepMap_def : evalZeroMultiStepMap = fun u : Fin 2 → ℝ ↦ u 0 := rfl

/-- Evaluation formula for `evalZeroMultiStepMap u`. -/
@[simp, grind =]
lemma evalZeroMultiStepMap_apply (u : Fin 2 → ℝ) : evalZeroMultiStepMap u = u 0 := rfl

/-- Negative non-tautology witness: the projection map `evalZeroMultiStepMap` on $\mathbb{R}$ is not
a generalized Matkowski contraction of order $2$. -/
theorem not_isGenMatkowskiContraction_evalZeroMultiStepMap :
    ¬ IsGenMatkowskiContraction evalZeroMultiStepMap := by
  intro hsome
  obtain ⟨φ, hT⟩ := isGenMatkowskiContraction_iff.mp hsome
  have hdiag := hT.isPhiContraction_presicDiag
  have hid : presicDiag evalZeroMultiStepMap = id := funext fun _ ↦ rfl
  rw [hid] at hdiag
  exact not_exists_isPhiContraction_id ⟨φ, hdiag⟩

end MultiStepWitnesses

section MultiStepInitDist

variable {X : Type*} [PseudoMetricSpace X] {m : ℕ} [NeZero m]

/-- Initial-window maximum distance $M(u, x) = \max_{i \in \mathrm{Fin}\,m} d(u_i, x)$ between an
initial tuple $u : \mathrm{Fin}\,m \to X$ ($m \ge 1$) and a reference point $x \in X$ in a
pseudometric space $X$. -/
noncomputable def multiStepInitDist (u : Fin m → X) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ dist (u i) x)

/-- Unfolding identity for `multiStepInitDist u x`. -/
lemma multiStepInitDist_def (u : Fin m → X) (x : X) :
    multiStepInitDist u x = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ dist (u i) x) :=
  rfl

/-- `multiStepInitDist u x` equals the product-metric distance from $u$ to the constant tuple
`fun _ ↦ x`. -/
@[simp, grind =]
lemma multiStepInitDist_eq_dist_const (u : Fin m → X) (x : X) :
    multiStepInitDist u x = dist u (fun _ ↦ x) :=
  (dist_fin_pi_eq_sup' u (fun _ ↦ x)).symm

/-- The initial-window maximum distance `multiStepInitDist u x` is nonnegative. -/
lemma multiStepInitDist_nonneg (u : Fin m → X) (x : X) :
    0 ≤ multiStepInitDist u x := by
  rw [multiStepInitDist_eq_dist_const]
  exact dist_nonneg

/-- Each coordinate distance $d(u_i, x)$ is bounded above by `multiStepInitDist u x`. -/
lemma dist_le_multiStepInitDist (u : Fin m → X) (x : X) (i : Fin m) :
    dist (u i) x ≤ multiStepInitDist u x :=
  Finset.le_sup' (fun j : Fin m ↦ dist (u j) x) (Finset.mem_univ i)

/-- For a constant initial tuple `fun _ ↦ x₀`, `multiStepInitDist` reduces to $d(x_0, x)$. -/
lemma multiStepInitDist_const (x₀ x : X) :
    multiStepInitDist (fun _ : Fin m ↦ x₀) x = dist x₀ x := by
  rw [multiStepInitDist_eq_dist_const, dist_pi_const]

private lemma dist_presicSeq_le_of_isPresicFixedPoint {φ : ℝ → ℝ}
    {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) {p : X}
    (hp : IsPresicFixedPoint T p) (u : Fin m → X) :
    ∀ n : ℕ, dist (presicSeq T u n) p ≤ (φ^[n / m]) (multiStepInitDist u p) := by
  have hm : 0 < m := NeZero.pos m
  have hp_eq : T (fun _ ↦ p) = p := isPresicFixedPoint_iff.mp hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < m
    · rw [Nat.div_eq_of_lt hlt, Function.iterate_zero_apply, presicSeq_of_lt T u hlt]
      exact dist_le_multiStepInitDist u p ⟨n, hlt⟩
    · let k : ℕ := n - m
      have hk_eq : k + m = n := by omega
      have hdiv : n / m = (k / m) + 1 := by rw [← hk_eq, Nat.add_div_right k hm]
      calc dist (presicSeq T u n) p =
            dist (T (fun i : Fin m ↦ presicSeq T u (k + i.val))) (T (fun _ ↦ p)) := by
            rw [← hk_eq, presicSeq_add_right T u k, hp_eq]
        _ ≤ φ ((φ^[k / m]) (multiStepInitDist u p)) := by
            refine hT.dist_le_of_forall_dist_le
              (hT.isComparisonFunction.iterate_nonneg (k / m) (multiStepInitDist_nonneg u p))
              fun i ↦ ?_
            have hi_lt : k + i.val < n := by have := i.isLt; omega
            refine (ih (k + i.val) hi_lt).trans ?_
            have hq_le : k / m ≤ (k + i.val) / m :=
              Nat.div_le_div_right (Nat.le_add_right k i.val)
            have hsub : (k + i.val) / m = ((k + i.val) / m - k / m) + k / m := by omega
            rw [hsub, Function.iterate_add_apply]
            exact hT.isComparisonFunction.iterate_le_self _
              (hT.isComparisonFunction.iterate_nonneg (k / m) (multiStepInitDist_nonneg u p))
        _ = (φ^[n / m]) (multiStepInitDist u p) := by
            rw [hdiv, Function.iterate_succ_apply']

end MultiStepInitDist

section MultiStepFixedPoint

open Filter
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X] {m : ℕ}

/-- Uniqueness of Prešić fixed points: on any metric space, a multi-step $\varphi$-contraction has
at most one Prešić fixed point. -/
theorem IsMultiStepPhiContraction.eq_of_isPresicFixedPoint {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T) {x y : X} (hx : IsPresicFixedPoint T x)
    (hy : IsPresicFixedPoint T y) : x = y := by
  by_contra hne
  have hlt := hT.isPhiContraction_presicDiag.dist_lt_of_ne hne
  rw [(isPresicFixedPoint_iff_isFixedPt_presicDiag.mp hx).eq,
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mp hy).eq] at hlt
  exact lt_irrefl _ hlt

/-- **Multi-Step Fixed-Point Existence and Uniqueness** (Mihail–Miculescu / Strobin–Swaczyna):
every multi-step $\varphi$-contraction $T : (\mathrm{Fin}\,m \to X) \to X$ on a nonempty complete
metric space admits a unique Prešić fixed point $x^* \in X$ satisfying $T(x^*, \dots, x^*) = x^*$.
-/
theorem IsMultiStepPhiContraction.existsUnique_isPresicFixedPoint [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) :
    ∃! x : X, IsPresicFixedPoint T x := by
  simpa only [isPresicFixedPoint_iff_isFixedPt_presicDiag] using
    hT.isPhiContraction_presicDiag.existsUnique_fixedPt

/-- Distinguished Prešić fixed point $x^* \in X$ of a multi-step $\varphi$-contraction on a nonempty
complete metric space. -/
noncomputable def IsMultiStepPhiContraction.fixedPoint [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) : X :=
  hT.isPhiContraction_presicDiag.fixedPoint

/-- Unfolding identity for `IsMultiStepPhiContraction.fixedPoint`. -/
lemma IsMultiStepPhiContraction.fixedPoint_def [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) :
    hT.fixedPoint = hT.isPhiContraction_presicDiag.fixedPoint := rfl

/-- `IsMultiStepPhiContraction.fixedPoint` is a Prešić fixed point of $T$. -/
theorem IsMultiStepPhiContraction.isPresicFixedPoint_fixedPoint [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) :
    IsPresicFixedPoint T hT.fixedPoint :=
  isPresicFixedPoint_iff_isFixedPt_presicDiag.mpr
    hT.isPhiContraction_presicDiag.isFixedPt_fixedPoint

/-- Evaluating $T$ on the constant tuple at `hT.fixedPoint` returns `hT.fixedPoint`. -/
lemma IsMultiStepPhiContraction.apply_const_fixedPoint [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) :
    T (fun _ ↦ hT.fixedPoint) = hT.fixedPoint :=
  isPresicFixedPoint_iff.mp hT.isPresicFixedPoint_fixedPoint

/-- The diagonal map `presicDiag T` fixes `hT.fixedPoint`. -/
@[grind =]
lemma IsMultiStepPhiContraction.presicDiag_fixedPoint [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) :
    presicDiag T hT.fixedPoint = hT.fixedPoint :=
  hT.isPhiContraction_presicDiag.isFixedPt_fixedPoint.eq

/-- Uniqueness characterization of `IsMultiStepPhiContraction.fixedPoint`: any Prešić fixed point of
$T$ equals `IsMultiStepPhiContraction.fixedPoint`. -/
theorem IsMultiStepPhiContraction.eq_fixedPoint_of_isPresicFixedPoint [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) {x : X}
    (hx : IsPresicFixedPoint T x) : x = hT.fixedPoint :=
  hT.isPhiContraction_presicDiag.eq_fixedPoint_of_isFixedPt
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mp hx)

/-- Diagonal Picard orbit convergence: for every starting point $x_0 \in X$, the iterates
$(\mathrm{presicDiag}\,T)^{[k]}(x_0)$ converge to `IsMultiStepPhiContraction.fixedPoint` as
$k \to \infty$. -/
theorem IsMultiStepPhiContraction.tendsto_iterate_presicDiag [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T) (x₀ : X) :
    Tendsto (fun k ↦ (presicDiag T)^[k] x₀) atTop (𝓝 hT.fixedPoint) :=
  hT.isPhiContraction_presicDiag.tendsto_iterate x₀

/-- Diagonal Picard error estimate: for every starting point $x_0 \in X$ and step $k \in \mathbb{N}$
on a nonempty complete metric space,
$d\bigl((\mathrm{presicDiag}\,T)^{[k]}(x_0), x^*\bigr) \le \varphi^{[k]}(d(x_0, x^*))$. -/
theorem IsMultiStepPhiContraction.dist_iterate_presicDiag_fixedPoint_le [CompleteSpace X]
    [Nonempty X] {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    (x₀ : X) (k : ℕ) :
    dist ((presicDiag T)^[k] x₀) hT.fixedPoint ≤ (φ^[k]) (dist x₀ hT.fixedPoint) := by
  have hmono := hT.isComparisonFunction.monotoneOn
  have hphi := isPhiContraction_iff.mp hT.isPhiContraction_presicDiag
  induction k with
  | zero => simp
  | succ k ih =>
    calc dist ((presicDiag T)^[k + 1] x₀) hT.fixedPoint =
          dist (presicDiag T ((presicDiag T)^[k] x₀)) (presicDiag T hT.fixedPoint) := by
          rw [Function.iterate_succ_apply', hT.presicDiag_fixedPoint]
      _ ≤ φ (dist ((presicDiag T)^[k] x₀) hT.fixedPoint) :=
          hphi.2 _ _
      _ ≤ (φ^[k + 1]) (dist x₀ hT.fixedPoint) := by
          rw [Function.iterate_succ_apply']
          exact hmono dist_nonneg (hT.isComparisonFunction.iterate_nonneg k dist_nonneg) ih

/-- **Multi-Step Block Error Bound (Quotient-Remainder Form)**: for any initial tuple
$u : \mathrm{Fin}\,m \to X$ ($m \ge 1$), block index $q \in \mathbb{N}$, and remainder $r < m$,
$d(\mathrm{presicSeq}\,T\,u\,(q m + r), x^*) \le \varphi^{[q]}(M(u, x^*))$. -/
theorem IsMultiStepPhiContraction.dist_presicSeq_mul_add_le [CompleteSpace X] [Nonempty X]
    [NeZero m] {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    (u : Fin m → X) (q : ℕ) {r : ℕ} (hr : r < m) :
    dist (presicSeq T u (q * m + r)) hT.fixedPoint ≤
      (φ^[q]) (multiStepInitDist u hT.fixedPoint) := by
  have hdiv : (q * m + r) / m = q := by
    rw [Nat.mul_comm q m, Nat.mul_add_div (NeZero.pos m), Nat.div_eq_of_lt hr, Nat.add_zero]
  simpa only [hdiv] using
    dist_presicSeq_le_of_isPresicFixedPoint hT hT.isPresicFixedPoint_fixedPoint u (q * m + r)

/-- **Multi-Step Block Error Bound**: for any initial tuple $u : \mathrm{Fin}\,m \to X$ ($m \ge 1$)
and step $n \in \mathbb{N}$,
$d(\mathrm{presicSeq}\,T\,u\,n, x^*) \le \varphi^{[\lfloor n / m \rfloor]}(M(u, x^*))$. -/
theorem IsMultiStepPhiContraction.dist_presicSeq_fixedPoint_le [CompleteSpace X] [Nonempty X]
    [NeZero m] {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    (u : Fin m → X) (n : ℕ) :
    dist (presicSeq T u n) hT.fixedPoint ≤
      (φ^[n / m]) (multiStepInitDist u hT.fixedPoint) :=
  dist_presicSeq_le_of_isPresicFixedPoint hT hT.isPresicFixedPoint_fixedPoint u n

/-- **Mihail–Miculescu / Strobin–Swaczyna Multi-Step Convergence Theorem**: on a nonempty complete
metric space with $m \ge 1$, for every initial tuple $u : \mathrm{Fin}\,m \to X$, the $m$-step
recurrence sequence `presicSeq` from $u$ converges to `IsMultiStepPhiContraction.fixedPoint` as
$n \to \infty$. -/
theorem IsMultiStepPhiContraction.tendsto_presicSeq [CompleteSpace X] [Nonempty X] [NeZero m]
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    (u : Fin m → X) : Tendsto (presicSeq T u) atTop (𝓝 hT.fixedPoint) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b * m, fun n hn ↦
      (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr hn⟩
  have hiter_tendsto :
      Tendsto (fun n : ℕ ↦ (φ^[n / m]) (multiStepInitDist u hT.fixedPoint)) atTop (𝓝 0) :=
    (hT.isComparisonFunction.tendsto_iterate_of_nonneg
      (multiStepInitDist_nonneg u hT.fixedPoint)).comp hdiv_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hiter_tendsto
    (fun _ ↦ dist_nonneg) (hT.dist_presicSeq_fixedPoint_le u)

/-- Existence and uniqueness of a Prešić fixed point for any generalized Matkowski contraction on a
nonempty complete metric space. -/
theorem IsGenMatkowskiContraction.existsUnique_isPresicFixedPoint [CompleteSpace X] [Nonempty X]
    {T : (Fin m → X) → X} (hT : IsGenMatkowskiContraction T) :
    ∃! x : X, IsPresicFixedPoint T x :=
  let ⟨_, hφ⟩ := isGenMatkowskiContraction_iff.mp hT
  hφ.existsUnique_isPresicFixedPoint

/-- Multi-step `presicSeq` convergence for any generalized Matkowski contraction on a nonempty
complete metric space: if $p$ is the Prešić fixed point of $T$, then `presicSeq` from $u$ converges
to $p$ for every initial tuple $u : \mathrm{Fin}\,m \to X$. -/
theorem IsGenMatkowskiContraction.tendsto_presicSeq [CompleteSpace X] [Nonempty X] [NeZero m]
    {T : (Fin m → X) → X} (hT : IsGenMatkowskiContraction T) {p : X}
    (hp : IsPresicFixedPoint T p) (u : Fin m → X) :
    Tendsto (presicSeq T u) atTop (𝓝 p) := by
  obtain ⟨φ, hφ⟩ := isGenMatkowskiContraction_iff.mp hT
  rw [hφ.eq_fixedPoint_of_isPresicFixedPoint hp]
  exact hφ.tendsto_presicSeq u

/-- **Quantitative Generalized Banach Convergence Rate**: if $T : (\mathrm{Fin}\,m \to X) \to X$
($m \ge 1$) is $q$-Lipschitz with $q < 1$ on a nonempty complete metric space and $p$ is a Prešić
fixed point of $T$, then for every initial tuple $u : \mathrm{Fin}\,m \to X$ and $n \in \mathbb{N}$,
$d(\mathrm{presicSeq}\,T\,u\,n, p) \le q^{\lfloor n / m \rfloor} M(u, p)$. -/
theorem _root_.LipschitzWith.dist_presicSeq_fixedPoint_le [CompleteSpace X] [Nonempty X] [NeZero m]
    {q : ℝ≥0} {T : (Fin m → X) → X} (hT : LipschitzWith q T) (hq : q < 1) {p : X}
    (hp : IsPresicFixedPoint T p) (u : Fin m → X) (n : ℕ) :
    dist (presicSeq T u n) p ≤ (q : ℝ) ^ (n / m) * multiStepInitDist u p := by
  have hφ := hT.isMultiStepPhiContraction hq
  have hp_eq := hφ.eq_fixedPoint_of_isPresicFixedPoint hp
  rw [hp_eq]
  simpa only [const_mul_iterate] using hφ.dist_presicSeq_fixedPoint_le u n

end MultiStepFixedPoint
