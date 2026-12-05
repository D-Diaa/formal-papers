module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Off-Prime Frobenius Weight Purity and Virtual Frobenius Modules

This module develops the combinatorial, Grothendieck-group, and archimedean weight theory
underlying off-prime ($\ell \neq p$) Frobenius purity on PEL and Harris–Taylor unitary Shimura
varieties of general rank $n \ge 2$, following:

* A. Caraiani (2012), *Local-global compatibility and the action of monodromy on nearby cycles*,
  *Duke Math. J.* **161**, 2311–2413, Theorems 1.1–1.2.
* E. Mantovan (2005), *On the cohomology of certain PEL-type Shimura varieties*,
  *Duke Math. J.* **129**, 573–610.

## Mathematical overview

1. **Newton polygons and Mazur dominance ($n \ge 2$).**
   A `NewtonPolygon n` stores an ordered rational slope vector $(\nu_0, \dots, \nu_{n-1})$.
   Standalone predicates capture antitone slope ordering (`IsAntitonePolygon`), scaled
   Dieudonné–Manin / Kottwitz breakpoint integrality (`IsBreakIntegral`), and Mazur's polygon
   inequality $\sum_{j < k} \nu_j \le \sum_{j < k} \mu_j$ with endpoint equality
   (`MazurDominates`). We prove that `MazurDominates` forms a partial order on `NewtonPolygon n`
   whose unique global minimum among antitone polygons of fixed total slope is the constant-slope
   basic polygon, and establish endpoint slope inequalities in general rank $n \ge 2$.
2. **Grothendieck-group virtual Frobenius modules and canonical multiset cancellation.**
   A `VirtualFrobModule` represents a formal difference $P - Q$ of finite multisets of invertible
   complex Frobenius eigenvalues $\alpha \in \mathbb{C}^\times$, equipped with virtual trace
   $\mathrm{tr}(\mathrm{Frob}^m) = \sum_{\alpha \in P} \alpha^m - \sum_{\beta \in Q} \beta^m$,
   tensor product convolution, signed dimension-parity shifts $(-1)^{d_s}$, and canonical
   cancellation `reducedModule` removing common positive/negative pairs via multiset subtraction.
3. **Archimedean $q$-weight calculus and Caraiani's dual semiperversity purity theorem.**
   For $q > 1$ and $\alpha \in \mathbb{C}^\times$, the archimedean Frobenius $q$-weight
   `frobWeight q α = 2 * Real.log ‖(α : ℂ)‖ / Real.log q` satisfies exact additivity, inversion
   negation, Tate-twist shifts by $2m$, real-power scaling, and the norm equivalence
   `frobWeight q α = w ↔ ‖(α : ℂ)‖ = q ^ (w / 2)`. Combining upper semiperversity
   `frobWeight q α ≤ (n - 1) + j` with Poincaré–Verdier conjugate self-duality
   $\alpha \mapsto q^{n-1} \overline{\alpha}^{-1}$ in the Grothendieck group yields the dual lower
   bound `frobWeight q α ≥ (n - 1) - j`, specializing at middle degree $j = 0$ to exact off-prime
   purity `frobWeight q α = n - 1` and `‖(α : ℂ)‖ = q ^ (((n : ℝ) - 1) / 2)`.
4. **General-rank Mazur chain realizations ($n = 2, 3$).**
   Explicit closed ground instances at rank $n = 2$ ($q = 5$) and rank $n = 3$ ($q = 7$, with
   basic $(1, 1, 1)$, intermediate $(3/2, 1, 1/2)$, and ordinary $(2, 1, 0)$ Newton polygons)
   verify Mazur polygon chains, Kottwitz breakpoint integrality, and concrete Frobenius eigenvalue
   units and virtual Frobenius modules.
-/

@[expose] public section

namespace ShimuraVariety.OffprimeFrobeniusPurity

/-! ### 1. Newton Polygons and Mazur Dominance ($n \ge 2$) -/

/-- A rational Newton polygon of rank `n`, represented by its ordered slope vector
`slope : Fin n → ℚ` in dominant nonincreasing convention. -/
structure NewtonPolygon (n : ℕ) where
  /-- Rational slope `ν_j` at index `j ∈ Fin n`. -/
  slope : Fin n → ℚ

/-- Extensionality for `NewtonPolygon n`. -/
theorem NewtonPolygon.ext {n : ℕ} {P Q : NewtonPolygon n}
    (h : ∀ j : Fin n, P.slope j = Q.slope j) : P = Q := by
  cases P
  cases Q
  simp only [NewtonPolygon.mk.injEq]
  exact funext h

/-- The constant-slope (basic / isoclinic) Newton polygon of rank `n` with uniform slope `c`. -/
def constPolygon (n : ℕ) (c : ℚ) : NewtonPolygon n where
  slope := fun _ ↦ c

/-- Slope evaluation on `constPolygon n c`. -/
@[scoped simp] theorem constPolygon_slope (n : ℕ) (c : ℚ) (j : Fin n) :
    (constPolygon n c).slope j = c := rfl

/-- Partial sum $\sum_{j < k} \nu_j$ of the first `k` slopes of a `NewtonPolygon n`. -/
def partialSum {n : ℕ} (P : NewtonPolygon n) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), P.slope j

/-- Total slope height $\sum_{j = 0}^{n - 1} \nu_j$ of a `NewtonPolygon n`. -/
def totalSlope {n : ℕ} (P : NewtonPolygon n) : ℚ := ∑ j : Fin n, P.slope j

/-- The empty partial sum at `k = 0` vanishes. -/
@[scoped simp] theorem partialSum_zero {n : ℕ} (P : NewtonPolygon n) :
    partialSum P 0 = 0 := by simp [partialSum]

/-- At `k = n`, `partialSum P n` equals `totalSlope P`. -/
theorem partialSum_eq_totalSlope {n : ℕ} (P : NewtonPolygon n) :
    partialSum P n = totalSlope P := by
  unfold partialSum totalSlope
  congr 1
  ext j
  simp

/-- For any `k ≥ n`, `partialSum P k` stabilizes at `totalSlope P`. -/
theorem partialSum_of_ge {n : ℕ} (P : NewtonPolygon n) {k : ℕ} (hk : n ≤ k) :
    partialSum P k = totalSlope P := by
  unfold partialSum totalSlope
  congr 1
  ext j
  have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt hk
  simp [hj]

/-- One-step recurrence `partialSum P (k + 1) = partialSum P k + P.slope ⟨k, hk⟩` for `k < n`. -/
theorem partialSum_succ_of_lt {n : ℕ} (P : NewtonPolygon n) {k : ℕ} (hk : k < n) :
    partialSum P (k + 1) = partialSum P k + P.slope ⟨k, hk⟩ := by
  unfold partialSum
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k + 1) =
        insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem]
  ring

/-- Reconstruction of the `j`-th slope as a consecutive difference of partial sums. -/
theorem slope_eq_partialSum_sub {n : ℕ} (P : NewtonPolygon n) (j : Fin n) :
    P.slope j = partialSum P ((j : ℕ) + 1) - partialSum P (j : ℕ) := by
  have hstep := partialSum_succ_of_lt P j.isLt
  linarith

/-- Partial sums of the constant-slope polygon `constPolygon n c` are linear in `k ≤ n`. -/
theorem partialSum_constPolygon (n : ℕ) (c : ℚ) {k : ℕ} (hk : k ≤ n) :
    partialSum (constPolygon n c) k = (k : ℚ) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    rw [partialSum_succ_of_lt (constPolygon n c) hlt, ih (Nat.le_of_lt hlt), constPolygon_slope]
    push_cast
    ring

/-- Total slope of `constPolygon n c` equals `n * c`. -/
@[scoped simp] theorem totalSlope_constPolygon (n : ℕ) (c : ℚ) :
    totalSlope (constPolygon n c) = (n : ℚ) * c := by
  rw [← partialSum_eq_totalSlope, partialSum_constPolygon n c (le_refl n)]

/-- Antitone (dominant nonincreasing) ordering $\nu_0 \ge \nu_1 \ge \dots \ge \nu_{n-1}$ on the
slopes of a `NewtonPolygon n`. -/
def IsAntitonePolygon {n : ℕ} (P : NewtonPolygon n) : Prop :=
  ∀ i j : Fin n, i ≤ j → P.slope j ≤ P.slope i

/-- Scaled Dieudonné–Manin / Kottwitz breakpoint integrality with unramified degree factor `f`:
`1 ≤ f`, the total height `totalSlope P` is an integer, and at every strict slope-drop corner
`1 ≤ k < n` where `ν_k < ν_{k-1}`, the scaled partial sum `f * partialSum P k` is an integer. -/
def IsBreakIntegral {n : ℕ} (f : ℕ) (P : NewtonPolygon n) : Prop :=
  1 ≤ f ∧
    (∃ m : ℤ, totalSlope P = m) ∧
    ∀ (k : ℕ) (hk : k < n) (hk0 : 0 < k),
      P.slope ⟨k, hk⟩ < P.slope ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk0 zero_lt_one) hk⟩ →
        ∃ m : ℤ, (f : ℚ) * partialSum P k = m

/-- Mazur's polygon dominance relation $P \preceq \mu$: every partial sum satisfies
$\sum_{j < k} P_j \le \sum_{j < k} \mu_j$ for $0 \le k \le n$, with endpoint equality
$\sum_{j = 0}^{n - 1} P_j = \sum_{j = 0}^{n - 1} \mu_j$. -/
def MazurDominates {n : ℕ} (P μ : NewtonPolygon n) : Prop :=
  (∀ k : ℕ, k ≤ n → partialSum P k ≤ partialSum μ k) ∧ totalSlope P = totalSlope μ

/-- Every constant-slope Newton polygon is antitone. -/
theorem isAntitonePolygon_constPolygon (n : ℕ) (c : ℚ) :
    IsAntitonePolygon (constPolygon n c) := by
  intro _ _ _
  exact le_rfl

/-- Reflexivity of `MazurDominates`. -/
theorem mazurDominates_refl {n : ℕ} (P : NewtonPolygon n) :
    MazurDominates P P := ⟨fun _ _ ↦ le_rfl, rfl⟩

/-- Transitivity of `MazurDominates`. -/
theorem mazurDominates_trans {n : ℕ} {P Q R : NewtonPolygon n}
    (hPQ : MazurDominates P Q) (hQR : MazurDominates Q R) :
    MazurDominates P R := ⟨fun k hk ↦ (hPQ.1 k hk).trans (hQR.1 k hk), hPQ.2.trans hQR.2⟩

/-- Antisymmetry of Mazur polygon dominance: two Newton polygons dominating each other coincide
at every slope index. -/
theorem mazurDominates_antisymm {n : ℕ} {P Q : NewtonPolygon n}
    (hPQ : MazurDominates P Q) (hQP : MazurDominates Q P) :
    P = Q := by
  refine NewtonPolygon.ext fun j ↦ ?_
  have h1 : partialSum P (j : ℕ) = partialSum Q (j : ℕ) :=
    le_antisymm (hPQ.1 (j : ℕ) (Nat.le_of_lt j.isLt)) (hQP.1 (j : ℕ) (Nat.le_of_lt j.isLt))
  have h2 : partialSum P ((j : ℕ) + 1) = partialSum Q ((j : ℕ) + 1) :=
    le_antisymm (hPQ.1 ((j : ℕ) + 1) j.isLt) (hQP.1 ((j : ℕ) + 1) j.isLt)
  rw [slope_eq_partialSum_sub P j, slope_eq_partialSum_sub Q j, h1, h2]

/-- Endpoint slope inequalities under Mazur dominance: the initial slope of `P` is bounded above
by that of `μ`, while the final slope of `P` is bounded below by that of `μ`. -/
theorem endpoint_slopes_of_mazurDominates {n : ℕ} (hn : 1 ≤ n)
    {P μ : NewtonPolygon n} (hdom : MazurDominates P μ) :
    P.slope ⟨0, hn⟩ ≤ μ.slope ⟨0, hn⟩ ∧
      μ.slope ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
        P.slope ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  constructor
  · have h1 := hdom.1 1 hn
    rw [partialSum_succ_of_lt P hn, partialSum_succ_of_lt μ hn,
      partialSum_zero, partialSum_zero, zero_add, zero_add] at h1
    exact h1
  · have hlast : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have hle : n - 1 ≤ n := Nat.le_of_lt hlast
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hP := partialSum_succ_of_lt P hlast
    have hμ := partialSum_succ_of_lt μ hlast
    rw [hsub, partialSum_eq_totalSlope] at hP hμ
    have hpart := hdom.1 (n - 1) hle
    have htot := hdom.2
    linarith

/-- Concavity inequality for antitone polygons: for every `k ≤ n`, `n * partialSum μ k` is at
least `k * totalSlope μ`. -/
theorem mul_totalSlope_le_mul_partialSum_of_antitone {n : ℕ} {μ : NewtonPolygon n}
    (hant : IsAntitonePolygon μ) {k : ℕ} (hk : k ≤ n) :
    (k : ℚ) * totalSlope μ ≤ (n : ℚ) * partialSum μ k := by
  let S := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)
  let T := Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hunion : S ∪ T = Finset.univ := by
    ext j
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (lt_or_ge (j : ℕ) k) trivial
  have hcardS : (S.card : ℚ) = k := by
    have hSc : S.card = k := by
      have heq : S = Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩,
          fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩ := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    exact_mod_cast hSc
  have hcardT : (T.card : ℚ) = (n : ℚ) - k := by
    have hsum_card : S.card + T.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hSc : S.card = k := by exact_mod_cast hcardS
    have hTc : T.card = n - k := by omega
    rw [hTc, Nat.cast_sub hk]
  have hsplit : totalSlope μ = ∑ i ∈ S, μ.slope i + ∑ j ∈ T, μ.slope j := by
    unfold totalSlope
    rw [← hunion, Finset.sum_union hdisj]
  have hcross : (S.card : ℚ) * ∑ j ∈ T, μ.slope j ≤ (T.card : ℚ) * ∑ i ∈ S, μ.slope i := by
    calc
      (S.card : ℚ) * ∑ j ∈ T, μ.slope j
          = ∑ _ ∈ S, ∑ j ∈ T, μ.slope j := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∑ _ ∈ T, μ.slope i := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
            have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
            exact hant i j (Fin.mk_le_mk.mpr (le_of_lt (lt_of_lt_of_le hik hkj)))
      _ = ∑ i ∈ S, (T.card : ℚ) * μ.slope i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (T.card : ℚ) * ∑ i ∈ S, μ.slope i := by
            rw [Finset.mul_sum]
  have hpart : partialSum μ k = ∑ i ∈ S, μ.slope i := rfl
  rw [hcardS, hcardT] at hcross
  rw [hsplit, hpart]
  linarith

/-- **Basic Polygon Global Minimum Theorem.** Among all antitone Newton polygons `μ` of rank
`n ≥ 1`, the constant-slope basic polygon of slope `totalSlope μ / n` is the global minimum under
`MazurDominates`. -/
theorem mazurDominates_constPolygon_of_antitone {n : ℕ} (hn : 1 ≤ n)
    {μ : NewtonPolygon n} (hant : IsAntitonePolygon μ) :
    MazurDominates (constPolygon n (totalSlope μ / (n : ℚ))) μ := by
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  constructor
  · intro k hk
    rw [partialSum_constPolygon n _ hk, ← mul_div_assoc]
    have hmul := mul_totalSlope_le_mul_partialSum_of_antitone hant hk
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  · rw [totalSlope_constPolygon, mul_div_cancel₀ _ hn_pos.ne']

/-! ### 2. Virtual Frobenius Modules and Grothendieck Cancellation -/

/-- A formal virtual Frobenius module in the Grothendieck group of invertible $\mathbb{C}^\times$
eigenvalues, represented by multisets of positive and negative eigenvalues with multiplicity. -/
structure VirtualFrobModule where
  /-- Multiset of positive Frobenius eigenvalues $\alpha \in \mathbb{C}^\times$. -/
  posEig : Multiset ℂˣ
  /-- Multiset of negative Frobenius eigenvalues $\beta \in \mathbb{C}^\times$. -/
  negEig : Multiset ℂˣ

/-- Componentwise equality criterion for `VirtualFrobModule`. -/
theorem VirtualFrobModule.ext {V W : VirtualFrobModule}
    (hpos : V.posEig = W.posEig) (hneg : V.negEig = W.negEig) : V = W := by
  cases V
  cases W
  cases hpos
  cases hneg
  rfl

/-- Equivalence between equality of `VirtualFrobModule`s and equality of their positive and
negative eigenvalue multisets. -/
theorem VirtualFrobModule.ext_iff {V W : VirtualFrobModule} :
    V = W ↔ V.posEig = W.posEig ∧ V.negEig = W.negEig :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hp, hn⟩ ↦ VirtualFrobModule.ext hp hn⟩

/-- Zero virtual Frobenius module with empty positive and negative multisets. -/
scoped instance instZeroVirtualFrobModule : Zero VirtualFrobModule := ⟨⟨0, 0⟩⟩

/-- Direct sum of virtual Frobenius modules by multiset addition. -/
scoped instance instAddVirtualFrobModule : Add VirtualFrobModule where
  add V W := ⟨V.posEig + W.posEig, V.negEig + W.negEig⟩

/-- Formal opposite of a virtual Frobenius module swapping positive and negative multisets. -/
scoped instance instNegVirtualFrobModule : Neg VirtualFrobModule := ⟨fun V ↦ ⟨V.negEig, V.posEig⟩⟩

/-- Formal difference of virtual Frobenius modules in the Grothendieck group. -/
scoped instance instSubVirtualFrobModule : Sub VirtualFrobModule where
  sub V W := ⟨V.posEig + W.negEig, V.negEig + W.posEig⟩

/-- Commutative additive monoid structure on `VirtualFrobModule`. -/
scoped instance instAddCommMonoidVirtualFrobModule : AddCommMonoid VirtualFrobModule where
  add_assoc A B C :=
    VirtualFrobModule.ext (add_assoc A.posEig B.posEig C.posEig)
      (add_assoc A.negEig B.negEig C.negEig)
  zero_add A := VirtualFrobModule.ext (zero_add A.posEig) (zero_add A.negEig)
  add_zero A := VirtualFrobModule.ext (add_zero A.posEig) (add_zero A.negEig)
  add_comm A B :=
    VirtualFrobModule.ext (add_comm A.posEig B.posEig) (add_comm A.negEig B.negEig)
  nsmul k A := ⟨k • A.posEig, k • A.negEig⟩
  nsmul_zero A := VirtualFrobModule.ext (zero_nsmul A.posEig) (zero_nsmul A.negEig)
  nsmul_succ k A := VirtualFrobModule.ext (succ_nsmul A.posEig k) (succ_nsmul A.negEig k)

/-- Positive eigenvalues of `0 : VirtualFrobModule`. -/
@[scoped simp] theorem zero_posEig : (0 : VirtualFrobModule).posEig = 0 := rfl

/-- Negative eigenvalues of `0 : VirtualFrobModule`. -/
@[scoped simp] theorem zero_negEig : (0 : VirtualFrobModule).negEig = 0 := rfl

/-- Positive eigenvalues of `V + W`. -/
@[scoped simp] theorem add_posEig (V W : VirtualFrobModule) :
    (V + W).posEig = V.posEig + W.posEig := rfl

/-- Negative eigenvalues of `V + W`. -/
@[scoped simp] theorem add_negEig (V W : VirtualFrobModule) :
    (V + W).negEig = V.negEig + W.negEig := rfl

/-- Positive eigenvalues of `-V`. -/
@[scoped simp] theorem neg_posEig (V : VirtualFrobModule) : (-V).posEig = V.negEig := rfl

/-- Negative eigenvalues of `-V`. -/
@[scoped simp] theorem neg_negEig (V : VirtualFrobModule) : (-V).negEig = V.posEig := rfl

/-- Virtual rank (Euler characteristic) $\mathrm{card}(P) - \mathrm{card}(Q) \in \mathbb{Z}$. -/
def virtualDim (V : VirtualFrobModule) : ℤ := (V.posEig.card : ℤ) - (V.negEig.card : ℤ)

/-- Evaluation of `virtualDim` on an explicit multiset pair `⟨P, Q⟩`. -/
@[scoped simp] theorem virtualDim_mk (P Q : Multiset ℂˣ) :
    virtualDim ⟨P, Q⟩ = (P.card : ℤ) - (Q.card : ℤ) := rfl

/-- Virtual trace $\mathrm{tr}(\mathrm{Frob}^m) = \sum_{\alpha \in P} \alpha^m -
\sum_{\beta \in Q} \beta^m$ for any integer iterate $m \in \mathbb{Z}$. -/
noncomputable def virtualTrace (V : VirtualFrobModule) (m : ℤ) : ℂ :=
  (V.posEig.map (fun α : ℂˣ ↦ (α : ℂ) ^ m)).sum -
    (V.negEig.map (fun β : ℂˣ ↦ (β : ℂ) ^ m)).sum

/-- Tensor product of virtual Frobenius modules via pairwise multiplication of eigenvalue
multisets. -/
def tensorProd (V W : VirtualFrobModule) : VirtualFrobModule where
  posEig :=
    (V.posEig.bind fun a ↦ W.posEig.map fun b ↦ a * b) +
      (V.negEig.bind fun a ↦ W.negEig.map fun b ↦ a * b)
  negEig :=
    (V.posEig.bind fun a ↦ W.negEig.map fun b ↦ a * b) +
      (V.negEig.bind fun a ↦ W.posEig.map fun b ↦ a * b)

/-- Dimension-parity sign operator $(-1)^d V$ appearing in Mantovan's alternating sum. -/
def paritySign (d : ℕ) (V : VirtualFrobModule) : VirtualFrobModule :=
  if d % 2 = 0 then V else -V

/-- Canonical Grothendieck-reduced representative obtained by cancelling common positive and
negative Frobenius eigenvalues with multiplicity. -/
noncomputable def reducedModule (V : VirtualFrobModule) : VirtualFrobModule := by
  classical
  exact ⟨V.posEig - V.negEig, V.negEig - V.posEig⟩

/-- Combined multiset of all eigenvalues present in `V` (used on `reducedModule V` to inspect all
surviving uncancelled eigenvalues of either sign). -/
def supportEig (V : VirtualFrobModule) : Multiset ℂˣ := V.posEig + V.negEig

/-- Grothendieck equivalence $V \sim W$ in $K_0$, defined by $P_V + Q_W = P_W + Q_V$. -/
def GrothendieckEquiv (V W : VirtualFrobModule) : Prop :=
  V.posEig + W.negEig = W.posEig + V.negEig

/-- Defining multiset-sum criterion for `GrothendieckEquiv`. -/
theorem grothendieckEquiv_iff_add_eq (V W : VirtualFrobModule) :
    GrothendieckEquiv V W ↔ V.posEig + W.negEig = W.posEig + V.negEig := Iff.rfl

/-- The zero virtual Frobenius module has trace `0` at every iterate `m`. -/
@[scoped simp] theorem virtualTrace_zero (m : ℤ) :
    virtualTrace 0 m = 0 := by simp [virtualTrace]

/-- Additivity of `virtualTrace` under direct sum. -/
theorem virtualTrace_add (V W : VirtualFrobModule) (m : ℤ) :
    virtualTrace (V + W) m = virtualTrace V m + virtualTrace W m := by
  simp only [virtualTrace, add_posEig, add_negEig, Multiset.map_add, Multiset.sum_add]
  ring

/-- Negation of `virtualTrace` under formal opposite `-V`. -/
theorem virtualTrace_neg (V : VirtualFrobModule) (m : ℤ) :
    virtualTrace (-V) m = -virtualTrace V m := by
  simp only [virtualTrace, neg_posEig, neg_negEig]
  ring

/-- Additivity of `virtualDim` under direct sum. -/
theorem virtualDim_add (V W : VirtualFrobModule) :
    virtualDim (V + W) = virtualDim V + virtualDim W := by
  unfold virtualDim
  simp only [add_posEig, add_negEig, Multiset.card_add]
  push_cast
  ring

/-- Negation of `virtualDim` under formal opposite `-V`. -/
theorem virtualDim_neg (V : VirtualFrobModule) : virtualDim (-V) = -virtualDim V := by
  unfold virtualDim
  simp only [neg_posEig, neg_negEig]
  ring

/-- Virtual trace of a finite list sum of virtual Frobenius modules. -/
theorem virtualTrace_listSum (L : List VirtualFrobModule) (m : ℤ) :
    virtualTrace L.sum m = (L.map (fun V ↦ virtualTrace V m)).sum := by
  induction L with
  | nil => simp [virtualTrace_zero]
  | cons hd tl ih => simp only [List.sum_cons, List.map_cons, virtualTrace_add, ih]

/-- `paritySign d` multiplies every virtual Frobenius trace by `(-1 : ℂ) ^ d`. -/
theorem virtualTrace_paritySign (d : ℕ) (V : VirtualFrobModule) (m : ℤ) :
    virtualTrace (paritySign d V) m = (-1 : ℂ) ^ d * virtualTrace V m := by
  unfold paritySign
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · simp only [hd, ↓reduceIte]
    have heven : (-1 : ℂ) ^ d = 1 := Even.neg_one_pow (Nat.even_iff.mpr hd)
    rw [heven, one_mul]
  · simp only [hd, one_ne_zero, ↓reduceIte, virtualTrace_neg]
    have hodd : (-1 : ℂ) ^ d = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hd)
    rw [hodd]
    ring

private lemma multiset_mul_sum_complex (c : ℂ) (S : Multiset ℂ) :
    c * S.sum = (S.map (fun x ↦ c * x)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, mul_add, ih]

private lemma multiset_bind_zpow_sum (A B : Multiset ℂˣ) (m : ℤ) :
    (((A.bind fun a ↦ B.map fun b ↦ a * b)).map (fun α : ℂˣ ↦ (α : ℂ) ^ m)).sum =
      (A.map (fun α : ℂˣ ↦ (α : ℂ) ^ m)).sum * (B.map (fun β : ℂˣ ↦ (β : ℂ) ^ m)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_cons, Multiset.sum_cons, add_mul]
    congr 1
    rw [Multiset.map_map, multiset_mul_sum_complex, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ ↦ ?_
    simp [mul_zpow]

private lemma multiset_card_bind_mul (A B : Multiset ℂˣ) :
    (A.bind fun a ↦ B.map fun b ↦ a * b).card = A.card * B.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.cons_bind, Multiset.card_add, Multiset.card_map, ih, Multiset.card_cons]
    ring

/-- Multiplicativity of `virtualTrace` under tensor product of virtual Frobenius modules. -/
theorem virtualTrace_tensorProd (V W : VirtualFrobModule) (m : ℤ) :
    virtualTrace (tensorProd V W) m = virtualTrace V m * virtualTrace W m := by
  unfold virtualTrace tensorProd
  simp only [Multiset.map_add, Multiset.sum_add, multiset_bind_zpow_sum]
  ring

/-- Multiplicativity of `virtualDim` under tensor product of virtual Frobenius modules. -/
theorem virtualDim_tensorProd (V W : VirtualFrobModule) :
    virtualDim (tensorProd V W) = virtualDim V * virtualDim W := by
  unfold virtualDim tensorProd
  simp only [Multiset.card_add, multiset_card_bind_mul]
  push_cast
  ring

/-- Disjointness of surviving positive and negative eigenvalues after Grothendieck reduction. -/
theorem disjoint_reducedModule (V : VirtualFrobModule) :
    Disjoint (reducedModule V).posEig (reducedModule V).negEig := by
  classical
  unfold reducedModule
  rw [Multiset.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  have hpos : 0 < Multiset.count a (V.posEig - V.negEig) := Multiset.count_pos.mpr ha
  have hneg : 0 < Multiset.count a (V.negEig - V.posEig) := Multiset.count_pos.mpr hb
  rw [Multiset.count_sub] at hpos hneg
  omega

/-- Grothendieck cancellation preserves all virtual Frobenius traces. -/
theorem virtualTrace_reducedModule (V : VirtualFrobModule) (m : ℤ) :
    virtualTrace (reducedModule V) m = virtualTrace V m := by
  classical
  unfold virtualTrace reducedModule
  have hP := Multiset.sub_add_inter V.posEig V.negEig
  have hQ := Multiset.sub_add_inter V.negEig V.posEig
  rw [Multiset.inter_comm V.negEig V.posEig] at hQ
  have hPs := congrArg (fun S : Multiset ℂˣ ↦ (S.map (fun α : ℂˣ ↦ (α : ℂ) ^ m)).sum) hP
  have hQs := congrArg (fun S : Multiset ℂˣ ↦ (S.map (fun α : ℂˣ ↦ (α : ℂ) ^ m)).sum) hQ
  simp only [Multiset.map_add, Multiset.sum_add] at hPs hQs
  dsimp only
  rw [← hPs, ← hQs]
  ring

/-- Grothendieck cancellation preserves virtual dimension. -/
theorem virtualDim_reducedModule (V : VirtualFrobModule) :
    virtualDim (reducedModule V) = virtualDim V := by
  classical
  unfold virtualDim reducedModule
  have hP := congrArg Multiset.card (Multiset.sub_add_inter V.posEig V.negEig)
  have hQ := congrArg Multiset.card (Multiset.sub_add_inter V.negEig V.posEig)
  rw [Multiset.inter_comm V.negEig V.posEig] at hQ
  simp only [Multiset.card_add] at hP hQ
  dsimp only
  omega

/-- Two virtual Frobenius modules are Grothendieck-equivalent in $K_0$ if and only if their
canonical cancelled representatives `reducedModule` are literally equal. -/
theorem grothendieckEquiv_iff_reducedModule_eq (V W : VirtualFrobModule) :
    GrothendieckEquiv V W ↔ reducedModule V = reducedModule W := by
  classical
  unfold GrothendieckEquiv reducedModule
  rw [VirtualFrobModule.ext_iff, Multiset.ext, Multiset.ext, Multiset.ext]
  refine ⟨fun h ↦ ⟨fun α ↦ ?_, fun α ↦ ?_⟩, fun ⟨h1, h2⟩ α ↦ ?_⟩
  · have hα := h α
    simp only [Multiset.count_add, Multiset.count_sub] at hα ⊢
    omega
  · have hα := h α
    simp only [Multiset.count_add, Multiset.count_sub] at hα ⊢
    omega
  · have h1α := h1 α
    have h2α := h2 α
    simp only [Multiset.count_add, Multiset.count_sub] at h1α h2α ⊢
    omega

/-- Reflexivity of `GrothendieckEquiv`. -/
theorem grothendieckEquiv_refl (V : VirtualFrobModule) :
    GrothendieckEquiv V V := by rw [grothendieckEquiv_iff_reducedModule_eq]

/-- Symmetry of `GrothendieckEquiv`. -/
theorem grothendieckEquiv_symm {V W : VirtualFrobModule} (h : GrothendieckEquiv V W) :
    GrothendieckEquiv W V := by
  rw [grothendieckEquiv_iff_reducedModule_eq] at h ⊢
  exact h.symm

/-- Transitivity of `GrothendieckEquiv`. -/
theorem grothendieckEquiv_trans {U V W : VirtualFrobModule}
    (hUV : GrothendieckEquiv U V) (hVW : GrothendieckEquiv V W) :
    GrothendieckEquiv U W := by
  rw [grothendieckEquiv_iff_reducedModule_eq] at hUV hVW ⊢
  exact hUV.trans hVW

/-- Grothendieck-equivalent virtual Frobenius modules have identical virtual traces. -/
theorem virtualTrace_eq_of_grothendieckEquiv {V W : VirtualFrobModule}
    (h : GrothendieckEquiv V W) (m : ℤ) :
    virtualTrace V m = virtualTrace W m := by
  rw [← virtualTrace_reducedModule V m, ← virtualTrace_reducedModule W m,
    (grothendieckEquiv_iff_reducedModule_eq V W).mp h]

/-- Every virtual Frobenius module cancels against its formal opposite `V + -V` in $K_0$. -/
theorem grothendieckEquiv_add_neg_self (V : VirtualFrobModule) :
    GrothendieckEquiv (V + -V) 0 := by
  unfold GrothendieckEquiv
  simp [add_comm]

/-- Reduction of the zero virtual Frobenius module is `0`. -/
@[scoped simp] theorem reducedModule_zero : reducedModule 0 = 0 := by
  classical
  apply VirtualFrobModule.ext
  · simp [reducedModule]
  · simp [reducedModule]

/-- Adding a Grothendieck-trivial virtual module `V ~ 0` to `U` preserves Grothendieck class. -/
theorem add_grothendieckEquiv_left (U : VirtualFrobModule) {V W : VirtualFrobModule}
    (h : GrothendieckEquiv V 0) (hUW : W = U + V) :
    GrothendieckEquiv W U := by
  subst hUW
  unfold GrothendieckEquiv at h ⊢
  simp only [zero_posEig, zero_negEig, add_zero, zero_add] at h
  simp only [add_posEig, add_negEig]
  rw [add_assoc, h, add_comm V.negEig U.negEig, ← add_assoc]

/-! ### 3. Archimedean Frobenius $q$-Weight Calculus & Caraiani Purity -/

/-- Archimedean $q$-weight $w_q(\alpha) = \frac{2 \log \|\alpha\|}{\log q}$ of a nonzero complex
Frobenius eigenvalue $\alpha \in \mathbb{C}^\times$ relative to a residue cardinality $q$. -/
noncomputable def frobWeight (q : ℝ) (α : ℂˣ) : ℝ := 2 * Real.log ‖(α : ℂ)‖ / Real.log q

/-- Complex conjugation as a multiplicative automorphism of $\mathbb{C}^\times$. -/
def conjUnit : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

/-- Embedding of a positive real scalar $q > 0$ into $\mathbb{C}^\times$. -/
noncomputable def qScalarUnit (q : ℝ) (hq : 0 < q) : ℂˣ :=
  Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne')

/-- Embedding of the real power $q^s > 0$ ($q > 0, s \in \mathbb{R}$) into $\mathbb{C}^\times$. -/
noncomputable def qRpowUnit (q : ℝ) (hq : 0 < q) (s : ℝ) : ℂˣ :=
  Units.mk0 ((q ^ s : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq s).ne')

/-- Poincaré–Verdier conjugate-contragredient eigenvalue involution
$\alpha \mapsto q^d \overline{\alpha}^{-1}$ of ambient complex dimension $d \in \mathbb{Z}$. -/
noncomputable def verdierDualEig (q : ℝ) (hq : 0 < q) (d : ℤ) (α : ℂˣ) : ℂˣ :=
  qScalarUnit q hq ^ d * (conjUnit α)⁻¹

/-- Action of Poincaré–Verdier conjugate-contragredient duality on a `VirtualFrobModule`. -/
noncomputable def verdierDual (q : ℝ) (hq : 0 < q) (d : ℤ)
    (V : VirtualFrobModule) : VirtualFrobModule where
  posEig := V.posEig.map (verdierDualEig q hq d)
  negEig := V.negEig.map (verdierDualEig q hq d)

/-- The identity unit `1 : ℂˣ` has Frobenius $q$-weight `0`. -/
@[scoped simp] theorem frobWeight_one (q : ℝ) : frobWeight q 1 = 0 := by simp [frobWeight]

/-- Any unitary complex scalar `u : ℂˣ` (`‖(u : ℂ)‖ = 1`) has Frobenius $q$-weight `0`. -/
theorem frobWeight_of_norm_eq_one (q : ℝ) {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    frobWeight q u = 0 := by simp [frobWeight, hu]

/-- Exact additivity of `frobWeight q` under multiplication in $\mathbb{C}^\times$. -/
theorem frobWeight_mul (q : ℝ) (α β : ℂˣ) :
    frobWeight q (α * β) = frobWeight q α + frobWeight q β := by
  unfold frobWeight
  have hα : ‖(α : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr α.ne_zero
  have hβ : ‖(β : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr β.ne_zero
  rw [Units.val_mul, norm_mul, Real.log_mul hα hβ]
  ring

/-- Negation of `frobWeight q` under multiplicative inversion in $\mathbb{C}^\times$. -/
theorem frobWeight_inv (q : ℝ) (α : ℂˣ) : frobWeight q α⁻¹ = -frobWeight q α := by
  unfold frobWeight
  rw [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]
  ring

/-- Subtraction law for `frobWeight q` on quotients in $\mathbb{C}^\times$. -/
theorem frobWeight_div (q : ℝ) (α β : ℂˣ) :
    frobWeight q (α / β) = frobWeight q α - frobWeight q β := by
  rw [div_eq_mul_inv, frobWeight_mul, frobWeight_inv, sub_eq_add_neg]

/-- Natural-number power scaling `frobWeight q (α ^ k) = k * frobWeight q α`. -/
theorem frobWeight_npow (q : ℝ) (α : ℂˣ) (k : ℕ) :
    frobWeight q (α ^ k) = (k : ℝ) * frobWeight q α := by
  unfold frobWeight
  rw [Units.val_pow_eq_pow_val, norm_pow, Real.log_pow]
  ring

/-- Integer power scaling `frobWeight q (α ^ k) = k * frobWeight q α`. -/
theorem frobWeight_zpow (q : ℝ) (α : ℂˣ) (k : ℤ) :
    frobWeight q (α ^ k) = (k : ℝ) * frobWeight q α := by
  unfold frobWeight
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow]
  ring

/-- Complex conjugation `conjUnit` is an involution on $\mathbb{C}^\times$. -/
@[scoped simp] theorem conjUnit_involutive (α : ℂˣ) : conjUnit (conjUnit α) = α :=
  Units.ext (star_involutive (α : ℂ))

/-- Complex conjugation preserves `frobWeight q`. -/
theorem frobWeight_conjUnit (q : ℝ) (α : ℂˣ) : frobWeight q (conjUnit α) = frobWeight q α := by
  unfold frobWeight conjUnit
  rw [show ‖((Units.map (starRingEnd ℂ).toMonoidHom α : ℂˣ) : ℂ)‖ = ‖(α : ℂ)‖ from
    Complex.norm_conj (α : ℂ)]

/-- Positive real scalars `qScalarUnit q hq` are fixed by `conjUnit`. -/
theorem conjUnit_qScalarUnit (q : ℝ) (hq : 0 < q) :
    conjUnit (qScalarUnit q hq) = qScalarUnit q hq :=
  Units.ext (Complex.conj_ofReal q)

/-- Underlying complex value of `qRpowUnit q hq s`. -/
@[scoped simp] theorem val_qRpowUnit (q : ℝ) (hq : 0 < q) (s : ℝ) :
    ((qRpowUnit q hq s : ℂˣ) : ℂ) = (q ^ s : ℝ) := rfl

/-- Complex norm of `qRpowUnit q hq s` equals `q ^ s`. -/
theorem norm_qRpowUnit (q : ℝ) (hq : 0 < q) (s : ℝ) :
    ‖((qRpowUnit q hq s : ℂˣ) : ℂ)‖ = q ^ s := by
  rw [val_qRpowUnit, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq s).le]

/-- Addition law `qRpowUnit q hq (s + t) = qRpowUnit q hq s * qRpowUnit q hq t`. -/
theorem qRpowUnit_add (q : ℝ) (hq : 0 < q) (s t : ℝ) :
    qRpowUnit q hq (s + t) = qRpowUnit q hq s * qRpowUnit q hq t := by
  ext
  simp only [Units.val_mul, val_qRpowUnit]
  exact_mod_cast Real.rpow_add hq s t

/-- Integer power law `qRpowUnit q hq s ^ m = qRpowUnit q hq (m * s)` for `m : ℤ`. -/
theorem qRpowUnit_zpow (q : ℝ) (hq : 0 < q) (s : ℝ) (m : ℤ) :
    qRpowUnit q hq s ^ m = qRpowUnit q hq ((m : ℝ) * s) := by
  ext
  simp only [Units.val_zpow_eq_zpow_val, val_qRpowUnit]
  rw [mul_comm, Real.rpow_mul hq.le, Real.rpow_intCast]
  exact (Complex.ofReal_zpow (q ^ s) m).symm

/-- `qScalarUnit q hq` coincides with `qRpowUnit q hq 1`. -/
theorem qScalarUnit_eq_qRpowUnit_one (q : ℝ) (hq : 0 < q) :
    qScalarUnit q hq = qRpowUnit q hq 1 := by
  ext
  simp [qScalarUnit, qRpowUnit]

/-- For $q > 1$, the real power unit `qRpowUnit q _ s` has Frobenius $q$-weight `2 * s`. -/
theorem frobWeight_qRpowUnit {q : ℝ} (hq : 1 < q) (s : ℝ) :
    frobWeight q (qRpowUnit q (zero_lt_one.trans hq) s) = 2 * s := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  unfold frobWeight
  rw [norm_qRpowUnit q hq0 s, Real.log_rpow hq0]
  field_simp [hlog]

/-- For $q > 1$, the scalar unit `qScalarUnit q` has Frobenius $q$-weight `2`. -/
theorem frobWeight_qScalarUnit {q : ℝ} (hq : 1 < q) :
    frobWeight q (qScalarUnit q (zero_lt_one.trans hq)) = 2 := by
  simpa [qScalarUnit_eq_qRpowUnit_one] using frobWeight_qRpowUnit hq 1

/-- Tate twist by $q^m$ shifts `frobWeight q` by $2m$. -/
theorem frobWeight_tateTwist {q : ℝ} (hq : 1 < q) (m : ℤ) (α : ℂˣ) :
    frobWeight q (qScalarUnit q (zero_lt_one.trans hq) ^ m * α) =
      2 * (m : ℝ) + frobWeight q α := by
  rw [frobWeight_mul, frobWeight_zpow, frobWeight_qScalarUnit hq]
  ring

/-- `verdierDualEig` is a genuine involution on $\mathbb{C}^\times$. -/
@[scoped simp] theorem verdierDualEig_involutive (q : ℝ) (hq : 0 < q) (d : ℤ) (α : ℂˣ) :
    verdierDualEig q hq d (verdierDualEig q hq d α) = α := by
  unfold verdierDualEig
  rw [map_mul, map_zpow, conjUnit_qScalarUnit, map_inv, conjUnit_involutive, mul_inv_rev,
    inv_inv, mul_comm α _, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Injectivity of `verdierDualEig q hq d`. -/
theorem verdierDualEig_injective (q : ℝ) (hq : 0 < q) (d : ℤ) :
    Function.Injective (verdierDualEig q hq d) :=
  Function.Involutive.injective (verdierDualEig_involutive q hq d)

/-- `verdierDualEig` reflects `frobWeight q` across the middle weight `d` (`w ↦ 2d - w`). -/
theorem frobWeight_verdierDualEig {q : ℝ} (hq : 1 < q) (d : ℤ) (α : ℂˣ) :
    frobWeight q (verdierDualEig q (zero_lt_one.trans hq) d α) =
      2 * (d : ℝ) - frobWeight q α := by
  unfold verdierDualEig
  rw [frobWeight_tateTwist hq, frobWeight_inv, frobWeight_conjUnit]
  ring

/-- Exact archimedean norm criterion: for $q > 1$, `frobWeight q α = w` holds if and only if
`‖(α : ℂ)‖ = q ^ (w / 2)`. -/
theorem frobWeight_eq_iff_norm {q : ℝ} (hq : 1 < q) (α : ℂˣ) (w : ℝ) :
    frobWeight q α = w ↔ ‖(α : ℂ)‖ = q ^ (w / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hnorm_pos : 0 < ‖(α : ℂ)‖ := norm_pos_iff.mpr α.ne_zero
  have hrpow_pos : 0 < q ^ (w / 2) := Real.rpow_pos_of_pos hq0 (w / 2)
  unfold frobWeight
  constructor
  · intro hw
    have hlog_eq : Real.log ‖(α : ℂ)‖ = Real.log (q ^ (w / 2)) := by
      rw [Real.log_rpow hq0]
      have hmul := (div_eq_iff hlog_pos.ne').mp hw
      linarith
    exact Real.log_injOn_pos hnorm_pos hrpow_pos hlog_eq
  · intro hnorm
    rw [hnorm, Real.log_rpow hq0]
    field_simp [hlog_pos.ne']

/-- Upper archimedean norm inequality criterion `frobWeight q α ≤ w ↔ ‖(α : ℂ)‖ ≤ q ^ (w / 2)`. -/
theorem frobWeight_le_iff_norm {q : ℝ} (hq : 1 < q) (α : ℂˣ) (w : ℝ) :
    frobWeight q α ≤ w ↔ ‖(α : ℂ)‖ ≤ q ^ (w / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hnorm_pos : 0 < ‖(α : ℂ)‖ := norm_pos_iff.mpr α.ne_zero
  have hrpow_pos : 0 < q ^ (w / 2) := Real.rpow_pos_of_pos hq0 (w / 2)
  unfold frobWeight
  rw [div_le_iff₀ hlog_pos, ← Real.log_le_log_iff hnorm_pos hrpow_pos, Real.log_rpow hq0]
  constructor
  · intro h
    linarith
  · intro h
    linarith

private lemma multiset_map_sub_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S T : Multiset α) :
    (S - T).map f = S.map f - T.map f := by
  rw [Multiset.ext]
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp only [Multiset.count_map_eq_count' f _ hf, Multiset.count_sub]
  · have hno : ∀ x, f x ≠ y := forall_not_of_not_exists hy
    have h1 : y ∉ (S - T).map f := fun hmem ↦ by
      obtain ⟨x, _, hfx⟩ := Multiset.mem_map.mp hmem
      exact hno x hfx
    have h2 : y ∉ S.map f - T.map f := fun hmem ↦ by
      have hmemS : y ∈ S.map f := Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem
      obtain ⟨x, _, hfx⟩ := Multiset.mem_map.mp hmemS
      exact hno x hfx
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]

/-- Poincaré–Verdier duality commutes with Grothendieck cancellation `reducedModule`. -/
theorem reducedModule_verdierDual (q : ℝ) (hq : 0 < q) (d : ℤ) (V : VirtualFrobModule) :
    reducedModule (verdierDual q hq d V) = verdierDual q hq d (reducedModule V) := by
  classical
  have hinj := verdierDualEig_injective q hq d
  apply VirtualFrobModule.ext
  · exact (multiset_map_sub_of_injective hinj V.posEig V.negEig).symm
  · exact (multiset_map_sub_of_injective hinj V.negEig V.posEig).symm

/-- Upper Frobenius $q$-weight bound `frobWeight q α ≤ B` on every eigenvalue occurring in `V`. -/
def IsWeightBoundedAbove (q : ℝ) (B : ℝ) (V : VirtualFrobModule) : Prop :=
  ∀ α ∈ supportEig V, frobWeight q α ≤ B

/-- Exact Frobenius $q$-weight purity of weight `w` on every eigenvalue occurring in `V`. -/
def IsPureOfWeight (q : ℝ) (w : ℝ) (V : VirtualFrobModule) : Prop :=
  ∀ α ∈ supportEig V, frobWeight q α = w

/-- **Caraiani Dual Semiperversity Weight Sandwich.** Let `V` be a virtual Frobenius module on a
unitary Shimura variety of rank `n` whose Grothendieck-reduced support satisfies the upper
semiperversity bound `frobWeight q α ≤ (n - 1) + j` and which is Poincaré–Verdier conjugate
self-dual (`GrothendieckEquiv (verdierDual q hq₀ (n - 1) V) V`). Then every surviving eigenvalue
`α ∈ supportEig (reducedModule V)` satisfies BOTH the lower bound `(n - 1) - j ≤ frobWeight q α`
AND the upper bound `frobWeight q α ≤ (n - 1) + j`. -/
theorem caraiani_dual_weight_bounds {q : ℝ} (hq : 1 < q) (n : ℕ) {j : ℝ}
    {V : VirtualFrobModule}
    (hupper : IsWeightBoundedAbove q ((n : ℝ) - 1 + j) (reducedModule V))
    (hdual : GrothendieckEquiv (verdierDual q (zero_lt_one.trans hq) ((n : ℤ) - 1) V) V)
    {α : ℂˣ} (hα : α ∈ supportEig (reducedModule V)) :
    (n : ℝ) - 1 - j ≤ frobWeight q α ∧ frobWeight q α ≤ (n : ℝ) - 1 + j := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hred_eq : verdierDual q hq0 ((n : ℤ) - 1) (reducedModule V) = reducedModule V := by
    rw [← reducedModule_verdierDual]
    exact (grothendieckEquiv_iff_reducedModule_eq _ _).mp hdual
  have hβ_mem : verdierDualEig q hq0 ((n : ℤ) - 1) α ∈ supportEig (reducedModule V) := by
    rw [← hred_eq]
    unfold supportEig verdierDual
    rw [← Multiset.map_add]
    exact Multiset.mem_map_of_mem _ hα
  have hβ_upper : frobWeight q (verdierDualEig q hq0 ((n : ℤ) - 1) α) ≤ (n : ℝ) - 1 + j :=
    hupper _ hβ_mem
  rw [frobWeight_verdierDualEig hq ((n : ℤ) - 1) α] at hβ_upper
  push_cast at hβ_upper
  exact ⟨by linarith, hupper α hα⟩

/-- **Caraiani Off-Prime Middle-Degree Frobenius Purity Theorem (`Duke Math. J.` 161, Thm. 1.2).**
At middle degree ($j = 0$), if `reducedModule V` satisfies upper semiperversity
`frobWeight q α ≤ n - 1` and `V` is Poincaré–Verdier conjugate self-dual of dimension `n - 1`,
then `reducedModule V` is strictly pure of weight `n - 1`, and every surviving eigenvalue `α` has
exact archimedean norm `‖(α : ℂ)‖ = q ^ (((n : ℝ) - 1) / 2)`. -/
theorem caraiani_middle_degree_purity {q : ℝ} (hq : 1 < q) (n : ℕ)
    {V : VirtualFrobModule}
    (hupper : IsWeightBoundedAbove q ((n : ℝ) - 1) (reducedModule V))
    (hdual : GrothendieckEquiv (verdierDual q (zero_lt_one.trans hq) ((n : ℤ) - 1) V) V) :
    IsPureOfWeight q ((n : ℝ) - 1) (reducedModule V) ∧
      ∀ α ∈ supportEig (reducedModule V), ‖(α : ℂ)‖ = q ^ (((n : ℝ) - 1) / 2) := by
  have hupper0 : IsWeightBoundedAbove q ((n : ℝ) - 1 + 0) (reducedModule V) := by
    simpa only [add_zero] using hupper
  have hpure : IsPureOfWeight q ((n : ℝ) - 1) (reducedModule V) := by
    intro α hα
    have hbounds := caraiani_dual_weight_bounds hq n hupper0 hdual hα
    linarith
  refine ⟨hpure, fun α hα ↦ ?_⟩
  exact (frobWeight_eq_iff_norm hq α ((n : ℝ) - 1)).mp (hpure α hα)

/-! ### 4. General-Rank Mazur Chain Realizations ($n = 2, 3$) -/
/-- Closed ground producer: rank-2 basic Harris–Taylor Newton polygon $(1/2, 1/2)$. -/
def basicPolygonRank2 : NewtonPolygon 2 := constPolygon 2 (1 / 2)

/-- Closed ground producer: rank-2 ordinary Harris–Taylor Hodge/Newton polygon $(1, 0)$. -/
def ordPolygonRank2 : NewtonPolygon 2 := ⟨![1, 0]⟩

/-- Closed ground producer: rank-3 basic unitary Shimura Newton polygon $(1, 1, 1)$. -/
def basicPolygonRank3 : NewtonPolygon 3 := constPolygon 3 1

/-- Closed ground producer: rank-3 intermediate unitary Shimura Newton polygon $(3/2, 1, 1/2)$. -/
def interPolygonRank3 : NewtonPolygon 3 := ⟨![3 / 2, 1, 1 / 2]⟩

/-- Closed ground producer: rank-3 ordinary unitary Shimura Hodge/Newton polygon $(2, 1, 0)$. -/
def ordPolygonRank3 : NewtonPolygon 3 := ⟨![2, 1, 0]⟩

private lemma isAntitonePolygon_vec2 {a b : ℚ} (hab : b ≤ a) : IsAntitonePolygon ⟨![a, b]⟩ := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
  · fin_cases j
    · simp at hij
    · exact le_rfl

private lemma isAntitonePolygon_vec3 {a b c : ℚ} (hab : b ≤ a) (hbc : c ≤ b) :
    IsAntitonePolygon ⟨![a, b, c]⟩ := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
    · exact hbc.trans hab
  · fin_cases j
    · simp at hij
    · exact le_rfl
    · exact hbc
  · fin_cases j
    · simp at hij
    · simp at hij
    · exact le_rfl

private lemma mazurDominates_vec3 {P Q : NewtonPolygon 3}
    (h1 : P.slope 0 ≤ Q.slope 0)
    (h2 : P.slope 0 + P.slope 1 ≤ Q.slope 0 + Q.slope 1)
    (h3 : P.slope 0 + P.slope 1 + P.slope 2 = Q.slope 0 + Q.slope 1 + Q.slope 2) :
    MazurDominates P Q := by
  have htotP : totalSlope P = P.slope 0 + P.slope 1 + P.slope 2 := by
    simp [totalSlope, Fin.sum_univ_three, add_assoc]
  have htotQ : totalSlope Q = Q.slope 0 + Q.slope 1 + Q.slope 2 := by
    simp [totalSlope, Fin.sum_univ_three, add_assoc]
  refine ⟨fun k hk ↦ ?_, by linarith⟩
  rcases k with _ | _ | _ | _ | k
  · simp
  · rw [partialSum_succ_of_lt _ (by omega), partialSum_succ_of_lt _ (by omega),
      partialSum_zero, partialSum_zero, zero_add, zero_add]
    exact h1
  · rw [partialSum_succ_of_lt _ (by omega), partialSum_succ_of_lt _ (by omega),
      partialSum_succ_of_lt _ (by omega), partialSum_succ_of_lt _ (by omega),
      partialSum_zero, partialSum_zero, zero_add, zero_add]
    exact h2
  · rw [partialSum_eq_totalSlope, partialSum_eq_totalSlope]
    linarith
  · omega

private lemma isBreakIntegral_vec3 {f : ℕ} (hf : 1 ≤ f) {a b c : ℚ} {m1 m2 m3 : ℤ}
    (htot : a + b + c = m3) (h1 : (f : ℚ) * a = m1) (h2 : (f : ℚ) * (a + b) = m2) :
    IsBreakIntegral f ⟨![a, b, c]⟩ := by
  refine ⟨hf, ⟨m3, by simpa [totalSlope, Fin.sum_univ_three, add_assoc] using htot⟩, ?_⟩
  intro k hk hk0 _
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · refine ⟨m1, ?_⟩
    rw [partialSum_succ_of_lt _ (by omega), partialSum_zero, zero_add]
    exact h1
  · refine ⟨m2, ?_⟩
    rw [partialSum_succ_of_lt _ (by omega), partialSum_succ_of_lt _ (by omega),
      partialSum_zero, zero_add]
    exact h2

/-- Verification of antitone ordering, Dieudonné–Manin breakpoint integrality, and Mazur dominance
on the rank-2 Harris–Taylor polygons `basicPolygonRank2` and `ordPolygonRank2`. -/
theorem mazur_chain_rank2 : IsAntitonePolygon basicPolygonRank2 ∧
      IsAntitonePolygon ordPolygonRank2 ∧
      IsBreakIntegral 1 basicPolygonRank2 ∧
      IsBreakIntegral 1 ordPolygonRank2 ∧
      MazurDominates basicPolygonRank2 ordPolygonRank2 := by
  have hant_ord : IsAntitonePolygon ordPolygonRank2 := isAntitonePolygon_vec2 (by norm_num)
  refine ⟨isAntitonePolygon_constPolygon 2 (1 / 2), hant_ord, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, ⟨1, by norm_num [basicPolygonRank2]⟩, fun k hk hk0 hlt ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    norm_num [basicPolygonRank2] at hlt
  · refine ⟨le_rfl, ⟨1, by simp [ordPolygonRank2, totalSlope, Fin.sum_univ_two]⟩,
      fun k hk hk0 _ ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨1, ?_⟩
    rw [partialSum_succ_of_lt ordPolygonRank2 (by omega), partialSum_zero]
    norm_num [ordPolygonRank2]
  · have hdom := mazurDominates_constPolygon_of_antitone (by decide : 1 ≤ 2) hant_ord
    have hts : totalSlope ordPolygonRank2 / ((2 : ℕ) : ℚ) = 1 / 2 := by
      norm_num [ordPolygonRank2, totalSlope, Fin.sum_univ_two]
    rwa [hts] at hdom

/-- Verification of antitone ordering, Kottwitz / Dieudonné–Manin breakpoint integrality, and the
two-step Mazur chain $(1, 1, 1) \preceq (3/2, 1, 1/2) \preceq (2, 1, 0)$ in rank $n = 3$. -/
theorem mazur_chain_rank3 : IsAntitonePolygon interPolygonRank3 ∧
      IsAntitonePolygon ordPolygonRank3 ∧
      IsBreakIntegral 2 interPolygonRank3 ∧
      IsBreakIntegral 1 ordPolygonRank3 ∧
      MazurDominates basicPolygonRank3 interPolygonRank3 ∧
      MazurDominates interPolygonRank3 ordPolygonRank3 := by
  have hant_int : IsAntitonePolygon interPolygonRank3 :=
    isAntitonePolygon_vec3 (by norm_num) (by norm_num)
  have hdom1 : MazurDominates basicPolygonRank3 interPolygonRank3 := by
    have hdom := mazurDominates_constPolygon_of_antitone (by decide : 1 ≤ 3) hant_int
    have hts : totalSlope interPolygonRank3 / ((3 : ℕ) : ℚ) = 1 := by
      norm_num [interPolygonRank3, totalSlope, Fin.sum_univ_three]
    rwa [hts] at hdom
  exact ⟨hant_int, isAntitonePolygon_vec3 (by norm_num) (by norm_num),
    isBreakIntegral_vec3 (by decide) (m1 := 3) (m2 := 5) (m3 := 3)
      (by norm_num) (by norm_num) (by norm_num),
    isBreakIntegral_vec3 le_rfl (m1 := 2) (m2 := 3) (m3 := 3)
      (by norm_num) (by norm_num) (by norm_num),
    hdom1,
    mazurDominates_vec3 (by norm_num [interPolygonRank3, ordPolygonRank3])
      (by norm_num [interPolygonRank3, ordPolygonRank3])
      (by norm_num [interPolygonRank3, ordPolygonRank3])⟩

/-- Explicit closed Frobenius unit $\sqrt{5} \in \mathbb{C}^\times$ (pure of weight $1$ at $q = 5$
in rank $n = 2$). -/
noncomputable def sqrtFiveUnit : ℂˣ := qRpowUnit 5 (by norm_num) (1 / 2)

/-- Explicit closed Frobenius unit $-\sqrt{5} \in \mathbb{C}^\times$ (pure of weight $1$ at
$q = 5$ in rank $n = 2$). -/
noncomputable def negSqrtFiveUnit : ℂˣ := -sqrtFiveUnit

/-- Explicit closed Frobenius unit $5 \in \mathbb{C}^\times$ (weight $2$ at $q = 5$). -/
noncomputable def fiveUnit : ℂˣ := qScalarUnit 5 (by norm_num)

/-- Explicit closed Frobenius unit $7 \in \mathbb{C}^\times$ (pure of weight $2$ at $q = 7$ in
rank $n = 3$). -/
noncomputable def sevenUnit : ℂˣ := qScalarUnit 7 (by norm_num)

/-- Explicit closed Frobenius unit $-7 \in \mathbb{C}^\times$ (pure of weight $2$ at $q = 7$ in
rank $n = 3$). -/
noncomputable def negSevenUnit : ℂˣ := -sevenUnit

/-- Explicit closed Frobenius unit $49 \in \mathbb{C}^\times$ (weight $4$ at $q = 7$). -/
noncomputable def fortyNineUnit : ℂˣ := sevenUnit ^ (2 : ℕ)

/-- Closed ground producer: rank-2 cuspidal virtual Frobenius module at $q = 5$ with pure weight-1
eigenvalues $\{\sqrt{5}, -\sqrt{5}\}$. -/
noncomputable def cuspidalModRank2 : VirtualFrobModule := ⟨{sqrtFiveUnit, negSqrtFiveUnit}, 0⟩

/-- Closed ground producer: rank-2 boundary Eisenstein virtual Frobenius module at $q = 5$ with
mixed eigenvalues $\{1, 5\}$ of weights $0$ and $2$. -/
noncomputable def eisensteinModRank2 : VirtualFrobModule := ⟨{1, fiveUnit}, 0⟩

/-- Closed ground producer: rank-3 cuspidal virtual Frobenius module at $q = 7$ with pure weight-2
eigenvalues $\{7, -7\}$. -/
noncomputable def cuspidalModRank3 : VirtualFrobModule := ⟨{sevenUnit, negSevenUnit}, 0⟩

/-- Closed ground producer: rank-3 boundary virtual Frobenius module at $q = 7$ with mixed
eigenvalues $\{1, 49\}$ of weights $0$ and $4$. -/
noncomputable def boundaryModRank3 : VirtualFrobModule := ⟨{1, fortyNineUnit}, 0⟩

/-- Trivial rank-1 unit virtual Frobenius module $\{1\}$ serving as the neutral tensor factor on
point-like or étale leaf factors. -/
def unitFrobMod : VirtualFrobModule := ⟨{1}, 0⟩

end ShimuraVariety.OffprimeFrobeniusPurity
