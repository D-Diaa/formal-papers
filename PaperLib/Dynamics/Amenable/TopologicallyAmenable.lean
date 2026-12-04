module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.GroupTheory.Amenable.Basic

import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Topologically Amenable Group Actions and the GGKN Paradoxical Triple Theorem

This module develops **topologically amenable** left group actions on topological spaces via
continuous maps into the $\ell^1(G)$-probability simplex, establishes persistence under discrete
amenability and subgroup restriction, proves the Gardella–Geffen–Kranz–Naryshkin (GGKN)
paradoxical-triple theorem for topologically amenable actions of groups containing
`FreeGroup (Fin 2)`, and exhibits the obstruction from invariant Borel probability measures
together with concrete `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `MulAction.IsProbVector`, `MulAction.isProbVector_def`, `MulAction.isProbVector_iff`:
  discrete probability vectors inside `lp (fun _ : G ↦ ℝ) 1`.
* `MulAction.leftTranslateL1`, `MulAction.leftTranslateL1_def`,
  `MulAction.leftTranslateL1_apply`, `MulAction.norm_leftTranslateL1`,
  `MulAction.isProbVector_leftTranslateL1`, `MulAction.tsum_set_leftTranslateL1`:
  isometric left translation on `lp (fun _ : G ↦ ℝ) 1`.
* `MulAction.IsTopologicallyAmenable`, `MulAction.isTopologicallyAmenable_def`,
  `MulAction.isTopologicallyAmenable_iff`, `MulAction.isTopologicallyAmenable_iff_tendsto_sSup`:
  topological amenability of a left group action via continuous approximately equivariant maps
  `X → lp (fun _ : G ↦ ℝ) 1`.
* `MulAction.isTopologicallyAmenable_of_amenable`: every action of a countable discrete amenable
  group is topologically amenable.
* `MulAction.IsTopologicallyAmenable.compHom_injective`: topological amenability passes along any
  injective group homomorphism via right-coset summation.
* `MulAction.exists_paradoxical_triple_of_isTopologicallyAmenable`: the
  Gardella–Geffen–Kranz–Naryshkin (GGKN) paradoxical-triple theorem for topologically amenable
  actions of groups containing `FreeGroup (Fin 2)`.
* `MulAction.not_paradoxical_triple_of_four_le_card_of_invariantProbMeasure`,
  `MulAction.not_exists_paradoxical_triple_of_invariantProbMeasure`,
  `MulAction.not_isTopologicallyAmenable_of_exists_invariantProbMeasure`:
  invariant Borel probability measure obstruction to the GGKN conclusion and topological
  amenability.
* `MulAction.trivialMulAction`, `MulAction.trivialMulAction_smul`,
  `MulAction.isTopologicallyAmenable_multiplicative_int_bool`,
  `MulAction.not_isTopologicallyAmenable_freeGroup_bool`:
  `[Nontrivial]` positive and negative witnesses on `Bool`.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal Pointwise Topology

namespace MulAction

/-! ### 1. Probability vectors and left translation in `ℓ¹(G)` -/

section L1Prob

variable {G : Type*}

private lemma lp_one_summable_norm (v : lp (fun _ : G ↦ ℝ) 1) :
    Summable (fun g : G ↦ ‖v g‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp v).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

private lemma lp_one_summable_abs (v : lp (fun _ : G ↦ ℝ) 1) :
    Summable (fun g : G ↦ |v g|) :=
  lp_one_summable_norm v

private lemma lp_one_summable (v : lp (fun _ : G ↦ ℝ) 1) : Summable (v : G → ℝ) :=
  (lp_one_summable_norm v).of_norm

private lemma lp_one_norm_eq_tsum_abs (v : lp (fun _ : G ↦ ℝ) 1) :
    ‖v‖ = ∑' g : G, |v g| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

private lemma abs_tsum_le_tsum_abs {α : Type*} {f : α → ℝ} (hf : Summable fun a ↦ |f a|) :
    |∑' a : α, f a| ≤ ∑' a : α, |f a| := by
  change ‖∑' a : α, f a‖ ≤ ∑' a : α, ‖f a‖
  exact norm_tsum_le_tsum_norm hf

/-- A vector `v` in `ℓ¹(G)` is a **probability vector** if every coordinate is nonnegative and its
total sum equals `1`. -/
def IsProbVector (v : lp (fun _ : G ↦ ℝ) 1) : Prop :=
  (∀ g : G, 0 ≤ v g) ∧ ∑' g : G, v g = 1

/-- Definitional unfolding of `MulAction.IsProbVector`. -/
theorem isProbVector_def (v : lp (fun _ : G ↦ ℝ) 1) :
    IsProbVector v = ((∀ g : G, 0 ≤ v g) ∧ ∑' g : G, v g = 1) := (rfl)

/-- Equivalence characterization of `MulAction.IsProbVector`. -/
theorem isProbVector_iff {v : lp (fun _ : G ↦ ℝ) 1} :
    IsProbVector v ↔ (∀ g : G, 0 ≤ v g) ∧ ∑' g : G, v g = 1 := Iff.rfl

/-- Every coordinate of a probability vector is nonnegative. -/
theorem IsProbVector.nonneg {v : lp (fun _ : G ↦ ℝ) 1} (hv : IsProbVector v) (g : G) :
    0 ≤ v g := hv.1 g

/-- The coordinates of a probability vector sum to `1`. -/
theorem IsProbVector.tsum_eq_one {v : lp (fun _ : G ↦ ℝ) 1} (hv : IsProbVector v) :
    ∑' g : G, v g = 1 := hv.2

/-- A probability vector in `ℓ¹(G)` has `ℓ¹`-norm `1`. -/
theorem IsProbVector.norm_eq_one {v : lp (fun _ : G ↦ ℝ) 1} (hv : IsProbVector v) :
    ‖v‖ = 1 :=
  (lp_one_norm_eq_tsum_abs v).trans <|
    (tsum_congr fun g ↦ abs_of_nonneg (hv.nonneg g)).trans hv.tsum_eq_one

private lemma summable_ite_lp_one (v : lp (fun _ : G ↦ ℝ) 1) (S : Set G)
    [DecidablePred (· ∈ S)] :
    Summable (fun g : G ↦ if g ∈ S then v g else 0) :=
  (lp_one_summable_abs v).of_norm_bounded fun _ ↦ by split_ifs <;> simp

private lemma summable_ite_abs_lp_one (v : lp (fun _ : G ↦ ℝ) 1) (S : Set G)
    [DecidablePred (· ∈ S)] :
    Summable (fun g : G ↦ |if g ∈ S then v g else 0|) :=
  (lp_one_summable_abs v).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun _ ↦ by split_ifs <;> simp

/-- The partial mass of a probability vector over any subset `S` is nonnegative. -/
theorem IsProbVector.tsum_ite_nonneg {v : lp (fun _ : G ↦ ℝ) 1} (hv : IsProbVector v)
    (S : Set G) [DecidablePred (· ∈ S)] :
    0 ≤ ∑' g : G, if g ∈ S then v g else 0 :=
  tsum_nonneg fun g ↦ by
    split_ifs
    · exact hv.nonneg g
    · exact le_rfl

/-- The partial mass of a probability vector over any subset `S` is at most `1`. -/
theorem IsProbVector.tsum_ite_le_one {v : lp (fun _ : G ↦ ℝ) 1} (hv : IsProbVector v)
    (S : Set G) [DecidablePred (· ∈ S)] :
    (∑' g : G, if g ∈ S then v g else 0) ≤ 1 :=
  ((summable_ite_lp_one v S).tsum_le_tsum
    (fun g ↦ by
      split_ifs
      · exact le_rfl
      · exact hv.nonneg g) (lp_one_summable v)).trans_eq hv.tsum_eq_one

/-- The Dirac basis vector `lp.single 1 g 1` is a probability vector. -/
theorem isProbVector_single_one [DecidableEq G] (g : G) :
    IsProbVector (lp.single 1 g (1 : ℝ)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [lp.coeFn_single]; by_cases hg : h = g <;> simp [hg]
  · rw [lp.coeFn_single, tsum_eq_single g]
    · simp
    · intro h hne; simp [hne]

section LeftTranslate

variable [Group G]

private lemma memℓp_leftTranslate (g : G) (v : lp (fun _ : G ↦ ℝ) 1) :
    Memℓp (fun h : G ↦ v (g⁻¹ * h)) 1 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hsum : Summable (fun h : G ↦ ‖v (g⁻¹ * h)‖) :=
    (Equiv.mulLeft g⁻¹).summable_iff.2 (lp_one_summable_norm v)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum

/-- Left translation of `v : ℓ¹(G)` by `g : G`, defined coordinatewise by
`(leftTranslateL1 g v) h = v (g⁻¹ * h)`. -/
def leftTranslateL1 (g : G) (v : lp (fun _ : G ↦ ℝ) 1) : lp (fun _ : G ↦ ℝ) 1 :=
  ⟨fun h ↦ v (g⁻¹ * h), memℓp_leftTranslate g v⟩

/-- Definitional unfolding of `MulAction.leftTranslateL1`. -/
theorem leftTranslateL1_def (g : G) (v : lp (fun _ : G ↦ ℝ) 1) :
    (leftTranslateL1 g v : G → ℝ) = fun h ↦ v (g⁻¹ * h) := (rfl)

/-- Coordinate evaluation of `MulAction.leftTranslateL1`. -/
@[simp, grind =]
theorem leftTranslateL1_apply (g : G) (v : lp (fun _ : G ↦ ℝ) 1) (h : G) :
    leftTranslateL1 g v h = v (g⁻¹ * h) := (rfl)

/-- Left translation by `1` is the identity. -/
@[simp]
theorem leftTranslateL1_one (v : lp (fun _ : G ↦ ℝ) 1) : leftTranslateL1 (1 : G) v = v := by
  ext h; simp

/-- Composition law for left translation on `ℓ¹(G)`. -/
@[simp]
theorem leftTranslateL1_mul (g₁ g₂ : G) (v : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslateL1 g₁ (leftTranslateL1 g₂ v) = leftTranslateL1 (g₁ * g₂) v := by
  ext h; simp [mul_assoc]

/-- Left translation preserves `0`. -/
@[simp]
theorem leftTranslateL1_zero (g : G) : leftTranslateL1 g (0 : lp (fun _ : G ↦ ℝ) 1) = 0 := by
  ext h; simp

/-- Left translation preserves addition. -/
@[simp]
theorem leftTranslateL1_add (g : G) (u v : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslateL1 g (u + v) = leftTranslateL1 g u + leftTranslateL1 g v := by
  ext h; simp

/-- Left translation preserves subtraction. -/
@[simp]
theorem leftTranslateL1_sub (g : G) (u v : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslateL1 g (u - v) = leftTranslateL1 g u - leftTranslateL1 g v := by
  ext h; simp

/-- Left translation preserves scalar multiplication. -/
@[simp]
theorem leftTranslateL1_smul (g : G) (c : ℝ) (v : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslateL1 g (c • v) = c • leftTranslateL1 g v := by
  ext h; simp

/-- Left translation is an isometry on `ℓ¹(G)`. -/
@[simp]
theorem norm_leftTranslateL1 (g : G) (v : lp (fun _ : G ↦ ℝ) 1) :
    ‖leftTranslateL1 g v‖ = ‖v‖ := by
  rw [lp_one_norm_eq_tsum_abs, lp_one_norm_eq_tsum_abs]
  exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h : G ↦ |v h|)

/-- Left translation preserves probability vectors. -/
theorem isProbVector_leftTranslateL1 (g : G) (v : lp (fun _ : G ↦ ℝ) 1) :
    IsProbVector (leftTranslateL1 g v) ↔ IsProbVector v := by
  have hsum : ∑' h : G, leftTranslateL1 g v h = ∑' h : G, v h :=
    (Equiv.mulLeft g⁻¹).tsum_eq (v : G → ℝ)
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun h ↦ by simpa using h0 (g * h), hsum ▸ h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun h ↦ h0 (g⁻¹ * h), hsum.trans h1⟩⟩

/-- Left translation shifts the `ℓ¹`-mass of any subset `S : Set G` equivariantly. -/
theorem tsum_set_leftTranslateL1 (g : G) (v : lp (fun _ : G ↦ ℝ) 1) (S : Set G)
    [DecidablePred (· ∈ g • S)] [DecidablePred (· ∈ S)] :
    (∑' h : G, if h ∈ g • S then leftTranslateL1 g v h else 0) =
      ∑' h : G, if h ∈ S then v h else 0 := by
  have heq : (fun h : G ↦ if h ∈ g • S then leftTranslateL1 g v h else 0) =
      fun h : G ↦ (fun k : G ↦ if k ∈ S then v k else 0) ((Equiv.mulLeft g⁻¹) h) := by
    ext h
    change (if h ∈ g • S then v (g⁻¹ * h) else 0) = if g⁻¹ * h ∈ S then v (g⁻¹ * h) else 0
    by_cases hh : g⁻¹ * h ∈ S
    · have hh' : h ∈ g • S := by rwa [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
      simp [hh, hh']
    · have hh' : h ∉ g • S := by rwa [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
      simp [hh, hh']
  rw [heq]
  exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k : G ↦ if k ∈ S then v k else 0)

/-- Evaluating the mass of `leftTranslateL1 g v` on `S` pulls `S` back by `g⁻¹ • S`. -/
theorem tsum_ite_leftTranslateL1 (g : G) (v : lp (fun _ : G ↦ ℝ) 1) (S : Set G)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ g⁻¹ • S)] :
    (∑' h : G, if h ∈ S then leftTranslateL1 g v h else 0) =
      ∑' h : G, if h ∈ g⁻¹ • S then v h else 0 := by
  have heq : (fun h : G ↦ if h ∈ S then leftTranslateL1 g v h else 0) =
      fun h : G ↦ (fun k : G ↦ if k ∈ g⁻¹ • S then v k else 0) ((Equiv.mulLeft g⁻¹) h) := by
    ext h
    change (if h ∈ S then v (g⁻¹ * h) else 0) = if g⁻¹ * h ∈ g⁻¹ • S then v (g⁻¹ * h) else 0
    by_cases hh : h ∈ S
    · have hh' : g⁻¹ * h ∈ g⁻¹ • S := smul_mem_smul_set hh
      simp [hh, hh']
    · have hh' : g⁻¹ * h ∉ g⁻¹ • S := by
        rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_inv_cancel_left]
      simp [hh, hh']
  rw [heq]
  exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k : G ↦ if k ∈ g⁻¹ • S then v k else 0)

end LeftTranslate

end L1Prob

/-! ### 2. Topological amenability of group actions -/

section Defs

variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]

/-- A left action of `G` on a topological space `X` is **topologically amenable** if there exists
a sequence of continuous maps `μ n : C(X, ℓ¹(G))` taking values in probability vectors such that
`‖leftTranslateL1 g (μ n x) - μ n (g • x)‖ → 0` uniformly in `x : X` for each `g : G`. -/
def IsTopologicallyAmenable : Prop :=
  ∃ μ : ℕ → C(X, lp (fun _ : G ↦ ℝ) 1),
    (∀ n x, IsProbVector (μ n x)) ∧
      ∀ g : G, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖ < ε

/-- Definitional unfolding of `MulAction.IsTopologicallyAmenable`. -/
theorem isTopologicallyAmenable_def :
    IsTopologicallyAmenable G X =
      (∃ μ : ℕ → C(X, lp (fun _ : G ↦ ℝ) 1),
        (∀ n x, IsProbVector (μ n x)) ∧
          ∀ g : G, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
            ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖ < ε) := (rfl)

end Defs

section Basic

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- Equivalence characterization of `MulAction.IsTopologicallyAmenable`. -/
theorem isTopologicallyAmenable_iff :
    IsTopologicallyAmenable G X ↔
      ∃ μ : ℕ → C(X, lp (fun _ : G ↦ ℝ) 1),
        (∀ n x, IsProbVector (μ n x)) ∧
          ∀ g : G, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
            ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖ < ε := Iff.rfl

private lemma bddAbove_range_norm_sub (μ : C(X, lp (fun _ : G ↦ ℝ) 1))
    (hprob : ∀ x : X, IsProbVector (μ x)) (g : G) :
    BddAbove (Set.range fun x : X ↦ ‖leftTranslateL1 g (μ x) - μ (g • x)‖) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc
    ‖leftTranslateL1 g (μ x) - μ (g • x)‖
        ≤ ‖leftTranslateL1 g (μ x)‖ + ‖μ (g • x)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [norm_leftTranslateL1, (hprob x).norm_eq_one, (hprob (g • x)).norm_eq_one]
    _ = 2 := by norm_num

/-- On a nonempty topological space `X`, `IsTopologicallyAmenable G X` is equivalent to the
uniform supremum norm `sSup (Set.range fun x ↦ ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖)`
tending to `0` for every `g : G`. -/
theorem isTopologicallyAmenable_iff_tendsto_sSup [Nonempty X] :
    IsTopologicallyAmenable G X ↔
      ∃ μ : ℕ → C(X, lp (fun _ : G ↦ ℝ) 1),
        (∀ n x, IsProbVector (μ n x)) ∧
          ∀ g : G, Tendsto (fun n ↦
            sSup (Set.range fun x : X ↦ ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖))
            atTop (𝓝 0) := by
  constructor
  · rintro ⟨μ, hprob, hlim⟩
    refine ⟨μ, hprob, fun g ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hlim g (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : sSup (Set.range fun x : X ↦ ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖) ≤ ε / 2 :=
      csSup_le (Set.range_nonempty _) <| by rintro _ ⟨x, rfl⟩; exact (hN n hn x).le
    have h0 : 0 ≤ sSup (Set.range fun x : X ↦ ‖leftTranslateL1 g (μ n x) - μ n (g • x)‖) := by
      inhabit X
      exact (norm_nonneg _).trans
        (le_csSup (bddAbove_range_norm_sub (μ n) (hprob n) g) ⟨default, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith
  · rintro ⟨μ, hprob, hlim⟩
    refine ⟨μ, hprob, fun g ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim g) ε hε
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hsup := hN n hn
    rw [Real.dist_eq, sub_zero] at hsup
    exact (le_csSup (bddAbove_range_norm_sub (μ n) (hprob n) g) ⟨x, rfl⟩).trans_lt
      ((le_abs_self _).trans_lt hsup)

/-- Every action of a countable discrete amenable group on any topological space is topologically
amenable (witnessed by constant maps taking finitely supported Reiter probability vectors). -/
theorem isTopologicallyAmenable_of_amenable [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] [Countable G] :
    IsTopologicallyAmenable G X := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat G
  let K : ℕ → Finset G := fun n ↦ (Finset.range n).image enum
  have hchoose : ∀ n : ℕ, ∃ p : G → ℝ, 0 ≤ p ∧ p.HasFiniteSupport ∧ ∑' x : G, p x = 1 ∧
      ∑ g ∈ K n, ∑' x : G, |p (g⁻¹ * x) - p x| < (1 : ℝ) / (n + 1) :=
    fun n ↦ TauCeti.Amenable.exists_sum_tsum_abs_sub_lt (K n) (by positivity)
  choose p hp0 hpfin hp1 hpreiter using hchoose
  have hmem : ∀ n : ℕ, Memℓp (p n) 1 := fun n ↦ by
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun x : G ↦ ‖p n x‖) :=
      summable_of_ne_finset_zero (s := (hpfin n).toFinset) fun x hx ↦ by
        have hx0 : p n x = 0 := by by_contra hne; exact hx ((hpfin n).mem_toFinset.2 hne)
        simp [hx0]
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum
  let v : ℕ → lp (fun _ : G ↦ ℝ) 1 := fun n ↦ ⟨p n, hmem n⟩
  refine ⟨fun n ↦ ContinuousMap.const X (v n), fun n _ ↦ ⟨fun g ↦ hp0 n g, hp1 n⟩, ?_⟩
  intro g ε hε
  obtain ⟨m, rfl⟩ := henum g
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨max (m + 1) M, fun n hn x ↦ ?_⟩
  have hmemK : enum m ∈ K n := Finset.mem_image.2
    ⟨m, Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self m) (le_trans (le_max_left _ _) hn)),
      rfl⟩
  have hnorm : ‖leftTranslateL1 (enum m) (v n) - v n‖ =
      ∑' y : G, |p n ((enum m)⁻¹ * y) - p n y| := by
    rw [lp_one_norm_eq_tsum_abs]
    refine tsum_congr fun y ↦ ?_
    change |leftTranslateL1 (enum m) (v n) y - v n y| = _
    simp [v]
  have hsum_le : ∑' y : G, |p n ((enum m)⁻¹ * y) - p n y| ≤
      ∑ h ∈ K n, ∑' y : G, |p n (h⁻¹ * y) - p n y| :=
    Finset.single_le_sum (f := fun h : G ↦ ∑' y : G, |p n (h⁻¹ * y) - p n y|)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) hmemK
  have hinv_le : (1 : ℝ) / (n + 1) ≤ 1 / (M + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_trans (le_max_right _ _) hn))
  simpa only [ContinuousMap.const_apply, hnorm] using
    hsum_le.trans_lt ((hpreiter n).trans_le hinv_le |>.trans hM)

end Basic

/-! ### 3. Restriction along injective homomorphisms via right-coset summation -/

section CompHom

private def rightCosetRel {G H : Type*} [Group G] [Group H] (φ : H →* G) : Setoid G where
  r g₁ g₂ := ∃ h : H, φ h * g₁ = g₂
  iseqv :=
    { refl := fun g ↦ ⟨1, by simp⟩
      symm := fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [← hh, ← mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, one_mul]⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by rw [map_mul, mul_assoc, hh₁, hh₂]⟩ }

private def cosetSectionEquiv {G H : Type*} [Group G] [Group H] (φ : H →* G)
    (hφ : Function.Injective φ) :
    H × Quotient (rightCosetRel φ) ≃ G where
  toFun p := φ p.1 * Quotient.out p.2
  invFun g :=
    let q : Quotient (rightCosetRel φ) := Quotient.mk (rightCosetRel φ) g
    (Classical.choose (Quotient.exact (Quotient.out_eq q)), q)
  left_inv := fun ⟨k, q⟩ ↦ by
    have hrel : (rightCosetRel φ).r (Quotient.out q) (φ k * Quotient.out q) := ⟨k, rfl⟩
    have hq' : Quotient.mk (rightCosetRel φ) (φ k * Quotient.out q) = q :=
      (Quotient.sound hrel).symm.trans (Quotient.out_eq q)
    set q' : Quotient (rightCosetRel φ) := Quotient.mk (rightCosetRel φ) (φ k * Quotient.out q)
    have hspec : φ (Classical.choose (Quotient.exact (Quotient.out_eq q'))) * Quotient.out q' =
        φ k * Quotient.out q := Classical.choose_spec (Quotient.exact (Quotient.out_eq q'))
    set h : H := Classical.choose (Quotient.exact (Quotient.out_eq q'))
    change (h, q') = (k, q)
    exact Prod.ext (hφ (mul_right_cancel (by simpa only [hq'] using hspec))) hq'
  right_inv g := Classical.choose_spec (Quotient.exact
    (Quotient.out_eq (Quotient.mk (rightCosetRel φ) g)))

private def cosetSumL1 {G H : Type*} [Group G] [Group H] (φ : H →* G)
    (hφ : Function.Injective φ) :
    lp (fun _ : G ↦ ℝ) 1 →L[ℝ] lp (fun _ : H ↦ ℝ) 1 := by
  let Q := Quotient (rightCosetRel φ)
  let ψ := cosetSectionEquiv φ hφ
  have hsum_abs (v : lp (fun _ : G ↦ ℝ) 1) : Summable (fun p : H × Q ↦ |v (ψ p)|) :=
    ψ.summable_iff.2 (lp_one_summable_abs v)
  have hfiber (v : lp (fun _ : G ↦ ℝ) 1) (k : H) : Summable (fun q : Q ↦ v (ψ (k, q))) :=
    ((hsum_abs v).prod_factor k).of_abs
  have hle_fiber (v : lp (fun _ : G ↦ ℝ) 1) (k : H) :
      |∑' q : Q, v (ψ (k, q))| ≤ ∑' q : Q, |v (ψ (k, q))| :=
    abs_tsum_le_tsum_abs ((hsum_abs v).prod_factor k)
  have hmem (v : lp (fun _ : G ↦ ℝ) 1) : Memℓp (fun k : H ↦ ∑' q : Q, v (ψ (k, q))) 1 := by
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    exact ((hsum_abs v).prod).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hle_fiber v)
  let toFun (v : lp (fun _ : G ↦ ℝ) 1) : lp (fun _ : H ↦ ℝ) 1 :=
    ⟨fun k ↦ ∑' q : Q, v (ψ (k, q)), hmem v⟩
  have hnorm_le (v : lp (fun _ : G ↦ ℝ) 1) : ‖toFun v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul, lp_one_norm_eq_tsum_abs, lp_one_norm_eq_tsum_abs]
    have hsum_to : Summable (fun k : H ↦ |toFun v k|) :=
      ((hsum_abs v).prod).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hle_fiber v)
    exact (Summable.tsum_le_tsum (hle_fiber v) hsum_to ((hsum_abs v).prod)).trans_eq <|
      ((hsum_abs v).tsum_prod).symm.trans (ψ.tsum_eq (fun g ↦ |v g|))
  let L : lp (fun _ : G ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : H ↦ ℝ) 1 :=
    { toFun := toFun
      map_add' := fun u v ↦ by ext k; exact (hfiber u k).tsum_add (hfiber v k)
      map_smul' := fun c v ↦ by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
  exact L.mkContinuous 1 fun v ↦ hnorm_le v

private lemma cosetSumL1_apply {G H : Type*} [Group G] [Group H] (φ : H →* G)
    (hφ : Function.Injective φ) (v : lp (fun _ : G ↦ ℝ) 1) (k : H) :
    cosetSumL1 φ hφ v k = ∑' q : Quotient (rightCosetRel φ), v (φ k * Quotient.out q) := rfl

private lemma norm_cosetSumL1_le {G H : Type*} [Group G] [Group H] (φ : H →* G)
    (hφ : Function.Injective φ) (v : lp (fun _ : G ↦ ℝ) 1) :
    ‖cosetSumL1 φ hφ v‖ ≤ ‖v‖ := by
  let Q := Quotient (rightCosetRel φ)
  let ψ := cosetSectionEquiv φ hφ
  have hsum_abs : Summable (fun p : H × Q ↦ |v (ψ p)|) :=
    ψ.summable_iff.2 (lp_one_summable_abs v)
  have hle_fiber (k : H) : |cosetSumL1 φ hφ v k| ≤ ∑' q : Q, |v (ψ (k, q))| := by
    rw [cosetSumL1_apply]; exact abs_tsum_le_tsum_abs (hsum_abs.prod_factor k)
  rw [lp_one_norm_eq_tsum_abs, lp_one_norm_eq_tsum_abs]
  exact (Summable.tsum_le_tsum hle_fiber (lp_one_summable_abs (cosetSumL1 φ hφ v))
    hsum_abs.prod).trans_eq <| hsum_abs.tsum_prod.symm.trans (ψ.tsum_eq (fun g ↦ |v g|))

private lemma cosetSumL1_isProbVector {G H : Type*} [Group G] [Group H] (φ : H →* G)
    (hφ : Function.Injective φ) {v : lp (fun _ : G ↦ ℝ) 1} (hv : IsProbVector v) :
    IsProbVector (cosetSumL1 φ hφ v) := by
  let ψ := cosetSectionEquiv φ hφ
  have hsum : Summable (fun p : H × Quotient (rightCosetRel φ) ↦ v (ψ p)) :=
    ψ.summable_iff.2 (lp_one_summable v)
  exact ⟨fun _ ↦ tsum_nonneg fun _ ↦ hv.nonneg _,
    hsum.tsum_prod.symm.trans <| (ψ.tsum_eq (v : G → ℝ)).trans hv.tsum_eq_one⟩

private lemma cosetSumL1_leftTranslateL1 {G H : Type*} [Group G] [Group H] (φ : H →* G)
    (hφ : Function.Injective φ) (h : H) (v : lp (fun _ : G ↦ ℝ) 1) :
    cosetSumL1 φ hφ (leftTranslateL1 (φ h) v) = leftTranslateL1 h (cosetSumL1 φ hφ v) := by
  ext k
  simp only [cosetSumL1_apply, leftTranslateL1_apply]
  exact tsum_congr fun _ ↦ by rw [map_mul, map_inv, mul_assoc]

/-- Topological amenability passes to any subgroup embedded via an injective group homomorphism
`φ : H →* G`. -/
theorem IsTopologicallyAmenable.compHom_injective {G H X : Type*} [Group G] [Group H]
    [TopologicalSpace X] [MulAction G X] (hG : IsTopologicallyAmenable G X)
    (φ : H →* G) (hφ : Function.Injective φ) :
    let := MulAction.compHom X φ; IsTopologicallyAmenable H X := by
  let _ : MulAction H X := MulAction.compHom X φ
  obtain ⟨μ, hprob, hlim⟩ := hG
  let Φ := cosetSumL1 φ hφ
  let Φc : C(lp (fun _ : G ↦ ℝ) 1, lp (fun _ : H ↦ ℝ) 1) := ⟨Φ, Φ.continuous⟩
  refine ⟨fun n ↦ Φc.comp (μ n),
    fun n x ↦ cosetSumL1_isProbVector φ hφ (hprob n x), fun h ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim (φ h) ε hε
  refine ⟨N, fun n hn x ↦ ?_⟩
  change ‖leftTranslateL1 h (Φ (μ n x)) - Φ (μ n (φ h • x))‖ < ε
  rw [← cosetSumL1_leftTranslateL1 φ hφ h (μ n x), ← map_sub]
  exact (norm_cosetSumL1_le φ hφ _).trans_lt (hN n hn x)

end CompHom

/-! ### 4. Gardella–Geffen–Kranz–Naryshkin (GGKN) paradoxical-triple theorem -/

section GGKN

private abbrev F2 : Type := FreeGroup (Fin 2)

private def wordCone {α : Type*} [DecidableEq α] (w : FreeGroup α) : Set (FreeGroup α) :=
  {z : FreeGroup α | w.toWord <+: z.toWord}

private lemma mem_wordCone_iff {α : Type*} [DecidableEq α] {w z : FreeGroup α} :
    z ∈ wordCone w ↔ w.toWord <+: z.toWord := Iff.rfl

private lemma inv_smul_wordCone_of_getLast?_eq {α : Type*} [DecidableEq α]
    {w : FreeGroup α} {c : α × Bool} (hw : w.toWord.getLast? = some c) :
    w⁻¹ • wordCone w = (FreeGroup.startsWith (c.1, !c.2))ᶜ := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mem_wordCone_iff,
    Set.mem_compl_iff, FreeGroup.mem_startsWith_iff_head?_eq]
  constructor
  · rintro ⟨rest, hrest⟩
    have hred : FreeGroup.IsReduced (w.toWord ++ rest) := hrest ▸ FreeGroup.isReduced_toWord
    have hz : z = FreeGroup.mk rest := mul_left_cancel (a := w) <| by
      rw [← FreeGroup.mk_toWord (x := w * z), ← hrest, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    have hrest_red : FreeGroup.IsReduced rest :=
      hred.infix (List.suffix_append w.toWord rest).isInfix
    rw [hz, FreeGroup.toWord_mk, hrest_red.reduce_eq]
    intro hhead
    have hchain := (List.isChain_append.1 hred).2.2 c hw (c.1, !c.2) hhead
    cases c with | mk a b => simp at hchain
  · intro hz
    have hred : FreeGroup.IsReduced (w.toWord ++ z.toWord) := by
      refine List.isChain_append.2 ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, ?_⟩
      intro p hp y hy hpy
      have hp_eq : p = c := (by simpa [hw] using hp : c = p).symm
      subst hp_eq
      by_contra h2; apply hz
      rw [Option.mem_def.1 hy]; congr 1
      cases p with
      | mk a b =>
        cases y with
        | mk a' b' => simp only at hpy h2 ⊢; subst hpy; cases b <;> cases b' <;> simp_all
    refine ⟨z.toWord, ?_⟩
    have hmul_toWord : (w * z).toWord = w.toWord ++ z.toWord := by
      calc
        (w * z).toWord = (FreeGroup.mk w.toWord * FreeGroup.mk z.toWord).toWord := by
          rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
        _ = (FreeGroup.mk (w.toWord ++ z.toWord)).toWord := by rw [FreeGroup.mul_mk]
        _ = w.toWord ++ z.toWord := by rw [FreeGroup.toWord_mk, hred.reduce_eq]
    exact hmul_toWord.symm

private lemma toWord_inv_mk_mul_mk_eq {α : Type*} [DecidableEq α] {u v : List (α × Bool)}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    ((FreeGroup.mk u)⁻¹ * FreeGroup.mk v).toWord =
      FreeGroup.invRev (u.drop (List.commonPrefixLength u v)) ++
        v.drop (List.commonPrefixLength u v) := by
  set k := List.commonPrefixLength u v
  have hk_take : u.take k = v.take k := List.take_commonPrefixLength_eq u v
  have hmul : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v =
      FreeGroup.mk (FreeGroup.invRev (u.drop k) ++ v.drop k) := by
    have hu_eq : FreeGroup.mk u = FreeGroup.mk (u.take k) * FreeGroup.mk (u.drop k) := by
      rw [FreeGroup.mul_mk, List.take_append_drop]
    have hv_eq : FreeGroup.mk v = FreeGroup.mk (v.take k) * FreeGroup.mk (v.drop k) := by
      rw [FreeGroup.mul_mk, List.take_append_drop]
    rw [hu_eq, hv_eq, hk_take, mul_inv_rev, mul_assoc, ← mul_assoc (FreeGroup.mk (v.take k))⁻¹,
      inv_mul_cancel, one_mul, FreeGroup.inv_mk, FreeGroup.mul_mk]
  have hu_drop : FreeGroup.IsReduced (u.drop k) :=
    hu.infix ⟨u.take k, [], by simp [List.take_append_drop]⟩
  have hv_drop : FreeGroup.IsReduced (v.drop k) :=
    hv.infix ⟨v.take k, [], by simp [List.take_append_drop]⟩
  have hhead_ne : (u.drop k).head? ≠ (v.drop k).head? ∨ (u.drop k).head? = none := by
    cases h1 : (u.drop k).head? with
    | none => exact Or.inr rfl
    | some a =>
      refine Or.inl fun h2 ↦ ?_
      have hk1 : k + 1 ≤ List.commonPrefixLength u v := by
        rw [List.le_commonPrefixLength_iff]
        have hu_lt : k < u.length := by
          by_contra hge; simp [List.drop_eq_nil_of_le (Nat.not_lt.1 hge)] at h1
        have hv_lt : k < v.length := by
          by_contra hge; simp [List.drop_eq_nil_of_le (Nat.not_lt.1 hge)] at h2
        refine ⟨hu_lt, hv_lt, ?_⟩
        rw [List.take_add_one, List.take_add_one, hk_take]
        have hau : u[k]? = some a := by simpa only [List.head?_drop] using h1
        have hav : v[k]? = some a := by simpa only [List.head?_drop] using h2.symm
        simp [hau, hav]
      omega
  have hred : FreeGroup.IsReduced (FreeGroup.invRev (u.drop k) ++ v.drop k) := by
    refine List.isChain_append.2 ⟨hu_drop.invRev, hv_drop, fun x hx y hy hxy ↦ ?_⟩
    have hx_rev : x ∈ (List.map (fun g : α × Bool ↦ (g.1, !g.2)) (u.drop k)).head? := by
      simpa only [FreeGroup.invRev, List.getLast?_reverse] using hx
    rw [List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hx_rev
    obtain ⟨z, hz, rfl⟩ := hx_rev
    by_contra h2
    rcases hhead_ne with hne | hnone
    · apply hne; rw [hz, Option.mem_def.1 hy]; congr 1
      cases z with
      | mk a b =>
        cases y with
        | mk a' b' => simp only at hxy h2 ⊢; subst hxy; cases b <;> cases b' <;> simp_all
    · rw [hz] at hnone; contradiction
  rw [hmul, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma invRev_drop_eq_invRev_take {α : Type*} (l : List (α × Bool)) (k : ℕ) :
    FreeGroup.invRev ((FreeGroup.invRev l).drop k) = l.take (l.length - k) := by
  have hk : (FreeGroup.invRev l).drop k = FreeGroup.invRev (l.take (l.length - k)) := by
    simp only [FreeGroup.invRev, List.drop_reverse, List.length_map, List.map_take]
  rw [hk, FreeGroup.invRev_invRev]

private lemma toWord_mul_eq_take_append_drop {α : Type*} [DecidableEq α] (d u : FreeGroup α) :
    ∃ k ≤ d.toWord.length,
      k ≤ u.toWord.length ∧
      (FreeGroup.invRev d.toWord).take k = u.toWord.take k ∧
      (d * u).toWord = d.toWord.take (d.toWord.length - k) ++ u.toWord.drop k := by
  set k := List.commonPrefixLength (FreeGroup.invRev d.toWord) u.toWord
  refine ⟨k, ?_, List.commonPrefixLength_le_length_right _ _,
    List.take_commonPrefixLength_eq _ _, ?_⟩
  · have hlen := List.commonPrefixLength_le_length_left (FreeGroup.invRev d.toWord) u.toWord
    rwa [FreeGroup.invRev_length] at hlen
  · have hmul : d * u = (FreeGroup.mk (FreeGroup.invRev d.toWord))⁻¹ * FreeGroup.mk u.toWord := by
      rw [FreeGroup.inv_mk, FreeGroup.invRev_invRev (L₁ := d.toWord), FreeGroup.mk_toWord,
        FreeGroup.mk_toWord]
    rw [hmul, toWord_inv_mk_mul_mk_eq FreeGroup.isReduced_toWord.invRev FreeGroup.isReduced_toWord,
      invRev_drop_eq_invRev_take]

private def ggknCenterLetter : Fin 3 → Fin 2 × Bool
  | 0 => (0, true)
  | 1 => (1, true)
  | 2 => (0, false)

private def ggknMidLetter : Fin 3 → Fin 2 × Bool
  | 0 => (1, true)
  | 1 => (0, true)
  | 2 => (1, false)

private lemma ggknCenterLetter_ne_ggknMidLetter (i : Fin 3) :
    ggknCenterLetter i ≠ ggknMidLetter i := by fin_cases i <;> decide

private lemma ggknMidLetter_injective : Function.Injective ggknMidLetter := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ggknMidLetter]

private def ggknWordList (N : ℕ) (i : Fin 3) : List (Fin 2 × Bool) :=
  List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i] ++
    List.replicate N (ggknCenterLetter i)

private lemma ggknWordList_isReduced (N : ℕ) (i : Fin 3) :
    FreeGroup.IsReduced (ggknWordList N i) := by
  have h1 : FreeGroup.IsReduced (List.replicate N (ggknCenterLetter i)) :=
    List.isChain_replicate_of_rel N fun _ ↦ rfl
  have h12 : FreeGroup.IsReduced (List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i]) := by
    refine List.isChain_append.2 ⟨h1, FreeGroup.IsReduced.singleton, fun x hx y hy hxy ↦ ?_⟩
    have hx' : x = ggknCenterLetter i := List.mem_replicate.1 (List.mem_of_getLast? hx) |>.2
    have hy' : y = ggknMidLetter i := (by simpa using hy : ggknMidLetter i = y).symm
    subst hx' hy'; exact absurd hxy (by fin_cases i <;> decide)
  refine List.isChain_append.2 ⟨h12, h1, fun x hx y hy hxy ↦ ?_⟩
  have hx' : x = ggknMidLetter i := by
    have hlast : (List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i]).getLast? =
        some (ggknMidLetter i) := by simp
    exact (by simpa [hlast] using hx : ggknMidLetter i = x).symm
  have hy' : y = ggknCenterLetter i := List.mem_replicate.1 (List.mem_of_head? hy) |>.2
  subst hx' hy'; exact absurd hxy (by fin_cases i <;> decide)

private lemma ggknWordList_length (N : ℕ) (i : Fin 3) :
    (ggknWordList N i).length = 2 * N + 1 := by simp [ggknWordList]; omega

private lemma ggknWordList_getElem_of_ne {N : ℕ} {i : Fin 3} {idx : ℕ}
    (hidx : idx < 2 * N + 1) (hne : idx ≠ N) :
    (ggknWordList N i)[idx]'(by rw [ggknWordList_length]; exact hidx) = ggknCenterLetter i := by
  rcases lt_trichotomy idx N with hlt | heq | hgt
  · have h1 : idx < (List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i]).length := by
      simp; omega
    have h2 : idx < (List.replicate N (ggknCenterLetter i)).length := by simp; omega
    simp only [ggknWordList, List.getElem_append_left h1, List.getElem_append_left h2,
      List.getElem_replicate]
  · exact absurd heq hne
  · have h1 : (List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i]).length ≤ idx := by
      simp; omega
    simp only [ggknWordList, List.getElem_append_right h1, List.length_append,
      List.length_replicate, List.length_singleton, List.getElem_replicate]

private lemma ggknWordList_getElem_mid (N : ℕ) (i : Fin 3) :
    (ggknWordList N i)[N]'(by rw [ggknWordList_length]; omega) = ggknMidLetter i := by
  have h1 : N < (List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i]).length := by simp
  have h2 : (List.replicate N (ggknCenterLetter i)).length ≤ N := by simp
  simp only [ggknWordList, List.getElem_append_left h1, List.getElem_append_right h2,
    List.length_replicate, Nat.sub_self, List.getElem_singleton]

private lemma ggkn_cones_pairwise_disjoint (D : Finset F2) :
    let R := D.sup (fun d : F2 ↦ d.toWord.length)
    let N := 2 * R + 1
    let w : Fin 3 → F2 := fun i ↦ FreeGroup.mk (ggknWordList N i)
    Pairwise (fun p q : D × Fin 3 ↦
      Disjoint (p.1.1 • wordCone (w p.2)) (q.1.1 • wordCone (w q.2))) := by
  intro R N w ⟨⟨d₁, hd₁⟩, i⟩ ⟨⟨d₂, hd₂⟩, j⟩ hpq
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_wordCone_iff] at hz₁ hz₂
  set u₁ := d₁⁻¹ * z
  set d := d₂⁻¹ * d₁
  have hd_len : d.toWord.length ≤ 2 * R := by
    have h1 : d₁.toWord.length ≤ R := Finset.le_sup (f := fun x : F2 ↦ x.toWord.length) hd₁
    have h2 : d₂.toWord.length ≤ R := Finset.le_sup (f := fun x : F2 ↦ x.toWord.length) hd₂
    have htri : d.toWord.length ≤ d₂⁻¹.toWord.length + d₁.toWord.length :=
      FreeGroup.norm_mul_le d₂⁻¹ d₁
    have hinv : d₂⁻¹.toWord.length = d₂.toWord.length := FreeGroup.norm_inv_eq (x := d₂)
    omega
  have hw_toWord (k : Fin 3) : (w k).toWord = ggknWordList N k := by
    rw [FreeGroup.toWord_mk, (ggknWordList_isReduced N k).reduce_eq]
  rw [hw_toWord i] at hz₁
  have hu₂ : d₂⁻¹ * z = d * u₁ := by simp [u₁, d, mul_assoc]
  rw [hw_toWord j, hu₂] at hz₂
  obtain ⟨rest₁, hrest₁⟩ := hz₁
  obtain ⟨rest₂, hrest₂⟩ := hz₂
  have hu₁_len : 2 * N + 1 ≤ u₁.toWord.length := by
    rw [← hrest₁, List.length_append, ggknWordList_length]; omega
  obtain ⟨k, hk_d, hk_u, hpref, hmul_eq⟩ := toWord_mul_eq_take_append_drop d u₁
  have hk_lt_N : k < N := by omega
  have hN_pos : 0 < N := by omega
  let d_rem := d.toWord.take (d.toWord.length - k)
  let p_rem := List.replicate (N - k) (ggknCenterLetter i)
  have hu₁_drop : u₁.toWord.drop k =
      p_rem ++ [ggknMidLetter i] ++ List.replicate N (ggknCenterLetter i) ++ rest₁ := by
    rw [← hrest₁]; simp only [ggknWordList, List.append_assoc]
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
  have hdu₁_eq : (d * u₁).toWord = (d_rem ++ p_rem) ++
      ([ggknMidLetter i] ++ List.replicate N (ggknCenterLetter i) ++ rest₁) := by
    rw [hmul_eq, hu₁_drop]; simp only [d_rem, List.append_assoc]
  set idx := d_rem.length + p_rem.length
  have hd_rem_len : d_rem.length = d.toWord.length - k := by simp [d_rem]
  have hp_rem_len : p_rem.length = N - k := by simp [p_rem]
  have hidx_bounds : 1 ≤ idx ∧ idx ≤ 2 * N - 1 := by
    have : N = 2 * R + 1 := rfl
    omega
  have hidx_lt : idx < (ggknWordList N j).length := by rw [ggknWordList_length]; omega
  have hdu₁_idx? : (d * u₁).toWord[idx]? = some (ggknMidLetter i) := by
    rw [hdu₁_eq, List.getElem?_append_right (by simp [idx])]; simp [idx]
  have hdu₁_idx_add1? : (d * u₁).toWord[idx + 1]? = some (ggknCenterLetter i) := by
    rw [hdu₁_eq, List.getElem?_append_right (by simp [idx])]
    have hsub : idx + 1 - (d_rem ++ p_rem).length = 1 := by simp [idx]
    rw [hsub]; simp [hN_pos]
  have hwj_get? (m : ℕ) (hm : m < (ggknWordList N j).length) :
      (d * u₁).toWord[m]? = some ((ggknWordList N j)[m]'hm) := by
    rw [← hrest₂, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
  by_cases hidxN : idx = N
  · have hmid : ggknMidLetter i = ggknMidLetter j := by
      have heq := hdu₁_idx?.symm.trans (hwj_get? idx hidx_lt)
      have hmid_j : (ggknWordList N j)[idx]'hidx_lt = ggknMidLetter j := by
        simpa only [hidxN] using ggknWordList_getElem_mid N j
      exact Option.some.inj (hmid_j ▸ heq)
    have hij : i = j := ggknMidLetter_injective hmid
    subst hij
    by_cases hk0 : k = 0
    · have hdlen0 : d.toWord.length = 0 := by omega
      have hd1 : d = 1 := by
        rw [← FreeGroup.mk_toWord (x := d), List.length_eq_zero_iff.1 hdlen0, FreeGroup.one_eq_mk]
      exact hpq (Prod.ext (Subtype.ext (by simpa [d, mul_assoc] using congrArg (d₂ * ·) hd1)) rfl)
    · have hd_len_eq : d.toWord.length = 2 * k := by omega
      have hprev_eq_ci : d.toWord[d.toWord.length - k - 1]'(by omega) = ggknCenterLetter i := by
        have hlt_wj : d.toWord.length - k - 1 < (ggknWordList N i).length := by
          rw [ggknWordList_length]; omega
        have hdu_left? : (d * u₁).toWord[d.toWord.length - k - 1]? =
            some (d.toWord[d.toWord.length - k - 1]'(by omega)) := by
          rw [hdu₁_eq, List.getElem?_append_left (by simp [d_rem]; omega),
            List.getElem?_append_left (by simp [d_rem]; omega)]
          simp [d_rem, List.getElem?_take_of_lt (by omega : d.toWord.length - k - 1 <
            d.toWord.length - k), List.getElem?_eq_getElem (by omega :
            d.toWord.length - k - 1 < d.toWord.length)]
        exact Option.some.inj ((hdu_left?.symm.trans (hwj_get? _ hlt_wj)).trans
          (congrArg some (ggknWordList_getElem_of_ne (by omega) (by omega))))
      have hnext_inv : d.toWord[d.toWord.length - k]'(by omega) =
          ((ggknCenterLetter i).1, !(ggknCenterLetter i).2) := by
        have hdrop : d.toWord.drop (d.toWord.length - k) =
            FreeGroup.invRev (u₁.toWord.take k) := by
          have h1 := congrArg FreeGroup.invRev hpref
          have htake : (FreeGroup.invRev d.toWord).take k =
              FreeGroup.invRev (d.toWord.drop (d.toWord.length - k)) := by
            simp [FreeGroup.invRev, List.take_reverse, List.map_drop]
          rwa [htake, FreeGroup.invRev_invRev (L₁ := d.toWord.drop (d.toWord.length - k))] at h1
        have hutake : u₁.toWord.take k = List.replicate k (ggknCenterLetter i) := by
          rw [← hrest₁]; simp only [ggknWordList, List.append_assoc]
          rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
            Nat.min_eq_left hk_lt_N.le]
        have hinvrep : FreeGroup.invRev (List.replicate k (ggknCenterLetter i)) =
            List.replicate k ((ggknCenterLetter i).1, !(ggknCenterLetter i).2) := by
          simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
        have hget? : (d.toWord.drop (d.toWord.length - k))[0]? =
            some ((ggknCenterLetter i).1, !(ggknCenterLetter i).2) := by
          rw [hdrop, hutake, hinvrep, List.getElem?_eq_getElem (by simp; omega)]; simp
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)] at hget?
        exact Option.some.inj hget?
      have hpair := List.isChain_iff_getElem.1 (FreeGroup.isReduced_toWord (x := d))
        (d.toWord.length - k - 1) (by omega)
      have hidx_succ : d.toWord.length - k - 1 + 1 = d.toWord.length - k := by omega
      simp only [hprev_eq_ci, hidx_succ, hnext_inv] at hpair
      cases ggknCenterLetter i with | mk a b => simp at hpair
  · have hidx1_lt : idx + 1 < (ggknWordList N j).length := by rw [ggknWordList_length]; omega
    have hmid_eq : ggknMidLetter i = ggknCenterLetter j :=
      Option.some.inj ((hdu₁_idx?.symm.trans (hwj_get? idx hidx_lt)).trans
        (congrArg some (ggknWordList_getElem_of_ne
          (by rw [ggknWordList_length] at hidx_lt; exact hidx_lt) hidxN)))
    have hcenter_ne : ggknCenterLetter i ≠ ggknCenterLetter j :=
      hmid_eq ▸ ggknCenterLetter_ne_ggknMidLetter i
    by_cases hidx1N : idx + 1 = N
    · have hidx2_lt : idx + 2 < (ggknWordList N j).length := by rw [ggknWordList_length]; omega
      have hdu₁_idx2? : (d * u₁).toWord[idx + 2]? = some (ggknCenterLetter i) := by
        rw [hdu₁_eq, List.getElem?_append_right (by simp [idx])]
        have hsub : idx + 2 - (d_rem ++ p_rem).length = 2 := by simp [idx]
        rw [hsub]
        have hlt_rep : 1 < (List.replicate N (ggknCenterLetter i)).length := by simp; omega
        simp [List.getElem?_append_left hlt_rep, List.getElem?_eq_getElem hlt_rep]
      exact hcenter_ne <| Option.some.inj ((hdu₁_idx2?.symm.trans
        (hwj_get? (idx + 2) hidx2_lt)).trans
        (congrArg some (ggknWordList_getElem_of_ne (by omega) (by omega))))
    · exact hcenter_ne <| Option.some.inj ((hdu₁_idx_add1?.symm.trans
        (hwj_get? (idx + 1) hidx1_lt)).trans
        (congrArg some (ggknWordList_getElem_of_ne (by omega) hidx1N)))

private lemma abs_tsum_ite_sub_le_norm {G : Type*} (u v : lp (fun _ : G ↦ ℝ) 1) (S : Set G)
    [DecidablePred (· ∈ S)] :
    |(∑' g : G, if g ∈ S then u g else 0) - (∑' g : G, if g ∈ S then v g else 0)| ≤ ‖u - v‖ := by
  have hsub : (∑' g : G, if g ∈ S then u g else 0) - (∑' g : G, if g ∈ S then v g else 0) =
      ∑' g : G, if g ∈ S then (u - v) g else 0 := by
    rw [← (summable_ite_lp_one u S).tsum_sub (summable_ite_lp_one v S)]
    exact tsum_congr fun _ ↦ by split_ifs <;> simp
  rw [hsub, lp_one_norm_eq_tsum_abs]
  exact (abs_tsum_le_tsum_abs (summable_ite_abs_lp_one (u - v) S)).trans <|
    Summable.tsum_le_tsum (fun g ↦ by by_cases hg : g ∈ S <;> simp [hg])
      (summable_ite_abs_lp_one (u - v) S) (lp_one_summable_abs (u - v))

private lemma continuous_tsum_ite_lp_one {G : Type*} (S : Set G) [DecidablePred (· ∈ S)] :
    Continuous (fun v : lp (fun _ : G ↦ ℝ) 1 ↦ ∑' g : G, if g ∈ S then v g else 0) :=
  continuous_iff_continuousAt.2 fun v ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε, hε, fun {u} hu ↦ by
      rw [Real.dist_eq]; exact (abs_tsum_ite_sub_le_norm u v S).trans_lt (by rwa [← dist_eq_norm])⟩

/-- **Gardella–Geffen–Kranz–Naryshkin (GGKN) paradoxical-triple theorem**: if a group `G`
contains a free subgroup on two generators via an injective homomorphism
`φ : FreeGroup (Fin 2) →* G` and acts topologically amenably on `X`, then for every finite
`D ⊆ FreeGroup (Fin 2)` there exist open sets `V₀, V₁, V₂ ⊆ X` and `g₀, g₁, g₂ ∈ FreeGroup (Fin 2)`
whose `φ(D)`-translates of `closure (Vᵢ)` are pairwise disjoint while
`⋃ i, φ (g i) • V i = Set.univ`. -/
theorem exists_paradoxical_triple_of_isTopologicallyAmenable {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X]
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ)
    (hG : IsTopologicallyAmenable G X) (D : Finset (FreeGroup (Fin 2))) :
    ∃ (V : Fin 3 → Set X) (g : Fin 3 → FreeGroup (Fin 2)),
      (∀ i, IsOpen (V i)) ∧
      Pairwise (fun p q : D × Fin 3 ↦
        Disjoint (φ p.1.1 • closure (V p.2)) (φ q.1.1 • closure (V q.2))) ∧
      (⋃ i : Fin 3, φ (g i) • V i) = Set.univ := by
  classical
  let _ : MulAction F2 X := MulAction.compHom X φ
  obtain ⟨ν, hprob, hlim⟩ := hG.compHom_injective φ hφ
  let R := D.sup (fun d : F2 ↦ d.toWord.length)
  let N := 2 * R + 1
  let w : Fin 3 → F2 := fun i ↦ FreeGroup.mk (ggknWordList N i)
  let S : Finset F2 := D ∪ {w 0, w 1, w 2}
  choose M hM using fun h : S ↦ hlim h.1 (1 / 20) (by norm_num)
  let n : ℕ := Finset.univ.sup (fun h : S ↦ M h)
  have hn : ∀ h ∈ S, ∀ x : X, ‖leftTranslateL1 h (ν n x) - ν n (h • x)‖ < (1 : ℝ) / 20 :=
    fun h hh x ↦ hM (⟨h, hh⟩ : S) n
      (Finset.le_sup (f := fun s : S ↦ M s) (Finset.mem_univ (⟨h, hh⟩ : S))) x
  let f : Fin 3 → X → ℝ := fun i x ↦ ∑' z : F2, if z ∈ wordCone (w i) then ν n x z else 0
  have hf_cont (i : Fin 3) : Continuous (f i) :=
    (continuous_tsum_ite_lp_one (wordCone (w i))).comp (ν n).continuous
  let V : Fin 3 → Set X := fun i ↦ {x : X | (3 : ℝ) / 5 < f i x}
  let g : Fin 3 → F2 := fun i ↦ (w i)⁻¹
  refine ⟨V, g, fun i ↦ isOpen_lt continuous_const (hf_cont i), ?_, ?_⟩
  · intro p q hpq
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hV_closure (d : F2) (i : Fin 3) (hx_cl : x ∈ φ d • closure (V i)) :
        (3 : ℝ) / 5 ≤ f i (d⁻¹ • x) := by
      have hle : closure (V i) ⊆ {y : X | (3 : ℝ) / 5 ≤ f i y} :=
        closure_minimal (fun _ (hy : (3 : ℝ) / 5 < f i _) ↦ hy.le)
          (isClosed_le continuous_const (hf_cont i))
      have hmem : (φ d)⁻¹ • x ∈ closure (V i) := (Set.mem_smul_set_iff_inv_smul_mem).1 hx_cl
      have heq : (φ d)⁻¹ • x = d⁻¹ • x := by rw [← map_inv]; rfl
      exact hle (heq ▸ hmem)
    have hmass_one (d : F2) (i : Fin 3) (hd : d ∈ D) (hx : (3 : ℝ) / 5 ≤ f i (d⁻¹ • x)) :
        (1 : ℝ) / 2 < ∑' z : F2, if z ∈ d • wordCone (w i) then ν n x z else 0 := by
      have hleft : f i (d⁻¹ • x) =
          ∑' z : F2, if z ∈ d • wordCone (w i) then
            leftTranslateL1 d (ν n (d⁻¹ • x)) z else 0 :=
        (tsum_set_leftTranslateL1 d (ν n (d⁻¹ • x)) (wordCone (w i))).symm
      have hdiff := abs_tsum_ite_sub_le_norm (leftTranslateL1 d (ν n (d⁻¹ • x))) (ν n x)
        (d • wordCone (w i))
      have hlt : ‖leftTranslateL1 d (ν n (d⁻¹ • x)) - ν n x‖ < (1 : ℝ) / 20 := by
        simpa only [smul_inv_smul] using hn d (Finset.mem_union_left _ hd) (d⁻¹ • x)
      linarith [le_abs_self ((∑' z : F2, if z ∈ d • wordCone (w i) then
        leftTranslateL1 d (ν n (d⁻¹ • x)) z else 0) -
        (∑' z : F2, if z ∈ d • wordCone (w i) then ν n x z else 0))]
    have hm₁ := hmass_one p.1.1 p.2 p.1.2 (hV_closure p.1.1 p.2 hx₁)
    have hm₂ := hmass_one q.1.1 q.2 q.1.2 (hV_closure q.1.1 q.2 hx₂)
    have hdisj := ggkn_cones_pairwise_disjoint D hpq
    have hsum_union : (∑' z : F2, if z ∈ p.1.1 • wordCone (w p.2) ∪
        q.1.1 • wordCone (w q.2) then ν n x z else 0) =
        (∑' z : F2, if z ∈ p.1.1 • wordCone (w p.2) then ν n x z else 0) +
        (∑' z : F2, if z ∈ q.1.1 • wordCone (w q.2) then ν n x z else 0) := by
      rw [← (summable_ite_lp_one (ν n x) _).tsum_add (summable_ite_lp_one (ν n x) _)]
      refine tsum_congr fun z ↦ ?_
      by_cases hz₁ : z ∈ p.1.1 • wordCone (w p.2) <;>
        by_cases hz₂ : z ∈ q.1.1 • wordCone (w q.2)
      · exact absurd hz₂ (Set.disjoint_left.1 hdisj hz₁)
      · simp [hz₁, hz₂]
      · simp [hz₁, hz₂]
      · simp [hz₁, hz₂]
    have hle1 := (hprob n x).tsum_ite_le_one (p.1.1 • wordCone (w p.2) ∪ q.1.1 • wordCone (w q.2))
    linarith
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let c : Fin 3 → Fin 2 × Bool := fun i ↦ ((ggknCenterLetter i).1, !(ggknCenterLetter i).2)
    have hc_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (FreeGroup.startsWith (c i))
        (FreeGroup.startsWith (c j)) := fun i j hij ↦
      FreeGroup.startsWith.disjoint_iff_ne.2 fun heq ↦ hij <| by
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd heq (by decide)
    have hm_sum : (∑ i : Fin 3, ∑' z : F2, if z ∈ FreeGroup.startsWith (c i) then
        ν n x z else 0) ≤ 1 := by
      have heq : (∑ i : Fin 3, ∑' z : F2, if z ∈ FreeGroup.startsWith (c i) then
          ν n x z else 0) =
          ∑' z : F2, if z ∈ ⋃ i : Fin 3, FreeGroup.startsWith (c i) then ν n x z else 0 := by
        rw [← Summable.tsum_finsetSum fun i _ ↦
          summable_ite_lp_one (ν n x) (FreeGroup.startsWith (c i))]
        refine tsum_congr fun z ↦ ?_
        by_cases hz : ∃ i : Fin 3, z ∈ FreeGroup.startsWith (c i)
        · obtain ⟨i₀, hi₀⟩ := hz
          have hmem : z ∈ ⋃ i : Fin 3, FreeGroup.startsWith (c i) := Set.mem_iUnion.2 ⟨i₀, hi₀⟩
          rw [ite_eq_left hmem, Finset.sum_eq_single i₀]
          · simp [hi₀]
          · exact fun j _ hji ↦ by simp [Set.disjoint_left.1 (hc_disj hji.symm) hi₀]
          · exact fun hni ↦ absurd (Finset.mem_univ i₀) hni
        · push Not at hz
          have hmem : z ∉ ⋃ i : Fin 3, FreeGroup.startsWith (c i) := by
            simpa only [Set.mem_iUnion, not_exists] using hz
          simp [hz, hmem]
      exact heq.trans_le ((hprob n x).tsum_ite_le_one _)
    have hex : ∃ i : Fin 3, (∑' z : F2, if z ∈ FreeGroup.startsWith (c i) then
        ν n x z else 0) ≤ 1 / 3 := by
      by_contra hnot; push Not at hnot
      have hgt : (1 : ℝ) < ∑ i : Fin 3, ∑' z : F2, if z ∈ FreeGroup.startsWith (c i) then
          ν n x z else 0 := calc
        (1 : ℝ) = ∑ _i : Fin 3, ((1 : ℝ) / 3) := by norm_num
        _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hnot i
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    have hgx : (φ (g i))⁻¹ • x = w i • x := by simp only [g, map_inv, inv_inv]; rfl
    rw [hgx]
    change (3 : ℝ) / 5 < f i (w i • x)
    have hcomp : (w i)⁻¹ • wordCone (w i) = (FreeGroup.startsWith (c i))ᶜ := by
      apply inv_smul_wordCone_of_getLast?_eq
      rw [FreeGroup.toWord_mk, (ggknWordList_isReduced N i).reduce_eq]
      change (List.replicate N (ggknCenterLetter i) ++ [ggknMidLetter i] ++
        List.replicate N (ggknCenterLetter i)).getLast? = some (ggknCenterLetter i)
      have hrep_ne : List.replicate N (ggknCenterLetter i) ≠ [] :=
        List.ne_nil_of_length_pos (by simp [N])
      rw [List.getLast?_append_of_ne_nil _ hrep_ne, List.getLast?_eq_some_getLast hrep_ne]
      exact congrArg some (List.mem_replicate.1 (List.getLast_mem hrep_ne) |>.2)
    have hcompl_mass : (∑' z : F2, if z ∈ (w i)⁻¹ • wordCone (w i) then ν n x z else 0) =
        1 - ∑' z : F2, if z ∈ FreeGroup.startsWith (c i) then ν n x z else 0 := by
      have hcongr_comp : (∑' z : F2, if z ∈ (w i)⁻¹ • wordCone (w i) then ν n x z else 0) =
          ∑' z : F2, if z ∈ (FreeGroup.startsWith (c i))ᶜ then ν n x z else 0 :=
        tsum_congr fun z ↦ by simp [hcomp]
      rw [hcongr_comp]
      have hadd : (∑' z : F2, if z ∈ (FreeGroup.startsWith (c i))ᶜ then ν n x z else 0) +
          (∑' z : F2, if z ∈ FreeGroup.startsWith (c i) then ν n x z else 0) = 1 := by
        rw [← (summable_ite_lp_one (ν n x) _).tsum_add (summable_ite_lp_one (ν n x) _)]
        have hcongr : (∑' z : F2, ((if z ∈ (FreeGroup.startsWith (c i))ᶜ then ν n x z else 0) +
            if z ∈ FreeGroup.startsWith (c i) then ν n x z else 0)) = ∑' z : F2, ν n x z :=
          tsum_congr fun z ↦ by
            by_cases hz : z ∈ FreeGroup.startsWith (c i)
            · simp [hz]
            · simp [hz]
        rw [hcongr, (hprob n x).tsum_eq_one]
      linarith
    have hleft : (∑' z : F2, if z ∈ wordCone (w i) then leftTranslateL1 (w i) (ν n x) z else 0) =
        ∑' z : F2, if z ∈ (w i)⁻¹ • wordCone (w i) then ν n x z else 0 :=
      tsum_ite_leftTranslateL1 (w i) (ν n x) (wordCone (w i))
    have hdiff := abs_tsum_ite_sub_le_norm (leftTranslateL1 (w i) (ν n x)) (ν n (w i • x))
      (wordCone (w i))
    have hw_mem_S : w i ∈ S := Finset.mem_union_right _ (by fin_cases i <;> simp)
    have hdiff' : (∑' z : F2, if z ∈ (w i)⁻¹ • wordCone (w i) then ν n x z else 0) -
        f i (w i • x) < (1 : ℝ) / 20 := by
      rw [← hleft]
      exact (le_abs_self _).trans_lt (hdiff.trans_lt (hn (w i) hw_mem_S x))
    change (3 : ℝ) / 5 < f i (w i • x)
    linarith

end GGKN

/-! ### 5. Invariant-measure obstruction and `[Nontrivial]` witnesses -/

section ObstructionAndWitnesses

/-- A topological space carrying a `G`-invariant Borel probability measure cannot satisfy the
disjoint-closure / 3-piece-covering conclusion of GGKN for any 4-element `D ⊆ FreeGroup (Fin 2)`. -/
theorem not_paradoxical_triple_of_four_le_card_of_invariantProbMeasure
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.SMulInvariantMeasure G X μ]
    (φ : FreeGroup (Fin 2) →* G) {D : Finset (FreeGroup (Fin 2))} (hD : 4 ≤ D.card)
    {V : Fin 3 → Set X} {g : Fin 3 → FreeGroup (Fin 2)}
    (hdisj : Pairwise fun p q : D × Fin 3 ↦
      Disjoint (φ p.1.1 • closure (V p.2)) (φ q.1.1 • closure (V q.2)))
    (hcov : (⋃ i : Fin 3, φ (g i) • V i) = Set.univ) : False := by
  have hcov_ge : (1 : ℝ≥0∞) ≤ ∑ i : Fin 3, μ (closure (V i)) := calc
    (1 : ℝ≥0∞) = μ Set.univ := MeasureTheory.measure_univ.symm
    _ = μ (⋃ i : Fin 3, φ (g i) • V i) := by rw [hcov]
    _ ≤ ∑' i : Fin 3, μ (φ (g i) • V i) := MeasureTheory.measure_iUnion_le _
    _ = ∑ i : Fin 3, μ (φ (g i) • V i) := tsum_fintype _
    _ = ∑ i : Fin 3, μ (V i) :=
      Finset.sum_congr rfl fun i _ ↦ MeasureTheory.measure_smul μ (φ (g i)) (V i)
    _ ≤ ∑ i : Fin 3, μ (closure (V i)) :=
      Finset.sum_le_sum fun i _ ↦ MeasureTheory.measure_mono subset_closure
  have hmeas (p : D × Fin 3) : MeasurableSet (φ p.1.1 • closure (V p.2)) :=
    ((Homeomorph.smul (φ p.1.1)).isClosed_image.2 isClosed_closure).measurableSet
  have hsum_le : (∑ p : D × Fin 3, μ (φ p.1.1 • closure (V p.2))) ≤ 1 := calc
    (∑ p : D × Fin 3, μ (φ p.1.1 • closure (V p.2)))
        = ∑' p : D × Fin 3, μ (φ p.1.1 • closure (V p.2)) := (tsum_fintype _).symm
    _ = μ (⋃ p : D × Fin 3, φ p.1.1 • closure (V p.2)) :=
      (MeasureTheory.measure_iUnion hdisj hmeas).symm
    _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
    _ = 1 := MeasureTheory.measure_univ
  have hsum_eq : (∑ p : D × Fin 3, μ (φ p.1.1 • closure (V p.2))) =
      (D.card : ℝ≥0∞) * ∑ i : Fin 3, μ (closure (V i)) := by
    rw [Fintype.sum_prod_type]
    have hconst : ∀ d : D, (∑ i : Fin 3, μ (φ d.1 • closure (V i))) =
        ∑ i : Fin 3, μ (closure (V i)) := fun d ↦
      Finset.sum_congr rfl fun i _ ↦ MeasureTheory.measure_smul μ (φ d.1) (closure (V i))
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have h4le1 : (4 : ℝ≥0∞) ≤ 1 := calc
    (4 : ℝ≥0∞) = 4 * 1 := (mul_one 4).symm
    _ ≤ (D.card : ℝ≥0∞) * ∑ i : Fin 3, μ (closure (V i)) :=
      mul_le_mul' (by exact_mod_cast hD) hcov_ge
    _ = ∑ p : D × Fin 3, μ (φ p.1.1 • closure (V p.2)) := hsum_eq.symm
    _ ≤ 1 := hsum_le
  norm_num at h4le1

/-- A topological space carrying a `G`-invariant Borel probability measure cannot satisfy the
conclusion of `exists_paradoxical_triple_of_isTopologicallyAmenable` (tested on a concrete
4-element subset of `FreeGroup (Fin 2)`). -/
theorem not_exists_paradoxical_triple_of_invariantProbMeasure
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.SMulInvariantMeasure G X μ]
    (φ : FreeGroup (Fin 2) →* G) :
    ¬ (∀ D : Finset (FreeGroup (Fin 2)),
      ∃ (V : Fin 3 → Set X) (g : Fin 3 → FreeGroup (Fin 2)),
        (∀ i, IsOpen (V i)) ∧
        Pairwise (fun p q : D × Fin 3 ↦
          Disjoint (φ p.1.1 • closure (V p.2)) (φ q.1.1 • closure (V q.2))) ∧
        (⋃ i : Fin 3, φ (g i) • V i) = Set.univ) := by
  intro hGGKN
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let D : Finset (FreeGroup (Fin 2)) := {1, a, b, a⁻¹}
  have hne_of_toWord {u v : FreeGroup (Fin 2)} (h : u.toWord ≠ v.toWord) : u ≠ v :=
    fun heq ↦ h (congrArg FreeGroup.toWord heq)
  have hD : D.card = 4 := by
    have h1a : (1 : FreeGroup (Fin 2)) ≠ a := hne_of_toWord (by simp [a])
    have h1b : (1 : FreeGroup (Fin 2)) ≠ b := hne_of_toWord (by simp [b])
    have h1ai : (1 : FreeGroup (Fin 2)) ≠ a⁻¹ :=
      hne_of_toWord (by simp [a, FreeGroup.toWord_inv, FreeGroup.invRev])
    have hab : a ≠ b := hne_of_toWord (by simp [a, b])
    have haai : a ≠ a⁻¹ := hne_of_toWord (by simp [a, FreeGroup.toWord_inv, FreeGroup.invRev])
    have hbai : b ≠ a⁻¹ := hne_of_toWord (by simp [a, b, FreeGroup.toWord_inv, FreeGroup.invRev])
    simp [D, h1a, h1b, h1ai, hab, haai, hbai]
  obtain ⟨V, g, -, hdisj, hcov⟩ := hGGKN D
  exact not_paradoxical_triple_of_four_le_card_of_invariantProbMeasure μ φ
    (le_of_eq hD.symm) hdisj hcov

/-- If `φ : FreeGroup (Fin 2) →* G` is injective and `X` carries a `G`-invariant Borel probability
measure, then the action of `G` on `X` is not topologically amenable. -/
theorem not_isTopologicallyAmenable_of_exists_invariantProbMeasure
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (φ : FreeGroup (Fin 2) →* G) (hφ : Function.Injective φ)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.SMulInvariantMeasure G X μ] :
    ¬ IsTopologicallyAmenable G X :=
  fun hG ↦ not_exists_paradoxical_triple_of_invariantProbMeasure μ φ
    (exists_paradoxical_triple_of_isTopologicallyAmenable φ hφ hG)

/-- The trivial left action of a monoid `G` on a type `X`. -/
@[instance_reducible]
def trivialMulAction (G X : Type*) [Monoid G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Evaluation of `MulAction.trivialMulAction` leaves every element fixed. -/
@[simp, grind =]
theorem trivialMulAction_smul {G X : Type*} [Monoid G] (g : G) (x : X) :
    (let _ := trivialMulAction G X; g • x) = x := (rfl)

/-- `[Nontrivial]` positive witness: the trivial action of `Multiplicative ℤ` on `Bool` is
topologically amenable. -/
theorem isTopologicallyAmenable_multiplicative_int_bool :
    @IsTopologicallyAmenable (Multiplicative ℤ) Bool _ _
      (trivialMulAction (Multiplicative ℤ) Bool) := by
  let _ : MulAction (Multiplicative ℤ) Bool := trivialMulAction (Multiplicative ℤ) Bool
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  exact isTopologicallyAmenable_of_amenable

/-- `[Nontrivial]` negative witness: the trivial action of `FreeGroup (Fin 2)` on `Bool` is not
topologically amenable. -/
theorem not_isTopologicallyAmenable_freeGroup_bool :
    ¬ @IsTopologicallyAmenable (FreeGroup (Fin 2)) Bool _ _
      (trivialMulAction (FreeGroup (Fin 2)) Bool) := by
  let _ : MulAction (FreeGroup (Fin 2)) Bool := trivialMulAction (FreeGroup (Fin 2)) Bool
  have _ : ContinuousConstSMul (FreeGroup (Fin 2)) Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let _ : MeasurableSpace Bool := ⊤
  have _ : OpensMeasurableSpace Bool := ⟨fun _ _ ↦ trivial⟩
  let μ : MeasureTheory.Measure Bool := MeasureTheory.Measure.dirac true
  have _ : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  have _ : MeasureTheory.SMulInvariantMeasure (FreeGroup (Fin 2)) Bool μ :=
    ⟨fun g s _ ↦ by
      have hpre : ((fun x : Bool ↦ g • x) ⁻¹' s) = s := rfl
      rw [hpre]⟩
  exact not_isTopologicallyAmenable_of_exists_invariantProbMeasure
    (MonoidHom.id (FreeGroup (Fin 2))) Function.injective_id μ

end ObstructionAndWitnesses

end MulAction
