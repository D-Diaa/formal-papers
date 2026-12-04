module

public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Combinatorics.IPSet.NormDivergent
public import PaperLib.Combinatorics.Ramsey.VIP.Basic
public import PaperLib.Combinatorics.Ramsey.VIP.AlmostVIP
public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.IteratedFunctionSystem.AvilaHochmanCore.PetInduction
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Combinatorics.Ramsey.VIP.DiophantineRecurrence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial IP Sets, PET-VIP Bridges, Hilbert-Space PET Descent, and Torus Recurrence

This module connects `PaperLib.Dynamics.IteratedFunctionSystem.AvilaHochmanCore.PetInduction`
(`PaperLib.Dynamics.AvilaHochmanCore`) with the combinatorial
`VIP`/`VIP_0*` hierarchy, Hilbert-space PET Følner decay, and simultaneous multidimensional
torus recurrence under standard Lean axioms:

1. **Polynomial IP sets (`IsPolynomialIPSet`)**: multivariate polynomial finite-sums images,
   preimage equivalence, `Set.IsIPSet` / `Polynomial ℤ` characterizations, and Hindman partition
   regularity.
2. **PET-VIP bridge (`iterPolyDiff` and `PaperLib.Combinatorics.IsVIPPolynomial`)**: exact
   identification with `PaperLib.Combinatorics.iteratedDiscreteDeriv`, ring degree bounds, `VIP_0*`
   preimage invariance, and finite/infinite intersections with polynomial IP configurations.
3. **Hilbert-space PET van der Corput decay**: `AddCommGroup.IsFolnerSeq` van der Corput decay,
   inductive PET complexity descent, unitary polynomial decay, and Weyl exponential-sum decay.
4. **Simultaneous torus recurrence**: punctured `A-VIP_0*` and `IsNormDivIPStar` torus recurrence
   for norm-divergent IP, general IP, and `VIP_{k,r}` sets, plus non-degenerate witnesses.

## Main definitions

* `PaperLib.Dynamics.AvilaHochmanCore.IsPolynomialIPSet`:
  polynomial `IP`-sets associated with multivariate integer polynomials.

## Main results

* `PaperLib.Dynamics.AvilaHochmanCore.isPolynomialIPSet_preimage_iff`,
  `PaperLib.Dynamics.AvilaHochmanCore.isPolynomialIPSet_or_of_union`:
  preimage characterization and partition regularity of polynomial `IP` sets.
* `PaperLib.Dynamics.AvilaHochmanCore.iterPolyDiff_eq_iteratedDiscreteDeriv`,
  `PaperLib.Dynamics.AvilaHochmanCore.isVIPPolynomial_polynomial_eval`,
  `PaperLib.Dynamics.AvilaHochmanCore.IsPolynomialIPSet.isVIPkrSet`,
  `PaperLib.Dynamics.AvilaHochmanCore.isVIP0Star_preimage_mvPolynomial`,
  `PaperLib.Dynamics.AvilaHochmanCore.infinite_fs_inter_preimage_isVIP0Star_of_tendsto_norm`:
  PET-VIP discrete-derivative bridge and `VIP_0*` preimage/intersection theorems.
* `PaperLib.Dynamics.AvilaHochmanCore.tendsto_folner_average_poly_vanDerCorput_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.tendsto_isFolnerSeq_poly_vanDerCorput_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.tendsto_folner_average_unitary_poly_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.tendsto_folner_average_cexp_poly_zero`:
  inductive Hilbert-space PET Følner van der Corput decay, unitary polynomial decay, and Weyl
  exponential-sum decay.
* `PaperLib.Dynamics.AvilaHochmanCore.isAlmostVIP0Star_torus_nbhd_compl_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.isNormDivIPStar_torus_nbhd_compl_zero`,
  `PaperLib.Dynamics.AvilaHochmanCore.exists_simultaneous_torus_poly_ip_recurrence`,
  `PaperLib.Dynamics.AvilaHochmanCore.exists_nonzero_simultaneous_torus_poly_vip_recurrence`:
  punctured simultaneous multidimensional torus polynomial recurrence.

## References

* V. Bergelson and A. Leibman, *Polynomial extensions of van der Waerden's and Szemerédi's
theorems*, J. Amer. Math. Soc. **9** (1996), 725–753.
* V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*, Ergodic
Theory Dynam. Systems **16** (1996), 963–974.
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton Univ.
Press, 1981.
-/

public section

open scoped Finset

namespace PaperLib.Dynamics.AvilaHochmanCore

/-! ### 1. Polynomial IP Sets and Closure Properties -/

section PolynomialIP

/-- A subset `A : Set ℤ` is a *polynomial `IP`-set* associated with `p : MvPolynomial (Fin d) ℤ`
if there exists a sequence `x : Stream' (Fin d → ℤ)` such that every nonempty finite sum
`s` in `Hindman.FS x` satisfies `MvPolynomial.eval s p ∈ A`. -/
@[expose] def IsPolynomialIPSet {d : ℕ} (p : MvPolynomial (Fin d) ℤ) (A : Set ℤ) : Prop :=
  ∃ x : Stream' (Fin d → ℤ), ∀ s : Fin d → ℤ, Hindman.FS x s → MvPolynomial.eval s p ∈ A

/-- Definitional equality for `IsPolynomialIPSet`. -/
theorem isPolynomialIPSet_def {d : ℕ} (p : MvPolynomial (Fin d) ℤ) (A : Set ℤ) :
    IsPolynomialIPSet p A =
      (∃ x : Stream' (Fin d → ℤ), ∀ s : Fin d → ℤ, Hindman.FS x s → MvPolynomial.eval s p ∈ A) :=
  rfl

/-- Unfolding equivalence for `IsPolynomialIPSet`. -/
theorem isPolynomialIPSet_iff {d : ℕ} {p : MvPolynomial (Fin d) ℤ} {A : Set ℤ} :
    IsPolynomialIPSet p A ↔
      ∃ x : Stream' (Fin d → ℤ), ∀ s : Fin d → ℤ, Hindman.FS x s → MvPolynomial.eval s p ∈ A :=
  Iff.rfl

/-- Preimage characterization: `IsPolynomialIPSet p A` holds if and only if the preimage of `A`
under `MvPolynomial.eval · p` is an `IP`-set in `Fin d → ℤ`. -/
theorem isPolynomialIPSet_preimage_iff {d : ℕ} {p : MvPolynomial (Fin d) ℤ} {A : Set ℤ} :
    IsPolynomialIPSet p A ↔
      ((fun s : Fin d → ℤ ↦ MvPolynomial.eval s p) ⁻¹' A).IsIPSet :=
  Iff.rfl

/-- Monotonicity of `IsPolynomialIPSet` under set inclusion. -/
theorem IsPolynomialIPSet.mono {d : ℕ} {p : MvPolynomial (Fin d) ℤ} {A B : Set ℤ}
    (hA : IsPolynomialIPSet p A) (hAB : A ⊆ B) : IsPolynomialIPSet p B :=
  let ⟨x, hx⟩ := hA; ⟨x, fun s hs ↦ hAB (hx s hs)⟩

/-- `Set.univ` is a polynomial `IP`-set for every `p : MvPolynomial (Fin d) ℤ`. -/
theorem isPolynomialIPSet_univ {d : ℕ} (p : MvPolynomial (Fin d) ℤ) :
    IsPolynomialIPSet p Set.univ :=
  ⟨Stream'.const 0, fun _ _ ↦ Set.mem_univ _⟩

/-- The empty set is never a polynomial `IP`-set. -/
theorem not_isPolynomialIPSet_empty {d : ℕ} (p : MvPolynomial (Fin d) ℤ) :
    ¬ IsPolynomialIPSet p ∅ :=
  fun ⟨x, hx⟩ ↦ hx x.head (Hindman.FS.head x)

/-- Every `IP`-set in `ℤ` is a polynomial `IP`-set for the coordinate polynomial
`MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ`. -/
theorem isPolynomialIPSet_of_isIPSet {A : Set ℤ} (hA : A.IsIPSet) :
    IsPolynomialIPSet (MvPolynomial.X (0 : Fin 1)) A := by
  obtain ⟨x, hx⟩ := hA
  let proj : (Fin 1 → ℤ) →ₙ+ ℤ := ⟨fun s ↦ s 0, fun _ _ ↦ rfl⟩
  refine ⟨fun k _ ↦ x.get k, fun s hs ↦ ?_⟩
  have hm := Hindman.FS.map proj hs
  rw [show Stream'.map (⇑proj) (fun k _ ↦ x.get k) = x by ext k; rfl] at hm
  simpa using hx (s 0) hm

/-- Any `IP`-set `B ⊆ Fin d → ℤ` pushes forward under `MvPolynomial.eval · p` to a polynomial
`IP`-set for `p`. -/
theorem isPolynomialIPSet_of_isIPSet_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℤ)
    {B : Set (Fin d → ℤ)} (hB : B.IsIPSet) :
    IsPolynomialIPSet p ((fun s ↦ MvPolynomial.eval s p) '' B) :=
  let ⟨x, hx⟩ := hB; ⟨x, fun s hs ↦ ⟨s, hx s hs, rfl⟩⟩

private lemma eval_aeval_X_zero {R : Type*} [CommRing R] (P : Polynomial R) (s : Fin 1 → R) :
    MvPolynomial.eval s (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) P) = P.eval (s 0) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | monomial n a => simp

/-- Exact equivalence between `IsPolynomialIPSet` for the embedded univariate polynomial
`Polynomial.aeval (MvPolynomial.X 0) P` and `(P.eval ⁻¹' A).IsIPSet`. -/
theorem isPolynomialIPSet_aeval_polynomial_iff (P : Polynomial ℤ) (A : Set ℤ) :
    IsPolynomialIPSet (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) P) A ↔
      (P.eval ⁻¹' A).IsIPSet := by
  let proj : (Fin 1 → ℤ) →ₙ+ ℤ := ⟨fun s ↦ s 0, fun _ _ ↦ rfl⟩
  let incl : ℤ →ₙ+ (Fin 1 → ℤ) := ⟨fun n _ ↦ n, fun _ _ ↦ rfl⟩
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.map proj, fun m hm ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x.map incl, fun s hs ↦ ?_⟩⟩
  · obtain ⟨H, hHne, hsum⟩ := Hindman.fs_iff_exists_finsetSum.mp hm
    have hmem := hy (∑ t ∈ H, y.get t) (Hindman.fs_iff_exists_finsetSum.mpr ⟨H, hHne, rfl⟩)
    rw [eval_aeval_X_zero, show (∑ t ∈ H, y.get t) 0 = m by simpa [proj] using hsum] at hmem
    exact hmem
  · have hm := Hindman.FS.map proj hs
    rw [show (x.map incl).map proj = x by ext k; rfl] at hm
    simpa [eval_aeval_X_zero] using hx (s 0) hm

/-- Hindman partition regularity for `IsPolynomialIPSet`: if `A ∪ B` is a polynomial `IP`-set
for `p`, then at least one of `A` or `B` is a polynomial `IP`-set for `p`. -/
theorem isPolynomialIPSet_or_of_union {d : ℕ} {p : MvPolynomial (Fin d) ℤ} {A B : Set ℤ}
    (hAB : IsPolynomialIPSet p (A ∪ B)) :
    IsPolynomialIPSet p A ∨ IsPolynomialIPSet p B := by
  rw [isPolynomialIPSet_preimage_iff, Set.preimage_union] at hAB
  exact Set.hasRamseyProperty_setOf_isIPSet hAB

end PolynomialIP

/-! ### 2. Bridge between `PetInduction` and `Combinatorics.Ramsey.VIP` -/

section PetVIPBridge

private lemma neg_one_pow_add_eq_sub {k m : ℕ} (hm : m ≤ k) :
    (-1 : ℤ) ^ (k + m) = (-1 : ℤ) ^ (k - m) := by
  rw [show k + m = (k - m) + 2 * m by omega, pow_add, pow_mul]; norm_num

/-- General block-wise identification between `PaperLib.Combinatorics.iteratedDiscreteDeriv` on
`S ↦ p.eval (∑ a ∈ S, v a)` along pairwise disjoint blocks `β` and `iterPolyDiff` evaluated at
`∑ a ∈ γ, v a`. -/
theorem iterPolyDiff_eq_iteratedDiscreteDeriv_of_disjoint {α : Type*} [DecidableEq α]
    {k : ℕ} (p : Polynomial ℤ) (v : α → ℤ) (β : Fin k → Finset α)
    (hβ : Pairwise (fun i j ↦ Disjoint (β i) (β j)))
    (γ : Finset α) (hγ : ∀ i : Fin k, Disjoint γ (β i)) :
    PaperLib.Combinatorics.iteratedDiscreteDeriv β (fun S : Finset α ↦ p.eval (∑ a ∈ S, v a)) γ =
      (iterPolyDiff (fun i ↦ ∑ a ∈ β i, v a) p).eval (∑ a ∈ γ, v a) := by
  rw [PaperLib.Combinatorics.iteratedDiscreteDeriv_eq_sum, eval_iterPolyDiff_eq_sum_powerset,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hdisj_γ : Disjoint γ (I.biUnion β) := Finset.disjoint_left.mpr fun a ha hbi ↦
    let ⟨i, _, hai⟩ := Finset.mem_biUnion.mp hbi; Finset.disjoint_left.mp (hγ i) ha hai
  rw [smul_eq_mul, neg_one_pow_add_eq_sub (by simpa using Finset.card_le_univ I),
    Finset.sum_union hdisj_γ, Finset.sum_biUnion fun i _ j _ hij ↦ hβ hij]

/-- Direct evaluation at `0` connecting `iterPolyDiff y p` and
`PaperLib.Combinatorics.iteratedDiscreteDeriv` on singleton blocks `{i}`. -/
theorem iterPolyDiff_eq_iteratedDiscreteDeriv {k : ℕ} (p : Polynomial ℤ) (y : Fin k → ℤ) :
    (iterPolyDiff y p).eval 0 =
      PaperLib.Combinatorics.iteratedDiscreteDeriv (fun i : Fin k ↦ ({i} : Finset (Fin k)))
        (fun S : Finset (Fin k) ↦ p.eval (∑ i ∈ S, y i)) ∅ := by
  simpa using (iterPolyDiff_eq_iteratedDiscreteDeriv_of_disjoint p y (fun i ↦ {i})
    (fun _ _ hij ↦ Finset.disjoint_singleton.mpr hij) ∅
    (fun _ ↦ Finset.disjoint_empty_left _)).symm

/-- Iterating more forward differences than `p.natDegree` annihilates `p`. -/
theorem iterPolyDiff_eq_zero_of_natDegree_lt :
    ∀ {r : ℕ} (h : Fin r → ℤ) {p : Polynomial ℤ}, p.natDegree < r → iterPolyDiff h p = 0
  | 0, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | r + 1, h, p, hp => by
    rw [iterPolyDiff_succ]
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | h1
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, polyShiftDiff_C, iterPolyDiff_zero_poly]
    · exact iterPolyDiff_eq_zero_of_natDegree_lt (Fin.tail h)
        (Nat.lt_of_lt_of_le (natDegree_polyShiftDiff_lt h1 (h 0)) (Nat.lt_succ_iff.mp hp))

/-- If all `(k + 1)`-fold `iterPolyDiff` evaluations vanish, then `S ↦ p.eval (∑ a ∈ S, v a)` is
a `PaperLib.Combinatorics.IsVIPPolynomial` of degree at most `k`. -/
theorem isVIPPolynomial_of_iterPolyDiff_eq_zero {α : Type*} [DecidableEq α] {k : ℕ}
    {p : Polynomial ℤ}
    (hzero : ∀ (y : Fin (k + 1) → ℤ) (n : ℤ), (iterPolyDiff y p).eval n = 0)
    (v : α → ℤ) :
    PaperLib.Combinatorics.IsVIPPolynomial k (fun S : Finset α ↦ p.eval (∑ a ∈ S, v a)) :=
  fun β hβ γ hγ ↦ by
    rw [iterPolyDiff_eq_iteratedDiscreteDeriv_of_disjoint p v β hβ γ hγ]; exact hzero _ _

private lemma mvPoly_totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {B : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_cons_self a s)) (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

private lemma totalDegree_aeval_X_unit_le {R : Type*} [CommRing R] (p : Polynomial R) :
    (Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit R) p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
  refine mvPoly_totalDegree_sum_le (Finset.range (p.natDegree + 1)) _ fun i hi ↦ ?_
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C (p.coeff i) : MvPolynomial Unit R).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hX1 : (MvPolynomial.X () : MvPolynomial Unit R).totalDegree ≤ 1 := by
    by_cases h : Nontrivial R
    · exact (MvPolynomial.totalDegree_X ()).le
    · rw [not_nontrivial_iff_subsingleton] at h
      rw [Subsingleton.elim (MvPolynomial.X () : MvPolynomial Unit R) 0]; simp
  have hX : ((MvPolynomial.X () : MvPolynomial Unit R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ i).trans (by simpa using Nat.mul_le_mul_left i hX1)
  omega

private lemma eval_aeval_X_unit {R : Type*} [CommRing R] (p : Polynomial R) (x : R) :
    MvPolynomial.eval (fun _ : Unit ↦ x)
      (Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit R) p) = p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | monomial n a => simp

/-- Any univariate polynomial `p : Polynomial R` over a commutative ring `R` with `p.natDegree ≤ k`
induces a `PaperLib.Combinatorics.IsVIPPolynomial k` map `S ↦ p.eval (∑ a ∈ S, v a)`. -/
theorem isVIPPolynomial_polynomial_eval {α R : Type*} [DecidableEq α] [CommRing R]
    {k : ℕ} (p : Polynomial R) (hp : p.natDegree ≤ k) (v : α → R) :
    PaperLib.Combinatorics.IsVIPPolynomial k (fun S : Finset α ↦ p.eval (∑ a ∈ S, v a)) := by
  let P : MvPolynomial Unit R := Polynomial.aeval (MvPolynomial.X ()) p
  have heq : (fun S : Finset α ↦ p.eval (∑ a ∈ S, v a)) =
      fun S : Finset α ↦ MvPolynomial.eval (∑ a ∈ S, fun _ : Unit ↦ v a) P := by
    ext S; rw [show (∑ a ∈ S, fun _ : Unit ↦ v a) = fun _ : Unit ↦ ∑ a ∈ S, v a by ext; simp,
      eval_aeval_X_unit]
  rw [heq]
  exact (PaperLib.Combinatorics.isVIPPolynomial_mvPolynomial P (fun a _ ↦ v a)).mono
    ((totalDegree_aeval_X_unit_le p).trans hp)

/-- Any polynomial `IP`-set associated with `p` (`MvPolynomial.eval 0 p = 0`) is a `VIP_{k,r}`-set
for `k = p.totalDegree` and every `r : ℕ`. -/
theorem IsPolynomialIPSet.isVIPkrSet {d : ℕ} {p : MvPolynomial (Fin d) ℤ} {A : Set ℤ}
    (hp0 : MvPolynomial.eval 0 p = 0) (hA : IsPolynomialIPSet p A) (r : ℕ) :
    PaperLib.Set.IsVIPkrSet p.totalDegree r A := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨fun s : Finset (Fin r) ↦ MvPolynomial.eval (∑ i ∈ s, x.get i) p,
    PaperLib.Combinatorics.isVIPPoly_mvPolynomial r p (fun i ↦ x.get i),
    by dsimp only; rw [Finset.sum_empty, hp0], ?_⟩
  rintro y ⟨α, hα, rfl⟩
  exact hx _ ((Hindman.fsFin_iff_exists_finsetSum.mpr ⟨α, hα, rfl⟩).toFS x)

/-- Preimages of `VIP_0*`-sets under multivariate integer polynomials vanishing at `0` are
`VIP_0*`-sets on `Fin d → ℤ`. -/
theorem isVIP0Star_preimage_mvPolynomial {d : ℕ} {p : MvPolynomial (Fin d) ℤ} {E : Set ℤ}
    (hp0 : MvPolynomial.eval 0 p = 0) (hE : PaperLib.Set.IsVIP0Star E) :
    PaperLib.Set.IsVIP0Star ((fun n : Fin d → ℤ ↦ MvPolynomial.eval n p) ⁻¹' E) := by
  intro k
  obtain ⟨r, hr, hEr⟩ := hE (p.totalDegree * k)
  refine ⟨r, hr, fun D ⟨φ, hpoly, h0, hsub⟩ ↦ ?_⟩
  have hD' : PaperLib.Set.IsVIPkrSet (p.totalDegree * k) r
      ((fun n : Fin d → ℤ ↦ MvPolynomial.eval n p) '' D) :=
    ⟨fun s ↦ MvPolynomial.eval (φ s) p, hpoly.mvPolynomial_comp p,
      by dsimp only; rw [h0, hp0],
      fun y ⟨α, hα, hy⟩ ↦ ⟨φ α, hsub ⟨α, hα, rfl⟩, hy⟩⟩
  obtain ⟨_, hyE, n, hnD, rfl⟩ := hEr hD'
  exact ⟨n, hyE, hnD⟩

/-- Every `VIP_0*`-set `E : Set ℤ` intersects every polynomial `IP`-set `A` associated with a
polynomial `p : MvPolynomial (Fin d) ℤ` satisfying `MvPolynomial.eval 0 p = 0`. -/
theorem isPolynomialIPSet_inter_isVIP0Star_nonempty {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    {A E : Set ℤ} (hp0 : MvPolynomial.eval 0 p = 0) (hA : IsPolynomialIPSet p A)
    (hE : PaperLib.Set.IsVIP0Star E) : (A ∩ E).Nonempty :=
  let ⟨r, _, hr⟩ := hE p.totalDegree
  let ⟨y, hyE, hyA⟩ := hr (hA.isVIPkrSet hp0 r)
  ⟨y, hyA, hyE⟩

private lemma finite_notMem_of_mem_remainderSet {G : Type*} (p : Ultrafilter G)
    (hp : p ∈ Ultrafilter.remainderSet G) {T : Set G} (hT : T.Finite) : T ∉ p := by
  classical
  intro hTp
  have hfin : ∀ F : Finset G, (F : Set G) ∈ p → False := by
    intro F hFp
    induction F using Finset.induction_on with
    | empty => simp at hFp
    | @insert a s _ ih =>
      rw [Finset.coe_insert, Set.insert_eq] at hFp
      rcases Ultrafilter.union_mem_iff.mp hFp with ha | hs
      · exact (Ultrafilter.mem_remainderSet_iff.mp hp) a (Ultrafilter.ext fun U ↦
          ⟨fun hU ↦ let ⟨_, h1, h2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem ha hU)
            (Set.mem_singleton_iff.mp h1) ▸ h2,
           fun hU ↦ Filter.mem_of_superset ha fun _ hx ↦
             (Set.mem_singleton_iff.mp hx).symm ▸ hU⟩)
      · exact ih hs
  exact hfin hT.toFinset (by simpa using hTp)

/-- Any `VIP_0*`-set `E : Set (Fin d → ℤ)` intersects `{s | Hindman.FS x s}` infinitely often
whenever `x : Stream' (Fin d → ℤ)` is norm-divergent. -/
theorem infinite_fs_inter_isVIP0Star_of_tendsto_norm {d : ℕ} {E : Set (Fin d → ℤ)}
    {x : Stream' (Fin d → ℤ)} (hE : PaperLib.Set.IsVIP0Star E)
    (hx : Filter.Tendsto (fun k ↦ ‖x.get k‖) Filter.atTop Filter.atTop) :
    ({s : Fin d → ℤ | Hindman.FS x s} ∩ E).Infinite := by
  let B : Set (Fin d → ℤ) := {s : Fin d → ℤ | Hindman.FS x s}
  have hB : B.IsNormDivIPSet := ⟨x, hx, fun _ h ↦ h⟩
  obtain ⟨p, hp_rem, hp_idem, hBp⟩ := Set.isNormDivIPSet_iff_exists_remainder_idempotent.mp hB
  have hEp : E ∈ p :=
    Set.isNormDivIPStar_iff_forall_remainder_idempotent.mp hE.isNormDivIPStar p hp_rem hp_idem
  exact fun hfin ↦ finite_notMem_of_mem_remainderSet p hp_rem hfin (Filter.inter_mem hBp hEp)

/-- Any pair of `VIP_0*`-sets `E : Set ℤ` and `E' : Set (Fin d → ℤ)` jointly meets
`{s | Hindman.FS x s}` (with `MvPolynomial.eval s p ∈ E`) infinitely often whenever `x` is
norm-divergent and `MvPolynomial.eval 0 p = 0`. -/
theorem infinite_fs_inter_preimage_isVIP0Star_of_tendsto_norm {d : ℕ}
    {p : MvPolynomial (Fin d) ℤ} {E : Set ℤ} {E' : Set (Fin d → ℤ)} {x : Stream' (Fin d → ℤ)}
    (hp0 : MvPolynomial.eval 0 p = 0) (hE : PaperLib.Set.IsVIP0Star E)
    (hE' : PaperLib.Set.IsVIP0Star E')
    (hx : Filter.Tendsto (fun k ↦ ‖x.get k‖) Filter.atTop Filter.atTop) :
    ({s : Fin d → ℤ | Hindman.FS x s} ∩
      (E' ∩ (fun n : Fin d → ℤ ↦ MvPolynomial.eval n p) ⁻¹' E)).Infinite :=
  infinite_fs_inter_isVIP0Star_of_tendsto_norm
    (hE'.inter (isVIP0Star_preimage_mvPolynomial hp0 hE)) hx

end PetVIPBridge

/-! ### 3. Hilbert-Space PET Induction and van der Corput Polynomial Decay -/

section PetVanDerCorput

private lemma tendsto_finset_sum_zero_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simpa [Finset.sum_cons] using (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma folner_unitShift_ratio_eq (F : Finset ℤ) (hF : F.Nonempty) :
    (((F.card : ℝ) - ((F.image (· + 1) ∩ F).card : ℝ)) / (F.card : ℝ)) =
      1 - (((F : Set ℤ) ∩ ((1 + ·) '' (F : Set ℤ))).ncard : ℝ) / (F.card : ℝ) := by
  have hinter : F.image (· + 1) ∩ F = F ∩ F.image (1 + ·) := by
    ext z; simp only [Finset.mem_inter, Finset.mem_image, add_comm (1 : ℤ)]; tauto
  rw [AddCommGroup.ncard_inter_image_add_eq_card F 1, ← hinter, sub_div,
    div_self (Nat.cast_ne_zero.mpr hF.card_pos.ne')]

/-- Asymptotic Følner van der Corput theorem on `ℤ` for any additive Følner sequence
`AddCommGroup.IsFolnerSeq Φ` (`Φ : ℕ → Finset ℤ`) in a complex inner product space. -/
theorem tendsto_folner_average_zero_of_isFolnerSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Φ : ℕ → Finset ℤ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (u : ℤ → H) {C : ℝ} (hu : ∀ n : ℤ, ‖u n‖ ≤ C)
    (hcorr : ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, inner ℂ (u n) (u (n + m))‖)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n‖)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (3 * C ^ 2 / ε ^ 2)
  set M₁ : ℕ := max M 1
  have hM₁_real : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
  have hterm1 : C ^ 2 / (M₁ : ℝ) < ε ^ 2 / 3 := by
    have hlt : 3 * C ^ 2 / ε ^ 2 < (M₁ : ℝ) :=
      lt_of_lt_of_le hM_gt (Nat.cast_le.mpr (le_max_left M 1))
    rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hlt
    rw [div_lt_div_iff₀ hM₁_real (by positivity : (0 : ℝ) < 3)]; linarith
  have hcorr_avg : Filter.Tendsto
      (fun N : ℕ ↦ 2 * ((M₁ : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M₁ : ℤ),
        ‖(((Φ N).card : ℂ))⁻¹ • ∑ n ∈ Φ N, inner ℂ (u n) (u (n + m))‖))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = 2 * ((M₁ : ℝ)⁻¹ * 0) by ring]
    refine Filter.Tendsto.const_mul 2 (Filter.Tendsto.const_mul (M₁ : ℝ)⁻¹
      (tendsto_finset_sum_zero_real _ _ fun m hm ↦ ?_))
    have hm' := Finset.mem_Icc.mp hm
    refine (hcorr m.toNat (by omega)).congr fun N ↦ ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, Int.toNat_of_nonneg (by omega)]
  have hbdy_tend : Filter.Tendsto
      (fun N : ℕ ↦ 12 * (M₁ : ℝ) * C ^ 2 *
        (1 - (((Φ N : Set ℤ) ∩ ((1 + ·) '' (Φ N : Set ℤ))).ncard : ℝ) / ((Φ N).card : ℝ)))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = 12 * (M₁ : ℝ) * C ^ 2 * (1 - 1) by ring]
    exact Filter.Tendsto.const_mul _ (tendsto_const_nhds.sub (hΦ.tendsto_inter_div 1))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcorr_avg) (ε ^ 2 / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hbdy_tend) (ε ^ 2 / 3) (by positivity)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hvdc := vanDerCorput_Icc_unitShift_bound u (Φ N) (hΦ.nonempty N) M₁ (le_max_right M 1) hu
  have hnorm_lhs : ‖(((Φ N).card : ℝ))⁻¹ • ∑ n ∈ Φ N, u n‖ ^ 2 =
      ‖(((Φ N).card : ℂ))⁻¹ • ∑ n ∈ Φ N, u n‖ ^ 2 := by
    rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_natCast, Complex.norm_natCast]
  have hterm2 := hN₁ N (le_trans (le_max_left N₁ N₂) hN)
  have hterm3 := hN₂ N (le_trans (le_max_right N₁ N₂) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hterm2
  rw [Real.dist_eq, sub_zero, ← folner_unitShift_ratio_eq (Φ N) (hΦ.nonempty N)] at hterm3
  have hterm3' := (le_abs_self _).trans_lt hterm3
  have hsq_lt : ‖(((Φ N).card : ℝ))⁻¹ • ∑ n ∈ Φ N, u n‖ ^ 2 < ε ^ 2 := by rw [hnorm_lhs]; linarith
  nlinarith [hsq_lt, norm_nonneg (((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n)]

private lemma pet_induction_decay_aux {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (avg : (ℤ → H) → ℕ → ℝ) (corrAvg : (ℤ → ℂ) → ℕ → ℝ)
    (hnonneg : ∀ w N, 0 ≤ corrAvg w N)
    (hvdc : ∀ u : ℤ → H, ∀ C : ℝ, (∀ n : ℤ, ‖u n‖ ≤ C) →
      (∀ m : ℕ, 1 ≤ m →
        Filter.Tendsto (fun N ↦ corrAvg (fun n ↦ inner ℂ (u n) (u (n + m))) N)
          Filter.atTop (nhds 0)) →
      Filter.Tendsto (fun N ↦ avg u N) Filter.atTop (nhds 0))
    (fam : α → Finset (Polynomial ℤ)) (seq : α → ℤ → H)
    (hbound : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → ∃ C : ℝ, ∀ n : ℤ, ‖seq a n‖ ≤ C)
    (hbase : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∀ P ∈ fam a, P.natDegree ≤ 1) →
      Filter.Tendsto (fun N : ℕ ↦ avg (seq a) N) Filter.atTop (nhds 0))
    (hstep : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∃ P ∈ fam a, 2 ≤ P.natDegree) →
      ∃ Q ∈ fam a, (∀ P ∈ fam a, Q.natDegree ≤ P.natDegree) ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ (r : ℕ) (a' : Fin r → α) (c : Fin r → ℝ) (err : ℕ → ℝ),
            (∀ j : Fin r, fam (a' j) = petStepFamily (fam a) Q (m : ℤ)) ∧
            Filter.Tendsto err Filter.atTop (nhds 0) ∧
            ∀ N : ℕ,
              corrAvg (fun n ↦ inner ℂ (seq a n) (seq a (n + m))) N ≤
                (∑ j : Fin r, c j * avg (seq (a' j)) N) + err N)
    (a : α) (ha : ∀ P ∈ fam a, 1 ≤ P.natDegree) :
    Filter.Tendsto (fun N : ℕ ↦ avg (seq a) N) Filter.atTop (nhds 0) := by
  suffices hind : ∀ s : PetSignature, ∀ b : α, petSignature (fam b) = s →
      (∀ P ∈ fam b, 1 ≤ P.natDegree) →
      Filter.Tendsto (fun N : ℕ ↦ avg (seq b) N) Filter.atTop (nhds 0) from hind _ a rfl ha
  intro s
  refine wellFounded_petLt.induction
    (C := fun s ↦ ∀ b : α, petSignature (fam b) = s → (∀ P ∈ fam b, 1 ≤ P.natDegree) →
      Filter.Tendsto (fun N : ℕ ↦ avg (seq b) N) Filter.atTop (nhds 0)) s ?_
  intro s ih b rfl hb
  by_cases hlin : ∀ P ∈ fam b, P.natDegree ≤ 1
  · exact hbase b hb hlin
  · push Not at hlin
    obtain ⟨Q, hQ, hQmin, hm⟩ := hstep b hb hlin
    obtain ⟨C, hC⟩ := hbound b hb
    refine hvdc (seq b) C hC fun m hm1 ↦ ?_
    obtain ⟨r, a', c, err, hfam', herr, hle⟩ := hm m hm1
    have hsub : ∀ j : Fin r,
        Filter.Tendsto (fun N : ℕ ↦ c j * avg (seq (a' j)) N) Filter.atTop (nhds 0) := fun j ↦ by
      have ha'j : ∀ R ∈ fam (a' j), 1 ≤ R.natDegree := fun R hR ↦
        petStepFamily_nonconst (fam b) Q (m : ℤ) R (hfam' j ▸ hR)
      have hlt : PetLt (petSignature (fam (a' j))) (petSignature (fam b)) :=
        hfam' j ▸ petSignature_petStepFamily_lt_of_nonconst hb hQ hQmin (m : ℤ)
      simpa using tendsto_const_nhds.mul (ih _ hlt (a' j) rfl ha'j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ hnonneg _ _) hle
    simpa using (tendsto_finset_sum_zero_real Finset.univ _ fun j _ ↦ hsub j).add herr

/-- **PET-Induction Følner van der Corput Decay Theorem** on `Finset ℕ`: any family of bounded
Hilbert-space sequences indexed by `a : α` with nonconstant polynomial signatures `fam a`, decaying
on degree-1 families and reducing shift correlations along `petStepFamily`, satisfies Følner average
decay to `0`. -/
theorem tendsto_folner_average_poly_vanDerCorput_zero {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : ℕ → Finset ℕ} (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    (fam : α → Finset (Polynomial ℤ)) (seq : α → ℤ → H)
    (hbound : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → ∃ C : ℝ, ∀ n : ℤ, ‖seq a n‖ ≤ C)
    (hbase : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∀ P ∈ fam a, P.natDegree ≤ 1) →
      Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖)
        Filter.atTop (nhds 0))
    (hstep : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∃ P ∈ fam a, 2 ≤ P.natDegree) →
      ∃ Q ∈ fam a, (∀ P ∈ fam a, Q.natDegree ≤ P.natDegree) ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ (r : ℕ) (a' : Fin r → α) (c : Fin r → ℝ) (err : ℕ → ℝ),
            (∀ j : Fin r, fam (a' j) = petStepFamily (fam a) Q (m : ℤ)) ∧
            Filter.Tendsto err Filter.atTop (nhds 0) ∧
            ∀ N : ℕ,
              ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, inner ℂ (seq a n) (seq a (n + m))‖ ≤
                (∑ j : Fin r, c j * ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq (a' j) n‖) + err N)
    (a : α) (ha : ∀ P ∈ fam a, 1 ≤ P.natDegree) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖)
      Filter.atTop (nhds 0) :=
  pet_induction_decay_aux
    (fun u N ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n‖)
    (fun w N ↦ ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, w n‖)
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
    (fun u _ hu hcorr ↦ tendsto_folner_average_zero_of_vanDerCorput_int hΦne hΦshift u hu hcorr)
    fam seq hbound hbase hstep a ha

/-- Specialization of `tendsto_folner_average_poly_vanDerCorput_zero` when the shift correlation
`inner ℂ (seq a n) (seq a (n + m))` decomposes pointwise as a finite sum
`∑ j, inner ℂ (v j) (seq (a' j) n)`. -/
theorem tendsto_folner_average_poly_vanDerCorput_zero_of_inner_eq {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : ℕ → Finset ℕ} (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    (fam : α → Finset (Polynomial ℤ)) (seq : α → ℤ → H)
    (hbound : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → ∃ C : ℝ, ∀ n : ℤ, ‖seq a n‖ ≤ C)
    (hbase : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∀ P ∈ fam a, P.natDegree ≤ 1) →
      Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖)
        Filter.atTop (nhds 0))
    (hstep : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∃ P ∈ fam a, 2 ≤ P.natDegree) →
      ∃ Q ∈ fam a, (∀ P ∈ fam a, Q.natDegree ≤ P.natDegree) ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ (r : ℕ) (a' : Fin r → α) (v : Fin r → H),
            (∀ j : Fin r, fam (a' j) = petStepFamily (fam a) Q (m : ℤ)) ∧
            ∀ n : ℤ, inner ℂ (seq a n) (seq a (n + m)) =
              ∑ j : Fin r, inner ℂ (v j) (seq (a' j) n))
    (a : α) (ha : ∀ P ∈ fam a, 1 ≤ P.natDegree) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖)
      Filter.atTop (nhds 0) := by
  refine tendsto_folner_average_poly_vanDerCorput_zero hΦne hΦshift fam seq hbound hbase
    (fun b hb hdeg2 ↦ ?_) a ha
  obtain ⟨Q, hQ, hQmin, hm⟩ := hstep b hb hdeg2
  refine ⟨Q, hQ, hQmin, fun m hm1 ↦ ?_⟩
  obtain ⟨r, a', v, hfam', hid⟩ := hm m hm1
  refine ⟨r, a', fun j ↦ ‖v j‖, fun _ ↦ 0, hfam', tendsto_const_nhds, fun N ↦ ?_⟩
  have hsum : ∑ n ∈ Φ N, inner ℂ (seq b n) (seq b (n + m)) =
      ∑ j : Fin r, inner ℂ (v j) (∑ n ∈ Φ N, seq (a' j) n) := by
    simp_rw [hid]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sum]
  rw [hsum, add_zero]
  have hinv0 : (0 : ℝ) ≤ ((Φ N).card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv0).trans ?_
  rw [Finset.mul_sum]
  have heq : ∀ j : Fin r, ((Φ N).card : ℝ)⁻¹ * ‖inner ℂ (v j) (∑ n ∈ Φ N, seq (a' j) n)‖ =
      ‖inner ℂ (v j) (((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq (a' j) n)‖ := fun j ↦ by
    rw [← smul_one_smul ℂ ((Φ N).card : ℝ)⁻¹ (∑ n ∈ Φ N, seq (a' j) n), inner_smul_right,
      Complex.real_smul, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv0]
  simp_rw [heq]
  exact Finset.sum_le_sum fun j _ ↦ norm_inner_le_norm _ _

/-- **PET-Induction Følner van der Corput Decay Theorem** on `Finset ℤ` for any additive Følner
sequence `AddCommGroup.IsFolnerSeq Φ`. -/
theorem tendsto_isFolnerSeq_poly_vanDerCorput_zero {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : ℕ → Finset ℤ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (fam : α → Finset (Polynomial ℤ)) (seq : α → ℤ → H)
    (hbound : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → ∃ C : ℝ, ∀ n : ℤ, ‖seq a n‖ ≤ C)
    (hbase : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∀ P ∈ fam a, P.natDegree ≤ 1) →
      Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖)
        Filter.atTop (nhds 0))
    (hstep : ∀ a : α, (∀ P ∈ fam a, 1 ≤ P.natDegree) → (∃ P ∈ fam a, 2 ≤ P.natDegree) →
      ∃ Q ∈ fam a, (∀ P ∈ fam a, Q.natDegree ≤ P.natDegree) ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ (r : ℕ) (a' : Fin r → α) (c : Fin r → ℝ) (err : ℕ → ℝ),
            (∀ j : Fin r, fam (a' j) = petStepFamily (fam a) Q (m : ℤ)) ∧
            Filter.Tendsto err Filter.atTop (nhds 0) ∧
            ∀ N : ℕ,
              ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, inner ℂ (seq a n) (seq a (n + m))‖ ≤
                (∑ j : Fin r, c j * ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq (a' j) n‖) + err N)
    (a : α) (ha : ∀ P ∈ fam a, 1 ≤ P.natDegree) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖)
      Filter.atTop (nhds 0) :=
  pet_induction_decay_aux
    (fun u N ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n‖)
    (fun w N ↦ ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, w n‖)
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
    (fun u _ hu hcorr ↦ tendsto_folner_average_zero_of_isFolnerSeq hΦ u hu hcorr)
    fam seq hbound hbase hstep a ha

private lemma poly_eval_eq_linear_of_natDegree_eq_one (R : Polynomial ℤ) (hR : R.natDegree = 1)
    (n : ℤ) : R.eval n = R.coeff 0 + R.leadingCoeff * n := by
  have hev := congrArg (Polynomial.eval n) (Polynomial.as_sum_range_C_mul_X_pow R)
  rw [hR] at hev
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, pow_zero, pow_one, mul_one] at hev
  rw [hev, Polynomial.leadingCoeff, hR, mul_comm (R.coeff 1) n]

/-- **Unitary Polynomial Følner Decay**: for any unitary `ℤ`-action `U : ℤ → (H ≃ₗᵢ[ℂ] H)` on a
complex inner product space `H`, any nonconstant polynomial `P : Polynomial ℤ`, and any
`v : H`, if the linear Følner averages `U ((k : ℤ) * P.leadingCoeff * n) v` decay to `0` for all
`k ≥ 1`, then `‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, U (P.eval n) v‖ → 0`. -/
theorem tendsto_folner_average_unitary_poly_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : ℕ → Finset ℕ} (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    (U : ℤ → (H ≃ₗᵢ[ℂ] H))
    (hU0 : ∀ x : H, U 0 x = x)
    (hUadd : ∀ a b : ℤ, ∀ x : H, U (a + b) x = U a (U b x))
    (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) (v : H)
    (hlin : ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto
        (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, U ((k : ℤ) * P.leadingCoeff * n) v‖)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, U (P.eval n) v‖)
      Filter.atTop (nhds 0) := by
  let α : Type := {R : Polynomial ℤ //
    1 ≤ R.natDegree ∧ ∃ k : ℕ, 1 ≤ k ∧ R.leadingCoeff = (k : ℤ) * P.leadingCoeff}
  let fam : α → Finset (Polynomial ℤ) := fun a ↦ {a.1}
  let seq : α → ℤ → H := fun a n ↦ U (a.1.eval n) v
  refine tendsto_folner_average_poly_vanDerCorput_zero_of_inner_eq hΦne hΦshift fam seq
    (fun a _ ↦ ⟨‖v‖, fun n ↦ by simp [seq, (U (a.1.eval n)).norm_map]⟩) ?_ ?_
    ⟨P, hP, 1, le_rfl, by simp⟩ (fun R hR ↦ (Finset.mem_singleton.mp hR) ▸ hP)
  · intro a _ hle1
    have hdeg1 : a.1.natDegree = 1 := le_antisymm (hle1 a.1 (Finset.mem_singleton_self a.1)) a.2.1
    obtain ⟨k, hk1, hklc⟩ := a.2.2
    have hnorm_eq : ∀ N : ℕ, ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, seq a n‖ =
        ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, U ((k : ℤ) * P.leadingCoeff * n) v‖ := by
      intro N
      have hsum_eq : ∑ n ∈ Φ N, seq a n =
          U (a.1.coeff 0) (∑ n ∈ Φ N, U ((k : ℤ) * P.leadingCoeff * n) v) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [seq]; rw [poly_eval_eq_linear_of_natDegree_eq_one a.1 hdeg1, hklc, hUadd]
      rw [hsum_eq, ← smul_one_smul ℂ ((Φ N).card : ℝ)⁻¹, ← map_smul, (U (a.1.coeff 0)).norm_map,
        smul_one_smul]
    exact (hlin k hk1).congr fun N ↦ (hnorm_eq N).symm
  · intro a _ ⟨R, hR, hR2⟩
    refine ⟨a.1, Finset.mem_singleton_self a.1, fun S hS ↦ by rw [Finset.mem_singleton.mp hS],
      fun m hm1 ↦ ?_⟩
    have hmne : (m : ℤ) ≠ 0 := by omega
    have hdeg2 : 2 ≤ a.1.natDegree := (Finset.mem_singleton.mp hR) ▸ hR2
    obtain ⟨k, hk1, hklc⟩ := a.2.2
    let R' : Polynomial ℤ := polyShiftDiff (m : ℤ) a.1
    have hR'1 : 1 ≤ R'.natDegree := by rw [natDegree_polyShiftDiff a.2.1 hmne]; omega
    have hR'lc : R'.leadingCoeff = ((a.1.natDegree * m * k : ℕ) : ℤ) * P.leadingCoeff := by
      dsimp only [R']; rw [leadingCoeff_polyShiftDiff a.2.1 hmne, hklc]; push_cast; ring
    let a'0 : α := ⟨R', hR'1, a.1.natDegree * m * k,
      Nat.mul_pos (Nat.mul_pos (by omega) hm1) hk1, hR'lc⟩
    refine ⟨1, fun _ ↦ a'0, fun _ ↦ v, fun _ ↦ ?_, fun n ↦ ?_⟩
    · ext S; simp only [fam, Finset.mem_singleton, mem_petStepFamily_iff]
      exact ⟨fun h ↦ ⟨h ▸ hR'1, Or.inr h.symm⟩,
        fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, rfl, hq⟩ ↦ (hq ▸ polyShiftDiff_eq_self _ _).symm) Eq.symm⟩
    · simp only [Fin.sum_univ_one, seq, a'0, R']
      have hisom := (U (-(a.1.eval n))).inner_map_map (U (a.1.eval n) v) (U (a.1.eval (n + m)) v)
      have harg : -(a.1.eval n) + a.1.eval (n + m) = (polyShiftDiff (m : ℤ) a.1).eval n := by
        rw [eval_polyShiftDiff]; ring
      rw [← hisom, ← hUadd (-_) _ v, neg_add_cancel, hU0, ← hUadd, harg]

private lemma tendsto_folner_average_cexp_linear_zero {Φ : ℕ → Finset ℕ}
    (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    {θ : ℝ} (hθ : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * θ))‖)
      Filter.atTop (nhds 0) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 1 := fun hz1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEqC : (θ : ℂ) = (k : ℤ) := mul_left_cancel₀ hpi (by linear_combination hk)
    exact hθ k (by exact_mod_cast hEqC)
  have hz_norm : ‖z‖ = 1 := by
    rw [show z = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) by
      dsimp only [z]; congr 1; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  have hbound : ∀ N : ℕ,
      ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * θ))‖ ≤
        (2 / ‖1 - z‖) * (1 - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)) := by
    intro N
    simp_rw [show ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * θ)) = z ^ n from
      fun n ↦ by dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hdiff : (1 - z) * ∑ n ∈ Φ N, z ^ n =
        ∑ x ∈ Φ N \ (Φ N).image (· + 1), z ^ x - ∑ x ∈ (Φ N).image (· + 1) \ Φ N, z ^ x := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ n ∈ Φ N, z * z ^ n = ∑ x ∈ (Φ N).image (· + 1), z ^ x := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        exact Finset.sum_congr rfl fun n _ ↦ (pow_succ' z n).symm
      have h1 := Finset.sum_sdiff (f := fun x ↦ z ^ x)
        (Finset.inter_subset_left (s₁ := Φ N) (s₂ := (Φ N).image (· + 1)))
      have h2 := Finset.sum_sdiff (f := fun x ↦ z ^ x)
        (Finset.inter_subset_left (s₁ := (Φ N).image (· + 1)) (s₂ := Φ N))
      rw [Finset.sdiff_inter_self_left] at h1 h2
      rw [Finset.inter_comm ((Φ N).image (· + 1)) (Φ N)] at h2
      rw [hshift, ← h1, ← h2]; abel
    have hcard1 : (Φ N \ (Φ N).image (· + 1)).card =
        (Φ N).card - ((Φ N).image (· + 1) ∩ Φ N).card := by
      have h := Finset.card_sdiff_add_card_inter (Φ N) ((Φ N).image (· + 1))
      rw [Finset.inter_comm] at h; omega
    have hcard2 : ((Φ N).image (· + 1) \ Φ N).card =
        (Φ N).card - ((Φ N).image (· + 1) ∩ Φ N).card := by
      have h := Finset.card_sdiff_add_card_inter ((Φ N).image (· + 1)) (Φ N)
      rw [Finset.card_image_of_injective (Φ N) (fun _ _ h ↦ by omega)] at h; omega
    have hnorm_sum : ‖1 - z‖ * ‖∑ n ∈ Φ N, z ^ n‖ ≤
        2 * (((Φ N).card - ((Φ N).image (· + 1) ∩ Φ N).card : ℕ) : ℝ) := by
      rw [← norm_mul, hdiff]
      have hb : ∀ S : Finset ℕ, S.card = (Φ N).card - ((Φ N).image (· + 1) ∩ Φ N).card →
          ‖∑ x ∈ S, z ^ x‖ ≤ (((Φ N).card - ((Φ N).image (· + 1) ∩ Φ N).card : ℕ) : ℝ) :=
        fun S hS ↦ (norm_sum_le _ _).trans (by
          simpa [hS] using Finset.sum_le_card_nsmul S (fun x ↦ ‖z ^ x‖) (1 : ℝ) fun _ _ ↦ by
            simp [hz_norm])
      exact (norm_sub_le _ _).trans (by linarith [hb _ hcard1, hb _ hcard2])
    have hΦpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦne N).card_pos
    rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)] at hnorm_sum
    have hd : ‖∑ n ∈ Φ N, z ^ n‖ ≤
        (2 * (((Φ N).card : ℝ) - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ))) / ‖1 - z‖ :=
      (le_div_iff₀ h1z).mpr (by linarith)
    have hle_div : ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, z ^ n‖ ≤
        (2 / ‖1 - z‖) * (1 - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)) :=
      (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hΦpos.le)).trans_eq
        (by field_simp [hΦpos.ne'])
    simpa [norm_smul, norm_inv, Real.norm_natCast] using hle_div
  have hrhs : Filter.Tendsto
      (fun N : ℕ ↦ (2 / ‖1 - z‖) * (1 - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = (2 / ‖1 - z‖) * (1 - 1) by ring]
    exact Filter.Tendsto.const_mul _ (tendsto_const_nhds.sub hΦshift)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) hbound

/-- **Weyl Polynomial Exponential-Sum Følner Decay**: for any polynomial `P : Polynomial ℤ` with
`1 ≤ P.natDegree`, any irrational `α : ℝ`, and any unit-shift Følner sequence `Φ : ℕ → Finset ℕ`,
the Følner averages of `n ↦ Complex.exp (2πi P(n) α)` converge to `0`. -/
theorem tendsto_folner_average_cexp_poly_zero {Φ : ℕ → Finset ℕ}
    (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) {α : ℝ} (hα : Irrational α) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N,
          Complex.exp (2 * Real.pi * Complex.I * (((P.eval n : ℤ) : ℝ) * α))‖)
      Filter.atTop (nhds 0) := by
  let rot : ℤ → (ℂ ≃ₗᵢ[ℂ] ℂ) := fun a ↦
    { toFun := fun z ↦ Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * α)) * z
      invFun := fun z ↦ Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * α))) * z
      left_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      right_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      map_add' := mul_add _
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      norm_map' := fun z ↦ by
        have hc : ‖Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * α))‖ = 1 := by
          rw [show (2 * Real.pi * Complex.I * ((a : ℝ) * α : ℂ)) =
            ((2 * Real.pi * ((a : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        change ‖Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * α)) * z‖ = ‖z‖
        rw [norm_mul, hc, one_mul] }
  have hrot_one : ∀ a : ℤ,
      rot a 1 = Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * α)) := fun _ ↦ mul_one _
  have hrot_add : ∀ a b : ℤ, ∀ x : ℂ, rot (a + b) x = rot a (rot b x) := fun a b x ↦ by
    change Complex.exp (2 * Real.pi * Complex.I * (((a + b : ℤ) : ℝ) * α)) * x =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * α)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) * α)) * x)
    conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hlin : ∀ k : ℕ, 1 ≤ k → Filter.Tendsto
      (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, rot ((k : ℤ) * P.leadingCoeff * n) 1‖)
      Filter.atTop (nhds 0) := fun k hk1 ↦ by
    have hθ : ∀ m : ℤ, (((k : ℤ) * P.leadingCoeff : ℤ) : ℝ) * α ≠ (m : ℝ) := fun m hm ↦
      (hα.intCast_mul (mul_ne_zero (by omega) (Polynomial.leadingCoeff_ne_zero.mpr hP0))).ne_int
        m hm
    refine (tendsto_folner_average_cexp_linear_zero hΦne hΦshift hθ).congr fun N ↦ ?_
    congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hrot_one]; congr 1; push_cast; ring
  refine (tendsto_folner_average_unitary_poly_zero hΦne hΦshift rot
    (fun x ↦ by change Complex.exp (2 * Real.pi * Complex.I * (((0 : ℤ) : ℝ) * α)) * x = x; simp)
    hrot_add P hP 1 hlin).congr fun N ↦ ?_
  congr 2; exact Finset.sum_congr rfl fun n _ ↦ hrot_one _

end PetVanDerCorput

/-! ### 4. Simultaneous Torus Polynomial IP and VIP Recurrence -/

section TorusRecurrence

private lemma torus_nbhd_inter_compl_zero_eq {d ℓ t : ℕ}
    (p : Fin ℓ → MvPolynomial (Fin d) ℤ) (α : UnitAddTorus (Fin t))
    (U : Set (UnitAddTorus (Fin t))) :
    (⋂ j : Fin ℓ, {n : Fin d → ℤ | (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}) ∩
        {(0 : Fin d → ℤ)}ᶜ =
      {n : Fin d → ℤ |
        n ≠ 0 ∧ ∀ j : Fin ℓ, (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U} := by
  ext n; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]; tauto

/-- Punctured (`n ≠ 0`) simultaneous multidimensional torus recurrence set is `A-VIP_0*` whenever
`0 < d` and every polynomial vanishes at `0`. -/
theorem isAlmostVIP0Star_torus_nbhd_compl_zero {d ℓ t : ℕ} (hd : 0 < d)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    PaperLib.Set.IsAlmostVIP0Star ({n : Fin d → ℤ |
      n ≠ 0 ∧ ∀ j : Fin ℓ,
        (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}) := by
  rw [← torus_nbhd_inter_compl_zero_eq p α U]
  have hV := PaperLib.Set.isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero hp0 α hU h0
  exact hV.isAlmostVIP0Star.inter (PaperLib.Set.isAlmostVIP0Star_compl_singleton_zero hd)

/-- Punctured (`n ≠ 0`) simultaneous multidimensional torus recurrence set is norm-divergent `IP*`
(`Set.IsNormDivIPStar`) whenever every polynomial vanishes at `0`. -/
theorem isNormDivIPStar_torus_nbhd_compl_zero {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    ({n : Fin d → ℤ |
      n ≠ 0 ∧ ∀ j : Fin ℓ,
        (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}).IsNormDivIPStar := by
  obtain ⟨r₁, _, hE_dist⟩ :=
    (PaperLib.Set.isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero hp0 α hU h0).isDistinctIPrStar
  have h0_dist : ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)).IsDistinctIPrStar 2 := by
    rintro B ⟨x, hxinj, hsub⟩
    by_cases hx0 : x 0 = 0
    · exact ⟨x 1, fun h ↦ absurd (hxinj (h.trans hx0.symm)) (by decide),
        hsub _ (Hindman.FSFin.of_tail x (Hindman.FSFin.head (Fin.tail x)))⟩
    · exact ⟨x 0, hx0, hsub _ (Hindman.FSFin.head x)⟩
  obtain ⟨R, hR⟩ := hE_dist.exists_inter h0_dist
  rw [← torus_nbhd_inter_compl_zero_eq p α U]
  exact hR.isNormDivIPStar

/-- **Simultaneous Torus Polynomial IP Recurrence**: for any norm-divergent `IP`-set
`B ⊆ Fin d → ℤ`, any tuple `p : Fin ℓ → MvPolynomial (Fin d) ℤ` vanishing at `0`, any torus point
`α : UnitAddTorus (Fin t)`, and any open neighborhood `U` of `0`, there exists a nonzero element
`n ∈ B` such that `MvPolynomial.eval n (p j) • α ∈ U` for all `j : Fin ℓ`. -/
theorem exists_simultaneous_torus_poly_ip_recurrence {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U)
    {B : Set (Fin d → ℤ)} (hB : B.IsNormDivIPSet) :
    ∃ n ∈ B, n ≠ 0 ∧ ∀ j : Fin ℓ, (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U :=
  let ⟨n, ⟨hn0, hnU⟩, hnB⟩ := isNormDivIPStar_torus_nbhd_compl_zero hp0 α hU h0 hB
  ⟨n, hnB, hn0, hnU⟩

/-- Simultaneous torus polynomial recurrence inside any `IP`-set `B ⊆ Fin d → ℤ`. -/
theorem exists_simultaneous_torus_poly_ip_recurrence_of_isIPSet {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U)
    {B : Set (Fin d → ℤ)} (hB : B.IsIPSet) :
    ∃ n ∈ B, ∀ j : Fin ℓ, (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U := by
  obtain ⟨n, hnE, hnB⟩ :=
    (PaperLib.Set.isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero hp0 α hU h0).isIPStar hB
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hnE
  exact ⟨n, hnB, hnE⟩

/-- Simultaneous torus polynomial recurrence inside any `VIP_{k,r}`-set for sufficiently large
`r > 0` depending only on `(p, α, U, k)`. -/
theorem exists_simultaneous_torus_poly_vip_recurrence {d ℓ t : ℕ} (k : ℕ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    ∃ r : ℕ, 0 < r ∧ ∀ ⦃B : Set (Fin d → ℤ)⦄, PaperLib.Set.IsVIPkrSet k r B →
      ∃ n ∈ B, ∀ j : Fin ℓ, (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U := by
  obtain ⟨r, hr, hkr⟩ := PaperLib.Set.isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero hp0 α hU h0 k
  refine ⟨r, hr, fun B hB ↦ ?_⟩
  obtain ⟨n, hnE, hnB⟩ := hkr hB
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hnE
  exact ⟨n, hnB, hnE⟩

/-- Nonzero simultaneous torus polynomial recurrence inside any `VIP_{k,r}`-set avoiding `0`. -/
theorem exists_nonzero_simultaneous_torus_poly_vip_recurrence {d ℓ t : ℕ} (k : ℕ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    ∃ r : ℕ, 0 < r ∧ ∀ ⦃B : Set (Fin d → ℤ)⦄, PaperLib.Set.IsVIPkrSet k r B →
      (0 : Fin d → ℤ) ∉ B →
      ∃ n ∈ B, n ≠ 0 ∧ ∀ j : Fin ℓ, (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U :=
  let ⟨r, hr, hrec⟩ := exists_simultaneous_torus_poly_vip_recurrence k hp0 α hU h0
  ⟨r, hr, fun _ hB h0B ↦
    let ⟨n, hnB, hnU⟩ := hrec hB; ⟨n, hnB, ne_of_mem_of_not_mem hnB h0B, hnU⟩⟩

end TorusRecurrence

/-! ### 5. Non-Degenerate Witnesses -/

section Witnesses

private lemma fs_pow_two_pos {x : Stream' (Fin 1 → ℤ)} (hx : x = fun k _ ↦ (2 ^ k : ℤ))
    {s : Fin 1 → ℤ} (hs : Hindman.FS x s) : 1 ≤ s 0 := by
  obtain ⟨H, ⟨k₀, hk₀⟩, rfl⟩ := Hindman.fs_iff_exists_finsetSum.mp hs
  subst hx
  have hle : (2 ^ k₀ : ℤ) ≤ ∑ k ∈ H, (2 ^ k : ℤ) :=
    Finset.single_le_sum (fun k _ ↦ by positivity) hk₀
  have h1 : (1 : ℤ) ≤ 2 ^ k₀ := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  rw [Finset.sum_apply]; change 1 ≤ ∑ k ∈ H, (2 ^ k : ℤ); exact h1.trans hle

/-- Non-degenerate quadratic polynomial IP witness: `p = X_0^2` generates a genuine
`IsPolynomialIPSet` inside `{m : ℤ | ∃ k : ℕ, 1 ≤ k ∧ m = (k : ℤ) ^ 2}` that intersects every
`VIP_0*`-set in `ℤ`. -/
example :
    let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 ^ 2
    let A : Set ℤ := {m : ℤ | ∃ k : ℕ, 1 ≤ k ∧ m = (k : ℤ) ^ 2}
    IsPolynomialIPSet p A ∧ ∀ E : Set ℤ, PaperLib.Set.IsVIP0Star E → (A ∩ E).Nonempty := by
  intro p A
  have hA : IsPolynomialIPSet p A := ⟨fun k _ ↦ (2 ^ k : ℤ), fun s hs ↦ by
    have hs1 : 1 ≤ s 0 := fs_pow_two_pos rfl hs
    exact ⟨(s 0).toNat, by omega, by simp [p, Int.toNat_of_nonneg (by omega : 0 ≤ s 0)]⟩⟩
  exact ⟨hA, fun E hE ↦ isPolynomialIPSet_inter_isVIP0Star_nonempty (by simp [p]) hA hE⟩

/-- Non-degenerate quadratic+linear polynomial IP witness: `p = X_0^2 + X_0` generates a genuine
`IsPolynomialIPSet` inside `{m : ℤ | ∃ k : ℤ, 1 ≤ k ∧ m = k ^ 2 + k}` that intersects every
`VIP_0*`-set in `ℤ`. -/
example :
    let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0
    let A : Set ℤ := {m : ℤ | ∃ k : ℤ, 1 ≤ k ∧ m = k ^ 2 + k}
    MvPolynomial.eval 0 p = 0 ∧ IsPolynomialIPSet p A ∧
      ∀ E : Set ℤ, PaperLib.Set.IsVIP0Star E → (A ∩ E).Nonempty := by
  intro p A
  have hp0 : MvPolynomial.eval 0 p = 0 := by simp [p]
  have hA : IsPolynomialIPSet p A :=
    ⟨fun k _ ↦ (2 ^ k : ℤ), fun s hs ↦ ⟨s 0, fs_pow_two_pos rfl hs, by simp [p]⟩⟩
  exact ⟨hp0, hA, fun E hE ↦ isPolynomialIPSet_inter_isVIP0Star_nonempty hp0 hA hE⟩

private lemma eval_iterPolyDiff_of_natDegree_eq {r : ℕ} (P : Polynomial ℤ) (hdeg : P.natDegree = r)
    (y : Fin r → ℤ) (n : ℤ) :
    (iterPolyDiff y P).eval n = (Nat.factorial r : ℤ) * P.leadingCoeff * ∏ i, y i := by
  subst hdeg; exact eval_iterPolyDiff_natDegree P y n

/-- Concrete bridge witness on `P = X^3` and `y = ![1, 2, 3]`: `iterPolyDiff` agrees with
`PaperLib.Combinatorics.iteratedDiscreteDeriv`, evaluates to `36`, and induces a `VIP`-polynomial
of degree at most `3`. -/
example :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let y : Fin 3 → ℤ := ![1, 2, 3]
    (iterPolyDiff y P).eval 0 =
        PaperLib.Combinatorics.iteratedDiscreteDeriv (fun i : Fin 3 ↦ ({i} : Finset (Fin 3)))
          (fun S : Finset (Fin 3) ↦ P.eval (∑ i ∈ S, y i)) ∅ ∧
      (iterPolyDiff y P).eval 0 = 36 ∧
      PaperLib.Combinatorics.IsVIPPolynomial 3
        (fun S : Finset (Fin 3) ↦ P.eval (∑ i ∈ S, y i)) := by
  intro P y
  have hdeg : P.natDegree = 3 := Polynomial.natDegree_X_pow 3
  have hev : (iterPolyDiff y P).eval 0 = 36 := by
    rw [eval_iterPolyDiff_of_natDegree_eq P hdeg y 0, Polynomial.leadingCoeff_X_pow 3]
    norm_num [y, Fin.prod_univ_three]
  exact ⟨iterPolyDiff_eq_iteratedDiscreteDeriv P y, hev,
    isVIPPolynomial_polynomial_eval P (by rw [hdeg]) y⟩

/-- Concrete PET Weyl Følner decay witness on `P = X^2 + X^3`, `α = √2`, and
`Φ N = Finset.Icc 1 (N + 1)`. -/
example :
    let P : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X ^ 3
    Filter.Tendsto
      (fun N : ℕ ↦
        ‖(((Finset.Icc 1 (N + 1)).card : ℝ))⁻¹ • ∑ n ∈ Finset.Icc 1 (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * (((P.eval n : ℤ) : ℝ) * Real.sqrt 2))‖)
      Filter.atTop (nhds 0) := by
  intro P
  have hP : 1 ≤ P.natDegree := by
    have hlt : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree <
        (Polynomial.X ^ 3 : Polynomial ℤ).natDegree := by simp
    rw [show P = Polynomial.X ^ 3 + Polynomial.X ^ 2 by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    omega
  exact tendsto_folner_average_cexp_poly_zero
    (fun N ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
    tendsto_Icc_unitShift_ratio_one P hP irrational_sqrt_two

/-- Concrete simultaneous `(n^2, n^3)` torus recurrence witness inside the norm-divergent dyadic
`IP`-set `{s : Fin 1 → ℤ | Hindman.FS (fun k _ ↦ (2 ^ k : ℤ)) s}` for any
`α : UnitAddTorus (Fin 2)`. -/
example (α : UnitAddTorus (Fin 2)) :
    let p : Fin 2 → MvPolynomial (Fin 1) ℤ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 3]
    let B : Set (Fin 1 → ℤ) := {s : Fin 1 → ℤ | Hindman.FS (fun k _ ↦ (2 ^ k : ℤ)) s}
    ∃ n ∈ B, n ≠ 0 ∧
      ∀ j : Fin 2,
        (fun s : Fin 2 ↦ MvPolynomial.eval n (p j) • α s) ∈
          Metric.ball (0 : UnitAddTorus (Fin 2)) (1 / 4) := by
  intro p B
  have hB : B.IsNormDivIPSet := by
    refine ⟨fun k _ ↦ (2 ^ k : ℤ), ?_, fun _ hs ↦ hs⟩
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨K, hK⟩ := exists_nat_gt R
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle : ‖(2 ^ k : ℤ)‖ ≤ ‖Stream'.get (fun (k : ℕ) (_ : Fin 1) ↦ (2 ^ k : ℤ)) k‖ :=
      norm_le_pi_norm (fun _ : Fin 1 ↦ (2 ^ k : ℤ)) 0
    have hnorm : ‖(2 ^ k : ℤ)‖ = ((2 ^ k : ℕ) : ℝ) := by
      rw [Int.norm_eq_abs, abs_of_nonneg (by positivity)]; norm_cast
    have hpow : (K : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk.trans (Nat.lt_two_pow_self).le
    linarith
  exact exists_simultaneous_torus_poly_ip_recurrence (fun j ↦ by fin_cases j <;> simp [p]) α
    Metric.isOpen_ball (Metric.mem_ball_self (by norm_num)) hB

end Witnesses

end PaperLib.Dynamics.AvilaHochmanCore
