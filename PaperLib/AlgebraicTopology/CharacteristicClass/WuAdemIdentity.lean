module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SymmetricSteenrod
public import PaperLib.AlgebraicTopology.CharacteristicClass.StiefelWhitney

/-!
# Wu's Formula from the Adem Recurrence via the Thom Module

This module constructs the universal Adem--Wu recurrence polynomials $P_{j,k}$ in
$\mathbb{F}_2[w_1, w_2, \dots]$, proves that the elementary symmetric generators
$w_n = e_n$ in `TauCeti.SymmetricFunction (ZMod 2)` satisfy the Adem--Wu recurrence
(`PaperLib.AlgebraicTopology.SatisfiesAdemWuRecurrence`) by lifting the Adem relations in the
twisted Thom $\mathcal{A}$-module `SymmetricThom` under standard Lean axioms, deduces the
polynomial identity equating $P_{j,k}$ with Wu's binomial expansion, and concludes that any
Steenrod algebra sequence satisfying the Adem--Wu recurrence satisfies Wu's unreduced formula
(`IsWuStiefelWhitney`).

## Main definitions

- `PaperLib.AlgebraicTopology.ademWuVar`: polynomial variable generator corresponding to $w_m$ (`1`
  for $m = 0$, `MvPolynomial.X n` for $m = n + 1$).
- `PaperLib.AlgebraicTopology.ademWuPoly`: universal Adem--Wu recurrence polynomial $P_{j,k}$
  defined by strong recursion on $k$.
- `PaperLib.AlgebraicTopology.SatisfiesAdemWuRecurrence`: predicate asserting $w_0 = 1$ and the
  Adem--Wu recurrence for all $1 \le k \le j$.

## Main results

- `PaperLib.AlgebraicTopology.satisfiesAdemWuRecurrence_stableEsymm`:
  `TauCeti.stableEsymm (ZMod 2)` satisfies `SatisfiesAdemWuRecurrence`.
- `PaperLib.AlgebraicTopology.aeval_ademWuPoly`: for any Steenrod algebra satisfying
  `SatisfiesAdemWuRecurrence w`, evaluating `ademWuPoly j k` at `w` gives `Sq^k_j(w_j)`.
- `PaperLib.AlgebraicTopology.ademWuPoly_eq_sum_wuBinom`: polynomial identity in
  `MvPolynomial ℕ (ZMod 2)` equating `ademWuPoly j k` with Wu's binomial sum.
- `PaperLib.AlgebraicTopology.isWuStiefelWhitney_of_satisfiesAdemWuRecurrence`: derivation of
  `IsWuStiefelWhitney w` from `SatisfiesAdemWuRecurrence w`.

## References

- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), Chapter 8.
- W.-T. Wu, *Classes caractéristiques et $i$-carrés d'une variété*, C. R. Acad. Sci. Paris 230
  (1950), 508–511.
- W.-T. Wu, *On Pontryagin classes. II*, Sci. Sinica 4 (1955), 455–490.
- J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. 38 (1952), 720–726.
-/

public section

noncomputable section

universe u

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology MvPolynomial DirectSum

private lemma directSum_of_cast {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    {m n : ℕ} (h : m = n) (x : A m) : DirectSum.of A n (h ▸ x) = DirectSum.of A m x := by
  cases h
  rfl

/-! ### Universal Adem--Wu variables and recurrence polynomials -/

/-- Polynomial generator in `MvPolynomial ℕ (ZMod 2)` representing $w_m$: `1` at $m = 0$ and
`MvPolynomial.X n` at $m = n + 1$. -/
@[expose] def ademWuVar : ℕ → MvPolynomial ℕ (ZMod 2)
  | 0 => 1
  | n + 1 => MvPolynomial.X n

/-- At degree `0`, `ademWuVar 0 = 1`. -/
@[simp, grind =] theorem ademWuVar_zero : ademWuVar 0 = 1 := rfl

/-- At degree `n + 1`, `ademWuVar (n + 1) = MvPolynomial.X n`. -/
@[simp, grind =] theorem ademWuVar_succ (n : ℕ) : ademWuVar (n + 1) = MvPolynomial.X n := rfl

/-- Evaluating `TauCeti.SymmetricFunction.esymmAlgHom (ZMod 2)` at `ademWuVar m` yields
`DirectSum.of _ m (TauCeti.stableEsymm (ZMod 2) m)` for every `m : ℕ`. -/
@[simp, grind =] theorem esymmAlgHom_ademWuVar (m : ℕ) :
    TauCeti.SymmetricFunction.esymmAlgHom (ZMod 2) (ademWuVar m) =
      DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) m
        (TauCeti.stableEsymm (ZMod 2) m) := by
  cases m with
  | zero =>
    rw [ademWuVar_zero, map_one, TauCeti.stableEsymm_zero,
      TauCeti.SymmetricFunction.of_stableSymmetricOne]
  | succ n =>
    rw [ademWuVar_succ, TauCeti.SymmetricFunction.esymmAlgHom_X]

/-- Universal Adem--Wu recurrence polynomial $P_{j,k} \in \mathbb{F}_2[w_1, w_2, \dots]$,
defined by strong recursion on $k$. -/
def ademWuPoly (j k : ℕ) : MvPolynomial ℕ (ZMod 2) :=
  if _hk : k = 0 then ademWuVar j
  else
    (∑ t ∈ (Finset.range (k / 2 + 1)).attach,
      ademCoeff k j t.1 • ∑ s ∈ (Finset.range (t.1 + 1)).attach,
        ademWuPoly t.1 s.1 * ademWuVar (k + j - t.1 - s.1)) +
    ∑ i ∈ (Finset.range k).attach, ademWuPoly j i.1 * ademWuVar (k - i.1)
termination_by k
decreasing_by
  · have ht : t.1 < k / 2 + 1 := Finset.mem_range.mp t.2
    have hs : s.1 < t.1 + 1 := Finset.mem_range.mp s.2
    omega
  · have hi : i.1 < k := Finset.mem_range.mp i.2
    omega

/-- Base case `k = 0`: `ademWuPoly j 0 = ademWuVar j`. -/
@[simp, grind =] theorem ademWuPoly_zero (j : ℕ) : ademWuPoly j 0 = ademWuVar j := by
  rw [ademWuPoly, dite_eq_left rfl]

/-- Recurrence unfolding of `ademWuPoly j k` for `1 ≤ k`. -/
theorem ademWuPoly_of_pos (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ademWuPoly j k =
      (∑ t ∈ Finset.range (k / 2 + 1),
        ademCoeff k j t • ∑ s ∈ Finset.range (t + 1),
          ademWuPoly t s * ademWuVar (k + j - t - s)) +
      ∑ i ∈ Finset.range k, ademWuPoly j i * ademWuVar (k - i) := by
  rw [ademWuPoly, dite_eq_right (by omega : ¬ k = 0)]
  congr 1
  · rw [Finset.sum_attach (Finset.range (k / 2 + 1))
      (fun t ↦ ademCoeff k j t • ∑ s ∈ (Finset.range (t + 1)).attach,
        ademWuPoly t s.1 * ademWuVar (k + j - t - s.1))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_attach (Finset.range (t + 1))
      (fun s ↦ ademWuPoly t s * ademWuVar (k + j - t - s))]
  · exact Finset.sum_attach (Finset.range k) (fun i ↦ ademWuPoly j i * ademWuVar (k - i))

/-- Successor recurrence unfolding `ademWuPoly j (k + 1)`. -/
theorem ademWuPoly_succ (j k : ℕ) :
    ademWuPoly j (k + 1) =
      (∑ t ∈ Finset.range ((k + 1) / 2 + 1),
        ademCoeff (k + 1) j t • ∑ s ∈ Finset.range (t + 1),
          ademWuPoly t s * ademWuVar (k + 1 + j - t - s)) +
      ∑ i ∈ Finset.range (k + 1), ademWuPoly j i * ademWuVar (k + 1 - i) :=
  ademWuPoly_of_pos j (Nat.succ_pos k)

/-! ### The Adem--Wu recurrence predicate and Thom-module verification -/

/-- Predicate asserting that a sequence `w : ∀ n : ℕ, A n` in a graded `ZMod 2`-algebra satisfies
`w 0 = 1` and the Adem--Wu recurrence for all `1 ≤ k ≤ j`. -/
def SatisfiesAdemWuRecurrence {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module (ZMod 2) (A n)] [DirectSum.GCommSemiring A] [SteenrodSquares A]
    (w : ∀ n : ℕ, A n) : Prop :=
  w 0 = GradedMonoid.GOne.one ∧
  ∀ (j k : ℕ), 1 ≤ j → 1 ≤ k → k ≤ j →
    ∑ i : Fin (k + 1),
      ((by omega : (j + i.1) + (k - i.1) = j + k) ▸
        GradedMonoid.GMul.mul (SteenrodSquares.sq i.1 j (w j)) (w (k - i.1))) =
    ∑ t : Fin (k / 2 + 1), ademCoeff k j t.1 •
      ∑ s : Fin (t.1 + 1),
        ((by omega : (t.1 + s.1) + (k + j - t.1 - s.1) = j + k) ▸
          GradedMonoid.GMul.mul (SteenrodSquares.sq s.1 t.1 (w t.1))
            (w (k + j - t.1 - s.1)))

/-- Definitional characterization of `SatisfiesAdemWuRecurrence`. -/
@[grind =] theorem satisfiesAdemWuRecurrence_iff {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module (ZMod 2) (A n)] [DirectSum.GCommSemiring A] [SteenrodSquares A]
    (w : ∀ n : ℕ, A n) :
    SatisfiesAdemWuRecurrence w ↔
      w 0 = GradedMonoid.GOne.one ∧
      ∀ (j k : ℕ), 1 ≤ j → 1 ≤ k → k ≤ j →
        ∑ i : Fin (k + 1),
          ((by omega : (j + i.1) + (k - i.1) = j + k) ▸
            GradedMonoid.GMul.mul (SteenrodSquares.sq i.1 j (w j)) (w (k - i.1))) =
        ∑ t : Fin (k / 2 + 1), ademCoeff k j t.1 •
          ∑ s : Fin (t.1 + 1),
            ((by omega : (t.1 + s.1) + (k + j - t.1 - s.1) = j + k) ▸
              GradedMonoid.GMul.mul (SteenrodSquares.sq s.1 t.1 (w t.1))
                (w (k + j - t.1 - s.1))) :=
  Iff.rfl

private lemma thomMul_of_stableEsymm_sq (a b c : ℕ) :
    (thomMul (symmSteenrodSq b (DirectSum.of _ a (TauCeti.stableEsymm (ZMod 2) a)))
      (thomSq c thomClass)).toSymm =
      DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) (a + b + c)
        (GradedMonoid.GMul.mul (A := fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n)
          (stableSymmetricSq b a (TauCeti.stableEsymm (ZMod 2) a))
          (TauCeti.stableEsymm (ZMod 2) c)) := by
  rw [thomSq_thomClass, toSymm_thomMul, toSymm_thomMul, toSymm_thomClass, mul_one,
    symmSteenrodSq_of, DirectSum.of_mul_of]

private lemma toSymm_sum_local {ι : Type*} (s : Finset ι) (f : ι → SymmetricThom) :
    (∑ i ∈ s, f i).toSymm = ∑ i ∈ s, (f i).toSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

section
open scoped _root_.AlgebraicTopology

/-- The elementary symmetric sequence `TauCeti.stableEsymm (ZMod 2)` satisfies
`SatisfiesAdemWuRecurrence`, proved from the Adem relations on `SymmetricThom`. -/
theorem satisfiesAdemWuRecurrence_stableEsymm :
    SatisfiesAdemWuRecurrence (A := fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n)
      (TauCeti.stableEsymm (ZMod 2)) := by
  refine ⟨?_, fun j k hj hk hkj ↦ ?_⟩
  · rw [TauCeti.stableEsymm_zero, TauCeti.gOne_one_stableSymmetricSubmodule]
  · have hadem := congrArg (fun T : Module.End (ZMod 2) SymmetricThom ↦ (T thomClass).toSymm)
      (satisfiesAdemRelations_thomSq.adem (a := k) (b := j) hk (by omega))
    rw [mul_apply_eq_comp, thomSq_thomClass j, thomSq_thomMul] at hadem
    have hlhs :
        (∑ i ∈ Finset.range (k + 1),
          thomMul (symmSteenrodSq i (DirectSum.of _ j (TauCeti.stableEsymm (ZMod 2) j)))
            (thomSq (k - i) thomClass)).toSymm =
        DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) (j + k)
          (∑ i : Fin (k + 1),
            ((by omega : (j + i.1) + (k - i.1) = j + k) ▸
              GradedMonoid.GMul.mul (A := fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n)
                (SteenrodSquares.sq (A := fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n)
                  i.1 j (TauCeti.stableEsymm (ZMod 2) j))
                (TauCeti.stableEsymm (ZMod 2) (k - i.1)))) := by
      rw [toSymm_sum_local, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [thomMul_of_stableEsymm_sq j i.1 (k - i.1),
        directSum_of_cast (by omega : j + i.1 + (k - i.1) = j + k)]
      rfl
    have hrhs :
        ((∑ t ∈ Finset.range (k / 2 + 1),
          ((ademCoeff k j t).val : Module.End (ZMod 2) SymmetricThom) *
            (thomSq (k + j - t) * thomSq t)) thomClass).toSymm =
        DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) (j + k)
          (∑ t : Fin (k / 2 + 1), ademCoeff k j t.1 •
            ∑ s : Fin (t.1 + 1),
              ((by omega : (t.1 + s.1) + (k + j - t.1 - s.1) = j + k) ▸
                GradedMonoid.GMul.mul (A := fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n)
                  (SteenrodSquares.sq (A := fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n)
                    s.1 t.1 (TauCeti.stableEsymm (ZMod 2) t.1))
                  (TauCeti.stableEsymm (ZMod 2) (k + j - t.1 - s.1)))) := by
      simp only [LinearMap.sum_apply, mul_apply_eq_comp]
      rw [toSymm_sum_local, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have htk : t.1 ≤ k / 2 := Nat.lt_succ_iff.mp t.2
      have hcast : ((ademCoeff k j t.1).val : Module.End (ZMod 2) SymmetricThom) =
          algebraMap (ZMod 2) _ (ademCoeff k j t.1) := by
        rw [← map_natCast (algebraMap (ZMod 2) _), ZMod.natCast_zmod_val]
      rw [hcast, Module.algebraMap_end_apply, toSymm_smul, DirectSum.of_smul (ZMod 2)]
      congr 1
      rw [thomSq_thomClass t.1, thomSq_thomMul, toSymm_sum_local, map_sum]
      have hsplit : k + j - t.1 + 1 = (t.1 + 1) + ((k + j - t.1) - t.1) := by omega
      rw [hsplit, Finset.sum_range_add, add_comm,
        Finset.sum_eq_zero fun s _ ↦ by
          rw [symmSteenrodSq_of_gt _ (by omega), map_zero, LinearMap.zero_apply, toSymm_zero],
        zero_add, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hst : s.1 ≤ t.1 := Nat.lt_succ_iff.mp s.2
      rw [thomMul_of_stableEsymm_sq t.1 s.1 (k + j - t.1 - s.1),
        directSum_of_cast (by omega : t.1 + s.1 + (k + j - t.1 - s.1) = j + k)]
      rfl
    rw [hlhs, hrhs] at hadem
    exact DirectSum.of_injective (j + k) hadem

end

/-! ### Evaluation of `ademWuPoly` in any Steenrod algebra satisfying the recurrence -/

private lemma of_smul_zmod2 {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module (ZMod 2) (A n)] (c : ZMod 2) (n : ℕ) (x : A n) :
    c • DirectSum.of A n x = DirectSum.of A n (c • x) :=
  (DirectSum.of_smul (ZMod 2) n c x).symm

private lemma directSum_add_self_zmod2 {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module (ZMod 2) (A n)] (x : ⨁ n : ℕ, A n) :
    x + x = 0 := by
  have h : (1 : ZMod 2) • x + (1 : ZMod 2) • x = (0 : ZMod 2) • x := by
    rw [← add_smul]
    congr 1
  simpa only [one_smul, zero_smul] using h

private lemma eval_ademWuVar {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module (ZMod 2) (A n)] [DirectSum.GCommSemiring A] [DirectSum.GAlgebra (ZMod 2) A]
    {w : ∀ n : ℕ, A n} (hw0 : w 0 = GradedMonoid.GOne.one) (m : ℕ) :
    MvPolynomial.aeval (fun n : ℕ ↦ DirectSum.of A (n + 1) (w (n + 1))) (ademWuVar m) =
      DirectSum.of A m (w m) := by
  cases m with
  | zero =>
    rw [ademWuVar_zero, map_one, hw0, DirectSum.one_def]
  | succ n =>
    rw [ademWuVar_succ, MvPolynomial.aeval_X]

/-- In any Steenrod algebra satisfying `SatisfiesAdemWuRecurrence w`, evaluating `ademWuPoly j k`
at `n ↦ DirectSum.of A (n + 1) (w (n + 1))` produces `DirectSum.of A (j + k) (Sq^k_j(w_j))`
for all `k ≤ j`. -/
theorem aeval_ademWuPoly {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module (ZMod 2) (A n)] [DirectSum.GCommSemiring A] [DirectSum.GAlgebra (ZMod 2) A]
    [SteenrodSquares A] [IsSteenrodAlgebra A] {w : ∀ n : ℕ, A n}
    (hrec : SatisfiesAdemWuRecurrence w) {j k : ℕ} (hkj : k ≤ j) :
    MvPolynomial.aeval (fun n : ℕ ↦ DirectSum.of A (n + 1) (w (n + 1))) (ademWuPoly j k) =
      DirectSum.of A (j + k) (SteenrodSquares.sq k j (w j)) := by
  induction k using Nat.strongRecOn generalizing j with
  | ind k ih =>
    rcases k with _ | m
    · rw [ademWuPoly_zero, eval_ademWuVar hrec.1 j, IsSteenrodAlgebra.sq_zero]
      rfl
    · have hj : 1 ≤ j := by omega
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let evalW : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] (⨁ n : ℕ, A n) :=
        MvPolynomial.aeval (fun n : ℕ ↦ DirectSum.of A (n + 1) (w (n + 1)))
      change evalW (ademWuPoly j (m + 1)) = _
      rw [ademWuPoly_succ, map_add, map_sum, map_sum]
      have hfirst :
          ∑ t ∈ Finset.range ((m + 1) / 2 + 1),
            evalW (ademCoeff (m + 1) j t • ∑ s ∈ Finset.range (t + 1),
              ademWuPoly t s * ademWuVar (m + 1 + j - t - s)) =
          DirectSum.of A (j + (m + 1))
            (∑ t : Fin ((m + 1) / 2 + 1), ademCoeff (m + 1) j t.1 •
              ∑ s : Fin (t.1 + 1),
                ((by omega : (t.1 + s.1) + (m + 1 + j - t.1 - s.1) = j + (m + 1)) ▸
                  GradedMonoid.GMul.mul (SteenrodSquares.sq s.1 t.1 (w t.1))
                    (w (m + 1 + j - t.1 - s.1)))) := by
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have htm : t.1 ≤ (m + 1) / 2 := Nat.lt_succ_iff.mp t.2
        rw [map_smul, map_sum, ← of_smul_zmod2]
        congr 1
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hst : s.1 ≤ t.1 := Nat.lt_succ_iff.mp s.2
        have hsk : s.1 < m + 1 := by omega
        rw [map_mul, ih s.1 hsk hst, eval_ademWuVar hrec.1, DirectSum.of_mul_of,
          directSum_of_cast (by omega : t.1 + s.1 + (m + 1 + j - t.1 - s.1) = j + (m + 1))]
      have hsecond :
          ∑ i ∈ Finset.range (m + 1), evalW (ademWuPoly j i * ademWuVar (m + 1 - i)) =
          ∑ i ∈ Finset.range (m + 1),
            DirectSum.of A ((j + i) + (m + 1 - i))
              (GradedMonoid.GMul.mul (SteenrodSquares.sq i j (w j)) (w (m + 1 - i))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m + 1 := Finset.mem_range.mp hi
        rw [map_mul, ih i him (by omega), eval_ademWuVar hrec.1, DirectSum.of_mul_of]
      have hrec_eq :
          DirectSum.of A (j + (m + 1))
            (∑ t : Fin ((m + 1) / 2 + 1), ademCoeff (m + 1) j t.1 •
              ∑ s : Fin (t.1 + 1),
                ((by omega : (t.1 + s.1) + (m + 1 + j - t.1 - s.1) = j + (m + 1)) ▸
                  GradedMonoid.GMul.mul (SteenrodSquares.sq s.1 t.1 (w t.1))
                    (w (m + 1 + j - t.1 - s.1)))) =
          (∑ i ∈ Finset.range (m + 1),
            DirectSum.of A ((j + i) + (m + 1 - i))
              (GradedMonoid.GMul.mul (SteenrodSquares.sq i j (w j)) (w (m + 1 - i)))) +
          DirectSum.of A (j + (m + 1)) (SteenrodSquares.sq (m + 1) j (w j)) := by
        rw [← hrec.2 j (m + 1) hj hm1 hkj, map_sum]
        have hcast :
            ∑ i : Fin (m + 1 + 1),
              DirectSum.of A (j + (m + 1))
                ((by omega : (j + i.1) + (m + 1 - i.1) = j + (m + 1)) ▸
                  GradedMonoid.GMul.mul (SteenrodSquares.sq i.1 j (w j))
                    (w (m + 1 - i.1))) =
            ∑ i : Fin (m + 1 + 1),
              DirectSum.of A ((j + i.1) + (m + 1 - i.1))
                (GradedMonoid.GMul.mul (SteenrodSquares.sq i.1 j (w j))
                  (w (m + 1 - i.1))) :=
          Finset.sum_congr rfl fun i _ ↦
            directSum_of_cast (by omega : (j + i.1) + (m + 1 - i.1) = j + (m + 1)) _
        have hlast :
            DirectSum.of A ((j + (m + 1)) + (m + 1 - (m + 1)))
              (GradedMonoid.GMul.mul (SteenrodSquares.sq (m + 1) j (w j))
                (w (m + 1 - (m + 1)))) =
            DirectSum.of A (j + (m + 1)) (SteenrodSquares.sq (m + 1) j (w j)) := by
          rw [← DirectSum.of_mul_of, Nat.sub_self, hrec.1, ← DirectSum.one_def, mul_one]
        rw [hcast, ← hlast, ← Finset.sum_range_succ
          (fun i ↦ DirectSum.of A ((j + i) + (m + 1 - i))
            (GradedMonoid.GMul.mul (SteenrodSquares.sq i j (w j)) (w (m + 1 - i))))
          (m + 1), ← Fin.sum_univ_eq_sum_range]
      rw [hfirst, hsecond, hrec_eq, add_assoc, add_comm (DirectSum.of A (j + (m + 1)) _),
        ← add_assoc, directSum_add_self_zmod2, zero_add]

/-! ### Universal polynomial identity and Wu's formula from Adem recurrence -/

private lemma aeval_eq_esymmAlgHom :
    MvPolynomial.aeval (fun n : ℕ ↦
        DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) m) (n + 1)
          (TauCeti.stableEsymm (ZMod 2) (n + 1))) =
      TauCeti.SymmetricFunction.esymmAlgHom (ZMod 2) :=
  MvPolynomial.algHom_ext fun n ↦ by
    rw [MvPolynomial.aeval_X, TauCeti.SymmetricFunction.esymmAlgHom_X]

section
open scoped _root_.AlgebraicTopology

/-- Universal polynomial identity in `MvPolynomial ℕ (ZMod 2)`: for all `1 ≤ j` and `k ≤ j`,
`ademWuPoly j k` equals Wu's binomial linear combination of quadratic products
`ademWuVar (k - t) * ademWuVar (j + t)`. -/
theorem ademWuPoly_eq_sum_wuBinom {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    ademWuPoly j k =
      ∑ t ∈ Finset.range (k + 1), wuBinom j k t • (ademWuVar (k - t) * ademWuVar (j + t)) := by
  refine TauCeti.SymmetricFunction.esymmAlgHom_injective (ZMod 2) ?_
  have h1 := aeval_ademWuPoly satisfiesAdemWuRecurrence_stableEsymm hkj
  rw [aeval_eq_esymmAlgHom] at h1
  dsimp [SteenrodSquares.sq, instSteenrodSquaresStableSymmetric] at h1
  rw [h1, ← symmSteenrodSq_of, symmSteenrodSq_stableEsymm hj hkj, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, map_mul, esymmAlgHom_ademWuVar, esymmAlgHom_ademWuVar]

end

/-- **Main theorem**: any sequence `w : ∀ n : ℕ, A n` in a Steenrod algebra satisfying the
Adem--Wu recurrence `SatisfiesAdemWuRecurrence w` satisfies Wu's unreduced Stiefel--Whitney
formula `IsWuStiefelWhitney w`. -/
theorem isWuStiefelWhitney_of_satisfiesAdemWuRecurrence {A : ℕ → Type u}
    [∀ n, AddCommMonoid (A n)] [∀ n, Module (ZMod 2) (A n)]
    [DirectSum.GCommSemiring A] [DirectSum.GAlgebra (ZMod 2) A]
    [SteenrodSquares A] [IsSteenrodAlgebra A] {w : ∀ n : ℕ, A n}
    (hrec : SatisfiesAdemWuRecurrence w) : IsWuStiefelWhitney w where
  w_zero := hrec.1
  sq_w_eq_sum_wuSummand {j k} hj hkj := by
    refine DirectSum.of_injective (j + k) ?_
    rw [← aeval_ademWuPoly hrec hkj, ademWuPoly_eq_sum_wuBinom hj hkj, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [map_smul, map_mul, eval_ademWuVar hrec.1, eval_ademWuVar hrec.1, DirectSum.of_mul_of,
      wuSummand_of_le w j k t htk, ← of_smul_zmod2,
      directSum_of_cast (by omega : (k - t) + (j + t) = j + k)]

/-! ### Concrete low-degree checks and non-degenerate witnesses -/

/-- Explicit degree-`(1, 1)` evaluation: `ademWuPoly 1 1 = X 0 ^ 2`. -/
theorem ademWuPoly_one_one : ademWuPoly 1 1 = MvPolynomial.X 0 ^ 2 := by
  rw [ademWuPoly_of_pos 1 le_rfl]
  simp [ademCoeff_one_one_zero, pow_two]

/-- Explicit degree-`(2, 1)` evaluation: `ademWuPoly 2 1 = X 0 * X 1 + X 2`. -/
theorem ademWuPoly_two_one :
    ademWuPoly 2 1 = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 := by
  rw [ademWuPoly_of_pos 2 le_rfl]
  simp [ademCoeff_one_two_zero]
  ring

/-- Non-degenerate witness: `TauCeti.stableEsymm (ZMod 2)` satisfies
`SatisfiesAdemWuRecurrence` in a nontrivial Steenrod algebra with `w 1 ≠ 0`. -/
theorem exists_satisfiesAdemWuRecurrence :
    Nontrivial (TauCeti.stableSymmetricSubmodule (ZMod 2) 1) ∧
      ∃ w : ∀ n : ℕ, TauCeti.stableSymmetricSubmodule (ZMod 2) n,
        SatisfiesAdemWuRecurrence w ∧ w 1 ≠ 0 := by
  have hw1 : TauCeti.stableEsymm (ZMod 2) 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) 1) h
    rw [map_zero, ← TauCeti.SymmetricFunction.esymmAlgHom_X (ZMod 2) 0] at h1
    have hx := TauCeti.SymmetricFunction.esymmAlgHom_injective (ZMod 2)
      (h1.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero 0 hx
  exact ⟨⟨⟨TauCeti.stableEsymm (ZMod 2) 1, 0, hw1⟩⟩,
    TauCeti.stableEsymm (ZMod 2), satisfiesAdemWuRecurrence_stableEsymm, hw1⟩

/-- Sharpness witness: `Polynomial.degreeSixSWSeq` (`1 + X^6`) satisfies `w 0 = 1` yet fails
`SatisfiesAdemWuRecurrence`. -/
theorem not_satisfiesAdemWuRecurrence_degreeSixSWSeq :
    ¬ SatisfiesAdemWuRecurrence Polynomial.degreeSixSWSeq :=
  fun h ↦ Polynomial.not_isWuStiefelWhitney_degreeSixSWSeq
    (isWuStiefelWhitney_of_satisfiesAdemWuRecurrence h)

end PaperLib.AlgebraicTopology

end
