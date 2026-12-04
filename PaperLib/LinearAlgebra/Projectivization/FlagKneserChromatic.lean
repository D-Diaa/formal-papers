module

public import PaperLib.LinearAlgebra.Projectivization.FlagKneser
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Bose–Burton Point-Avoidance Bounds and Flag Kneser Chromatic Upper Bound

This module proves the Bose–Burton blocking-set / point-avoidance theorem (1966) together with its
quantitative subspace-counting refinement over finite division rings, and establishes the exact
D'haeseleer–Metsch–Werner upper bound $\binom{n+2}{1}_q - q$ on the chromatic number of the
central subspace flag Kneser graph `SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)` when
$\dim_F V = 2n + 1$:

1. **Rank-one Gaussian binomial addition and step inequalities**: additive decomposition
   $\binom{m+k}{1}_q = q^m \binom{k}{1}_q + \binom{m}{1}_q$, two-dimensional evaluation
   $\binom{2}{1}_q = q + 1$, and multiplicative step upper bound
   $\binom{k+1}{1}_q \le (q + 1) \binom{k}{1}_q$ for $1 \le k$.
2. **Quantitative Bose–Burton point-avoidance and blocking-set bounds (`namespace Submodule`)**:
   inductive quotient lower bound `Submodule.pow_add_one_mul_natCard_disjoint_ge` showing that for
   $1 \le k \le \dim_F V$ and any set $\mathcal{P}$ of $1$-dimensional subspaces with
   $\mathrm{Nat.card}\,\mathcal{P} < \binom{\dim_F V - k + 1}{1}_q$,
   \[
     \Bigl(\binom{\dim_F V - k + 1}{1}_q - \mathrm{Nat.card}\,\mathcal{P}\Bigr)
       q^{(\dim_F V - k + 1)(k - 1)}
     \le (q + 1)^{k - 1} \,
       \mathrm{Nat.card}\,\{A \le V \mid \dim_F A = k \wedge \forall P \in \mathcal{P},\;
         P \not\le A\},
   \]
   from which the Bose–Burton point-avoidance existence theorem
   `Submodule.exists_finrank_eq_and_disjoint_of_natCard_lt_qBinom` and its contrapositive
   blocking-set cardinality bound `Submodule.qBinom_le_natCard_of_forall_finrank_eq_exists_le`
   follow immediately.
3. **Chromatic upper bound for $(n-1, n)$-flag Kneser graphs (`namespace SimpleGraph`)**:
   point–line coclique theorem `SimpleGraph.isIndepSet_subspaceFlagKneserGraph_point_or_line` and
   Hall-marriage $q$-regular incidence coloring proving
   `SimpleGraph.colorable_subspaceFlagKneserGraph` and
   `SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_le`:
   \[
     \chi\bigl(\mathrm{subspaceFlagKneserGraph}\,F\,V\,n\,(n + 1)\bigr)
     \le \binom{n + 2}{1}_q - q
   \]
   for every finite division ring $F$ ($q = \mathrm{Nat.card}\,F$), $(2n+1)$-dimensional space $V$,
   and $n \in \mathbb{N}$.
4. **Concrete non-vacuity and sharpness witnesses**: explicit two-sided chromatic bounds on
   $\mathbb{F}_2^5$ ($n = 2$: $2 \le \chi \le 13$) and $\mathbb{F}_2^3$ ($n = 1$:
   $2 \le \chi \le 5$), together with an active quantitative point-avoidance witness and a sharp
   threshold counterexample at $|S| = \binom{2}{1}_2 = 3$ in $\mathbb{F}_2^3$.

## Main declarations

- **Rank-one `qBinom` lemmas**: `qBinom_one_right_add`, `qBinom_two_one`,
  `qBinom_one_right_succ_le_add_one_mul`.
- **Bose–Burton & quantitative point-avoidance (`Submodule`)**:
  `Submodule.pow_add_one_mul_natCard_disjoint_ge`,
  `Submodule.exists_finrank_eq_and_disjoint_of_natCard_lt_qBinom`,
  `Submodule.qBinom_le_natCard_of_forall_finrank_eq_exists_le`.
- **Flag Kneser cocliques & chromatic upper bound (`SimpleGraph`)**:
  `SimpleGraph.isIndepSet_subspaceFlagKneserGraph_point_or_line`,
  `SimpleGraph.colorable_subspaceFlagKneserGraph`,
  `SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_le`.
- **Concrete witnesses over $\mathbb{F}_2$**:
  `Submodule.exists_disjoint_and_quantitative_bound_fin_three_zmod_two`,
  `Submodule.exists_natCard_eq_qBinom_and_not_exists_disjoint_fin_three_zmod_two`,
  `SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_fin_three_zmod_two_bounds`,
  `SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_fin_five_zmod_two_bounds`.

## References

- R. C. Bose and R. C. Burton, *A characterization of flat spaces in a finite geometry and the
  uniqueness of the Hamming and the MacDonald codes*, J. Combinatorial Theory **1** (1966), 96–104.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of some flag graphs*,
  Electron. J. Combin. **30** (2023), no. 4, Paper No. 4.13.
- P. Heering, *Erdős–Ko–Rado theorem for central flags*, arXiv:2603.09769 (2026).
-/

@[expose] public section

/-! ### 1. Rank-One Gaussian Binomial Addition and Step Bounds -/

section QBinomOneRightAdd

variable {R : Type*} [Semiring R]

/-- Additive decomposition for rank-one Gaussian $q$-binomial coefficients over any semiring $R$:
$\binom{m + k}{1}_q = q^m \binom{k}{1}_q + \binom{m}{1}_q$. -/
theorem qBinom_one_right_add (q : R) (m k : ℕ) :
    qBinom q (m + k) 1 = q ^ m * qBinom q k 1 + qBinom q m 1 := by
  induction k with
  | zero =>
    rw [Nat.add_zero, qBinom_one_right q 0, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
  | succ k ih =>
    rw [← add_assoc, qBinom_one_right_succ, ih, qBinom_one_right_succ, pow_add, mul_add, add_assoc]

/-- Over any semiring $R$, the rank-one Gaussian $q$-binomial coefficient at $n = 2$ evaluates to
$\binom{2}{1}_q = q + 1$. -/
theorem qBinom_two_one (q : R) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right_succ' q 1, qBinom_self, mul_one]

end QBinomOneRightAdd

section QBinomOneRightStepBound

/-- Multiplicative step upper bound for natural-number rank-one Gaussian $q$-binomial coefficients:
whenever $1 \le k$, $\binom{k + 1}{1}_q \le (q + 1) \binom{k}{1}_q$. -/
theorem qBinom_one_right_succ_le_add_one_mul (q : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    qBinom q (k + 1) 1 ≤ (q + 1) * qBinom q k 1 := by
  have hpos : 1 ≤ qBinom q k 1 := qBinom_one_right_pos hk
  rw [qBinom_one_right_succ', add_mul, one_mul]
  exact Nat.add_le_add_left hpos (q * qBinom q k 1)

end QBinomOneRightStepBound

/-! ### 2. Bose–Burton Blocking Set Theorem and Quantitative Point-Avoidance Bound -/

namespace Submodule

section BoseBurtonHelpers

private lemma map_mkQ_sup_self {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (Q P : Submodule R M) : (Q ⊔ P).map Q.mkQ = P.map Q.mkQ := by
  refine le_antisymm ?_ (map_mono le_sup_right)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, huQ, w, hwP, rfl⟩ := mem_sup.mp hx
  have hu0 : Q.mkQ u = 0 := (Quotient.mk_eq_zero Q).mpr huQ
  rw [map_add, hu0, zero_add]
  exact mem_map_of_mem hwP

end BoseBurtonHelpers

section BoseBurtonFiniteDimHelpers

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma notMem_iff_forall_not_le_of_finrank_one {A : Submodule F V}
    {S : Set (Submodule F V)} (hA : Module.finrank F A = 1)
    (hS : ∀ P ∈ S, Module.finrank F P = 1) :
    A ∉ S ↔ ∀ P ∈ S, ¬ P ≤ A := by
  refine ⟨fun hnot P hP hPA ↦ hnot ?_, fun hall hAS ↦ hall A hAS le_rfl⟩
  exact (eq_of_le_of_finrank_eq hPA ((hS P hP).trans hA.symm)).symm ▸ hP

private lemma finrank_map_mkQ_eq_one_of_notMem {Q P : Submodule F V}
    (hQ : Module.finrank F Q = 1) (hP : Module.finrank F P = 1) (hQP : P ≠ Q) :
    Module.finrank F ↥(P.map Q.mkQ) = 1 := by
  have hnotle : ¬ P ≤ Q := fun hle ↦ hQP (eq_of_le_of_finrank_eq hle (hP.trans hQ.symm))
  rw [← map_mkQ_sup_self Q P, finrank_map_mkQ_eq le_sup_left,
    finrank_sup_of_finrank_eq_one hP hnotle, hQ, Nat.add_sub_cancel]

private def quotAvoidEquiv (Q : Submodule F V) (hQ : Module.finrank F Q = 1)
    (S : Set (Submodule F V)) (k : ℕ) :
    {A : Submodule F V // Q ≤ A ∧ Module.finrank F A = k + 1 ∧ ∀ P ∈ S, ¬ P ≤ A} ≃
      {W : Submodule F (V ⧸ Q) //
        Module.finrank F W = k ∧ ∀ P' ∈ (fun P : Submodule F V ↦ P.map Q.mkQ) '' S, ¬ P' ≤ W} where
  toFun A :=
    ⟨A.1.map Q.mkQ,
      by rw [finrank_map_mkQ_eq A.2.1, A.2.2.1, hQ, Nat.add_sub_cancel],
      by
        rintro _ ⟨P, hP, rfl⟩ hle
        rw [map_le_iff_le_comap, comap_map_mkQ, sup_eq_right.mpr A.2.1] at hle
        exact A.2.2.2 P hP hle⟩
  invFun W :=
    ⟨W.1.comap Q.mkQ, le_comap_mkQ Q W.1,
      by
        have h1 := finrank_map_mkQ_eq (le_comap_mkQ Q W.1)
        rw [map_comap_eq_self ((range_mkQ Q).symm ▸ le_top), W.2.1, hQ] at h1
        have h2 := finrank_mono (le_comap_mkQ Q W.1)
        omega,
      fun P hP hle ↦ W.2.2 (P.map Q.mkQ) ⟨P, hP, rfl⟩ (map_le_iff_le_comap.mpr hle)⟩
  left_inv A := Subtype.ext <| by simpa [comap_map_mkQ Q] using sup_eq_right.mpr A.2.1
  right_inv W := Subtype.ext <| map_comap_eq_self ((range_mkQ Q).symm ▸ le_top)

end BoseBurtonFiniteDimHelpers

section BoseBurton

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma natCard_finrank_one_and_notMem {S : Set (Submodule F V)}
    (hS : ∀ P ∈ S, Module.finrank F P = 1) :
    Nat.card {A : Submodule F V // Module.finrank F A = 1 ∧ A ∉ S} + Nat.card S =
      qBinom (Nat.card F) (Module.finrank F V) 1 := by
  have : Finite V := Module.finite_of_finite F
  classical
  let Pts := {A : Submodule F V // Module.finrank F A = 1}
  have hsum : Nat.card {x : Pts // x.1 ∉ S} + Nat.card {x : Pts // x.1 ∈ S} = Nat.card Pts := by
    rw [add_comm, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : Pts ↦ x.1 ∈ S))
  have hPts : Nat.card Pts = qBinom (Nat.card F) (Module.finrank F V) 1 := natCard_finrank_eq 1
  have hin : Nat.card {x : Pts // x.1 ∈ S} = Nat.card S :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun p ↦ ⟨⟨p.1, hS p.1 p.2⟩, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hout : Nat.card {x : Pts // x.1 ∉ S} =
      Nat.card {A : Submodule F V // Module.finrank F A = 1 ∧ A ∉ S} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [hout, hin, hPts] at hsum

private lemma natCard_finrank_one_disjoint_eq {S : Set (Submodule F V)}
    (hS : ∀ P ∈ S, Module.finrank F P = 1) :
    Nat.card {A : Submodule F V // Module.finrank F A = 1 ∧ ∀ P ∈ S, ¬ P ≤ A} =
      qBinom (Nat.card F) (Module.finrank F V) 1 - Nat.card S := by
  have hsum := natCard_finrank_one_and_notMem hS
  have hcongr : Nat.card {A : Submodule F V // Module.finrank F A = 1 ∧ ∀ P ∈ S, ¬ P ≤ A} =
      Nat.card {A : Submodule F V // Module.finrank F A = 1 ∧ A ∉ S} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, x.2.1, (notMem_iff_forall_not_le_of_finrank_one x.2.1 hS).mpr x.2.2⟩
        invFun := fun y ↦ ⟨y.1, y.2.1, (notMem_iff_forall_not_le_of_finrank_one y.2.1 hS).mp y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcongr]
  omega

/-- **Quantitative Bose–Burton Point-Avoidance Bound**: over a finite division ring $F$ of
cardinality $q = \mathrm{Nat.card}\,F$, for $1 \le k \le \dim_F V$ and any set $S$ of
$1$-dimensional subspaces of $V$ with
$\mathrm{Nat.card}\,S < \binom{\dim_F V - k + 1}{1}_q$, the number of $k$-dimensional subspaces
$A \le V$ containing no element of $S$ satisfies
$\bigl(\binom{\dim_F V - k + 1}{1}_q - \mathrm{Nat.card}\,S\bigr)
q^{(\dim_F V - k + 1)(k - 1)} \le (q + 1)^{k - 1} \,
\mathrm{Nat.card}\,\{A \le V \mid \dim_F A = k \wedge \forall P \in S,\; P \not\le A\}$. -/
theorem pow_add_one_mul_natCard_disjoint_ge {k : ℕ} {S : Set (Submodule F V)}
    (hk : 1 ≤ k) (hkV : k ≤ Module.finrank F V) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    (hcard : Nat.card S < qBinom (Nat.card F) (Module.finrank F V - k + 1) 1) :
    (qBinom (Nat.card F) (Module.finrank F V - k + 1) 1 - Nat.card S) *
      (Nat.card F) ^ ((Module.finrank F V - k + 1) * (k - 1)) ≤
      (Nat.card F + 1) ^ (k - 1) *
        Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A} := by
  induction k generalizing V with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_add, Nat.sub_self, mul_zero, pow_zero, mul_one, one_mul]
      rw [natCard_finrank_one_disjoint_eq hS,
        Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank F V)]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have : Finite V := Module.finite_of_finite F
      classical
      set q := Nat.card F
      set m := Module.finrank F V - (k + 1) + 1
      let PtsOut := {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ∉ S}
      let Good := {A : Submodule F V // Module.finrank F A = k + 1 ∧ ∀ P ∈ S, ¬ P ≤ A}
      let Pairs := {p : PtsOut × Good // p.1.1 ≤ p.2.1}
      cases nonempty_fintype PtsOut
      cases nonempty_fintype Good
      have hPairs_right : Nat.card Pairs = Nat.card Good * qBinom q (k + 1) 1 := by
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.1.2)), Nat.card_sigma]
        have hfib : ∀ A : Good,
            Nat.card {p : Pairs // p.1.2 = A} = qBinom q (k + 1) 1 := fun A ↦ by
          have hc := natCard_le_and_finrank_eq A.1 1
          rw [A.2.1] at hc
          rw [← hc]
          exact Nat.card_congr
            { toFun := fun ⟨⟨(Q, _), hQA⟩, hpA⟩ ↦
                ⟨Q.1, hQA.trans_eq (congr_arg Subtype.val hpA), Q.2.1⟩
              invFun := fun ⟨Q, hQA, hQ1⟩ ↦
                ⟨⟨(⟨Q, hQ1, fun hQS ↦ A.2.2 Q hQS hQA⟩, A), hQA⟩, rfl⟩
              left_inv := fun ⟨⟨(_, _), _⟩, hpA⟩ ↦
                Subtype.ext (Subtype.ext (Prod.ext rfl hpA.symm))
              right_inv := fun _ ↦ rfl }
        simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
      have hPairs_left :
          Nat.card PtsOut * ((qBinom q m 1 - Nat.card S) * q ^ (m * (k - 1))) ≤
            (q + 1) ^ (k - 1) * Nat.card Pairs := by
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.1.1)), Nat.card_sigma,
          Finset.mul_sum, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
          ← Finset.sum_const]
        refine Finset.sum_le_sum fun Q _ ↦ ?_
        let SQ : Set (Submodule F (V ⧸ Q.1)) := (fun P : Submodule F V ↦ P.map Q.1.mkQ) '' S
        have hfibQ : Nat.card {p : Pairs // p.1.1 = Q} =
            Nat.card {W : Submodule F (V ⧸ Q.1) //
              Module.finrank F W = k ∧ ∀ P' ∈ SQ, ¬ P' ≤ W} := by
          rw [← Nat.card_congr (quotAvoidEquiv Q.1 Q.2.1 S k)]
          exact Nat.card_congr
            { toFun := fun ⟨⟨⟨_, A⟩, hQA⟩, hpQ⟩ ↦ ⟨A.1, hpQ ▸ hQA, A.2.1, A.2.2⟩
              invFun := fun ⟨A, hQA, hAk, hAS⟩ ↦ ⟨⟨(Q, ⟨A, hAk, hAS⟩), hQA⟩, rfl⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext h.symm rfl))
              right_inv := fun _ ↦ rfl }
        have hdimQ : Module.finrank F (V ⧸ Q.1) = Module.finrank F V - 1 :=
          finrank_quot_eq_of_finrank_one Q.2.1
        have hmQ : Module.finrank F (V ⧸ Q.1) - k + 1 = m := by omega
        have hSQ_dim : ∀ P' ∈ SQ, Module.finrank F P' = 1 := by
          rintro _ ⟨P, hP, rfl⟩
          exact finrank_map_mkQ_eq_one_of_notMem Q.2.1 (hS P hP) (fun heq ↦ Q.2.2 (heq ▸ hP))
        have hSQ_card : Nat.card SQ ≤ Nat.card S := by
          let g : S → SQ := fun x ↦ ⟨x.1.map Q.1.mkQ, x.1, x.2, rfl⟩
          exact Nat.card_le_card_of_surjective g fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩
        have hih := ih (V := V ⧸ Q.1) hk1 (by omega) hSQ_dim
          (by rw [hmQ]; exact hSQ_card.trans_lt hcard)
        rw [hfibQ]
        rw [hmQ] at hih
        exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hSQ_card _)) hih
      have hPtsOut_ge : q ^ m * qBinom q k 1 ≤ Nat.card PtsOut := by
        have hsum := natCard_finrank_one_and_notMem hS
        have hV_eq : Module.finrank F V = m + k := by omega
        have hadd := qBinom_one_right_add q m k
        change Nat.card PtsOut + Nat.card S = qBinom q (Module.finrank F V) 1 at hsum
        rw [hV_eq, hadd] at hsum
        omega
      have hk_pos : 0 < qBinom q k 1 := qBinom_one_right_pos hk1
      have hstep : qBinom q k 1 * ((qBinom q m 1 - Nat.card S) * q ^ (m * k)) ≤
          qBinom q k 1 * ((q + 1) ^ k * Nat.card Good) := by
        calc qBinom q k 1 * ((qBinom q m 1 - Nat.card S) * q ^ (m * k))
            = (q ^ m * qBinom q k 1) * ((qBinom q m 1 - Nat.card S) * q ^ (m * (k - 1))) := by
              have hexp : m * k = m + m * (k - 1) := by
                conv_lhs => rw [(by omega : k = 1 + (k - 1)), mul_add, mul_one]
              rw [hexp, pow_add]
              ring
          _ ≤ Nat.card PtsOut * ((qBinom q m 1 - Nat.card S) * q ^ (m * (k - 1))) :=
              Nat.mul_le_mul_right _ hPtsOut_ge
          _ ≤ (q + 1) ^ (k - 1) * (Nat.card Good * qBinom q (k + 1) 1) := by
              rwa [← hPairs_right]
          _ = qBinom q (k + 1) 1 * ((q + 1) ^ (k - 1) * Nat.card Good) := by ring
          _ ≤ ((q + 1) * qBinom q k 1) * ((q + 1) ^ (k - 1) * Nat.card Good) :=
              Nat.mul_le_mul_right _ (qBinom_one_right_succ_le_add_one_mul q hk1)
          _ = qBinom q k 1 * ((q + 1) ^ k * Nat.card Good) := by
              have hpow : (q + 1) ^ k = (q + 1) * (q + 1) ^ (k - 1) := by
                conv_lhs => rw [(by omega : k = (k - 1) + 1), pow_succ']
              rw [hpow]
              ring
      exact Nat.le_of_mul_le_mul_left hstep hk_pos

/-- **Bose–Burton Blocking Set Theorem (1966)** (point-avoidance form): over a finite division
ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, for $1 \le k \le \dim_F V$ and any set $S$ of
$1$-dimensional subspaces of $V$ with
$\mathrm{Nat.card}\,S < \binom{\dim_F V - k + 1}{1}_q$, there exists a $k$-dimensional subspace
$A \le V$ containing no element of $S$. -/
theorem exists_finrank_eq_and_disjoint_of_natCard_lt_qBinom {k : ℕ} {S : Set (Submodule F V)}
    (hk : 1 ≤ k) (hkV : k ≤ Module.finrank F V) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    (hcard : Nat.card S < qBinom (Nat.card F) (Module.finrank F V - k + 1) 1) :
    ∃ A : Submodule F V, Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A := by
  have : Finite V := Module.finite_of_finite F
  have hq_pos : 0 < Nat.card F := Nat.zero_lt_of_lt Finite.one_lt_card
  have hbound := pow_add_one_mul_natCard_disjoint_ge hk hkV hS hcard
  have hrhs_pos : 0 < (qBinom (Nat.card F) (Module.finrank F V - k + 1) 1 - Nat.card S) *
      (Nat.card F) ^ ((Module.finrank F V - k + 1) * (k - 1)) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hcard) (Nat.pow_pos hq_pos)
  have hcard_pos : 0 < Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A} :=
    Nat.pos_of_mul_pos_left (hrhs_pos.trans_le hbound)
  cases nonempty_fintype {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A}
  rw [Nat.card_eq_fintype_card] at hcard_pos
  obtain ⟨⟨A, hA⟩⟩ := Fintype.card_pos_iff.mp hcard_pos
  exact ⟨A, hA⟩

/-- Contrapositive blocking-set cardinality form of the **Bose–Burton Theorem**: over a finite
division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, if $1 \le k \le \dim_F V$ and $S$ is
a set of $1$-dimensional subspaces of $V$ meeting every $k$-dimensional subspace $A \le V$, then
$\binom{\dim_F V - k + 1}{1}_q \le \mathrm{Nat.card}\,S$. -/
theorem qBinom_le_natCard_of_forall_finrank_eq_exists_le {k : ℕ} {S : Set (Submodule F V)}
    (hk : 1 ≤ k) (hkV : k ≤ Module.finrank F V) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    (hblock : ∀ A : Submodule F V, Module.finrank F A = k → ∃ P ∈ S, P ≤ A) :
    qBinom (Nat.card F) (Module.finrank F V - k + 1) 1 ≤ Nat.card S := by
  by_contra hlt
  obtain ⟨A, hAk, hAavoid⟩ := exists_finrank_eq_and_disjoint_of_natCard_lt_qBinom
    hk hkV hS (Nat.lt_of_not_ge hlt)
  obtain ⟨P, hP, hPA⟩ := hblock A hAk
  exact hAavoid P hP hPA

end BoseBurton

end Submodule

/-! ### 3. Point–Line Cocliques and Chromatic Upper Bound for Flag Kneser Graphs -/

namespace SimpleGraph

section DivisionRingHelpers

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private lemma not_disjoint_of_finrank_one_le {P U W : Submodule F V}
    (hP : Module.finrank F P = 1) (hPU : P ≤ U) (hPW : P ≤ W) : ¬ Disjoint U W := by
  intro hdisj
  have hbot : P = ⊥ := le_bot_iff.mp fun x hx ↦ hdisj.le_bot ⟨hPU hx, hPW hx⟩
  rw [hbot, finrank_bot] at hP
  exact Nat.zero_ne_one hP

private lemma sup_inf_eq_of_finrank_one {Q R L : Submodule F V}
    (hQ : Module.finrank F Q = 1) (hQL : ¬ Q ≤ L) (hRL : R ≤ L) :
    (Q ⊔ R) ⊓ L = R := by
  refine le_antisymm (fun x ⟨hxQR, hxL⟩ ↦ ?_) (le_inf le_sup_right hRL)
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.mp hxQR
  have hqL : q ∈ L := by simpa using L.sub_mem hxL (hRL hr)
  have hq0 : q = 0 := (Submodule.disjoint_of_finrank_eq_one_of_not_le hQ hQL).le_bot ⟨hqL, hq⟩
  simpa [hq0] using hr

end DivisionRingHelpers

section FiniteDimensionalHelpers

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Over any division ring $F$, in a $(2n+1)$-dimensional left $F$-vector space $V$, for nested
subspaces $P \le M \le V$ with $\dim_F P = 1$ and $\dim_F M = 2$, the family of $(n, n+1)$-flags
$\{f \mid P \le f.\mathrm{lower} \vee M \le f.\mathrm{upper}\}$ is an independent set (coclique)
in `subspaceFlagKneserGraph F V n (n + 1)`. -/
theorem isIndepSet_subspaceFlagKneserGraph_point_or_line {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) {P M : Submodule F V}
    (hP : Module.finrank F P = 1) (hM : Module.finrank F M = 2) (hPM : P ≤ M) :
    (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet
      {f : Submodule.SubspaceFlag F V n (n + 1) | P ≤ f.lower ∨ M ≤ f.upper} := by
  rw [isIndepSet_subspaceFlagKneserGraph_iff]
  rintro f₁ hf₁ f₂ hf₂ _ ⟨h12, h21⟩
  rcases hf₁ with hP1 | hM1 <;> rcases hf₂ with hP2 | hM2
  · exact not_disjoint_of_finrank_one_le hP hP1 (hP2.trans f₂.lower_le_upper) h12
  · exact not_disjoint_of_finrank_one_le hP hP1 (hPM.trans hM2) h12
  · exact not_disjoint_of_finrank_one_le hP hP2 (hPM.trans hM1) h21
  · have hinf := (Submodule.finrank_inf_eq_one_of_disjoint hV f₁.finrank_lower
      f₁.finrank_upper f₂.finrank_upper f₁.lower_le_upper h12).2
    have hle : 2 ≤ Module.finrank F ↥(f₁.upper ⊓ f₂.upper) :=
      hM ▸ Submodule.finrank_mono (le_inf hM1 hM2)
    omega

private lemma finrank_inf_eq_one_of_finrank_two {ℓ L : Submodule F V}
    (hℓ : Module.finrank F ℓ = 2) (hL : Module.finrank F L = 2)
    (hne : ℓ ≠ L) (hndisj : ¬ Disjoint ℓ L) :
    Module.finrank F ↥(ℓ ⊓ L) = 1 := by
  have hne0 : Module.finrank F ↥(ℓ ⊓ L) ≠ 0 := fun h0 ↦
    hndisj (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0))
  have hlt : ℓ ⊓ L < L := lt_of_le_of_ne inf_le_right fun heq ↦
    hne (Submodule.eq_of_le_of_finrank_eq (inf_eq_right.mp heq) (hL.trans hℓ.symm)).symm
  have hlt2 : Module.finrank F ↥(ℓ ⊓ L) < 2 := hL ▸ Submodule.finrank_lt_finrank_of_lt hlt
  omega

private lemma not_le_of_finrank_two_of_ne {ℓ L R P₀ : Submodule F V}
    (hℓ : Module.finrank F ℓ = 2) (hL : Module.finrank F L = 2) (hℓL : ℓ ≠ L)
    (hRL : R ≤ L) (hRℓ : R ≤ ℓ) (hR : Module.finrank F R = 1)
    (hP₀L : P₀ ≤ L) (hP₀ : Module.finrank F P₀ = 1) (hRP₀ : R ≠ P₀) :
    ¬ P₀ ≤ ℓ := by
  intro hP₀ℓ
  have hnotle : ¬ P₀ ≤ R := fun hle ↦
    hRP₀ (Submodule.eq_of_le_of_finrank_eq hle (hP₀.trans hR.symm)).symm
  have hsup_dim : Module.finrank F ↥(R ⊔ P₀) = 2 := by
    rw [Submodule.finrank_sup_of_finrank_eq_one hP₀ hnotle, hR]
  have hsup_eq_ℓ : R ⊔ P₀ = ℓ :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hRℓ hP₀ℓ) (hsup_dim.trans hℓ.symm)
  have hsup_eq_L : R ⊔ P₀ = L :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hRL hP₀L) (hsup_dim.trans hL.symm)
  exact hℓL (hsup_eq_ℓ.symm.trans hsup_eq_L)

end FiniteDimensionalHelpers

section FlagKneserChromaticBound

private lemma exists_equiv_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {r : α → β → Prop} {d : ℕ} (hd : 0 < d)
    (hleft : ∀ a : α, Nat.card {b : β // r a b} = d)
    (hright : ∀ b : β, Nat.card {a : α // r a b} = d) :
    ∃ φ : α ≃ β, ∀ a : α, r a (φ a) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  classical
  let t : α → Finset β := fun a ↦ Finset.univ.filter (fun b ↦ r a b)
  have ht_card : ∀ a : α, (t a).card = d := fun a ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hleft a]
  have hr_card : ∀ b : β, (Finset.univ.filter (fun a : α ↦ r a b)).card = d := fun b ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hright b]
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := fun s ↦ by
    let T := s.biUnion t
    have h1 : s.card * d = ∑ a ∈ s, (T.filter (fun b ↦ r a b)).card := by
      calc s.card * d = ∑ _a ∈ s, d := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ a ∈ s, (t a).card := Finset.sum_congr rfl fun a _ ↦ (ht_card a).symm
        _ = ∑ a ∈ s, (T.filter (fun b ↦ r a b)).card := by
            refine Finset.sum_congr rfl fun a ha ↦ congr_arg Finset.card (Finset.ext fun b ↦ ?_)
            simp only [t, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun hab ↦ ⟨⟨a, ha, hab⟩, hab⟩, fun ⟨_, hab⟩ ↦ hab⟩
    have h2 : ∑ a ∈ s, (T.filter (fun b ↦ r a b)).card =
        ∑ b ∈ T, (s.filter (fun a ↦ r a b)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have h3 : ∑ b ∈ T, (s.filter (fun a ↦ r a b)).card ≤ T.card * d := by
      calc ∑ b ∈ T, (s.filter (fun a ↦ r a b)).card
          ≤ ∑ _b ∈ T, d := Finset.sum_le_sum fun b _ ↦ by
            rw [← hr_card b]
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
        _ = T.card * d := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right (h1.trans_le (h2.trans_le h3)) hd
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hcard_eq : Fintype.card α = Fintype.card β := by
    have hdouble : Fintype.card α * d = Fintype.card β * d := by
      calc Fintype.card α * d
          = ∑ a : α, (t a).card := by
            simp_rw [ht_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = ∑ b : β, (Finset.univ.filter (fun a : α ↦ r a b)).card := by
            dsimp only [t]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = Fintype.card β * d := by
            simp_rw [hr_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.eq_of_mul_eq_mul_right hd hdouble
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩),
    fun a ↦ (Finset.mem_filter.mp (hf_mem a)).2⟩

section MainTheorem

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma natCard_le_and_finrank_one_and_ne {M R₀ : Submodule F V}
    (hM : Module.finrank F M = 2) (hR₀M : R₀ ≤ M) (hR₀ : Module.finrank F R₀ = 1) :
    Nat.card {R : Submodule F V // R ≤ M ∧ Module.finrank F R = 1 ∧ R ≠ R₀} = Nat.card F := by
  have : Finite V := Module.finite_of_finite F
  classical
  let All := {R : Submodule F V // R ≤ M ∧ Module.finrank F R = 1}
  have hAll : Nat.card All = Nat.card F + 1 := by
    rw [Submodule.natCard_le_and_finrank_eq M 1, hM, qBinom_two_one]
  have hsum : Nat.card {x : All // x.1 = R₀} + Nat.card {x : All // x.1 ≠ R₀} = Nat.card All := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : All ↦ x.1 = R₀))
  have heq_one : Nat.card {x : All // x.1 = R₀} = 1 := by
    have : Unique {x : All // x.1 = R₀} :=
      { default := ⟨⟨R₀, hR₀M, hR₀⟩, rfl⟩
        uniq := fun ⟨⟨_, _, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext h) }
    exact Nat.card_unique
  have hne_congr : Nat.card {x : All // x.1 ≠ R₀} =
      Nat.card {R : Submodule F V // R ≤ M ∧ Module.finrank F R = 1 ∧ R ≠ R₀} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1⟩, y.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq_one, hne_congr, hAll] at hsum
  omega

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, for any
$(2n+1)$-dimensional left $F$-vector space $V$ and any $n \in \mathbb{N}$, the subspace flag Kneser
graph `subspaceFlagKneserGraph F V n (n + 1)` is properly colorable with
$\binom{n + 2}{1}_q - q$ colors. -/
theorem colorable_subspaceFlagKneserGraph {n : ℕ} (hV : Module.finrank F V = 2 * n + 1) :
    (subspaceFlagKneserGraph F V n (n + 1)).Colorable
      (qBinom (Nat.card F) (n + 2) 1 - Nat.card F) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [zero_add, qBinom_two_one, Nat.add_sub_cancel_left]
    have hsub : ∀ x y : Submodule.SubspaceFlag F V 0 1, x = y := fun x y ↦
      Submodule.SubspaceFlag.ext
        ((Submodule.finrank_eq_zero.mp x.finrank_lower).trans
          (Submodule.finrank_eq_zero.mp y.finrank_lower).symm)
        ((Submodule.eq_top_of_finrank_eq (x.finrank_upper.trans hV.symm)).trans
          (Submodule.eq_top_of_finrank_eq (y.finrank_upper.trans hV.symm)).symm)
    exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 1)) fun {x y} hadj ↦ False.elim (hadj.1 (hsub x y))⟩
  · have : Finite V := Module.finite_of_finite F
    classical
    obtain ⟨S, -, hS⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := n + 2)
      (by rw [finrank_top, hV]; omega)
    obtain ⟨L, hLS, hL⟩ := Submodule.exists_le_and_finrank_eq S (h := 2) (by omega)
    obtain ⟨P₀, hP₀L, hP₀⟩ := Submodule.exists_le_and_finrank_eq L (h := 1) (by omega)
    let Pts := {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ≤ S ∧ ¬ Q ≤ L}
    let Lines := {ℓ : Submodule F V //
      Module.finrank F ℓ = 2 ∧ ℓ ≤ S ∧ ℓ ≠ L ∧ ¬ Disjoint ℓ L ∧ ¬ P₀ ≤ ℓ}
    have hq_pos : 0 < Nat.card F := Nat.zero_lt_of_lt Finite.one_lt_card
    have hleft : ∀ Q : Pts, Nat.card {ℓ : Lines // Q.1 ≤ ℓ.1} = Nat.card F := fun Q ↦ by
      rw [← natCard_le_and_finrank_one_and_ne hL hP₀L hP₀]
      refine Nat.card_congr
        { toFun := fun ⟨⟨ℓ, hℓ_dim, _, hℓL, hℓ_ndisj, hP₀ℓ⟩, _⟩ ↦
            ⟨ℓ ⊓ L, inf_le_right, finrank_inf_eq_one_of_finrank_two hℓ_dim hL hℓL hℓ_ndisj,
              fun heq ↦ hP₀ℓ (heq ▸ inf_le_left)⟩
          invFun := fun ⟨R, hRL, hR_dim, hRP₀⟩ ↦
            have hQR_inf : (Q.1 ⊔ R) ⊓ L = R :=
              sup_inf_eq_of_finrank_one Q.2.1 Q.2.2.2 hRL
            have hnotRQ : ¬ R ≤ Q.1 := fun hle ↦ by
              have heq : R = Q.1 := Submodule.eq_of_le_of_finrank_eq hle (hR_dim.trans Q.2.1.symm)
              exact Q.2.2.2 (heq ▸ hRL)
            have hdim : Module.finrank F ↥(Q.1 ⊔ R) = 2 := by
              rw [Submodule.finrank_sup_of_finrank_eq_one hR_dim hnotRQ, Q.2.1]
            have hneL : Q.1 ⊔ R ≠ L := fun heq ↦ Q.2.2.2 (le_sup_left.trans_eq heq)
            ⟨⟨Q.1 ⊔ R, hdim, sup_le Q.2.2.1 (hRL.trans hLS), hneL,
              not_disjoint_of_finrank_one_le hR_dim le_sup_right hRL,
              fun hP₀le ↦ by
                have hP₀R : P₀ ≤ R := hQR_inf ▸ le_inf hP₀le hP₀L
                exact hRP₀ (Submodule.eq_of_le_of_finrank_eq hP₀R
                  (hP₀.trans hR_dim.symm)).symm⟩, le_sup_left⟩
          left_inv := fun ⟨⟨ℓ, hℓ_dim, _, hℓL, hℓ_ndisj, _⟩, hQℓ⟩ ↦ Subtype.ext <| Subtype.ext <| by
            have hR_dim : Module.finrank F ↥(ℓ ⊓ L) = 1 :=
              finrank_inf_eq_one_of_finrank_two hℓ_dim hL hℓL hℓ_ndisj
            have hnotle : ¬ (ℓ ⊓ L) ≤ Q.1 := fun hle ↦ by
              have heq : ℓ ⊓ L = Q.1 :=
                Submodule.eq_of_le_of_finrank_eq hle (hR_dim.trans Q.2.1.symm)
              exact Q.2.2.2 (heq ▸ inf_le_right)
            have hsup_dim : Module.finrank F ↥(Q.1 ⊔ (ℓ ⊓ L)) = 2 := by
              rw [Submodule.finrank_sup_of_finrank_eq_one hR_dim hnotle, Q.2.1]
            exact Submodule.eq_of_le_of_finrank_eq (sup_le hQℓ inf_le_left)
              (hsup_dim.trans hℓ_dim.symm)
          right_inv := fun ⟨R, hRL, _, _⟩ ↦ Subtype.ext <|
            sup_inf_eq_of_finrank_one Q.2.1 Q.2.2.2 hRL }
    have hright : ∀ ℓ : Lines, Nat.card {Q : Pts // Q.1 ≤ ℓ.1} = Nat.card F :=
      fun ⟨ℓ, hℓ_dim, hℓS, hℓL, hℓ_ndisj, hP₀ℓ⟩ ↦ by
        have hR₀_dim : Module.finrank F ↥(ℓ ⊓ L) = 1 :=
          finrank_inf_eq_one_of_finrank_two hℓ_dim hL hℓL hℓ_ndisj
        rw [← natCard_le_and_finrank_one_and_ne hℓ_dim inf_le_left hR₀_dim]
        exact Nat.card_congr
          { toFun := fun Q ↦ ⟨Q.1.1, Q.2, Q.1.2.1, fun heq ↦ Q.1.2.2.2 (heq ▸ inf_le_right)⟩
            invFun := fun Q ↦ ⟨⟨Q.1, Q.2.2.1, Q.2.1.trans hℓS, fun hQL ↦ Q.2.2.2
              (Submodule.eq_of_le_of_finrank_eq (le_inf Q.2.1 hQL)
                (Q.2.2.1.trans hR₀_dim.symm))⟩, Q.2.1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
    obtain ⟨φ, hφ⟩ := exists_equiv_of_natCard_eq hq_pos hleft hright
    have hcover : ∀ f : Submodule.SubspaceFlag F V n (n + 1),
        (P₀ ≤ f.lower ∨ L ≤ f.upper) ∨ ∃ Q : Pts, Q.1 ≤ f.lower ∨ (φ Q).1 ≤ f.upper := fun f ↦ by
      have hAS : 1 ≤ Module.finrank F ↥(f.lower ⊓ S) :=
        Submodule.le_finrank_inf_of_add_le
          (by rw [hV, f.finrank_lower, hS]; omega)
      obtain ⟨R, hRAS, hR⟩ := Submodule.exists_le_and_finrank_eq (f.lower ⊓ S) hAS
      have hRA : R ≤ f.lower := hRAS.trans inf_le_left
      have hRS : R ≤ S := hRAS.trans inf_le_right
      by_cases hRL : R ≤ L
      · by_cases hRP₀ : R = P₀
        · exact Or.inl (Or.inl (hRP₀ ▸ hRA))
        · have hBS : 2 ≤ Module.finrank F ↥(f.upper ⊓ S) :=
            Submodule.le_finrank_inf_of_add_le
              (by rw [hV, f.finrank_upper, hS]; omega)
          have hRBS : R ≤ f.upper ⊓ S := le_inf (hRA.trans f.lower_le_upper) hRS
          have hnotle : ¬ f.upper ⊓ S ≤ R := fun hle ↦ by
            have := Submodule.finrank_mono hle; omega
          obtain ⟨v, hvBS, hvR⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
          let ℓ₀ := R ⊔ F ∙ v
          have hℓ₀BS : ℓ₀ ≤ f.upper ⊓ S :=
            sup_le hRBS (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvBS))
          have hℓ₀_dim : Module.finrank F ℓ₀ = 2 := by
            rw [Submodule.finrank_sup_span_singleton hvR, hR]
          by_cases hℓ₀L : ℓ₀ = L
          · exact Or.inl (Or.inr (hℓ₀L ▸ hℓ₀BS.trans inf_le_left))
          · let ℓ : Lines := ⟨ℓ₀, hℓ₀_dim, hℓ₀BS.trans inf_le_right, hℓ₀L,
              not_disjoint_of_finrank_one_le hR le_sup_left hRL,
              not_le_of_finrank_two_of_ne hℓ₀_dim hL hℓ₀L hRL le_sup_left hR hP₀L hP₀ hRP₀⟩
            refine Or.inr ⟨φ.symm ℓ, Or.inr ?_⟩
            simpa [ℓ] using hℓ₀BS.trans inf_le_left
      · exact Or.inr ⟨⟨R, hR, hRS, hRL⟩, Or.inl hRA⟩
    let cFun : Submodule.SubspaceFlag F V n (n + 1) → Unit ⊕ Pts := fun f ↦
      if h0 : P₀ ≤ f.lower ∨ L ≤ f.upper then Sum.inl ()
      else Sum.inr (Classical.choose ((hcover f).resolve_left h0))
    let C : (subspaceFlagKneserGraph F V n (n + 1)).Coloring (Unit ⊕ Pts) :=
      Coloring.mk cFun fun {f₁ f₂} hadj heq ↦ by
        by_cases h0₁ : P₀ ≤ f₁.lower ∨ L ≤ f₁.upper <;>
          by_cases h0₂ : P₀ ≤ f₂.lower ∨ L ≤ f₂.upper <;>
          simp only [cFun, h0₁, h0₂, ↓reduceDIte] at heq
        · exact isIndepSet_subspaceFlagKneserGraph_point_or_line hV hP₀ hL hP₀L
            h0₁ h0₂ hadj.1 hadj
        · cases heq
        · cases heq
        · injection heq with hQeq
          let Q := Classical.choose ((hcover f₁).resolve_left h0₁)
          have hf₁Q : Q.1 ≤ f₁.lower ∨ (φ Q).1 ≤ f₁.upper :=
            Classical.choose_spec ((hcover f₁).resolve_left h0₁)
          have hf₂Q : Q.1 ≤ f₂.lower ∨ (φ Q).1 ≤ f₂.upper := by
            change (Classical.choose ((hcover f₁).resolve_left h0₁)).1 ≤ f₂.lower ∨
              (φ (Classical.choose ((hcover f₁).resolve_left h0₁))).1 ≤ f₂.upper
            rw [hQeq]
            exact Classical.choose_spec ((hcover f₂).resolve_left h0₂)
          exact isIndepSet_subspaceFlagKneserGraph_point_or_line hV Q.2.1 (φ Q).2.1 (hφ Q)
            hf₁Q hf₂Q hadj.1 hadj
    cases nonempty_fintype Pts
    have hPts_sum : (Nat.card F + 1) + Nat.card Pts = qBinom (Nat.card F) (n + 2) 1 := by
      let AllS := {Q : Submodule F V // Q ≤ S ∧ Module.finrank F Q = 1}
      have hAllS : Nat.card AllS = qBinom (Nat.card F) (n + 2) 1 := by
        rw [Submodule.natCard_le_and_finrank_eq S 1, hS]
      have hinL : Nat.card {x : AllS // x.1 ≤ L} = Nat.card F + 1 := by
        rw [← qBinom_two_one (Nat.card F), ← hL, ← Submodule.natCard_le_and_finrank_eq L 1]
        exact Nat.card_congr
          { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1.trans hLS, y.2.2⟩, y.2.1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have houtL : Nat.card {x : AllS // ¬ x.1 ≤ L} = Nat.card Pts :=
        Nat.card_congr
          { toFun := fun x ↦ ⟨x.1.1, x.1.2.2, x.1.2.1, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.2.1, y.2.1⟩, y.2.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hcompl : Nat.card {x : AllS // x.1 ≤ L} + Nat.card {x : AllS // ¬ x.1 ≤ L} =
          Nat.card AllS := by
        rw [← Nat.card_sum]
        exact Nat.card_congr (Equiv.sumCompl (fun x : AllS ↦ x.1 ≤ L))
      rwa [hinL, houtL, hAllS] at hcompl
    have hcard_colors : Fintype.card (Unit ⊕ Pts) =
        qBinom (Nat.card F) (n + 2) 1 - Nat.card F := by
      rw [Fintype.card_sum, Fintype.card_unit, ← Nat.card_eq_fintype_card]
      omega
    exact hcard_colors ▸ C.colorable

/-- **D'haeseleer–Metsch–Werner Chromatic Upper Bound**: over any finite division ring $F$ of
cardinality $q = \mathrm{Nat.card}\,F$, for any $(2n+1)$-dimensional left $F$-vector space $V$ and
any $n \in \mathbb{N}$, the chromatic number of the central subspace flag Kneser graph
`subspaceFlagKneserGraph F V n (n + 1)` is bounded above by $\binom{n + 2}{1}_q - q$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_le {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) :
    (subspaceFlagKneserGraph F V n (n + 1)).chromaticNumber ≤
      ((qBinom (Nat.card F) (n + 2) 1 - Nat.card F : ℕ) : ℕ∞) :=
  (colorable_subspaceFlagKneserGraph hV).chromaticNumber_le

end MainTheorem

end FlagKneserChromaticBound

end SimpleGraph

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses over $\mathbb{F}_2$ -/

section ZModTwoWitnesses

private lemma stdVec_ne_zero {d : ℕ} (i : Fin d) :
    (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) ≠ 0 := by
  intro h
  have hi := congr_fun h i
  simp at hi

private lemma notMem_span_single_zmod_two {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) ∉
      Submodule.span (ZMod 2) {Pi.single j (1 : ZMod 2)} := by
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hi := congr_fun hc i
  simp [Pi.single_eq_of_ne hij] at hi

namespace Submodule

/-- Active positive witness for `exists_finrank_eq_and_disjoint_of_natCard_lt_qBinom` and
`pow_add_one_mul_natCard_disjoint_ge` on $\mathbb{F}_2^3$ at $k = 2$: the two-point family
$S = \{\mathbb{F}_2 e_0, \mathbb{F}_2 e_1\}$ satisfies
$\mathrm{Nat.card}\,S = 2 < 3 = \binom{2}{1}_2$, admits a $2$-dimensional plane avoiding both
points, and satisfies the quantitative lower bound
$4 \le 3 \, \mathrm{Nat.card}\,\{A \le \mathbb{F}_2^3 \mid \dim A = 2 \wedge
\forall P \in S,\; P \not\le A\}$. -/
theorem exists_disjoint_and_quantitative_bound_fin_three_zmod_two :
    ∃ S : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      (∀ P ∈ S, Module.finrank (ZMod 2) P = 1) ∧
      Nat.card S = 2 ∧
      (∃ A : Submodule (ZMod 2) (Fin 3 → ZMod 2),
        Module.finrank (ZMod 2) A = 2 ∧ ∀ P ∈ S, ¬ P ≤ A) ∧
      4 ≤ 3 * Nat.card {A : Submodule (ZMod 2) (Fin 3 → ZMod 2) //
        Module.finrank (ZMod 2) A = 2 ∧ ∀ P ∈ S, ¬ P ≤ A} := by
  let P₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := ZMod 2 ∙ Pi.single 0 (1 : ZMod 2)
  let P₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := ZMod 2 ∙ Pi.single 1 (1 : ZMod 2)
  have hP₀ : Module.finrank (ZMod 2) P₀ = 1 := finrank_span_singleton (stdVec_ne_zero 0)
  have hP₁ : Module.finrank (ZMod 2) P₁ = 1 := finrank_span_singleton (stdVec_ne_zero 1)
  have hne : P₀ ≠ P₁ := fun heq ↦ by
    have hmem : Pi.single 0 (1 : ZMod 2) ∈ P₁ :=
      heq ▸ (mem_span_singleton_self _ : Pi.single 0 (1 : ZMod 2) ∈ P₀)
    exact notMem_span_single_zmod_two (by decide : (0 : Fin 3) ≠ 1) hmem
  have hdimS : ∀ P ∈ ({P₀, P₁} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))),
      Module.finrank (ZMod 2) P = 1 := by
    rintro P (rfl | rfl) <;> assumption
  have hcardS : Nat.card ({P₀, P₁} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hlt : Nat.card ({P₀, P₁} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) <
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 2 + 1) 1 := by
    rw [hcardS, Nat.card_zmod, Module.finrank_fin_fun]
    decide
  refine ⟨{P₀, P₁}, hdimS, hcardS,
    exists_finrank_eq_and_disjoint_of_natCard_lt_qBinom (by decide)
      (by rw [Module.finrank_fin_fun]; decide) hdimS hlt, ?_⟩
  have hq := pow_add_one_mul_natCard_disjoint_ge (F := ZMod 2) (V := Fin 3 → ZMod 2) (k := 2)
    (S := {P₀, P₁}) (by decide) (by rw [Module.finrank_fin_fun]; decide) hdimS hlt
  rw [hcardS, Nat.card_zmod, Module.finrank_fin_fun] at hq
  simpa [qBinom_two_one] using hq

/-- Threshold sharpness witness on $\mathbb{F}_2^3$ at $k = 2$: the three $1$-dimensional subspaces
inside $\mathbb{F}_2 e_0 \oplus \mathbb{F}_2 e_1$ form a set $S$ of cardinality
$\mathrm{Nat.card}\,S = 3 = \binom{3 - 2 + 1}{1}_2$ that meets every $2$-dimensional subspace of
$\mathbb{F}_2^3$. -/
theorem exists_natCard_eq_qBinom_and_not_exists_disjoint_fin_three_zmod_two :
    ∃ S : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      (∀ P ∈ S, Module.finrank (ZMod 2) P = 1) ∧
      Nat.card S =
        qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 2 + 1) 1 ∧
      ¬ ∃ A : Submodule (ZMod 2) (Fin 3 → ZMod 2),
        Module.finrank (ZMod 2) A = 2 ∧ ∀ P ∈ S, ¬ P ≤ A := by
  let L₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
    (ZMod 2 ∙ Pi.single 0 (1 : ZMod 2)) ⊔ (ZMod 2 ∙ Pi.single 1 (1 : ZMod 2))
  have hL₀ : Module.finrank (ZMod 2) L₀ = 2 := by
    rw [finrank_sup_span_singleton (notMem_span_single_zmod_two (by decide : (1 : Fin 3) ≠ 0)),
      finrank_span_singleton (stdVec_ne_zero 0)]
  let S : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
    {P | P ≤ L₀ ∧ Module.finrank (ZMod 2) P = 1}
  refine ⟨S, fun _ hP ↦ hP.2, ?_, ?_⟩
  · change Nat.card {P : Submodule (ZMod 2) (Fin 3 → ZMod 2) //
      P ≤ L₀ ∧ Module.finrank (ZMod 2) P = 1} = _
    rw [natCard_le_and_finrank_eq L₀ 1, hL₀, Module.finrank_fin_fun]
  · rintro ⟨A, hA, hAvoid⟩
    have hinf : 1 ≤ Module.finrank (ZMod 2) ↥(A ⊓ L₀) :=
      le_finrank_inf_of_add_le (by rw [Module.finrank_fin_fun, hA, hL₀])
    obtain ⟨P, hPAL₀, hP1⟩ := exists_le_and_finrank_eq (A ⊓ L₀) hinf
    exact hAvoid P ⟨hPAL₀.trans inf_le_right, hP1⟩ (hPAL₀.trans inf_le_left)

end Submodule

namespace SimpleGraph

private lemma disjoint_span_pair_sup_triple {i₁ i₂ j₁ j₂ k : Fin 5} (hi : i₁ ≠ i₂)
    (h11 : i₁ ≠ j₁) (h12 : i₁ ≠ j₂) (h1k : i₁ ≠ k)
    (h21 : i₂ ≠ j₁) (h22 : i₂ ≠ j₂) (h2k : i₂ ≠ k) :
    Disjoint
      ((ZMod 2 ∙ (Pi.single i₁ (1 : ZMod 2) : Fin 5 → ZMod 2)) ⊔
        (ZMod 2 ∙ (Pi.single i₂ (1 : ZMod 2) : Fin 5 → ZMod 2)))
      (((ZMod 2 ∙ (Pi.single j₁ (1 : ZMod 2) : Fin 5 → ZMod 2)) ⊔
        (ZMod 2 ∙ (Pi.single j₂ (1 : ZMod 2) : Fin 5 → ZMod 2))) ⊔
        (ZMod 2 ∙ (Pi.single k (1 : ZMod 2) : Fin 5 → ZMod 2))) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro v ⟨hvA, hvB⟩
  obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hvA
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨u₂, hu₂, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hvB
  obtain ⟨u₃, hu₃, w₃, hw₃, rfl⟩ := Submodule.mem_sup.mp hu₂
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₃
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  have ha : a = 0 := by
    simpa [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne h11, Pi.single_eq_of_ne h12,
      Pi.single_eq_of_ne h1k] using congr_fun huw₂.symm i₁
  have hb : b = 0 := by
    simpa [Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne h21, Pi.single_eq_of_ne h22,
      Pi.single_eq_of_ne h2k] using congr_fun huw₂.symm i₂
  simp [ha, hb]

/-- Non-vacuity and sharpness witness on $\mathbb{F}_2^3$ ($n = 1$, Fano plane flags): the
chromatic number of `subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2` satisfies
$2 \le \chi \le 5 = \binom{3}{1}_2 - 2$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_fin_three_zmod_two_bounds :
    2 ≤ (subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2).chromaticNumber ∧
      (subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2).chromaticNumber ≤ 5 := by
  refine ⟨?_, ?_⟩
  · let e : Fin 3 → Fin 3 → ZMod 2 := fun i ↦ Pi.single i 1
    let f₁ : Submodule.SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 1 2 :=
      { lower := ZMod 2 ∙ e 0
        upper := (ZMod 2 ∙ e 0) ⊔ (ZMod 2 ∙ e 1)
        finrank_lower := finrank_span_singleton (stdVec_ne_zero 0)
        finrank_upper := by
          rw [Submodule.finrank_sup_span_singleton (notMem_span_single_zmod_two (by decide)),
            finrank_span_singleton (stdVec_ne_zero 0)]
        lower_le_upper := le_sup_left }
    let f₂ : Submodule.SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 1 2 :=
      { lower := ZMod 2 ∙ e 2
        upper := (ZMod 2 ∙ e 1) ⊔ (ZMod 2 ∙ e 2)
        finrank_lower := finrank_span_singleton (stdVec_ne_zero 2)
        finrank_upper := by
          rw [Submodule.finrank_sup_span_singleton (notMem_span_single_zmod_two (by decide)),
            finrank_span_singleton (stdVec_ne_zero 1)]
        lower_le_upper := le_sup_right }
    apply two_le_chromaticNumber_of_adj (u := f₁) (v := f₂)
    rw [subspaceFlagKneserGraph_adj_iff_disjoint le_rfl]
    refine ⟨disjoint_iff.mpr (le_bot_iff.mp ?_), disjoint_iff.mpr (le_bot_iff.mp ?_)⟩
    · rintro v ⟨hv0, hv12⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv0
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv12
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have ha : a = 0 := by simpa [e] using congr_fun huw.symm 0
      simp [ha]
    · rintro v ⟨hv2, hv01⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv2
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv01
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have ha : a = 0 := by simpa [e] using congr_fun huw.symm 2
      simp [ha]
  · have hle := chromaticNumber_subspaceFlagKneserGraph_le
      (F := ZMod 2) (V := Fin 3 → ZMod 2) (n := 1) (by rw [Module.finrank_fin_fun])
    rw [Nat.card_zmod, qBinom_two_three_one] at hle
    exact hle

/-- Non-vacuity witness on $\mathbb{F}_2^5$ ($n = 2$, line–plane flags of $\mathrm{PG}(4, 2)$):
the chromatic number of `subspaceFlagKneserGraph (ZMod 2) (Fin 5 → ZMod 2) 2 3` satisfies
$2 \le \chi \le 13 = \binom{4}{1}_2 - 2$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_fin_five_zmod_two_bounds :
    2 ≤ (subspaceFlagKneserGraph (ZMod 2) (Fin 5 → ZMod 2) 2 3).chromaticNumber ∧
      (subspaceFlagKneserGraph (ZMod 2) (Fin 5 → ZMod 2) 2 3).chromaticNumber ≤ 13 := by
  refine ⟨?_, ?_⟩
  · let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
    let A₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := (ZMod 2 ∙ e 0) ⊔ (ZMod 2 ∙ e 1)
    let A₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := (ZMod 2 ∙ e 3) ⊔ (ZMod 2 ∙ e 4)
    have hA₁ : Module.finrank (ZMod 2) A₁ = 2 := by
      rw [Submodule.finrank_sup_span_singleton (notMem_span_single_zmod_two (by decide)),
        finrank_span_singleton (stdVec_ne_zero 0)]
    have hA₂ : Module.finrank (ZMod 2) A₂ = 2 := by
      rw [Submodule.finrank_sup_span_singleton (notMem_span_single_zmod_two (by decide)),
        finrank_span_singleton (stdVec_ne_zero 3)]
    have he2_not_A₁ : e 2 ∉ A₁ := by
      intro hmem
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have h2 := congr_fun huw 2
      simp [e] at h2
    have he2_not_A₂ : e 2 ∉ A₂ := by
      intro hmem
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have h2 := congr_fun huw 2
      simp [e] at h2
    let f₁ : Submodule.SubspaceFlag (ZMod 2) (Fin 5 → ZMod 2) 2 3 :=
      { lower := A₁
        upper := A₁ ⊔ (ZMod 2 ∙ e 2)
        finrank_lower := hA₁
        finrank_upper := by rw [Submodule.finrank_sup_span_singleton he2_not_A₁, hA₁]
        lower_le_upper := le_sup_left }
    let f₂ : Submodule.SubspaceFlag (ZMod 2) (Fin 5 → ZMod 2) 2 3 :=
      { lower := A₂
        upper := A₂ ⊔ (ZMod 2 ∙ e 2)
        finrank_lower := hA₂
        finrank_upper := by rw [Submodule.finrank_sup_span_singleton he2_not_A₂, hA₂]
        lower_le_upper := le_sup_left }
    apply two_le_chromaticNumber_of_adj (u := f₁) (v := f₂)
    rw [subspaceFlagKneserGraph_adj_iff_disjoint (by decide)]
    exact ⟨disjoint_span_pair_sup_triple (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      disjoint_span_pair_sup_triple (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)⟩
  · have hle := chromaticNumber_subspaceFlagKneserGraph_le
      (F := ZMod 2) (V := Fin 5 → ZMod 2) (n := 2) (by rw [Module.finrank_fin_fun])
    have hq4 : qBinom 2 4 1 = 15 := by
      rw [qBinom_one_right_succ' 2 3, qBinom_two_three_one]
      decide
    rw [Nat.card_zmod, hq4] at hle
    exact hle

end SimpleGraph

end ZModTwoWitnesses

end
