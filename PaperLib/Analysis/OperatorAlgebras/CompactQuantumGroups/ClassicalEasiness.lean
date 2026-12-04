module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Order.Partition.BipartitePairing
public import PaperLib.Order.Partition.GramMatrix
public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.Pairing

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Classical Easiness for Orthogonal and Unitary Groups

This module proves the classical first fundamental theorem (reverse fixed-space inclusions)
for the orthogonal groups $O_N$ and unitary groups $U_N$ acting on tensor powers of
$\mathbb{C}^N$, under standard Lean axioms.

The orthogonal theorem is proved directly by induction on $N$ via Householder reflections and an
algebraic Wick functional on multivariate polynomials. The unitary theorem is proved via Weyl's
unitarian trick and $\mathrm{GL}_N$ Schur–Weyl duality.

## Main definitions

* `PaperLib.CStarAlgebra.classicalPartVec`: the partition Kronecker vector $\xi_\pi$ in
  `EuclideanSpace ℂ (Fin k → Fin N)`.

## Main results

* `PaperLib.CStarAlgebra.mem_span_brauerPairings_of_orthogonalGroup_invariant`: every
  $O_N$-invariant tensor in $(\mathbb{C}^N)^{\otimes k}$ lies in the span of Brauer pairing
  vectors.
* `PaperLib.CStarAlgebra.mem_span_matchingPairings_of_unitaryGroup_invariant`: every
  $U_N$-invariant colored tensor in $(\mathbb{C}^N)^{\otimes c}$ lies in the span of bipartite
  pairing vectors compatible with $c$.

## References

* R. Brauer, *On algebras which are connected with the semisimple continuous groups*,
  Ann. of Math. (2) **38** (1937), 857–872.
* H. Weyl, *The Classical Groups: Their Invariants and Representations*,
  Princeton University Press, 1939.
* B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal
  and symplectic group*, Commun. Math. Phys. **264** (2006), 773–795.
* T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*,
  Adv. Math. **222** (2009), 1461–1501.
-/

public section

namespace PaperLib.CStarAlgebra

open scoped BigOperators Matrix TensorProduct

/-- The partition vector in `EuclideanSpace ℂ (Fin k → Fin N)` associated to a partition `π`
of `Fin k`: its `i`-th entry is `1` if `i` is constant on every block of `π`, and `0`
otherwise. -/
noncomputable def classicalPartVec (N : ℕ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    EuclideanSpace ℂ (Fin k → Fin N) :=
  WithLp.toLp 2 (fun i : Fin k → Fin N ↦
    Setoid.kroneckerDelta (R := ℂ) π.toSetoid
      (fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1))

/-- Entrywise evaluation of `classicalPartVec`. -/
@[simp]
theorem classicalPartVec_apply (N : ℕ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (i : Fin k → Fin N) :
    classicalPartVec N π i =
      Setoid.kroneckerDelta (R := ℂ) π.toSetoid
        (fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1) := by
  rfl

/-! ### Part 1A: Algebraic Gaussian/Wick Functional and Householder Reflections -/

private def gaussMom : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℝ) * gaussMom n

private noncomputable def wickEval (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∑ α ∈ P.support, P.coeff α * ∏ r : Fin n, gaussMom (α r)
  map_add' P Q := by
    classical
    have hsum : ∀ (R : MvPolynomial (Fin n) ℝ) (s : Finset (Fin n →₀ ℕ)), R.support ⊆ s →
        ∑ α ∈ R.support, R.coeff α * ∏ r : Fin n, gaussMom (α r) =
          ∑ α ∈ s, R.coeff α * ∏ r : Fin n, gaussMom (α r) := fun R s hs ↦
      Finset.sum_subset hs fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hsum (P + Q) (P.support ∪ Q.support) MvPolynomial.support_add,
      hsum P (P.support ∪ Q.support) Finset.subset_union_left,
      hsum Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [show (P + Q).coeff α = P.coeff α + Q.coeff α from
        map_add (MvPolynomial.lcoeff ℝ α) P Q, add_mul]
  map_smul' c P := by
    classical
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_subset MvPolynomial.support_smul (fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem wickEval_monomial (n : ℕ) (α : Fin n →₀ ℕ) (c : ℝ) :
    wickEval n (MvPolynomial.monomial α c) = c * ∏ r : Fin n, gaussMom (α r) := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [wickEval, MvPolynomial.support_monomial, hc]

private theorem wickEval_one (n : ℕ) : wickEval n 1 = 1 := by
  rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', wickEval_monomial]
  simp [gaussMom]

private theorem wickEval_X_mul_monomial (n : ℕ) (a : Fin n) (α : Fin n →₀ ℕ) (c : ℝ) :
    wickEval n (MvPolynomial.X a * MvPolynomial.monomial α c) =
      wickEval n (MvPolynomial.pderiv a (MvPolynomial.monomial α c)) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, wickEval_monomial,
    MvPolynomial.pderiv_monomial]
  let β : Fin n →₀ ℕ := Finsupp.single a 1 + α
  change c * ∏ r : Fin n, gaussMom (β r) = _
  by_cases h0 : α a = 0
  · rw [h0, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, map_zero]
    have ha : β a = 1 := by simp [β, h0]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha]; rfl), mul_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
    let γ : Fin n →₀ ℕ := α - Finsupp.single a 1
    rw [wickEval_monomial]
    change c * ∏ r : Fin n, gaussMom (β r) = c * (α a : ℝ) * ∏ r : Fin n, gaussMom (γ r)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have h1 : β a = d + 2 := by simp only [β, Finsupp.add_apply, Finsupp.single_eq_same, hd]; omega
    have h2 : γ a = d := by simp only [γ, Finsupp.tsub_apply, Finsupp.single_eq_same, hd]; omega
    have hrest :
        ∏ r ∈ Finset.univ.erase a, gaussMom (β r) = ∏ r ∈ Finset.univ.erase a, gaussMom (γ r) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hra : r ≠ a := Finset.ne_of_mem_erase hr
      simp only [β, γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hra,
        zero_add, tsub_zero]
    rw [h1, h2, hrest, hd]
    simp only [gaussMom, Nat.cast_succ]
    ring

private theorem wickEval_X_mul (n : ℕ) (a : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    wickEval n (MvPolynomial.X a * P) = wickEval n (MvPolynomial.pderiv a P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c => exact wickEval_X_mul_monomial n a α c
  | add p q hp hq => simp [mul_add, map_add, hp, hq]

private theorem pderiv_prod_X {n k : ℕ} (a : Fin n) (T : Finset (Fin k)) (i : Fin k → Fin n) :
    MvPolynomial.pderiv a (∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) =
      ∑ y ∈ T, (if i y = a then (1 : ℝ) else 0) •
        ∏ t ∈ T.erase y, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, ih, Finset.sum_insert hx,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have h1 :
        (∏ t ∈ s, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) *
          MvPolynomial.pderiv a (MvPolynomial.X (i x)) =
        (if i x = a then (1 : ℝ) else 0) •
          ∏ t ∈ (insert x s).erase x, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ) := by
      rw [Finset.erase_insert hx]
      by_cases hxa : i x = a
      · rw [hxa, MvPolynomial.pderiv_X_self]; simp
      · rw [MvPolynomial.pderiv_X_of_ne hxa]; simp [hxa]
    rw [h1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    rw [Finset.erase_insert_of_ne hyx.symm, Finset.prod_insert (by simp [hx]), mul_smul_comm]

private theorem euler_prod_X {n k : ℕ} (T : Finset (Fin k)) (i : Fin k → Fin n) :
    ∑ a : Fin n, MvPolynomial.X a *
      MvPolynomial.pderiv a (∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) =
      (T.card : ℝ) • ∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ) := by
  simp_rw [pderiv_prod_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ y ∈ T,
      ∑ a : Fin n, MvPolynomial.X a *
        ((if i y = a then (1 : ℝ) else 0) •
          ∏ t ∈ T.erase y, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) =
        ∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ) := by
    intro y hy
    rw [Finset.sum_eq_single (i y)]
    · simp only [↓reduceIte, one_smul]
      exact Finset.mul_prod_erase T (fun t ↦ (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) hy
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.cast_smul_eq_nsmul]

private noncomputable def sumSqPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ 2

private theorem euler_sumSqPoly (n : ℕ) :
    ∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a (sumSqPoly n) =
      (2 : ℝ) • sumSqPoly n := by
  unfold sumSqPoly
  have h1 : ∀ a : Fin n,
      MvPolynomial.pderiv a (∑ b : Fin n, (MvPolynomial.X b : MvPolynomial (Fin n) ℝ) ^ 2) =
        (2 : ℝ) • MvPolynomial.X a := by
    intro a
    rw [map_sum, Finset.sum_eq_single a]
    · rw [sq, Derivation.leibniz, MvPolynomial.pderiv_X_self]; simp [two_smul]
    · intro b _ hba; rw [sq, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hba]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, mul_smul_comm, ← Finset.smul_sum, sq]

private theorem euler_mul {n : ℕ} {P Q : MvPolynomial (Fin n) ℝ} {d e : ℝ}
    (hP : ∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a P = d • P)
    (hQ : ∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a Q = e • Q) :
    ∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a (P * Q) = (d + e) • (P * Q) := by
  have h1 : ∀ a : Fin n,
      MvPolynomial.X a * MvPolynomial.pderiv a (P * Q) =
        (MvPolynomial.X a * MvPolynomial.pderiv a P) * Q +
          P * (MvPolynomial.X a * MvPolynomial.pderiv a Q) := fun a ↦ by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hP, hQ]
  rw [add_smul, smul_mul_assoc, mul_smul_comm]

private theorem euler_sumSqPoly_pow_mul_prod_X {n k : ℕ} (r : ℕ) (T : Finset (Fin k))
    (i : Fin k → Fin n) :
    ∑ a : Fin n, MvPolynomial.X a *
      MvPolynomial.pderiv a
        (sumSqPoly n ^ r * ∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) =
      ((2 * r + T.card : ℕ) : ℝ) •
        (sumSqPoly n ^ r * ∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) := by
  induction r with
  | zero => simpa using euler_prod_X T i
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    convert euler_mul (euler_sumSqPoly n) ih using 2
    push_cast; ring

private theorem wickEval_sumSqPoly_mul {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    wickEval n (sumSqPoly n * P) =
      (n : ℝ) * wickEval n P +
        wickEval n (∑ a : Fin n, MvPolynomial.X a * MvPolynomial.pderiv a P) := by
  rw [sumSqPoly, Finset.sum_mul, map_sum]
  have h1 : ∀ a : Fin n,
      wickEval n ((MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ 2 * P) =
        wickEval n P + wickEval n (MvPolynomial.X a * MvPolynomial.pderiv a P) := fun a ↦ by
    rw [sq, mul_assoc, wickEval_X_mul, Derivation.leibniz, MvPolynomial.pderiv_X_self]
    simp [smul_eq_mul, add_comm]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_sum]

private theorem wickEval_sumSqPoly_pow_mul_prod_X {n k : ℕ} (r : ℕ) (T : Finset (Fin k))
    (i : Fin k → Fin n) :
    wickEval n (sumSqPoly n ^ r * ∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) =
      (∏ j ∈ Finset.range r, ((n + T.card + 2 * j : ℕ) : ℝ)) *
        wickEval n (∏ t ∈ T, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, wickEval_sumSqPoly_mul, euler_sumSqPoly_pow_mul_prod_X,
      map_smul, smul_eq_mul, ih, Finset.prod_range_succ]
    push_cast; ring

private theorem wickEval_sumSqPoly_pow_pos {n : ℕ} (hn : 0 < n) (M : ℕ) :
    0 < wickEval n (sumSqPoly n ^ M) := by
  have h := wickEval_sumSqPoly_pow_mul_prod_X (n := n) (k := 0) M ∅ (fun x ↦ Fin.elim0 x)
  simp only [Finset.prod_empty, mul_one, Finset.card_empty, add_zero, wickEval_one] at h
  rw [h]
  exact Finset.prod_pos fun j _ ↦ by exact_mod_cast (by omega : 0 < n + 2 * j)

private def blockDelta {α β : Type*} [DecidableEq β] (B : Finset α) (i : α → β) : ℝ :=
  if ∀ a ∈ B, ∀ b ∈ B, i a = i b then 1 else 0

private theorem blockDelta_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x y : α) (i : α → β) :
    blockDelta ({x, y} : Finset α) i = if i x = i y then 1 else 0 := by
  simp only [blockDelta]; congr 1
  refine propext ⟨fun h ↦ h x (by simp) y (by simp), fun h a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h]

private theorem wickEval_prod_X {n k : ℕ} (S : Finset (Fin k)) (i : Fin k → Fin n) :
    wickEval n (∏ t ∈ S, (MvPolynomial.X (i t) : MvPolynomial (Fin n) ℝ)) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Finpartition S ↦ ρ.IsPairing),
        ∏ B ∈ ρ.parts, blockDelta B i := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have huniq : Finset.univ.filter (fun ρ : Finpartition (∅ : Finset (Fin k)) ↦ ρ.IsPairing) =
          {⊥} := by
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun _ ↦ Finpartition.ext (by
          ext B; simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty,
            iff_false]
          exact fun hB ↦ let ⟨a, ha⟩ :=
            ρ.nonempty_of_mem_parts hB; Finset.notMem_empty a (ρ.le hB ha)),
          fun h ↦ h ▸ (Finpartition.isPairing_iff.mpr (by simp))⟩
      rw [huniq, Finset.sum_singleton, Finset.prod_empty, wickEval_one]; simp
    · rw [Finpartition.sum_filter_isPairing_eq_sum_erase hx (fun B ↦ blockDelta B i),
        ← Finset.mul_prod_erase S _ hx, wickEval_X_mul, pderiv_prod_X, map_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [map_smul, smul_eq_mul, blockDelta_pair]
      have hcard_lt : ((S.erase x).erase y).card < m := by
        have := Finset.card_erase_lt_of_mem hy; have := Finset.card_erase_lt_of_mem hx; omega
      rw [ih _ hcard_lt _ rfl]
      congr 1; by_cases hxy : i x = i y <;> simp [hxy, eq_comm]

private theorem exists_orthogonalGroup_last_row (n : ℕ) (u : Fin (n + 1) → ℝ)
    (hu : dotProduct u u = 1) :
    ∃ g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ, ∀ j : Fin (n + 1), g.1 (Fin.last n) j = u j := by
  let e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  by_cases hue : u = e
  · exact ⟨1, fun j ↦ by rw [hue]; simp [e, Matrix.one_apply, Pi.single_apply, eq_comm]⟩
  · let w : Fin (n + 1) → ℝ := u - e
    have hww_pos : 0 < dotProduct w w := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hue)
      exact lt_of_lt_of_le (mul_self_pos.mpr hj₀)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ j₀))
    have hww_ne : dotProduct w w ≠ 0 := ne_of_gt hww_pos
    have hee : dotProduct e e = 1 := by simp [dotProduct, e, Pi.single_apply]
    have hue_dot : dotProduct u e = u (Fin.last n) := by simp [dotProduct, e, Pi.single_apply]
    have hww_eq : dotProduct w w = -2 * w (Fin.last n) := by
      have h1 : dotProduct w w = dotProduct u u - 2 * dotProduct u e + dotProduct e e := by
        simp only [dotProduct, w, Pi.sub_apply]
        have : ∑ x, (u x - e x) * (u x - e x) =
            ∑ x, (u x * u x - 2 * (u x * e x) + e x * e x) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      have hwlast : w (Fin.last n) = u (Fin.last n) - 1 := by simp [w, e]
      linarith
    let c : ℝ := 2 / dotProduct w w
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - c • Matrix.vecMulVec w w
    have hH_symm : Hᵀ = H := by
      ext i j; simp only [H, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm (a := j) (b := i)]; ring
    have hH_sq : H * H = 1 := by
      ext i j
      simp only [H, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      have hexp : ∀ x : Fin (n + 1),
          ((if i = x then (1 : ℝ) else 0) - c * (w i * w x)) *
            ((if x = j then (1 : ℝ) else 0) - c * (w x * w j)) =
          (if i = x then (1 : ℝ) else 0) * (if x = j then (1 : ℝ) else 0) -
            (if i = x then (1 : ℝ) else 0) * (c * (w x * w j)) -
            c * (w i * w x) * (if x = j then (1 : ℝ) else 0) +
            c ^ 2 * (w i * w j) * (w x * w x) := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have s1 : ∑ x, (if i = x then (1 : ℝ) else 0) * (if x = j then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := by rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
      have s2 : ∑ x, (if i = x then (1 : ℝ) else 0) * (c * (w x * w j)) = c * (w i * w j) := by
        rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
      have s3 : ∑ x, c * (w i * w x) * (if x = j then (1 : ℝ) else 0) = c * (w i * w j) := by
        rw [Finset.sum_eq_single j] <;> simp +contextual
      have hc : c ^ 2 * dotProduct w w = 2 * c := by simp only [c]; field_simp [hww_ne]
      rw [s1, s2, s3]
      change (if i = j then (1 : ℝ) else 0) - c * (w i * w j) - c * (w i * w j) +
          c ^ 2 * (w i * w j) * dotProduct w w = _
      linear_combination (w i * w j) * hc
    refine ⟨⟨H, by rw [Matrix.mem_orthogonalGroup_iff', hH_symm, hH_sq]⟩, fun j ↦ ?_⟩
    simp only [H, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    have hcw : c * w (Fin.last n) = -1 := by
      have hwl_ne : w (Fin.last n) ≠ 0 := fun h0 ↦ hww_ne (by rw [hww_eq, h0, mul_zero])
      simp only [c, hww_eq]; field_simp [hwl_ne]
    have hej : (if Fin.last n = j then (1 : ℝ) else 0) = e j := by
      simp [e, Pi.single_apply, eq_comm]
    rw [hej, show c * (w (Fin.last n) * w j) = (c * w (Fin.last n)) * w j by ring, hcw]; simp [w]

/-! ### Part 1B: Partition Glueing, Contraction, and Orthogonal Embeddings -/

private theorem classicalPartVec_eq_prod_blockDelta {N k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (i : Fin k → Fin N) :
    classicalPartVec N π i = ((∏ B ∈ π.parts, blockDelta B i : ℝ) : ℂ) := by
  classical
  rw [classicalPartVec_apply, Setoid.kroneckerDelta_def]
  have hiff :
      (π.toSetoid ≤ Setoid.ker (fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1)) ↔
        ∀ B ∈ π.parts, ∀ a ∈ B, ∀ b ∈ B, i a = i b := by
    refine ⟨fun h B hB a ha b hb ↦
      h ((π.toSetoid_r_iff ⟨a, Finset.mem_univ _⟩ ⟨b, Finset.mem_univ _⟩).mpr
        ((π.sameBlock_iff a b).mpr ⟨B, hB, ha, hb⟩)), fun h a b hab ↦ ?_⟩
    obtain ⟨B, hB, ha, hb⟩ := (π.sameBlock_iff a.1 b.1).mp ((π.toSetoid_r_iff a b).mp hab)
    exact h B hB a.1 ha b.1 hb
  by_cases h : ∀ B ∈ π.parts, ∀ a ∈ B, ∀ b ∈ B, i a = i b
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn)]
    have hprod : ∏ B ∈ π.parts, blockDelta B i = 1 :=
      Finset.prod_eq_one fun B hB ↦ by
        simp only [blockDelta, ite_eq_left_iff]; exact fun hn ↦ absurd (h B hB) hn
    simp [hprod]
  · rw [ite_eq_right_iff.mpr (fun hk ↦ absurd (hiff.mp hk) h)]
    push Not at h; obtain ⟨B, hB, a, ha, b, hb, hab⟩ := h
    have hzero : blockDelta B i = 0 := by
      simp only [blockDelta, ite_eq_right_iff]; exact fun h1 ↦ absurd (h1 a ha b hb) hab
    rw [Finset.prod_eq_zero hB hzero]; simp

private def unionDisjointFinpartition {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    (hdisj : Disjoint s₁ s₂) (P₁ : Finpartition s₁) (P₂ : Finpartition s₂) :
    Finpartition (s₁ ∪ s₂) where
  parts := P₁.parts ∪ P₂.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_union] at hX hY
    rcases hX with hX | hX <;> rcases hY with hY | hY
    · exact (Finset.supIndep_iff_pairwiseDisjoint.mp P₁.supIndep) hX hY hXY
    · exact hdisj.mono (P₁.le hX) (P₂.le hY)
    · exact (hdisj.mono (P₁.le hY) (P₂.le hX)).symm
    · exact (Finset.supIndep_iff_pairwiseDisjoint.mp P₂.supIndep) hX hY hXY
  sup_parts := by rw [Finset.sup_union, P₁.sup_parts, P₂.sup_parts]
  bot_notMem := Finset.notMem_union.mpr ⟨P₁.bot_notMem, P₂.bot_notMem⟩

private theorem unionDisjointFinpartition_isPairing {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    (hdisj : Disjoint s₁ s₂) {P₁ : Finpartition s₁} {P₂ : Finpartition s₂}
    (hP₁ : P₁.IsPairing) (hP₂ : P₂.IsPairing) :
    (unionDisjointFinpartition hdisj P₁ P₂).IsPairing := by
  rw [Finpartition.isPairing_iff] at hP₁ hP₂ ⊢
  exact fun B hB ↦ (Finset.mem_union.mp hB).elim (hP₁ B) (hP₂ B)

private theorem disjoint_parts_of_disjoint {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    (hdisj : Disjoint s₁ s₂) (P₁ : Finpartition s₁) (P₂ : Finpartition s₂) :
    Disjoint P₁.parts P₂.parts :=
  Finset.disjoint_left.mpr fun _ hB₁ hB₂ ↦
    let ⟨_, hx⟩ := P₁.nonempty_of_mem_parts hB₁
    Finset.disjoint_left.mp hdisj (P₁.le hB₁ hx) (P₂.le hB₂ hx)

private def subFinpartitionOfSubsetParts {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (F : Finset (Finset α)) (hF : F ⊆ P.parts) :
    Finpartition (F.biUnion id) where
  parts := F
  supIndep := P.supIndep.subset hF
  sup_parts := by ext x; simp [Finset.mem_sup]
  bot_notMem := fun h ↦ P.bot_notMem (hF h)

private def transportFinpartition {k m : ℕ} {U : Finset (Fin k)} (e : Fin m ≃ ↥U)
    (τ' : Finpartition (Finset.univ : Finset (Fin m))) : Finpartition U where
  parts := τ'.parts.image (fun B ↦ B.image fun r ↦ (e r).1)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_image] at hX hY
    obtain ⟨B₁, hB₁, rfl⟩ := hX
    obtain ⟨B₂, hB₂, rfl⟩ := hY
    have hdisj := (Finset.supIndep_iff_pairwiseDisjoint.mp τ'.supIndep) hB₁ hB₂
      (fun h ↦ hXY (by rw [h]))
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨r₂, hr₂, hr_eq⟩ := Finset.mem_image.mp hx₂
    exact Finset.disjoint_left.mp hdisj hr₁ ((e.injective (Subtype.ext hr_eq.symm)) ▸ hr₂)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq]
    constructor
    · rintro ⟨B, hB, hxB⟩
      obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxB
      exact (e r).2
    · intro hx
      let r : Fin m := e.symm ⟨x, hx⟩
      refine ⟨(τ'.part r).image (fun y ↦ (e y).1),
        Finset.mem_image_of_mem _ (τ'.part_mem.mpr (Finset.mem_univ _)),
        Finset.mem_image.mpr ⟨r, τ'.mem_part_self.mpr (Finset.mem_univ _), by simp [r]⟩⟩
  bot_notMem := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro B hB hEmpty
    obtain ⟨r, hr⟩ := τ'.nonempty_of_mem_parts hB
    exact Finset.notMem_empty _ (hEmpty ▸ Finset.mem_image_of_mem _ hr)

private theorem transportFinpartition_isPairing {k m : ℕ} {U : Finset (Fin k)} (e : Fin m ≃ ↥U)
    {τ' : Finpartition (Finset.univ : Finset (Fin m))} (hτ' : τ'.IsPairing) :
    (transportFinpartition e τ').IsPairing := by
  rw [Finpartition.isPairing_iff] at hτ' ⊢
  intro B hB
  obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ e.injective (Subtype.ext h))]
  exact hτ' B' hB'

private theorem kroneckerDelta_transportFinpartition {N k m : ℕ} {U : Finset (Fin k)}
    (e : Fin m ≃ ↥U) (τ' : Finpartition (Finset.univ : Finset (Fin m))) (j : ↥U → Fin N) :
    Setoid.kroneckerDelta (R := ℂ) (transportFinpartition e τ').toSetoid j =
      classicalPartVec N τ' (fun r ↦ j (e r)) := by
  classical
  rw [classicalPartVec_apply, Setoid.kroneckerDelta_def, Setoid.kroneckerDelta_def]
  congr 1
  refine propext ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨B', hB', ha, hb⟩ := (τ'.sameBlock_iff a.1 b.1).mp ((τ'.toSetoid_r_iff a b).mp hab)
    exact h (((transportFinpartition e τ').toSetoid_r_iff (e a.1) (e b.1)).mpr
      ((Finpartition.sameBlock_iff _ _ _).mpr ⟨B'.image (fun r ↦ (e r).1),
        Finset.mem_image_of_mem _ hB', Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩))
  · obtain ⟨B, hB, ha, hb⟩ :=
      ((transportFinpartition e τ').sameBlock_iff a.1 b.1).mp
        (((transportFinpartition e τ').toSetoid_r_iff a b).mp hab)
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨ra, hra, hea⟩ := Finset.mem_image.mp ha
    obtain ⟨rb, hrb, heb⟩ := Finset.mem_image.mp hb
    have hEq := h ((τ'.toSetoid_r_iff ⟨ra, Finset.mem_univ _⟩ ⟨rb, Finset.mem_univ _⟩).mpr
      ((τ'.sameBlock_iff ra rb).mpr ⟨B', hB', hra, hrb⟩))
    simpa [Subtype.ext hea, Subtype.ext heb] using hEq

private theorem sum_kroneckerDelta_prod {k N : ℕ} {U : Finset (Fin k)} (τ : Finpartition U)
    (f : Fin N → Fin k → ℂ) :
    ∑ j : ↥U → Fin N,
        Setoid.kroneckerDelta (R := ℂ) τ.toSetoid j * ∏ t : ↥U, f (j t) t.1 =
      ∏ B ∈ τ.parts, ∑ r : Fin N, ∏ t ∈ B, f r t := by
  classical
  have hLHS :
      ∑ j : ↥U → Fin N,
          Setoid.kroneckerDelta (R := ℂ) τ.toSetoid j * ∏ t : ↥U, f (j t) t.1 =
        ∑ j : {j : ↥U → Fin N // τ.toSetoid ≤ Setoid.ker j}, ∏ t : ↥U, f (j.1 t) t.1 := by
    simp_rw [Setoid.kroneckerDelta_def, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun j : ↥U → Fin N ↦ τ.toSetoid ≤ Setoid.ker j)
      (fun _ ↦ by simp) (fun j ↦ ∏ t : ↥U, f (j t) t.1)
  have hRHS :
      ∏ B ∈ τ.parts, ∑ r : Fin N, ∏ t ∈ B, f r t =
        ∑ c : τ.parts → Fin N, ∏ B : τ.parts, ∏ t ∈ B.1, f (c B) t := by
    rw [← Finset.prod_attach τ.parts]
    exact Fintype.prod_sum fun (B : τ.parts) (r : Fin N) ↦ ∏ t ∈ B.1, f r t
  rw [hLHS, hRHS]
  let e : {j : ↥U → Fin N // τ.toSetoid ≤ Setoid.ker j} ≃ (τ.parts → Fin N) :=
    { toFun := fun j B ↦ j.1 ⟨τ.partRep B.2, τ.le B.2 (τ.partRep_mem B.2)⟩
      invFun := fun c ↦ ⟨fun t ↦ c ⟨τ.part t.1, τ.part_mem.mpr t.2⟩, fun a b hab ↦ by
        have hpeq : τ.part a.1 = τ.part b.1 :=
          (Finpartition.sameBlock_iff_part_eq b.2).mp ((τ.toSetoid_r_iff a b).mp hab)
        exact congrArg c (Subtype.ext hpeq)⟩
      left_inv := fun j ↦ Subtype.ext <| funext fun t ↦ j.2 <|
        (τ.toSetoid_r_iff _ _).mpr <| (τ.sameBlock_iff _ _).mpr
          ⟨τ.part t.1, τ.part_mem.mpr t.2, τ.partRep_mem _, τ.mem_part_self.mpr t.2⟩
      right_inv := fun c ↦ funext fun B ↦ congrArg c <| Subtype.ext <|
        τ.eq_of_mem_parts (τ.part_mem.mpr (τ.le B.2 (τ.partRep_mem B.2))) B.2
          (τ.mem_part_self.mpr (τ.le B.2 (τ.partRep_mem B.2))) (τ.partRep_mem B.2) }
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  let g : Fin k → ℂ := fun t ↦ if ht : t ∈ U then f (j.1 ⟨t, ht⟩) t else 1
  have h1 : ∏ t : ↥U, f (j.1 t) t.1 = ∏ t ∈ U, g t := by
    rw [← Finset.prod_coe_sort U g]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [g, t.2]
  have hU : U = τ.parts.biUnion id := by
    ext x
    constructor
    · intro hx; exact Finset.mem_biUnion.mpr ⟨τ.part x, τ.part_mem.mpr hx, τ.mem_part_self.mpr hx⟩
    · intro hx; obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx; exact τ.le hB hxB
  have h2 : ∏ t ∈ U, g t = ∏ B ∈ τ.parts, ∏ t ∈ B, g t := by
    calc
      ∏ t ∈ U, g t = ∏ t ∈ τ.parts.biUnion id, g t := by congr 1
      _ = ∏ B ∈ τ.parts, ∏ t ∈ B, g t :=
        Finset.prod_biUnion (Finset.supIndep_iff_pairwiseDisjoint.mp τ.supIndep)
  rw [h1, h2, ← Finset.prod_attach τ.parts]
  refine Finset.prod_congr rfl fun B _ ↦ Finset.prod_congr rfl fun t ht ↦ ?_
  have htU : t ∈ U := τ.le B.2 ht
  simp only [g, htU, ↓reduceDIte]
  congr 1
  change j.1 ⟨t, htU⟩ = j.1 ⟨τ.partRep B.2, τ.le B.2 (τ.partRep_mem B.2)⟩
  exact j.2 ((τ.toSetoid_r_iff _ _).mpr ((τ.sameBlock_iff _ _).mpr
    ⟨B.1, B.2, ht, τ.partRep_mem B.2⟩))

private theorem sum_castSucc_prod_pair {N k : ℕ}
    (g : Matrix.orthogonalGroup (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ)
    (hu : ∀ j, g.1 (Fin.last N) j = u j) {B : Finset (Fin k)} (hB : B.card = 2)
    (i : Fin k → Fin (N + 1)) :
    ∑ r : Fin N, ∏ t ∈ B, ((g.1 r.castSucc (i t) : ℝ) : ℂ) =
      ((blockDelta B i - ∏ t ∈ B, u (i t) : ℝ) : ℂ) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB
  simp only [Finset.prod_pair hab]
  rw [blockDelta_pair]
  have horth : ∑ r : Fin (N + 1), g.1 r (i a) * g.1 r (i b) = if i a = i b then 1 else 0 := by
    have hg : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g.2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hg (i a)) (i b)
  rw [Fin.sum_univ_castSucc, hu, hu] at horth
  have hreal :
      ∑ r : Fin N, g.1 r.castSucc (i a) * g.1 r.castSucc (i b) =
        (if i a = i b then (1 : ℝ) else 0) - u (i a) * u (i b) := by linarith
  have hcast :
      (∑ r : Fin N, ((g.1 r.castSucc (i a) : ℝ) : ℂ) * ((g.1 r.castSucc (i b) : ℝ) : ℂ)) =
        ((∑ r : Fin N, g.1 r.castSucc (i a) * g.1 r.castSucc (i b) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hreal]

private def orthFlipLast (N : ℕ) : Matrix.orthogonalGroup (Fin (N + 1)) ℝ :=
  ⟨Matrix.diagonal (Fin.lastCases (-1 : ℝ) (fun _ ↦ 1)), by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext r c
    by_cases hrc : r = c
    · subst hrc; refine Fin.lastCases ?_ ?_ r <;> simp
    · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]⟩

private def orthEmbedLast {N : ℕ} (g₀ : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix.orthogonalGroup (Fin (N + 1)) ℝ :=
  ⟨Matrix.of (Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0))
      (fun r ↦ Fin.lastCases 0 (fun c ↦ g₀.1 r c))), by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hg₀ : g₀.1ᵀ * g₀.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g₀.2
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c' ↦ ?_) c
    · simp
    · simp [Ne.symm (Fin.castSucc_ne_last c')]
    · simp [Fin.castSucc_ne_last r']
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hg₀ r') c'⟩

private noncomputable def polyTerm {N M : ℕ} (S : Finset (Fin (2 * M)))
    (τ : Finpartition Sᶜ) (i : Fin (2 * M) → Fin (N + 1)) : MvPolynomial (Fin (N + 1)) ℝ :=
  (∏ t ∈ S, MvPolynomial.X (i t)) *
    ∏ B ∈ τ.parts,
      (MvPolynomial.C (blockDelta B i) * sumSqPoly (N + 1) - ∏ t ∈ B, MvPolynomial.X (i t))

private theorem eval_sumSqPoly {n : ℕ} (u : Fin n → ℝ) :
    MvPolynomial.eval u (sumSqPoly n) = dotProduct u u := by
  simp [sumSqPoly, dotProduct, sq]

private theorem eval_polyTerm_scale {N M : ℕ} {S : Finset (Fin (2 * M))}
    {τ : Finpartition Sᶜ} (hτ : τ.IsPairing) (i : Fin (2 * M) → Fin (N + 1))
    (u : Fin (N + 1) → ℝ) (hu : u ≠ 0) :
    MvPolynomial.eval u (polyTerm S τ i) =
      (dotProduct u u) ^ M *
        ((∏ t ∈ S, (((Real.sqrt (dotProduct u u))⁻¹ • u) (i t))) *
          ∏ B ∈ τ.parts,
            (blockDelta B i - ∏ t ∈ B, (((Real.sqrt (dotProduct u u))⁻¹ • u) (i t)))) := by
  have hdot_pos : 0 < dotProduct u u := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
    exact lt_of_lt_of_le (mul_self_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ j₀))
  set r : ℝ := Real.sqrt (dotProduct u u)
  have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdot_pos)
  have hr_sq : r ^ 2 = dotProduct u u := Real.sq_sqrt (le_of_lt hdot_pos)
  have hdeg : S.card + 2 * τ.parts.card = 2 * M := by
    have h1 : Sᶜ.card = 2 * τ.parts.card := hτ.card_eq_two_mul
    have h2 : S.card + Sᶜ.card = 2 * M := by simp [Finset.card_add_card_compl]
    omega
  have hS : ∏ t ∈ S, u (i t) = r ^ S.card * ∏ t ∈ S, (r⁻¹ * u (i t)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_ne,
      one_pow, one_mul]
  have hτ_prod :
      ∏ B ∈ τ.parts, (blockDelta B i * dotProduct u u - ∏ t ∈ B, u (i t)) =
        (r ^ 2) ^ τ.parts.card * ∏ B ∈ τ.parts, (blockDelta B i - ∏ t ∈ B, (r⁻¹ * u (i t))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun B hB ↦ ?_
    have hB2 : B.card = 2 := (Finpartition.isPairing_iff.mp hτ) B hB
    rw [mul_sub, hr_sq]
    congr 1
    · exact mul_comm _ _
    · rw [Finset.prod_mul_distrib, Finset.prod_const, hB2, ← hr_sq, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hr_ne, one_pow, one_mul]
  simp only [polyTerm, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    eval_sumSqPoly, Pi.smul_apply, smul_eq_mul]
  rw [hS, hτ_prod]
  have hpow : r ^ S.card * (r ^ 2) ^ τ.parts.card = (dotProduct u u) ^ M := by
    rw [← pow_mul, ← pow_add, hdeg, pow_mul, hr_sq]
  rw [← hpow, mul_assoc, mul_left_comm (∏ t ∈ S, r⁻¹ * u (i t)), ← mul_assoc, ← mul_assoc]

private theorem eval_polyTerm_zero {N M : ℕ} (hM : 0 < M) {S : Finset (Fin (2 * M))}
    {τ : Finpartition Sᶜ} (hτ : τ.IsPairing) (i : Fin (2 * M) → Fin (N + 1)) :
    MvPolynomial.eval 0 (polyTerm S τ i) = 0 := by
  have hdeg : S.card + 2 * τ.parts.card = 2 * M := by
    have h1 : Sᶜ.card = 2 * τ.parts.card := hτ.card_eq_two_mul
    have h2 : S.card + Sᶜ.card = 2 * M := by simp [Finset.card_add_card_compl]
    omega
  simp only [polyTerm, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    eval_sumSqPoly, Pi.zero_apply, dotProduct_zero, mul_zero, zero_sub]
  by_cases hS : S.Nonempty
  · obtain ⟨t, ht⟩ := hS; rw [Finset.prod_eq_zero ht rfl, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hτ_ne : τ.parts.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
      simp [h0] at hdeg; omega
    obtain ⟨B, hB⟩ := hτ_ne
    obtain ⟨t, ht⟩ := τ.nonempty_of_mem_parts hB
    rw [Finset.prod_eq_zero hB (by rw [Finset.prod_eq_zero ht rfl, neg_zero]), mul_zero]

private theorem polyTerm_eq_sum_powerset {N M : ℕ} (S : Finset (Fin (2 * M)))
    (τ : Finpartition Sᶜ) (i : Fin (2 * M) → Fin (N + 1)) :
    polyTerm S τ i =
      ∑ τ₁ ∈ τ.parts.powerset,
        ((-1 : ℝ) ^ (τ.parts \ τ₁).card * ∏ B ∈ τ₁, blockDelta B i) •
          (sumSqPoly (N + 1) ^ τ₁.card *
            ∏ t ∈ S ∪ (τ.parts \ τ₁).biUnion id,
              (MvPolynomial.X (i t) : MvPolynomial (Fin (N + 1)) ℝ)) := by
  unfold polyTerm
  have hsub_add :
      ∏ B ∈ τ.parts,
          (MvPolynomial.C (blockDelta B i) * sumSqPoly (N + 1) -
            ∏ t ∈ B, (MvPolynomial.X (i t) : MvPolynomial (Fin (N + 1)) ℝ)) =
        ∑ τ₁ ∈ τ.parts.powerset,
          (∏ B ∈ τ₁, (MvPolynomial.C (blockDelta B i) * sumSqPoly (N + 1))) *
            ∏ B ∈ τ.parts \ τ₁,
              -(∏ t ∈ B, (MvPolynomial.X (i t) : MvPolynomial (Fin (N + 1)) ℝ)) := by
    simp_rw [sub_eq_add_neg]; exact Finset.prod_add _ _ τ.parts
  rw [hsub_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_neg]
  have hdisj_S : Disjoint S ((τ.parts \ τ₁).biUnion id) :=
    Finset.disjoint_left.mpr fun x hxS hxB ↦ by
      obtain ⟨B, hB, hx⟩ := Finset.mem_biUnion.mp hxB
      exact (Finset.mem_compl.mp (τ.le (Finset.mem_sdiff.mp hB).1 hx)) hxS
  have hprod_biUnion :
      ∏ t ∈ (τ.parts \ τ₁).biUnion id, (MvPolynomial.X (i t) : MvPolynomial (Fin (N + 1)) ℝ) =
        ∏ B ∈ τ.parts \ τ₁, ∏ t ∈ B, (MvPolynomial.X (i t) : MvPolynomial (Fin (N + 1)) ℝ) :=
    Finset.prod_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
      (Finset.supIndep_iff_pairwiseDisjoint.mp τ.supIndep)
        (Finset.mem_sdiff.mp hB₁).1 (Finset.mem_sdiff.mp hB₂).1 hne
  rw [Finset.prod_union hdisj_S, hprod_biUnion, MvPolynomial.smul_eq_C_mul, map_mul, map_pow,
    map_neg, map_one]
  ac_rfl

private theorem wickEval_polyTerm_eq_sum {N M : ℕ} (S : Finset (Fin (2 * M)))
    (τ : Finpartition Sᶜ) (i : Fin (2 * M) → Fin (N + 1)) :
    wickEval (N + 1) (polyTerm S τ i) =
      ∑ τ₁ ∈ τ.parts.powerset,
        ((-1 : ℝ) ^ (τ.parts \ τ₁).card *
          ∏ j ∈ Finset.range τ₁.card,
            ((N + 1 + (S ∪ (τ.parts \ τ₁).biUnion id).card + 2 * j : ℕ) : ℝ)) *
        ((∏ B ∈ τ₁, blockDelta B i) *
          ∑ ρ ∈ Finset.univ.filter
              (fun ρ : Finpartition (S ∪ (τ.parts \ τ₁).biUnion id) ↦ ρ.IsPairing),
            ∏ B ∈ ρ.parts, blockDelta B i) := by
  rw [polyTerm_eq_sum_powerset, map_sum]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [map_smul, smul_eq_mul, wickEval_sumSqPoly_pow_mul_prod_X, wickEval_prod_X]
  exact mul_mul_mul_comm _ _ _ _

private theorem blockDelta_mul_pairing_mem_span {N k : ℕ} {s₁ s₂ : Finset (Fin k)}
    (hdisj : Disjoint s₁ s₂) (hunion : s₁ ∪ s₂ = Finset.univ)
    {P₁ : Finpartition s₁} (hP₁ : P₁.IsPairing) :
    WithLp.toLp 2 (fun i : Fin k → Fin N ↦
        (((∏ B ∈ P₁.parts, blockDelta B i) *
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Finpartition s₂ ↦ ρ.IsPairing),
            ∏ B ∈ ρ.parts, blockDelta B i : ℝ) : ℂ)) ∈
      Submodule.span ℂ
        (classicalPartVec N ''
          {π : Finpartition (Finset.univ : Finset (Fin k)) | π.IsPairing}) := by
  have hvec :
      WithLp.toLp 2 (fun i : Fin k → Fin N ↦
          (((∏ B ∈ P₁.parts, blockDelta B i) *
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Finpartition s₂ ↦ ρ.IsPairing),
              ∏ B ∈ ρ.parts, blockDelta B i : ℝ) : ℂ)) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Finpartition s₂ ↦ ρ.IsPairing),
          classicalPartVec N ((unionDisjointFinpartition hdisj P₁ ρ).copy hunion) := by
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [classicalPartVec_eq_prod_blockDelta]
    have hparts_disj := disjoint_parts_of_disjoint hdisj P₁ ρ
    have hcopy : ((unionDisjointFinpartition hdisj P₁ ρ).copy hunion).parts = P₁.parts ∪ ρ.parts :=
      rfl
    rw [hcopy, Finset.prod_union hparts_disj]
  rw [hvec]
  refine Submodule.sum_mem _ fun ρ hρ ↦ Submodule.subset_span ⟨_, ?_, rfl⟩
  have hunion_p := unionDisjointFinpartition_isPairing hdisj hP₁ (Finset.mem_filter.mp hρ).2
  change ((unionDisjointFinpartition hdisj P₁ ρ).copy hunion).IsPairing
  rw [Finpartition.isPairing_iff] at hunion_p ⊢
  exact hunion_p

private theorem wickEval_polyTerm_mem_span {N M : ℕ} (S : Finset (Fin (2 * M)))
    {τ : Finpartition Sᶜ} (hτ : τ.IsPairing) :
    WithLp.toLp 2 (fun i : Fin (2 * M) → Fin (N + 1) ↦
        (wickEval (N + 1) (polyTerm S τ i) : ℂ)) ∈
      Submodule.span ℂ
        (classicalPartVec (N + 1) ''
          {π : Finpartition (Finset.univ : Finset (Fin (2 * M))) | π.IsPairing}) := by
  have hvec :
      WithLp.toLp 2 (fun i : Fin (2 * M) → Fin (N + 1) ↦
          (wickEval (N + 1) (polyTerm S τ i) : ℂ)) =
        ∑ τ₁ ∈ τ.parts.powerset,
          (((-1 : ℝ) ^ (τ.parts \ τ₁).card *
            ∏ j ∈ Finset.range τ₁.card,
              ((N + 1 + (S ∪ (τ.parts \ τ₁).biUnion id).card + 2 * j : ℕ) : ℝ)) : ℂ) •
          WithLp.toLp 2 (fun i : Fin (2 * M) → Fin (N + 1) ↦
            (((∏ B ∈ τ₁, blockDelta B i) *
              ∑ ρ ∈ Finset.univ.filter
                  (fun ρ : Finpartition (S ∪ (τ.parts \ τ₁).biUnion id) ↦ ρ.IsPairing),
                ∏ B ∈ ρ.parts, blockDelta B i : ℝ) : ℂ)) := by
    ext i
    simp only [wickEval_polyTerm_eq_sum, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    push_cast; rfl
  rw [hvec]
  refine Submodule.sum_mem _ fun τ₁ hτ₁ ↦ Submodule.smul_mem _ _ ?_
  have hsub : τ₁ ⊆ τ.parts := Finset.mem_powerset.mp hτ₁
  have hdisj : Disjoint (τ₁.biUnion id) (S ∪ (τ.parts \ τ₁).biUnion id) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_left.mpr fun x hx₁ hxS ↦ ?_,
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    · obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx₁
      exact (Finset.mem_compl.mp (τ.le (hsub hB) hxB)) hxS
    · obtain ⟨B₁, hB₁, hxB₁⟩ := Finset.mem_biUnion.mp hx₁
      obtain ⟨B₂, hB₂, hxB₂⟩ := Finset.mem_biUnion.mp hx₂
      have ⟨hB₂p, hB₂n⟩ := Finset.mem_sdiff.mp hB₂
      exact Finset.disjoint_left.mp ((Finset.supIndep_iff_pairwiseDisjoint.mp τ.supIndep)
        (hsub hB₁) hB₂p (fun h ↦ hB₂n (h ▸ hB₁))) hxB₁ hxB₂
  have hunion : τ₁.biUnion id ∪ (S ∪ (τ.parts \ τ₁).biUnion id) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_biUnion, id_eq,
      Finset.mem_sdiff]
    by_cases hxS : x ∈ S
    · exact Or.inr (Or.inl hxS)
    · have hxSc : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
      by_cases hpart : τ.part x ∈ τ₁
      · exact Or.inl ⟨τ.part x, hpart, τ.mem_part_self.mpr hxSc⟩
      · exact Or.inr (Or.inr ⟨τ.part x, ⟨τ.part_mem.mpr hxSc, hpart⟩, τ.mem_part_self.mpr hxSc⟩)
  exact blockDelta_mul_pairing_mem_span hdisj hunion (P₁ := subFinpartitionOfSubsetParts τ τ₁ hsub)
    (Finpartition.isPairing_iff.mpr fun B hB ↦ (Finpartition.isPairing_iff.mp hτ) B (hsub hB))

private theorem poly_identity_of_unit_identity {N M : ℕ} (hM : 0 < M)
    (val : (Fin (2 * M) → Fin (N + 1)) → ℝ)
    (d : ∀ S : Finset (Fin (2 * M)), {τ : Finpartition Sᶜ // τ.IsPairing} → ℝ)
    (hunit : ∀ (u : Fin (N + 1) → ℝ) (_ : dotProduct u u = 1) (i : Fin (2 * M) → Fin (N + 1)),
      val i =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ Even S.card),
          ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
            d S τ * ((∏ t ∈ S, u (i t)) * ∏ B ∈ τ.1.parts, (blockDelta B i - ∏ t ∈ B, u (i t))))
    (i : Fin (2 * M) → Fin (N + 1)) :
    MvPolynomial.C (val i) * sumSqPoly (N + 1) ^ M =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ Even S.card),
        ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing}, MvPolynomial.C (d S τ) * polyTerm S τ i := by
  apply MvPolynomial.funext
  intro u
  simp only [map_mul, map_pow, map_sum, MvPolynomial.eval_C, eval_sumSqPoly]
  by_cases hu : u = 0
  · subst hu
    simp only [dotProduct_zero, zero_pow (Nat.ne_of_gt hM), mul_zero]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [eval_polyTerm_zero hM τ.2 i, mul_zero]
  · have hdot_pos : 0 < dotProduct u u := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
      exact lt_of_lt_of_le (mul_self_pos.mpr hj₀)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ j₀))
    let v : Fin (N + 1) → ℝ := (Real.sqrt (dotProduct u u))⁻¹ • u
    have hv : dotProduct v v = 1 := by
      have h1 : dotProduct v v = (Real.sqrt (dotProduct u u))⁻¹ ^ 2 * dotProduct u u := by
        simp only [v, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, inv_pow, Real.sq_sqrt (le_of_lt hdot_pos), inv_mul_cancel₀ (ne_of_gt hdot_pos)]
    rw [hunit v hv i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [eval_polyTerm_scale τ.2 i u hu, mul_assoc, mul_comm _ ((dotProduct u u) ^ M)]

private theorem mem_span_of_poly_identity {N M : ℕ}
    (val : (Fin (2 * M) → Fin (N + 1)) → ℝ)
    (d : ∀ S : Finset (Fin (2 * M)), {τ : Finpartition Sᶜ // τ.IsPairing} → ℝ)
    (hpoly : ∀ i : Fin (2 * M) → Fin (N + 1),
      MvPolynomial.C (val i) * sumSqPoly (N + 1) ^ M =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ Even S.card),
          ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing}, MvPolynomial.C (d S τ) * polyTerm S τ i) :
    WithLp.toLp 2 (fun i : Fin (2 * M) → Fin (N + 1) ↦ (val i : ℂ)) ∈
      Submodule.span ℂ
        (classicalPartVec (N + 1) ''
          {π : Finpartition (Finset.univ : Finset (Fin (2 * M))) | π.IsPairing}) := by
  let W : ℝ := wickEval (N + 1) (sumSqPoly (N + 1) ^ M)
  have hW_ne : (W : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (wickEval_sumSqPoly_pow_pos (Nat.succ_pos N) M)
  have hvec :
      WithLp.toLp 2 (fun i : Fin (2 * M) → Fin (N + 1) ↦ (val i : ℂ)) =
        (W : ℂ)⁻¹ •
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ Even S.card),
            ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
              (d S τ : ℂ) •
                WithLp.toLp 2 (fun i : Fin (2 * M) → Fin (N + 1) ↦
                  (wickEval (N + 1) (polyTerm S τ i) : ℂ)) := by
    ext i
    have hwi := congrArg (wickEval (N + 1)) (hpoly i)
    simp only [← MvPolynomial.smul_eq_C_mul, map_sum, map_smul, smul_eq_mul] at hwi
    have hwiC : (val i : ℂ) * (W : ℂ) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ Even S.card),
          ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
            (d S τ : ℂ) * (wickEval (N + 1) (polyTerm S τ i) : ℂ) := by exact_mod_cast hwi
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← hwiC, mul_comm (val i : ℂ) (W : ℂ), inv_mul_cancel_left₀ hW_ne]
  rw [hvec]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ ↦ Submodule.sum_mem _ fun τ _ ↦ ?_)
  exact Submodule.smul_mem _ _ (wickEval_polyTerm_mem_span S τ.2)

private def extendOf {k N : ℕ} (S : Finset (Fin k)) (j' : ↥Sᶜ → Fin N) : Fin k → Fin (N + 1) :=
  fun t ↦ if ht : t ∈ S then Fin.last N else (j' ⟨t, Finset.mem_compl.mpr ht⟩).castSucc

private theorem odd_card_extendOf_eq_zero {k N : ℕ} (ξ : EuclideanSpace ℂ (Fin k → Fin (N + 1)))
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin (N + 1)) ℝ) (i : Fin k → Fin (N + 1)),
      (∑ j : Fin k → Fin (N + 1), ξ j * ∏ t : Fin k, ((g.1 (i t) (j t) : ℝ) : ℂ)) = ξ i)
    (S : Finset (Fin k)) (hSodd : Odd S.card) (j' : ↥Sᶜ → Fin N) :
    ξ (extendOf S j') = 0 := by
  have hi := hinv (orthFlipLast N) (extendOf S j')
  have hsum :
      (∑ j : Fin k → Fin (N + 1),
        ξ j * ∏ t : Fin k, (((orthFlipLast N).1 (extendOf S j' t) (j t) : ℝ) : ℂ)) =
      ξ (extendOf S j') * (-1 : ℂ) ^ S.card := by
    rw [Finset.sum_eq_single (extendOf S j')]
    · congr 1
      have hprod :
          ∏ t : Fin k, (((orthFlipLast N).1 (extendOf S j' t) (extendOf S j' t) : ℝ) : ℂ) =
          ∏ t : Fin k, if t ∈ S then (-1 : ℂ) else 1 :=
        Finset.prod_congr rfl fun t _ ↦ by by_cases ht : t ∈ S <;> simp [extendOf, ht, orthFlipLast]
      rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; exact congrArg Finset.card (by ext t; simp)
    · intro j _ hjne
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hjne
      have hzero : ∏ s : Fin k, (((orthFlipLast N).1 (extendOf S j' s) (j s) : ℝ) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t)
          (by simp [orthFlipLast, Matrix.diagonal_apply_ne _ (Ne.symm ht)])
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Odd.neg_one_pow hSodd] at hi
  have h2 : (2 : ℂ) * ξ (extendOf S j') = 0 := by linear_combination -hi
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem orthEmbedLast_invariant_restrict {k N : ℕ}
    (ξ : EuclideanSpace ℂ (Fin k → Fin (N + 1)))
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin (N + 1)) ℝ) (i : Fin k → Fin (N + 1)),
      (∑ j : Fin k → Fin (N + 1), ξ j * ∏ t : Fin k, ((g.1 (i t) (j t) : ℝ) : ℂ)) = ξ i)
    (S : Finset (Fin k)) (eS : Fin Sᶜ.card ≃ ↥Sᶜ)
    (g₀ : Matrix.orthogonalGroup (Fin N) ℝ) (i' : Fin Sᶜ.card → Fin N) :
    (∑ j' : Fin Sᶜ.card → Fin N,
      (WithLp.toLp 2 (fun j'' : Fin Sᶜ.card → Fin N ↦
        ξ (extendOf S (fun t ↦ j'' (eS.symm t))))) j' *
        ∏ r : Fin Sᶜ.card, ((g₀.1 (i' r) (j' r) : ℝ) : ℂ)) =
      (WithLp.toLp 2 (fun j'' : Fin Sᶜ.card → Fin N ↦
        ξ (extendOf S (fun t ↦ j'' (eS.symm t))))) i' := by
  let emb : (Fin Sᶜ.card → Fin N) → (Fin k → Fin (N + 1)) :=
    fun j' ↦ extendOf S (fun t ↦ j' (eS.symm t))
  have hi := hinv (orthEmbedLast g₀) (emb i')
  change (∑ j' : Fin Sᶜ.card → Fin N,
    ξ (emb j') * ∏ r : Fin Sᶜ.card, ((g₀.1 (i' r) (j' r) : ℝ) : ℂ)) = ξ (emb i')
  rw [← hi]
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h
    funext r
    have hr := congrFun h (eS r).1
    have hnot : (eS r).1 ∉ S := Finset.mem_compl.mp (eS r).2
    simp only [emb, extendOf, hnot, ↓reduceDIte] at hr
    have hr' := Fin.castSucc_injective N hr
    have hsub : (⟨(eS r).1, Finset.mem_compl.mpr hnot⟩ : ↥Sᶜ) = eS r := Subtype.ext rfl
    simpa [hsub] using hr'
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1
    have hprod :
        ∏ t : Fin k, (((orthEmbedLast g₀).1 (emb i' t) (emb j' t) : ℝ) : ℂ) =
        ∏ t ∈ Sᶜ, (((orthEmbedLast g₀).1 (emb i' t) (emb j' t) : ℝ) : ℂ) := by
      rw [← Finset.union_compl S, Finset.prod_union disjoint_compl_right]
      rw [Finset.prod_eq_one (fun t ht ↦ by simp [emb, extendOf, ht, orthEmbedLast]), one_mul]
    rw [hprod, ← Finset.prod_attach Sᶜ]
    refine (Fintype.prod_equiv eS _ _ fun r ↦ ?_).symm
    have hnot : (eS r).1 ∉ S := Finset.mem_compl.mp (eS r).2
    simp [emb, extendOf, hnot, orthEmbedLast]
  · intro j _ hjnot
    have hzero : ∏ t : Fin k, (((orthEmbedLast g₀).1 (emb i' t) (j t) : ℝ) : ℂ) = 0 := by
      by_contra hnz
      apply hjnot
      rw [Finset.mem_image]
      have hS_last : ∀ t ∈ S, j t = Fin.last N := fun t ht ↦ by
        by_contra hne
        apply hnz
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hne
        simp [emb, extendOf, ht, ← hr, orthEmbedLast]
      have hSc_cast : ∀ t ∈ Sᶜ, j t ≠ Fin.last N := fun t ht hlast ↦ by
        apply hnz
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        simp [emb, extendOf, Finset.mem_compl.mp ht, hlast, orthEmbedLast]
      refine ⟨fun r ↦ (Fin.exists_castSucc_eq.mpr (hSc_cast (eS r).1 (eS r).2)).choose,
        Finset.mem_univ _, funext fun t ↦ ?_⟩
      by_cases ht : t ∈ S
      · simp [emb, extendOf, ht, hS_last t ht]
      · have ht' : t ∈ Sᶜ := Finset.mem_compl.mpr ht
        have hspec := (Fin.exists_castSucc_eq.mpr
          (hSc_cast (eS (eS.symm ⟨t, ht'⟩)).1 (eS (eS.symm ⟨t, ht'⟩)).2)).choose_spec
        simp only [emb, extendOf, ht, ↓reduceDIte]
        simpa using hspec
    rw [hzero, mul_zero]

private theorem exists_coeff_of_span_restrict {k N : ℕ}
    (ξ : EuclideanSpace ℂ (Fin k → Fin (N + 1))) (S : Finset (Fin k))
    (eS : Fin Sᶜ.card ≃ ↥Sᶜ)
    (hmem : WithLp.toLp 2 (fun j' : Fin Sᶜ.card → Fin N ↦
        ξ (extendOf S (fun t ↦ j' (eS.symm t)))) ∈
      Submodule.span ℂ (classicalPartVec N ''
        {π : Finpartition (Finset.univ : Finset (Fin Sᶜ.card)) | π.IsPairing})) :
    ∃ c : {τ : Finpartition Sᶜ // τ.IsPairing} → ℂ,
      ∀ j' : ↥Sᶜ → Fin N,
        ξ (extendOf S j') =
          ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
            c τ * Setoid.kroneckerDelta (R := ℂ) τ.1.toSetoid j' := by
  classical
  obtain ⟨c', hc'⟩ := (Fintype.mem_span_image_iff_exists_fun (R := ℂ)).mp hmem
  let P' := {τ' : Finpartition (Finset.univ : Finset (Fin Sᶜ.card)) // τ'.IsPairing}
  refine ⟨fun τ ↦ ∑ τ' : P', if transportFinpartition eS τ'.1 = τ.1 then c' τ' else 0, fun j' ↦ ?_⟩
  have hξ_eq : ξ (extendOf S j') = ξ (extendOf S (fun t ↦ j' (eS (eS.symm t)))) :=
    congrArg ξ (funext fun t ↦ by by_cases ht : t ∈ S <;> simp [extendOf, ht])
  have heval := congrFun (congrArg WithLp.ofLp hc'.symm) (fun r ↦ j' (eS r))
  rw [hξ_eq]
  change (WithLp.toLp 2 (fun j'' : Fin Sᶜ.card → Fin N ↦
      ξ (extendOf S (fun t ↦ j'' (eS.symm t))))) (fun r ↦ j' (eS r)) = _
  rw [heval]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ' _ ↦ ?_
  rw [← kroneckerDelta_transportFinpartition eS τ'.1 j']
  rw [Finset.sum_eq_single ⟨transportFinpartition eS τ'.1, transportFinpartition_isPairing eS τ'.2⟩]
  · simp
  · intro τ _ hne
    have hne1 : transportFinpartition eS τ'.1 ≠ τ.1 := fun h ↦ hne (Subtype.ext h.symm)
    simp [hne1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem unit_sphere_expansion_of_orth_invariant {M N : ℕ}
    (ξ : EuclideanSpace ℂ (Fin (2 * M) → Fin (N + 1)))
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin (N + 1)) ℝ) (i : Fin (2 * M) → Fin (N + 1)),
      (∑ j : Fin (2 * M) → Fin (N + 1), ξ j * ∏ t : Fin (2 * M), ((g.1 (i t) (j t) : ℝ) : ℂ)) =
        ξ i)
    (coeff : ∀ S : Finset (Fin (2 * M)), {τ : Finpartition Sᶜ // τ.IsPairing} → ℂ)
    (hcoeff : ∀ (S : Finset (Fin (2 * M))) (j' : ↥Sᶜ → Fin N),
      ξ (extendOf S j') =
        ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
          coeff S τ * Setoid.kroneckerDelta (R := ℂ) τ.1.toSetoid j')
    (u : Fin (N + 1) → ℝ) (hu : dotProduct u u = 1) (i : Fin (2 * M) → Fin (N + 1)) :
    ξ i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ Even S.card),
        ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
          coeff S τ *
            (((∏ t ∈ S, u (i t)) *
              ∏ B ∈ τ.1.parts, (blockDelta B i - ∏ t ∈ B, u (i t)) : ℝ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := exists_orthogonalGroup_last_row N u hu
  have hinv_tr := hinv g⁻¹ i
  have hginv : ∀ r c, (g⁻¹).1 r c = g.1 c r := fun r c ↦ by
    have h1 : (g⁻¹).1 = g.1ᵀ := by
      have hm : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
      have hm' : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g.2
      have h2 : (g⁻¹).1 * g.1 * g.1ᵀ = g.1ᵀ * g.1 * g.1ᵀ := by rw [hm, hm']
      rw [Matrix.mul_assoc, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).1 g.2,
        Matrix.mul_one, Matrix.mul_one] at h2
      exact h2
    rw [h1, Matrix.transpose_apply]
  simp_rw [hginv] at hinv_tr
  rw [← hinv_tr,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun j : Fin (2 * M) → Fin (N + 1) ↦
        Finset.univ.filter (fun t ↦ j t = Fin.last N)) (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin (2 * M)) ↦ Even S.card)]
  have hfiber_surj : ∀ (S : Finset (Fin (2 * M))) (j : Fin (2 * M) → Fin (N + 1)),
      Finset.univ.filter (fun t ↦ j t = Fin.last N) = S → ∃ j' : ↥Sᶜ → Fin N, extendOf S j' = j :=
    fun S j hjS ↦ by
      have hnot_last : ∀ t : ↥Sᶜ, j t.1 ≠ Fin.last N := fun t hlast ↦ by
        have ht_mem : t.1 ∈ Finset.univ.filter (fun s ↦ j s = Fin.last N) := by simp [hlast]
        rw [hjS] at ht_mem; exact (Finset.mem_compl.mp t.2) ht_mem
      refine ⟨fun t ↦ (Fin.exists_castSucc_eq.mpr (hnot_last t)).choose, funext fun t ↦ ?_⟩
      by_cases ht : t ∈ S
      · have h1 : j t = Fin.last N := by rw [← hjS] at ht; exact (Finset.mem_filter.mp ht).2
        simp [extendOf, ht, h1]
      · simp only [extendOf, ht, ↓reduceDIte]
        exact (Fin.exists_castSucc_eq.mpr (hnot_last ⟨t, Finset.mem_compl.mpr ht⟩)).choose_spec
  have hodd_zero :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * M)) ↦ ¬Even S.card),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * M) → Fin (N + 1) ↦
          Finset.univ.filter (fun t ↦ j t = Fin.last N) = S),
          ξ j * ∏ t : Fin (2 * M), ((g.1 (j t) (i t) : ℝ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨j', rfl⟩ := hfiber_surj S j (Finset.mem_filter.mp hj).2
    rw [odd_card_extendOf_eq_zero ξ hinv S (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2) j',
      zero_mul]
  rw [hodd_zero, add_zero]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfib :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * M) → Fin (N + 1) ↦
          Finset.univ.filter (fun t ↦ j t = Fin.last N) = S),
        ξ j * ∏ t : Fin (2 * M), ((g.1 (j t) (i t) : ℝ) : ℂ) =
      ∑ j' : ↥Sᶜ → Fin N,
        ξ (extendOf S j') * ∏ t : Fin (2 * M), ((g.1 (extendOf S j' t) (i t) : ℝ) : ℂ) := by
    refine (Finset.sum_bij (fun (j' : ↥Sᶜ → Fin N) _ ↦ extendOf S j') ?_ ?_ ?_ ?_).symm
    · intro j' _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext t; by_cases ht : t ∈ S <;> simp [extendOf, ht, Fin.castSucc_ne_last]
    · intro j₁ _ j₂ _ h
      funext t
      have ht := congrFun h t.1
      have hnot : t.1 ∉ S := Finset.mem_compl.mp t.2
      simp only [extendOf, hnot, ↓reduceDIte] at ht
      exact Fin.castSucc_injective N ht
    · intro j hj
      obtain ⟨j', hj'⟩ := hfiber_surj S j (Finset.mem_filter.mp hj).2
      exact ⟨j', Finset.mem_univ _, hj'⟩
    · intro _ _; rfl
  rw [hfib]
  simp_rw [hcoeff S, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hprod_split : ∀ j' : ↥Sᶜ → Fin N,
      ∏ t : Fin (2 * M), ((g.1 (extendOf S j' t) (i t) : ℝ) : ℂ) =
        (∏ t ∈ S, (u (i t) : ℂ)) * ∏ t : ↥Sᶜ, ((g.1 (j' t).castSucc (i t.1) : ℝ) : ℂ) := by
    intro j'
    rw [← Finset.union_compl S, Finset.prod_union disjoint_compl_right]
    congr 1
    · exact Finset.prod_congr rfl fun t ht ↦ by simp [extendOf, ht, hg]
    · rw [← Finset.prod_attach Sᶜ]
      exact Finset.prod_congr rfl fun t _ ↦ by simp [extendOf, Finset.mem_compl.mp t.2]
  simp_rw [hprod_split, ← mul_assoc, mul_comm _ (∏ t ∈ S, (u (i t) : ℂ)), mul_assoc,
    ← Finset.mul_sum]
  rw [sum_kroneckerDelta_prod τ.1 (fun r t ↦ ((g.1 r.castSucc (i t) : ℝ) : ℂ))]
  rw [Finset.prod_congr rfl fun B hB ↦
    sum_castSucc_prod_pair g u hg ((Finpartition.isPairing_iff.mp τ.2) B hB) i]
  push_cast; rfl

private theorem odd_degree_orth_invariant_eq_zero {k N : ℕ} (hodd : Odd k)
    (ξ : EuclideanSpace ℂ (Fin k → Fin N))
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin N) ℝ) (i : Fin k → Fin N),
      (∑ j : Fin k → Fin N, ξ j * ∏ t : Fin k, ((g.1 (i t) (j t) : ℝ) : ℂ)) = ξ i) :
    ξ = 0 := by
  let negOne : Matrix.orthogonalGroup (Fin N) ℝ :=
    ⟨(-1 : Matrix (Fin N) (Fin N) ℝ), by rw [Matrix.mem_orthogonalGroup_iff']; simp⟩
  ext i
  have hi := hinv negOne i
  have hsum :
      (∑ j : Fin k → Fin N, ξ j * ∏ t : Fin k, ((negOne.1 (i t) (j t) : ℝ) : ℂ)) =
        ξ i * (-1 : ℂ) ^ k := by
    rw [Finset.sum_eq_single i]
    · simp [negOne]
    · intro j _ hji
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hji
      have hzero : ∏ s : Fin k, ((negOne.1 (i s) (j s) : ℝ) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [negOne, Matrix.one_apply_ne (Ne.symm ht)])
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Odd.neg_one_pow hodd] at hi
  have h2 : (2 : ℂ) * ξ i = 0 := by linear_combination -hi
  simpa using (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Part 1C: Main Orthogonal Group Invariance Theorem -/

/-- Every $O_N$-invariant tensor in `EuclideanSpace ℂ (Fin k → Fin N)` lies in the complex
linear span of the partition vectors indexed by pairings of `Fin k`. -/
theorem mem_span_brauerPairings_of_orthogonalGroup_invariant (N k : ℕ)
    (ξ : EuclideanSpace ℂ (Fin k → Fin N))
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin N) ℝ) (i : Fin k → Fin N),
      (∑ j : Fin k → Fin N, ξ j * ∏ t : Fin k, ((g.1 (i t) (j t) : ℝ) : ℂ)) = ξ i) :
    ξ ∈ Submodule.span ℂ
      (classicalPartVec N ''
        {π : Finpartition (Finset.univ : Finset (Fin k)) | π.IsPairing}) := by
  have hfin0 : ∀ (n : ℕ) (v : EuclideanSpace ℂ (Fin 0 → Fin n)),
      v ∈ Submodule.span ℂ (classicalPartVec n ''
        {π : Finpartition (Finset.univ : Finset (Fin 0)) | π.IsPairing}) := fun n v ↦ by
    have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).IsPairing :=
      Finpartition.isPairing_iff.mpr fun _ hB ↦ by
        obtain ⟨x, _⟩ := (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).nonempty_of_mem_parts hB
        exact Fin.elim0 x
    have hv : v = v Fin.elim0 •
        classicalPartVec n (⊥ : Finpartition (Finset.univ : Finset (Fin 0))) := by
      ext i; rw [show i = Fin.elim0 from funext fun x ↦ Fin.elim0 x]; simp [classicalPartVec_apply]
    rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⊥, hbot, rfl⟩)
  induction N generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hfin0 0 ξ
    · have hξ0 : ξ = 0 := by ext i; exact Fin.elim0 (i ⟨0, hk⟩)
      rw [hξ0]; exact Submodule.zero_mem _
  | succ N ih =>
    rcases Nat.even_or_odd k with ⟨M, hM_eq⟩ | hodd
    · have hk2M : k = 2 * M := by omega
      subst hk2M
      rcases Nat.eq_zero_or_pos M with rfl | hM_pos
      · exact hfin0 (N + 1) ξ
      · have hexists_coeff : ∀ S : Finset (Fin (2 * M)),
            ∃ c : {τ : Finpartition Sᶜ // τ.IsPairing} → ℂ,
              ∀ j' : ↥Sᶜ → Fin N,
                ξ (extendOf S j') =
                  ∑ τ : {τ : Finpartition Sᶜ // τ.IsPairing},
                    c τ * Setoid.kroneckerDelta (R := ℂ) τ.1.toSetoid j' := fun S ↦
          exists_coeff_of_span_restrict ξ S (Finset.equivFin Sᶜ).symm
            (ih Sᶜ.card _ (orthEmbedLast_invariant_restrict ξ hinv S (Finset.equivFin Sᶜ).symm))
        choose coeff hcoeff using hexists_coeff
        have hunit := unit_sphere_expansion_of_orth_invariant ξ hinv coeff hcoeff
        have hre_mem := mem_span_of_poly_identity (fun i ↦ (ξ i).re) (fun S τ ↦ (coeff S τ).re)
          (poly_identity_of_unit_identity hM_pos (fun i ↦ (ξ i).re) (fun S τ ↦ (coeff S τ).re)
            (fun u hu i ↦ by
              simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, sub_zero] using congrArg Complex.re (hunit u hu i)))
        have him_mem := mem_span_of_poly_identity (fun i ↦ (ξ i).im) (fun S τ ↦ (coeff S τ).im)
          (poly_identity_of_unit_identity hM_pos (fun i ↦ (ξ i).im) (fun S τ ↦ (coeff S τ).im)
            (fun u hu i ↦ by
              simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, zero_add] using congrArg Complex.im (hunit u hu i)))
        have hξ_decomp :
            ξ = WithLp.toLp 2 (fun i ↦ ((ξ i).re : ℂ)) +
              Complex.I • WithLp.toLp 2 (fun i ↦ ((ξ i).im : ℂ)) := by
          ext i; simp [Complex.re_add_im, mul_comm Complex.I]
        rw [hξ_decomp]
        exact Submodule.add_mem _ hre_mem (Submodule.smul_mem _ _ him_mem)
    · rw [odd_degree_orth_invariant_eq_zero hodd ξ hinv]; exact Submodule.zero_mem _

/-! ### Part 2: Unitary Group Invariance via Unitary Trick and GL_N Schur–Weyl -/

private def matchingFinpartition {k p : ℕ} {c : Fin k → Bool}
    (eP : Fin p ≃ ↥(Finset.univ.filter fun t : Fin k ↦ c t = false))
    (eQ : Fin p ≃ ↥(Finset.univ.filter fun t : Fin k ↦ c t = true))
    (σ : Equiv.Perm (Fin p)) :
    Finpartition (Finset.univ : Finset (Fin k)) where
  parts := Finset.univ.image (fun r : Fin p ↦ ({(eP r).1, (eQ (σ.symm r)).1} : Finset (Fin k)))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
    obtain ⟨r₁, rfl⟩ := hX; obtain ⟨r₂, rfl⟩ := hY
    have hr : r₁ ≠ r₂ := fun h ↦ hXY (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hP1 := (Finset.mem_filter.mp (eP r₁).2).2
    have hQ1 := (Finset.mem_filter.mp (eQ (σ.symm r₁)).2).2
    have hP2 := (Finset.mem_filter.mp (eP r₂).2).2
    have hQ2 := (Finset.mem_filter.mp (eQ (σ.symm r₂)).2).2
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with h | h
    · exact hr (eP.injective (Subtype.ext h))
    · rw [h, hQ2] at hP1; exact Bool.false_ne_true hP1.symm
    · rw [h, hP2] at hQ1; exact Bool.false_ne_true hQ1
    · exact hr (σ.symm.injective (eQ.injective (Subtype.ext h)))
  sup_parts := by
    ext t
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup, Finset.mem_image, true_and]
    cases hc : c t with
    | false =>
      have ht : t ∈ Finset.univ.filter (fun x : Fin k ↦ c x = false) := by simp [hc]
      exact ⟨_, ⟨eP.symm ⟨t, ht⟩, rfl⟩, by simp⟩
    | true =>
      have ht : t ∈ Finset.univ.filter (fun x : Fin k ↦ c x = true) := by simp [hc]
      exact ⟨_, ⟨σ (eQ.symm ⟨t, ht⟩), rfl⟩, by simp⟩
  bot_notMem := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun _ ↦ Finset.insert_ne_empty _ _

private theorem matchingFinpartition_isBipartitePairing {k p : ℕ} {c : Fin k → Bool}
    (eP : Fin p ≃ ↥(Finset.univ.filter fun t : Fin k ↦ c t = false))
    (eQ : Fin p ≃ ↥(Finset.univ.filter fun t : Fin k ↦ c t = true))
    (σ : Equiv.Perm (Fin p)) :
    (matchingFinpartition eP eQ σ).IsBipartitePairing c := by
  rw [Finpartition.isBipartitePairing_iff]
  refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [matchingFinpartition, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨r, rfl⟩ := hB
    have h1 := (Finset.mem_filter.mp (eP r).2).2
    have h2 := (Finset.mem_filter.mp (eQ (σ.symm r)).2).2
    exact Finset.card_pair (fun h ↦ Bool.false_ne_true (h1.symm.trans (by rw [h, h2])))
  · simp only [matchingFinpartition, Finset.mem_image, Finset.mem_univ, true_and] at hxy
    obtain ⟨r, hr⟩ := hxy
    have h1 := (Finset.mem_filter.mp (eP r).2).2
    have h2 := (Finset.mem_filter.mp (eQ (σ.symm r)).2).2
    have hne_pq : (eP r).1 ≠ (eQ (σ.symm r)).1 :=
      fun h ↦ Bool.false_ne_true (h1.symm.trans (by rw [h, h2]))
    have hne_xy : x ≠ y := fun h ↦ by
      have hc : ({x, y} : Finset (Fin k)).card = 2 := by rw [← hr, Finset.card_pair hne_pq]
      subst h; simp at hc
    have hx : x ∈ ({(eP r).1, (eQ (σ.symm r)).1} : Finset (Fin k)) := by rw [hr]; simp
    have hy : y ∈ ({(eP r).1, (eQ (σ.symm r)).1} : Finset (Fin k)) := by rw [hr]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne_xy
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
    · exact absurd rfl hne_xy

private theorem classicalPartVec_matchingFinpartition {N k p : ℕ} {c : Fin k → Bool}
    (eP : Fin p ≃ ↥(Finset.univ.filter fun t : Fin k ↦ c t = false))
    (eQ : Fin p ≃ ↥(Finset.univ.filter fun t : Fin k ↦ c t = true))
    (σ : Equiv.Perm (Fin p)) (i : Fin k → Fin N) :
    classicalPartVec N (matchingFinpartition eP eQ σ) i =
      if ∀ r : Fin p, i (eP r).1 = i (eQ (σ.symm r)).1 then 1 else 0 := by
  rw [classicalPartVec_eq_prod_blockDelta]
  by_cases h : ∀ r : Fin p, i (eP r).1 = i (eQ (σ.symm r)).1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    have hprod : ∏ B ∈ (matchingFinpartition eP eQ σ).parts, blockDelta B i = 1 :=
      Finset.prod_eq_one fun B hB ↦ by
        simp only [matchingFinpartition, Finset.mem_image, Finset.mem_univ, true_and] at hB
        obtain ⟨r, rfl⟩ := hB
        rw [blockDelta_pair, ite_eq_left_iff.mpr (fun hn ↦ absurd (h r) hn)]
    simp [hprod]
  · rw [ite_eq_right_iff.mpr (fun hk ↦ absurd hk h)]
    push Not at h; obtain ⟨r, hr⟩ := h
    have hmem : ({(eP r).1, (eQ (σ.symm r)).1} : Finset (Fin k)) ∈
        (matchingFinpartition eP eQ σ).parts := by simp [matchingFinpartition]
    rw [Finset.prod_eq_zero hmem
      (by rw [blockDelta_pair, ite_eq_right_iff.mpr (fun hk ↦ absurd hk hr)])]; simp

/-- Every $U_N$-invariant tensor in `EuclideanSpace ℂ (Fin k → Fin N)` with coloring
`c : Fin k → Bool` lies in the complex linear span of the partition vectors indexed by
bipartite pairings compatible with `c`. -/
theorem mem_span_matchingPairings_of_unitaryGroup_invariant (N k : ℕ) (c : Fin k → Bool)
    (ξ : EuclideanSpace ℂ (Fin k → Fin N))
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (i : Fin k → Fin N),
      (∑ j : Fin k → Fin N, ξ j *
        ∏ t : Fin k, if c t then star (U.1 (i t) (j t)) else U.1 (i t) (j t)) = ξ i) :
    ξ ∈ Submodule.span ℂ
      (classicalPartVec N ''
        {π : Finpartition (Finset.univ : Finset (Fin k)) | π.IsBipartitePairing c}) := by
  classical
  let P : Finset (Fin k) := Finset.univ.filter fun t ↦ c t = false
  let Q : Finset (Fin k) := Finset.univ.filter fun t ↦ c t = true
  have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun t htP htQ ↦ by
    have h1 := (Finset.mem_filter.mp htP).2; have h2 := (Finset.mem_filter.mp htQ).2
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hPQ_union : P ∪ Q = Finset.univ := by
    ext t; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases c t <;> simp
  by_cases hcard : P.card ≠ Q.card
  · have hd_ne : ((P.card : ℤ) - (Q.card : ℤ) : ℝ) ≠ 0 := fun h0 ↦
      hcard (by exact_mod_cast sub_eq_zero.mp h0)
    let θ : ℝ := Real.pi / ((P.card : ℤ) - (Q.card : ℤ) : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hζ_star : star ζ = Complex.exp (-(Complex.I * (θ : ℂ))) := by
      simp [ζ, ← Complex.exp_conj]
    have hζ_mul : star ζ * ζ = 1 := by rw [hζ_star, ← Complex.exp_add]; simp
    let Umat : Matrix (Fin N) (Fin N) ℂ := ζ • (1 : Matrix (Fin N) (Fin N) ℂ)
    have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      change Umatᴴ * Umat = 1
      simp only [Umat, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm,
        mul_one]
      rw [hζ_mul, one_smul]
    have hξ0 : ξ = 0 := by
      ext i
      have hi := hinv ⟨Umat, hU_mem⟩ i
      have hsum :
          (∑ j : Fin k → Fin N, ξ j *
            ∏ t : Fin k, if c t then star (Umat (i t) (j t)) else Umat (i t) (j t)) =
          ξ i * (ζ ^ P.card * (star ζ) ^ Q.card) := by
        rw [Finset.sum_eq_single i]
        · congr 1
          rw [← hPQ_union, Finset.prod_union hPQ_disj]
          have hp : ∏ t ∈ P, (if c t then star (Umat (i t) (i t)) else Umat (i t) (i t)) =
              ζ ^ P.card := by
            rw [Finset.prod_congr rfl (g := fun _ ↦ ζ) fun t ht ↦ by
              simp [(Finset.mem_filter.mp ht).2, Umat], Finset.prod_const]
          have hq : ∏ t ∈ Q, (if c t then star (Umat (i t) (i t)) else Umat (i t) (i t)) =
              (star ζ) ^ Q.card := by
            rw [Finset.prod_congr rfl (g := fun _ ↦ star ζ) fun t ht ↦ by
              simp [(Finset.mem_filter.mp ht).2, Umat], Finset.prod_const]
          rw [hp, hq]
        · intro j _ hji
          obtain ⟨t, ht⟩ := Function.ne_iff.mp hji
          have hzero :
              (∏ s : Fin k, if c s then star (Umat (i s) (j s)) else Umat (i s) (j s)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) (by cases c t <;> simp [Umat, Ne.symm ht])
          rw [hzero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpow : ζ ^ P.card * (star ζ) ^ Q.card = -1 := by
        rw [hζ_star, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        have hexp :
            (P.card : ℂ) * (Complex.I * (θ : ℂ)) + (Q.card : ℂ) * -(Complex.I * (θ : ℂ)) =
              Complex.I * (Real.pi : ℂ) := by
          have hd_ne' : ((P.card : ℂ) - (Q.card : ℂ)) ≠ 0 := by exact_mod_cast hd_ne
          have hθ : (θ : ℂ) = (Real.pi : ℂ) / ((P.card : ℂ) - (Q.card : ℂ)) := by
            simp only [θ]; push_cast; rfl
          rw [hθ]; field_simp [hd_ne']; ring
        rw [hexp, mul_comm Complex.I, Complex.exp_pi_mul_I]
      rw [hsum, hpow] at hi
      have h2 : (2 : ℂ) * ξ i = 0 := by linear_combination -hi
      simpa using (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hξ0]; exact Submodule.zero_mem _
  · push Not at hcard
    set p : ℕ := P.card with hp_def
    have hQ_card : Q.card = p := hcard.symm
    let eP : Fin p ≃ ↥P := (Finset.equivFin P).symm
    let eQ : Fin p ≃ ↥Q :=
      (Equiv.cast (congrArg Fin hQ_card.symm)).trans (Finset.equivFin Q).symm
    let split : (Fin k → Fin N) ≃ (Fin p → Fin N) × (Fin p → Fin N) :=
      { toFun := fun i ↦ (fun r ↦ i (eP r).1, fun r ↦ i (eQ r).1)
        invFun := fun ab t ↦
          if ht : c t = false then ab.1 (eP.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
          else ab.2 (eQ.symm ⟨t, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false ht⟩⟩)
        left_inv := fun i ↦ funext fun t ↦ by by_cases ht : c t = false <;> simp [ht]
        right_inv := fun ⟨a, b⟩ ↦ by
          ext r
          · simp [(Finset.mem_filter.mp (eP r).2).2]
          · simp [(Finset.mem_filter.mp (eQ r).2).2] }
    let M : Matrix (Fin p → Fin N) (Fin p → Fin N) ℂ := fun a b ↦ ξ (split.symm (a, b))
    have hM_comm : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        U.1.kroneckerPower (Fin p) * M = M * U.1.kroneckerPower (Fin p) := by
      intro U
      have hconj : U.1.kroneckerPower (Fin p) * M * (U.1ᴴ).kroneckerPower (Fin p) = M := by
        ext a b
        have hi := hinv U (split.symm (a, b))
        rw [← Fintype.sum_equiv split.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type] at hi
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
        change _ = ξ (split.symm (a, b))
        rw [← hi, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [← hPQ_union, Finset.prod_union hPQ_disj]
        have hP_prod :
            ∏ t ∈ P, (if c t then star (U.1 (split.symm (a, b) t) (split.symm (a', b') t))
              else U.1 (split.symm (a, b) t) (split.symm (a', b') t)) =
              U.1.kroneckerPower (Fin p) a a' := by
          rw [Matrix.kroneckerPower_apply, ← Finset.prod_attach P]
          refine (Fintype.prod_equiv eP _ _ fun r ↦ ?_).symm
          have ha : split.symm (a, b) (eP r).1 = a r :=
            congrArg (fun x ↦ x.1 r) (split.apply_symm_apply (a, b))
          have ha' : split.symm (a', b') (eP r).1 = a' r :=
            congrArg (fun x ↦ x.1 r) (split.apply_symm_apply (a', b'))
          simp [(Finset.mem_filter.mp (eP r).2).2, ha, ha']
        have hQ_prod :
            ∏ t ∈ Q, (if c t then star (U.1 (split.symm (a, b) t) (split.symm (a', b') t))
              else U.1 (split.symm (a, b) t) (split.symm (a', b') t)) =
              (U.1ᴴ).kroneckerPower (Fin p) b' b := by
          rw [Matrix.kroneckerPower_apply, ← Finset.prod_attach Q]
          refine (Fintype.prod_equiv eQ _ _ fun r ↦ ?_).symm
          have hb : split.symm (a, b) (eQ r).1 = b r :=
            congrArg (fun x ↦ x.2 r) (split.apply_symm_apply (a, b))
          have hb' : split.symm (a', b') (eQ r).1 = b' r :=
            congrArg (fun x ↦ x.2 r) (split.apply_symm_apply (a', b'))
          simp [(Finset.mem_filter.mp (eQ r).2).2, hb, hb', Matrix.conjTranspose_apply]
        rw [hP_prod, hQ_prod]; simp only [M]; ring
      have hU_mul : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').1 U.2
      calc
        U.1.kroneckerPower (Fin p) * M
            = U.1.kroneckerPower (Fin p) * M *
                ((U.1ᴴ).kroneckerPower (Fin p) * U.1.kroneckerPower (Fin p)) := by
              rw [← Matrix.kroneckerPower_mul, hU_mul, Matrix.kroneckerPower_one, mul_one]
        _ = (U.1.kroneckerPower (Fin p) * M * (U.1ᴴ).kroneckerPower (Fin p)) *
              U.1.kroneckerPower (Fin p) := by simp [Matrix.mul_assoc]
        _ = M * U.1.kroneckerPower (Fin p) := by rw [hconj]
    let b := TauCeti.tensorPowerBasis ℂ N p
    let T : Module.End ℂ (⨂[ℂ] _ : Fin p, Fin N → ℂ) := Matrix.toLin b b M
    have hT_intertwine_U :
        Representation.IsIntertwiningMap
          ((TauCeti.tensorPowerRep ℂ N p).comp
            (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))
          ((TauCeti.tensorPowerRep ℂ N p).comp Unitary.toUnits) T := by
      refine ⟨fun U v ↦ LinearMap.congr_fun
        (f := T ∘ₗ TauCeti.tensorPowerRep ℂ N p (Unitary.toUnits U))
        (g := TauCeti.tensorPowerRep ℂ N p (Unitary.toUnits U) ∘ₗ T) ?_ v⟩
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
        LinearMap.toMatrix_toLin b b M, Representation.tensorPower_apply, TauCeti.stdRep_apply]
      dsimp only [b]
      rw [Matrix.toMatrix_piTensorProductMap_tensorPowerBasis (R := ℂ) (d :=
        p) (Unitary.toUnits U).1]
      exact (hM_comm U).symm
    have hT_intertwine_GL :
        Representation.IsIntertwiningMap
          (TauCeti.tensorPowerRep ℂ N p) (TauCeti.tensorPowerRep ℂ N p) T :=
      (TauCeti.isPolynomialRep_tensorPowerRep (n := N) (d := p)).isRationalRep
        |>.isIntertwiningMap_of_comp_toUnits
          (TauCeti.isPolynomialRep_tensorPowerRep (n := N) (d := p)).isRationalRep hT_intertwine_U
    have : NeZero (p.factorial : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)⟩
    have hT_mem : T ∈ (TauCeti.permTensorActionAlgHom ℂ N p).range :=
      (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep T).mpr
        (fun g ↦ LinearMap.ext fun v ↦ hT_intertwine_GL.isIntertwining g v)
    obtain ⟨x, hx⟩ := hT_mem
    change (TauCeti.permTensorActionAlgHom ℂ N p) x = T at hx
    have hξ_eq : ξ = ∑ σ : Equiv.Perm (Fin p),
        x.coeff σ • classicalPartVec N (matchingFinpartition eP eQ σ) := by
      ext i
      have hEntry : M (split i).1 (split i).2 =
          ∑ σ : Equiv.Perm (Fin p), x.coeff σ *
            (if ∀ r : Fin p, (split i).1 r = (split i).2 (σ.symm r) then 1 else 0) := by
        have hmat : M = LinearMap.toMatrix b b
            (∑ σ : Equiv.Perm (Fin p), x.coeff σ • TauCeti.permTensorAction ℂ N p σ) := by
          rw [← TauCeti.permTensorActionAlgHom_eq_sum, hx]
          exact (LinearMap.toMatrix_toLin b b M).symm
        rw [hmat, map_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_smul, Matrix.smul_apply, smul_eq_mul]
        congr 1
        rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis,
          Module.Basis.repr_self, Finsupp.single_apply]
        congr 1
        exact propext ⟨fun h r ↦ (congrFun h r).symm, fun h ↦ funext fun r ↦ (h r).symm⟩
      have hM_i : M (split i).1 (split i).2 = ξ i := by simp [M]
      rw [← hM_i, hEntry]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [classicalPartVec_matchingFinpartition]; rfl
    rw [hξ_eq]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨matchingFinpartition eP eQ σ, matchingFinpartition_isBipartitePairing eP eQ σ, rfl⟩)

end PaperLib.CStarAlgebra
