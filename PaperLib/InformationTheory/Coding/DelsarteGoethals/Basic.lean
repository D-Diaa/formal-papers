module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Binary Delsarte–Goethals and Kerdock Codes: Definitions, Polarization, and Cardinality

This module constructs the binary Delsarte–Goethals codes $\mathcal{DG}(m, s)$ (Delsarte and
Goethals, *Alternating bilinear forms over $\mathrm{GF}(q)$*, J. Combin. Theory Ser. A 19 (1975),
26–50; Hergert, *On the Delsarte–Goethals codes and their formal duals*, Discrete Math. 83
(1990), 143–159) of length $2^m$ over $\mathbb{F}_2$ for even $m \ge 4$ and
$0 \le s \le m / 2 - 1$, indexed on the coordinate space
$\mathrm{GF}(2^{m-1}) \times \mathbb{Z}/2\mathbb{Z}$, together with their $s = 0$ Kerdock
specialization $\mathcal{K}(m) = \mathcal{DG}(m, 0)$, and proves their polarization radical
bound, injective parameterization, and exact cardinality under standard Lean axioms:

1. **Trace-quadratic forms, codewords, and nested hierarchy**:
   `InformationTheory.delsarteGoethalsQuadForm` defines the Kerdock trace-quadratic form
   $Q_u(x) = \sum_{i=0}^{(m-2)/2 - 1} \mathrm{Tr}((ux)(ux)^{2^{i+1}})$ on
   $K = \mathrm{GF}(2^{m-1})$, extending to `InformationTheory.delsarteGoethalsCodeword`,
   `InformationTheory.delsarteGoethalsCode`, and `InformationTheory.kerdockCode`.
2. **Difference bilinear form and symplectic radical bound**:
   `InformationTheory.delsarteGoethalsDiffBilinForm` captures the polarization
   `InformationTheory.delsarteGoethalsCodeword_add_polarize` of sums of two codewords, and
   linearized-polynomial root counting together with alternating-form radical parity yields
   `InformationTheory.finrank_ker_delsarteGoethalsDiffBilinForm_le` ($\le 2s$) and
   `InformationTheory.natCard_ker_delsarteGoethalsDiffBilinForm_le` ($\le 2^{2s}$).
3. **Injective parameterization and exact cardinality**:
   `InformationTheory.delsarteGoethalsCodeword_injective` proves that distinct parameter tuples
   $(u, c, a, d, b)$ produce distinct codewords whenever $m \ge 4$ is even and $s \le m / 2 - 1$,
   yielding `InformationTheory.delsarteGoethalsEncodingEquiv` and
   `InformationTheory.natCard_delsarteGoethalsCode` ($|\mathcal{DG}(m, s)| = 2^{s(m-1) + 2m}$).

## Main declarations

* `InformationTheory.delsarteGoethalsQuadForm`, `InformationTheory.delsarteGoethalsQuadForm_def`,
  `InformationTheory.delsarteGoethalsQuadForm_apply`,
  `InformationTheory.delsarteGoethalsCodeword`, `InformationTheory.delsarteGoethalsCodeword_def`,
  `InformationTheory.delsarteGoethalsCodeword_apply`.
* `InformationTheory.delsarteGoethalsCode`, `InformationTheory.delsarteGoethalsCode_def`,
  `InformationTheory.mem_delsarteGoethalsCode_iff`, `InformationTheory.kerdockCode`,
  `InformationTheory.kerdockCode_def`, `InformationTheory.mem_kerdockCode_iff`,
  `InformationTheory.natCard_delsarteGoethalsCoord`,
  `InformationTheory.zero_mem_delsarteGoethalsCode`,
  `InformationTheory.one_mem_delsarteGoethalsCode`, `InformationTheory.delsarteGoethalsCode_mono`.
* `InformationTheory.delsarteGoethalsDiffBilinForm`,
  `InformationTheory.delsarteGoethalsDiffBilinForm_def`,
  `InformationTheory.delsarteGoethalsDiffBilinForm_apply`,
  `InformationTheory.delsarteGoethalsCodeword_add_polarize`,
  `InformationTheory.finrank_ker_delsarteGoethalsDiffBilinForm_le`,
  `InformationTheory.natCard_ker_delsarteGoethalsDiffBilinForm_le`.
* `InformationTheory.delsarteGoethalsCodeword_injective`,
  `InformationTheory.delsarteGoethalsEncodingEquiv`,
  `InformationTheory.coe_delsarteGoethalsEncodingEquiv_apply`,
  `InformationTheory.natCard_delsarteGoethalsCode`, `InformationTheory.natCard_kerdockCode`,
  `InformationTheory.delsarteGoethalsCode_ssubset_of_lt`.
-/

public section

open Finset Function Polynomial

namespace InformationTheory

/-- Scoped `Fintype` instance on `GaloisField p n` for Hamming distance and weight calculations on
Galois-field coordinate spaces. -/
noncomputable scoped instance instFintypeGaloisField (p : ℕ) [Fact p.Prime]
    (n : ℕ) : Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-! ### Definitions and Basic Structural Properties -/

/-- The Kerdock trace-quadratic form
$Q_u(x) = \sum_{i=0}^{(m-2)/2 - 1} \mathrm{Tr}_{\mathrm{GF}(2^{m-1})/\mathbb{F}_2}
((ux)(ux)^{2^{i+1}})$ on $\mathrm{GF}(2^{m-1})$. -/
noncomputable def delsarteGoethalsQuadForm (m : ℕ) (u x : GaloisField 2 (m - 1)) : ZMod 2 :=
  ∑ i ∈ Finset.range ((m - 2) / 2),
    Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((u * x) * (u * x) ^ (2 ^ (i + 1)))

theorem delsarteGoethalsQuadForm_def (m : ℕ) :
    delsarteGoethalsQuadForm m = fun u x ↦
      ∑ i ∈ Finset.range ((m - 2) / 2),
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((u * x) * (u * x) ^ (2 ^ (i + 1))) := by
  rfl

@[simp, grind =]
theorem delsarteGoethalsQuadForm_apply (m : ℕ) (u x : GaloisField 2 (m - 1)) :
    delsarteGoethalsQuadForm m u x =
      ∑ i ∈ Finset.range ((m - 2) / 2),
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((u * x) * (u * x) ^ (2 ^ (i + 1))) := by
  rfl

theorem delsarteGoethalsQuadForm_zero_left (m : ℕ) (x : GaloisField 2 (m - 1)) :
    delsarteGoethalsQuadForm m 0 x = 0 := by
  simp [delsarteGoethalsQuadForm_apply]

theorem delsarteGoethalsQuadForm_zero_right (m : ℕ) (u : GaloisField 2 (m - 1)) :
    delsarteGoethalsQuadForm m u 0 = 0 := by
  simp [delsarteGoethalsQuadForm_apply]

/-- The codeword of the binary Delsarte–Goethals code $\mathcal{DG}(m, s)$ indexed by parameters
$(u, c, a, d, b) \in K \times K^s \times K \times \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ on the coordinate space $K \times \mathbb{Z}/2\mathbb{Z}$, where
$K = \mathrm{GF}(2^{m-1})$. -/
noncomputable def delsarteGoethalsCodeword (m s : ℕ) (u : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) (a : GaloisField 2 (m - 1)) (d b : ZMod 2) :
    GaloisField 2 (m - 1) × ZMod 2 → ZMod 2 :=
  fun p ↦
    delsarteGoethalsQuadForm m u p.1 +
      (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u * p.1) + d) * p.2 +
      (∑ j : Fin s,
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (c j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
      Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * p.1) + b

theorem delsarteGoethalsCodeword_def (m s : ℕ) :
    delsarteGoethalsCodeword m s = fun u c a d b p ↦
      delsarteGoethalsQuadForm m u p.1 +
        (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u * p.1) + d) * p.2 +
        (∑ j : Fin s,
           Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (c j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * p.1) + b := by
  rfl

@[simp, grind =]
theorem delsarteGoethalsCodeword_apply (m s : ℕ) (u : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) (a : GaloisField 2 (m - 1)) (d b : ZMod 2)
    (p : GaloisField 2 (m - 1) × ZMod 2) :
    delsarteGoethalsCodeword m s u c a d b p =
      delsarteGoethalsQuadForm m u p.1 +
        (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u * p.1) + d) * p.2 +
        (∑ j : Fin s,
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (c j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * p.1) + b := by
  rfl

/-- The binary Delsarte–Goethals code $\mathcal{DG}(m, s)$ of length $2^m$ on
$\mathrm{GF}(2^{m-1}) \times \mathbb{Z}/2\mathbb{Z}$. -/
def delsarteGoethalsCode (m s : ℕ) : Set (GaloisField 2 (m - 1) × ZMod 2 → ZMod 2) :=
  {w | ∃ (u : GaloisField 2 (m - 1)) (c : Fin s → GaloisField 2 (m - 1))
    (a : GaloisField 2 (m - 1)) (d b : ZMod 2),
    delsarteGoethalsCodeword m s u c a d b = w}

theorem delsarteGoethalsCode_def (m s : ℕ) :
    delsarteGoethalsCode m s =
      {w | ∃ (u : GaloisField 2 (m - 1)) (c : Fin s → GaloisField 2 (m - 1))
        (a : GaloisField 2 (m - 1)) (d b : ZMod 2),
        delsarteGoethalsCodeword m s u c a d b = w} := by
  rfl

@[simp, grind =]
theorem mem_delsarteGoethalsCode_iff {m s : ℕ} {w : GaloisField 2 (m - 1) × ZMod 2 → ZMod 2} :
    w ∈ delsarteGoethalsCode m s ↔
      ∃ (u : GaloisField 2 (m - 1)) (c : Fin s → GaloisField 2 (m - 1))
        (a : GaloisField 2 (m - 1)) (d b : ZMod 2),
        delsarteGoethalsCodeword m s u c a d b = w := by
  rfl

/-- The binary Kerdock code $\mathcal{K}(m) = \mathcal{DG}(m, 0)$ of length $2^m$ on
$\mathrm{GF}(2^{m-1}) \times \mathbb{Z}/2\mathbb{Z}$. -/
def kerdockCode (m : ℕ) : Set (GaloisField 2 (m - 1) × ZMod 2 → ZMod 2) :=
  delsarteGoethalsCode m 0

theorem kerdockCode_def (m : ℕ) : kerdockCode m = delsarteGoethalsCode m 0 := by
  rfl

@[simp, grind =]
theorem mem_kerdockCode_iff {m : ℕ} {w : GaloisField 2 (m - 1) × ZMod 2 → ZMod 2} :
    w ∈ kerdockCode m ↔ w ∈ delsarteGoethalsCode m 0 := by
  rfl

/-- The coordinate index set $\mathrm{GF}(2^{m-1}) \times \mathbb{Z}/2\mathbb{Z}$ of
$\mathcal{DG}(m, s)$ has cardinality $2^m$ for every $m \ge 2$. -/
theorem natCard_delsarteGoethalsCoord {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (GaloisField 2 (m - 1) × ZMod 2) = 2 ^ m := by
  have hm1 : m - 1 ≠ 0 := by omega
  rw [Nat.card_prod, GaloisField.card 2 (m - 1) hm1, Nat.card_zmod, ← pow_succ]
  congr 1
  omega

/-- The all-zero word belongs to $\mathcal{DG}(m, s)$. -/
theorem zero_mem_delsarteGoethalsCode (m s : ℕ) : 0 ∈ delsarteGoethalsCode m s :=
  ⟨0, 0, 0, 0, 0, by ext p; simp⟩

/-- The all-ones word belongs to $\mathcal{DG}(m, s)$. -/
theorem one_mem_delsarteGoethalsCode (m s : ℕ) : 1 ∈ delsarteGoethalsCode m s :=
  ⟨0, 0, 0, 0, 1, by ext p; simp⟩

/-- The Delsarte–Goethals codes form an increasing chain $\mathcal{DG}(m, s_1) \subseteq
\mathcal{DG}(m, s_2)$ for $s_1 \le s_2$. -/
theorem delsarteGoethalsCode_mono (m : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    delsarteGoethalsCode m s₁ ⊆ delsarteGoethalsCode m s₂ := by
  rintro _ ⟨u, c, a, d, b, rfl⟩
  let c' : Fin s₂ → GaloisField 2 (m - 1) := fun j ↦
    if hj : j.1 < s₁ then c ⟨j.1, hj⟩ else 0
  refine ⟨u, c', a, d, b, ?_⟩
  ext p
  have hsum : (∑ j : Fin s₂, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c' j * p.1 ^ (2 ^ (j.1 + 1) + 1))) =
      ∑ j : Fin s₁, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c j * p.1 ^ (2 ^ (j.1 + 1) + 1)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hs)))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c', j.2]
    · intro j _ hj
      have hj' : ¬ j.1 < s₁ := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [c', hj']
  simp only [delsarteGoethalsCodeword_apply, hsum]

/-! ### Characteristic-Two Field Trace and Symplectic Helpers -/

private lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  rcases r with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)))

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert h
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

private lemma gf_add_self {n : ℕ} (x : GaloisField 2 n) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private lemma gf_eq_of_add_eq_zero {n : ℕ} {x y : GaloisField 2 n} (h : x + y = 0) : x = y := by
  simpa [add_assoc, gf_add_self] using congrArg (· + y) h

private lemma gf_add_pow_two_pow {n : ℕ} (x y : GaloisField 2 n) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) :=
  add_pow_char_pow x y 2 k

private lemma gf_add_sq {n : ℕ} (x y : GaloisField 2 n) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  simpa only [pow_one] using gf_add_pow_two_pow x y 1

private lemma gf_sum_pow_two_pow {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GaloisField 2 n) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (by positivity)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gf_add_pow_two_pow, ih]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma poly_eval_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma pow_two_pow_card {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    x ^ (2 ^ n) = x := by
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn]
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_two_pow_add_card {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) (k : ℕ) :
    x ^ (2 ^ (n + k)) = x ^ (2 ^ k) := by
  rw [pow_add, pow_mul, pow_two_pow_card hn]

private lemma algebraMap_trace_eq_sum_pow {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x) =
      ∑ i ∈ Finset.range n, x ^ (2 ^ i) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (GaloisField 2 n) x,
    GaloisField.finrank 2 hn, Nat.card_zmod]

private lemma trace_sq {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 n) x := by
  apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
  rw [algebraMap_trace_eq_sum_pow hn, algebraMap_trace_eq_sum_pow hn]
  have hpow : ∑ i ∈ Finset.range n, (x ^ 2) ^ (2 ^ i) =
      ∑ i ∈ Finset.range n, x ^ (2 ^ (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ']
  rw [hpow]
  have h1 := Finset.sum_range_succ' (fun i ↦ x ^ (2 ^ i)) n
  have h2 := Finset.sum_range_succ (fun i ↦ x ^ (2 ^ i)) n
  rw [pow_zero, pow_one] at h1
  rw [pow_two_pow_card hn] at h2
  exact add_right_cancel (h1.symm.trans h2)

private lemma trace_pow_two_pow {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) (k : ℕ) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ (2 ^ k)) =
      Algebra.trace (ZMod 2) (GaloisField 2 n) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_sq hn, ih]

private lemma eq_zero_of_forall_trace_mul_eq_zero {n : ℕ} (hn : n ≠ 0) {u : GaloisField 2 n}
    (h : ∀ x : GaloisField 2 n, Algebra.trace (ZMod 2) (GaloisField 2 n) (u * x) = 0) :
    u = 0 := by
  classical
  by_contra hu
  let K := GaloisField 2 n
  have htr0 : ∀ y : K, Algebra.trace (ZMod 2) K y = 0 := fun y ↦ by
    have := h (u⁻¹ * y)
    rwa [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at this
  let P : K[X] := ∑ i ∈ Finset.range n, (Polynomial.X : K[X]) ^ (2 ^ i)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun Q : K[X] ↦ Q.coeff 1) h0
    simp only [P, poly_coeff_sum, coeff_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp at hc
    · intro i _ hi0
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (by
        have := Nat.pow_right_injective (by omega : 1 < 2) (heq.symm.trans (pow_zero 2).symm)
        omega) hi0
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)) hmem
  have hP_deg : P.natDegree ≤ 2 ^ (n - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by simp only [Finset.mem_range] at hi; omega)
  have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := fun y _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, poly_eval_sum, eval_pow, eval_X]
    rw [← algebraMap_trace_eq_sum_pow hn y, htr0 y, map_zero]
  have hcard_le : Fintype.card K ≤ 2 ^ (n - 1) :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
  have hcard : Fintype.card K = 2 ^ n :=
    (Fintype.card_eq_nat_card).trans (GaloisField.card 2 n hn)
  rw [hcard] at hcard_le
  exact absurd hcard_le (not_le_of_gt (Nat.pow_lt_pow_right (by omega) (by omega)))

private lemma isAlt_of_polarization {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : V → ZMod 2} {B : LinearMap.BilinForm (ZMod 2) V}
    (hpol : ∀ v w : V, f (v + w) + f v + f w + f 0 = B v w) :
    B.IsAlt := by
  intro v
  have hv2 : v + v = 0 := by
    calc
      v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by simp
      _ = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
      _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  have h := hpol v v
  rw [hv2] at h
  calc
    B v v = f 0 + f v + f v + f 0 := h.symm
    _ = (f 0 + f 0) + (f v + f v) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

private lemma even_finrank_ker_of_isAlt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hV : Even (Module.finrank (ZMod 2) V))
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) :
    Even (Module.finrank (ZMod 2) (LinearMap.ker B)) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  have hnd := LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker hB.isRefl hW.symm
  have hEvenW : Even (Module.finrank (ZMod 2) W) :=
    LinearMap.BilinForm.IsAlt.even_finrank (fun x : W ↦ hB x) hnd
  have hsum := Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨k₁, hk₁⟩ := hV
  obtain ⟨k₂, hk₂⟩ := hEvenW
  exact ⟨k₁ - k₂, by omega⟩

/-! ### Polarization and Symplectic Radical Bounds on $\mathrm{GF}(2^{m-1}) \times \mathbb{F}_2$ -/

private lemma delsarteGoethalsQuadForm_polarize {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (u x y : GaloisField 2 (m - 1)) :
    delsarteGoethalsQuadForm m u (x + y) + delsarteGoethalsQuadForm m u x +
        delsarteGoethalsQuadForm m u y =
      Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((u * x) * (u * y)) +
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u * x) *
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u * y) := by
  obtain ⟨t, ht_eq⟩ := hm
  have ht : 2 ≤ t := by omega
  have hn : m - 1 ≠ 0 := by omega
  have hrange : (m - 2) / 2 = t - 1 := by omega
  simp only [delsarteGoethalsQuadForm_apply, hrange]
  let K := GaloisField 2 (m - 1)
  let tr := Algebra.trace (ZMod 2) K
  let X := u * x
  let Y := u * y
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ Finset.range (t - 1),
      tr ((u * (x + y)) * (u * (x + y)) ^ (2 ^ (i + 1))) +
        tr (X * X ^ (2 ^ (i + 1))) + tr (Y * Y ^ (2 ^ (i + 1))) =
      tr (X * Y ^ (2 ^ (i + 1)) + X * Y ^ (2 ^ (m - 2 - i))) := by
    intro i hi
    have hi_lt : i < t - 1 := Finset.mem_range.mp hi
    rw [← map_add, ← map_add]
    have hexp : (u * (x + y)) * (u * (x + y)) ^ (2 ^ (i + 1)) +
        X * X ^ (2 ^ (i + 1)) + Y * Y ^ (2 ^ (i + 1)) =
        X * Y ^ (2 ^ (i + 1)) + Y * X ^ (2 ^ (i + 1)) := by
      have hpow : (X + Y) ^ (2 ^ (i + 1)) = X ^ (2 ^ (i + 1)) + Y ^ (2 ^ (i + 1)) :=
        gf_add_pow_two_pow X Y (i + 1)
      rw [show u * (x + y) = X + Y from mul_add u x y, hpow]
      calc
        (X + Y) * (X ^ (2 ^ (i + 1)) + Y ^ (2 ^ (i + 1))) +
            X * X ^ (2 ^ (i + 1)) + Y * Y ^ (2 ^ (i + 1)) =
          (X * X ^ (2 ^ (i + 1)) + X * X ^ (2 ^ (i + 1))) +
            (Y * Y ^ (2 ^ (i + 1)) + Y * Y ^ (2 ^ (i + 1))) +
            (X * Y ^ (2 ^ (i + 1)) + Y * X ^ (2 ^ (i + 1))) := by ring
        _ = X * Y ^ (2 ^ (i + 1)) + Y * X ^ (2 ^ (i + 1)) := by
          rw [gf_add_self, gf_add_self, add_zero, zero_add]
    rw [hexp, map_add, map_add]
    congr 1
    rw [← trace_pow_two_pow hn (Y * X ^ (2 ^ (i + 1))) (m - 2 - i)]
    congr 1
    rw [mul_pow, ← pow_mul, ← pow_add]
    have hexp_n : (i + 1) + (m - 2 - i) = m - 1 := by omega
    rw [hexp_n, pow_two_pow_card hn X, mul_comm]
  trans (∑ i ∈ Finset.range (t - 1), tr (X * Y ^ (2 ^ (i + 1)) + X * Y ^ (2 ^ (m - 2 - i))))
  · exact Finset.sum_congr rfl hterm
  rw [← map_sum]
  have hsum_split : (∑ i ∈ Finset.range (t - 1),
      (X * Y ^ (2 ^ (i + 1)) + X * Y ^ (2 ^ (m - 2 - i)))) =
      X * (∑ k ∈ Finset.Ico 1 (m - 1), Y ^ (2 ^ k)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    have h1 : (∑ i ∈ Finset.range (t - 1), Y ^ (2 ^ (i + 1))) =
        ∑ k ∈ Finset.Ico 1 t, Y ^ (2 ^ k) :=
      Finset.sum_nbij (· + 1)
        (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Set.mem_image, Finset.mem_Ico, Finset.mem_range] at hk ⊢
          exact ⟨k - 1, by omega, by omega⟩)
        fun _ _ ↦ rfl
    have h2 : (∑ i ∈ Finset.range (t - 1), Y ^ (2 ^ (m - 2 - i))) =
        ∑ k ∈ Finset.Ico t (m - 1), Y ^ (2 ^ k) :=
      Finset.sum_nbij (m - 2 - ·)
        (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
          dsimp at h; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Set.mem_image, Finset.mem_Ico, Finset.mem_range] at hk ⊢
          exact ⟨m - 2 - k, by omega, by omega⟩)
        fun _ _ ↦ rfl
    rw [h1, h2, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have htrY : ∑ k ∈ Finset.Ico 1 (m - 1), Y ^ (2 ^ k) =
      Y + algebraMap (ZMod 2) K (tr Y) := by
    have hall := algebraMap_trace_eq_sum_pow hn Y
    have hconsec := Finset.sum_Ico_consecutive (fun k ↦ Y ^ (2 ^ k))
      (Nat.zero_le 1) (by omega : 1 ≤ m - 1)
    simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, pow_zero,
      pow_one] at hconsec
    have htr_sum : algebraMap (ZMod 2) K (tr Y) =
        Y + ∑ k ∈ Finset.Ico 1 (m - 1), Y ^ (2 ^ k) := by
      simpa [Finset.range_eq_Ico] using hall.trans hconsec.symm
    calc
      ∑ k ∈ Finset.Ico 1 (m - 1), Y ^ (2 ^ k) =
          (Y + Y) + ∑ k ∈ Finset.Ico 1 (m - 1), Y ^ (2 ^ k) := by rw [gf_add_self, zero_add]
      _ = Y + (Y + ∑ k ∈ Finset.Ico 1 (m - 1), Y ^ (2 ^ k)) := add_assoc _ _ _
      _ = Y + algebraMap (ZMod 2) K (tr Y) := by rw [htr_sum]
  rw [hsum_split, htrY, mul_add, map_add]
  congr 1
  rw [mul_comm X, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The alternating bilinear form on $\mathrm{GF}(2^{m-1}) \times \mathbb{Z}/2\mathbb{Z}$
associated with the polarization of the sum of two Delsarte–Goethals codewords having quadratic
parameters $(u_1, u_2)$ and difference monomial coefficients $c = c_1 + c_2$. -/
noncomputable def delsarteGoethalsDiffBilinForm (m s : ℕ) (u₁ u₂ : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) :
    LinearMap.BilinForm (ZMod 2) (GaloisField 2 (m - 1) × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2)
    (fun p q ↦
      let tr := Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
      tr ((u₁ * p.1) * (u₁ * q.1)) + tr (u₁ * p.1) * tr (u₁ * q.1) +
        tr ((u₂ * p.1) * (u₂ * q.1)) + tr (u₂ * p.1) * tr (u₂ * q.1) +
        tr ((u₁ + u₂) * p.1) * q.2 + tr ((u₁ + u₂) * q.1) * p.2 +
        ∑ j : Fin s, tr (c j * (p.1 ^ (2 ^ (j.1 + 1)) * q.1 + p.1 * q.1 ^ (2 ^ (j.1 + 1)))))
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]
      have hpow : ∀ j : Fin s, (p₁.1 + p₂.1) ^ (2 ^ (j.1 + 1)) =
          p₁.1 ^ (2 ^ (j.1 + 1)) + p₂.1 ^ (2 ^ (j.1 + 1)) :=
        fun j ↦ gf_add_pow_two_pow _ _ (j.1 + 1)
      simp_rw [hpow, add_mul, mul_add, map_add, Finset.sum_add_distrib]
      ring)
    (fun r p q ↦ by
      rcases zmod2_cases r with rfl | rfl
      · have h0 : ∀ j : Fin s, (0 : GaloisField 2 (m - 1)) ^ (2 ^ (j.1 + 1)) = 0 :=
          fun _ ↦ zero_pow (by positivity)
        simp [h0]
      · simp)
    (fun p q₁ q₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]
      have hpow : ∀ j : Fin s, (q₁.1 + q₂.1) ^ (2 ^ (j.1 + 1)) =
          q₁.1 ^ (2 ^ (j.1 + 1)) + q₂.1 ^ (2 ^ (j.1 + 1)) :=
        fun j ↦ gf_add_pow_two_pow _ _ (j.1 + 1)
      simp_rw [hpow, mul_add, map_add, Finset.sum_add_distrib]
      ring)
    (fun r p q ↦ by
      rcases zmod2_cases r with rfl | rfl
      · have h0 : ∀ j : Fin s, (0 : GaloisField 2 (m - 1)) ^ (2 ^ (j.1 + 1)) = 0 :=
          fun _ ↦ zero_pow (by positivity)
        simp [h0]
      · simp)

theorem delsarteGoethalsDiffBilinForm_def (m s : ℕ) (u₁ u₂ : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) :
    delsarteGoethalsDiffBilinForm m s u₁ u₂ c =
      LinearMap.mk₂ (ZMod 2)
        (fun p q ↦
          let tr := Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
          tr ((u₁ * p.1) * (u₁ * q.1)) + tr (u₁ * p.1) * tr (u₁ * q.1) +
            tr ((u₂ * p.1) * (u₂ * q.1)) + tr (u₂ * p.1) * tr (u₂ * q.1) +
            tr ((u₁ + u₂) * p.1) * q.2 + tr ((u₁ + u₂) * q.1) * p.2 +
            ∑ j : Fin s,
              tr (c j * (p.1 ^ (2 ^ (j.1 + 1)) * q.1 + p.1 * q.1 ^ (2 ^ (j.1 + 1)))))
        (fun p₁ p₂ q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]
          have hpow : ∀ j : Fin s, (p₁.1 + p₂.1) ^ (2 ^ (j.1 + 1)) =
              p₁.1 ^ (2 ^ (j.1 + 1)) + p₂.1 ^ (2 ^ (j.1 + 1)) :=
            fun j ↦ gf_add_pow_two_pow _ _ (j.1 + 1)
          simp_rw [hpow, add_mul, mul_add, map_add, Finset.sum_add_distrib]
          ring)
        (fun r p q ↦ by
          rcases zmod2_cases r with rfl | rfl
          · have h0 : ∀ j : Fin s, (0 : GaloisField 2 (m - 1)) ^ (2 ^ (j.1 + 1)) = 0 :=
              fun _ ↦ zero_pow (by positivity)
            simp [h0]
          · simp)
        (fun p q₁ q₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]
          have hpow : ∀ j : Fin s, (q₁.1 + q₂.1) ^ (2 ^ (j.1 + 1)) =
              q₁.1 ^ (2 ^ (j.1 + 1)) + q₂.1 ^ (2 ^ (j.1 + 1)) :=
            fun j ↦ gf_add_pow_two_pow _ _ (j.1 + 1)
          simp_rw [hpow, mul_add, map_add, Finset.sum_add_distrib]
          ring)
        (fun r p q ↦ by
          rcases zmod2_cases r with rfl | rfl
          · have h0 : ∀ j : Fin s, (0 : GaloisField 2 (m - 1)) ^ (2 ^ (j.1 + 1)) = 0 :=
              fun _ ↦ zero_pow (by positivity)
            simp [h0]
          · simp) := by
  rfl

@[simp]
theorem delsarteGoethalsDiffBilinForm_apply (m s : ℕ) (u₁ u₂ : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) (p q : GaloisField 2 (m - 1) × ZMod 2) :
    delsarteGoethalsDiffBilinForm m s u₁ u₂ c p q =
      let tr := Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
      tr ((u₁ * p.1) * (u₁ * q.1)) + tr (u₁ * p.1) * tr (u₁ * q.1) +
        tr ((u₂ * p.1) * (u₂ * q.1)) + tr (u₂ * p.1) * tr (u₂ * q.1) +
        tr ((u₁ + u₂) * p.1) * q.2 + tr ((u₁ + u₂) * q.1) * p.2 +
        ∑ j : Fin s, tr (c j * (p.1 ^ (2 ^ (j.1 + 1)) * q.1 + p.1 * q.1 ^ (2 ^ (j.1 + 1)))) := by
  rfl

/-- Polarization identity for the sum of two Delsarte–Goethals codewords whenever $m \ge 4$ is
even. -/
theorem delsarteGoethalsCodeword_add_polarize {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (u₁ u₂ : GaloisField 2 (m - 1)) (c₁ c₂ : Fin s → GaloisField 2 (m - 1))
    (a₁ a₂ : GaloisField 2 (m - 1)) (d₁ d₂ b₁ b₂ : ZMod 2)
    (p q : GaloisField 2 (m - 1) × ZMod 2) :
    let f := delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ +
      delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂
    f (p + q) + f p + f q + f 0 = delsarteGoethalsDiffBilinForm m s u₁ u₂ (c₁ + c₂) p q := by
  intro f
  have hpow0 : ∀ j : Fin s, (0 : GaloisField 2 (m - 1)) ^ (2 ^ (j.1 + 1) + 1) = 0 :=
    fun _ ↦ zero_pow (Nat.succ_ne_zero _)
  change (delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ (p + q) +
      delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂ (p + q)) +
    (delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ p +
      delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂ p) +
    (delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ q +
      delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂ q) +
    (delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ (0, 0) +
      delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂ (0, 0)) = _
  simp only [delsarteGoethalsCodeword_apply, Prod.fst_add, Prod.snd_add, hpow0,
    delsarteGoethalsQuadForm_zero_right, mul_zero, map_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  have hQ₁ := delsarteGoethalsQuadForm_polarize hm hm4 u₁ p.1 q.1
  have hQ₂ := delsarteGoethalsQuadForm_polarize hm hm4 u₂ p.1 q.1
  have hmon : ∀ (γ x y : GaloisField 2 (m - 1)) (k : ℕ),
      γ * (x + y) ^ (2 ^ k + 1) + γ * x ^ (2 ^ k + 1) + γ * y ^ (2 ^ k + 1) =
        γ * (x ^ (2 ^ k) * y + x * y ^ (2 ^ k)) := by
    intro γ x y k
    rw [pow_succ, pow_succ, pow_succ, gf_add_pow_two_pow x y k]
    calc
      γ * ((x ^ (2 ^ k) + y ^ (2 ^ k)) * (x + y)) +
          γ * (x ^ (2 ^ k) * x) + γ * (y ^ (2 ^ k) * y) =
        (γ * (x ^ (2 ^ k) * x) + γ * (x ^ (2 ^ k) * x)) +
          (γ * (y ^ (2 ^ k) * y) + γ * (y ^ (2 ^ k) * y)) +
          (γ * (x ^ (2 ^ k) * y + x * y ^ (2 ^ k))) := by ring
      _ = γ * (x ^ (2 ^ k) * y + x * y ^ (2 ^ k)) := by
        rw [gf_add_self, gf_add_self, add_zero, zero_add]
  have hc_sum : (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c₁ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))) +
      (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c₂ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))) +
      ((∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
      (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c₂ j * p.1 ^ (2 ^ (j.1 + 1) + 1)))) +
      ((∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c₁ j * q.1 ^ (2 ^ (j.1 + 1) + 1))) +
      (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        (c₂ j * q.1 ^ (2 ^ (j.1 + 1) + 1)))) =
      ∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
        ((c₁ + c₂) j * (p.1 ^ (2 ^ (j.1 + 1)) * q.1 + p.1 * q.1 ^ (2 ^ (j.1 + 1)))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply, ← map_add]
    congr 1
    have h1 := hmon (c₁ j) p.1 q.1 (j.1 + 1)
    have h2 := hmon (c₂ j) p.1 q.1 (j.1 + 1)
    calc
      c₁ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1) + c₂ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1) +
            (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1) + c₂ j * p.1 ^ (2 ^ (j.1 + 1) + 1)) +
          (c₁ j * q.1 ^ (2 ^ (j.1 + 1) + 1) + c₂ j * q.1 ^ (2 ^ (j.1 + 1) + 1)) =
        (c₁ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1) + c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1) +
            c₁ j * q.1 ^ (2 ^ (j.1 + 1) + 1)) +
          (c₂ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1) + c₂ j * p.1 ^ (2 ^ (j.1 + 1) + 1) +
            c₂ j * q.1 ^ (2 ^ (j.1 + 1) + 1)) := by ring
      _ = (c₁ j + c₂ j) * (p.1 ^ (2 ^ (j.1 + 1)) * q.1 + p.1 * q.1 ^ (2 ^ (j.1 + 1))) := by
        rw [h1, h2]; ring
  have hlin : ∀ (v : GaloisField 2 (m - 1)),
      Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (v * (p.1 + q.1)) =
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (v * p.1) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (v * q.1) :=
    fun v ↦ by rw [mul_add, map_add]
  have hrearr :
      ((delsarteGoethalsQuadForm m u₁ (p.1 + q.1) +
          (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₁ * (p.1 + q.1)) + d₁) *
            (p.2 + q.2) +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₁ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₁ * (p.1 + q.1)) + b₁) +
        (delsarteGoethalsQuadForm m u₂ (p.1 + q.1) +
          (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₂ * (p.1 + q.1)) + d₂) *
            (p.2 + q.2) +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₂ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₂ * (p.1 + q.1)) + b₂)) +
      ((delsarteGoethalsQuadForm m u₁ p.1 +
          (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₁ * p.1) + d₁) * p.2 +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₁ * p.1) + b₁) +
        (delsarteGoethalsQuadForm m u₂ p.1 +
          (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₂ * p.1) + d₂) * p.2 +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₂ j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₂ * p.1) + b₂)) +
      ((delsarteGoethalsQuadForm m u₁ q.1 +
          (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₁ * q.1) + d₁) * q.2 +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₁ j * q.1 ^ (2 ^ (j.1 + 1) + 1))) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₁ * q.1) + b₁) +
        (delsarteGoethalsQuadForm m u₂ q.1 +
          (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₂ * q.1) + d₂) * q.2 +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₂ j * q.1 ^ (2 ^ (j.1 + 1) + 1))) +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₂ * q.1) + b₂)) +
      (b₁ + b₂) =
      (delsarteGoethalsQuadForm m u₁ (p.1 + q.1) + delsarteGoethalsQuadForm m u₁ p.1 +
          delsarteGoethalsQuadForm m u₁ q.1) +
        (delsarteGoethalsQuadForm m u₂ (p.1 + q.1) + delsarteGoethalsQuadForm m u₂ p.1 +
          delsarteGoethalsQuadForm m u₂ q.1) +
        (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((u₁ + u₂) * p.1) * q.2 +
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((u₁ + u₂) * q.1) * p.2) +
        ((∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₁ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))) +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₂ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))) +
          ((∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₂ j * p.1 ^ (2 ^ (j.1 + 1) + 1)))) +
          ((∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₁ j * q.1 ^ (2 ^ (j.1 + 1) + 1))) +
          (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
            (c₂ j * q.1 ^ (2 ^ (j.1 + 1) + 1))))) := by
    simp only [add_mul, map_add, hlin]
    let tr := Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
    let S₁pq := ∑ j : Fin s, tr (c₁ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))
    let S₂pq := ∑ j : Fin s, tr (c₂ j * (p.1 + q.1) ^ (2 ^ (j.1 + 1) + 1))
    let S₁p := ∑ j : Fin s, tr (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1))
    let S₂p := ∑ j : Fin s, tr (c₂ j * p.1 ^ (2 ^ (j.1 + 1) + 1))
    let S₁q := ∑ j : Fin s, tr (c₁ j * q.1 ^ (2 ^ (j.1 + 1) + 1))
    let S₂q := ∑ j : Fin s, tr (c₂ j * q.1 ^ (2 ^ (j.1 + 1) + 1))
    calc
      _ = (delsarteGoethalsQuadForm m u₁ (p.1 + q.1) + delsarteGoethalsQuadForm m u₁ p.1 +
              delsarteGoethalsQuadForm m u₁ q.1) +
            (delsarteGoethalsQuadForm m u₂ (p.1 + q.1) + delsarteGoethalsQuadForm m u₂ p.1 +
              delsarteGoethalsQuadForm m u₂ q.1) +
            (tr (u₁ * p.1) * q.2 + tr (u₂ * p.1) * q.2 +
              (tr (u₁ * q.1) * p.2 + tr (u₂ * q.1) * p.2)) +
            (S₁pq + S₂pq + (S₁p + S₂p) + (S₁q + S₂q)) +
            ((tr (u₁ * p.1) * p.2 + tr (u₁ * p.1) * p.2) +
              (tr (u₁ * q.1) * q.2 + tr (u₁ * q.1) * q.2) +
              (d₁ * p.2 + d₁ * p.2) + (d₁ * q.2 + d₁ * q.2) +
              (tr (u₂ * p.1) * p.2 + tr (u₂ * p.1) * p.2) +
              (tr (u₂ * q.1) * q.2 + tr (u₂ * q.1) * q.2) +
              (d₂ * p.2 + d₂ * p.2) + (d₂ * q.2 + d₂ * q.2) +
              (tr (a₁ * p.1) + tr (a₁ * p.1)) + (tr (a₁ * q.1) + tr (a₁ * q.1)) +
              (tr (a₂ * p.1) + tr (a₂ * p.1)) + (tr (a₂ * q.1) + tr (a₂ * q.1)) +
              (b₁ + b₁) + (b₁ + b₁) + (b₂ + b₂) + (b₂ + b₂)) := by ring
      _ = _ := by
        simp only [zmod2_add_self, add_zero]
        dsimp only [tr, S₁pq, S₂pq, S₁p, S₂p, S₁q, S₂q]
  rw [hrearr, hQ₁, hQ₂, hc_sum]
  simp only [delsarteGoethalsDiffBilinForm_apply]
  ring

private noncomputable def dgKernelPoly (m s : ℕ) (u : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) (e : ZMod 2) : Polynomial (GaloisField 2 (m - 1)) :=
  (∑ j : Fin s, Polynomial.monomial (2 ^ (s + j.1 + 1)) ((c j) ^ (2 ^ s))) +
    Polynomial.monomial (2 ^ s) (u ^ (2 ^ (s + 1))) +
    (∑ j : Fin s,
      Polynomial.monomial (2 ^ (s - 1 - j.1)) ((c j) ^ (2 ^ (s - 1 - j.1)))) +
    Polynomial.C (algebraMap (ZMod 2) (GaloisField 2 (m - 1)) e * u ^ (2 ^ s))

private lemma dgKernelPoly_natDegree_le (m s : ℕ) (u : GaloisField 2 (m - 1))
    (c : Fin s → GaloisField 2 (m - 1)) (e : ZMod 2) :
    (dgKernelPoly m s u c e).natDegree ≤ 2 ^ (2 * s) := by
  dsimp only [dgKernelPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        exact (Polynomial.natDegree_monomial_le _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      · exact (Polynomial.natDegree_monomial_le _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      exact (Polynomial.natDegree_monomial_le _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le _

private lemma dgKernelPoly_ne_zero {m s : ℕ} {u : GaloisField 2 (m - 1)}
    {c : Fin s → GaloisField 2 (m - 1)} (huc : u ≠ 0 ∨ c ≠ 0) (e : ZMod 2) :
    dgKernelPoly m s u c e ≠ 0 := by
  by_cases hu : u ≠ 0
  · intro h0
    have hcoeff := congrArg (fun P ↦ P.coeff (2 ^ s)) h0
    simp only [dgKernelPoly, coeff_add, poly_coeff_sum, coeff_monomial, Finsupp.single_apply,
      coeff_C, coeff_zero] at hcoeff
    have hs1 : ∑ j : Fin s, (if 2 ^ (s + j.1 + 1) = 2 ^ s then (c j) ^ (2 ^ s) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
        have := Nat.pow_right_injective (by omega : 1 < 2) heq; omega
    have hs2 : ∑ j : Fin s,
        (if 2 ^ (s - 1 - j.1) = 2 ^ s then (c j) ^ (2 ^ (s - 1 - j.1)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
        have := Nat.pow_right_injective (by omega : 1 < 2) heq; have := j.2; omega
    have hC : (if 2 ^ s = 0 then
        algebraMap (ZMod 2) (GaloisField 2 (m - 1)) e * u ^ (2 ^ s) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity)
    rw [hs1, hs2, ite_true, hC, zero_add, add_zero, add_zero] at hcoeff
    exact pow_ne_zero _ hu hcoeff
  · push Not at hu
    have hc : c ≠ 0 := huc.resolve_left (not_not.mpr hu)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, c j₀ ≠ 0 := by
      by_contra! h; exact hc (funext h)
    intro h0
    have hcoeff := congrArg (fun P ↦ P.coeff (2 ^ (s + j₀.1 + 1))) h0
    simp only [dgKernelPoly, coeff_add, poly_coeff_sum, coeff_monomial, Finsupp.single_apply,
      coeff_C, coeff_zero] at hcoeff
    have hs1 : (∑ j : Fin s,
        if 2 ^ (s + j.1 + 1) = 2 ^ (s + j₀.1 + 1) then (c j) ^ (2 ^ s) else 0) =
        (c j₀) ^ (2 ^ s) := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hjne
        refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hjne
        have := Nat.pow_right_injective (by omega : 1 < 2) heq; omega
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    have hmid : (if 2 ^ s = 2 ^ (s + j₀.1 + 1) then u ^ (2 ^ (s + 1)) else 0) = 0 :=
      ite_eq_right_iff.mpr fun heq ↦ by
        have := Nat.pow_right_injective (by omega : 1 < 2) heq; omega
    have hs2 : (∑ j : Fin s,
        if 2 ^ (s - 1 - j.1) = 2 ^ (s + j₀.1 + 1) then
          (c j) ^ (2 ^ (s - 1 - j.1)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
        have := Nat.pow_right_injective (by omega : 1 < 2) heq; omega
    have hC : (if 2 ^ (s + j₀.1 + 1) = 0 then
        algebraMap (ZMod 2) (GaloisField 2 (m - 1)) e * u ^ (2 ^ s) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity)
    rw [hs1, hmid, hs2, hC, add_zero, add_zero, add_zero] at hcoeff
    exact pow_ne_zero _ hj₀ hcoeff

/-- Upper bound
`Module.finrank (ZMod 2) (LinearMap.ker (delsarteGoethalsDiffBilinForm ...)) ≤ 2 * s` for even
`m ≥ 4`, `s ≤ m / 2 - 1`, and `(u₁ + u₂, c) ≠ (0, 0)`. -/
theorem finrank_ker_delsarteGoethalsDiffBilinForm_le {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) {u₁ u₂ : GaloisField 2 (m - 1)}
    {c : Fin s → GaloisField 2 (m - 1)} (huc : u₁ + u₂ ≠ 0 ∨ c ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (delsarteGoethalsDiffBilinForm m s u₁ u₂ c)) ≤
      2 * s := by
  classical
  have hn : m - 1 ≠ 0 := by omega
  let K := GaloisField 2 (m - 1)
  let tr := Algebra.trace (ZMod 2) K
  let u := u₁ + u₂
  let B := delsarteGoethalsDiffBilinForm m s u₁ u₂ c
  let _ : Fintype (LinearMap.ker B) := Fintype.ofFinite _
  have hpow0 : ∀ j : Fin s, (0 : K) ^ (2 ^ (j.1 + 1)) = 0 :=
    fun _ ↦ zero_pow (by positivity)
  have hmem_eval : ∀ p ∈ LinearMap.ker B,
      (dgKernelPoly m s u c (tr (u₁ * p.1) + p.2)).eval p.1 = 0 := by
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hw1 : B p (0, 1) = 0 := LinearMap.congr_fun hp (0, 1)
    simp only [B, delsarteGoethalsDiffBilinForm_apply, hpow0, mul_zero, map_zero, zero_mul,
      add_zero, zero_add, mul_one, Finset.sum_const_zero] at hw1
    have htru : tr (u₁ * p.1) = tr (u₂ * p.1) :=
      zmod2_eq_of_add_eq_zero (by simpa [add_mul, map_add] using hw1)
    have hall_y : ∀ y : K, tr ((u ^ 2 * p.1 +
        algebraMap (ZMod 2) K (tr (u₁ * p.1) + p.2) * u +
        ∑ j : Fin s, (c j * p.1 ^ (2 ^ (j.1 + 1)) +
          (c j * p.1) ^ (2 ^ (m - 1 - (j.1 + 1))))) * y) = 0 := by
      intro y
      have hy0 : B p (y, 0) = 0 := LinearMap.congr_fun hp (y, 0)
      simp only [B, delsarteGoethalsDiffBilinForm_apply, mul_zero, add_zero] at hy0
      have hu_sq : tr ((u₁ * p.1) * (u₁ * y)) + tr ((u₂ * p.1) * (u₂ * y)) =
          tr ((u ^ 2 * p.1) * y) := by
        rw [← map_add]
        congr 1
        have hsq : u ^ 2 = u₁ ^ 2 + u₂ ^ 2 := gf_add_sq u₁ u₂
        rw [hsq]; ring
      have htr_part : tr (u₁ * p.1) * tr (u₁ * y) + tr (u₂ * p.1) * tr (u₂ * y) +
          tr ((u₁ + u₂) * y) * p.2 =
          tr ((algebraMap (ZMod 2) K (tr (u₁ * p.1) + p.2) * u) * y) := by
        rw [htru]
        have hlin : tr (u₂ * p.1) * tr (u₁ * y) + tr (u₂ * p.1) * tr (u₂ * y) +
            tr ((u₁ + u₂) * y) * p.2 = (tr (u₂ * p.1) + p.2) * tr (u * y) := by
          simp only [u, add_mul, map_add]; ring
        rw [hlin, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hsum_part : (∑ j : Fin s, tr (c j * (p.1 ^ (2 ^ (j.1 + 1)) * y +
          p.1 * y ^ (2 ^ (j.1 + 1))))) =
          tr ((∑ j : Fin s, (c j * p.1 ^ (2 ^ (j.1 + 1)) +
            (c j * p.1) ^ (2 ^ (m - 1 - (j.1 + 1))))) * y) := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_add, map_add, add_mul, map_add, ← mul_assoc]
        congr 1
        rw [← mul_assoc]
        dsimp only [tr]
        rw [← trace_pow_two_pow hn (c j * p.1 * y ^ (2 ^ (j.1 + 1))) (m - 1 - (j.1 + 1))]
        congr 1
        rw [mul_pow, ← pow_mul, ← pow_add]
        have hj_le : j.1 + 1 + (m - 1 - (j.1 + 1)) = m - 1 := by have := j.2; omega
        rw [hj_le, pow_two_pow_card hn y]
      rw [add_mul, add_mul, map_add, map_add, ← hu_sq, ← htr_part, ← hsum_part]
      convert hy0 using 1; ring
    have hpow := congrArg (· ^ (2 ^ s)) (eq_zero_of_forall_trace_mul_eq_zero hn hall_y)
    rw [zero_pow (by positivity)] at hpow
    dsimp only [dgKernelPoly]
    simp only [eval_add, poly_eval_sum, eval_monomial, eval_C]
    rw [gf_add_pow_two_pow, gf_add_pow_two_pow] at hpow
    have hterm1 : (u ^ 2 * p.1) ^ (2 ^ s) = u ^ (2 ^ (s + 1)) * p.1 ^ (2 ^ s) := by
      rw [mul_pow, ← pow_mul, ← pow_succ']
    have hterm2 : (algebraMap (ZMod 2) K (tr (u₁ * p.1) + p.2) * u) ^ (2 ^ s) =
        algebraMap (ZMod 2) K (tr (u₁ * p.1) + p.2) * u ^ (2 ^ s) := by
      have hz : (tr (u₁ * p.1) + p.2) ^ (2 ^ s) = tr (u₁ * p.1) + p.2 := by
        rcases zmod2_cases (tr (u₁ * p.1) + p.2) with h0 | h1
        · rw [h0, zero_pow (by positivity)]
        · rw [h1, one_pow]
      rw [mul_pow, ← map_pow, hz]
    have hterm3 : (∑ j : Fin s, (c j * p.1 ^ (2 ^ (j.1 + 1)) +
        (c j * p.1) ^ (2 ^ (m - 1 - (j.1 + 1))))) ^ (2 ^ s) =
        (∑ j : Fin s, (c j) ^ (2 ^ s) * p.1 ^ (2 ^ (s + j.1 + 1))) +
          (∑ j : Fin s, (c j) ^ (2 ^ (s - 1 - j.1)) * p.1 ^ (2 ^ (s - 1 - j.1))) := by
      rw [gf_sum_pow_two_pow]
      have hadd_each : (∑ j : Fin s, (c j * p.1 ^ (2 ^ (j.1 + 1)) +
          (c j * p.1) ^ (2 ^ (m - 1 - (j.1 + 1)))) ^ (2 ^ s)) =
          ∑ j : Fin s, ((c j * p.1 ^ (2 ^ (j.1 + 1))) ^ (2 ^ s) +
            ((c j * p.1) ^ (2 ^ (m - 1 - (j.1 + 1)))) ^ (2 ^ s)) :=
        Finset.sum_congr rfl fun j _ ↦ gf_add_pow_two_pow _ _ s
      rw [hadd_each, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_add, show j.1 + 1 + s = s + j.1 + 1 by omega]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← pow_mul, mul_pow]
        have hj_eq : m - 1 - (j.1 + 1) + s = (m - 1) + (s - 1 - j.1) := by have := j.2; omega
        rw [← pow_add, hj_eq, pow_two_pow_add_card hn (c j), pow_two_pow_add_card hn p.1]
    rw [hterm1, hterm2, hterm3] at hpow
    convert hpow using 1; ring
  have hcard_ker_le : Fintype.card (LinearMap.ker B) ≤ 2 ^ (2 * s + 1) := by
    let φ : LinearMap.ker B → ZMod 2 × K := fun p ↦ (tr (u₁ * p.1.1) + p.1.2, p.1.1)
    have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦ by
      simp only [φ, Prod.mk.injEq] at h
      apply Subtype.ext
      apply Prod.ext
      · exact h.2
      · rw [h.2] at h; exact add_left_cancel h.1
    have hrange_sub : Finset.univ.image φ ⊆
        Finset.univ.biUnion fun e : ZMod 2 ↦
          (dgKernelPoly m s u c e).roots.toFinset.image (fun x ↦ (e, x)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨tr (u₁ * p.1.1) + p.1.2, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
      refine ⟨p.1.1, Multiset.mem_toFinset.mpr ?_, rfl⟩
      rw [Polynomial.mem_roots (dgKernelPoly_ne_zero huc _)]
      exact hmem_eval p.1 p.2
    calc
      Fintype.card (LinearMap.ker B) = (Finset.univ.image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (Finset.univ.biUnion fun e : ZMod 2 ↦
            (dgKernelPoly m s u c e).roots.toFinset.image (fun x ↦ (e, x))).card :=
        Finset.card_le_card hrange_sub
      _ ≤ ∑ e : ZMod 2,
            ((dgKernelPoly m s u c e).roots.toFinset.image (fun x ↦ (e, x))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e : ZMod 2, 2 ^ (2 * s) :=
        Finset.sum_le_sum fun e _ ↦
          (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans
            ((Polynomial.card_roots' _).trans (dgKernelPoly_natDegree_le m s u c e))
      _ = 2 ^ (2 * s + 1) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, pow_succ']
  have hfinrank_le : Module.finrank (ZMod 2) (LinearMap.ker B) ≤ 2 * s + 1 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker B)
    rw [ZMod.card] at hpow
    rw [hpow] at hcard_ker_le
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_ker_le
  have hEvenV : Even (Module.finrank (ZMod 2) (K × ZMod 2)) := by
    dsimp only [K]
    rw [Module.finrank_prod, GaloisField.finrank 2 hn, Module.finrank_self]
    obtain ⟨t, ht_eq⟩ := hm; exact ⟨t, by omega⟩
  have hAltB : B.IsAlt := isAlt_of_polarization
    (f := delsarteGoethalsCodeword m s u₁ c 0 0 0 + delsarteGoethalsCodeword m s u₂ 0 0 0 0)
    fun p q ↦ by
      simpa only [add_zero] using
        delsarteGoethalsCodeword_add_polarize hm hm4 u₁ u₂ c 0 0 0 0 0 0 0 p q
  obtain ⟨r, hr⟩ := even_finrank_ker_of_isAlt hEvenV hAltB
  dsimp only [K, B] at *
  omega

/-- Cardinality bound `Nat.card (LinearMap.ker (delsarteGoethalsDiffBilinForm ...)) ≤ 2 ^ (2 * s)`
for even `m ≥ 4`, `s ≤ m / 2 - 1`, and `(u₁ + u₂, c) ≠ (0, 0)`. -/
theorem natCard_ker_delsarteGoethalsDiffBilinForm_le {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) {u₁ u₂ : GaloisField 2 (m - 1)}
    {c : Fin s → GaloisField 2 (m - 1)} (huc : u₁ + u₂ ≠ 0 ∨ c ≠ 0) :
    Nat.card (LinearMap.ker (delsarteGoethalsDiffBilinForm m s u₁ u₂ c)) ≤ 2 ^ (2 * s) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by omega)
    (finrank_ker_delsarteGoethalsDiffBilinForm_le hm hm4 hs huc)

/-! ### Injective Encoding and Exact Cardinality -/

/-- For even $m \ge 4$ and $s \le m / 2 - 1$, distinct parameter tuples $(u, c, a, d, b)$ produce
distinct codewords in $\mathcal{DG}(m, s)$. -/
theorem delsarteGoethalsCodeword_injective {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) :
    Function.Injective fun p :
        GaloisField 2 (m - 1) × (Fin s → GaloisField 2 (m - 1)) ×
          GaloisField 2 (m - 1) × ZMod 2 × ZMod 2 ↦
      delsarteGoethalsCodeword m s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  rintro ⟨u₁, c₁, a₁, d₁, b₁⟩ ⟨u₂, c₂, a₂, d₂, b₂⟩ h
  have hn : m - 1 ≠ 0 := by omega
  have hpow0 : ∀ j : Fin s, (0 : GaloisField 2 (m - 1)) ^ (2 ^ (j.1 + 1) + 1) = 0 :=
    fun _ ↦ zero_pow (Nat.succ_ne_zero _)
  have hdiff : delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ +
      delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂ = 0 := by
    ext p
    simp only [Pi.add_apply, Pi.zero_apply, congrFun h p, zmod2_add_self]
  have huc : u₁ = u₂ ∧ c₁ = c₂ := by
    by_contra! hne
    have hne' : u₁ + u₂ ≠ 0 ∨ c₁ + c₂ ≠ 0 := by
      by_cases hu : u₁ = u₂
      · exact Or.inr fun hc ↦ hne hu (funext fun j ↦ gf_eq_of_add_eq_zero (congrFun hc j))
      · exact Or.inl fun hu0 ↦ hu (gf_eq_of_add_eq_zero hu0)
    have hB0 : delsarteGoethalsDiffBilinForm m s u₁ u₂ (c₁ + c₂) = 0 := by
      apply LinearMap.ext; intro p; apply LinearMap.ext; intro q
      have hp := delsarteGoethalsCodeword_add_polarize hm hm4 u₁ u₂ c₁ c₂ a₁ a₂ d₁ d₂ b₁ b₂ p q
      simp only [hdiff, Pi.zero_apply, add_zero] at hp
      exact hp.symm
    have hfr := finrank_ker_delsarteGoethalsDiffBilinForm_le hm hm4 hs hne'
    rw [LinearMap.ker_eq_top.mpr hB0, finrank_top, Module.finrank_prod,
      GaloisField.finrank 2 hn, Module.finrank_self] at hfr
    omega
  obtain ⟨rfl, rfl⟩ := huc
  have hb : b₁ = b₂ := by
    have h0 := congrFun h (0, 0)
    simp only [delsarteGoethalsCodeword_apply, delsarteGoethalsQuadForm_zero_right, hpow0,
      mul_zero, map_zero, zero_add, add_zero, Finset.sum_const_zero] at h0
    exact h0
  subst hb
  have hd : d₁ = d₂ := by
    have h01 := congrFun h (0, 1)
    simp only [delsarteGoethalsCodeword_apply, delsarteGoethalsQuadForm_zero_right, hpow0,
      mul_zero, map_zero, zero_add, add_zero, mul_one, Finset.sum_const_zero] at h01
    exact add_right_cancel h01
  subst hd
  have ha : a₁ = a₂ := sub_eq_zero.mp <| eq_zero_of_forall_trace_mul_eq_zero hn fun x ↦ by
    have hx := congrFun h (x, 0)
    simp only [delsarteGoethalsCodeword_apply, mul_zero, add_zero] at hx
    simpa [sub_mul] using sub_eq_zero.mpr (add_left_cancel (add_right_cancel hx))
  subst ha
  rfl

/-- Explicit encoding bijection between parameter tuples $(u, c, a, d, b)$ and codewords of
$\mathcal{DG}(m, s)$ for even $m \ge 4$ and $s \le m / 2 - 1$. -/
noncomputable def delsarteGoethalsEncodingEquiv {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) :
    (GaloisField 2 (m - 1) × (Fin s → GaloisField 2 (m - 1)) ×
        GaloisField 2 (m - 1) × ZMod 2 × ZMod 2) ≃
      delsarteGoethalsCode m s :=
  Equiv.ofBijective
    (fun p ↦ ⟨delsarteGoethalsCodeword m s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
      p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, rfl⟩)
    ⟨fun _ _ h ↦ delsarteGoethalsCodeword_injective hm hm4 hs (congrArg Subtype.val h),
      fun ⟨_, u, c, a, d, b, hw⟩ ↦ ⟨(u, c, a, d, b), Subtype.ext hw⟩⟩

@[simp]
theorem coe_delsarteGoethalsEncodingEquiv_apply {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1)
    (p : GaloisField 2 (m - 1) × (Fin s → GaloisField 2 (m - 1)) ×
      GaloisField 2 (m - 1) × ZMod 2 × ZMod 2) :
    (delsarteGoethalsEncodingEquiv hm hm4 hs p :
      GaloisField 2 (m - 1) × ZMod 2 → ZMod 2) =
      delsarteGoethalsCodeword m s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  rfl

/-- The binary Delsarte–Goethals code $\mathcal{DG}(m, s)$ contains exactly
$2^{s(m-1) + 2m}$ codewords whenever $m \ge 4$ is even and $s \le m / 2 - 1$. -/
theorem natCard_delsarteGoethalsCode {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) :
    Nat.card (delsarteGoethalsCode m s) = 2 ^ (s * (m - 1) + 2 * m) := by
  have hn : m - 1 ≠ 0 := by omega
  rw [← Nat.card_congr (delsarteGoethalsEncodingEquiv hm hm4 hs)]
  simp only [Nat.card_prod, Nat.card_pi, GaloisField.card 2 (m - 1) hn, Nat.card_zmod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul]
  change 2 ^ (m - 1) * (2 ^ ((m - 1) * s) * (2 ^ (m - 1) * (2 ^ 1 * 2 ^ 1))) = _
  simp only [← pow_add]
  congr 1
  rw [Nat.mul_comm (m - 1) s]
  omega

/-- The binary Kerdock code $\mathcal{K}(m)$ contains exactly $2^{2m}$ codewords for every even
$m \ge 4$. -/
theorem natCard_kerdockCode {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) :
    Nat.card (kerdockCode m) = 2 ^ (2 * m) := by
  simpa [kerdockCode] using natCard_delsarteGoethalsCode hm hm4 (Nat.zero_le _)

/-- Strict inclusion $\mathcal{DG}(m, s_1) \subsetneq \mathcal{DG}(m, s_2)$ whenever
$s_1 < s_2 \le m / 2 - 1$ for even $m \ge 4$. -/
theorem delsarteGoethalsCode_ssubset_of_lt {m s₁ s₂ : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hlt : s₁ < s₂) (hs₂ : s₂ ≤ m / 2 - 1) :
    delsarteGoethalsCode m s₁ ⊂ delsarteGoethalsCode m s₂ := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨delsarteGoethalsCode_mono m (le_of_lt hlt), fun heq ↦ ?_⟩
  have hcard := congrArg (fun S : Set (GaloisField 2 (m - 1) × ZMod 2 → ZMod 2) ↦ Nat.card S) heq
  rw [natCard_delsarteGoethalsCode hm hm4 (by omega),
    natCard_delsarteGoethalsCode hm hm4 hs₂] at hcard
  have hexp := Nat.pow_right_injective (by omega : 1 < 2) hcard
  have : 0 < m - 1 := by omega
  nlinarith

end InformationTheory
