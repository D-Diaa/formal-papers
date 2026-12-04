/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.Matrix
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor
public import PaperLib.NumberTheory.GaloisRepresentations.TameMonodromyPair
public import PaperLib.NumberTheory.PadicHodge.Monodromy

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Grothendieck's $\ell$-Adic Monodromy Theorem and Two-Step Monodromy Filtration

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
Grothendieck's $\ell$-adic monodromy theorem for continuous $\ell$-adic representations
($\ell \neq p$) of local Galois/Weil groups $G_K$ over a $p$-adic field $K$ with residue field
cardinality $q = p^f \ge 2$:

1. **Principal congruence subgroups $\Gamma(\ell^r) \le \mathrm{GL}_n(\mathbb{Z}_\ell)$ and
   Minkowski–Serre torsion-freeness**: proves $\Gamma(\ell^r)$ is normal of finite index,
   $A \in \Gamma(\ell^k) \implies A^\ell \in \Gamma(\ell^{k+1})$ for $k \ge 1$, pro-prime-to-$\ell$
   subgroups meet $\Gamma(\ell)$ trivially, and $\Gamma(\ell^r)$ is torsion-free whenever
   $\ell^r \ge 3$ (i.e., $\ell \ge 3, r \ge 1$ or $\ell = 2, r \ge 2$).
2. **Automatic quasi-unipotency under Frobenius scaling ($\Phi U \Phi^{-1} = U^q$)**: over any
   field $K$ and dimension $n$, using the splitting field of $\mathrm{charpoly}(U)$ and
   Cayley–Hamilton, proves every eigenvalue of $U$ is a root of unity of order dividing
   $D(q, n) = q^n \prod_{k=1}^n (q^k - 1)$, whence $(U^{D(q,n)} - I_n)^n = 0$.
3. **Grothendieck's $\ell$-adic monodromy theorem (`grothendieck_ell_adic_monodromy`)**: constructs
   an open finite-index normal inertia subgroup $I' \le I_K$ acting unipotently on
   $V = \mathbb{Q}_\ell^n$ via $\rho(\sigma) = \exp(t_\ell(\sigma) N)$ for a unique nilpotent
   monodromy operator $N : V \to V(-1)$ ($N^n = 0$), satisfying arithmetic Frobenius conjugation
   $\mathrm{Frob} \cdot N = q \cdot N \cdot \mathrm{Frob}$ (equivalently geometric Frobenius
   $\mathrm{Frob}_{\mathrm{geom}} \cdot N = q^{-1} \cdot N \cdot \mathrm{Frob}_{\mathrm{geom}}$)
   and general $G_K$-equivariance $\rho(g) N = \chi_{\mathrm{cyc}}(g) N \rho(g)$.
4. **Abelian-variety / $2$-dimensional nilpotency $N^2 = 0$, symplectic orthogonality, and the
   two-step monodromy filtration $0 \subset \mathrm{im}(N) \subset \ker(N) \subset V$**: proves
   $N^2 = 0$ unconditionally in dimension $2$, symplectic anti-self-adjointness and
   Grothendieck orthogonality $\mathrm{im}(N)^\perp = \ker(N)$ for Weil-type pairings, exact
   identification with Deligne's canonical `monodromyFiltration N`, the Hard Lefschetz
   isomorphism $V / \ker(N) \simeq \mathrm{im}(N)$ yielding $\dim V = 2t + 2b$, and the associated
   smooth Weil–Deligne representation (`WDRep`).

## Main definitions

* `congruenceSubgroup`, `padicIntMatToPadic`, `grothendieckQuasiUnipExp`
* `associatedWDRepOfMonodromy`

## Main results

* `congruenceSubgroup_pow_prime`, `eq_one_of_mem_congruenceSubgroup_proPrimeToEll`,
  `minkowski_serre_torsion_free`
* `isUnipotent_pow_of_frobConjPow`
* `grothendieck_ell_adic_monodromy`, `monodromy_frob_arith_iff_geom`
* `monodromy_sq_eq_zero_fin_two`, `monodromy_symplectic_antiSelfAdjoint`,
  `monodromy_sq_eq_zero_of_isotropic_range`
* `monodromyFiltration_eq_twoStep`, `twoStepMonodromy_hardLefschetz`,
  `twoStepMonodromy_fin_two_dichotomy`

## References

* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. **88** (1968),
  492–517, Appendix (Grothendieck's $\ell$-adic monodromy theorem).
* A. Grothendieck, *Groupes de monodromie en géométrie algébrique (SGA 7 I)*, Lecture Notes in
  Math. **288**, Springer (1972), Exposé I & Exposé IX.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions $L$*, Lecture Notes in
  Math. **349**, Springer (1973), §8.
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. **33**, Part 2 (1979), 3–26,
  §4.2.
* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS **52** (1980), 137–252, §1.6.

## Tags

Grothendieck monodromy theorem, l-adic representation, inertia subgroup, congruence subgroup,
Minkowski-Serre lemma, nilpotent monodromy, monodromy weight filtration, Weil-Deligne representation
-/

public section

noncomputable section

open Matrix Polynomial
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open NumberTheory.GaloisRepresentations.TameMonodromyPair

namespace PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction

/-! ### 1. Principal Congruence Subgroups $\Gamma(\ell^r) \le \mathrm{GL}_n(\mathbb{Z}_\ell)$
and Minkowski–Serre Torsion-Freeness -/

section CongruenceSubgroups

/-- The principal congruence subgroup
$\Gamma(\ell^r) := \ker(\mathrm{GL}_n(\mathbb{Z}_\ell) \to
\mathrm{GL}_n(\mathbb{Z}/\ell^r\mathbb{Z}))$. -/
@[expose] def congruenceSubgroup (ℓ n r : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :=
  (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := ℓ) r)).ker

/-- Scalar extension of an integral $\ell$-adic matrix $M \in M_n(\mathbb{Z}_\ell)$ to
$M_n(\mathbb{Q}_\ell)$. -/
@[expose] def padicIntMatToPadic {ℓ n : ℕ} [Fact ℓ.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[ℓ]) : Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
  M.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])

/-- Entrywise evaluation of `padicIntMatToPadic`. -/
theorem padicIntMatToPadic_apply {ℓ n : ℕ} [Fact ℓ.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[ℓ]) (i j : Fin n) :
    padicIntMatToPadic M i j = (M i j : ℚ_[ℓ]) := rfl

/-- `padicIntMatToPadic` is injective. -/
theorem padicIntMatToPadic_injective {ℓ n : ℕ} [Fact ℓ.Prime] :
    Function.Injective (padicIntMatToPadic (ℓ := ℓ) (n := n)) := fun _ _ h ↦
  Matrix.ext fun i j ↦ PadicInt.coe_inj.mp (congrFun (congrFun h i) j)

/-- `padicIntMatToPadic` preserves `1`. -/
@[simp] theorem padicIntMatToPadic_one {ℓ n : ℕ} [Fact ℓ.Prime] :
    padicIntMatToPadic (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) = 1 :=
  Matrix.map_one (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (map_zero _) (map_one _)

/-- `padicIntMatToPadic` preserves matrix multiplication. -/
theorem padicIntMatToPadic_mul {ℓ n : ℕ} [Fact ℓ.Prime]
    (A B : Matrix (Fin n) (Fin n) ℤ_[ℓ]) :
    padicIntMatToPadic (A * B) = padicIntMatToPadic A * padicIntMatToPadic B :=
  map_mul (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix A B

/-- `padicIntMatToPadic` preserves matrix powers. -/
theorem padicIntMatToPadic_pow {ℓ n : ℕ} [Fact ℓ.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ_[ℓ]) (k : ℕ) :
    padicIntMatToPadic (A ^ k) = padicIntMatToPadic A ^ k :=
  map_pow (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix A k

/-- `padicIntMatToPadic` is continuous from $M_n(\mathbb{Z}_\ell)$ to $M_n(\mathbb{Q}_\ell)$. -/
theorem continuous_padicIntMatToPadic {ℓ n : ℕ} [Fact ℓ.Prime] :
    Continuous (padicIntMatToPadic (ℓ := ℓ) (n := n)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))

/-- `congruenceSubgroup ℓ n r` is a normal subgroup of $\mathrm{GL}_n(\mathbb{Z}_\ell)$. -/
instance congruenceSubgroup_normal (ℓ n r : ℕ) [Fact ℓ.Prime] :
    (congruenceSubgroup ℓ n r).Normal :=
  MonoidHom.normal_ker _

/-- `congruenceSubgroup ℓ n r` has finite index in $\mathrm{GL}_n(\mathbb{Z}_\ell)$. -/
instance congruenceSubgroup_finiteIndex (ℓ n r : ℕ) [Fact ℓ.Prime] :
    (congruenceSubgroup ℓ n r).FiniteIndex := by
  have _ : NeZero (ℓ ^ r) := ⟨pow_ne_zero r (Fact.out : ℓ.Prime).ne_zero⟩
  let f := Matrix.GeneralLinearGroup.map (n := Fin n) (PadicInt.toZModPow (p := ℓ) r)
  have hquot : Finite (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] ⧸ congruenceSubgroup ℓ n r) :=
    Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).toEquiv.symm
  exact @Subgroup.finiteIndex_of_finite_quotient _ _ (congruenceSubgroup ℓ n r) hquot

/-- Membership characterization: $A \in \Gamma(\ell^r) \iff \forall i, j,\;
\ell^r \mid (A - I)_{ij}$. -/
theorem mem_congruenceSubgroup_iff {ℓ n r : ℕ} [Fact ℓ.Prime]
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :
    A ∈ congruenceSubgroup ℓ n r ↔ ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ^ r ∣ (A.val - 1) i j := by
  change Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := ℓ) r) A = 1 ↔ _
  rw [Matrix.GeneralLinearGroup.ext_iff]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have hij : PadicInt.toZModPow (p := ℓ) r (A.val i j) =
        (1 : Matrix (Fin n) (Fin n) (ZMod (ℓ ^ r))) i j := h i j
    have hsub : PadicInt.toZModPow (p := ℓ) r ((A.val - 1) i j) = 0 := by
      rw [Matrix.sub_apply, map_sub, hij]
      by_cases h' : i = j
      · subst h'; simp
      · simp [Matrix.one_apply_ne h']
    have hker : (A.val - 1) i j ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) r) := hsub
    rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  · have hker : (A.val - 1) i j ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) r) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact h i j
    have hsub : PadicInt.toZModPow (p := ℓ) r (A.val i j) =
        PadicInt.toZModPow (p := ℓ) r ((1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) i j) :=
      sub_eq_zero.mp (by simpa [Matrix.sub_apply] using hker)
    change PadicInt.toZModPow (p := ℓ) r (A.val i j) =
      (1 : Matrix (Fin n) (Fin n) (ZMod (ℓ ^ r))) i j
    rw [hsub]
    by_cases h' : i = j
    · subst h'; simp
    · simp [Matrix.one_apply_ne h']

/-- Monotonicity of the congruence filtration:
$r_1 \le r_2 \implies \Gamma(\ell^{r_2}) \le \Gamma(\ell^{r_1})$. -/
theorem congruenceSubgroup_antitone {ℓ n r₁ r₂ : ℕ} [Fact ℓ.Prime] (h : r₁ ≤ r₂) :
    congruenceSubgroup ℓ n r₂ ≤ congruenceSubgroup ℓ n r₁ := fun A hA ↦ by
  rw [mem_congruenceSubgroup_iff] at hA ⊢
  exact fun i j ↦ dvd_trans (pow_dvd_pow (ℓ : ℤ_[ℓ]) h) (hA i j)

/-- Divisibility by every power $\ell^r$ in $\mathbb{Z}_\ell$ forces $x = 0$. -/
theorem padicInt_eq_zero_of_forall_pow_dvd {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]}
    (h : ∀ r : ℕ, (ℓ : ℤ_[ℓ]) ^ r ∣ x) : x = 0 := by
  by_contra hx
  have hle : x.valuation + 1 ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp
      (Ideal.mem_span_singleton.mpr (h (x.valuation + 1)))
  omega

/-- The intersection $\bigcap_{r \ge 0} \Gamma(\ell^r)$ is trivial. -/
theorem eq_one_of_forall_mem_congruenceSubgroup {ℓ n : ℕ} [Fact ℓ.Prime]
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]}
    (h : ∀ r : ℕ, A ∈ congruenceSubgroup ℓ n r) : A = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j ↦
    sub_eq_zero.mp (padicInt_eq_zero_of_forall_pow_dvd fun r ↦
      (mem_congruenceSubgroup_iff A).mp (h r) i j)

/-- `congruenceSubgroup ℓ n r` is closed in $M_n(\mathbb{Z}_\ell)$. -/
theorem isClosed_congruenceSubgroup_val (ℓ n r : ℕ) [Fact ℓ.Prime] :
    IsClosed {M : Matrix (Fin n) (Fin n) ℤ_[ℓ] |
      ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ^ r ∣ (M - 1) i j} := by
  have heq : {M : Matrix (Fin n) (Fin n) ℤ_[ℓ] |
        ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ^ r ∣ (M - 1) i j} =
      ⋂ (i : Fin n) (j : Fin n),
        {M : Matrix (Fin n) (Fin n) ℤ_[ℓ] | ‖(M - 1) i j‖ ≤ (ℓ : ℝ) ^ (-(r : ℤ))} := by
    ext M
    simp only [Set.mem_iInter]
    refine forall₂_congr fun i j ↦ ?_
    change (ℓ : ℤ_[ℓ]) ^ r ∣ (M - 1) i j ↔ ‖(M - 1) i j‖ ≤ (ℓ : ℝ) ^ (-(r : ℤ))
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  exact continuous_norm.comp
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_id.sub continuous_const)))

private lemma exists_mat_of_mem_congruenceSubgroup {ℓ n k : ℕ} [Fact ℓ.Prime]
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]} (hA : A ∈ congruenceSubgroup ℓ n k) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ_[ℓ], A.val = 1 + (ℓ : ℤ_[ℓ]) ^ k • B := by
  have hdvd := (mem_congruenceSubgroup_iff A).mp hA
  refine ⟨Matrix.of fun i j ↦ (hdvd i j).choose, Matrix.ext fun i j ↦ ?_⟩
  have hsp := (hdvd i j).choose_spec
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [← hsp, Matrix.sub_apply]; ring

private lemma one_add_pow_split {R : Type*} [CommRing R] {n m : ℕ} (hm : 2 ≤ m)
    (X : Matrix (Fin n) (Fin n) R) :
    (1 + X) ^ m = 1 + (m : R) • X +
      ∑ j ∈ Finset.Ico 2 (m + 1), (m.choose j : R) • X ^ j := by
  rw [add_comm 1 X, Commute.add_pow (Commute.one_right X)]
  have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, one_pow, pow_zero, pow_one,
    Matrix.mul_one, Nat.cast_one]
  have hmul_nat : ∀ (A : Matrix (Fin n) (Fin n) R) (c : ℕ),
      A * (c : Matrix (Fin n) (Fin n) R) = (c : R) • A := fun A c ↦ by
    ext i j; simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
  have hsum : ∀ j ∈ Finset.Ico 2 (m + 1),
      X ^ j * (m.choose j : Matrix (Fin n) (Fin n) R) = (m.choose j : R) • X ^ j :=
    fun j _ ↦ hmul_nat (X ^ j) (m.choose j)
  rw [Finset.sum_congr rfl hsum, hmul_nat]; abel

/-- **Pro-$\ell$ Congruence Lifting**: for every prime $\ell \ge 2$, $k \ge 1$, and
$A \in \Gamma(\ell^k)$, we have $A^\ell \in \Gamma(\ell^{k+1})$. -/
theorem congruenceSubgroup_pow_prime {ℓ n k : ℕ} [Fact ℓ.Prime] (hk : 1 ≤ k)
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]} (hA : A ∈ congruenceSubgroup ℓ n k) :
    A ^ ℓ ∈ congruenceSubgroup ℓ n (k + 1) := by
  obtain ⟨B, hB⟩ := exists_mat_of_mem_congruenceSubgroup hA
  rw [mem_congruenceSubgroup_iff]
  intro i j
  rw [Units.val_pow_eq_pow_val, hB, one_add_pow_split (Fact.out : ℓ.Prime).two_le]
  have hcancel : (1 + (ℓ : ℤ_[ℓ]) • ((ℓ : ℤ_[ℓ]) ^ k • B) +
      ∑ m ∈ Finset.Ico 2 (ℓ + 1), (ℓ.choose m : ℤ_[ℓ]) • ((ℓ : ℤ_[ℓ]) ^ k • B) ^ m) - 1 =
      (ℓ : ℤ_[ℓ]) • ((ℓ : ℤ_[ℓ]) ^ k • B) +
      ∑ m ∈ Finset.Ico 2 (ℓ + 1), (ℓ.choose m : ℤ_[ℓ]) • ((ℓ : ℤ_[ℓ]) ^ k • B) ^ m := by abel
  rw [hcancel, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  refine dvd_add (by rw [← mul_assoc, ← pow_succ']; exact dvd_mul_right _ _) ?_
  rw [Matrix.sum_apply]
  refine Finset.dvd_sum fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  rw [Matrix.smul_apply, smul_pow, ← pow_mul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (ℓ : ℤ_[ℓ]) (by nlinarith)) _) _

/-- Iterated pro-$\ell$ lifting: $A \in \Gamma(\ell) \implies A^{\ell^m} \in \Gamma(\ell^{m+1})$. -/
theorem congruenceSubgroup_pow_prime_pow {ℓ n : ℕ} [Fact ℓ.Prime]
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]} (hA : A ∈ congruenceSubgroup ℓ n 1) (m : ℕ) :
    A ^ (ℓ ^ m) ∈ congruenceSubgroup ℓ n (m + 1) := by
  induction m with
  | zero => simpa using hA
  | succ m ih => rw [pow_succ, pow_mul]; exact congruenceSubgroup_pow_prime (by omega) ih

private lemma eq_one_of_mem_congruenceSubgroup_prime_order {ℓ n r s : ℕ} [Fact ℓ.Prime]
    (hs : s.Prime) (hr : 1 ≤ r) (hcond : s ≠ ℓ ∨ 3 ≤ ℓ ^ r)
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]}
    (hA : A ∈ congruenceSubgroup ℓ n r) (hAs : A ^ s = 1) : A = 1 := by
  classical
  by_contra hne
  have hsub_ne : A.val - 1 ≠ 0 := fun h ↦ hne (Units.ext (sub_eq_zero.mp h))
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ (A.val - 1) p.1 p.2 ≠ 0
  have hS : S.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hsub_ne; apply Matrix.ext; intro i j
    by_contra h0
    have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    rw [hE] at hmem; exact Finset.notMem_empty (i, j) hmem
  let k : ℕ := S.inf' hS fun p ↦ ((A.val - 1) p.1 p.2).valuation
  obtain ⟨⟨i₀, j₀⟩, hmem₀, hk_eq⟩ := Finset.exists_mem_eq_inf' hS
    fun p ↦ ((A.val - 1) p.1 p.2).valuation
  have hne₀ : (A.val - 1) i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
  have hkeq' : ((A.val - 1) i₀ j₀).valuation = k := hk_eq.symm
  have hrk : r ≤ k := by
    have hd := (mem_congruenceSubgroup_iff A).mp hA i₀ j₀
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne₀, hkeq'] at hd
    exact hd
  have hdvd_k : ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ^ k ∣ (A.val - 1) i j := fun i j ↦ by
    by_cases hz : (A.val - 1) i j = 0
    · rw [hz]; exact dvd_zero _
    · have hle : k ≤ ((A.val - 1) i j).valuation :=
        Finset.inf'_le (f := fun p : Fin n × Fin n ↦ ((A.val - 1) p.1 p.2).valuation)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hz⟩)
      exact Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation _ hz k).mpr hle)
  let B : Matrix (Fin n) (Fin n) ℤ_[ℓ] := Matrix.of fun i j ↦ (hdvd_k i j).choose
  have hAB : A.val = 1 + (ℓ : ℤ_[ℓ]) ^ k • B := Matrix.ext fun i j ↦ by
    have hsp := (hdvd_k i j).choose_spec
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, B]
    rw [← hsp, Matrix.sub_apply]; ring
  have hB0_not_dvd : ¬ ((ℓ : ℤ_[ℓ]) ∣ B i₀ j₀) := fun hd ↦ by
    have hsp : (A.val - 1) i₀ j₀ = (ℓ : ℤ_[ℓ]) ^ k * B i₀ j₀ := (hdvd_k i₀ j₀).choose_spec
    have hd1 : (ℓ : ℤ_[ℓ]) ^ (k + 1) ∣ (A.val - 1) i₀ j₀ := by
      rw [hsp, pow_succ]; exact mul_dvd_mul_left ((ℓ : ℤ_[ℓ]) ^ k) hd
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne₀, hkeq'] at hd1
    omega
  have hpow1 : (1 + (ℓ : ℤ_[ℓ]) ^ k • B) ^ s = 1 := by
    rw [← hAB, ← Units.val_pow_eq_pow_val, hAs]; rfl
  rw [one_add_pow_split hs.two_le] at hpow1
  have heq0 : (s : ℤ_[ℓ]) • ((ℓ : ℤ_[ℓ]) ^ k • B) =
      - ∑ j ∈ Finset.Ico 2 (s + 1), (s.choose j : ℤ_[ℓ]) • ((ℓ : ℤ_[ℓ]) ^ k • B) ^ j := by
    refine eq_neg_of_add_eq_zero_left ?_
    have h1 := congrArg (· - (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ])) hpow1
    simpa only [add_assoc, add_sub_cancel_left, sub_self] using h1
  have hentry := congrFun (congrFun heq0 i₀) j₀
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.sum_apply, smul_pow,
    ← pow_mul] at hentry
  have hℓ_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  by_cases hsl : s = ℓ
  · have h3 : 3 ≤ ℓ ^ r := hcond.resolve_left (not_not.mpr hsl)
    rw [hsl] at hentry
    have hdvd_rhs : (ℓ : ℤ_[ℓ]) ^ (k + 2) ∣
        - ∑ j ∈ Finset.Ico 2 (ℓ + 1),
            (ℓ.choose j : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ (k * j) * (B ^ j) i₀ j₀) := by
      refine dvd_neg.mpr (Finset.dvd_sum fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      by_cases hjl : j = ℓ
      · have hkl : k + 2 ≤ k * j := by
          rw [hjl]
          by_cases hℓ3 : 3 ≤ ℓ
          · nlinarith
          · have hℓ2 : ℓ = 2 := by have := (Fact.out : ℓ.Prime).two_le; omega
            have hr2 : 2 ≤ r := by
              by_contra hrlt; have hr1 : r = 1 := by omega
              rw [hℓ2, hr1, pow_one] at h3; omega
            nlinarith
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (ℓ : ℤ_[ℓ]) hkl) _) _
      · have hch : (ℓ : ℤ_[ℓ]) ∣ (ℓ.choose j : ℤ_[ℓ]) := by
          obtain ⟨t, ht⟩ := (Fact.out : ℓ.Prime).dvd_choose_self (by omega) (by omega : j < ℓ)
          exact ⟨(t : ℤ_[ℓ]), by exact_mod_cast ht⟩
        have hmul := mul_dvd_mul hch (pow_dvd_pow (ℓ : ℤ_[ℓ]) (by nlinarith : k + 1 ≤ k * j))
        rw [← pow_succ'] at hmul; rw [← mul_assoc]
        exact dvd_mul_of_dvd_left hmul _
    rw [← hentry] at hdvd_rhs
    obtain ⟨c, hc⟩ := hdvd_rhs
    have hfac : (ℓ : ℤ_[ℓ]) ^ (k + 1) * B i₀ j₀ = (ℓ : ℤ_[ℓ]) ^ (k + 1) * ((ℓ : ℤ_[ℓ]) * c) := by
      calc (ℓ : ℤ_[ℓ]) ^ (k + 1) * B i₀ j₀ = (ℓ : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ k * B i₀ j₀) := by
            rw [pow_succ', mul_assoc]
        _ = (ℓ : ℤ_[ℓ]) ^ (k + 2) * c := hc
        _ = (ℓ : ℤ_[ℓ]) ^ (k + 1) * ((ℓ : ℤ_[ℓ]) * c) := by rw [pow_succ, mul_assoc]
    exact hB0_not_dvd ⟨c, mul_left_cancel₀ (pow_ne_zero (k + 1) hℓ_ne) hfac⟩
  · have hdvd_rhs : (ℓ : ℤ_[ℓ]) ^ (k + 1) ∣
        - ∑ j ∈ Finset.Ico 2 (s + 1),
            (s.choose j : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ (k * j) * (B ^ j) i₀ j₀) := by
      refine dvd_neg.mpr (Finset.dvd_sum fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (pow_dvd_pow (ℓ : ℤ_[ℓ]) (by nlinarith : k + 1 ≤ k * j)) _) _
    rw [← hentry] at hdvd_rhs
    obtain ⟨c, hc⟩ := hdvd_rhs
    have hfac : (ℓ : ℤ_[ℓ]) ^ k * ((s : ℤ_[ℓ]) * B i₀ j₀) =
        (ℓ : ℤ_[ℓ]) ^ k * ((ℓ : ℤ_[ℓ]) * c) := by
      calc (ℓ : ℤ_[ℓ]) ^ k * ((s : ℤ_[ℓ]) * B i₀ j₀) = (s : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ k * B i₀ j₀) :=
            by ring
        _ = (ℓ : ℤ_[ℓ]) ^ (k + 1) * c := hc
        _ = (ℓ : ℤ_[ℓ]) ^ k * ((ℓ : ℤ_[ℓ]) * c) := by rw [pow_succ, mul_assoc]
    have hsB : (ℓ : ℤ_[ℓ]) ∣ (s : ℤ_[ℓ]) * B i₀ j₀ :=
      ⟨c, mul_left_cancel₀ (pow_ne_zero k hℓ_ne) hfac⟩
    have hs_not_dvd : ¬ (ℓ ∣ s) := fun h ↦
      hsl (((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) hs).mp h).symm)
    have hs_unit : IsUnit (s : ℤ_[ℓ]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hs_not_dvd
    exact hB0_not_dvd (hs_unit.dvd_mul_left.mp hsB)

/-- **Minkowski–Serre Torsion-Free Congruence Theorem**: for any prime $\ell$, dimension $n$, and
$r \ge 1$ with $\ell^r \ge 3$ (i.e., $\ell \ge 3, r \ge 1$ or $\ell = 2, r \ge 2$), the congruence
subgroup $\Gamma(\ell^r) \le \mathrm{GL}_n(\mathbb{Z}_\ell)$ is torsion-free. -/
theorem minkowski_serre_torsion_free {ℓ n r d : ℕ} [Fact ℓ.Prime]
    (h3 : 3 ≤ ℓ ^ r) (hd : 1 ≤ d) {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]}
    (hA : A ∈ congruenceSubgroup ℓ n r) (hAd : A ^ d = 1) : A = 1 := by
  have hr : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at h3; omega
  by_contra hne
  have hord_pos : 0 < orderOf A :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, hAd⟩)
  have hord_ne1 : orderOf A ≠ 1 := fun h1 ↦ hne (orderOf_eq_one_iff.mp h1)
  let s : ℕ := (orderOf A).minFac
  have hs : s.Prime := Nat.minFac_prime hord_ne1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd (orderOf A)
  have hm_pos : 0 < m := by
    by_contra hm0; have hm' : m = 0 := by omega
    rw [hm', mul_zero] at hm; omega
  have hm_lt : m < orderOf A := by have := hs.two_le; nlinarith
  have hAm_one : A ^ m = 1 :=
    eq_one_of_mem_congruenceSubgroup_prime_order hs hr (Or.inr h3)
      (Subgroup.pow_mem _ hA m) (by rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one])
  exact absurd (orderOf_dvd_of_pow_eq_one hAm_one) (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt)

/-- **Pro-Prime-to-$\ell$ Triviality inside $\Gamma(\ell)$**: if $A \in \Gamma(\ell)$ has
prime-to-$\ell$ reduction order modulo every $\ell^r$, then $A = 1$. -/
theorem eq_one_of_mem_congruenceSubgroup_proPrimeToEll {ℓ n : ℕ} [Fact ℓ.Prime]
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]} (hA : A ∈ congruenceSubgroup ℓ n 1)
    (hpro : ∀ r : ℕ, ∃ d : ℕ, Nat.Coprime d ℓ ∧ A ^ d ∈ congruenceSubgroup ℓ n r) :
    A = 1 := by
  refine eq_one_of_forall_mem_congruenceSubgroup fun r ↦ ?_
  cases r with
  | zero => rw [mem_congruenceSubgroup_iff]; intro i j; simp
  | succ m =>
    obtain ⟨d, hcop, hAd⟩ := hpro (m + 1)
    have hA_pow := congruenceSubgroup_pow_prime_pow hA m
    have hbez : (1 : ℤ) =
        (d : ℤ) * Nat.gcdA d (ℓ ^ m) + ((ℓ ^ m : ℕ) : ℤ) * Nat.gcdB d (ℓ ^ m) := by
      have h := Nat.gcd_eq_gcd_ab d (ℓ ^ m)
      rwa [(hcop.pow_right m).gcd_eq_one, Nat.cast_one] at h
    have hA1 : A = (A ^ d) ^ Nat.gcdA d (ℓ ^ m) * (A ^ (ℓ ^ m)) ^ Nat.gcdB d (ℓ ^ m) := by
      rw [← zpow_natCast A d, ← zpow_natCast A (ℓ ^ m), ← _root_.zpow_mul, ← _root_.zpow_mul,
        ← _root_.zpow_add, ← hbez, zpow_one]
    rw [hA1]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hAd _) (Subgroup.zpow_mem _ hA_pow _)

end CongruenceSubgroups

/-! ### 2. Automatic Quasi-Unipotency under Frobenius Conjugation ($\Phi U \Phi^{-1} = U^q$) -/

section QuasiUnipotent

/-- Universal quasi-unipotency exponent $D(q, n) := q^n \prod_{k=1}^n (q^k - 1) \ge 1$. -/
@[expose] def grothendieckQuasiUnipExp (q n : ℕ) : ℕ :=
  q ^ n * ∏ k ∈ Finset.Icc 1 n, (q ^ k - 1)

/-- `grothendieckQuasiUnipExp q n` is positive whenever $q \ge 2$. -/
theorem grothendieckQuasiUnipExp_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    0 < grothendieckQuasiUnipExp q n := by
  unfold grothendieckQuasiUnipExp
  refine mul_pos (pow_pos (by omega) n) (Finset.prod_pos fun k hk ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : 2 ≤ q ^ k := le_trans hq (by simpa using Nat.pow_le_pow_right (by omega) hk1)
  omega

private lemma sub_pow_dvd_grothendieckQuasiUnipExp {q n a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    q ^ b - q ^ a ∣ grothendieckQuasiUnipExp q n := by
  have hfac : q ^ b - q ^ a = q ^ a * (q ^ (b - a) - 1) := by
    conv_lhs => rw [(Nat.add_sub_of_le hab.le).symm, pow_add]
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hfac, grothendieckQuasiUnipExp]
  exact mul_dvd_mul (pow_dvd_pow q (by omega))
    (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma mulVec_pow_of_mulVec_eq_smul {K : Type*} [Field K] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {μ : K}
    (hv : U *ᵥ v = μ • v) (k : ℕ) : (U ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ',
      mul_comm]

private lemma isRoot_charpoly_iff_exists_eigenvector {L : Type*} [Field L] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) L) (μ : L) :
    U.charpoly.IsRoot μ ↔ ∃ v : Fin n → L, v ≠ 0 ∧ U *ᵥ v = μ • v := by
  have heval : U.charpoly.eval μ = (μ • (1 : Matrix (Fin n) (Fin n) L) - U).det := by
    change (Polynomial.evalRingHom μ) U.charmatrix.det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [Polynomial.IsRoot.def, heval, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv0, hmul⟩ ↦ ⟨v, hv0, ?_⟩, fun ⟨v, hv0, hmul⟩ ↦ ⟨v, hv0, ?_⟩⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
    exact hmul.symm
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_self]

/-- **Algebraic Quasi-Unipotency Theorem**: over any field $K$ and dimension $n$, if invertible
matrices $\Phi, U \in \mathrm{GL}_n(K)$ satisfy $\Phi U = U^q \Phi$ with $q \ge 2$, then
$(U^{D(q, n)} - I_n)^n = 0$ where $D(q, n) = q^n \prod_{k=1}^n (q^k - 1)$. -/
theorem isUnipotent_pow_of_frobConjPow {K : Type*} [Field K] {n q : ℕ} (hq : 2 ≤ q)
    {Φ U : Matrix (Fin n) (Fin n) K} (hΦ : IsUnit Φ.det) (hU : IsUnit U.det)
    (hconj : Φ * U = U ^ q * Φ) :
    (U ^ grothendieckQuasiUnipExp q n - 1) ^ n = 0 := by
  classical
  let L := U.charpoly.SplittingField
  let ι : K →+* L := algebraMap K L
  let UL : Matrix (Fin n) (Fin n) L := U.map ι
  let ΦL : Matrix (Fin n) (Fin n) L := Φ.map ι
  have hΦL : IsUnit ΦL.det := by
    change IsUnit (ι.mapMatrix Φ).det; rw [← RingHom.map_det]; exact hΦ.map ι
  have hUL : IsUnit UL.det := by
    change IsUnit (ι.mapMatrix U).det; rw [← RingHom.map_det]; exact hU.map ι
  have hconjL : ΦL * UL = UL ^ q * ΦL := by
    have hmap := congrArg (ι.mapMatrix) hconj
    simpa only [UL, ΦL, RingHom.mapMatrix_apply, map_mul, map_pow] using hmap
  have hcp_map : UL.charpoly = U.charpoly.map ι := Matrix.charpoly_map U ι
  have hroot_pow : ∀ μ : L, UL.charpoly.IsRoot μ → UL.charpoly.IsRoot (μ ^ q) := by
    intro μ hμ
    rw [isRoot_charpoly_iff_exists_eigenvector] at hμ ⊢
    obtain ⟨v, hv0, hv⟩ := hμ
    let w : Fin n → L := ΦL⁻¹ *ᵥ v
    have hw0 : w ≠ 0 := fun hw ↦ hv0 <| by
      have h1 : ΦL *ᵥ w = v := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv ΦL hΦL, Matrix.one_mulVec]
      rw [hw, Matrix.mulVec_zero] at h1; exact h1.symm
    have hΦinv : UL * ΦL⁻¹ = ΦL⁻¹ * UL ^ q := by
      calc UL * ΦL⁻¹ = (ΦL⁻¹ * ΦL) * UL * ΦL⁻¹ := by
            rw [Matrix.nonsing_inv_mul ΦL hΦL, Matrix.one_mul]
        _ = ΦL⁻¹ * (ΦL * UL) * ΦL⁻¹ := by simp only [Matrix.mul_assoc]
        _ = ΦL⁻¹ * (UL ^ q * ΦL) * ΦL⁻¹ := by rw [hconjL]
        _ = ΦL⁻¹ * UL ^ q * (ΦL * ΦL⁻¹) := by simp only [Matrix.mul_assoc]
        _ = ΦL⁻¹ * UL ^ q := by rw [Matrix.mul_nonsing_inv ΦL hΦL, Matrix.mul_one]
    exact ⟨w, hw0, by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hΦinv, ← Matrix.mulVec_mulVec,
        mulVec_pow_of_mulVec_eq_smul hv q, Matrix.mulVec_smul]⟩
  have hroot_ne0 : ∀ μ : L, UL.charpoly.IsRoot μ → μ ≠ 0 := by
    intro μ hμ h0; subst h0
    obtain ⟨v, hv0, hv⟩ := (isRoot_charpoly_iff_exists_eigenvector UL 0).mp hμ
    rw [zero_smul] at hv
    exact hv0 <| by
      calc v = (UL⁻¹ * UL) *ᵥ v := by rw [Matrix.nonsing_inv_mul UL hUL, Matrix.one_mulVec]
        _ = UL⁻¹ *ᵥ (UL *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
  let D : ℕ := grothendieckQuasiUnipExp q n
  have hroot_pow_D : ∀ μ : L, UL.charpoly.IsRoot μ → μ ^ D = 1 := by
    intro μ hμ
    have hiter : ∀ k : ℕ, UL.charpoly.IsRoot (μ ^ (q ^ k)) := fun k ↦ by
      induction k with
      | zero => simpa using hμ
      | succ k ih => rw [pow_succ, pow_mul]; exact hroot_pow _ ih
    let S : Finset L := UL.charpoly.roots.toFinset
    have hScard : S.card ≤ n := by
      calc S.card ≤ UL.charpoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ UL.charpoly.natDegree := Polynomial.card_roots' _
        _ = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hcp_ne : UL.charpoly ≠ 0 := (Matrix.charpoly_monic UL).ne_zero
    let f : Fin (n + 1) → S := fun k ↦
      ⟨μ ^ (q ^ k.val), Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hcp_ne).mpr (hiter k.val))⟩
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
    have hval : μ ^ (q ^ i.val) = μ ^ (q ^ j.val) := congrArg Subtype.val hfeq
    have hμ0 : μ ≠ 0 := hroot_ne0 μ hμ
    have hdiff : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ μ ^ (q ^ b - q ^ a) = 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
      · refine ⟨i.val, j.val, hlt', by omega, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero (q ^ i.val) hμ0)
        rw [← pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega) hlt'.le), mul_one, hval]
      · refine ⟨j.val, i.val, hgt', by omega, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero (q ^ j.val) hμ0)
        rw [← pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega) hgt'.le), mul_one,
          hval.symm]
    obtain ⟨a, b, hab, hbn, hpow1⟩ := hdiff
    obtain ⟨t, ht⟩ := sub_pow_dvd_grothendieckQuasiUnipExp (q := q) (n := n) hab hbn
    rw [show D = (q ^ b - q ^ a) * t from ht, pow_mul, hpow1, one_pow]
  have hsplits : UL.charpoly.Splits := hcp_map ▸ Polynomial.SplittingField.splits U.charpoly
  have hprod : UL.charpoly = (UL.charpoly.roots.map fun μ ↦ X - C μ).prod := by
    have h := hsplits.eq_prod_roots
    rwa [(Matrix.charpoly_monic UL).leadingCoeff, map_one, one_mul] at h
  have hcard : UL.charpoly.roots.card = n := by
    rw [hsplits.natDegree_eq_card_roots.symm, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdvd : UL.charpoly ∣ (X ^ D - 1) ^ n := by
    have haux : ∀ m : Multiset L, (∀ μ ∈ m, (X - C μ) ∣ (X ^ D - 1 : L[X])) →
        (m.map fun μ ↦ X - C μ).prod ∣ (X ^ D - 1) ^ m.card := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro ha
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul (ha a (Multiset.mem_cons_self a s))
          (ih fun μ hμ ↦ ha μ (Multiset.mem_cons_of_mem hμ))
    have hd := haux UL.charpoly.roots fun μ hμ ↦ by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        hroot_pow_D μ ((Polynomial.mem_roots (Matrix.charpoly_monic UL).ne_zero).mp hμ), sub_self]
    rwa [← hprod, hcard] at hd
  obtain ⟨Q, hQ⟩ := hdvd
  have hzeroL : (UL ^ D - 1) ^ n = 0 := by
    have hae := congrArg (Polynomial.aeval UL) hQ
    rw [map_pow, map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul,
      Matrix.aeval_self_charpoly UL, zero_mul] at hae
    exact hae
  have hmap_eq : ((U ^ D - 1) ^ n).map ι = (0 : Matrix (Fin n) (Fin n) L) := by
    simpa only [UL, ← RingHom.mapMatrix_apply, map_pow, map_sub, map_one] using hzeroL
  exact Matrix.ext fun i j ↦
    ι.injective (by simpa [Matrix.map_apply] using congrFun (congrFun hmap_eq i) j)

end QuasiUnipotent

/-! ### 3. Grothendieck's $\ell$-Adic Monodromy Theorem -/

section GrothendieckMonodromy

private theorem continuous_nilpotentMatrixExp_smul {ℓ n : ℕ} [Fact ℓ.Prime]
    (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]) :
    Continuous (fun x : ℤ_[ℓ] ↦ nilpotentMatrixExp n ((x : ℚ_[ℓ]) • N)) := by
  classical
  change Continuous fun x : ℤ_[ℓ] ↦
    ∑ k ∈ Finset.range n, (Nat.factorial k : ℚ_[ℓ])⁻¹ • ((x : ℚ_[ℓ]) • N) ^ k
  have hsum : ∀ s : Finset ℕ, Continuous fun x : ℤ_[ℓ] ↦
      ∑ k ∈ s, (Nat.factorial k : ℚ_[ℓ])⁻¹ • ((x : ℚ_[ℓ]) • N) ^ k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hcoe : Continuous (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) :=
        (Isometry.of_dist_eq fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub]).continuous
      have hterm : Continuous fun x : ℤ_[ℓ] ↦
          (Nat.factorial a : ℚ_[ℓ])⁻¹ • ((x : ℚ_[ℓ]) • N) ^ a := by
        have hfn : (fun x : ℤ_[ℓ] ↦ (Nat.factorial a : ℚ_[ℓ])⁻¹ • ((x : ℚ_[ℓ]) • N) ^ a) =
            (fun _ : ℤ_[ℓ] ↦ (Nat.factorial a : ℚ_[ℓ])⁻¹) •
              ((fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) • fun _ : ℤ_[ℓ] ↦ N) ^ a := by
          ext x i j; simp
        rw [hfn]
        exact continuous_const.smul ((hcoe.smul continuous_const).pow a)
      exact hterm.add ih
  exact hsum (Finset.range n)

private lemma exists_mul_of_pow_factorization_dvd {ℓ M : ℕ} [Fact ℓ.Prime] (hM : M ≠ 0)
    {z : ℤ_[ℓ]} (hz : (ℓ : ℤ_[ℓ]) ^ (M.factorization ℓ) ∣ z) :
    ∃ x : ℤ_[ℓ], z = (M : ℤ_[ℓ]) * x := by
  have hdvdM : ℓ ^ (M.factorization ℓ) ∣ M := Nat.ordProj_dvd M ℓ
  let u : ℕ := M / ℓ ^ (M.factorization ℓ)
  have hu : M = ℓ ^ (M.factorization ℓ) * u := (Nat.mul_div_cancel' hdvdM).symm
  have hu_not_dvd : ¬ (ℓ ∣ u) := Nat.not_dvd_ordCompl (Fact.out : ℓ.Prime) hM
  have hu_unit : IsUnit (u : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hu_not_dvd
  obtain ⟨w, hw⟩ := hz
  refine ⟨(hu_unit.unit⁻¹ : ℤ_[ℓ]ˣ) * w, ?_⟩
  have hMcast : (M : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) ^ (M.factorization ℓ) * (u : ℤ_[ℓ]) := by
    exact_mod_cast hu
  rw [hw, hMcast, mul_assoc, ← mul_assoc (u : ℤ_[ℓ]),
    show (u : ℤ_[ℓ]) * (hu_unit.unit⁻¹ : ℤ_[ℓ]ˣ) = 1 from hu_unit.unit.mul_inv, one_mul]

/-- Equivalence between arithmetic Frobenius conjugation
($\mathrm{Frob} \cdot N = q N \mathrm{Frob}$) and geometric Frobenius conjugation
($\mathrm{Frob}^{-1} \cdot N = q^{-1} N \mathrm{Frob}^{-1}$). -/
theorem monodromy_frob_arith_iff_geom {K : Type*} [Field K] {n : ℕ}
    {Φ N : Matrix (Fin n) (Fin n) K} (hΦ : IsUnit Φ.det) {q : K} (hq : q ≠ 0) :
    Φ * N = q • (N * Φ) ↔ Φ⁻¹ * N = q⁻¹ • (N * Φ⁻¹) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Φ⁻¹ * N = Φ⁻¹ * (N * (Φ * Φ⁻¹)) := by rw [Matrix.mul_nonsing_inv Φ hΦ, Matrix.mul_one]
      _ = Φ⁻¹ * ((N * Φ) * Φ⁻¹) := by rw [← Matrix.mul_assoc N Φ Φ⁻¹]
      _ = Φ⁻¹ * ((q⁻¹ • (Φ * N)) * Φ⁻¹) := by rw [h, inv_smul_smul₀ hq]
      _ = q⁻¹ • ((Φ⁻¹ * Φ) * (N * Φ⁻¹)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Φ N Φ⁻¹,
              ← Matrix.mul_assoc Φ⁻¹ Φ (N * Φ⁻¹)]
      _ = q⁻¹ • (N * Φ⁻¹) := by rw [Matrix.nonsing_inv_mul Φ hΦ, Matrix.one_mul]
  · calc Φ * N = Φ * (N * (Φ⁻¹ * Φ)) := by rw [Matrix.nonsing_inv_mul Φ hΦ, Matrix.mul_one]
      _ = Φ * ((N * Φ⁻¹) * Φ) := by rw [← Matrix.mul_assoc N Φ⁻¹ Φ]
      _ = Φ * ((q • (Φ⁻¹ * N)) * Φ) := by rw [h, smul_inv_smul₀ hq]
      _ = q • ((Φ * Φ⁻¹) * (N * Φ)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Φ⁻¹ N Φ,
              ← Matrix.mul_assoc Φ Φ⁻¹ (N * Φ)]
      _ = q • (N * Φ) := by rw [Matrix.mul_nonsing_inv Φ hΦ, Matrix.one_mul]

/-- **Grothendieck's $\ell$-Adic Monodromy Theorem**: for a prime $\ell$, residue cardinality
$q \ge 2$, group $G$ with normal inertia subgroup $I \trianglelefteq G$, arithmetic Frobenius lift
$\mathrm{frob} \in G$, tame $\ell$-adic inertia character
$t_\ell : I \to^* \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ with continuous splitting section
$s : \mathrm{Multiplicative}\,\mathbb{Z}_\ell \to^* I$ satisfying
$t_\ell(\mathrm{frob}\,\sigma\,\mathrm{frob}^{-1}) = q \cdot t_\ell(\sigma)$, and integral
$\ell$-adic representation $\rho : G \to^* \mathrm{GL}_n(\mathbb{Z}_\ell)$ that is
pro-prime-to-$\ell$ on $\ker(t_\ell)$ and continuous along $s$, there exist an open finite-index
normal inertia subgroup $I' \le I$ and a unique nilpotent monodromy operator
$N \in M_n(\mathbb{Q}_\ell)$ ($N^n = 0$) satisfying unipotent exponential action on $I'$,
Frobenius conjugation $\Phi N = q N \Phi$ (and $\Phi^{-1} N = q^{-1} N \Phi^{-1}$), and general
$G$-equivariance $N : V \to V(-1)$. -/
theorem grothendieck_ell_adic_monodromy {ℓ n q : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    {G : Type*} [Group G] (I : Subgroup G) [I.Normal] (frob : G)
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (ht_frob : ∀ σ : I,
      Multiplicative.toAdd (t_ℓ ⟨frob * σ.1 * frob⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 frob⟩) =
        (q : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ σ))
    (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hpro : ∀ σ : I, t_ℓ σ = 1 →
      ∀ r : ℕ, ∃ d : ℕ, Nat.Coprime d ℓ ∧ ρ σ.1 ^ d ∈ congruenceSubgroup ℓ n r)
    (hcont : Continuous fun x : ℤ_[ℓ] ↦ (ρ (s (Multiplicative.ofAdd x)).1).val) :
    ∃ (I' : Subgroup G) (_ : I' ≤ I) (_ : (I'.subgroupOf I).Normal)
      (_ : (I'.subgroupOf I).FiniteIndex)
      (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
      N ^ n = 0 ∧
      (∀ (σ : G) (hσ : σ ∈ I'),
        padicIntMatToPadic (ρ σ).val =
          nilpotentMatrixExp n
            (((Multiplicative.toAdd (t_ℓ ⟨σ, ‹I' ≤ I› hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) ∧
        (padicIntMatToPadic (ρ σ).val - 1) ^ n = 0) ∧
      padicIntMatToPadic (ρ frob).val * N = (q : ℚ_[ℓ]) • (N * padicIntMatToPadic (ρ frob).val) ∧
      (padicIntMatToPadic (ρ frob).val)⁻¹ * N =
        ((q : ℚ_[ℓ])⁻¹) • (N * (padicIntMatToPadic (ρ frob).val)⁻¹) ∧
      (∀ (g : G) (c : ℤ_[ℓ]),
        (∀ σ : I,
          Multiplicative.toAdd (t_ℓ ⟨g * σ.1 * g⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 g⟩) =
            c * Multiplicative.toAdd (t_ℓ σ)) →
        padicIntMatToPadic (ρ g).val * N = (c : ℚ_[ℓ]) • (N * padicIntMatToPadic (ρ g).val)) ∧
      (∀ N' : Matrix (Fin n) (Fin n) ℚ_[ℓ], N' ^ n = 0 →
        (∀ (σ : G) (hσ : σ ∈ I'),
          padicIntMatToPadic (ρ σ).val =
            nilpotentMatrixExp n
              (((Multiplicative.toAdd (t_ℓ ⟨σ, ‹I' ≤ I› hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N')) →
        N' = N) := by
  -- Step 1: Pass to the normal finite-index pro-ℓ congruence kernel I₁ = I ∩ ρ⁻¹(Γ(ℓ)).
  let K₁ : Subgroup G := (congruenceSubgroup ℓ n 1).comap ρ
  have hK₁_norm : K₁.Normal := Subgroup.Normal.comap (congruenceSubgroup_normal ℓ n 1) ρ
  have hK₁_fin : K₁.FiniteIndex := by
    let f := (Matrix.GeneralLinearGroup.map (n := Fin n) (PadicInt.toZModPow (p := ℓ) 1)).comp ρ
    have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 (Fact.out : ℓ.Prime).ne_zero⟩
    have _ : Finite (G ⧸ f.ker) :=
      Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).toEquiv.symm
    exact Subgroup.finiteIndex_of_finite_quotient
  let I₁ : Subgroup G := I ⊓ K₁
  have hI₁_le : I₁ ≤ I := inf_le_left
  have hI₁_norm : I₁.Normal := Subgroup.normal_inf_normal I K₁
  have hI₁_fin : (I₁.subgroupOf I).FiniteIndex := by
    have heq : I₁.subgroupOf I = K₁.subgroupOf I := by
      ext ⟨σ, _⟩; simp [I₁, Subgroup.mem_subgroupOf]
    rw [heq]; infer_instance
  have hρ_eq_of_t_eq : ∀ (σ₁ σ₂ : I), σ₁.1 ∈ I₁ → σ₂.1 ∈ I₁ → t_ℓ σ₁ = t_ℓ σ₂ →
      ρ σ₁.1 = ρ σ₂.1 := fun σ₁ σ₂ h1 h2 ht ↦ by
    have htriv : ρ (σ₁ * σ₂⁻¹).1 = 1 :=
      eq_one_of_mem_congruenceSubgroup_proPrimeToEll (I₁.mul_mem h1 (I₁.inv_mem h2)).2
        (hpro (σ₁ * σ₂⁻¹) (by rw [map_mul, map_inv, ht, mul_inv_cancel]))
    change ρ (σ₁.1 * σ₂.1⁻¹) = 1 at htriv
    rwa [map_mul, map_inv, mul_inv_eq_one] at htriv
  -- Step 2: Take M = [I : I₁] ≥ 1; then s(M · x) ∈ I₁ for all x ∈ ℤ_[ℓ].
  let M : ℕ := (I₁.subgroupOf I).index
  have hM_pos : 0 < M := Subgroup.index_pos (H := I₁.subgroupOf I)
  have _ : (I₁.subgroupOf I).Normal := Subgroup.normal_subgroupOf
  have hpowM_mem : ∀ σ : I, (σ ^ M).1 ∈ I₁ := fun σ ↦ by
    have _ : Finite (I ⧸ (I₁.subgroupOf I)) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (I ⧸ (I₁.subgroupOf I)) := Fintype.ofFinite _
    have hq1 : (QuotientGroup.mk σ : I ⧸ (I₁.subgroupOf I)) ^ M = 1 := by
      have hcard : Fintype.card (I ⧸ (I₁.subgroupOf I)) = M := by
        rw [Fintype.card_eq_nat_card]; rfl
      rw [← hcard]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq1
    exact hq1
  let τ₁ : I := s (Multiplicative.ofAdd (M : ℤ_[ℓ]))
  have hτ₁_mem : τ₁.1 ∈ I₁ := by
    have hτ_eq : τ₁ = (s (Multiplicative.ofAdd (1 : ℤ_[ℓ]))) ^ M := by
      dsimp only [τ₁]; rw [← map_pow]; congr 1
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    rw [hτ_eq]; exact hpowM_mem _
  have hs_M_mem : ∀ x : ℤ_[ℓ], (s (Multiplicative.ofAdd ((M : ℤ_[ℓ]) * x))).1 ∈ I₁ := fun x ↦ by
    refine ⟨(s _).2, (mem_congruenceSubgroup_iff _).mpr ?_⟩
    let C : Set (Matrix (Fin n) (Fin n) ℤ_[ℓ]) :=
      {A | ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ^ 1 ∣ (A - 1) i j}
    have hpre : IsClosed ((fun y : ℤ_[ℓ] ↦
        (ρ (s (Multiplicative.ofAdd ((M : ℤ_[ℓ]) * y))).1).val) ⁻¹' C) :=
      (isClosed_congruenceSubgroup_val ℓ n 1).preimage
        (hcont.comp (continuous_const.mul continuous_id))
    refine DenseRange.induction_on (PadicInt.denseRange_natCast (p := ℓ)) x hpre fun k ↦ ?_
    have heq : s (Multiplicative.ofAdd ((M : ℤ_[ℓ]) * (k : ℤ_[ℓ]))) = τ₁ ^ k := by
      dsimp only [τ₁]; rw [← map_pow]; congr 1
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul, mul_comm]
    rw [heq]; exact (mem_congruenceSubgroup_iff (ρ (τ₁ ^ k).1)).mp (I₁.pow_mem hτ₁_mem k).2
  -- Step 3: Frobenius conjugation Φ U₁ = U₁^q Φ and automatic quasi-unipotency.
  let Φ : Matrix (Fin n) (Fin n) ℚ_[ℓ] := padicIntMatToPadic (ρ frob).val
  let U₁ : Matrix (Fin n) (Fin n) ℚ_[ℓ] := padicIntMatToPadic (ρ τ₁.1).val
  have hΦ_unit : IsUnit Φ.det := by
    change IsUnit ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (ρ frob).val).det
    rw [← RingHom.map_det]
    exact ((Matrix.GeneralLinearGroup.det (ρ frob)).isUnit).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have hU₁_unit : IsUnit U₁.det := by
    change IsUnit ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (ρ τ₁.1).val).det
    rw [← RingHom.map_det]
    exact ((Matrix.GeneralLinearGroup.det (ρ τ₁.1)).isUnit).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have hconj_mat : Φ * U₁ = U₁ ^ q * Φ := by
    let σc : I := ⟨frob * τ₁.1 * frob⁻¹, ‹I.Normal›.conj_mem τ₁.1 τ₁.2 frob⟩
    have hconj_τ₁ : ρ σc.1 = ρ τ₁.1 ^ q := by
      have ht_eq : t_ℓ σc = t_ℓ (τ₁ ^ q) := Multiplicative.toAdd.injective <| by
        rw [ht_frob τ₁, map_pow, toAdd_pow, nsmul_eq_mul]
      simpa [map_pow] using hρ_eq_of_t_eq σc (τ₁ ^ q)
        (hI₁_norm.conj_mem τ₁.1 hτ₁_mem frob) (I₁.pow_mem hτ₁_mem q) ht_eq
    have h1 : ρ frob * ρ τ₁.1 = ρ τ₁.1 ^ q * ρ frob := by
      have h' : ρ frob * ρ τ₁.1 * (ρ frob)⁻¹ = ρ τ₁.1 ^ q := by
        simpa [σc, map_mul, map_inv] using hconj_τ₁
      calc ρ frob * ρ τ₁.1 = (ρ frob * ρ τ₁.1 * (ρ frob)⁻¹) * ρ frob := by group
        _ = ρ τ₁.1 ^ q * ρ frob := by rw [h']
    have hval := congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] ↦
      padicIntMatToPadic X.val) h1
    simpa [Φ, U₁, padicIntMatToPadic_mul, padicIntMatToPadic_pow] using hval
  let D : ℕ := grothendieckQuasiUnipExp q n
  have hD_pos : 0 < D := grothendieckQuasiUnipExp_pos hq n
  have hU₀_unip : (U₁ ^ D - 1) ^ n = 0 :=
    isUnipotent_pow_of_frobConjPow hq hΦ_unit hU₁_unit hconj_mat
  -- Step 4: Nilpotent monodromy operator N := (M * D)⁻¹ • log(U₁^D).
  let MD : ℕ := M * D
  have hMD_pos : 0 < MD := mul_pos hM_pos hD_pos
  have hMD_neQ : (MD : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hMD_pos.ne'
  let U₀ : Matrix (Fin n) (Fin n) ℚ_[ℓ] := U₁ ^ D
  let L₀ : Matrix (Fin n) (Fin n) ℚ_[ℓ] := nilpotentMatrixLog n U₀
  have hL₀_nil : L₀ ^ n = 0 := pow_nilpotentMatrixLog_eq_zero hU₀_unip
  let N : Matrix (Fin n) (Fin n) ℚ_[ℓ] := (MD : ℚ_[ℓ])⁻¹ • L₀
  have hN_nil : N ^ n = 0 := by dsimp [N]; rw [smul_pow, hL₀_nil, smul_zero]
  -- Step 5: Open finite-index normal inertia subgroup I' = I₁ ∩ {σ | ℓ^{v_ℓ(MD)} ∣ t_ℓ(σ)}.
  let v : ℕ := MD.factorization ℓ
  let redv : I →* Multiplicative (ZMod (ℓ ^ v)) :=
    (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := ℓ) v).toAddMonoidHom).comp t_ℓ
  let I' : Subgroup G := I₁ ⊓ (redv.ker).map I.subtype
  have hI'_le_I₁ : I' ≤ I₁ := inf_le_left
  have hI'_le_I : I' ≤ I := le_trans hI'_le_I₁ hI₁_le
  have hmem_I'_iff : ∀ (σ : G), σ ∈ I' ↔
      ∃ hσ : σ ∈ I₁, (ℓ : ℤ_[ℓ]) ^ v ∣ Multiplicative.toAdd (t_ℓ ⟨σ, hI₁_le hσ⟩) := fun σ ↦ by
    refine ⟨fun ⟨h1, ⟨y, hy, hyσ⟩⟩ ↦ ?_, fun ⟨h1, hd⟩ ↦ ?_⟩
    · subst hyσ
      refine ⟨h1, Ideal.mem_span_singleton.mp ?_⟩
      rw [← PadicInt.ker_toZModPow (p := ℓ) v]
      simpa [redv, MonoidHom.mem_ker] using hy
    · refine ⟨h1, ⟨⟨σ, hI₁_le h1⟩, ?_, rfl⟩⟩
      change Multiplicative.ofAdd
        (PadicInt.toZModPow (p := ℓ) v (Multiplicative.toAdd (t_ℓ ⟨σ, hI₁_le h1⟩))) = 1
      have h0 : PadicInt.toZModPow (p := ℓ) v (Multiplicative.toAdd (t_ℓ ⟨σ, hI₁_le h1⟩)) = 0 := by
        change _ ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) v)
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact hd
      rw [h0]; rfl
  have hI'_sub_norm : (I'.subgroupOf I).Normal := ⟨fun σ hσ g ↦ by
    rw [Subgroup.mem_subgroupOf, hmem_I'_iff] at hσ ⊢
    obtain ⟨h1, hd⟩ := hσ
    refine ⟨hI₁_norm.conj_mem σ.1 h1 g.1, ?_⟩
    have ht_eq : Multiplicative.toAdd (t_ℓ (g * σ * g⁻¹)) = Multiplicative.toAdd (t_ℓ σ) := by
      simp [map_mul, map_inv]
    change (ℓ : ℤ_[ℓ]) ^ v ∣ Multiplicative.toAdd (t_ℓ (g * σ * g⁻¹))
    rwa [ht_eq]⟩
  have hI'_fin : (I'.subgroupOf I).FiniteIndex := by
    have hred_fin : redv.ker.FiniteIndex := by
      have _ : NeZero (ℓ ^ v) := ⟨pow_ne_zero v (Fact.out : ℓ.Prime).ne_zero⟩
      have _ : Finite (I ⧸ redv.ker) :=
        Finite.of_equiv redv.range (QuotientGroup.quotientKerEquivRange redv).toEquiv.symm
      exact Subgroup.finiteIndex_of_finite_quotient
    have heq : I'.subgroupOf I = I₁.subgroupOf I ⊓ redv.ker := by
      ext σ; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, I', Subgroup.mem_map,
        Subgroup.coe_subtype, Subtype.coe_inj, exists_eq_right]
    rw [heq]
    let φ : I ⧸ (I₁.subgroupOf I ⊓ redv.ker) → (I ⧸ (I₁.subgroupOf I)) × (I ⧸ redv.ker) :=
      fun q ↦ Quotient.liftOn' q (fun x ↦ (QuotientGroup.mk x, QuotientGroup.mk x))
        fun x y hxy ↦ by
          have hmem : x⁻¹ * y ∈ I₁.subgroupOf I ⊓ redv.ker := QuotientGroup.leftRel_apply.mp hxy
          exact Prod.ext (QuotientGroup.eq.mpr hmem.1) (QuotientGroup.eq.mpr hmem.2)
    have hφ_inj : Function.Injective φ := fun q₁ q₂ hq ↦
      Quotient.inductionOn₂' q₁ q₂ (fun x y h ↦ QuotientGroup.eq.mpr
        ⟨QuotientGroup.eq.mp (congrArg Prod.fst h), QuotientGroup.eq.mp (congrArg Prod.snd h)⟩) hq
    have _ : Finite (I ⧸ (I₁.subgroupOf I)) := Subgroup.finite_quotient_of_finiteIndex
    have _ : Finite (I ⧸ redv.ker) := Subgroup.finite_quotient_of_finiteIndex
    have _ : Finite (I ⧸ (I₁.subgroupOf I ⊓ redv.ker)) := Finite.of_injective φ hφ_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  -- Step 6: Continuous exponential action on all of I' via density of ℕ in ℤ_[ℓ].
  have hs_MD_exp : ∀ x : ℤ_[ℓ],
      padicIntMatToPadic (ρ (s (Multiplicative.ofAdd ((MD : ℤ_[ℓ]) * x))).1).val =
        nilpotentMatrixExp n ((((MD : ℤ_[ℓ]) * x : ℤ_[ℓ]) : ℚ_[ℓ]) • N) := by
    let f₁ : ℤ_[ℓ] → Matrix (Fin n) (Fin n) ℚ_[ℓ] := fun x ↦
      padicIntMatToPadic (ρ (s (Multiplicative.ofAdd ((MD : ℤ_[ℓ]) * x))).1).val
    let f₂ : ℤ_[ℓ] → Matrix (Fin n) (Fin n) ℚ_[ℓ] := fun x ↦
      nilpotentMatrixExp n ((((MD : ℤ_[ℓ]) * x : ℤ_[ℓ]) : ℚ_[ℓ]) • N)
    have hf₁ : Continuous f₁ :=
      continuous_padicIntMatToPadic.comp (hcont.comp (continuous_const.mul continuous_id))
    have hf₂ : Continuous f₂ :=
      (continuous_nilpotentMatrixExp_smul N).comp (continuous_const.mul continuous_id)
    have hagree : ∀ k : ℕ, f₁ (k : ℤ_[ℓ]) = f₂ (k : ℤ_[ℓ]) := fun k ↦ by
      have hs_eq : s (Multiplicative.ofAdd ((MD : ℤ_[ℓ]) * (k : ℤ_[ℓ]))) = τ₁ ^ (D * k) := by
        dsimp only [τ₁]; rw [← map_pow]; congr 1
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, MD, Nat.cast_mul]; ring
      have hlhs : f₁ (k : ℤ_[ℓ]) = U₀ ^ k := by
        dsimp [f₁, U₀, U₁]; rw [hs_eq]
        change padicIntMatToPadic (ρ (τ₁.1 ^ (D * k))).val = _
        rw [map_pow, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow, pow_mul]
      have hrhs : f₂ (k : ℤ_[ℓ]) = U₀ ^ k := by
        simp only [f₂, N, PadicInt.coe_mul, PadicInt.coe_natCast, smul_smul]
        rw [mul_comm (MD : ℚ_[ℓ]), mul_assoc, mul_inv_cancel₀ hMD_neQ, mul_one,
          nilpotentMatrixExp_natCast_smul hL₀_nil k,
          nilpotentMatrixExp_nilpotentMatrixLog hU₀_unip]
      rw [hlhs, hrhs]
    exact fun x ↦ congrFun (PadicInt.denseRange_natCast.equalizer hf₁ hf₂ (funext hagree)) x
  have hI'_exp : ∀ (σ : G) (hσ : σ ∈ I'),
      padicIntMatToPadic (ρ σ).val =
        nilpotentMatrixExp n
          (((Multiplicative.toAdd (t_ℓ ⟨σ, hI'_le_I hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) := by
    intro σ hσ
    obtain ⟨h1, hd⟩ := (hmem_I'_iff σ).mp hσ
    obtain ⟨x, hx⟩ := exists_mul_of_pow_factorization_dvd hMD_pos.ne' hd
    let σ₀ : I := s (Multiplicative.ofAdd ((MD : ℤ_[ℓ]) * x))
    have hσ₀_mem : σ₀.1 ∈ I₁ := by
      have hMD_mul : (MD : ℤ_[ℓ]) * x = (M : ℤ_[ℓ]) * ((D : ℤ_[ℓ]) * x) := by
        dsimp [MD]; push_cast; ring
      simpa [σ₀, hMD_mul] using hs_M_mem ((D : ℤ_[ℓ]) * x)
    have ht_eq : t_ℓ ⟨σ, hI'_le_I hσ⟩ = t_ℓ σ₀ :=
      Multiplicative.toAdd.injective (by rw [hx, hs]; rfl)
    rw [hρ_eq_of_t_eq ⟨σ, hI'_le_I hσ⟩ σ₀ h1 hσ₀_mem ht_eq, hx]
    exact hs_MD_exp x
  have hI'_unip : ∀ (σ : G) (hσ : σ ∈ I'), (padicIntMatToPadic (ρ σ).val - 1) ^ n = 0 :=
    fun σ hσ ↦ by
      rw [hI'_exp σ hσ]
      exact nilpotentMatrixExp_sub_one_pow_zero (by rw [smul_pow, hN_nil, smul_zero])
  -- Helper: τ₀ = s(MD) lies in I' with t_ℓ(τ₀) = MD.
  let τ₀ : I := s (Multiplicative.ofAdd (MD : ℤ_[ℓ]))
  have hτ₀_I' : τ₀.1 ∈ I' := by
    rw [hmem_I'_iff]
    have hτ₀_1 : τ₀.1 ∈ I₁ := by
      have h : (MD : ℤ_[ℓ]) = (M : ℤ_[ℓ]) * (D : ℤ_[ℓ]) := by dsimp [MD]; push_cast; rfl
      simpa [τ₀, h] using hs_M_mem (D : ℤ_[ℓ])
    refine ⟨hτ₀_1, ?_⟩
    rw [show Multiplicative.toAdd (t_ℓ ⟨τ₀.1, hI₁_le hτ₀_1⟩) = (MD : ℤ_[ℓ]) by
      simpa [τ₀] using congrArg Multiplicative.toAdd (hs (Multiplicative.ofAdd (MD : ℤ_[ℓ])))]
    dsimp only [v]
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast (Nat.ordProj_dvd MD ℓ)
  -- Step 7: General G-equivariance ρ(g) * N = c • (N * ρ(g)) and Frobenius conjugation.
  have hG_equiv : ∀ (g : G) (c : ℤ_[ℓ]),
      (∀ σ : I,
        Multiplicative.toAdd (t_ℓ ⟨g * σ.1 * g⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 g⟩) =
          c * Multiplicative.toAdd (t_ℓ σ)) →
      padicIntMatToPadic (ρ g).val * N = (c : ℚ_[ℓ]) • (N * padicIntMatToPadic (ρ g).val) := by
    intro g c hc
    let τc : I := ⟨g * τ₀.1 * g⁻¹, ‹I.Normal›.conj_mem τ₀.1 τ₀.2 g⟩
    have hτc_I' : τc.1 ∈ I' := by
      rw [hmem_I'_iff]
      have hτc_1 : τc.1 ∈ I₁ := hI₁_norm.conj_mem τ₀.1 (hI'_le_I₁ hτ₀_I') g
      refine ⟨hτc_1, ?_⟩
      have htc : Multiplicative.toAdd (t_ℓ ⟨τc.1, hI₁_le hτc_1⟩) = c * (MD : ℤ_[ℓ]) := by
        simpa [τc, τ₀, hs] using hc τ₀
      rw [htc]; dsimp only [v]
      rw [← Nat.cast_pow]
      exact dvd_mul_of_dvd_right (Nat.cast_dvd_cast (Nat.ordProj_dvd MD ℓ)) c
    let Gmat : Matrix (Fin n) (Fin n) ℚ_[ℓ] := padicIntMatToPadic (ρ g).val
    have hG_unit : IsUnit Gmat.det := by
      change IsUnit ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (ρ g).val).det
      rw [← RingHom.map_det]
      exact ((Matrix.GeneralLinearGroup.det (ρ g)).isUnit).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
    have hG_inv : padicIntMatToPadic (ρ g⁻¹).val = Gmat⁻¹ := by
      have hmul : padicIntMatToPadic (ρ g⁻¹).val * Gmat = 1 := by
        rw [← padicIntMatToPadic_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
        exact padicIntMatToPadic_one
      calc padicIntMatToPadic (ρ g⁻¹).val
          = padicIntMatToPadic (ρ g⁻¹).val * (Gmat * Gmat⁻¹) := by
              rw [Matrix.mul_nonsing_inv Gmat hG_unit, Matrix.mul_one]
        _ = Gmat⁻¹ := by rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
    have hconj_exp : nilpotentMatrixExp n (Gmat * ((MD : ℚ_[ℓ]) • N) * Gmat⁻¹) =
        nilpotentMatrixExp n (((c : ℚ_[ℓ]) * (MD : ℚ_[ℓ])) • N) := by
      rw [← conj_nilpotentMatrixExp hG_unit]
      have hL : padicIntMatToPadic (ρ τc.1).val =
          Gmat * nilpotentMatrixExp n ((MD : ℚ_[ℓ]) • N) * Gmat⁻¹ := by
        change padicIntMatToPadic (ρ (g * τ₀.1 * g⁻¹)).val = _
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, padicIntMatToPadic_mul,
          padicIntMatToPadic_mul, hG_inv, hI'_exp τ₀.1 hτ₀_I']
        have ht₀ : Multiplicative.toAdd (t_ℓ ⟨τ₀.1, hI'_le_I hτ₀_I'⟩) = (MD : ℤ_[ℓ]) := by
          simpa [τ₀] using congrArg Multiplicative.toAdd (hs (Multiplicative.ofAdd (MD : ℤ_[ℓ])))
        rw [ht₀, PadicInt.coe_natCast]
      have hR : padicIntMatToPadic (ρ τc.1).val =
          nilpotentMatrixExp n (((c : ℚ_[ℓ]) * (MD : ℚ_[ℓ])) • N) := by
        rw [hI'_exp τc.1 hτc_I']
        have htc' : Multiplicative.toAdd (t_ℓ ⟨τc.1, hI'_le_I hτc_I'⟩) = c * (MD : ℤ_[ℓ]) := by
          simpa [τc, τ₀, hs] using hc τ₀
        rw [htc', PadicInt.coe_mul, PadicInt.coe_natCast]
      rw [← hL, hR]
    have hnil1 : (Gmat * ((MD : ℚ_[ℓ]) • N) * Gmat⁻¹) ^ n = 0 := by
      have hpow_conj : ∀ k : ℕ, (Gmat * ((MD : ℚ_[ℓ]) • N) * Gmat⁻¹) ^ k =
          Gmat * ((MD : ℚ_[ℓ]) • N) ^ k * Gmat⁻¹ := fun k ↦ by
        induction k with
        | zero => simp [Matrix.mul_nonsing_inv Gmat hG_unit]
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          calc Gmat * ((MD : ℚ_[ℓ]) • N) ^ k * Gmat⁻¹ * (Gmat * ((MD : ℚ_[ℓ]) • N) * Gmat⁻¹)
              = Gmat * ((MD : ℚ_[ℓ]) • N) ^ k * (Gmat⁻¹ * Gmat) *
                  ((MD : ℚ_[ℓ]) • N) * Gmat⁻¹ := by simp only [Matrix.mul_assoc]
            _ = Gmat * (((MD : ℚ_[ℓ]) • N) ^ k * ((MD : ℚ_[ℓ]) • N)) * Gmat⁻¹ := by
                  rw [Matrix.nonsing_inv_mul Gmat hG_unit, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
      rw [hpow_conj, smul_pow, hN_nil, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hlog := congrArg (nilpotentMatrixLog n) hconj_exp
    rw [nilpotentMatrixLog_nilpotentMatrixExp hnil1,
      nilpotentMatrixLog_nilpotentMatrixExp (by rw [smul_pow, hN_nil, smul_zero])] at hlog
    have hmulG := congrArg (· * Gmat) hlog
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul Gmat hG_unit, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul] at hmulG
    exact smul_right_injective (M := Matrix (Fin n) (Fin n) ℚ_[ℓ]) hMD_neQ <| by
      change (MD : ℚ_[ℓ]) • (Gmat * N) = (MD : ℚ_[ℓ]) • ((c : ℚ_[ℓ]) • (N * Gmat))
      rw [hmulG, smul_smul, mul_comm]
  -- Step 8: Uniqueness of N and assembly.
  have hN_uniq : ∀ N' : Matrix (Fin n) (Fin n) ℚ_[ℓ], N' ^ n = 0 →
      (∀ (σ : G) (hσ : σ ∈ I'),
        padicIntMatToPadic (ρ σ).val =
          nilpotentMatrixExp n
            (((Multiplicative.toAdd (t_ℓ ⟨σ, hI'_le_I hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N')) →
      N' = N := fun N' hN'nil hN'exp ↦ by
    have ht₀ : Multiplicative.toAdd (t_ℓ ⟨τ₀.1, hI'_le_I hτ₀_I'⟩) = (MD : ℤ_[ℓ]) := by
      simpa [τ₀] using congrArg Multiplicative.toAdd (hs (Multiplicative.ofAdd (MD : ℤ_[ℓ])))
    have heq := (hN'exp τ₀.1 hτ₀_I').symm.trans (hI'_exp τ₀.1 hτ₀_I')
    rw [ht₀, PadicInt.coe_natCast] at heq
    have hlog := congrArg (nilpotentMatrixLog n) heq
    rw [nilpotentMatrixLog_nilpotentMatrixExp (by rw [smul_pow, hN'nil, smul_zero]),
      nilpotentMatrixLog_nilpotentMatrixExp (by rw [smul_pow, hN_nil, smul_zero])] at hlog
    exact smul_right_injective _ hMD_neQ hlog
  have hfrob_arith : Φ * N = (q : ℚ_[ℓ]) • (N * Φ) := by
    simpa [Φ] using hG_equiv frob (q : ℤ_[ℓ]) ht_frob
  have hq_neQ : (q : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hfrob_geom : Φ⁻¹ * N = ((q : ℚ_[ℓ])⁻¹) • (N * Φ⁻¹) :=
    (monodromy_frob_arith_iff_geom hΦ_unit hq_neQ).mp hfrob_arith
  exact ⟨I', hI'_le_I, hI'_sub_norm, hI'_fin, N, hN_nil, fun σ hσ ↦ ⟨hI'_exp σ hσ, hI'_unip σ hσ⟩,
    hfrob_arith, hfrob_geom, hG_equiv, hN_uniq⟩

end GrothendieckMonodromy

/-! ### 4. $N^2 = 0$, Symplectic Orthogonality, Two-Step Monodromy Filtration, and `WDRep` -/

section TwoStepMonodromy

variable {K : Type*} [Field K]

/-- On any $2$-dimensional vector space, every nilpotent monodromy matrix $N \in M_2(K)$
satisfies $N^2 = 0$ and $\exp(t N) = I_2 + t N$. -/
theorem monodromy_sq_eq_zero_fin_two {N : Matrix (Fin 2) (Fin 2) K} (hN : IsNilpotent N) :
    N * N = 0 ∧ ∀ t : K, nilpotentMatrixExp 2 (t • N) = 1 + t • N := by
  refine ⟨(PadicHodge.isNilpotent_iff_mul_self_eq_zero_fin_two_field N).mp hN, fun t ↦ ?_⟩
  change ∑ k ∈ Finset.range 2, (Nat.factorial k : K)⁻¹ • (t • N) ^ k = 1 + t • N
  simp [Finset.sum_range_succ]

private lemma poly_eq_zero_of_eval_natCast [CharZero K] (P : K[X])
    (hP : ∀ m : ℕ, P.eval (m : K) = 0) : P = 0 := by
  classical
  by_contra hne
  have hfin : (Set.range (Nat.cast : ℕ → K)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub : Set.range (Nat.cast : ℕ → K) ⊆ (P.roots.toFinset : Set K) := by
    rintro _ ⟨m, rfl⟩
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP m)))
  exact hfin ((P.roots.toFinset.finite_toSet).subset hsub)

/-- **Symplectic Anti-Self-Adjointness of Monodromy**: if a bilinear form
$B : K^n \times K^n \to K$ (such as the $\ell$-adic Weil pairing on $V_\ell(A)$) is preserved by
$\exp(m N)$ for all $m \in \mathbb{N}$ where $N^n = 0$ ($\mathrm{char}\,K = 0$), then
$B(N u, v) + B(u, N v) = 0$ for all $u, v \in K^n$. -/
theorem monodromy_symplectic_antiSelfAdjoint [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0)
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hB : ∀ (m : ℕ) (u v : Fin n → K),
      B ((nilpotentMatrixExp n ((m : K) • N)) *ᵥ u)
        ((nilpotentMatrixExp n ((m : K) • N)) *ᵥ v) = B u v) :
    ∀ u v : Fin n → K, B (N *ᵥ u) v + B u (N *ᵥ v) = 0 := by
  intro u v
  let S_poly : K[X] :=
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      C (((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
        B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v)) * X ^ (i + j)
  let P : K[X] := S_poly - C (B u v)
  have hPeval : ∀ m : ℕ, P.eval (m : K) = 0 := fun m ↦ by
    have hexp : ∀ w : Fin n → K,
        (nilpotentMatrixExp n ((m : K) • N)) *ᵥ w =
          ∑ k ∈ Finset.range n, ((Nat.factorial k : K)⁻¹ * (m : K) ^ k) • ((N ^ k) *ᵥ w) := by
      intro w
      change (∑ k ∈ Finset.range n, (Nat.factorial k : K)⁻¹ • ((m : K) • N) ^ k) *ᵥ w = _
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]
    have hBm := hB m u v
    rw [hexp u, hexp v, map_sum] at hBm
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul] at hBm
    have hsum : S_poly.eval (m : K) = B u v := by
      change (Polynomial.evalRingHom (m : K)) S_poly = B u v
      dsimp only [S_poly]
      simp_rw [map_sum]
      rw [← hBm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_add]
      ring
    change (S_poly - C (B u v)).eval (m : K) = 0
    rw [Polynomial.eval_sub, hsum, Polynomial.eval_C, sub_self]
  have hc1 : S_poly.coeff 1 = 0 := by
    have h := congrArg (fun Q : K[X] ↦ Q.coeff 1) (poly_eq_zero_of_eval_natCast P hPeval)
    change (S_poly - C (B u v)).coeff 1 = 0 at h
    rwa [Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0),
      sub_zero] at h
  have hc1' : (Polynomial.lcoeff K 1) (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      C (((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
        B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v)) * X ^ (i + j)) = 0 := hc1
  rw [map_sum] at hc1'
  have hcoeff_inner : ∀ i ∈ Finset.range n,
      (Polynomial.lcoeff K 1) (∑ j ∈ Finset.range n,
        C (((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
          B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v)) * X ^ (i + j)) =
      ∑ j ∈ Finset.range n,
        if i + j = 1 then
          ((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
            B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v)
        else 0 := fun i _ ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (C (((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
      B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v)) * X ^ (i + j)).coeff 1 = _
    rw [Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [Finset.sum_congr rfl hcoeff_inner] at hc1'
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hN0 : N = 0 := by simpa using hN
    simp [hN0]
  · have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ Finset.range n := Finset.mem_range.mpr hn2
    have h1erase : 1 ∈ (Finset.range n).erase 0 := Finset.mem_erase.mpr ⟨by omega, h1mem⟩
    have houter : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i + j = 1 then ((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
          B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v) else 0) =
        (∑ j ∈ Finset.range n, if 0 + j = 1 then
          ((Nat.factorial 0 : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
            B ((N ^ 0) *ᵥ u) ((N ^ j) *ᵥ v) else 0) +
        ((∑ j ∈ Finset.range n, if 1 + j = 1 then
          ((Nat.factorial 1 : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
            B ((N ^ 1) *ᵥ u) ((N ^ j) *ᵥ v) else 0) +
        ∑ i ∈ ((Finset.range n).erase 0).erase 1, ∑ j ∈ Finset.range n,
          if i + j = 1 then ((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
            B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v) else 0) := by
      rw [← Finset.add_sum_erase (Finset.range n) _ h0mem,
        ← Finset.add_sum_erase ((Finset.range n).erase 0) _ h1erase]
    rw [houter] at hc1'
    have ht0 : (∑ j ∈ Finset.range n,
        if 0 + j = 1 then ((Nat.factorial 0 : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
          B ((N ^ 0) *ᵥ u) ((N ^ j) *ᵥ v) else 0) = B u (N *ᵥ v) := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · intro h1; exact absurd h1mem h1
    have ht1 : (∑ j ∈ Finset.range n,
        if 1 + j = 1 then ((Nat.factorial 1 : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
          B ((N ^ 1) *ᵥ u) ((N ^ j) *ᵥ v) else 0) = B (N *ᵥ u) v := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · intro h0; exact absurd h0mem h0
    have hrest : ∑ i ∈ ((Finset.range n).erase 0).erase 1,
        ∑ j ∈ Finset.range n,
          (if i + j = 1 then ((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) *
            B ((N ^ i) *ᵥ u) ((N ^ j) *ᵥ v) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [ht0, ht1, hrest, add_zero, add_comm] at hc1'
    exact hc1'

/-- **Grothendieck Orthogonality Relation**: for a nondegenerate bilinear form $B$ on $V$ and an
anti-self-adjoint endomorphism $N : \mathrm{End}_K(V)$ ($B(N u, v) + B(u, N v) = 0$), we have
$\ker(N) = \mathrm{im}(N)^\perp$, and $N^2 = 0$ iff $\mathrm{im}(N)$ is isotropic for $B$. -/
theorem monodromy_sq_eq_zero_of_isotropic_range {V : Type*} [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (hB_nd : ∀ w : V, (∀ u : V, B u w = 0) → w = 0)
    (N : Module.End K V) (hanti : ∀ u v : V, B (N u) v + B u (N v) = 0) :
    (∀ v : V, v ∈ LinearMap.ker N ↔ ∀ u : V, B (N u) v = 0) ∧
      (N * N = 0 ↔ ∀ u v : V, B (N u) (N v) = 0) := by
  have hker : ∀ v : V, v ∈ LinearMap.ker N ↔ ∀ u : V, B (N u) v = 0 := fun v ↦ by
    rw [LinearMap.mem_ker]
    refine ⟨fun hv u ↦ by have h := hanti u v; rwa [hv, map_zero, add_zero] at h,
      fun horth ↦ hB_nd (N v) fun u ↦ by have h := hanti u v; rwa [horth u, zero_add] at h⟩
  refine ⟨hker, ⟨fun hsq u v ↦
      (hker (N v)).mp (LinearMap.mem_ker.mpr (LinearMap.congr_fun hsq v)) u,
    fun hiso ↦ LinearMap.ext fun v ↦
      LinearMap.mem_ker.mp ((hker (N v)).mpr fun u ↦ hiso u v)⟩⟩

/-- When $N^2 = 0$, the image of $N$ lies inside the kernel of $N$:
$0 \le \mathrm{im}(N) \le \ker(N) \le V$. -/
theorem range_le_ker_of_sq_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    {N : Module.End K V} (hN : N * N = 0) :
    LinearMap.range N ≤ LinearMap.ker N := by
  rintro _ ⟨v, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hN v)

/-- **Exact Two-Step Monodromy Weight Filtration**: when $N^2 = 0$ on $V$, Deligne's canonical
monodromy weight filtration `monodromyFiltration N k` collapses explicitly to the two-step chain
$0 \le \mathrm{im}(N) \le \ker(N) \le V$ ($M_{\le -2} = 0$, $M_{-1} = \mathrm{im}(N)$,
$M_0 = \ker(N)$, $M_{\ge 1} = V$). -/
theorem monodromyFiltration_eq_twoStep {V : Type*} [AddCommGroup V] [Module K V]
    {N : Module.End K V} (hN : N * N = 0) :
    (∀ k : ℤ, k ≤ -2 → monodromyFiltration N k = ⊥) ∧
      monodromyFiltration N (-1) = LinearMap.range N ∧
      monodromyFiltration N 0 = LinearMap.ker N ∧
      (∀ k : ℤ, 1 ≤ k → monodromyFiltration N k = ⊤) := by
  have hN2 : N ^ 2 = 0 := by rw [sq]; exact hN
  have hpow_ge2 : ∀ m : ℕ, 2 ≤ m → N ^ m = 0 := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hN2, zero_mul]
  have hm1 : monodromyFiltration N (-1) = LinearMap.range N := by
    refine le_antisymm (iSup₂_le fun a b ↦ iSup_le fun hab ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [Module.End.one_eq_id]
      · rcases Nat.lt_or_ge b 2 with hb2 | hb2
        · have hb1 : b = 1 := by omega
          subst hb1; exact inf_le_right.trans (by simp)
        · rw [hpow_ge2 b hb2]; simp
    · refine le_trans ?_ (le_iSup₂_of_le 1 1 (le_iSup_of_le (by omega) le_rfl))
      simp only [pow_one, le_inf_iff]
      exact ⟨range_le_ker_of_sq_eq_zero hN, le_rfl⟩
  have h0 : monodromyFiltration N 0 = LinearMap.ker N := by
    refine le_antisymm (iSup₂_le fun a b ↦ iSup_le fun hab ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [Module.End.one_eq_id]
      · rcases Nat.lt_or_ge b 2 with hb2 | hb2
        · rcases Nat.eq_zero_or_pos b with rfl | hb
          · have ha1 : a = 1 := by omega
            subst ha1; exact inf_le_left.trans (by simp)
          · have hb1 : b = 1 := by omega
            subst hb1; exact inf_le_right.trans (by simpa using range_le_ker_of_sq_eq_zero hN)
        · rw [hpow_ge2 b hb2]; simp
    · exact le_trans (by simp [Module.End.one_eq_id])
        (le_iSup₂_of_le 1 0 (le_iSup_of_le (by omega) le_rfl))
  exact ⟨fun k hk ↦ monodromyFiltration_eq_bot N hN2 hk, hm1, h0,
    fun k hk ↦ monodromyFiltration_eq_top N hN2 (by omega)⟩

/-- **Two-Step Hard Lefschetz & Toric–Abelian Rank Decomposition**: when $N^2 = 0$ on a
finite-dimensional $K$-vector space $V$, $N$ induces $V / \ker(N) \simeq_K \mathrm{im}(N)$, and
$\dim_K V = 2 \cdot \dim_K \mathrm{im}(N) + \dim_K (\ker(N) / \mathrm{im}(N))$. -/
theorem twoStepMonodromy_hardLefschetz {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {N : Module.End K V} (hN : N * N = 0) :
    Nonempty ((V ⧸ LinearMap.ker N) ≃ₗ[K] LinearMap.range N) ∧
      Module.finrank K V =
        2 * Module.finrank K (LinearMap.range N) +
          Module.finrank K
            (LinearMap.ker N ⧸ (LinearMap.range N).comap (LinearMap.ker N).subtype) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker N
  let S : Submodule K (LinearMap.ker N) := (LinearMap.range N).comap (LinearMap.ker N).subtype
  have hS : S ≃ₗ[K] LinearMap.range N :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1, range_le_ker_of_sq_eq_zero hN y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hq := Submodule.finrank_quotient_add_finrank S
  rw [hS.finrank_eq] at hq
  dsimp only [S] at hq
  exact ⟨⟨N.quotKerEquivRange⟩, by omega⟩

/-- **Two-Dimensional Monodromy Dichotomy**: on a $2$-dimensional vector space $V$ with $N^2 = 0$,
either $N = 0$ ($\mathrm{im}(N) = 0, \ker(N) = V$), or $N \neq 0$ and $\mathrm{im}(N) = \ker(N)$
is a $1$-dimensional line. -/
theorem twoStepMonodromy_fin_two_dichotomy {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 2)
    {N : Module.End K V} (hN : N * N = 0) :
    (N = 0 ∧ LinearMap.range N = ⊥ ∧ LinearMap.ker N = ⊤) ∨
      (N ≠ 0 ∧ LinearMap.range N = LinearMap.ker N ∧
        Module.finrank K (LinearMap.range N) = 1 ∧ Module.finrank K (LinearMap.ker N) = 1) := by
  by_cases h0 : N = 0
  · exact Or.inl ⟨h0, by rw [h0, LinearMap.range_zero], by rw [h0, LinearMap.ker_zero]⟩
  · refine Or.inr ⟨h0, ?_⟩
    have hr_pos : 0 < Module.finrank K (LinearMap.range N) := by
      by_contra hle
      have hbot : LinearMap.range N = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      exact h0 (LinearMap.range_eq_bot.mp hbot)
    have hdec := (twoStepMonodromy_hardLefschetz hN).2
    rw [hdim] at hdec
    have hr1 : Module.finrank K (LinearMap.range N) = 1 := by omega
    have hrn := LinearMap.finrank_range_add_finrank_ker N
    rw [hdim, hr1] at hrn
    have hk1 : Module.finrank K (LinearMap.ker N) = 1 := by omega
    exact ⟨Submodule.eq_of_le_of_finrank_eq (range_le_ker_of_sq_eq_zero hN) (by omega), hr1, hk1⟩

/-- Linear equivalence of $K^n$ induced by an invertible matrix $A \in \mathrm{GL}_n(K)$. -/
@[expose] def matLinearEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toLinearMap := Matrix.toLin' A
  invFun := Matrix.toLin' A⁻¹
  left_inv v := by
    change (A⁻¹).mulVec (A.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  right_inv v := by
    change A.mulVec ((A⁻¹).mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

@[simp] theorem matLinearEquiv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (v : Fin n → K) : matLinearEquiv A hA v = A.mulVec v := rfl

/-- **Associated Weil–Deligne Representation**: packages a representation
$\rho : W \to^* \mathrm{GL}_n(K)$ and nilpotent monodromy operator $N \in M_n(K)$ satisfying
$\rho(w) N = \nu(w) \cdot N \rho(w)$ directly as a `WeilDeligneRep.WDRep K ν (Fin n → K)`. -/
@[expose] def associatedWDRepOfMonodromy {W : Type*} [Group W] {n : ℕ}
    (ν : W →* Kˣ) (ρ : W →* Matrix.GeneralLinearGroup (Fin n) K)
    (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N)
    (hcomm : ∀ w : W, (ρ w).val * N = (ν w : K) • (N * (ρ w).val)) :
    WDRep K ν (Fin n → K) where
  rho :=
    { toFun := fun w ↦ matLinearEquiv (ρ w).val (Matrix.GeneralLinearGroup.det (ρ w)).isUnit
      map_one' := LinearEquiv.ext fun v ↦ by
        simp [matLinearEquiv]
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun v ↦ by
        simp [matLinearEquiv, Matrix.mulVec_mulVec] }
  monodromy := Matrix.toLin' N
  comm_monodromy := fun w ↦ LinearMap.ext fun v ↦ by
    change ((ρ w).val).mulVec (N.mulVec v) = (ν w : K) • N.mulVec (((ρ w).val).mulVec v)
    rw [Matrix.mulVec_mulVec, hcomm w, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  nilpotent_monodromy := by
    obtain ⟨m, hm⟩ := hN
    refine ⟨m, ?_⟩
    have hpow : ∀ k : ℕ, (Matrix.toLin' N) ^ k = Matrix.toLin' (N ^ k) := fun k ↦ by
      induction k with
      | zero => ext v; simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    rw [hpow, hm, map_zero]

@[simp] theorem associatedWDRepOfMonodromy_rho_apply {W : Type*} [Group W] {n : ℕ}
    (ν : W →* Kˣ) (ρ : W →* Matrix.GeneralLinearGroup (Fin n) K)
    (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N)
    (hcomm : ∀ w : W, (ρ w).val * N = (ν w : K) • (N * (ρ w).val)) (w : W) (v : Fin n → K) :
    (associatedWDRepOfMonodromy ν ρ N hN hcomm).rho w v = (ρ w).val.mulVec v := rfl

@[simp] theorem associatedWDRepOfMonodromy_monodromy {W : Type*} [Group W] {n : ℕ}
    (ν : W →* Kˣ) (ρ : W →* Matrix.GeneralLinearGroup (Fin n) K)
    (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N)
    (hcomm : ∀ w : W, (ρ w).val * N = (ν w : K) • (N * (ρ w).val)) :
    (associatedWDRepOfMonodromy ν ρ N hN hcomm).monodromy = Matrix.toLin' N := rfl

end TwoStepMonodromy

end PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction
