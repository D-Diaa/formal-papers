module

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.NoncommProd

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Jordan–Wigner Transformation and Canonical Fermionic Operators on Qubit Registers

This module formalizes the Jordan–Wigner transformation on the $N$-qubit Hilbert space
$\mathcal{H}_N = \ell^2(\mathrm{Fin}\,N \to \mathrm{Bool}, \mathbb{C})$ (`QubitSpace N`),
constructing the parity string operators $S_k = \prod_{l < k} Z_l$, the Hermitian Majorana
fermion operators $a_i$ and $b_i$, and the canonical Dirac fermionic annihilation and creation
operators $c_i$ and $c_i^\dagger$:
1. Jordan–Wigner parity strings (`jordanWignerStringOp`): recursion at $k = 0$ and $k + 1$,
   truncation for $N \le k$, symmetry, involutivity, and sitewise commutation with $Z_j$ (all $j$)
   and $X_j, Y_j$ ($k \le j$) versus anticommutation with $X_j, Y_j$ ($j < k$).
2. Majorana fermion operators (`majoranaAOp`, `majoranaBOp`): Hermitian involutions satisfying the
   canonical Majorana Clifford relations $\{a_i, a_j\} = 2\delta_{ij} I$,
   $\{b_i, b_j\} = 2\delta_{ij} I$, and $\{a_i, b_j\} = 0$.
3. Dirac fermionic ladder operators (`diracAnnihilateOp`, `diracCreateOp`): mutual Hilbert-space
   adjoints satisfying nilpotency $c_i^2 = (c_i^\dagger)^2 = 0$ and the canonical anticommutation
   relations $\{c_i, c_j^\dagger\} = \delta_{ij} I$, $\{c_i, c_j\} = 0$, and
   $\{c_i^\dagger, c_j^\dagger\} = 0$.
4. Inverse spin–Majorana identities, fermionic occupation number operator
   $c_i^\dagger c_i = \frac{1}{2}(I + Z_i)$, nearest-neighbor spin-bilinear formulas for
   $X_i X_{i+1}$ and $Y_i Y_{i+1}$, non-local string factorizations of $X_i X_j$ for $i < j$, and
   Fock vacuum annihilation on the down-spin state $|\mathbf{1}\rangle$.

## Main declarations

- `QuantumInformation.jordanWignerStringOp`: Jordan–Wigner parity string operator
  $S_k = \prod_{l < k} Z_l$ on `QubitSpace N`.
- `QuantumInformation.majoranaAOp`, `QuantumInformation.majoranaBOp`: Hermitian Majorana fermion
  operators $a_i = (-1)^i S_i X_i$ and $b_i = (-1)^i S_i Y_i$.
- `QuantumInformation.diracAnnihilateOp`, `QuantumInformation.diracCreateOp`: canonical fermionic
  annihilation operator $c_i = \frac{1}{2}(a_i - i b_i)$ and creation operator
  $c_i^\dagger = \frac{1}{2}(a_i + i b_i)$.
- `QuantumInformation.anticommutatorOp_majoranaAOp`,
  `QuantumInformation.anticommutatorOp_majoranaBOp`,
  `QuantumInformation.anticommutatorOp_majoranaAOp_majoranaBOp`: canonical Majorana Clifford
  anticommutation relations.
- `QuantumInformation.anticommutatorOp_diracAnnihilateOp_diracCreateOp`,
  `QuantumInformation.anticommutatorOp_diracAnnihilateOp`,
  `QuantumInformation.anticommutatorOp_diracCreateOp`: canonical Dirac fermionic anticommutation
  relations.
- `QuantumInformation.pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp`,
  `QuantumInformation.pauliYOp_eq_jordanWignerStringOp_comp_majoranaBOp`,
  `QuantumInformation.pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp`,
  `QuantumInformation.diracCreateOp_comp_diracAnnihilateOp`: inverse spin–Majorana reconstructions
  and fermionic number operator identity.
- `QuantumInformation.pauliXOp_comp_pauliXOp_of_succ`,
  `QuantumInformation.pauliYOp_comp_pauliYOp_of_succ`,
  `QuantumInformation.pauliXOp_comp_pauliXOp_of_lt`,
  `QuantumInformation.pauliXOp_comp_pauliXOp_of_lt_reduced`: nearest-neighbor and non-local string
  factorizations of two-site Pauli products.
- `QuantumInformation.jordanWignerStringOp_ket_true`,
  `QuantumInformation.majoranaAOp_ket_true`,
  `QuantumInformation.I_smul_majoranaBOp_ket_true`,
  `QuantumInformation.diracAnnihilateOp_ket_true`: action on the Fock vacuum state
  `ket (fun _ : Fin N ↦ true)`.
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

section JordanWignerOperators

/-- Any two multi-qubit Pauli-$Z$ operators commute in `Module.End ℂ (QubitSpace N)`. -/
theorem commute_pauliZOp {N : ℕ} (i j : Fin N) : Commute (pauliZOp i) (pauliZOp j) :=
  sub_eq_zero.mp (commutatorOp_pauliZOp i j)

/-- Pairwise commutativity of multi-qubit Pauli-$Z$ operators across any subset of sites. -/
theorem pairwise_commute_pauliZOp {N : ℕ} (s : Set (Fin N)) :
    s.Pairwise (Function.onFun Commute (pauliZOp (n := N))) :=
  fun _ _ _ _ _ ↦ commute_pauliZOp _ _

/-- The Jordan–Wigner parity string operator $S_k = \prod_{l < k} Z_l$ on `QubitSpace N`. -/
def jordanWignerStringOp {N : ℕ} (k : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)).noncommProd pauliZOp
    (pairwise_commute_pauliZOp _)

/-- Definitional expansion of `jordanWignerStringOp k`. -/
lemma jordanWignerStringOp_def {N : ℕ} (k : ℕ) :
    jordanWignerStringOp (N := N) k =
      (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)).noncommProd pauliZOp
        (pairwise_commute_pauliZOp _) := by
  dsimp only [jordanWignerStringOp]

/-- The first Majorana fermion operator $a_i = (-1)^i S_i X_i$ at site $i \in \mathrm{Fin}\,N$. -/
def majoranaAOp {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((-1 : ℂ) ^ i.1) • (jordanWignerStringOp i.1 ∘ₗ pauliXOp i)

/-- Definitional expansion of `majoranaAOp i`. -/
lemma majoranaAOp_def {N : ℕ} (i : Fin N) :
    majoranaAOp i = ((-1 : ℂ) ^ i.1) • (jordanWignerStringOp i.1 ∘ₗ pauliXOp i) := by
  dsimp only [majoranaAOp]

/-- The second Majorana fermion operator $b_i = (-1)^i S_i Y_i$ at site $i \in \mathrm{Fin}\,N$. -/
noncomputable def majoranaBOp {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((-1 : ℂ) ^ i.1) • (jordanWignerStringOp i.1 ∘ₗ pauliYOp i)

/-- Definitional expansion of `majoranaBOp i`. -/
lemma majoranaBOp_def {N : ℕ} (i : Fin N) :
    majoranaBOp i = ((-1 : ℂ) ^ i.1) • (jordanWignerStringOp i.1 ∘ₗ pauliYOp i) := by
  dsimp only [majoranaBOp]

/-- The Jordan–Wigner fermionic annihilation operator $c_i = \frac{1}{2}(a_i - i b_i)$. -/
noncomputable def diracAnnihilateOp {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / 2 : ℂ)) • (majoranaAOp i - Complex.I • majoranaBOp i)

/-- Definitional expansion of `diracAnnihilateOp i`. -/
lemma diracAnnihilateOp_def {N : ℕ} (i : Fin N) :
    diracAnnihilateOp i = ((1 / 2 : ℂ)) • (majoranaAOp i - Complex.I • majoranaBOp i) := by
  dsimp only [diracAnnihilateOp]

/-- The Jordan–Wigner fermionic creation operator $c_i^\dagger = \frac{1}{2}(a_i + i b_i)$. -/
noncomputable def diracCreateOp {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / 2 : ℂ)) • (majoranaAOp i + Complex.I • majoranaBOp i)

/-- Definitional expansion of `diracCreateOp i`. -/
lemma diracCreateOp_def {N : ℕ} (i : Fin N) :
    diracCreateOp i = ((1 / 2 : ℂ)) • (majoranaAOp i + Complex.I • majoranaBOp i) := by
  dsimp only [diracCreateOp]

end JordanWignerOperators

section PrivateHelpers

private lemma noncommProd_pauliZOp_apply {N : ℕ} (s : Finset (Fin N)) (ψ : QubitSpace N)
    (x : Fin N → Bool) :
    ((s.noncommProd pauliZOp (pairwise_commute_pauliZOp _)) ψ).ofLp x =
      (∏ i ∈ s, (bitSpin (x i) : ℂ)) * ψ.ofLp x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha,
      mul_apply_eq_comp, pauliZOp_apply, ih, mul_assoc]

private lemma filter_lt_succ_eq_insert {N k : ℕ} (hk : k < N) :
    Finset.univ.filter (fun i : Fin N ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma isSymmetric_comp_of_commute {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  calc ⟪(A ∘ₗ B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [hcomm]

private lemma isSymmetric_neg_one_pow_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : ℕ) {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    (((-1 : ℂ) ^ m) • A).IsSymmetric := by
  intro ψ φ
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    map_pow, map_neg, map_one, hA ψ φ]

private lemma neg_one_pow_mul_self (m : ℕ) : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma pauliXOp_comp_pauliZOp_same {N : ℕ} (i : Fin N) :
    pauliXOp i ∘ₗ pauliZOp i = -(pauliZOp i ∘ₗ pauliXOp i) :=
  eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliZOp_same i)

private lemma pauliYOp_comp_pauliXOp_same {N : ℕ} (i : Fin N) :
    pauliYOp i ∘ₗ pauliXOp i = -(pauliXOp i ∘ₗ pauliYOp i) :=
  eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliYOp_same i)

private lemma pauliXOp_comp_pauliYOp_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    pauliXOp i ∘ₗ pauliYOp j = pauliYOp j ∘ₗ pauliXOp i :=
  sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)

private lemma comp_four_anticomm {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {A B C D : V →ₗ[R] V} (hAC : A ∘ₗ C = C ∘ₗ A) (hAD : A ∘ₗ D = D ∘ₗ A)
    (hBD : B ∘ₗ D = D ∘ₗ B) (hBC : B ∘ₗ C = -(C ∘ₗ B)) :
    (A ∘ₗ B) ∘ₗ (C ∘ₗ D) = -((C ∘ₗ D) ∘ₗ (A ∘ₗ B)) := by
  calc (A ∘ₗ B) ∘ₗ (C ∘ₗ D) = A ∘ₗ ((B ∘ₗ C) ∘ₗ D) := by simp only [LinearMap.comp_assoc]
    _ = -(A ∘ₗ (C ∘ₗ (B ∘ₗ D))) := by
          rw [hBC, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc]
    _ = -((A ∘ₗ C) ∘ₗ (D ∘ₗ B)) := by rw [hBD, LinearMap.comp_assoc]
    _ = -(C ∘ₗ ((A ∘ₗ D) ∘ₗ B)) := by rw [hAC, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = -((C ∘ₗ D) ∘ₗ (A ∘ₗ B)) := by rw [hAD]; simp only [LinearMap.comp_assoc]

private lemma card_filter_lt (N k : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)).card = min k N := by
  have hmap : (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)).image Fin.val =
      Finset.range (min k N) := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Nat.lt_min]
    exact ⟨by rintro ⟨i, hik, rfl⟩; exact ⟨hik, i.2⟩,
      by rintro ⟨hmk, hmN⟩; exact ⟨⟨m, hmN⟩, hmk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap, Finset.card_range]

private lemma prod_bitSpin_bitFlip_of_le {N k : ℕ} {j : Fin N} (hkj : k ≤ j.1)
    (x : Fin N → Bool) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (bitSpin (bitFlip j x i) : ℂ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (bitSpin (x i) : ℂ) := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i.1 < k := (Finset.mem_filter.mp hi).2
  have hij : i ≠ j := fun h ↦ by subst h; exact Nat.not_lt_of_ge hkj hik
  rw [bitFlip_ne x hij]

private lemma prod_bitSpin_bitFlip_of_lt {N k : ℕ} {j : Fin N} (hjk : j.1 < k)
    (x : Fin N → Bool) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (bitSpin (bitFlip j x i) : ℂ)) =
      -(∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (bitSpin (x i) : ℂ)) := by
  let s := Finset.univ.filter (fun i : Fin N ↦ i.1 < k)
  have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
  rw [← Finset.mul_prod_erase s _ hj, ← Finset.mul_prod_erase s _ hj, bitFlip_same, bitSpin_not,
    Complex.ofReal_neg, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ by rw [bitFlip_ne x (Finset.ne_of_mem_erase hi)]

end PrivateHelpers

section JordanWignerStringProperties

/-- Coordinate evaluation of `jordanWignerStringOp k` on $\psi \in \mathrm{QubitSpace}(N)$. -/
@[simp, grind =]
theorem jordanWignerStringOp_apply {N : ℕ} (k : ℕ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (jordanWignerStringOp k ψ).ofLp x =
      (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (bitSpin (x i) : ℂ)) * ψ.ofLp x := by
  rw [jordanWignerStringOp_def, noncommProd_pauliZOp_apply]

/-- At $k = 0$, the Jordan–Wigner string operator $S_0$ is the identity operator. -/
@[simp]
theorem jordanWignerStringOp_zero {N : ℕ} :
    jordanWignerStringOp (N := N) 0 = LinearMap.id := by
  ext ψ x; simp [jordanWignerStringOp_apply]

/-- Inductive step for the Jordan–Wigner string operator: for $k < N$,
$S_{k+1} = S_k \circ Z_k$. -/
@[simp]
theorem jordanWignerStringOp_succ {N k : ℕ} (hk : k < N) :
    jordanWignerStringOp (N := N) (k + 1) = jordanWignerStringOp k ∘ₗ pauliZOp ⟨k, hk⟩ := by
  have hnotmem : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter (fun i : Fin N ↦ i.1 < k) := by simp
  ext ψ x
  simp only [jordanWignerStringOp_apply, filter_lt_succ_eq_insert hk,
    Finset.prod_insert hnotmem, LinearMap.comp_apply, pauliZOp_apply]
  ring

/-- For every $k \ge N$, $S_k$ coincides with the total parity operator $S_N$. -/
theorem jordanWignerStringOp_eq_of_le {N k : ℕ} (hk : N ≤ k) :
    jordanWignerStringOp (N := N) k = jordanWignerStringOp N := by
  ext ψ x; simp only [jordanWignerStringOp_apply]; congr 2; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ i.2, fun hi ↦ lt_of_lt_of_le hi hk⟩

/-- For every $k > N$, `jordanWignerStringOp k` simplifies to `jordanWignerStringOp N`. -/
@[simp]
theorem jordanWignerStringOp_of_lt {N k : ℕ} (hk : N < k) :
    jordanWignerStringOp (N := N) k = jordanWignerStringOp N :=
  jordanWignerStringOp_eq_of_le (le_of_lt hk)

/-- Every Jordan–Wigner string operator is symmetric (Hermitian) on `QubitSpace N`. -/
theorem isSymmetric_jordanWignerStringOp {N : ℕ} (k : ℕ) :
    (jordanWignerStringOp (N := N) k).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, jordanWignerStringOp_apply, RCLike.inner_apply, map_mul, map_prod,
    Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every Jordan–Wigner string operator is an involution: $S_k \circ S_k = \mathrm{id}$. -/
@[simp]
theorem jordanWignerStringOp_comp_self {N : ℕ} (k : ℕ) :
    jordanWignerStringOp (N := N) k ∘ₗ jordanWignerStringOp k = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.comp_apply, jordanWignerStringOp_apply, LinearMap.id_apply, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  have hprod :
      (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
        (bitSpin (x i) : ℂ) * (bitSpin (x i) : ℂ)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [← Complex.ofReal_mul, bitSpin_mul_self, Complex.ofReal_one]
  rw [hprod, one_mul]

/-- Action of `jordanWignerStringOp k` on a computational basis ket $|x\rangle$. -/
theorem jordanWignerStringOp_ket {N : ℕ} (k : ℕ) (x : Fin N → Bool) :
    jordanWignerStringOp k (ket x) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (bitSpin (x i) : ℂ)) • ket x := by
  ext y; by_cases hy : y = x <;> simp [hy]

private lemma jordanWignerStringOp_comp_jordanWignerStringOp {N : ℕ} (k l : ℕ) :
    jordanWignerStringOp (N := N) k ∘ₗ jordanWignerStringOp l =
      jordanWignerStringOp l ∘ₗ jordanWignerStringOp k := by
  ext ψ x; simp only [LinearMap.comp_apply, jordanWignerStringOp_apply]; ring

/-- Every Jordan–Wigner string operator commutes with every Pauli-$Z_j$: $[S_k, Z_j] = 0$. -/
@[simp]
theorem commutatorOp_jordanWignerStringOp_pauliZOp {N : ℕ} (k : ℕ) (j : Fin N) :
    commutatorOp (jordanWignerStringOp k) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply,
    WithLp.ofLp_zero, Pi.zero_apply, jordanWignerStringOp_apply, pauliZOp_apply]; ring

/-- Composition form of commutativity between $S_k$ and $Z_j$: $S_k \circ Z_j = Z_j \circ S_k$. -/
theorem jordanWignerStringOp_comp_pauliZOp {N : ℕ} (k : ℕ) (j : Fin N) :
    jordanWignerStringOp k ∘ₗ pauliZOp j = pauliZOp j ∘ₗ jordanWignerStringOp k :=
  sub_eq_zero.mp (commutatorOp_jordanWignerStringOp_pauliZOp k j)

/-- When $k \le j$, $S_k$ commutes with $X_j$: $[S_k, X_j] = 0$. -/
theorem commutatorOp_jordanWignerStringOp_pauliXOp_of_le {N : ℕ} {k : ℕ} {j : Fin N}
    (hkj : k ≤ j.1) : commutatorOp (jordanWignerStringOp k) (pauliXOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply,
    WithLp.ofLp_zero, Pi.zero_apply, jordanWignerStringOp_apply, pauliXOp_apply,
    prod_bitSpin_bitFlip_of_le hkj x, sub_self]

/-- Composition form of commutativity between $S_k$ and $X_j$ for $k \le j$. -/
theorem jordanWignerStringOp_comp_pauliXOp_of_le {N : ℕ} {k : ℕ} {j : Fin N} (hkj : k ≤ j.1) :
    jordanWignerStringOp k ∘ₗ pauliXOp j = pauliXOp j ∘ₗ jordanWignerStringOp k :=
  sub_eq_zero.mp (commutatorOp_jordanWignerStringOp_pauliXOp_of_le hkj)

/-- When $k \le j$, $S_k$ commutes with $Y_j$: $[S_k, Y_j] = 0$. -/
theorem commutatorOp_jordanWignerStringOp_pauliYOp_of_le {N : ℕ} {k : ℕ} {j : Fin N}
    (hkj : k ≤ j.1) : commutatorOp (jordanWignerStringOp k) (pauliYOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply,
    WithLp.ofLp_zero, Pi.zero_apply, jordanWignerStringOp_apply, pauliYOp_apply,
    prod_bitSpin_bitFlip_of_le hkj x]; ring

/-- Composition form of commutativity between $S_k$ and $Y_j$ for $k \le j$. -/
theorem jordanWignerStringOp_comp_pauliYOp_of_le {N : ℕ} {k : ℕ} {j : Fin N} (hkj : k ≤ j.1) :
    jordanWignerStringOp k ∘ₗ pauliYOp j = pauliYOp j ∘ₗ jordanWignerStringOp k :=
  sub_eq_zero.mp (commutatorOp_jordanWignerStringOp_pauliYOp_of_le hkj)

/-- When $j < k$, $S_k$ anticommutes with $X_j$: $\{S_k, X_j\} = 0$. -/
theorem anticommutatorOp_jordanWignerStringOp_pauliXOp_of_lt {N : ℕ} {k : ℕ} {j : Fin N}
    (hjk : j.1 < k) : anticommutatorOp (jordanWignerStringOp k) (pauliXOp j) = 0 := by
  ext ψ x; simp only [anticommutatorOp_apply, LinearMap.zero_apply, PiLp.add_apply,
    WithLp.ofLp_zero, Pi.zero_apply, jordanWignerStringOp_apply, pauliXOp_apply,
    prod_bitSpin_bitFlip_of_lt hjk x]; ring

/-- Composition form of anticommutativity between $S_k$ and $X_j$ for $j < k$. -/
theorem jordanWignerStringOp_comp_pauliXOp_of_lt {N : ℕ} {k : ℕ} {j : Fin N} (hjk : j.1 < k) :
    jordanWignerStringOp k ∘ₗ pauliXOp j = -(pauliXOp j ∘ₗ jordanWignerStringOp k) :=
  eq_neg_of_add_eq_zero_left (anticommutatorOp_jordanWignerStringOp_pauliXOp_of_lt hjk)

/-- When $j < k$, $S_k$ anticommutes with $Y_j$: $\{S_k, Y_j\} = 0$. -/
theorem anticommutatorOp_jordanWignerStringOp_pauliYOp_of_lt {N : ℕ} {k : ℕ} {j : Fin N}
    (hjk : j.1 < k) : anticommutatorOp (jordanWignerStringOp k) (pauliYOp j) = 0 := by
  ext ψ x; simp only [anticommutatorOp_apply, LinearMap.zero_apply, PiLp.add_apply,
    WithLp.ofLp_zero, Pi.zero_apply, jordanWignerStringOp_apply, pauliYOp_apply,
    prod_bitSpin_bitFlip_of_lt hjk x]; ring

/-- Composition form of anticommutativity between $S_k$ and $Y_j$ for $j < k$. -/
theorem jordanWignerStringOp_comp_pauliYOp_of_lt {N : ℕ} {k : ℕ} {j : Fin N} (hjk : j.1 < k) :
    jordanWignerStringOp k ∘ₗ pauliYOp j = -(pauliYOp j ∘ₗ jordanWignerStringOp k) :=
  eq_neg_of_add_eq_zero_left (anticommutatorOp_jordanWignerStringOp_pauliYOp_of_lt hjk)

end JordanWignerStringProperties

section MajoranaCliffordAlgebra

private lemma jordanWignerStringOp_comp_jordanWignerStringOp_comp {N : ℕ} (k : ℕ)
    (T : QubitSpace N →ₗ[ℂ] QubitSpace N) :
    jordanWignerStringOp k ∘ₗ (jordanWignerStringOp k ∘ₗ T) = T := by
  rw [← LinearMap.comp_assoc, jordanWignerStringOp_comp_self, LinearMap.id_comp]

/-- Evaluation of `majoranaAOp i` on a state vector $\psi \in \mathrm{QubitSpace}(N)$. -/
@[simp, grind =]
theorem majoranaAOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    majoranaAOp i ψ = ((-1 : ℂ) ^ i.1) • jordanWignerStringOp i.1 (pauliXOp i ψ) := by
  rw [majoranaAOp_def]; rfl

/-- Evaluation of `majoranaBOp i` on a state vector $\psi \in \mathrm{QubitSpace}(N)$. -/
@[simp, grind =]
theorem majoranaBOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    majoranaBOp i ψ = ((-1 : ℂ) ^ i.1) • jordanWignerStringOp i.1 (pauliYOp i ψ) := by
  rw [majoranaBOp_def]; rfl

/-- Every Majorana operator `majoranaAOp i` is symmetric (Hermitian) on `QubitSpace N`. -/
theorem isSymmetric_majoranaAOp {N : ℕ} (i : Fin N) : (majoranaAOp i).IsSymmetric :=
  isSymmetric_neg_one_pow_smul i.1
    (isSymmetric_comp_of_commute (isSymmetric_jordanWignerStringOp i.1) (isSymmetric_pauliXOp i)
      (jordanWignerStringOp_comp_pauliXOp_of_le (le_refl i.1)))

/-- Every Majorana operator `majoranaBOp i` is symmetric (Hermitian) on `QubitSpace N`. -/
theorem isSymmetric_majoranaBOp {N : ℕ} (i : Fin N) : (majoranaBOp i).IsSymmetric :=
  isSymmetric_neg_one_pow_smul i.1
    (isSymmetric_comp_of_commute (isSymmetric_jordanWignerStringOp i.1) (isSymmetric_pauliYOp i)
      (jordanWignerStringOp_comp_pauliYOp_of_le (le_refl i.1)))

/-- Every Majorana operator `majoranaAOp i` is an involution: $a_i \circ a_i = \mathrm{id}$. -/
@[simp]
theorem majoranaAOp_comp_self {N : ℕ} (i : Fin N) :
    majoranaAOp i ∘ₗ majoranaAOp i = LinearMap.id := by
  rw [majoranaAOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, neg_one_pow_mul_self,
    one_smul, LinearMap.comp_assoc, ← LinearMap.comp_assoc (pauliXOp i),
    ← jordanWignerStringOp_comp_pauliXOp_of_le (le_refl i.1), LinearMap.comp_assoc,
    jordanWignerStringOp_comp_jordanWignerStringOp_comp, pauliXOp_comp_self]

/-- Every Majorana operator `majoranaBOp i` is an involution: $b_i \circ b_i = \mathrm{id}$. -/
@[simp]
theorem majoranaBOp_comp_self {N : ℕ} (i : Fin N) :
    majoranaBOp i ∘ₗ majoranaBOp i = LinearMap.id := by
  rw [majoranaBOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, neg_one_pow_mul_self,
    one_smul, LinearMap.comp_assoc, ← LinearMap.comp_assoc (pauliYOp i),
    ← jordanWignerStringOp_comp_pauliYOp_of_le (le_refl i.1), LinearMap.comp_assoc,
    jordanWignerStringOp_comp_jordanWignerStringOp_comp, pauliYOp_comp_self]

private lemma anticommutatorOp_majoranaAOp_of_lt {N : ℕ} {i j : Fin N} (hij : i.1 < j.1) :
    anticommutatorOp (majoranaAOp i) (majoranaAOp j) = 0 := by
  have h1 := comp_four_anticomm (jordanWignerStringOp_comp_jordanWignerStringOp i.1 j.1)
    (jordanWignerStringOp_comp_pauliXOp_of_le (le_of_lt hij))
    (sub_eq_zero.mp (commutatorOp_pauliXOp i j))
    (eq_neg_of_add_eq_zero_right (anticommutatorOp_jordanWignerStringOp_pauliXOp_of_lt hij))
  rw [majoranaAOp_def, majoranaAOp_def, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_def, h1, neg_add_cancel, smul_zero, smul_zero]

/-- **Canonical Majorana Clifford Anticommutation Relation (Type $a$)**:
$\{a_i, a_j\} = 2\delta_{ij}\,\mathrm{id}$. -/
@[simp]
theorem anticommutatorOp_majoranaAOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (majoranaAOp i) (majoranaAOp j) =
      if i = j then (2 : ℂ) • LinearMap.id else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, anticommutatorOp_self, majoranaAOp_comp_self, two_smul]
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact anticommutatorOp_majoranaAOp_of_lt hlt
    · rw [anticommutatorOp_comm]; exact anticommutatorOp_majoranaAOp_of_lt hgt

private lemma anticommutatorOp_majoranaBOp_of_lt {N : ℕ} {i j : Fin N} (hij : i.1 < j.1) :
    anticommutatorOp (majoranaBOp i) (majoranaBOp j) = 0 := by
  have h1 := comp_four_anticomm (jordanWignerStringOp_comp_jordanWignerStringOp i.1 j.1)
    (jordanWignerStringOp_comp_pauliYOp_of_le (le_of_lt hij))
    (sub_eq_zero.mp (commutatorOp_pauliYOp i j))
    (eq_neg_of_add_eq_zero_right (anticommutatorOp_jordanWignerStringOp_pauliYOp_of_lt hij))
  rw [majoranaBOp_def, majoranaBOp_def, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_def, h1, neg_add_cancel, smul_zero, smul_zero]

/-- **Canonical Majorana Clifford Anticommutation Relation (Type $b$)**:
$\{b_i, b_j\} = 2\delta_{ij}\,\mathrm{id}$. -/
@[simp]
theorem anticommutatorOp_majoranaBOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (majoranaBOp i) (majoranaBOp j) =
      if i = j then (2 : ℂ) • LinearMap.id else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, anticommutatorOp_self, majoranaBOp_comp_self, two_smul]
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact anticommutatorOp_majoranaBOp_of_lt hlt
    · rw [anticommutatorOp_comm]; exact anticommutatorOp_majoranaBOp_of_lt hgt

private lemma anticommutatorOp_majoranaAOp_majoranaBOp_of_lt {N : ℕ} {i j : Fin N}
    (hij : i.1 < j.1) : anticommutatorOp (majoranaAOp i) (majoranaBOp j) = 0 := by
  have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hij
  have h1 := comp_four_anticomm (jordanWignerStringOp_comp_jordanWignerStringOp i.1 j.1)
    (jordanWignerStringOp_comp_pauliYOp_of_le (le_of_lt hij)) (pauliXOp_comp_pauliYOp_of_ne hne)
    (eq_neg_of_add_eq_zero_right (anticommutatorOp_jordanWignerStringOp_pauliXOp_of_lt hij))
  rw [majoranaAOp_def, majoranaBOp_def, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_def, h1, neg_add_cancel, smul_zero, smul_zero]

private lemma anticommutatorOp_majoranaAOp_majoranaBOp_of_gt {N : ℕ} {i j : Fin N}
    (hji : j.1 < i.1) : anticommutatorOp (majoranaAOp i) (majoranaBOp j) = 0 := by
  have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hji
  have h1 := comp_four_anticomm (jordanWignerStringOp_comp_jordanWignerStringOp j.1 i.1)
    (jordanWignerStringOp_comp_pauliXOp_of_le (le_of_lt hji))
    (pauliXOp_comp_pauliYOp_of_ne hne).symm
    (eq_neg_of_add_eq_zero_right (anticommutatorOp_jordanWignerStringOp_pauliYOp_of_lt hji))
  rw [majoranaAOp_def, majoranaBOp_def, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_def, h1, add_neg_cancel, smul_zero, smul_zero]

/-- **Canonical Majorana Clifford Anticommutation Relation (Mixed $a$–$b$)**:
$\{a_i, b_j\} = 0$ for all sites $i, j \in \mathrm{Fin}\,N$. -/
@[simp]
theorem anticommutatorOp_majoranaAOp_majoranaBOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (majoranaAOp i) (majoranaBOp j) = 0 := by
  by_cases hij : i = j
  · subst hij
    have hXY : pauliXOp i ∘ₗ pauliYOp i = -(pauliYOp i ∘ₗ pauliXOp i) :=
      eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliYOp_same i)
    have h1 :
        (jordanWignerStringOp i.1 ∘ₗ pauliXOp i) ∘ₗ (jordanWignerStringOp i.1 ∘ₗ pauliYOp i) =
          -((jordanWignerStringOp i.1 ∘ₗ pauliYOp i) ∘ₗ
            (jordanWignerStringOp i.1 ∘ₗ pauliXOp i)) := by
      calc (jordanWignerStringOp i.1 ∘ₗ pauliXOp i) ∘ₗ (jordanWignerStringOp i.1 ∘ₗ pauliYOp i)
          = jordanWignerStringOp i.1 ∘ₗ
              ((pauliXOp i ∘ₗ jordanWignerStringOp i.1) ∘ₗ pauliYOp i) := by
              simp only [LinearMap.comp_assoc]
        _ = jordanWignerStringOp i.1 ∘ₗ
              (jordanWignerStringOp i.1 ∘ₗ (pauliXOp i ∘ₗ pauliYOp i)) := by
              rw [← jordanWignerStringOp_comp_pauliXOp_of_le (le_refl i.1), LinearMap.comp_assoc]
        _ = -(jordanWignerStringOp i.1 ∘ₗ
              ((jordanWignerStringOp i.1 ∘ₗ pauliYOp i) ∘ₗ pauliXOp i)) := by
              rw [hXY, LinearMap.comp_neg, LinearMap.comp_neg, LinearMap.comp_assoc]
        _ = -((jordanWignerStringOp i.1 ∘ₗ pauliYOp i) ∘ₗ
              (jordanWignerStringOp i.1 ∘ₗ pauliXOp i)) := by
              simp only [LinearMap.comp_assoc]; congr 2
              rw [← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliYOp_of_le (le_refl i.1),
                LinearMap.comp_assoc]
    rw [majoranaAOp_def, majoranaBOp_def, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
      anticommutatorOp_def, h1, neg_add_cancel, smul_zero, smul_zero]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact anticommutatorOp_majoranaAOp_majoranaBOp_of_lt hlt
    · exact anticommutatorOp_majoranaAOp_majoranaBOp_of_gt hgt

/-- **Canonical Majorana Clifford Anticommutation Relation (Mixed $b$–$a$)**:
$\{b_i, a_j\} = 0$ for all sites $i, j \in \mathrm{Fin}\,N$. -/
@[simp]
theorem anticommutatorOp_majoranaBOp_majoranaAOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (majoranaBOp i) (majoranaAOp j) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_majoranaAOp_majoranaBOp]

/-- Distinct $a$-type Majorana operators anticommute: $a_i \circ a_j = -(a_j \circ a_i)$. -/
theorem majoranaAOp_comp_majoranaAOp_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    majoranaAOp i ∘ₗ majoranaAOp j = -(majoranaAOp j ∘ₗ majoranaAOp i) := by
  have h := anticommutatorOp_majoranaAOp i j; simp only [hij, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Distinct $b$-type Majorana operators anticommute: $b_i \circ b_j = -(b_j \circ b_i)$. -/
theorem majoranaBOp_comp_majoranaBOp_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    majoranaBOp i ∘ₗ majoranaBOp j = -(majoranaBOp j ∘ₗ majoranaBOp i) := by
  have h := anticommutatorOp_majoranaBOp i j; simp only [hij, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Every $a$-type Majorana operator anticommutes with every $b$-type Majorana operator. -/
theorem majoranaAOp_comp_majoranaBOp {N : ℕ} (i j : Fin N) :
    majoranaAOp i ∘ₗ majoranaBOp j = -(majoranaBOp j ∘ₗ majoranaAOp i) :=
  eq_neg_of_add_eq_zero_left (anticommutatorOp_majoranaAOp_majoranaBOp i j)

/-- Every $b$-type Majorana operator anticommutes with every $a$-type Majorana operator. -/
theorem majoranaBOp_comp_majoranaAOp {N : ℕ} (i j : Fin N) :
    majoranaBOp i ∘ₗ majoranaAOp j = -(majoranaAOp j ∘ₗ majoranaBOp i) :=
  eq_neg_of_add_eq_zero_left (anticommutatorOp_majoranaBOp_majoranaAOp i j)

end MajoranaCliffordAlgebra

section DiracCAR

/-- Evaluation of `diracAnnihilateOp i` on a state vector $\psi \in \mathrm{QubitSpace}(N)$. -/
@[simp, grind =]
theorem diracAnnihilateOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    diracAnnihilateOp i ψ = ((1 / 2 : ℂ)) • (majoranaAOp i ψ - Complex.I • majoranaBOp i ψ) := by
  rw [diracAnnihilateOp_def]; rfl

/-- Evaluation of `diracCreateOp i` on a state vector $\psi \in \mathrm{QubitSpace}(N)$. -/
@[simp, grind =]
theorem diracCreateOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    diracCreateOp i ψ = ((1 / 2 : ℂ)) • (majoranaAOp i ψ + Complex.I • majoranaBOp i ψ) := by
  rw [diracCreateOp_def]; rfl

/-- Sum reconstruction of the first Majorana operator: $c_i^\dagger + c_i = a_i$. -/
theorem diracCreateOp_add_diracAnnihilateOp {N : ℕ} (i : Fin N) :
    diracCreateOp i + diracAnnihilateOp i = majoranaAOp i := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.add_apply, diracCreateOp_apply, diracAnnihilateOp_apply]; module

/-- Difference reconstruction of the second Majorana operator: $c_i^\dagger - c_i = i b_i$. -/
theorem diracCreateOp_sub_diracAnnihilateOp {N : ℕ} (i : Fin N) :
    diracCreateOp i - diracAnnihilateOp i = Complex.I • majoranaBOp i := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.sub_apply, diracCreateOp_apply, diracAnnihilateOp_apply]
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num

/-- Inner-product adjoint relation: $\langle c_i^\dagger\psi, \varphi \rangle_{\mathbb{C}} =
\langle \psi, c_i\varphi \rangle_{\mathbb{C}}$. -/
theorem inner_diracCreateOp_left {N : ℕ} (i : Fin N) (ψ φ : QubitSpace N) :
    ⟪diracCreateOp i ψ, φ⟫_ℂ = ⟪ψ, diracAnnihilateOp i φ⟫_ℂ := by
  simp only [diracCreateOp_apply, diracAnnihilateOp_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, Complex.conj_I, map_div₀, map_one, map_ofNat]
  rw [isSymmetric_majoranaAOp i ψ φ, isSymmetric_majoranaBOp i ψ φ]; ring

/-- Inner-product adjoint relation: $\langle c_i\psi, \varphi \rangle_{\mathbb{C}} =
\langle \psi, c_i^\dagger\varphi \rangle_{\mathbb{C}}$. -/
theorem inner_diracAnnihilateOp_left {N : ℕ} (i : Fin N) (ψ φ : QubitSpace N) :
    ⟪diracAnnihilateOp i ψ, φ⟫_ℂ = ⟪ψ, diracCreateOp i φ⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) ψ (diracCreateOp i φ), inner_diracCreateOp_left,
    inner_conj_symm]

/-- The Hilbert-space adjoint of `diracAnnihilateOp i` is `diracCreateOp i`. -/
@[simp]
theorem adjoint_diracAnnihilateOp {N : ℕ} (i : Fin N) :
    LinearMap.adjoint (diracAnnihilateOp i) = diracCreateOp i :=
  ((LinearMap.eq_adjoint_iff (diracCreateOp i) (diracAnnihilateOp i)).mpr
    (inner_diracCreateOp_left i)).symm

/-- The Hilbert-space adjoint of `diracCreateOp i` is `diracAnnihilateOp i`. -/
@[simp]
theorem adjoint_diracCreateOp {N : ℕ} (i : Fin N) :
    LinearMap.adjoint (diracCreateOp i) = diracAnnihilateOp i :=
  ((LinearMap.eq_adjoint_iff (diracAnnihilateOp i) (diracCreateOp i)).mpr
    (inner_diracAnnihilateOp_left i)).symm

private lemma anticommutatorOp_dirac_linear_comb {N : ℕ} (α β : ℂ) (i j : Fin N) :
    anticommutatorOp (majoranaAOp i + α • majoranaBOp i) (majoranaAOp j + β • majoranaBOp j) =
      anticommutatorOp (majoranaAOp i) (majoranaAOp j) +
        (α * β) • anticommutatorOp (majoranaBOp i) (majoranaBOp j) := by
  rw [anticommutatorOp_add_left, anticommutatorOp_add_right, anticommutatorOp_add_right,
    anticommutatorOp_smul_left, anticommutatorOp_smul_right, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, anticommutatorOp_majoranaAOp_majoranaBOp,
    anticommutatorOp_majoranaBOp_majoranaAOp, smul_zero, smul_zero, add_zero, zero_add,
    smul_smul]

/-- **Canonical Dirac Fermionic Anticommutation Relation (Creation–Annihilation)**:
$\{c_i, c_j^\dagger\} = \delta_{ij}\,\mathrm{id}$. -/
@[simp]
theorem anticommutatorOp_diracAnnihilateOp_diracCreateOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (diracAnnihilateOp i) (diracCreateOp j) =
      if i = j then LinearMap.id else 0 := by
  have hsub : majoranaAOp i - Complex.I • majoranaBOp i =
      majoranaAOp i + (-Complex.I) • majoranaBOp i := by rw [neg_smul, sub_eq_add_neg]
  rw [diracAnnihilateOp_def, diracCreateOp_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, smul_smul, hsub, anticommutatorOp_dirac_linear_comb,
    anticommutatorOp_majoranaAOp, anticommutatorOp_majoranaBOp]
  have hcoeff : (-Complex.I) * Complex.I = 1 := by simp
  rw [hcoeff, one_smul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← two_smul ℂ, smul_smul]; norm_num
  · simp [hij]

/-- **Canonical Dirac Fermionic Anticommutation Relation (Symmetric)**:
$\{c_i^\dagger, c_j\} = \delta_{ij}\,\mathrm{id}$. -/
@[simp]
theorem anticommutatorOp_diracCreateOp_diracAnnihilateOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (diracCreateOp i) (diracAnnihilateOp j) =
      if i = j then LinearMap.id else 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_diracAnnihilateOp_diracCreateOp]; simp only [eq_comm]

/-- **Canonical Dirac Fermionic Anticommutation Relation (Annihilation–Annihilation)**:
$\{c_i, c_j\} = 0$. -/
@[simp]
theorem anticommutatorOp_diracAnnihilateOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (diracAnnihilateOp i) (diracAnnihilateOp j) = 0 := by
  have hsub : ∀ k : Fin N, majoranaAOp k - Complex.I • majoranaBOp k =
      majoranaAOp k + (-Complex.I) • majoranaBOp k := fun k ↦ by rw [neg_smul, sub_eq_add_neg]
  rw [diracAnnihilateOp_def, diracAnnihilateOp_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, smul_smul, hsub i, hsub j, anticommutatorOp_dirac_linear_comb,
    anticommutatorOp_majoranaAOp, anticommutatorOp_majoranaBOp]
  have hcoeff : (-Complex.I) * (-Complex.I) = -1 := by simp
  rw [hcoeff, neg_one_smul, add_neg_cancel, smul_zero]

/-- **Canonical Dirac Fermionic Anticommutation Relation (Creation–Creation)**:
$\{c_i^\dagger, c_j^\dagger\} = 0$. -/
@[simp]
theorem anticommutatorOp_diracCreateOp {N : ℕ} (i j : Fin N) :
    anticommutatorOp (diracCreateOp i) (diracCreateOp j) = 0 := by
  rw [diracCreateOp_def, diracCreateOp_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, smul_smul, anticommutatorOp_dirac_linear_comb,
    anticommutatorOp_majoranaAOp, anticommutatorOp_majoranaBOp, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]

/-- Pauli exclusion nilpotency of `diracAnnihilateOp i`: $c_i \circ c_i = 0$. -/
@[simp]
theorem diracAnnihilateOp_comp_self {N : ℕ} (i : Fin N) :
    diracAnnihilateOp i ∘ₗ diracAnnihilateOp i = 0 := by
  have h := anticommutatorOp_diracAnnihilateOp i i
  rw [anticommutatorOp_self, ← Nat.cast_smul_eq_nsmul ℂ 2] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Pauli exclusion nilpotency of `diracCreateOp i`: $c_i^\dagger \circ c_i^\dagger = 0$. -/
@[simp]
theorem diracCreateOp_comp_self {N : ℕ} (i : Fin N) :
    diracCreateOp i ∘ₗ diracCreateOp i = 0 := by
  have h := anticommutatorOp_diracCreateOp i i
  rw [anticommutatorOp_self, ← Nat.cast_smul_eq_nsmul ℂ 2] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end DiracCAR

section SpinMajoranaFactorization

/-- Inverse Jordan–Wigner reconstruction of $X_i$: $X_i = (-1)^i S_i \circ a_i$. -/
theorem pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp {N : ℕ} (i : Fin N) :
    pauliXOp i = ((-1 : ℂ) ^ i.1) • (jordanWignerStringOp i.1 ∘ₗ majoranaAOp i) := by
  rw [majoranaAOp_def, LinearMap.comp_smul, smul_smul, neg_one_pow_mul_self, one_smul,
    jordanWignerStringOp_comp_jordanWignerStringOp_comp]

/-- Inverse Jordan–Wigner reconstruction of $Y_i$: $Y_i = (-1)^i S_i \circ b_i$. -/
theorem pauliYOp_eq_jordanWignerStringOp_comp_majoranaBOp {N : ℕ} (i : Fin N) :
    pauliYOp i = ((-1 : ℂ) ^ i.1) • (jordanWignerStringOp i.1 ∘ₗ majoranaBOp i) := by
  rw [majoranaBOp_def, LinearMap.comp_smul, smul_smul, neg_one_pow_mul_self, one_smul,
    jordanWignerStringOp_comp_jordanWignerStringOp_comp]

/-- Inverse Jordan–Wigner reconstruction of $Z_i$: $Z_i = i (b_i \circ a_i)$. -/
theorem pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp {N : ℕ} (i : Fin N) :
    pauliZOp i = Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i) := by
  have hba : majoranaBOp i ∘ₗ majoranaAOp i = (-Complex.I) • pauliZOp i := by
    calc majoranaBOp i ∘ₗ majoranaAOp i
        = (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ i.1)) •
            ((jordanWignerStringOp i.1 ∘ₗ pauliYOp i) ∘ₗ
              (jordanWignerStringOp i.1 ∘ₗ pauliXOp i)) := by
            rw [majoranaBOp_def, majoranaAOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
              smul_smul]
      _ = jordanWignerStringOp i.1 ∘ₗ
            (jordanWignerStringOp i.1 ∘ₗ (pauliYOp i ∘ₗ pauliXOp i)) := by
            rw [neg_one_pow_mul_self, one_smul]; simp only [LinearMap.comp_assoc]
            congr 1; rw [← LinearMap.comp_assoc,
              ← jordanWignerStringOp_comp_pauliYOp_of_le (le_refl i.1), LinearMap.comp_assoc]
      _ = (-Complex.I) • pauliZOp i := by
            rw [jordanWignerStringOp_comp_jordanWignerStringOp_comp, pauliYOp_comp_pauliXOp_same,
              pauliXOp_comp_pauliYOp_same, neg_smul]
  rw [hba, smul_smul]; simp

/-- Fermionic occupation number operator identity:
$c_i^\dagger \circ c_i = \frac{1}{2}(\mathrm{id} + Z_i)$. -/
theorem diracCreateOp_comp_diracAnnihilateOp {N : ℕ} (i : Fin N) :
    diracCreateOp i ∘ₗ diracAnnihilateOp i = ((1 / 2 : ℂ)) • (LinearMap.id + pauliZOp i) := by
  have hprod :
      (majoranaAOp i + Complex.I • majoranaBOp i) ∘ₗ
        (majoranaAOp i - Complex.I • majoranaBOp i) =
        (2 : ℂ) • LinearMap.id + (2 : ℂ) • pauliZOp i := by
    rw [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul,
      majoranaAOp_comp_self, majoranaBOp_comp_self, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      majoranaAOp_comp_majoranaBOp, smul_neg, sub_neg_eq_add,
      ← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, two_smul, two_smul]
    abel
  rw [diracCreateOp_def, diracAnnihilateOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, hprod, ← smul_add, smul_smul]
  norm_num

/-- Dual occupation identity: $c_i \circ c_i^\dagger = \frac{1}{2}(\mathrm{id} - Z_i)$. -/
theorem diracAnnihilateOp_comp_diracCreateOp {N : ℕ} (i : Fin N) :
    diracAnnihilateOp i ∘ₗ diracCreateOp i = ((1 / 2 : ℂ)) • (LinearMap.id - pauliZOp i) := by
  have hcar := anticommutatorOp_diracAnnihilateOp_diracCreateOp i i
  simp only [↓reduceIte, anticommutatorOp_def, diracCreateOp_comp_diracAnnihilateOp] at hcar
  rw [eq_sub_of_add_eq hcar]
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.add_apply]
  module

private lemma majoranaAOp_comp_pauliZOp {N : ℕ} (i : Fin N) :
    majoranaAOp i ∘ₗ pauliZOp i = (-Complex.I) • majoranaBOp i := by
  rw [majoranaAOp_def, majoranaBOp_def, LinearMap.smul_comp, LinearMap.comp_assoc,
    pauliXOp_comp_pauliZOp_same, LinearMap.comp_neg, pauliZOp_comp_pauliXOp_same,
    LinearMap.comp_smul, smul_neg, smul_smul, mul_comm ((-1 : ℂ) ^ i.1) Complex.I, ← smul_smul,
    ← neg_smul]

private lemma majoranaBOp_comp_pauliZOp {N : ℕ} (i : Fin N) :
    majoranaBOp i ∘ₗ pauliZOp i = Complex.I • majoranaAOp i := by
  rw [majoranaBOp_def, majoranaAOp_def, LinearMap.smul_comp, LinearMap.comp_assoc,
    pauliYOp_comp_pauliZOp_same, LinearMap.comp_smul, smul_smul,
    mul_comm ((-1 : ℂ) ^ i.1) Complex.I, ← smul_smul]

private lemma jordanWignerStringOp_comp_majoranaAOp_same {N : ℕ} (i : Fin N) :
    jordanWignerStringOp i.1 ∘ₗ majoranaAOp i = majoranaAOp i ∘ₗ jordanWignerStringOp i.1 := by
  rw [majoranaAOp_def, LinearMap.comp_smul, LinearMap.smul_comp]; congr 1
  rw [jordanWignerStringOp_comp_pauliXOp_of_le (le_refl i.1), LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliXOp_of_le (le_refl i.1),
    LinearMap.comp_assoc]

private lemma jordanWignerStringOp_comp_majoranaBOp_same {N : ℕ} (i : Fin N) :
    jordanWignerStringOp i.1 ∘ₗ majoranaBOp i = majoranaBOp i ∘ₗ jordanWignerStringOp i.1 := by
  rw [majoranaBOp_def, LinearMap.comp_smul, LinearMap.smul_comp]; congr 1
  rw [jordanWignerStringOp_comp_pauliYOp_of_le (le_refl i.1), LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliYOp_of_le (le_refl i.1),
    LinearMap.comp_assoc]

/-- **Nearest-Neighbor Transverse-Field Ising Bilinear**: for adjacent sites $j = i + 1$,
$X_i \circ X_j = i (b_i \circ a_j)$. -/
theorem pauliXOp_comp_pauliXOp_of_succ {N : ℕ} {i j : Fin N} (hj : j.1 = i.1 + 1) :
    pauliXOp i ∘ₗ pauliXOp j = Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j) := by
  have hSj : jordanWignerStringOp (N := N) j.1 = jordanWignerStringOp i.1 ∘ₗ pauliZOp i := by
    have heq : jordanWignerStringOp (N := N) j.1 = jordanWignerStringOp (i.1 + 1) := by rw [hj]
    rw [heq, jordanWignerStringOp_succ i.2]
  have hsign : ((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1) = -1 := by
    rw [hj, pow_succ, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  calc pauliXOp i ∘ₗ pauliXOp j
      = (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1)) •
          ((jordanWignerStringOp i.1 ∘ₗ majoranaAOp i) ∘ₗ
            (jordanWignerStringOp j.1 ∘ₗ majoranaAOp j)) := by
          rw [pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp i,
            pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp j, LinearMap.smul_comp,
            LinearMap.comp_smul, smul_smul]
    _ = -((majoranaAOp i ∘ₗ jordanWignerStringOp i.1) ∘ₗ
          ((jordanWignerStringOp i.1 ∘ₗ pauliZOp i) ∘ₗ majoranaAOp j)) := by
          rw [hsign, neg_one_smul, hSj, jordanWignerStringOp_comp_majoranaAOp_same i]
    _ = Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j) := by
          simp only [LinearMap.comp_assoc]
          rw [jordanWignerStringOp_comp_jordanWignerStringOp_comp, ← LinearMap.comp_assoc,
            majoranaAOp_comp_pauliZOp, LinearMap.smul_comp, neg_smul, neg_neg]

/-- **Nearest-Neighbor $YY$ Bilinear**: for adjacent sites $j = i + 1$,
$Y_i \circ Y_j = -i (a_i \circ b_j)$. -/
theorem pauliYOp_comp_pauliYOp_of_succ {N : ℕ} {i j : Fin N} (hj : j.1 = i.1 + 1) :
    pauliYOp i ∘ₗ pauliYOp j = (-Complex.I) • (majoranaAOp i ∘ₗ majoranaBOp j) := by
  have hSj : jordanWignerStringOp (N := N) j.1 = jordanWignerStringOp i.1 ∘ₗ pauliZOp i := by
    have heq : jordanWignerStringOp (N := N) j.1 = jordanWignerStringOp (i.1 + 1) := by rw [hj]
    rw [heq, jordanWignerStringOp_succ i.2]
  have hsign : ((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1) = -1 := by
    rw [hj, pow_succ, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  calc pauliYOp i ∘ₗ pauliYOp j
      = (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1)) •
          ((jordanWignerStringOp i.1 ∘ₗ majoranaBOp i) ∘ₗ
            (jordanWignerStringOp j.1 ∘ₗ majoranaBOp j)) := by
          rw [pauliYOp_eq_jordanWignerStringOp_comp_majoranaBOp i,
            pauliYOp_eq_jordanWignerStringOp_comp_majoranaBOp j, LinearMap.smul_comp,
            LinearMap.comp_smul, smul_smul]
    _ = -((majoranaBOp i ∘ₗ jordanWignerStringOp i.1) ∘ₗ
          ((jordanWignerStringOp i.1 ∘ₗ pauliZOp i) ∘ₗ majoranaBOp j)) := by
          rw [hsign, neg_one_smul, hSj, jordanWignerStringOp_comp_majoranaBOp_same i]
    _ = (-Complex.I) • (majoranaAOp i ∘ₗ majoranaBOp j) := by
          simp only [LinearMap.comp_assoc]
          rw [jordanWignerStringOp_comp_jordanWignerStringOp_comp, ← LinearMap.comp_assoc,
            majoranaBOp_comp_pauliZOp, LinearMap.smul_comp, neg_smul]

/-- The Majorana parity bilinears $i(b_l \circ a_l) = Z_l$ pairwise commute across all sites. -/
theorem commute_I_smul_majoranaBOp_comp_majoranaAOp {N : ℕ} (l₁ l₂ : Fin N) :
    Commute (Complex.I • (majoranaBOp l₁ ∘ₗ majoranaAOp l₁))
      (Complex.I • (majoranaBOp l₂ ∘ₗ majoranaAOp l₂)) := by
  rw [← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp,
    ← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp]
  exact commute_pauliZOp l₁ l₂

/-- Pairwise commutativity of the Majorana parity bilinears $i(b_l \circ a_l)$ across sites. -/
theorem pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp {N : ℕ} (s : Set (Fin N)) :
    s.Pairwise (Function.onFun Commute
      (fun l : Fin N ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))) :=
  fun _ _ _ _ _ ↦ commute_I_smul_majoranaBOp_comp_majoranaAOp _ _

private lemma noncommProd_majorana_eq_noncommProd_pauliZOp {N : ℕ} (s : Finset (Fin N)) :
    s.noncommProd (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
        (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _) =
      s.noncommProd pauliZOp (pairwise_commute_pauliZOp _) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.noncommProd_empty]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      ← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, ih]

private lemma jordanWignerStringOp_eq_comp_noncommProd_Ico {N : ℕ} {i j : Fin N} (hij : i < j) :
    jordanWignerStringOp j.1 =
      jordanWignerStringOp i.1 ∘ₗ
        (Finset.Ico i j).noncommProd pauliZOp (pairwise_commute_pauliZOp _) := by
  have hunion : Finset.univ.filter (fun l : Fin N ↦ l.1 < j.1) =
      Finset.univ.filter (fun l : Fin N ↦ l.1 < i.1) ∪ Finset.Ico i j := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_Ico, Fin.lt_def, Fin.le_def]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin N ↦ l.1 < i.1)) (Finset.Ico i j) := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1
    simp only [Finset.mem_Ico, Fin.le_def] at hl2; omega
  ext ψ x; simp only [jordanWignerStringOp_apply, hunion, Finset.prod_union hdisj,
    LinearMap.comp_apply, noncommProd_pauliZOp_apply]; ring

/-- **Non-Local Jordan–Wigner String Factorization of $X_i \circ X_j$**: for any sites
$i < j$ in $\mathrm{Fin}\,N$,
$$X_i \circ X_j = (-1)^{i+j}\, a_i \circ \Bigl(\prod_{l \in [i, j)} i\,b_l a_l\Bigr) \circ a_j.$$ -/
theorem pauliXOp_comp_pauliXOp_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    pauliXOp i ∘ₗ pauliXOp j =
      ((-1 : ℂ) ^ (i.1 + j.1)) •
        (majoranaAOp i ∘ₗ
          ((Finset.Ico i j).noncommProd
            (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
            (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _)) ∘ₗ
          majoranaAOp j) := by
  rw [noncommProd_majorana_eq_noncommProd_pauliZOp]
  calc pauliXOp i ∘ₗ pauliXOp j
      = (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1)) •
          ((jordanWignerStringOp i.1 ∘ₗ majoranaAOp i) ∘ₗ
            (jordanWignerStringOp j.1 ∘ₗ majoranaAOp j)) := by
          rw [pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp i,
            pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp j, LinearMap.smul_comp,
            LinearMap.comp_smul, smul_smul]
    _ = ((-1 : ℂ) ^ (i.1 + j.1)) •
          (majoranaAOp i ∘ₗ
            ((Finset.Ico i j).noncommProd pauliZOp (pairwise_commute_pauliZOp _)) ∘ₗ
            majoranaAOp j) := by
          rw [← pow_add, jordanWignerStringOp_eq_comp_noncommProd_Ico hij,
            jordanWignerStringOp_comp_majoranaAOp_same i]
          simp only [LinearMap.comp_assoc, jordanWignerStringOp_comp_jordanWignerStringOp_comp]

/-- **Reduced Non-Local Jordan–Wigner String Factorization of $X_i \circ X_j$**: for any sites
$i < j$ in $\mathrm{Fin}\,N$,
$$X_i \circ X_j = (-1)^{i+j+1}\, (i\,b_i) \circ
\Bigl(\prod_{l \in (i, j)} i\,b_l a_l\Bigr) \circ a_j.$$ -/
theorem pauliXOp_comp_pauliXOp_of_lt_reduced {N : ℕ} {i j : Fin N} (hij : i < j) :
    pauliXOp i ∘ₗ pauliXOp j =
      ((-1 : ℂ) ^ (i.1 + j.1 + 1)) •
        ((Complex.I • majoranaBOp i) ∘ₗ
          ((Finset.Ioo i j).noncommProd
            (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
            (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _)) ∘ₗ
          majoranaAOp j) := by
  have hico : Finset.Ico i j = insert i (Finset.Ioo i j) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp_left Eq.symm |>.imp_right (⟨·, h2⟩),
      fun h ↦ h.elim (fun e ↦ ⟨e ▸ le_rfl, e ▸ hij⟩) (fun ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩)⟩
  have hnotmem : i ∉ Finset.Ioo i j := by simp
  have hprodZ :
      (Finset.Ico i j).noncommProd pauliZOp (pairwise_commute_pauliZOp _) =
        (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i)) ∘ₗ
          (Finset.Ioo i j).noncommProd pauliZOp (pairwise_commute_pauliZOp _) := by
    rw [← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp]; ext ψ x
    simp only [noncommProd_pauliZOp_apply, hico, Finset.prod_insert hnotmem,
      LinearMap.comp_apply, pauliZOp_apply, mul_assoc]
  have hleft :
      majoranaAOp i ∘ₗ (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i)) =
        -(Complex.I • majoranaBOp i) := by
    rw [LinearMap.comp_smul, ← LinearMap.comp_assoc, majoranaAOp_comp_majoranaBOp,
      LinearMap.neg_comp, LinearMap.comp_assoc, majoranaAOp_comp_self, LinearMap.comp_id,
      smul_neg]
  have hassoc :
      majoranaAOp i ∘ₗ
          (((Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i)) ∘ₗ
            (Finset.Ioo i j).noncommProd pauliZOp (pairwise_commute_pauliZOp _)) ∘ₗ
          majoranaAOp j) =
        (majoranaAOp i ∘ₗ (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i))) ∘ₗ
          ((Finset.Ioo i j).noncommProd pauliZOp (pairwise_commute_pauliZOp _) ∘ₗ
            majoranaAOp j) := by
    simp only [LinearMap.comp_assoc]
  rw [pauliXOp_comp_pauliXOp_of_lt hij, noncommProd_majorana_eq_noncommProd_pauliZOp,
    noncommProd_majorana_eq_noncommProd_pauliZOp, hprodZ, hassoc, hleft, LinearMap.neg_comp,
    smul_neg, ← neg_one_smul ℂ, smul_smul, pow_succ, mul_comm _ (-1 : ℂ)]

end SpinMajoranaFactorization

section FockVacuumAction

/-- Action of `jordanWignerStringOp k` on the all-down computational basis state
$|\mathbf{1}\rangle$: $S_k|\mathbf{1}\rangle = (-1)^{\min(k, N)} |\mathbf{1}\rangle$. -/
theorem jordanWignerStringOp_ket_true {N : ℕ} (k : ℕ) :
    jordanWignerStringOp k (ket (fun _ : Fin N ↦ true)) =
      ((-1 : ℂ) ^ (min k N)) • ket (fun _ : Fin N ↦ true) := by
  rw [jordanWignerStringOp_ket]; simp [card_filter_lt N k]

private lemma jordanWignerStringOp_ket_bitFlip_true {N : ℕ} (i : Fin N) :
    jordanWignerStringOp i.1 (ket (bitFlip i (fun _ : Fin N ↦ true))) =
      ((-1 : ℂ) ^ i.1) • ket (bitFlip i (fun _ : Fin N ↦ true)) := by
  rw [jordanWignerStringOp_ket]; congr 1
  have hprod :
      (∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < i.1),
        (bitSpin (bitFlip i (fun _ : Fin N ↦ true) l) : ℂ)) =
        ∏ _l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < i.1), (-1 : ℂ) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := fun h ↦ by subst h; exact Nat.lt_irrefl _ (Finset.mem_filter.mp hl).2
    rw [bitFlip_ne _ hli, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hprod, Finset.prod_const, card_filter_lt N i.1, Nat.min_eq_left (le_of_lt i.2)]

/-- On the down-spin vacuum $|\mathbf{1}\rangle$,
$a_i|\mathbf{1}\rangle = X_i|\mathbf{1}\rangle$. -/
theorem majoranaAOp_ket_true {N : ℕ} (i : Fin N) :
    majoranaAOp i (ket (fun _ : Fin N ↦ true)) =
      pauliXOp i (ket (fun _ : Fin N ↦ true)) := by
  rw [majoranaAOp_apply, pauliXOp_ket, jordanWignerStringOp_ket_bitFlip_true i, smul_smul,
    neg_one_pow_mul_self, one_smul]

/-- On the down-spin vacuum $|\mathbf{1}\rangle$,
$i b_i|\mathbf{1}\rangle = a_i|\mathbf{1}\rangle$. -/
theorem I_smul_majoranaBOp_ket_true {N : ℕ} (i : Fin N) :
    Complex.I • majoranaBOp i (ket (fun _ : Fin N ↦ true)) =
      majoranaAOp i (ket (fun _ : Fin N ↦ true)) := by
  have hcoeff : Complex.I * (((-1 : ℂ) ^ i.1) * (-Complex.I * ((-1 : ℂ) ^ i.1))) = 1 := by
    calc Complex.I * (((-1 : ℂ) ^ i.1) * (-Complex.I * ((-1 : ℂ) ^ i.1)))
        = (Complex.I * (-Complex.I)) * (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ i.1)) := by ring
      _ = 1 := by rw [neg_one_pow_mul_self]; simp
  rw [majoranaBOp_apply, pauliYOp_ket, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one,
    mul_neg_one, LinearMap.map_smul, jordanWignerStringOp_ket_bitFlip_true i, smul_smul,
    smul_smul, smul_smul, majoranaAOp_ket_true, pauliXOp_ket, mul_assoc, mul_assoc, hcoeff,
    one_smul]

/-- **Fock Vacuum Annihilation**: $c_i|\mathbf{1}\rangle = 0$ for every site $i$. -/
theorem diracAnnihilateOp_ket_true {N : ℕ} (i : Fin N) :
    diracAnnihilateOp i (ket (fun _ : Fin N ↦ true)) = 0 := by
  rw [diracAnnihilateOp_apply, I_smul_majoranaBOp_ket_true, sub_self, smul_zero]

/-- Creation from the Fock vacuum $|\mathbf{1}\rangle$:
$c_i^\dagger|\mathbf{1}\rangle = X_i|\mathbf{1}\rangle$. -/
theorem diracCreateOp_ket_true {N : ℕ} (i : Fin N) :
    diracCreateOp i (ket (fun _ : Fin N ↦ true)) =
      pauliXOp i (ket (fun _ : Fin N ↦ true)) := by
  rw [diracCreateOp_apply, I_smul_majoranaBOp_ket_true, majoranaAOp_ket_true, ← two_smul ℂ,
    smul_smul]
  norm_num

/-- Non-vacuity witness on `QubitSpace 2`: $c_0^\dagger|\mathbf{1}\rangle \ne 0$. -/
theorem diracCreateOp_zero_ket_true_ne_zero :
    diracCreateOp (0 : Fin 2) (ket (fun _ : Fin 2 ↦ true)) ≠ 0 := by
  rw [diracCreateOp_ket_true, pauliXOp_ket]; exact ket_ne_zero _

/-- Non-vacuity witness on `QubitSpace 2`: $\{c_0, c_0^\dagger\} \ne 0$. -/
theorem anticommutatorOp_diracAnnihilateOp_diracCreateOp_zero_ne_zero :
    anticommutatorOp (diracAnnihilateOp (0 : Fin 2)) (diracCreateOp (0 : Fin 2)) ≠ 0 := by
  simp only [anticommutatorOp_diracAnnihilateOp_diracCreateOp, ↓reduceIte]
  intro h
  have hket := DFunLike.congr_fun h (ket (fun _ : Fin 2 ↦ false))
  simp only [LinearMap.id_apply, LinearMap.zero_apply] at hket
  exact ket_ne_zero (fun _ : Fin 2 ↦ false) hket

end FockVacuumAction

end QuantumInformation
