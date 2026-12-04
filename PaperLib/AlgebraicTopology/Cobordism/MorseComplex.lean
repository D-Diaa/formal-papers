module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex
import TauCeti.Algebra.Homology.ModuleCat.Finrank

/-!
# Morse Chain Complexes, Morse Inequalities, and Two-Index Normal Forms

This module develops chain-rank, Betti-number, and boundary-rank invariants directly on Mathlib
chain complexes `ChainComplex (ModuleCat R) ℕ`, bridges
`TauCeti.Algebra.Homology.ModuleCat.Finrank`,
`TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex`, and
`TauCeti.Algebra.Homology.ShortComplex.ModuleCat` to prove exact rank-nullity decompositions,
weak and strong Morse inequalities, and the Euler–Poincaré identity over division rings, introduces
the two-index $(k, k + 1)$ normal-form mixin class `ChainComplex.IsTwoIndexComplex` with handle
balance, and constructs the canonical contractible complex `ChainComplex.twoIndexComplex`.

## Main declarations

- `CategoryTheory.ShortComplex.finrank_eq_homology_add_range`: exact dimension decomposition of a
  `ShortComplex (ModuleCat K)` with finite-dimensional middle term.
- `ChainComplex.chainRank`, `ChainComplex.bettiNumber`, `ChainComplex.boundaryRank`: degree-$k$
  chain rank, Betti number, and incoming boundary rank of a `ChainComplex (ModuleCat R) ℕ`, with
  isomorphism and homotopy invariance (`ChainComplex.chainRank_congr`,
  `ChainComplex.bettiNumber_eq_of_homology_iso`, `ChainComplex.bettiNumber_congr`,
  `ChainComplex.bettiNumber_eq_of_homotopyEquiv`, `ChainComplex.boundaryRank_congr`).
- `ChainComplex.chainRank_zero`, `ChainComplex.chainRank_succ`,
  `ChainComplex.chainRank_sub_bettiNumber`, `ChainComplex.bettiNumber_le_chainRank`,
  `ChainComplex.alternating_boundaryRank_eq`, `ChainComplex.strong_morse_inequality`,
  `ChainComplex.euler_poincare_identity`: exact Morse rank equations, weak and strong Morse
  inequalities, and the Euler–Poincaré identity over a division ring.
- `ChainComplex.IsTwoIndexComplex`, `ChainComplex.IsTwoIndexComplex.boundaryRank_eq_zero_of_ne`,
  `ChainComplex.IsTwoIndexComplex.chainRank_self_eq_boundaryRank`,
  `ChainComplex.IsTwoIndexComplex.chainRank_succ_eq_boundaryRank`,
  `ChainComplex.IsTwoIndexComplex.chainRank_succ_eq_self`,
  `ChainComplex.IsTwoIndexComplex.sum_chainRank_eq_two_mul`: two-index $(k, k + 1)$ normal-form
  mixin class and critical-point balance $\sum_{i=0}^N c_i(C) = 2 c_k(C)$.
- `ChainComplex.twoIndexComplex`, `ChainComplex.twoIndexContractingHomotopy`,
  `ChainComplex.isZero_homology_twoIndexComplex`, `ChainComplex.isTwoIndexComplex_twoIndexComplex`,
  `ChainComplex.singleDegreeComplex`: canonical contractible two-index $(k, k + 1)$ chain complex of
  multiplicity $l$, its contracting chain homotopy, and concrete rational witnesses.
-/

@[expose] public section

section ShortComplexRankDecomposition
open CategoryTheory
universe v u

/-- Let $K$ be a division ring and let $S = (X_1 \xrightarrow{f} X_2 \xrightarrow{g} X_3)$ be a
short complex in `ModuleCat K` with $X_2$ finite-dimensional over $K$. Then
$\dim_K X_2 = \dim_K H(S) + \dim_K \mathrm{im}(f) + \dim_K \mathrm{im}(g)$. -/
theorem CategoryTheory.ShortComplex.finrank_eq_homology_add_range {K : Type u} [DivisionRing K]
    (S : ShortComplex (ModuleCat.{v} K)) [Module.Finite K S.X₂] :
    Module.finrank K S.X₂ =
      Module.finrank K S.homology + Module.finrank K (LinearMap.range S.f.hom) +
        Module.finrank K (LinearMap.range S.g.hom) := by
  have hhom := S.finrank_homology_add_finrank_range_f
  have hker := LinearMap.finrank_range_add_finrank_ker S.g.hom
  omega

end ShortComplexRankDecomposition

section MorseChainComplexRanks
open CategoryTheory
universe v u
namespace ChainComplex

section Ring

/-- The degree-$k$ chain rank $c_k(C) = \mathrm{rk}_R(C_k)$ of a `ChainComplex (ModuleCat R) ℕ`. -/
noncomputable def chainRank (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) : ℕ :=
  Module.finrank R (C.X k)

/-- Definitional unfolding of `ChainComplex.chainRank` as `Module.finrank R (C.X k)`. -/
lemma chainRank_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) :
    chainRank R C k = Module.finrank R (C.X k) := rfl

/-- The degree-$k$ Betti number $b_k(C) = \mathrm{rk}_R(H_k(C))$ of a
`ChainComplex (ModuleCat R) ℕ`. -/
noncomputable def bettiNumber (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) : ℕ :=
  Module.finrank R (C.homology k)

/-- Definitional unfolding of `ChainComplex.bettiNumber` as `Module.finrank R (C.homology k)`. -/
lemma bettiNumber_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) :
    bettiNumber R C k = Module.finrank R (C.homology k) := rfl

/-- The degree-$k$ boundary rank $q_k(C) = \mathrm{rk}_R(\mathrm{im}(\partial_{k+1}))$ of a
`ChainComplex (ModuleCat R) ℕ`. -/
noncomputable def boundaryRank (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) : ℕ :=
  Module.finrank R (LinearMap.range (C.d (k + 1) k).hom)

/-- Definitional unfolding of `ChainComplex.boundaryRank` as the rank of
$\mathrm{im}(\partial_{k+1})$. -/
lemma boundaryRank_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) :
    boundaryRank R C k = Module.finrank R (LinearMap.range (C.d (k + 1) k).hom) := rfl

/-- Degree-$k$ chain rank is invariant under chain complex isomorphisms. -/
theorem chainRank_congr {R : Type u} [Ring R]
    {C D : ChainComplex (ModuleCat.{v} R) ℕ} (e : C ≅ D) (k : ℕ) :
    chainRank R C k = chainRank R D k :=
  ((HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) k).mapIso
    e).toLinearEquiv.finrank_eq

/-- Degree-$k$ Betti numbers agree whenever the degree-$k$ homology modules are isomorphic. -/
theorem bettiNumber_eq_of_homology_iso {R : Type u} [Ring R]
    {C D : ChainComplex (ModuleCat.{v} R) ℕ} {k : ℕ} (e : C.homology k ≅ D.homology k) :
    bettiNumber R C k = bettiNumber R D k :=
  e.toLinearEquiv.finrank_eq

/-- Degree-$k$ Betti numbers are invariant under chain complex isomorphisms. -/
theorem bettiNumber_congr {R : Type u} [Ring R]
    {C D : ChainComplex (ModuleCat.{v} R) ℕ} (e : C ≅ D) (k : ℕ) :
    bettiNumber R C k = bettiNumber R D k :=
  bettiNumber_eq_of_homology_iso (HomologicalComplex.homologyMapIso e k)

/-- Degree-$k$ Betti numbers are invariant under chain homotopy equivalences. -/
theorem bettiNumber_eq_of_homotopyEquiv {R : Type u} [Ring R]
    {C D : ChainComplex (ModuleCat.{v} R) ℕ} (e : HomotopyEquiv C D) (k : ℕ) :
    bettiNumber R C k = bettiNumber R D k :=
  bettiNumber_eq_of_homology_iso
    { hom := HomologicalComplex.homologyMap e.hom k
      inv := HomologicalComplex.homologyMap e.inv k
      hom_inv_id := by
        rw [← HomologicalComplex.homologyMap_comp, e.homotopyHomInvId.homologyMap_eq k,
          HomologicalComplex.homologyMap_id]
      inv_hom_id := by
        rw [← HomologicalComplex.homologyMap_comp, e.homotopyInvHomId.homologyMap_eq k,
          HomologicalComplex.homologyMap_id] }

/-- Degree-$k$ boundary ranks are invariant under chain complex isomorphisms. -/
theorem boundaryRank_congr {R : Type u} [Ring R]
    {C D : ChainComplex (ModuleCat.{v} R) ℕ} (e : C ≅ D) (k : ℕ) :
    boundaryRank R C k = boundaryRank R D k := by
  let eSrc : C.X (k + 1) ≃ₗ[R] D.X (k + 1) :=
    ((HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) (k + 1)).mapIso
      e).toLinearEquiv
  let eTgt : C.X k ≃ₗ[R] D.X k :=
    ((HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) k).mapIso e).toLinearEquiv
  have hcomm_fun : ∀ z : C.X (k + 1),
      (D.d (k + 1) k).hom (eSrc z) = eTgt ((C.d (k + 1) k).hom z) := fun z ↦ by
    have hc := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom (e.hom.comm (k + 1) k)) z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    exact hc
  have hmap : Submodule.map eTgt.toLinearMap (LinearMap.range (C.d (k + 1) k).hom) =
      LinearMap.range (D.d (k + 1) k).hom := by
    ext y; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eSrc x, hcomm_fun x⟩
    · rintro ⟨y', rfl⟩
      exact ⟨(C.d (k + 1) k).hom (eSrc.symm y'), ⟨eSrc.symm y', rfl⟩,
        by simpa using (hcomm_fun (eSrc.symm y')).symm⟩
  rw [boundaryRank_def, boundaryRank_def, ← hmap]
  exact (Submodule.equivMapOfInjective eTgt.toLinearMap eTgt.injective _).finrank_eq

end Ring

section NontrivialRing
variable {R : Type u} [Ring R] [Nontrivial R]

/-- When $C_k$ is a subsingleton over a nontrivial ring $R$, $c_k(C) = 0$. -/
theorem chainRank_eq_zero_of_subsingleton (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    [Subsingleton (C.X k)] : chainRank R C k = 0 :=
  Module.finrank_zero_of_subsingleton

/-- When $H_k(C)$ is a subsingleton over a nontrivial ring $R$, $b_k(C) = 0$. -/
theorem bettiNumber_eq_zero_of_subsingleton (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    [Subsingleton (C.homology k)] : bettiNumber R C k = 0 :=
  Module.finrank_zero_of_subsingleton

/-- When $\partial_{k+1} : C_{k+1} \to C_k$ is zero over a nontrivial ring $R$, $q_k(C) = 0$. -/
theorem boundaryRank_eq_zero_of_d_eq_zero {C : ChainComplex (ModuleCat.{v} R) ℕ} {k : ℕ}
    (hd : C.d (k + 1) k = 0) : boundaryRank R C k = 0 := by
  rw [boundaryRank_def, hd, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]

end NontrivialRing

section DivisionRing
variable {K : Type u} [DivisionRing K]

/-- Over a division ring $K$, if `C.sc k` is exact, then the $k$-th Betti number vanishes. -/
theorem bettiNumber_eq_zero_of_exact {C : ChainComplex (ModuleCat.{v} K) ℕ} {k : ℕ}
    (hex : (C.sc k).Exact) : bettiNumber K C k = 0 := by
  have hsurj : Function.Surjective (C.sc k).moduleCatToCycles :=
    (ShortComplex.exact_iff_surjective_moduleCatToCycles (C.sc k)).mp hex
  have : Subsingleton (C.sc k).moduleCatLeftHomologyData.H := by
    dsimp [ShortComplex.moduleCatLeftHomologyData]
    rw [LinearMap.range_eq_top.mpr hsurj]
    infer_instance
  have : Subsingleton (C.homology k) :=
    (C.sc k).moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton
  exact bettiNumber_eq_zero_of_subsingleton C k

/-- Over a division ring $K$ with finite-dimensional $C_k$, $q_k(C) = 0$ if and only if
$\partial_{k+1} = 0$. -/
theorem boundaryRank_eq_zero_iff {C : ChainComplex (ModuleCat.{v} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X k)] : boundaryRank K C k = 0 ↔ C.d (k + 1) k = 0 := by
  refine ⟨fun hq ↦ ?_, boundaryRank_eq_zero_of_d_eq_zero⟩
  rw [boundaryRank_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hq
  exact ModuleCat.hom_ext hq

/-- Over a division ring $K$ with finite-dimensional $C_k$, $1 \le q_k(C)$ iff
$\partial_{k+1} \neq 0$. -/
theorem one_le_boundaryRank_iff {C : ChainComplex (ModuleCat.{v} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X k)] : 1 ≤ boundaryRank K C k ↔ C.d (k + 1) k ≠ 0 := by
  rw [ne_eq, ← boundaryRank_eq_zero_iff (K := K)]; omega

/-- Degree-$0$ Morse rank identity for a chain complex $C$ over a division ring $K$ with
finite-dimensional $C_0$: $c_0(C) = b_0(C) + q_0(C)$. -/
theorem chainRank_zero (C : ChainComplex (ModuleCat.{v} K) ℕ) [Module.Finite K (C.X 0)] :
    chainRank K C 0 = bettiNumber K C 0 + boundaryRank K C 0 :=
  C.finrank_X_zero

/-- Successor-degree Morse rank identity for a chain complex $C$ over a division ring $K$ with
finite-dimensional $C_{k+1}$: $c_{k+1}(C) = b_{k+1}(C) + q_{k+1}(C) + q_k(C)$. -/
theorem chainRank_succ (C : ChainComplex (ModuleCat.{v} K) ℕ) (k : ℕ)
    [Module.Finite K (C.X (k + 1))] :
    chainRank K C (k + 1) =
      bettiNumber K C (k + 1) + boundaryRank K C (k + 1) + boundaryRank K C k :=
  C.finrank_X_succ k

/-- Unified integer Morse rank identity in every degree $k \in \mathbb{N}$:
$c_k(C) - b_k(C) = q_k(C) + q_{k-1}(C)$ (with $q_{-1}(C) = 0$ at $k = 0$). -/
theorem chainRank_sub_bettiNumber (C : ChainComplex (ModuleCat.{v} K) ℕ) (k : ℕ)
    [Module.Finite K (C.X k)] :
    (chainRank K C k : ℤ) - (bettiNumber K C k : ℤ) =
      (boundaryRank K C k : ℤ) + if k = 0 then 0 else (boundaryRank K C (k - 1) : ℤ) := by
  cases k with
  | zero => have h0 := chainRank_zero C; simp only [ite_true]; omega
  | succ m =>
    have hm := chainRank_succ C m
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    omega

/-- Weak Morse inequality: for every chain complex $C$ over a division ring $K$ and every degree
$k \in \mathbb{N}$ with $C_k$ finite-dimensional, $b_k(C) \le c_k(C)$. -/
theorem bettiNumber_le_chainRank (C : ChainComplex (ModuleCat.{v} K) ℕ) (k : ℕ)
    [Module.Finite K (C.X k)] : bettiNumber K C k ≤ chainRank K C k :=
  C.finrank_homology_le_finrank_X k

/-- Lacunary vanishing of homology: if $C_k$ is finite-dimensional and $c_k(C) = 0$, then
$b_k(C) = 0$. -/
theorem bettiNumber_eq_zero_of_chainRank_eq_zero {C : ChainComplex (ModuleCat.{v} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X k)] (hc : chainRank K C k = 0) : bettiNumber K C k = 0 :=
  Nat.eq_zero_of_le_zero (hc ▸ bettiNumber_le_chainRank C k)

/-- If $C_k$ is finite-dimensional and $1 \le q_k(C)$, then $1 \le c_k(C)$. -/
theorem one_le_chainRank_of_one_le_boundaryRank {C : ChainComplex (ModuleCat.{v} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X k)] (hq : 1 ≤ boundaryRank K C k) : 1 ≤ chainRank K C k :=
  hq.trans (Submodule.finrank_le (LinearMap.range (C.d (k + 1) k).hom))

/-- If $C_{k+1}$ is finite-dimensional and $1 \le q_k(C)$, then $1 \le c_{k+1}(C)$. -/
theorem one_le_chainRank_succ_of_one_le_boundaryRank {C : ChainComplex (ModuleCat.{v} K) ℕ}
    {k : ℕ} [Module.Finite K (C.X (k + 1))] (hq : 1 ≤ boundaryRank K C k) :
    1 ≤ chainRank K C (k + 1) := by
  have hs := chainRank_succ C k; omega

/-- Exact alternating telescoping formula: for any degreewise finite-dimensional chain complex $C$
over a division ring $K$ and every degree $k \in \mathbb{N}$,
$\sum_{i=0}^k (-1)^{k-i} (c_i(C) - b_i(C)) = q_k(C)$. -/
theorem alternating_boundaryRank_eq (C : ChainComplex (ModuleCat.{v} K) ℕ)
    [∀ i, Module.Finite K (C.X i)] (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - i) * ((chainRank K C i : ℤ) - (bettiNumber K C i : ℤ)) =
      (boundaryRank K C k : ℤ) := by
  have htau := C.sum_range_finrank_X_eq_sum_range_finrank_homology_add k (fun _ _ ↦ inferInstance)
  have hsign : ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - i) * ((chainRank K C i : ℤ) - (bettiNumber K C i : ℤ)) =
      (-1 : ℤ) ^ k * (∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (chainRank K C i : ℤ) -
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (bettiNumber K C i : ℤ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (-1 : ℤ) ^ k * (-1 : ℤ) ^ i = (-1 : ℤ) ^ (k - i) := by
      have h2 : k + i = 2 * i + (k - i) := by omega
      rw [← pow_add, h2, pow_add, pow_mul]; norm_num
    rw [← mul_sub, ← mul_assoc, hpow]
  rw [hsign]
  change (-1 : ℤ) ^ k * (∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (Module.finrank K (C.X i) : ℤ) -
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (Module.finrank K (C.homology i) : ℤ)) =
    (Module.finrank K (LinearMap.range (C.d (k + 1) k).hom) : ℤ)
  rw [htau, add_sub_cancel_left, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Strong Morse inequality: for any degreewise finite-dimensional chain complex $C$ over a
division ring $K$ and every degree $k \in \mathbb{N}$,
$\sum_{i=0}^k (-1)^{k-i} b_i(C) \le \sum_{i=0}^k (-1)^{k-i} c_i(C)$. -/
theorem strong_morse_inequality (C : ChainComplex (ModuleCat.{v} K) ℕ)
    [∀ i, Module.Finite K (C.X i)] (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (bettiNumber K C i : ℤ) ≤
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (chainRank K C i : ℤ) := by
  have hdiff : ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (chainRank K C i : ℤ) -
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (bettiNumber K C i : ℤ) =
      (boundaryRank K C k : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (alternating_boundaryRank_eq C k)
  omega

/-- Euler–Poincaré identity up to cutoff degree $N$: if $C$ is degreewise finite-dimensional over
$K$ and $q_N(C) = 0$, then $\sum_{i=0}^N (-1)^i c_i(C) = \sum_{i=0}^N (-1)^i b_i(C)$. -/
theorem euler_poincare_identity {C : ChainComplex (ModuleCat.{v} K) ℕ}
    [∀ i, Module.Finite K (C.X i)] {N : ℕ} (hqN : boundaryRank K C N = 0) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (chainRank K C i : ℤ) =
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (bettiNumber K C i : ℤ) :=
  C.sum_range_finrank_X_eq_sum_range_finrank_homology (fun _ _ ↦ inferInstance)
    (boundaryRank_eq_zero_iff.mp hqN)

end DivisionRing

end ChainComplex
end MorseChainComplexRanks

section TwoIndexNormalForms
open CategoryTheory
universe v u
namespace ChainComplex

/-- Mixin class characterizing an $\mathbb{N}$-indexed chain complex $C$ in `ModuleCat K` in
two-index $(k, k + 1)$ normal form of cutoff dimension $N$: $k + 1 \le N$, $q_N(C) = 0$, all Betti
numbers up to degree $N$ vanish, and all chain ranks up to degree $N$ outside $\{k, k + 1\}$
vanish. -/
class IsTwoIndexComplex (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{v} K) ℕ) (N k : ℕ) : Prop where
  /-- The two active degrees $k$ and $k + 1$ lie within the cutoff dimension $N$. -/
  succ_le : k + 1 ≤ N
  /-- The top boundary rank $q_N(C)$ vanishes. -/
  boundaryRank_top : boundaryRank K C N = 0
  /-- Every Betti number $b_i(C)$ up to degree $N$ vanishes. -/
  bettiNumber_eq_zero : ∀ i ≤ N, bettiNumber K C i = 0
  /-- Every chain rank $c_i(C)$ up to degree $N$ outside $\{k, k + 1\}$ vanishes. -/
  chainRank_eq_zero_of_ne : ∀ i ≤ N, i ≠ k → i ≠ k + 1 → chainRank K C i = 0

/-- Logical characterization of `ChainComplex.IsTwoIndexComplex` in terms of its four rank
and vanishing axioms. -/
@[simp, grind =]
lemma isTwoIndexComplex_iff {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{v} K) ℕ} {N k : ℕ} :
    IsTwoIndexComplex K C N k ↔
      k + 1 ≤ N ∧ boundaryRank K C N = 0 ∧ (∀ i ≤ N, bettiNumber K C i = 0) ∧
        (∀ i ≤ N, i ≠ k → i ≠ k + 1 → chainRank K C i = 0) :=
  ⟨fun h ↦ ⟨h.succ_le, h.boundaryRank_top, h.bettiNumber_eq_zero, h.chainRank_eq_zero_of_ne⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Propositional equality unfolding `ChainComplex.IsTwoIndexComplex` into its four axioms. -/
lemma isTwoIndexComplex_def (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{v} K) ℕ) (N k : ℕ) :
    IsTwoIndexComplex K C N k =
      (k + 1 ≤ N ∧ boundaryRank K C N = 0 ∧ (∀ i ≤ N, bettiNumber K C i = 0) ∧
        (∀ i ≤ N, i ≠ k → i ≠ k + 1 → chainRank K C i = 0)) :=
  propext isTwoIndexComplex_iff

/-- In a two-index $(k, k + 1)$ normal form of cutoff dimension $N$, $k \le N$. -/
theorem IsTwoIndexComplex.le {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{v} K) ℕ} {N k : ℕ} (hC : IsTwoIndexComplex K C N k) : k ≤ N :=
  Nat.le_of_succ_le hC.succ_le

/-- Transfer of `IsTwoIndexComplex` along an isomorphism of chain complexes. -/
theorem IsTwoIndexComplex.of_iso {K : Type u} [DivisionRing K]
    {C D : ChainComplex (ModuleCat.{v} K) ℕ} {N k : ℕ}
    (hC : IsTwoIndexComplex K C N k) (e : C ≅ D) : IsTwoIndexComplex K D N k where
  succ_le := hC.succ_le
  boundaryRank_top := (boundaryRank_congr e N).symm.trans hC.boundaryRank_top
  bettiNumber_eq_zero i hi := (bettiNumber_congr e i).symm.trans (hC.bettiNumber_eq_zero i hi)
  chainRank_eq_zero_of_ne i hi hik hik1 :=
    (chainRank_congr e i).symm.trans (hC.chainRank_eq_zero_of_ne i hi hik hik1)

/-- Isomorphic chain complexes satisfy `IsTwoIndexComplex` simultaneously. -/
theorem isTwoIndexComplex_congr {K : Type u} [DivisionRing K]
    {C D : ChainComplex (ModuleCat.{v} K) ℕ} (e : C ≅ D) (N k : ℕ) :
    IsTwoIndexComplex K C N k ↔ IsTwoIndexComplex K D N k :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

section Consequences
variable {K : Type u} [DivisionRing K] {C : ChainComplex (ModuleCat.{v} K) ℕ} {N k : ℕ}
  [∀ i, Module.Finite K (C.X i)]

/-- In a degreewise finite-dimensional two-index $(k, k + 1)$ chain complex of cutoff dimension $N$,
every boundary rank $q_i(C)$ for $i \le N$ with $i \neq k$ vanishes. -/
theorem IsTwoIndexComplex.boundaryRank_eq_zero_of_ne (hC : IsTwoIndexComplex K C N k)
    {i : ℕ} (hi : i ≤ N) (hik : i ≠ k) : boundaryRank K C i = 0 := by
  by_cases hik1 : i = k + 1
  · subst hik1
    by_cases hN : k + 1 = N
    · rw [hN]; exact hC.boundaryRank_top
    · have hk2 : (k + 1) + 1 ≤ N := by omega
      have hc := hC.chainRank_eq_zero_of_ne ((k + 1) + 1) hk2 (by omega) (by omega)
      have hs := chainRank_succ (K := K) C (k + 1); omega
  · have hc := hC.chainRank_eq_zero_of_ne i hi hik hik1
    exact Nat.eq_zero_of_le_zero
      (hc ▸ Submodule.finrank_le (LinearMap.range (C.d (i + 1) i).hom))

/-- In a degreewise finite-dimensional two-index $(k, k + 1)$ chain complex, $c_k(C) = q_k(C)$. -/
theorem IsTwoIndexComplex.chainRank_self_eq_boundaryRank (hC : IsTwoIndexComplex K C N k) :
    chainRank K C k = boundaryRank K C k := by
  have hk : k ≤ N := hC.le
  have hbk : bettiNumber K C k = 0 := hC.bettiNumber_eq_zero k hk
  cases k with
  | zero => have h0 := chainRank_zero (K := K) C; omega
  | succ m =>
    have hqm : boundaryRank K C m = 0 := hC.boundaryRank_eq_zero_of_ne (by omega) (by omega)
    have hs := chainRank_succ (K := K) C m; omega

/-- In a degreewise finite-dimensional two-index $(k, k + 1)$ chain complex,
$c_{k+1}(C) = q_k(C)$. -/
theorem IsTwoIndexComplex.chainRank_succ_eq_boundaryRank (hC : IsTwoIndexComplex K C N k) :
    chainRank K C (k + 1) = boundaryRank K C k := by
  have hbk1 : bettiNumber K C (k + 1) = 0 := hC.bettiNumber_eq_zero (k + 1) hC.succ_le
  have hqk1 : boundaryRank K C (k + 1) = 0 := hC.boundaryRank_eq_zero_of_ne hC.succ_le (by omega)
  have hs := chainRank_succ (K := K) C k; omega

/-- Handle-balance identity: in a degreewise finite-dimensional two-index $(k, k + 1)$ chain
complex, $c_{k+1}(C) = c_k(C)$. -/
theorem IsTwoIndexComplex.chainRank_succ_eq_self (hC : IsTwoIndexComplex K C N k) :
    chainRank K C (k + 1) = chainRank K C k := by
  rw [hC.chainRank_succ_eq_boundaryRank, hC.chainRank_self_eq_boundaryRank]

/-- Critical-point doubling identity: in a degreewise finite-dimensional two-index $(k, k + 1)$
chain complex of cutoff dimension $N$, $\sum_{i=0}^N c_i(C) = 2 c_k(C)$. -/
theorem IsTwoIndexComplex.sum_chainRank_eq_two_mul (hC : IsTwoIndexComplex K C N k) :
    ∑ i ∈ Finset.range (N + 1), chainRank K C i = 2 * chainRank K C k := by
  have hk_succ : k + 1 ≤ N := hC.succ_le
  have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hk1_mem : k + 1 ∈ (Finset.range (N + 1)).erase k :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk1_mem]
  suffices ∑ x ∈ ((Finset.range (N + 1)).erase k).erase (k + 1), chainRank K C x = 0 by
    rw [this, add_zero, hC.chainRank_succ_eq_self, two_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finset.mem_erase, Finset.mem_range] at hi
  exact hC.chainRank_eq_zero_of_ne i (by omega) hi.2.1 hi.1

end Consequences
end ChainComplex
end TwoIndexNormalForms

section CanonicalTwoIndexComplex
open CategoryTheory
universe u
namespace ChainComplex

/-- Degree-$i$ rank multiplicity of `twoIndexComplex`: $l$ at $i \in \{k, k + 1\}$ and $0$
elsewhere. -/
def twoIndexMultiplicity (k l i : ℕ) : ℕ := if i = k ∨ i = k + 1 then l else 0

/-- Definitional unfolding of `ChainComplex.twoIndexMultiplicity`. -/
lemma twoIndexMultiplicity_def (k l i : ℕ) :
    twoIndexMultiplicity k l i = if i = k ∨ i = k + 1 then l else 0 := rfl

/-- In degree $k$, `twoIndexMultiplicity k l` equals $l$. -/
@[simp, grind =] lemma twoIndexMultiplicity_self (k l : ℕ) : twoIndexMultiplicity k l k = l := by
  simp [twoIndexMultiplicity]

/-- In degree $k + 1$, `twoIndexMultiplicity k l` equals $l$. -/
@[simp, grind =]
lemma twoIndexMultiplicity_succ (k l : ℕ) : twoIndexMultiplicity k l (k + 1) = l := by
  simp [twoIndexMultiplicity]

/-- Outside $\{k, k + 1\}$, `twoIndexMultiplicity k l` vanishes. -/
@[simp, grind =]
lemma twoIndexMultiplicity_of_ne (k l : ℕ) {i : ℕ} (hik : i ≠ k) (hik1 : i ≠ k + 1) :
    twoIndexMultiplicity k l i = 0 := by simp [twoIndexMultiplicity, hik, hik1]

/-- At multiplicity $l = 0$, `twoIndexMultiplicity k 0 i` vanishes in every degree $i$. -/
@[simp, grind =] lemma twoIndexMultiplicity_zero (k i : ℕ) : twoIndexMultiplicity k 0 i = 0 := by
  simp [twoIndexMultiplicity]

/-- Degree-$n$ differential of the canonical two-index complex: the identity isomorphism
$R^l \to R^l$ at $n = k$, and $0$ for $n \neq k$. -/
def twoIndexDiff (R : Type u) [Ring R] (k l n : ℕ) :
    ModuleCat.of R (Fin (twoIndexMultiplicity k l (n + 1)) → R) ⟶
      ModuleCat.of R (Fin (twoIndexMultiplicity k l n) → R) :=
  if h : n = k then
    ModuleCat.ofHom
      { toFun := fun v j ↦
          v (Fin.cast (by rw [h, twoIndexMultiplicity_self, twoIndexMultiplicity_succ]) j)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  else 0

/-- Definitional unfolding of `ChainComplex.twoIndexDiff`. -/
lemma twoIndexDiff_def (R : Type u) [Ring R] (k l n : ℕ) :
    twoIndexDiff R k l n =
      if h : n = k then
        ModuleCat.ofHom
          { toFun := fun v j ↦
              v (Fin.cast (by rw [h, twoIndexMultiplicity_self, twoIndexMultiplicity_succ]) j)
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      else 0 := rfl

/-- For $n \neq k$, `twoIndexDiff R k l n` is the zero morphism. -/
@[simp, grind =]
lemma twoIndexDiff_of_ne (R : Type u) [Ring R] (k l : ℕ) {n : ℕ} (hnk : n ≠ k) :
    twoIndexDiff R k l n = 0 := dite_eq_right hnk

/-- Coordinate formula for `twoIndexDiff R k l k` evaluated at $v$ and index $j$. -/
@[simp, grind =]
lemma twoIndexDiff_self_apply (R : Type u) [Ring R] (k l : ℕ)
    (v : Fin (twoIndexMultiplicity k l (k + 1)) → R) (j : Fin (twoIndexMultiplicity k l k)) :
    (twoIndexDiff R k l k).hom v j =
      v (Fin.cast (by rw [twoIndexMultiplicity_self, twoIndexMultiplicity_succ]) j) := by
  rw [twoIndexDiff_def, dite_eq_left rfl]; rfl

/-- Square-zero law $\partial_n \circ \partial_{n+1} = 0$ for `twoIndexDiff`. -/
lemma twoIndexDiff_sq (R : Type u) [Ring R] (k l n : ℕ) :
    twoIndexDiff R k l (n + 1) ≫ twoIndexDiff R k l n = 0 := by
  by_cases hnk : n = k
  · subst hnk; rw [twoIndexDiff_of_ne R n l (Nat.succ_ne_self n), Limits.zero_comp]
  · rw [twoIndexDiff_of_ne R k l hnk, Limits.comp_zero]

/-- Canonical contractible two-index $(k, k + 1)$ chain complex $D(k, l)$ over a ring $R$, with free
module $R^l$ in degrees $k$ and $k + 1$, zero modules in all other degrees, and the identity
differential $R^l \to R^l$ from degree $k + 1$ to degree $k$. -/
def twoIndexComplex (R : Type u) [Ring R] (k l : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun i ↦ ModuleCat.of R (Fin (twoIndexMultiplicity k l i) → R))
    (twoIndexDiff R k l) (twoIndexDiff_sq R k l)

/-- Definitional unfolding of `ChainComplex.twoIndexComplex`. -/
lemma twoIndexComplex_def (R : Type u) [Ring R] (k l : ℕ) :
    twoIndexComplex R k l =
      ChainComplex.of (fun i ↦ ModuleCat.of R (Fin (twoIndexMultiplicity k l i) → R))
        (twoIndexDiff R k l) (twoIndexDiff_sq R k l) := rfl

/-- Degree-$i$ chain module of `twoIndexComplex R k l`. -/
@[grind =]
lemma twoIndexComplex_X (R : Type u) [Ring R] (k l i : ℕ) :
    (twoIndexComplex R k l).X i = ModuleCat.of R (Fin (twoIndexMultiplicity k l i) → R) := rfl

/-- Differential $\partial_{n+1}$ of `twoIndexComplex R k l` equals `twoIndexDiff R k l n`. -/
@[simp, grind =]
lemma twoIndexComplex_d_succ (R : Type u) [Ring R] (k l n : ℕ) :
    (twoIndexComplex R k l).d (n + 1) n = twoIndexDiff R k l n := by
  dsimp [twoIndexComplex]; exact ChainComplex.of_d _ _ n

/-- Outside degree pair $(k + 1, k)$, every differential of `twoIndexComplex` vanishes. -/
@[simp, grind =]
lemma twoIndexComplex_d_of_ne (R : Type u) [Ring R] (k l : ℕ) {i j : ℕ}
    (h : ¬ (i = k + 1 ∧ j = k)) : (twoIndexComplex R k l).d i j = 0 := by
  by_cases hrel : (ComplexShape.down ℕ).Rel i j
  · simp only [ComplexShape.down_Rel] at hrel; subst hrel
    exact (twoIndexComplex_d_succ R k l j).trans
      (twoIndexDiff_of_ne R k l fun hjk ↦ h ⟨congrArg (· + 1) hjk, hjk⟩)
  · exact (twoIndexComplex R k l).shape i j hrel

/-- Every chain module of `twoIndexComplex` is finitely generated over $R$. -/
instance instModuleFiniteTwoIndexComplex (R : Type u) [Ring R] (k l i : ℕ) :
    Module.Finite R ((twoIndexComplex R k l).X i) :=
  inferInstanceAs (Module.Finite R (Fin (twoIndexMultiplicity k l i) → R))

/-- Every chain module of `twoIndexComplex` is free over $R$. -/
instance instModuleFreeTwoIndexComplex (R : Type u) [Ring R] (k l i : ℕ) :
    Module.Free R ((twoIndexComplex R k l).X i) :=
  inferInstanceAs (Module.Free R (Fin (twoIndexMultiplicity k l i) → R))

/-- Degree-$(i, j)$ homotopy component $R^l \to R^l$ at $(k, k + 1)$ (and $0$ elsewhere) for
`twoIndexComplex`. -/
def twoIndexHomotopyHom (R : Type u) [Ring R] (k l i j : ℕ) :
    (twoIndexComplex R k l).X i ⟶ (twoIndexComplex R k l).X j :=
  if h : i = k ∧ j = k + 1 then
    ModuleCat.ofHom
      ({ toFun := fun (v : Fin (twoIndexMultiplicity k l i) → R)
            (m : Fin (twoIndexMultiplicity k l j)) ↦
          v (Fin.cast (by rw [h.1, h.2, twoIndexMultiplicity_succ, twoIndexMultiplicity_self]) m)
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (Fin (twoIndexMultiplicity k l i) → R) →ₗ[R] (Fin (twoIndexMultiplicity k l j) → R))
  else 0

/-- Definitional unfolding of `ChainComplex.twoIndexHomotopyHom`. -/
lemma twoIndexHomotopyHom_def (R : Type u) [Ring R] (k l i j : ℕ) :
    twoIndexHomotopyHom R k l i j =
      if h : i = k ∧ j = k + 1 then
        ModuleCat.ofHom
          ({ toFun := fun (v : Fin (twoIndexMultiplicity k l i) → R)
                (m : Fin (twoIndexMultiplicity k l j)) ↦
              v (Fin.cast
                (by rw [h.1, h.2, twoIndexMultiplicity_succ, twoIndexMultiplicity_self]) m)
             map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
            (Fin (twoIndexMultiplicity k l i) → R) →ₗ[R] (Fin (twoIndexMultiplicity k l j) → R))
      else 0 := rfl

/-- Outside degree pair $(k, k + 1)$, `twoIndexHomotopyHom` is the zero morphism. -/
@[simp, grind =]
lemma twoIndexHomotopyHom_of_ne (R : Type u) [Ring R] (k l : ℕ) {i j : ℕ}
    (h : ¬ (i = k ∧ j = k + 1)) : twoIndexHomotopyHom R k l i j = 0 := dite_eq_right h

/-- Coordinate formula for `twoIndexHomotopyHom R k l k (k + 1)` evaluated at $v$ and index $m$. -/
@[simp, grind =]
lemma twoIndexHomotopyHom_self_apply (R : Type u) [Ring R] (k l : ℕ)
    (v : (twoIndexComplex R k l).X k) (m : Fin (twoIndexMultiplicity k l (k + 1))) :
    (twoIndexHomotopyHom R k l k (k + 1)).hom v m =
      v (Fin.cast (by rw [twoIndexMultiplicity_succ, twoIndexMultiplicity_self]) m) := by
  rw [twoIndexHomotopyHom_def, dite_eq_left ⟨rfl, rfl⟩]; rfl

private lemma dNext_twoIndexHomotopyHom_of_ne_succ (R : Type u) [Ring R] (k l i : ℕ)
    (hi : i ≠ k + 1) : dNext i (twoIndexHomotopyHom R k l) = 0 := by
  cases i with
  | zero => exact dNext_eq_zero _ 0 (by simp)
  | succ m =>
    rw [dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 1) m),
      twoIndexHomotopyHom_of_ne R k l (fun h ↦ hi (congrArg (· + 1) h.1)), Limits.comp_zero]

/-- Explicit contracting chain homotopy from $\mathrm{id}_{D(k, l)}$ to $0$ on `twoIndexComplex`. -/
def twoIndexContractingHomotopy (R : Type u) [Ring R] (k l : ℕ) :
    Homotopy (𝟙 (twoIndexComplex R k l)) (0 : twoIndexComplex R k l ⟶ twoIndexComplex R k l) where
  hom := twoIndexHomotopyHom R k l
  zero i j hij := twoIndexHomotopyHom_of_ne R k l fun h ↦ hij (by simp [h.1, h.2])
  comm i := by
    by_cases hik : i = k
    · subst hik
      rw [dNext_twoIndexHomotopyHom_of_ne_succ R i l i (Nat.ne_of_lt (Nat.lt_succ_self i)),
        zero_add, prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (i + 1) i), twoIndexComplex_d_succ,
        HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j
      simp [twoIndexHomotopyHom, twoIndexDiff]; rfl
    · by_cases hik1 : i = k + 1
      · subst hik1
        have hprev : prevD (k + 1) (twoIndexHomotopyHom R k l) = 0 := by
          rw [prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (k + 2) (k + 1)),
            twoIndexHomotopyHom_of_ne R k l (by omega), Limits.zero_comp]
        rw [hprev, add_zero, dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (k + 1) k),
          twoIndexComplex_d_succ, HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j
        simp [twoIndexHomotopyHom, twoIndexDiff]; rfl
      · rw [dNext_twoIndexHomotopyHom_of_ne_succ R k l i hik1,
          prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (i + 1) i),
          twoIndexHomotopyHom_of_ne R k l (fun h ↦ hik h.1), Limits.zero_comp]
        ext v; funext j
        exact Fin.elim0 (Fin.cast (twoIndexMultiplicity_of_ne k l hik hik1) j)

/-- The $(i, j)$-component of `twoIndexContractingHomotopy R k l` is
`twoIndexHomotopyHom R k l i j`. -/
@[simp, grind =] lemma twoIndexContractingHomotopy_hom (R : Type u) [Ring R] (k l i j : ℕ) :
    (twoIndexContractingHomotopy R k l).hom i j = twoIndexHomotopyHom R k l i j := rfl

/-- Every homology object of `twoIndexComplex` is a zero object in `ModuleCat R`. -/
theorem isZero_homology_twoIndexComplex (R : Type u) [Ring R] (k l i : ℕ) :
    Limits.IsZero ((twoIndexComplex R k l).homology i) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  have hid0 := (twoIndexContractingHomotopy R k l).homologyMap_eq i
  rwa [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hid0

/-- Every homology module of `twoIndexComplex` is a subsingleton. -/
instance instSubsingletonHomologyTwoIndexComplex (R : Type u) [Ring R] (k l i : ℕ) :
    Subsingleton ((twoIndexComplex R k l).homology i) :=
  ModuleCat.subsingleton_of_isZero (isZero_homology_twoIndexComplex R k l i)

/-- Over a nontrivial ring $R$, every Betti number of `twoIndexComplex R k l` vanishes. -/
@[simp, grind =]
lemma bettiNumber_twoIndexComplex (R : Type u) [Ring R] [Nontrivial R] (k l i : ℕ) :
    bettiNumber R (twoIndexComplex R k l) i = 0 :=
  bettiNumber_eq_zero_of_subsingleton (twoIndexComplex R k l) i

/-- Chain rank of `twoIndexComplex` in arbitrary degree $i$: equals `twoIndexMultiplicity k l i`. -/
theorem chainRank_twoIndexComplex (K : Type u) [DivisionRing K] (k l i : ℕ) :
    chainRank K (twoIndexComplex K k l) i = twoIndexMultiplicity k l i := by
  rw [chainRank_def, twoIndexComplex_X]; exact Module.finrank_fin_fun K

/-- Over a division ring $K$, the degree-$k$ chain rank of `twoIndexComplex K k l` equals $l$. -/
@[simp, grind =]
lemma chainRank_twoIndexComplex_self (K : Type u) [DivisionRing K] (k l : ℕ) :
    chainRank K (twoIndexComplex K k l) k = l := by
  rw [chainRank_twoIndexComplex, twoIndexMultiplicity_self]

/-- Over a division ring $K$, the degree-$(k + 1)$ chain rank of `twoIndexComplex K k l` equals
$l$. -/
@[simp, grind =]
lemma chainRank_twoIndexComplex_succ (K : Type u) [DivisionRing K] (k l : ℕ) :
    chainRank K (twoIndexComplex K k l) (k + 1) = l := by
  rw [chainRank_twoIndexComplex, twoIndexMultiplicity_succ]

/-- Over a division ring $K$, the chain rank of `twoIndexComplex K k l` vanishes outside
$\{k, k + 1\}$. -/
@[simp, grind =]
lemma chainRank_twoIndexComplex_of_ne (K : Type u) [DivisionRing K] (k l : ℕ) {i : ℕ}
    (hik : i ≠ k) (hik1 : i ≠ k + 1) : chainRank K (twoIndexComplex K k l) i = 0 := by
  rw [chainRank_twoIndexComplex, twoIndexMultiplicity_of_ne k l hik hik1]

/-- Over a division ring $K$, the zero-multiplicity `twoIndexComplex K k 0` has chain rank $0$ in
every degree. -/
@[simp, grind =]
lemma chainRank_twoIndexComplex_zero (K : Type u) [DivisionRing K] (k i : ℕ) :
    chainRank K (twoIndexComplex K k 0) i = 0 := by
  rw [chainRank_twoIndexComplex, twoIndexMultiplicity_zero]

/-- Over a division ring $K$, the degree-$i$ boundary rank of `twoIndexComplex K k l` vanishes for
$i \neq k$. -/
@[simp, grind =]
lemma boundaryRank_twoIndexComplex_of_ne (K : Type u) [DivisionRing K] (k l : ℕ) {i : ℕ}
    (hik : i ≠ k) : boundaryRank K (twoIndexComplex K k l) i = 0 :=
  boundaryRank_eq_zero_of_d_eq_zero
    ((twoIndexComplex_d_succ K k l i).trans (twoIndexDiff_of_ne K k l hik))

/-- Over a division ring $K$, the degree-$k$ boundary rank of `twoIndexComplex K k l` equals $l$. -/
@[simp, grind =]
lemma boundaryRank_twoIndexComplex_self (K : Type u) [DivisionRing K] (k l : ℕ) :
    boundaryRank K (twoIndexComplex K k l) k = l := by
  have hs := chainRank_succ (K := K) (twoIndexComplex K k l) k
  rw [chainRank_twoIndexComplex_succ, bettiNumber_twoIndexComplex,
    boundaryRank_twoIndexComplex_of_ne K k l (Nat.succ_ne_self k)] at hs
  omega

/-- Over a division ring $K$, the zero-multiplicity `twoIndexComplex K k 0` has boundary rank $0$ in
every degree. -/
@[simp, grind =]
lemma boundaryRank_twoIndexComplex_zero (K : Type u) [DivisionRing K] (k i : ℕ) :
    boundaryRank K (twoIndexComplex K k 0) i = 0 := by
  by_cases hik : i = k
  · subst hik; exact boundaryRank_twoIndexComplex_self K i 0
  · exact boundaryRank_twoIndexComplex_of_ne K k 0 hik

/-- Whenever $k + 1 \le N$, `twoIndexComplex K k l` over a division ring $K$ satisfies
`IsTwoIndexComplex` in cutoff dimension $N$. -/
theorem isTwoIndexComplex_twoIndexComplex (K : Type u) [DivisionRing K] {N k : ℕ}
    (hk : k + 1 ≤ N) (l : ℕ) : IsTwoIndexComplex K (twoIndexComplex K k l) N k where
  succ_le := hk
  boundaryRank_top := boundaryRank_twoIndexComplex_of_ne K k l (by omega)
  bettiNumber_eq_zero i _ := bettiNumber_twoIndexComplex K k l i
  chainRank_eq_zero_of_ne _ _ hik hik1 := chainRank_twoIndexComplex_of_ne K k l hik hik1

/-- Positive non-vacuity witness: `twoIndexComplex ℚ 2 3` satisfies `IsTwoIndexComplex` at cutoff
dimension $6$ and lower index $2$. -/
theorem isTwoIndexComplex_two_three_rat : IsTwoIndexComplex ℚ (twoIndexComplex ℚ 2 3) 6 2 :=
  isTwoIndexComplex_twoIndexComplex ℚ (by decide) 3

/-- The canonical complex `twoIndexComplex ℚ 2 3` has positive chain rank $c_2 = 3 > 0$. -/
theorem chainRank_twoIndexComplex_two_three_pos : 0 < chainRank ℚ (twoIndexComplex ℚ 2 3) 2 := by
  simp

/-- Constructive existence witness over $\mathbb{Q}$ of a two-index $(2, 3)$ complex of cutoff
dimension $6$ with strictly positive active chain rank. -/
theorem exists_isTwoIndexComplex_rat :
    ∃ C : ChainComplex (ModuleCat.{0} ℚ) ℕ,
      IsTwoIndexComplex ℚ C 6 2 ∧ 0 < chainRank ℚ C 2 :=
  ⟨twoIndexComplex ℚ 2 3, isTwoIndexComplex_two_three_rat, chainRank_twoIndexComplex_two_three_pos⟩

/-- Single-degree chain complex over $R$ with a single free generator $R$ concentrated in degree $d$
and zero differentials in all degrees. -/
def singleDegreeComplex (R : Type u) [Ring R] (d : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun i ↦ ModuleCat.of R (Fin (if i = d then 1 else 0) → R)) (fun _ ↦ 0)
    (fun _ ↦ Limits.zero_comp)

/-- Definitional unfolding of `ChainComplex.singleDegreeComplex`. -/
lemma singleDegreeComplex_def (R : Type u) [Ring R] (d : ℕ) :
    singleDegreeComplex R d =
      ChainComplex.of (fun i ↦ ModuleCat.of R (Fin (if i = d then 1 else 0) → R)) (fun _ ↦ 0)
        (fun _ ↦ Limits.zero_comp) := rfl

/-- Degree-$i$ chain module of `singleDegreeComplex R d`. -/
@[grind =]
lemma singleDegreeComplex_X (R : Type u) [Ring R] (d i : ℕ) :
    (singleDegreeComplex R d).X i = ModuleCat.of R (Fin (if i = d then 1 else 0) → R) := rfl

/-- Every differential of `singleDegreeComplex R d` is zero. -/
@[simp, grind =] lemma singleDegreeComplex_d (R : Type u) [Ring R] (d i j : ℕ) :
    (singleDegreeComplex R d).d i j = 0 := by
  by_cases hrel : (ComplexShape.down ℕ).Rel i j
  · simp only [ComplexShape.down_Rel] at hrel; subst hrel
    dsimp [singleDegreeComplex]; exact ChainComplex.of_d _ _ j
  · exact (singleDegreeComplex R d).shape i j hrel

/-- Every chain module of `singleDegreeComplex` is finitely generated over $R$. -/
instance instModuleFiniteSingleDegreeComplex (R : Type u) [Ring R] (d i : ℕ) :
    Module.Finite R ((singleDegreeComplex R d).X i) :=
  inferInstanceAs (Module.Finite R (Fin (if i = d then 1 else 0) → R))

/-- Every chain module of `singleDegreeComplex` is free over $R$. -/
instance instModuleFreeSingleDegreeComplex (R : Type u) [Ring R] (d i : ℕ) :
    Module.Free R ((singleDegreeComplex R d).X i) :=
  inferInstanceAs (Module.Free R (Fin (if i = d then 1 else 0) → R))

/-- Over a division ring $K$, `singleDegreeComplex K d` has degree-$d$ chain rank $1$. -/
@[simp, grind =]
lemma chainRank_singleDegreeComplex_self (K : Type u) [DivisionRing K] (d : ℕ) :
    chainRank K (singleDegreeComplex K d) d = 1 := by
  rw [chainRank_def, singleDegreeComplex_X]; simp

/-- Over a division ring $K$, `singleDegreeComplex K d` has chain rank $0$ in degrees $i \neq d$. -/
@[simp, grind =]
lemma chainRank_singleDegreeComplex_of_ne (K : Type u) [DivisionRing K] (d : ℕ) {i : ℕ}
    (hid : i ≠ d) : chainRank K (singleDegreeComplex K d) i = 0 := by
  rw [chainRank_def, singleDegreeComplex_X]; simp [hid]

/-- Over a division ring $K$, every boundary rank of `singleDegreeComplex K d` vanishes. -/
@[simp, grind =]
lemma boundaryRank_singleDegreeComplex (K : Type u) [DivisionRing K] (d i : ℕ) :
    boundaryRank K (singleDegreeComplex K d) i = 0 :=
  boundaryRank_eq_zero_of_d_eq_zero (singleDegreeComplex_d K d (i + 1) i)

/-- Over a division ring $K$, `singleDegreeComplex K d` has degree-$d$ Betti number $1$. -/
@[simp, grind =]
lemma bettiNumber_singleDegreeComplex_self (K : Type u) [DivisionRing K] (d : ℕ) :
    bettiNumber K (singleDegreeComplex K d) d = 1 := by
  have h := chainRank_sub_bettiNumber (K := K) (singleDegreeComplex K d) d
  rw [chainRank_singleDegreeComplex_self, boundaryRank_singleDegreeComplex] at h
  split_ifs at h
  · omega
  · rw [boundaryRank_singleDegreeComplex] at h; omega

/-- Over a division ring $K$, `singleDegreeComplex K d` has Betti number $0$ in degrees
$i \neq d$. -/
@[simp, grind =]
lemma bettiNumber_singleDegreeComplex_of_ne (K : Type u) [DivisionRing K] (d : ℕ) {i : ℕ}
    (hid : i ≠ d) : bettiNumber K (singleDegreeComplex K d) i = 0 :=
  bettiNumber_eq_zero_of_chainRank_eq_zero (chainRank_singleDegreeComplex_of_ne K d hid)

/-- Non-tautology witness: `singleDegreeComplex ℚ 0` has $b_0 = 1 \neq 0$ and therefore fails
`IsTwoIndexComplex ℚ (singleDegreeComplex ℚ 0) 2 0`. -/
theorem not_isTwoIndexComplex_singleDegree_rat :
    ¬ IsTwoIndexComplex ℚ (singleDegreeComplex ℚ 0) 2 0 := by
  intro htwo
  have hb0 := htwo.bettiNumber_eq_zero 0 (Nat.zero_le 2)
  rw [bettiNumber_singleDegreeComplex_self] at hb0
  exact Nat.one_ne_zero hb0

/-- Constructive negative witness over $\mathbb{Q}$ of a degreewise finite-dimensional chain complex
failing `IsTwoIndexComplex` at cutoff dimension $2$ and index $0$. -/
theorem exists_not_isTwoIndexComplex_rat :
    ∃ C : ChainComplex (ModuleCat.{0} ℚ) ℕ,
      (∀ i, Module.Finite ℚ (C.X i)) ∧ ¬ IsTwoIndexComplex ℚ C 2 0 :=
  ⟨singleDegreeComplex ℚ 0, instModuleFiniteSingleDegreeComplex ℚ 0,
    not_isTwoIndexComplex_singleDegree_rat⟩

end ChainComplex
end CanonicalTwoIndexComplex
