module

public import TauCeti.KnotTheory.Grid.Homology.Invariance

import TauCeti.Algebra.Module.GradedModule.Torsion
import TauCeti.KnotTheory.Grid.Homology.Finite
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Polynomial Torsion Order and Mutual Power Intertwining on Graded Modules

In minus knot Floer homology $HFK^-(K)$ and unblocked knot grid homology $GH^-(G)$ over $k[U]$
($U = X$), as well as in equivariant link homologies over univariate polynomial rings, the homology
module $M$ splits into a free polynomial tower and its torsion submodule
`Submodule.torsion k[X] M`. While the concordance invariant $\tau$ records minus the top degree of
the free tower, the minimal exponent $\mathfrak{t}_k(M) \in \mathbb{N}$ such that $X^{\mathfrak{t}}$
annihilates `Submodule.torsion k[X] M` defines the Alishahi--Eftekhary polynomial torsion order.

This module develops uniform $X$-power torsion annihilation, the polynomial torsion order
`Module.polyTorsionOrder`, mutual $X^m$-intertwining homomorphisms `Module.HasMutualXPowMaps`, the
Alishahi--Eftekhary Lipschitz torsion-order bound, homogeneous non-torsion degree sandwiches on
`TauCeti.InternalGrading`, and knot-grid torsion order invariance on `TauCeti.GridDiagram.IsKnot`.

## Main declarations

- `Module.IsXPowTorsionBoundedBy`, `Module.HasBoundedXPowTorsion`, `Module.polyTorsionOrder`:
  uniform annihilation of `Submodule.torsion k[X] M` by $X^n$, existence of a finite annihilating
  exponent, and the minimal annihilating exponent $\mathfrak{t}_k(M) \in \mathbb{N}$.
- `Module.isXPowTorsionBoundedBy_polyTorsionOrder`, `Module.polyTorsionOrder_le_iff`,
  `Module.lt_polyTorsionOrder_iff`, `Module.polyTorsionOrder_eq_zero_iff`: guarded extremal
  characterizations of `Module.polyTorsionOrder` under `Module.HasBoundedXPowTorsion`.
- `Module.polyTorsionOrder_eq_of_linearEquiv`, `Module.polyTorsionOrder_prod`: invariance under
  $k[X]$-linear equivalences and exact maximum formula on binary direct products.
- `TauCeti.InternalGrading.hasBoundedXPowTorsion`,
  `TauCeti.InternalGrading.torsion_eq_torsionBy_X_pow_polyTorsionOrder`: unconditional bounded
  $X$-power torsion on finitely generated $\mathbb{Z}$-graded $k[X]$-modules over a field when $X$
  strictly lowers degree.
- `TauCeti.GridDiagram.IsKnot.torsionOrder`,
  `TauCeti.GridDiagram.IsKnot.hasBoundedXPowTorsion_unblockedHomology`,
  `TauCeti.GridDiagram.IsKnot.UnblockedHomologyIsomorphic.torsionOrder_eq`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_eq_of_movesTo`: the polynomial torsion order of unblocked
  knot grid homology $GH^-(G)$ and its invariance under arbitrary sequences of grid moves.
- `Module.polyTorsionOrder_self`, `Module.isXPowTorsionBoundedBy_quotient_span_X_pow_iff`,
  `Module.polyTorsionOrder_quotient_span_X_pow`,
  `Module.polyTorsionOrder_self_prod_quotient_span_X_pow`,
  `Module.not_hasBoundedXPowTorsion_directSum_quotient_span_X_pow`: exact evaluations on free
  polynomial towers $k[X]$, truncated polynomial quotients $k[X]/(X^m)$, mixed towers, and an
  infinite direct sum failing bounded $X$-power torsion.
- `Module.HasMutualXPowMaps`, `Module.HasMutualXPowMaps.abs_polyTorsionOrder_sub_le`,
  `Module.hasMutualXPowMaps_quotient_span_X_pow_iff`: mutual $X^m$-intertwining homomorphisms, the
  Alishahi--Eftekhary Lipschitz inequality $|\mathfrak{t}_k(M) - \mathfrak{t}_k(N)| \le m$, and its
  global sharpness across all truncated polynomial quotients $k[X]/(X^a)$ and $k[X]/(X^b)$.
- `TauCeti.InternalGrading.supNonTorsionDegree_sandwich_of_mutual_X_pow_smul`,
  `TauCeti.GridDiagram.IsKnot.abs_torsionOrder_sub_le_of_hasMutualXPowMaps`,
  `TauCeti.GridDiagram.IsKnot.tau_sandwich_of_mutual_X_pow_smul`: homogeneous degree-shift
  sandwiches on supremal non-torsion degrees and simultaneous cobordism/crossing-change bounds on
  knot grid homology.
-/

public section

open Polynomial
open scoped DirectSum nonZeroDivisors

/-! ### 1. Uniform polynomial torsion annihilation and polynomial torsion order -/

namespace Module
section Defs

variable (k M : Type*) [CommSemiring k] [AddCommMonoid M] [Module k[X] M]

/-- The $k[X]$-torsion submodule `Submodule.torsion k[X] M` of a $k[X]$-module $M$ is uniformly
annihilated by $X^n$ (`∀ x ∈ Submodule.torsion k[X] M, (X ^ n : k[X]) • x = 0`). -/
def IsXPowTorsionBoundedBy (n : ℕ) : Prop :=
  ∀ x ∈ Submodule.torsion k[X] M, (X ^ n : k[X]) • x = 0

/-- A $k[X]$-module $M$ has bounded $X$-power torsion if some power $X^n$ ($n \in \mathbb{N}$)
annihilates `Submodule.torsion k[X] M`. -/
def HasBoundedXPowTorsion : Prop := ∃ n : ℕ, IsXPowTorsionBoundedBy k M n

/-- The polynomial torsion order $\mathfrak{t}_k(M) \in \mathbb{N}$ of a $k[X]$-module $M$: the
infimum of the exponents $n \in \mathbb{N}$ such that $X^n$ annihilates `Submodule.torsion k[X] M`.
When `HasBoundedXPowTorsion k M` holds, this infimum is attained (`polyTorsionOrder_le_iff`). -/
noncomputable def polyTorsionOrder : ℕ := sInf {n : ℕ | IsXPowTorsionBoundedBy k M n}

/-- Definitional unfolding of `Module.polyTorsionOrder` as `sInf` of uniform $X$-power bounds. -/
theorem polyTorsionOrder_def :
    polyTorsionOrder k M = sInf {n : ℕ | IsXPowTorsionBoundedBy k M n} := by rfl
end Defs
section Basic

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k[X] M]

/-- Characterization of `IsXPowTorsionBoundedBy k M n` as uniform annihilation of
`Submodule.torsion k[X] M` by `X ^ n`. -/
@[grind =]
theorem isXPowTorsionBoundedBy_iff {n : ℕ} :
    IsXPowTorsionBoundedBy k M n ↔ ∀ x ∈ Submodule.torsion k[X] M, (X ^ n : k[X]) • x = 0 :=
  Iff.rfl

/-- Characterization of `HasBoundedXPowTorsion k M` as existence of a uniform $X$-power torsion
annihilator. -/
@[grind =]
theorem hasBoundedXPowTorsion_iff :
    HasBoundedXPowTorsion k M ↔ ∃ n : ℕ, IsXPowTorsionBoundedBy k M n :=
  Iff.rfl

/-- Any concrete $X^n$-torsion bound witnesses `HasBoundedXPowTorsion`. -/
theorem IsXPowTorsionBoundedBy.hasBoundedXPowTorsion {n : ℕ}
    (h : IsXPowTorsionBoundedBy k M n) : HasBoundedXPowTorsion k M := ⟨n, h⟩

/-- Monotonicity of uniform $X$-power torsion annihilation in the exponent. -/
theorem IsXPowTorsionBoundedBy.mono {m n : ℕ} (h : IsXPowTorsionBoundedBy k M m) (hmn : m ≤ n) :
    IsXPowTorsionBoundedBy k M n := by
  intro x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_smul, h x hx, smul_zero]

/-- Uniform $X^n$-torsion annihilation is equivalent to
`Submodule.torsion k[X] M = Submodule.torsionBy k[X] M (X ^ n)`. -/
theorem isXPowTorsionBoundedBy_iff_torsion_eq_torsionBy {n : ℕ} :
    IsXPowTorsionBoundedBy k M n ↔
      Submodule.torsion k[X] M = Submodule.torsionBy k[X] M (X ^ n) := by
  constructor
  · intro h
    refine le_antisymm (fun x hx ↦ (Submodule.mem_torsionBy_iff (X ^ n) x).mpr (h x hx))
      fun x hx ↦ (Submodule.mem_torsion_iff x).mpr
        ⟨⟨X ^ n, pow_mem X_mem_nonZeroDivisors n⟩, (Submodule.mem_torsionBy_iff (X ^ n) x).mp hx⟩
  · exact fun h x hx ↦ (Submodule.mem_torsionBy_iff (X ^ n) x).mp (h ▸ hx)

/-- The torsion submodule `Submodule.torsion k[X] M` is annihilated by $X^0 = 1$ if and only if
`Submodule.torsion k[X] M = ⊥`. -/
theorem isXPowTorsionBoundedBy_zero_iff :
    IsXPowTorsionBoundedBy k M 0 ↔ Submodule.torsion k[X] M = ⊥ := by
  rw [isXPowTorsionBoundedBy_iff, Submodule.eq_bot_iff]
  simp only [pow_zero, one_smul]

/-- Every annihilating exponent $n$ bounds `polyTorsionOrder k M` from above. -/
theorem polyTorsionOrder_le_of_isXPowTorsionBoundedBy {n : ℕ}
    (hn : IsXPowTorsionBoundedBy k M n) : polyTorsionOrder k M ≤ n := Nat.sInf_le hn

/-- When $M$ does not have bounded $X$-power torsion, `polyTorsionOrder k M` equals the
`Nat.sInf ∅` fallback value $0$. -/
theorem polyTorsionOrder_eq_zero_of_not_hasBoundedXPowTorsion
    (h : ¬ HasBoundedXPowTorsion k M) : polyTorsionOrder k M = 0 := by
  have hempty : {n : ℕ | IsXPowTorsionBoundedBy k M n} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
  rw [polyTorsionOrder_def, hempty, Nat.sInf_empty]

/-- Under `HasBoundedXPowTorsion k M`, `polyTorsionOrder k M` annihilates
`Submodule.torsion k[X] M`. -/
theorem isXPowTorsionBoundedBy_polyTorsionOrder (hb : HasBoundedXPowTorsion k M) :
    IsXPowTorsionBoundedBy k M (polyTorsionOrder k M) := by
  rw [polyTorsionOrder_def]
  obtain ⟨n, hn⟩ := hb
  exact Nat.sInf_mem (s := {m : ℕ | IsXPowTorsionBoundedBy k M m}) ⟨n, hn⟩

/-- Under `HasBoundedXPowTorsion k M`, `polyTorsionOrder k M ≤ n` holds if and only if $X^n$
annihilates `Submodule.torsion k[X] M`. -/
theorem polyTorsionOrder_le_iff (hb : HasBoundedXPowTorsion k M) (n : ℕ) :
    polyTorsionOrder k M ≤ n ↔ IsXPowTorsionBoundedBy k M n :=
  ⟨fun hle ↦ (isXPowTorsionBoundedBy_polyTorsionOrder hb).mono hle,
    polyTorsionOrder_le_of_isXPowTorsionBoundedBy⟩

/-- Under `HasBoundedXPowTorsion k M`, `n < polyTorsionOrder k M` holds if and only if $X^n$ fails
to annihilate `Submodule.torsion k[X] M`. -/
theorem lt_polyTorsionOrder_iff (hb : HasBoundedXPowTorsion k M) (n : ℕ) :
    n < polyTorsionOrder k M ↔ ¬ IsXPowTorsionBoundedBy k M n := by
  rw [← not_le, polyTorsionOrder_le_iff hb]

/-- Under `HasBoundedXPowTorsion k M`, `n < polyTorsionOrder k M` holds if and only if some torsion
element $x \in \mathrm{torsion}_{k[X]}(M)$ satisfies $X^n \cdot x \ne 0$. -/
theorem lt_polyTorsionOrder_iff_exists (hb : HasBoundedXPowTorsion k M) (n : ℕ) :
    n < polyTorsionOrder k M ↔ ∃ x ∈ Submodule.torsion k[X] M, (X ^ n : k[X]) • x ≠ 0 := by
  rw [lt_polyTorsionOrder_iff hb, isXPowTorsionBoundedBy_iff]
  push Not
  rfl

/-- Under `HasBoundedXPowTorsion k M`, `polyTorsionOrder k M = 0` holds if and only if
`Submodule.torsion k[X] M = ⊥`. -/
theorem polyTorsionOrder_eq_zero_iff (hb : HasBoundedXPowTorsion k M) :
    polyTorsionOrder k M = 0 ↔ Submodule.torsion k[X] M = ⊥ := by
  rw [← Nat.le_zero, polyTorsionOrder_le_iff hb, isXPowTorsionBoundedBy_zero_iff]

/-- Under `HasBoundedXPowTorsion k M`, `polyTorsionOrder k M = n` holds if and only if $X^n$
annihilates `Submodule.torsion k[X] M` and no smaller exponent $m < n$ does. -/
theorem polyTorsionOrder_eq_iff (hb : HasBoundedXPowTorsion k M) (n : ℕ) :
    polyTorsionOrder k M = n ↔
      IsXPowTorsionBoundedBy k M n ∧ ∀ m < n, ¬ IsXPowTorsionBoundedBy k M m := by
  constructor
  · rintro rfl
    exact ⟨isXPowTorsionBoundedBy_polyTorsionOrder hb,
      fun m hm ↦ (lt_polyTorsionOrder_iff hb m).mp hm⟩
  · rintro ⟨hn, hmin⟩
    refine le_antisymm (polyTorsionOrder_le_of_isXPowTorsionBoundedBy hn) ?_
    by_contra! hlt
    exact hmin (polyTorsionOrder k M) hlt (isXPowTorsionBoundedBy_polyTorsionOrder hb)
end Basic
section EquivAndProd

variable {k M N : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]
  [Module k[X] M] [Module k[X] N]

/-- Uniform $X^n$-torsion annihilation pulls back along any injective $k[X]$-linear map. -/
theorem IsXPowTorsionBoundedBy.of_injective {n : ℕ} (hN : IsXPowTorsionBoundedBy k N n)
    {f : M →ₗ[k[X]] N} (hf : Function.Injective f) : IsXPowTorsionBoundedBy k M n := by
  intro x hx
  apply hf
  rw [map_smul, hN (f x) (f.le_comap_torsion hx), map_zero]

/-- A $k[X]$-linear equivalence preserves uniform $X^n$-torsion annihilation for every $n$. -/
theorem isXPowTorsionBoundedBy_congr (e : M ≃ₗ[k[X]] N) (n : ℕ) :
    IsXPowTorsionBoundedBy k M n ↔ IsXPowTorsionBoundedBy k N n :=
  ⟨fun h ↦ h.of_injective e.symm.injective, fun h ↦ h.of_injective e.injective⟩

/-- A $k[X]$-linear equivalence preserves boundedness of $X$-power torsion. -/
theorem hasBoundedXPowTorsion_congr (e : M ≃ₗ[k[X]] N) :
    HasBoundedXPowTorsion k M ↔ HasBoundedXPowTorsion k N :=
  exists_congr (isXPowTorsionBoundedBy_congr e)

/-- Isomorphic $k[X]$-modules have equal polynomial torsion orders. -/
theorem polyTorsionOrder_eq_of_linearEquiv (e : M ≃ₗ[k[X]] N) :
    polyTorsionOrder k M = polyTorsionOrder k N := by
  simp only [polyTorsionOrder_def, isXPowTorsionBoundedBy_congr e]

/-- The torsion submodule of $M \times N$ is annihilated by $X^n$ if and only if the torsion
submodules of both factors $M$ and $N$ are annihilated by $X^n$. -/
theorem isXPowTorsionBoundedBy_prod_iff (n : ℕ) :
    IsXPowTorsionBoundedBy k (M × N) n ↔
      IsXPowTorsionBoundedBy k M n ∧ IsXPowTorsionBoundedBy k N n := by
  constructor
  · exact fun h ↦
      ⟨fun x hx ↦ congrArg Prod.fst
        (h (x, 0) (TauCeti.Submodule.prodMk_mem_torsion hx (Submodule.zero_mem _))),
       fun y hy ↦ congrArg Prod.snd
        (h (0, y) (TauCeti.Submodule.prodMk_mem_torsion (Submodule.zero_mem _) hy))⟩
  · exact fun ⟨hM, hN⟩ z hz ↦ Prod.ext
      (hM z.1 ((LinearMap.fst k[X] M N).le_comap_torsion hz))
      (hN z.2 ((LinearMap.snd k[X] M N).le_comap_torsion hz))

/-- A binary product $M \times N$ has bounded $X$-power torsion if and only if both factors do. -/
theorem hasBoundedXPowTorsion_prod_iff :
    HasBoundedXPowTorsion k (M × N) ↔ HasBoundedXPowTorsion k M ∧ HasBoundedXPowTorsion k N := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hM, hN⟩ := (isXPowTorsionBoundedBy_prod_iff n).mp hn
    exact ⟨⟨n, hM⟩, ⟨n, hN⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨max m n, (isXPowTorsionBoundedBy_prod_iff (max m n)).mpr
      ⟨hm.mono (le_max_left m n), hn.mono (le_max_right m n)⟩⟩

/-- When both $M$ and $N$ have bounded $X$-power torsion,
$\mathfrak{t}_k(M \times N) = \max(\mathfrak{t}_k(M), \mathfrak{t}_k(N))$. -/
theorem polyTorsionOrder_prod (hbM : HasBoundedXPowTorsion k M) (hbN : HasBoundedXPowTorsion k N) :
    polyTorsionOrder k (M × N) = max (polyTorsionOrder k M) (polyTorsionOrder k N) := by
  have hbMN : HasBoundedXPowTorsion k (M × N) := hasBoundedXPowTorsion_prod_iff.mpr ⟨hbM, hbN⟩
  apply le_antisymm
  · rw [polyTorsionOrder_le_iff hbMN, isXPowTorsionBoundedBy_prod_iff]
    exact ⟨(isXPowTorsionBoundedBy_polyTorsionOrder hbM).mono (le_max_left _ _),
      (isXPowTorsionBoundedBy_polyTorsionOrder hbN).mono (le_max_right _ _)⟩
  · obtain ⟨hM, hN⟩ :=
      (isXPowTorsionBoundedBy_prod_iff _).mp (isXPowTorsionBoundedBy_polyTorsionOrder hbMN)
    exact max_le (polyTorsionOrder_le_of_isXPowTorsionBoundedBy hM)
      (polyTorsionOrder_le_of_isXPowTorsionBoundedBy hN)
end EquivAndProd
end Module

/-! ### Graded finiteness bridge and knot grid homology torsion order -/

namespace TauCeti.InternalGrading
section GradedFiniteness

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M] [Module.Finite k[X] M]

/-- Every finitely generated internally $\mathbb{Z}$-graded $k[X]$-module over a field $k$ on which
multiplication by $X$ lowers degree by $d \ne 0$ has bounded $X$-power torsion. -/
theorem hasBoundedXPowTorsion (G : InternalGrading k M ℤ) {d : ℕ} (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) :
    Module.HasBoundedXPowTorsion k M := by
  obtain ⟨N, hN⟩ := G.torsion_eq_torsionBy_X_pow hd hX
  exact ⟨N, Module.isXPowTorsionBoundedBy_iff_torsion_eq_torsionBy.mpr hN⟩

/-- Over a field $k$, the torsion submodule of a finitely generated internally $\mathbb{Z}$-graded
$k[X]$-module on which $X$ strictly lowers degree equals the kernel of $X^{\mathfrak{t}_k(M)}$. -/
theorem torsion_eq_torsionBy_X_pow_polyTorsionOrder (G : InternalGrading k M ℤ) {d : ℕ} (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) :
    Submodule.torsion k[X] M = Submodule.torsionBy k[X] M (X ^ Module.polyTorsionOrder k M) :=
  Module.isXPowTorsionBoundedBy_iff_torsion_eq_torsionBy.mp
    (Module.isXPowTorsionBoundedBy_polyTorsionOrder (G.hasBoundedXPowTorsion hd hX))
end GradedFiniteness
end TauCeti.InternalGrading

namespace TauCeti.GridDiagram.IsKnot
section Ring

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [CommRing K] [CharP K 2]

/-- The polynomial torsion order $\mathfrak{t}_K(G) \in \mathbb{N}$ of a knot grid diagram $G$ over
a commutative ring $K$ of characteristic two: the polynomial torsion order of the unblocked grid
homology $GH^-(G; K)$ viewed as a $K[U]$-module (`K[X]`). -/
noncomputable def torsionOrder : ℕ :=
  let _ := hG.unblockedHomologyModule K
  Module.polyTorsionOrder K (G.unblockedHomology K)

/-- Definitional unfolding of `TauCeti.GridDiagram.IsKnot.torsionOrder` on $GH^-(G; K)$. -/
theorem torsionOrder_def :
    let _ := hG.unblockedHomologyModule K
    hG.torsionOrder K = Module.polyTorsionOrder K (G.unblockedHomology K) := by rfl
section IsoInvariance

variable {m : ℕ} {G' : GridDiagram m}

variable {hG K} in
/-- Knot grids whose unblocked grid homologies are isomorphic as Alexander-graded $K[U]$-modules
have equal polynomial torsion orders. -/
theorem UnblockedHomologyIsomorphic.torsionOrder_eq {hG' : G'.IsKnot}
    (h : hG.UnblockedHomologyIsomorphic hG' K) :
    hG.torsionOrder K = hG'.torsionOrder K := by
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  obtain ⟨e, -⟩ := unblockedHomologyIsomorphic_def.mp h
  exact Module.polyTorsionOrder_eq_of_linearEquiv e

/-- Knot grid diagrams connected by an arbitrary sequence of grid moves have equal polynomial
torsion orders over any commutative ring $K$ of characteristic two. -/
theorem torsionOrder_eq_of_movesTo (hG' : G'.IsKnot) (h : G.MovesTo G') :
    hG.torsionOrder K = hG'.torsionOrder K :=
  (hG.unblockedHomologyIsomorphic_of_movesTo K hG' h).torsionOrder_eq
end IsoInvariance
end Ring
section Field

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]

/-- Over any field $K$ of characteristic two, the unblocked grid homology $GH^-(G; K)$ of a knot
grid diagram $G$ has bounded $U$-power torsion. -/
theorem hasBoundedXPowTorsion_unblockedHomology :
    let _ := hG.unblockedHomologyModule K
    Module.HasBoundedXPowTorsion K (G.unblockedHomology K) := by
  let _ := hG.unblockedHomologyModule K
  have := hG.isScalarTower_unblockedHomology (R := K)
  have := finite_unblockedHomology G K hG
  exact (hG.alexanderUnblockedHomologyGrading K).hasBoundedXPowTorsion (d := 1) one_ne_zero
    (fun _ _ hy ↦ by simpa using hG.X_smul_mem_alexanderUnblockedHomologyGrading_piece K hy)

/-- Over a field $K$ of characteristic two, $U^{\mathfrak{t}_K(G)}$ annihilates the $K[U]$-torsion
submodule of $GH^-(G; K)$. -/
theorem isXPowTorsionBoundedBy_torsionOrder :
    let _ := hG.unblockedHomologyModule K
    Module.IsXPowTorsionBoundedBy K (G.unblockedHomology K) (hG.torsionOrder K) := by
  let _ := hG.unblockedHomologyModule K
  exact Module.isXPowTorsionBoundedBy_polyTorsionOrder
    (hG.hasBoundedXPowTorsion_unblockedHomology K)

/-- Over a field $K$ of characteristic two, `hG.torsionOrder K ≤ k` holds if and only if $U^k$
annihilates the $K[U]$-torsion submodule of $GH^-(G; K)$. -/
theorem torsionOrder_le_iff (k : ℕ) :
    let _ := hG.unblockedHomologyModule K
    hG.torsionOrder K ≤ k ↔ Module.IsXPowTorsionBoundedBy K (G.unblockedHomology K) k := by
  let _ := hG.unblockedHomologyModule K
  exact Module.polyTorsionOrder_le_iff (hG.hasBoundedXPowTorsion_unblockedHomology K) k

/-- Over a field $K$ of characteristic two, `k < hG.torsionOrder K` holds if and only if $U^k$
fails to annihilate the $K[U]$-torsion submodule of $GH^-(G; K)$. -/
theorem lt_torsionOrder_iff (k : ℕ) :
    let _ := hG.unblockedHomologyModule K
    k < hG.torsionOrder K ↔ ¬ Module.IsXPowTorsionBoundedBy K (G.unblockedHomology K) k := by
  let _ := hG.unblockedHomologyModule K
  exact Module.lt_polyTorsionOrder_iff (hG.hasBoundedXPowTorsion_unblockedHomology K) k

/-- Over a field $K$ of characteristic two, `hG.torsionOrder K = 0` holds if and only if the
unblocked grid homology $GH^-(G; K)$ is $K[U]$-torsion-free. -/
theorem torsionOrder_eq_zero_iff :
    let _ := hG.unblockedHomologyModule K
    hG.torsionOrder K = 0 ↔ Submodule.torsion K[X] (G.unblockedHomology K) = ⊥ := by
  let _ := hG.unblockedHomologyModule K
  exact Module.polyTorsionOrder_eq_zero_iff (hG.hasBoundedXPowTorsion_unblockedHomology K)
end Field
end TauCeti.GridDiagram.IsKnot

/-! ### 2. Exact evaluation on free towers, truncated polynomial quotients, and unbounded sums -/

namespace Module
section FreeTower

variable (k : Type*) [CommSemiring k]

/-- The free rank-one polynomial module $k[X]$ has trivial $k[X]$-torsion submodule over every
commutative semiring $k$. -/
@[simp]
theorem torsion_self_eq_bot : Submodule.torsion k[X] k[X] = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨⟨a, ha⟩, haf⟩ := (Submodule.mem_torsion_iff f).mp hf
  rw [Submonoid.smul_def, smul_eq_mul] at haf
  exact mem_nonZeroDivisors_iff_left.mp ha f haf

/-- The free rank-one polynomial module $k[X]$ is annihilated on torsion by $X^0 = 1$. -/
theorem isXPowTorsionBoundedBy_self_zero : IsXPowTorsionBoundedBy k k[X] 0 :=
  isXPowTorsionBoundedBy_zero_iff.mpr (torsion_self_eq_bot k)

/-- The free rank-one polynomial module $k[X]$ has bounded $X$-power torsion over every commutative
semiring $k$. -/
theorem hasBoundedXPowTorsion_self : HasBoundedXPowTorsion k k[X] :=
  ⟨0, isXPowTorsionBoundedBy_self_zero k⟩

/-- The polynomial torsion order of the free rank-one polynomial module $k[X]$ vanishes:
$\mathfrak{t}_k(k[X]) = 0$. -/
@[simp]
theorem polyTorsionOrder_self : polyTorsionOrder k k[X] = 0 :=
  (polyTorsionOrder_eq_zero_iff (hasBoundedXPowTorsion_self k)).mpr (torsion_self_eq_bot k)
end FreeTower
section TruncatedQuotientRing

variable (k : Type*) [CommRing k]

/-- For every $m \in \mathbb{N}$ and commutative ring $k$, the truncated polynomial quotient
$k[X] / (X^m)$ is a torsion $k[X]$-module. -/
theorem isTorsion_quotient_span_X_pow (m : ℕ) :
    Module.IsTorsion k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) :=
  Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
    (pow_mem X_mem_nonZeroDivisors m)

/-- Every element of $k[X] / (X^m)$ lies in `Submodule.torsion k[X] (k[X] ⧸ Ideal.span {X ^ m})`. -/
@[simp]
theorem torsion_quotient_span_X_pow (m : ℕ) :
    Submodule.torsion k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) = ⊤ := by
  have hT := isTorsion_quotient_span_X_pow k m
  exact eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hT x)

/-- The truncated polynomial quotient $k[X] / (X^m)$ is annihilated by $X^m$. -/
theorem isXPowTorsionBoundedBy_quotient_span_X_pow_self (m : ℕ) :
    IsXPowTorsionBoundedBy k (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) m := by
  intro x _
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simpa only [smul_eq_mul, mul_comm] using
      (Ideal.span {(X ^ m : k[X])}).mul_mem_left f (Ideal.mem_span_singleton_self _)

/-- Every truncated polynomial quotient $k[X] / (X^m)$ has bounded $X$-power torsion. -/
theorem hasBoundedXPowTorsion_quotient_span_X_pow (m : ℕ) :
    HasBoundedXPowTorsion k (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) :=
  ⟨m, isXPowTorsionBoundedBy_quotient_span_X_pow_self k m⟩
end TruncatedQuotientRing
section TruncatedQuotientNontrivial

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Over a nontrivial commutative ring $k$, every positive-exponent truncated polynomial quotient
$k[X] / (X^{m+1})$ is nontrivial: the unit coset $[1]$ is nonzero. -/
instance instNontrivialQuotientSpanXPowSucc (m : ℕ) :
    Nontrivial (k[X] ⧸ Ideal.span {(X ^ (m + 1) : k[X])}) := by
  refine ⟨⟨Submodule.Quotient.mk 1, 0, fun h ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  have hc := congrArg (fun p : k[X] ↦ p.coeff 0) hq
  rw [AddMonoidAlgebra.coeff_one_zero (M := ℕ), coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr (Nat.succ_pos m))] at hc
  exact one_ne_zero hc

/-- Over a nontrivial commutative ring $k$ (and in particular over any integral domain $k$), the
torsion submodule of $k[X] / (X^m)$ is annihilated by $X^n$ if and only if $m \le n$. -/
theorem isXPowTorsionBoundedBy_quotient_span_X_pow_iff (m n : ℕ) :
    IsXPowTorsionBoundedBy k (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) n ↔ m ≤ n := by
  constructor
  · intro h
    have h1 : (Submodule.Quotient.mk (1 : k[X]) : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) ∈
        Submodule.torsion k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) := by
      rw [torsion_quotient_span_X_pow]; exact Submodule.mem_top
    have hann := h _ h1
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton] at hann
    obtain ⟨q, hq⟩ := hann
    by_contra! hlt
    have hc := congrArg (fun p : k[X] ↦ p.coeff n) hq
    rw [coeff_X_pow_self, coeff_X_pow_mul', ite_eq_right hlt.not_ge] at hc
    exact one_ne_zero hc
  · exact (isXPowTorsionBoundedBy_quotient_span_X_pow_self k m).mono

/-- Negative witness for `IsXPowTorsionBoundedBy`: over any nontrivial commutative ring $k$, the
nontrivial truncated polynomial quotient $k[X] / (X^{n+1})$ is not annihilated by $X^n$. -/
theorem not_isXPowTorsionBoundedBy_quotient_span_X_pow_succ (n : ℕ) :
    ¬ IsXPowTorsionBoundedBy k (k[X] ⧸ Ideal.span {(X ^ (n + 1) : k[X])}) n := by
  rw [isXPowTorsionBoundedBy_quotient_span_X_pow_iff]
  omega

/-- Over a nontrivial commutative ring $k$ (and in particular over any integral domain $k$), the
polynomial torsion order of $k[X] / (X^m)$ equals $m$: $\mathfrak{t}_k(k[X]/(X^m)) = m$. -/
@[simp]
theorem polyTorsionOrder_quotient_span_X_pow (m : ℕ) :
    polyTorsionOrder k (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) = m := by
  refine le_antisymm (polyTorsionOrder_le_of_isXPowTorsionBoundedBy
    (isXPowTorsionBoundedBy_quotient_span_X_pow_self k m)) ?_
  rw [← isXPowTorsionBoundedBy_quotient_span_X_pow_iff k]
  exact isXPowTorsionBoundedBy_polyTorsionOrder (hasBoundedXPowTorsion_quotient_span_X_pow k m)

/-- Over a nontrivial commutative ring $k$, the polynomial torsion order of the free-plus-torsion
model $k[X] \times (k[X] / (X^m))$ equals $m$, ignoring the free tower summand. -/
@[simp]
theorem polyTorsionOrder_self_prod_quotient_span_X_pow (m : ℕ) :
    polyTorsionOrder k (k[X] × (k[X] ⧸ Ideal.span {(X ^ m : k[X])})) = m := by
  rw [polyTorsionOrder_prod (hasBoundedXPowTorsion_self k)
    (hasBoundedXPowTorsion_quotient_span_X_pow k m), polyTorsionOrder_self,
    polyTorsionOrder_quotient_span_X_pow, Nat.zero_max]

/-- Over a nontrivial commutative ring $k$, the countable direct sum
$\bigoplus_{i \in \mathbb{N}} k[X] / (X^{i+1})$ is nontrivial. -/
theorem nontrivial_directSum_quotient_span_X_pow :
    Nontrivial (⨁ i : ℕ, (k[X] ⧸ Ideal.span {(X ^ (i + 1) : k[X])})) := by
  let Q : ℕ → Type _ := fun i ↦ k[X] ⧸ Ideal.span {(X ^ (i + 1) : k[X])}
  obtain ⟨x, hx⟩ := exists_ne (0 : Q 0)
  refine ⟨⟨DirectSum.lof k[X] ℕ Q 0 x, 0, fun h ↦ hx ?_⟩⟩
  simpa [Q] using congrArg (fun z : ⨁ i : ℕ, Q i ↦ z 0) h

/-- Negative witness for `HasBoundedXPowTorsion`: over a nontrivial commutative ring $k$, the
direct sum $\bigoplus_{i \in \mathbb{N}} k[X] / (X^{i+1})$ contains torsion elements of arbitrarily
large $X$-power order and therefore fails `HasBoundedXPowTorsion`. -/
theorem not_hasBoundedXPowTorsion_directSum_quotient_span_X_pow :
    ¬ HasBoundedXPowTorsion k (⨁ i : ℕ, (k[X] ⧸ Ideal.span {(X ^ (i + 1) : k[X])})) := by
  let Q : ℕ → Type _ := fun i ↦ k[X] ⧸ Ideal.span {(X ^ (i + 1) : k[X])}
  rintro ⟨n, hn⟩
  have hinj : Function.Injective (DirectSum.lof k[X] ℕ Q n) := fun x y hxy ↦ by
    simpa [Q] using congrArg (fun z : ⨁ i : ℕ, Q i ↦ z n) hxy
  have hle : n + 1 ≤ n :=
    (isXPowTorsionBoundedBy_quotient_span_X_pow_iff k (n + 1) n).mp (hn.of_injective hinj)
  omega
end TruncatedQuotientNontrivial

/-! ### 3. Mutual $X^m$-intertwining maps, Lipschitz torsion bound, and degree sandwiches -/
section MutualXPowMaps

/-- Two $k[X]$-modules $M$ and $N$ are mutually $X^m$-intertwined (`HasMutualXPowMaps k M N m`) if
there exist $k[X]$-linear maps $f : M \to N$ and $g : N \to M$ whose composites satisfy
$g(f(x)) = X^m \cdot x$ for all $x \in M$ and $f(g(y)) = X^m \cdot y$ for all $y \in N$. -/
def HasMutualXPowMaps (k M N : Type*) [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]
    [Module k[X] M] [Module k[X] N] (m : ℕ) : Prop :=
  ∃ (f : M →ₗ[k[X]] N) (g : N →ₗ[k[X]] M),
    (∀ x : M, g (f x) = (X ^ m : k[X]) • x) ∧ (∀ y : N, f (g y) = (X ^ m : k[X]) • y)
section Semiring

variable {k M N P : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module k[X] M] [Module k[X] N] [Module k[X] P]

/-- Characterization of `HasMutualXPowMaps k M N m` by existence of $k[X]$-linear maps whose two
composites equal scalar multiplication by $X^m$. -/
@[grind =]
theorem hasMutualXPowMaps_iff {m : ℕ} :
    HasMutualXPowMaps k M N m ↔
      ∃ (f : M →ₗ[k[X]] N) (g : N →ₗ[k[X]] M),
        (∀ x : M, g (f x) = (X ^ m : k[X]) • x) ∧ (∀ y : N, f (g y) = (X ^ m : k[X]) • y) :=
  Iff.rfl

variable (k M) in
/-- Every $k[X]$-module $M$ is mutually $X^0$-intertwined with itself via the identity map. -/
theorem HasMutualXPowMaps.refl : HasMutualXPowMaps k M M 0 :=
  ⟨LinearMap.id, LinearMap.id, fun x ↦ by simp, fun y ↦ by simp⟩

/-- Any $k[X]$-linear equivalence $e : M \simeq_{k[X]} N$ witnesses `HasMutualXPowMaps k M N 0`. -/
theorem HasMutualXPowMaps.of_linearEquiv (e : M ≃ₗ[k[X]] N) : HasMutualXPowMaps k M N 0 :=
  ⟨e.toLinearMap, e.symm.toLinearMap, fun x ↦ by simp, fun y ↦ by simp⟩

/-- Symmetry of mutual $X^m$-intertwining maps. -/
theorem HasMutualXPowMaps.symm {m : ℕ} (h : HasMutualXPowMaps k M N m) :
    HasMutualXPowMaps k N M m :=
  let ⟨f, g, hgf, hfg⟩ := h; ⟨g, f, hfg, hgf⟩

/-- Commutativity equivalence for `HasMutualXPowMaps`. -/
theorem hasMutualXPowMaps_comm {m : ℕ} :
    HasMutualXPowMaps k M N m ↔ HasMutualXPowMaps k N M m :=
  ⟨HasMutualXPowMaps.symm, HasMutualXPowMaps.symm⟩

/-- Transitivity of mutual polynomial-power intertwining maps: exponents add under composition. -/
theorem HasMutualXPowMaps.trans {m₁ m₂ : ℕ} (h₁ : HasMutualXPowMaps k M N m₁)
    (h₂ : HasMutualXPowMaps k N P m₂) : HasMutualXPowMaps k M P (m₁ + m₂) := by
  obtain ⟨f₁, g₁, hgf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, g₂, hgf₂, hfg₂⟩ := h₂
  refine ⟨f₂.comp f₁, g₁.comp g₂, fun x ↦ ?_, fun z ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hgf₂ (f₁ x), map_smul, hgf₁ x, ← mul_smul, ← pow_add, add_comm]
  · simp only [LinearMap.comp_apply]
    rw [hfg₁ (g₂ z), map_smul, hfg₂ z, ← mul_smul, ← pow_add, add_comm]

/-- Monotonicity of `HasMutualXPowMaps` in the exponent. -/
theorem HasMutualXPowMaps.mono {m m' : ℕ} (h : HasMutualXPowMaps k M N m) (hmm' : m ≤ m') :
    HasMutualXPowMaps k M N m' := by
  obtain ⟨f, g, hgf, hfg⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  refine ⟨(X ^ d : k[X]) • f, g, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [LinearMap.smul_apply, map_smul, hgf x, ← mul_smul, ← pow_add, add_comm]
  · rw [LinearMap.smul_apply, hfg y, ← mul_smul, ← pow_add, add_comm]

/-- Given $k[X]$-linear maps $f : M \to N$ and $g : N \to M$ with $g(f(x)) = X^m \cdot x$ and
$f(g(y)) = X^m \cdot y$, $M$ is a torsion $k[X]$-module if and only if $N$ is. -/
theorem isTorsion_iff_of_mutual_X_pow_smul {f : M →ₗ[k[X]] N} {g : N →ₗ[k[X]] M} {m : ℕ}
    (hgf : ∀ x : M, g (f x) = (X ^ m : k[X]) • x)
    (hfg : ∀ y : N, f (g y) = (X ^ m : k[X]) • y) :
    Module.IsTorsion k[X] M ↔ Module.IsTorsion k[X] N := by
  have hcomapf := TauCeti.Submodule.comap_torsion_of_comp_eq_smul (f := f) (g := g)
    (pow_mem X_mem_nonZeroDivisors m) hgf
  have hcomapg := TauCeti.Submodule.comap_torsion_of_comp_eq_smul (f := g) (g := f)
    (pow_mem X_mem_nonZeroDivisors m) hfg
  exact ⟨fun hM y ↦ (Submodule.mem_torsion_iff y).mp
      (hcomapg ▸ (Submodule.mem_torsion_iff (g y)).mpr (@hM (g y))),
    fun hN x ↦ (Submodule.mem_torsion_iff x).mp
      (hcomapf ▸ (Submodule.mem_torsion_iff (f x)).mpr (@hN (f x)))⟩

/-- Mutual $X^m$-intertwining maps preserve the torsion-module predicate `Module.IsTorsion k[X]`. -/
theorem HasMutualXPowMaps.isTorsion_iff {m : ℕ} (h : HasMutualXPowMaps k M N m) :
    Module.IsTorsion k[X] M ↔ Module.IsTorsion k[X] N :=
  let ⟨_, _, hgf, hfg⟩ := h; isTorsion_iff_of_mutual_X_pow_smul hgf hfg

/-- If $M$ and $N$ are mutually $X^m$-intertwined and $X^n$ annihilates
`Submodule.torsion k[X] N`, then $X^{n + m}$ annihilates `Submodule.torsion k[X] M`. -/
theorem HasMutualXPowMaps.isXPowTorsionBoundedBy_add {m n : ℕ} (h : HasMutualXPowMaps k M N m)
    (hN : IsXPowTorsionBoundedBy k N n) : IsXPowTorsionBoundedBy k M (n + m) := by
  obtain ⟨f, g, hgf, -⟩ := h
  intro x hx
  rw [pow_add, mul_smul, ← hgf x, ← map_smul, hN (f x) (f.le_comap_torsion hx), map_zero]

/-- If $M$ and $N$ are mutually $X^m$-intertwined, then $M$ has bounded $X$-power torsion if and
only if $N$ has bounded $X$-power torsion. -/
theorem HasMutualXPowMaps.hasBoundedXPowTorsion_iff {m : ℕ} (h : HasMutualXPowMaps k M N m) :
    HasBoundedXPowTorsion k M ↔ HasBoundedXPowTorsion k N :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n + m, h.symm.isXPowTorsionBoundedBy_add hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n + m, h.isXPowTorsionBoundedBy_add hn⟩⟩

/-- One-sided Alishahi--Eftekhary bound: $\mathfrak{t}_k(M) \le \mathfrak{t}_k(N) + m$. -/
theorem HasMutualXPowMaps.polyTorsionOrder_le_add {m : ℕ} (h : HasMutualXPowMaps k M N m)
    (hbM : HasBoundedXPowTorsion k M) : polyTorsionOrder k M ≤ polyTorsionOrder k N + m :=
  polyTorsionOrder_le_of_isXPowTorsionBoundedBy (h.isXPowTorsionBoundedBy_add
    (isXPowTorsionBoundedBy_polyTorsionOrder (h.hasBoundedXPowTorsion_iff.mp hbM)))

/-- Symmetric Alishahi--Eftekhary bound: $\mathfrak{t}_k(N) \le \mathfrak{t}_k(M) + m$. -/
theorem HasMutualXPowMaps.polyTorsionOrder_le_add_symm {m : ℕ} (h : HasMutualXPowMaps k M N m)
    (hbM : HasBoundedXPowTorsion k M) : polyTorsionOrder k N ≤ polyTorsionOrder k M + m :=
  polyTorsionOrder_le_of_isXPowTorsionBoundedBy
    (h.symm.isXPowTorsionBoundedBy_add (isXPowTorsionBoundedBy_polyTorsionOrder hbM))

/-- Alishahi--Eftekhary Lipschitz inequality: if $M$ and $N$ are mutually $X^m$-intertwined and $M$
has bounded $X$-power torsion, then $|\mathfrak{t}_k(M) - \mathfrak{t}_k(N)| \le m$. -/
theorem HasMutualXPowMaps.abs_polyTorsionOrder_sub_le {m : ℕ} (h : HasMutualXPowMaps k M N m)
    (hbM : HasBoundedXPowTorsion k M) :
    |((polyTorsionOrder k M : ℤ) - (polyTorsionOrder k N : ℤ))| ≤ (m : ℤ) := by
  have h₁ := h.polyTorsionOrder_le_add hbM
  have h₂ := h.polyTorsionOrder_le_add_symm hbM
  exact abs_le.mpr ⟨by omega, by omega⟩
end Semiring
section QuotientSharpness

variable (k : Type*) [CommRing k]

/-- Whenever $a \le b \le a + m$, the quotient projection $k[X]/(X^b) \to k[X]/(X^a)$ and the
$X^m$-multiplication lift $k[X]/(X^a) \to k[X]/(X^b)$ form mutual $X^m$-intertwining maps. -/
theorem hasMutualXPowMaps_quotient_span_X_pow_of_le {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ a + m) :
    HasMutualXPowMaps k (k[X] ⧸ Ideal.span {(X ^ b : k[X])})
      (k[X] ⧸ Ideal.span {(X ^ a : k[X])}) m := by
  let Ia : Ideal k[X] := Ideal.span {(X ^ a : k[X])}
  let Ib : Ideal k[X] := Ideal.span {(X ^ b : k[X])}
  have hle : Ib ≤ Ia := Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X hab)
  have hker : Ia ≤ LinearMap.ker (Ib.mkQ.comp (LinearMap.lsmul k[X] k[X] (X ^ m))) := by
    rw [Ideal.span_le]
    rintro _ ⟨rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearMap.lsmul_apply, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    rw [← pow_add, add_comm]
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow X hbm)
  refine ⟨Submodule.factor hle, Ia.liftQ (Ib.mkQ.comp (LinearMap.lsmul k[X] k[X] (X ^ m))) hker,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using Submodule.Quotient.induction_on with | _ p => rfl
  · induction y using Submodule.Quotient.induction_on with | _ p => rfl

/-- Over any nontrivial commutative ring $k$, $k[X]/(X^a)$ and $k[X]/(X^b)$ are mutually
$X^m$-intertwined if and only if $|a - b| \le m$, proving sharpness of the Lipschitz bound. -/
theorem hasMutualXPowMaps_quotient_span_X_pow_iff [Nontrivial k] (a b m : ℕ) :
    HasMutualXPowMaps k (k[X] ⧸ Ideal.span {(X ^ a : k[X])})
      (k[X] ⧸ Ideal.span {(X ^ b : k[X])}) m ↔ |((a : ℤ) - (b : ℤ))| ≤ (m : ℤ) := by
  constructor
  · intro h
    have habs := h.abs_polyTorsionOrder_sub_le (hasBoundedXPowTorsion_quotient_span_X_pow k a)
    rwa [polyTorsionOrder_quotient_span_X_pow, polyTorsionOrder_quotient_span_X_pow] at habs
  · intro habs
    rcases le_total a b with hab | hba
    · exact (hasMutualXPowMaps_quotient_span_X_pow_of_le k hab
        (by rw [abs_le] at habs; omega)).symm
    · exact hasMutualXPowMaps_quotient_span_X_pow_of_le k hba
        (by rw [abs_le] at habs; omega)

/-- Explicit positive witness for `HasMutualXPowMaps`: $k[X]/(X^3)$ and $k[X]/(X)$ are mutually
$X^2$-intertwined over every commutative ring $k$. -/
theorem hasMutualXPowMaps_quotient_span_X_cube_X_two :
    HasMutualXPowMaps k (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})
      (k[X] ⧸ Ideal.span {(X : k[X])}) 2 := by
  have h := hasMutualXPowMaps_quotient_span_X_pow_of_le k (a := 1) (b := 3) (m := 2)
    (by decide) (by decide)
  rwa [pow_one] at h

/-- Explicit negative witness for `HasMutualXPowMaps`: over any nontrivial commutative ring $k$,
$k[X]/(X^3)$ and $k[X]/(X)$ are not mutually $X^1$-intertwined since $|3 - 1| = 2 > 1$. -/
theorem not_hasMutualXPowMaps_quotient_span_X_cube_X_one [Nontrivial k] :
    ¬ HasMutualXPowMaps k (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})
      (k[X] ⧸ Ideal.span {(X : k[X])}) 1 := by
  intro h
  have h1 : HasMutualXPowMaps k (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})
      (k[X] ⧸ Ideal.span {(X ^ 1 : k[X])}) 1 := by rwa [pow_one]
  rw [hasMutualXPowMaps_quotient_span_X_pow_iff, abs_le] at h1
  omega
end QuotientSharpness
end MutualXPowMaps
end Module

/-! ### Homogeneous non-torsion degree sandwiches and knot-grid cobordism bounds -/

namespace TauCeti.InternalGrading
section DegreeSandwich

variable {k M N : Type*} [CommSemiring k]
  [AddCommMonoid M] [Module k M] [Module k[X] M]
  [AddCommMonoid N] [Module k N] [Module k[X] N]
  (G_M : InternalGrading k M ℤ) (G_N : InternalGrading k N ℤ)

/-- If $f : M \to N$ is $k[X]$-linear and homogeneous of degree $\delta_1$ and admits a
$k[X]$-linear map $g : N \to M$ with $g(f(x)) = X^m \cdot x$, then when $M$ is not torsion and
`G_N.nonTorsionDegrees` is bounded above, $s(G_M) + \delta_1 \le s(G_N)$. -/
theorem supNonTorsionDegree_add_le_of_comp_eq_X_pow_smul {f : M →ₗ[k[X]] N} {g : N →ₗ[k[X]] M}
    {δ₁ : ℤ} {m : ℕ} (hf : LinearMap.IsHomogeneous f G_M.piece G_N.piece δ₁)
    (hgf : ∀ x : M, g (f x) = (X ^ m : k[X]) • x)
    (hM : ¬ Module.IsTorsion k[X] M) (hbddN : BddAbove G_N.nonTorsionDegrees) :
    G_M.supNonTorsionDegree + δ₁ ≤ G_N.supNonTorsionDegree :=
  G_M.supNonTorsionDegree_add_le ((G_M.nonTorsionDegrees_nonempty_iff).mpr hM) hbddN hf
    (TauCeti.Submodule.comap_torsion_of_comp_eq_smul (f := f) (g := g)
      (pow_mem X_mem_nonZeroDivisors m) hgf).le

/-- If $f : M \to N$ and $g : N \to M$ satisfy $g(f(x)) = X^m \cdot x$ and $f(g(y)) = X^m \cdot y$
with $g$ homogeneous of degree $\delta_2$, then when $M$ is not torsion and `G_M.nonTorsionDegrees`
is bounded above, $s(G_N) \le s(G_M) - \delta_2$. -/
theorem supNonTorsionDegree_le_sub_of_comp_eq_X_pow_smul {f : M →ₗ[k[X]] N} {g : N →ₗ[k[X]] M}
    {δ₂ : ℤ} {m : ℕ} (hg : LinearMap.IsHomogeneous g G_N.piece G_M.piece δ₂)
    (hgf : ∀ x : M, g (f x) = (X ^ m : k[X]) • x)
    (hfg : ∀ y : N, f (g y) = (X ^ m : k[X]) • y)
    (hM : ¬ Module.IsTorsion k[X] M) (hbddM : BddAbove G_M.nonTorsionDegrees) :
    G_N.supNonTorsionDegree ≤ G_M.supNonTorsionDegree - δ₂ := by
  have hN : ¬ Module.IsTorsion k[X] N :=
    fun hNt ↦ hM ((Module.isTorsion_iff_of_mutual_X_pow_smul hgf hfg).mpr hNt)
  have hle := G_N.supNonTorsionDegree_add_le_of_comp_eq_X_pow_smul G_M hg hfg hN hbddM
  omega

/-- Homogeneous non-torsion degree sandwich: given $k[X]$-linear maps $f : M \to N$ and
$g : N \to M$ homogeneous of degrees $\delta_1, \delta_2 \in \mathbb{Z}$ with
$g(f(x)) = X^m \cdot x$ and $f(g(y)) = X^m \cdot y$, if $M$ is not torsion and the non-torsion
degrees of $G_M$ and $G_N$ are bounded above, then
$s(G_M) + \delta_1 \le s(G_N) \le s(G_M) - \delta_2$. -/
theorem supNonTorsionDegree_sandwich_of_mutual_X_pow_smul {f : M →ₗ[k[X]] N} {g : N →ₗ[k[X]] M}
    {δ₁ δ₂ : ℤ} {m : ℕ} (hf : LinearMap.IsHomogeneous f G_M.piece G_N.piece δ₁)
    (hg : LinearMap.IsHomogeneous g G_N.piece G_M.piece δ₂)
    (hgf : ∀ x : M, g (f x) = (X ^ m : k[X]) • x)
    (hfg : ∀ y : N, f (g y) = (X ^ m : k[X]) • y)
    (hM : ¬ Module.IsTorsion k[X] M)
    (hbddM : BddAbove G_M.nonTorsionDegrees) (hbddN : BddAbove G_N.nonTorsionDegrees) :
    G_M.supNonTorsionDegree + δ₁ ≤ G_N.supNonTorsionDegree ∧
      G_N.supNonTorsionDegree ≤ G_M.supNonTorsionDegree - δ₂ :=
  ⟨G_M.supNonTorsionDegree_add_le_of_comp_eq_X_pow_smul G_N hf hgf hM hbddN,
    G_M.supNonTorsionDegree_le_sub_of_comp_eq_X_pow_smul G_N hg hgf hfg hM hbddM⟩
end DegreeSandwich
end TauCeti.InternalGrading

namespace TauCeti.GridDiagram.IsKnot
section CobordismMechanism

variable {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m} (hG : G.IsKnot) (hG' : G'.IsKnot)

/-- Over a field $K$ of characteristic two, if the unblocked grid homologies $GH^-(G; K)$ and
$GH^-(G'; K)$ are mutually $U^k$-intertwined, their polynomial torsion orders differ by at most
$k$: $|\mathfrak{t}_K(G) - \mathfrak{t}_K(G')| \le k$. -/
theorem abs_torsionOrder_sub_le_of_hasMutualXPowMaps (K : Type*) [Field K] [CharP K 2] {k : ℕ} :
    let _ := hG.unblockedHomologyModule K
    let _ := hG'.unblockedHomologyModule K
    Module.HasMutualXPowMaps K (G.unblockedHomology K) (G'.unblockedHomology K) k →
      |((hG.torsionOrder K : ℤ) - (hG'.torsionOrder K : ℤ))| ≤ (k : ℤ) := by
  dsimp only
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  intro h
  exact h.abs_polyTorsionOrder_sub_le (hG.hasBoundedXPowTorsion_unblockedHomology K)

/-- Over a commutative ring $K$ of characteristic two, homogeneous $K[U]$-linear maps
$f : GH^-(G; K) \to GH^-(G'; K)$ of Alexander degree $\delta_1$ and
$g : GH^-(G'; K) \to GH^-(G; K)$ of Alexander degree $\delta_2$ whose composites equal
multiplication by $U^k$ sandwich the concordance invariants via
$\tau(G) + \delta_2 \le \tau(G') \le \tau(G) - \delta_1$ whenever $GH^-(G; K)$ is not torsion. -/
theorem tau_sandwich_of_mutual_X_pow_smul (K : Type*) [CommRing K] [CharP K 2]
    {δ₁ δ₂ : ℤ} (k : ℕ) :
    let _ := hG.unblockedHomologyModule K
    let _ := hG'.unblockedHomologyModule K
    ∀ (f : G.unblockedHomology K →ₗ[K[X]] G'.unblockedHomology K)
      (g : G'.unblockedHomology K →ₗ[K[X]] G.unblockedHomology K),
      LinearMap.IsHomogeneous f (hG.alexanderUnblockedHomologyGrading K).piece
        (hG'.alexanderUnblockedHomologyGrading K).piece δ₁ →
      LinearMap.IsHomogeneous g (hG'.alexanderUnblockedHomologyGrading K).piece
        (hG.alexanderUnblockedHomologyGrading K).piece δ₂ →
      (∀ x, g (f x) = (Polynomial.X ^ k : K[X]) • x) →
      (∀ y, f (g y) = (Polynomial.X ^ k : K[X]) • y) →
      ¬ Module.IsTorsion K[X] (G.unblockedHomology K) →
      hG.tau K + δ₂ ≤ hG'.tau K ∧ hG'.tau K ≤ hG.tau K - δ₁ := by
  dsimp only
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  intro f g hf hg hgf hfg hT
  obtain ⟨h₁, h₂⟩ :=
    (hG.alexanderUnblockedHomologyGrading K).supNonTorsionDegree_sandwich_of_mutual_X_pow_smul
      (hG'.alexanderUnblockedHomologyGrading K) hf hg hgf hfg hT
      (hG.bddAbove_nonTorsionDegrees_alexanderUnblockedHomologyGrading K)
      (hG'.bddAbove_nonTorsionDegrees_alexanderUnblockedHomologyGrading K)
  rw [tau_def, tau_def]
  exact ⟨by omega, by omega⟩
end CobordismMechanism
end TauCeti.GridDiagram.IsKnot
