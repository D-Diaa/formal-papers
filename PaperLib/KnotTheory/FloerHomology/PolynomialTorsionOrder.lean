module

public import PaperLib.KnotTheory.FloerHomology.GradedPolynomialTorsion

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Element Polynomial Torsion Order, Base-Change Rank, and PID Structure

This module extends `PaperLib.Topology.FloerKnotHomology.GradedPolynomialTorsion` with three
reusable algebraic components for modules over univariate polynomial rings $k[X]$:

1. **Element-level polynomial torsion order** (`Module.HasXPowTorsion`,
   `Module.polyTorsionElemOrder`): the minimal exponent $n \in \mathbb{N}$ such that
   $X^n \cdot x = 0$, its shift law under $X^m$-multiplication, monotonicity and sandwich
   inequalities under intertwining $k[X]$-linear maps, and the exact maximum (`IsGreatest` /
   `sSup`) characterization of `Module.polyTorsionOrder` under `Module.HasBoundedXPowTorsion`.
2. **Base-change rank invariance under mutual power intertwining**
   (`Module.HasMutualXPowMaps.nonempty_baseChange_linearEquiv_fractionRing`,
   `Module.HasMutualXPowMaps.finrank_baseChange_fractionRing_eq`): over any integral domain $k$,
   mutual $X^m$-intertwining maps invert after base change to the rational function field
   $\mathrm{Frac}(k[X])$, preserving the $\mathrm{Frac}(k[X])$-dimension of
   $\mathrm{Frac}(k[X]) \otimes_{k[X]} M$.
3. **PID structure theorem for bounded $X$-power torsion**
   (`Module.exists_equiv_free_prod_torsion_of_finite`,
   `Module.exists_equiv_pi_quotient_span_X_pow_of_hasBoundedXPowTorsion`,
   `Module.exists_pid_decomposition_of_finrank_eq_one`,
   `Module.polyTorsionOrder_le_one_iff_exists_equiv_self_prod_quotient_X`): over a field $k$, every
   finitely generated $k[X]$-module splits into a free module of rank
   $\dim_{\mathrm{Frac}(k[X])}(\mathrm{Frac}(k[X]) \otimes_{k[X]} M)$ and its torsion submodule;
   under `Module.HasBoundedXPowTorsion`, the torsion summand decomposes into cyclic $X$-primary
   factors $k[X]/(X^{n_i})$ ($n_i \ge 1$) whose supremum equals `Module.polyTorsionOrder`.

## Main declarations

- `Module.HasXPowTorsion`, `Module.polyTorsionElemOrder`, `Module.polyTorsionElemOrder_def`:
  element-level $X$-power torsion predicate and minimal annihilating exponent.
- `Module.X_pow_polyTorsionElemOrder_smul`, `Module.polyTorsionElemOrder_le_iff`,
  `Module.lt_polyTorsionElemOrder_iff`, `Module.polyTorsionElemOrder_eq_zero_iff`,
  `Module.polyTorsionElemOrder_X_pow_smul`, `Module.polyTorsionElemOrder_X_smul`: guarded
  characterizations and $X$-power shift identities.
- `Module.polyTorsionElemOrder_map_le`, `Module.polyTorsionElemOrder_map_of_injective`,
  `Module.polyTorsionElemOrder_X_pow_smul_le_map_of_comp_eq`,
  `Module.polyTorsionElemOrder_le_map_add_of_comp_eq`: functoriality and element-order sandwich
  under mutual $X^m$-intertwining maps.
- `Module.polyTorsionElemOrder_le_polyTorsionOrder`,
  `Module.exists_mem_torsion_polyTorsionElemOrder_eq`,
  `Module.isGreatest_image_polyTorsionElemOrder_torsion`,
  `Module.polyTorsionOrder_eq_sSup_polyTorsionElemOrder`: attainment and `IsGreatest` / `sSup`
  characterization of the global polynomial torsion order.
- `Module.HasMutualXPowMaps.nonempty_baseChange_linearEquiv_fractionRing`,
  `Module.HasMutualXPowMaps.finrank_baseChange_fractionRing_eq`,
  `Module.finrank_baseChange_fractionRing_self`, `Module.finrank_baseChange_fractionRing_fin`,
  `Module.subsingleton_baseChange_fractionRing_of_isTorsion`: base-change linear equivalence and
  rank invariance over `FractionRing k[X]`.
- `Module.polyTorsionOrder_pi`, `Module.polyTorsionOrder_pi_quotient_span_X_pow`,
  `Module.exists_equiv_free_prod_torsion_of_finite`,
  `Module.exists_equiv_self_prod_torsion_of_finrank_eq_one`,
  `Module.exists_equiv_pi_quotient_span_X_pow_of_hasBoundedXPowTorsion`,
  `Module.exists_pid_decomposition_of_finrank_eq_one`,
  `Module.polyTorsionOrder_le_one_iff_exists_equiv_self_prod_quotient_X`: finite-product torsion
  order formula and PID structure decomposition for finitely generated $k[X]$-modules with bounded
  $X$-power torsion.
- `Module.polyTorsionElemOrder_quotient_span_X_pow_one`,
  `Module.polyTorsionElemOrder_quotient_span_X_pow_X_pow`, `Module.not_hasXPowTorsion_self_one`,
  `Module.polyTorsionOrder_self_prod_quotient_X_prod_X_cube`: non-vacuity and sharpness witnesses.
-/

public section

open Polynomial
open scoped DirectSum TensorProduct nonZeroDivisors

namespace Module

/-! ### 1. Element-level polynomial torsion order -/

section ElemDefs

variable (k : Type*) {M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k[X] M]

/-- An element $x \in M$ of a $k[X]$-module has $X$-power torsion if some power $X^n$
($n \in \mathbb{N}$) annihilates $x$. -/
def HasXPowTorsion (x : M) : Prop :=
  ∃ n : ℕ, (X ^ n : k[X]) • x = 0

/-- The element-level polynomial torsion order of $x \in M$: the infimum of all $n \in \mathbb{N}$
such that $X^n \cdot x = 0$. When `HasXPowTorsion k x` holds, this infimum is attained
(`polyTorsionElemOrder_le_iff`); otherwise it takes the `Nat.sInf ∅` fallback value $0$
(`polyTorsionElemOrder_eq_zero_of_not_hasXPowTorsion`). -/
noncomputable def polyTorsionElemOrder (x : M) : ℕ :=
  sInf {n : ℕ | (X ^ n : k[X]) • x = 0}

/-- Definitional unfolding of `Module.polyTorsionElemOrder` as `sInf` of annihilating exponents. -/
theorem polyTorsionElemOrder_def (x : M) :
    polyTorsionElemOrder k x = sInf {n : ℕ | (X ^ n : k[X]) • x = 0} := by rfl

end ElemDefs

section ElemBasic

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k[X] M]

/-- Characterization of `HasXPowTorsion k x` as existence of an annihilating $X$-power. -/
@[grind =]
theorem hasXPowTorsion_iff {x : M} :
    HasXPowTorsion k x ↔ ∃ n : ℕ, (X ^ n : k[X]) • x = 0 :=
  Iff.rfl

private lemma X_pow_smul_eq_zero_of_le {x : M} {m n : ℕ}
    (hm : (X ^ m : k[X]) • x = 0) (hmn : m ≤ n) : (X ^ n : k[X]) • x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_smul, hm, smul_zero]

/-- When $x$ does not have $X$-power torsion, `polyTorsionElemOrder k x` equals the `Nat.sInf ∅`
fallback value $0$. -/
theorem polyTorsionElemOrder_eq_zero_of_not_hasXPowTorsion {x : M} (hx : ¬ HasXPowTorsion k x) :
    polyTorsionElemOrder k x = 0 := by
  have hempty : {n : ℕ | (X ^ n : k[X]) • x = 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ hx ⟨n, hn⟩
  rw [polyTorsionElemOrder_def, hempty, Nat.sInf_empty]

/-- Every exponent $n$ with $X^n \cdot x = 0$ bounds `polyTorsionElemOrder k x` from above. -/
theorem polyTorsionElemOrder_le_of_X_pow_smul_eq_zero {x : M} {n : ℕ}
    (hn : (X ^ n : k[X]) • x = 0) : polyTorsionElemOrder k x ≤ n :=
  Nat.sInf_le hn

/-- Under `HasXPowTorsion k x`, $X^{\mathrm{ord}(x)} \cdot x = 0$. -/
theorem X_pow_polyTorsionElemOrder_smul {x : M} (hx : HasXPowTorsion k x) :
    (X ^ polyTorsionElemOrder k x : k[X]) • x = 0 := by
  rw [polyTorsionElemOrder_def]
  obtain ⟨n, hn⟩ := hx
  exact Nat.sInf_mem (s := {m : ℕ | (X ^ m : k[X]) • x = 0}) ⟨n, hn⟩

/-- Under `HasXPowTorsion k x`, `polyTorsionElemOrder k x ≤ n` holds if and only if
$X^n \cdot x = 0$. -/
theorem polyTorsionElemOrder_le_iff {x : M} (hx : HasXPowTorsion k x) (n : ℕ) :
    polyTorsionElemOrder k x ≤ n ↔ (X ^ n : k[X]) • x = 0 :=
  ⟨fun hle ↦ X_pow_smul_eq_zero_of_le (X_pow_polyTorsionElemOrder_smul hx) hle,
    polyTorsionElemOrder_le_of_X_pow_smul_eq_zero⟩

/-- Under `HasXPowTorsion k x`, `n < polyTorsionElemOrder k x` holds if and only if
$X^n \cdot x \ne 0$. -/
theorem lt_polyTorsionElemOrder_iff {x : M} (hx : HasXPowTorsion k x) (n : ℕ) :
    n < polyTorsionElemOrder k x ↔ (X ^ n : k[X]) • x ≠ 0 := by
  rw [← not_le, polyTorsionElemOrder_le_iff hx]

/-- Under `HasXPowTorsion k x`, `polyTorsionElemOrder k x = 0` holds if and only if $x = 0$. -/
theorem polyTorsionElemOrder_eq_zero_iff {x : M} (hx : HasXPowTorsion k x) :
    polyTorsionElemOrder k x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, polyTorsionElemOrder_le_iff hx, pow_zero, one_smul]

/-- The zero element always has $X$-power torsion. -/
theorem hasXPowTorsion_zero : HasXPowTorsion k (0 : M) :=
  ⟨0, by simp⟩

/-- The zero element has polynomial torsion order $0$. -/
@[simp]
theorem polyTorsionElemOrder_zero : polyTorsionElemOrder k (0 : M) = 0 :=
  (polyTorsionElemOrder_eq_zero_iff hasXPowTorsion_zero).mpr rfl

/-- Under `HasXPowTorsion k x`, `polyTorsionElemOrder k x = n` holds if and only if
$X^n \cdot x = 0$ and $X^m \cdot x \ne 0$ for every $m < n$. -/
theorem polyTorsionElemOrder_eq_iff {x : M} (hx : HasXPowTorsion k x) (n : ℕ) :
    polyTorsionElemOrder k x = n ↔
      (X ^ n : k[X]) • x = 0 ∧ ∀ m < n, (X ^ m : k[X]) • x ≠ 0 := by
  constructor
  · rintro rfl
    exact ⟨X_pow_polyTorsionElemOrder_smul hx,
      fun m hm ↦ (lt_polyTorsionElemOrder_iff hx m).mp hm⟩
  · rintro ⟨hn, hmin⟩
    refine le_antisymm (polyTorsionElemOrder_le_of_X_pow_smul_eq_zero hn) ?_
    by_contra! hlt
    exact hmin (polyTorsionElemOrder k x) hlt (X_pow_polyTorsionElemOrder_smul hx)

/-- Every element with $X$-power torsion lies in `Submodule.torsion k[X] M`. -/
theorem HasXPowTorsion.mem_torsion {x : M} (hx : HasXPowTorsion k x) :
    x ∈ Submodule.torsion k[X] M := by
  obtain ⟨n, hn⟩ := hx
  exact (Submodule.mem_torsion_iff x).mpr ⟨⟨X ^ n, pow_mem X_mem_nonZeroDivisors n⟩, hn⟩

/-- If $M$ has bounded $X$-power torsion, then every element of `Submodule.torsion k[X] M` has
$X$-power torsion. -/
theorem HasBoundedXPowTorsion.hasXPowTorsion_of_mem_torsion
    (hb : HasBoundedXPowTorsion k M) {x : M} (hx : x ∈ Submodule.torsion k[X] M) :
    HasXPowTorsion k x := by
  obtain ⟨n, hn⟩ := hasBoundedXPowTorsion_iff.mp hb
  exact ⟨n, isXPowTorsionBoundedBy_iff.mp hn x hx⟩

/-- Scalar multiplication by $X^m$ preserves `HasXPowTorsion`. -/
theorem HasXPowTorsion.X_pow_smul {x : M} (hx : HasXPowTorsion k x) (m : ℕ) :
    HasXPowTorsion k ((X ^ m : k[X]) • x) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [← mul_smul, ← pow_add, add_comm, pow_add, mul_smul, hn, smul_zero]

/-- Scalar multiplication by $X$ preserves `HasXPowTorsion`. -/
theorem HasXPowTorsion.X_smul {x : M} (hx : HasXPowTorsion k x) :
    HasXPowTorsion k ((X : k[X]) • x) := by
  simpa only [pow_one] using hx.X_pow_smul 1

/-- Under `HasXPowTorsion k x`, multiplying $x$ by $X^m$ decreases its polynomial torsion order by
$m$ (clamped at $0$ in $\mathbb{N}$). -/
theorem polyTorsionElemOrder_X_pow_smul {x : M} (hx : HasXPowTorsion k x) (m : ℕ) :
    polyTorsionElemOrder k ((X ^ m : k[X]) • x) = polyTorsionElemOrder k x - m := by
  have hx' : HasXPowTorsion k ((X ^ m : k[X]) • x) := hx.X_pow_smul m
  have hle : ∀ r : ℕ,
      polyTorsionElemOrder k ((X ^ m : k[X]) • x) ≤ r ↔ polyTorsionElemOrder k x - m ≤ r := by
    intro r
    rw [polyTorsionElemOrder_le_iff hx', ← mul_smul, ← pow_add,
      ← polyTorsionElemOrder_le_iff hx, Nat.sub_le_iff_le_add]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Under `HasXPowTorsion k x`, the polynomial torsion order of $x$ is at most the order of
$X^m \cdot x$ plus $m$. -/
theorem polyTorsionElemOrder_le_polyTorsionElemOrder_X_pow_smul_add
    {x : M} (hx : HasXPowTorsion k x) (m : ℕ) :
    polyTorsionElemOrder k x ≤ polyTorsionElemOrder k ((X ^ m : k[X]) • x) + m := by
  rw [polyTorsionElemOrder_X_pow_smul hx m]
  omega

/-- Under `HasXPowTorsion k x`, multiplying $x$ by $X$ decreases its polynomial torsion order by
$1$ (clamped at $0$ in $\mathbb{N}$). -/
theorem polyTorsionElemOrder_X_smul {x : M} (hx : HasXPowTorsion k x) :
    polyTorsionElemOrder k ((X : k[X]) • x) = polyTorsionElemOrder k x - 1 := by
  simpa only [pow_one] using polyTorsionElemOrder_X_pow_smul hx 1

/-- Under `HasXPowTorsion k x`, the polynomial torsion order of $x$ is at most the order of
$X \cdot x$ plus $1$. -/
theorem polyTorsionElemOrder_le_polyTorsionElemOrder_X_smul_add_one
    {x : M} (hx : HasXPowTorsion k x) :
    polyTorsionElemOrder k x ≤ polyTorsionElemOrder k ((X : k[X]) • x) + 1 := by
  simpa only [pow_one] using polyTorsionElemOrder_le_polyTorsionElemOrder_X_pow_smul_add hx 1

end ElemBasic

section ElemMaps

variable {k M N : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]
  [Module k[X] M] [Module k[X] N]

/-- Any $k[X]$-linear map preserves `HasXPowTorsion`. -/
theorem HasXPowTorsion.map {x : M} (hx : HasXPowTorsion k x) (f : M →ₗ[k[X]] N) :
    HasXPowTorsion k (f x) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

/-- Any $k[X]$-linear map does not increase `polyTorsionElemOrder` on elements with $X$-power
torsion. -/
theorem polyTorsionElemOrder_map_le {x : M} (hx : HasXPowTorsion k x) (f : M →ₗ[k[X]] N) :
    polyTorsionElemOrder k (f x) ≤ polyTorsionElemOrder k x :=
  polyTorsionElemOrder_le_of_X_pow_smul_eq_zero
    (by rw [← map_smul, X_pow_polyTorsionElemOrder_smul hx, map_zero])

/-- An injective $k[X]$-linear map preserves and reflects `HasXPowTorsion`. -/
theorem hasXPowTorsion_map_iff_of_injective {f : M →ₗ[k[X]] N} (hf : Function.Injective f)
    {x : M} : HasXPowTorsion k (f x) ↔ HasXPowTorsion k x := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, hf ?_⟩, fun hx ↦ hx.map f⟩
  rw [map_smul, hn, map_zero]

/-- An injective $k[X]$-linear map preserves `polyTorsionElemOrder` on every element. -/
theorem polyTorsionElemOrder_map_of_injective {f : M →ₗ[k[X]] N} (hf : Function.Injective f)
    (x : M) : polyTorsionElemOrder k (f x) = polyTorsionElemOrder k x := by
  have hset : {n : ℕ | (X ^ n : k[X]) • f x = 0} = {n : ℕ | (X ^ n : k[X]) • x = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, ← map_smul]
    exact ⟨fun h ↦ hf (h.trans (map_zero f).symm), fun h ↦ by rw [h, map_zero]⟩
  rw [polyTorsionElemOrder_def, polyTorsionElemOrder_def, hset]

/-- A $k[X]$-linear equivalence preserves `polyTorsionElemOrder` on every element. -/
theorem polyTorsionElemOrder_linearEquiv (e : M ≃ₗ[k[X]] N) (x : M) :
    polyTorsionElemOrder k (e x) = polyTorsionElemOrder k x :=
  polyTorsionElemOrder_map_of_injective e.injective x

/-- Lower element-order sandwich for intertwining maps: if $g(f(x)) = X^m \cdot x$ and $x$ has
$X$-power torsion, then the torsion order of $X^m \cdot x$ is at most that of $f(x)$. -/
theorem polyTorsionElemOrder_X_pow_smul_le_map_of_comp_eq {f : M →ₗ[k[X]] N} {g : N →ₗ[k[X]] M}
    {m : ℕ} {x : M} (hgf : g (f x) = (X ^ m : k[X]) • x) (hx : HasXPowTorsion k x) :
    polyTorsionElemOrder k ((X ^ m : k[X]) • x) ≤ polyTorsionElemOrder k (f x) := by
  rw [← hgf]
  exact polyTorsionElemOrder_map_le (hx.map f) g

/-- Element-order shift bound for intertwining maps: if $g(f(x)) = X^m \cdot x$ and $x$ has
$X$-power torsion, then the torsion order of $x$ is at most the torsion order of $f(x)$ plus $m$. -/
theorem polyTorsionElemOrder_le_map_add_of_comp_eq {f : M →ₗ[k[X]] N} {g : N →ₗ[k[X]] M}
    {m : ℕ} {x : M} (hgf : g (f x) = (X ^ m : k[X]) • x) (hx : HasXPowTorsion k x) :
    polyTorsionElemOrder k x ≤ polyTorsionElemOrder k (f x) + m :=
  (polyTorsionElemOrder_le_polyTorsionElemOrder_X_pow_smul_add hx m).trans
    (Nat.add_le_add_right (polyTorsionElemOrder_X_pow_smul_le_map_of_comp_eq hgf hx) m)

end ElemMaps

section ElemToGlobal

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k[X] M]

/-- Under `HasBoundedXPowTorsion k M`, every torsion element has polynomial torsion order at most
`polyTorsionOrder k M`. -/
theorem polyTorsionElemOrder_le_polyTorsionOrder (hb : HasBoundedXPowTorsion k M)
    {x : M} (hx : x ∈ Submodule.torsion k[X] M) :
    polyTorsionElemOrder k x ≤ polyTorsionOrder k M :=
  polyTorsionElemOrder_le_of_X_pow_smul_eq_zero
    (isXPowTorsionBoundedBy_iff.mp (isXPowTorsionBoundedBy_polyTorsionOrder hb) x hx)

/-- Under `HasBoundedXPowTorsion k M`, the global polynomial torsion order `polyTorsionOrder k M`
is attained by some torsion element $x \in \mathrm{torsion}_{k[X]}(M)$. -/
theorem exists_mem_torsion_polyTorsionElemOrder_eq (hb : HasBoundedXPowTorsion k M) :
    ∃ x ∈ Submodule.torsion k[X] M, polyTorsionElemOrder k x = polyTorsionOrder k M := by
  rcases Nat.eq_zero_or_pos (polyTorsionOrder k M) with h0 | hpos
  · exact ⟨0, Submodule.zero_mem _, by rw [polyTorsionElemOrder_zero, h0]⟩
  · have hlt : polyTorsionOrder k M - 1 < polyTorsionOrder k M := Nat.sub_lt hpos one_pos
    obtain ⟨x, hx, hne⟩ := (lt_polyTorsionOrder_iff_exists hb _).mp hlt
    have hxt : HasXPowTorsion k x := hb.hasXPowTorsion_of_mem_torsion hx
    have hgt : polyTorsionOrder k M - 1 < polyTorsionElemOrder k x :=
      (lt_polyTorsionElemOrder_iff hxt _).mpr hne
    have hle : polyTorsionElemOrder k x ≤ polyTorsionOrder k M :=
      polyTorsionElemOrder_le_polyTorsionOrder hb hx
    exact ⟨x, hx, by omega⟩

/-- Under `HasBoundedXPowTorsion k M`, `polyTorsionOrder k M` is the greatest element of the set of
element-level torsion orders on `Submodule.torsion k[X] M`. -/
theorem isGreatest_image_polyTorsionElemOrder_torsion (hb : HasBoundedXPowTorsion k M) :
    IsGreatest (polyTorsionElemOrder k '' (Submodule.torsion k[X] M : Set M))
      (polyTorsionOrder k M) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hord⟩ := exists_mem_torsion_polyTorsionElemOrder_eq hb
    exact ⟨x, hx, hord⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact polyTorsionElemOrder_le_polyTorsionOrder hb hx

/-- Under `HasBoundedXPowTorsion k M`, `polyTorsionOrder k M` equals the supremum of
`polyTorsionElemOrder k x` over $x \in \mathrm{torsion}_{k[X]}(M)$. -/
theorem polyTorsionOrder_eq_sSup_polyTorsionElemOrder (hb : HasBoundedXPowTorsion k M) :
    polyTorsionOrder k M =
      sSup (polyTorsionElemOrder k '' (Submodule.torsion k[X] M : Set M)) :=
  (isGreatest_image_polyTorsionElemOrder_torsion hb).csSup_eq.symm

end ElemToGlobal

/-! ### 2. Base-change rank invariance under mutual power intertwining -/

section BaseChangeRank

variable {k M N : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup M] [AddCommGroup N] [Module k[X] M] [Module k[X] N]

/-- Over an integral domain $k$, mutual $X^m$-intertwining $k[X]$-linear maps induce a
$\mathrm{Frac}(k[X])$-linear equivalence after base change to `FractionRing k[X]`. -/
theorem HasMutualXPowMaps.nonempty_baseChange_linearEquiv_fractionRing {m : ℕ}
    (h : HasMutualXPowMaps k M N m) :
    Nonempty ((FractionRing k[X] ⊗[k[X]] M) ≃ₗ[FractionRing k[X]]
      (FractionRing k[X] ⊗[k[X]] N)) := by
  obtain ⟨f, g, hgf, hfg⟩ := hasMutualXPowMaps_iff.mp h
  let K := FractionRing k[X]
  have hXne : algebraMap k[X] K (X ^ m : k[X]) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective k[X] K)
      (pow_mem X_mem_nonZeroDivisors m)
  let u : Kˣ := Units.mk0 (algebraMap k[X] K (X ^ m : k[X])) hXne
  let F : (K ⊗[k[X]] M) →ₗ[K] (K ⊗[k[X]] N) := f.baseChange K
  let G : (K ⊗[k[X]] N) →ₗ[K] (K ⊗[k[X]] M) := g.baseChange K
  have hGF : ((u⁻¹ : Kˣ) • G).comp F = LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, F, G,
        LinearMap.baseChange_tmul, hgf x, TensorProduct.tmul_smul]
      rw [← algebraMap_smul K (X ^ m : k[X]), Units.smul_def, smul_smul]
      have hu : (u⁻¹ : Kˣ).1 * algebraMap k[X] K (X ^ m : k[X]) = 1 := by simp [u]
      rw [hu, one_smul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.id_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂]
  have hFG : F.comp ((u⁻¹ : Kˣ) • G) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r y =>
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Units.smul_def,
        map_smul, F, G, LinearMap.baseChange_tmul, hfg y, TensorProduct.tmul_smul]
      rw [← algebraMap_smul K (X ^ m : k[X]), smul_smul]
      have hu : (u⁻¹ : Kˣ).1 * algebraMap k[X] K (X ^ m : k[X]) = 1 := by simp [u]
      rw [hu, one_smul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.id_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂]
  exact ⟨LinearEquiv.ofLinearMap F ((u⁻¹ : Kˣ) • G) hFG hGF⟩

/-- Over an integral domain $k$, mutually $X^m$-intertwined $k[X]$-modules have equal
$\mathrm{Frac}(k[X])$-dimension after base change to `FractionRing k[X]`. -/
theorem HasMutualXPowMaps.finrank_baseChange_fractionRing_eq {m : ℕ}
    (h : HasMutualXPowMaps k M N m) :
    Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] M) =
      Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] N) := by
  obtain ⟨e⟩ := h.nonempty_baseChange_linearEquiv_fractionRing
  exact e.finrank_eq

end BaseChangeRank

section BaseChangeRankModels

variable (k : Type*) [CommRing k] [IsDomain k]

/-- Over an integral domain $k$, base-changing the rank-one free module $k[X]$ to
`FractionRing k[X]` has dimension $1$. -/
theorem finrank_baseChange_fractionRing_self :
    Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] k[X]) = 1 := by
  rw [Module.finrank_baseChange, Module.finrank_self]

/-- Over an integral domain $k$, base-changing the finite free module `Fin r → k[X]` to
`FractionRing k[X]` has dimension $r$. -/
theorem finrank_baseChange_fractionRing_fin (r : ℕ) :
    Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] (Fin r → k[X])) = r := by
  rw [Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin]

variable {k}

/-- Over an integral domain $k$, base-changing any torsion $k[X]$-module $T$ to
`FractionRing k[X]` produces a subsingleton (zero) vector space. -/
theorem subsingleton_baseChange_fractionRing_of_isTorsion {T : Type*} [AddCommGroup T]
    [Module k[X] T] (hT : Module.IsTorsion k[X] T) :
    Subsingleton (FractionRing k[X] ⊗[k[X]] T) := by
  let K := FractionRing k[X]
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨⟨a, ha⟩, hax⟩ := @hT x
    have hane : algebraMap k[X] K a ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective k[X] K) ha
    have hr : r = a • (r * (algebraMap k[X] K a)⁻¹) := by
      rw [Algebra.smul_def, mul_comm (algebraMap k[X] K a), mul_assoc,
        inv_mul_cancel₀ hane, mul_one]
    rw [hr, TensorProduct.smul_tmul, Submonoid.smul_def] at *
    rw [hax, TensorProduct.tmul_zero]
  | add z₁ z₂ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]

private lemma finrank_baseChange_fractionRing_prod_of_isTorsion {F T : Type*}
    [AddCommGroup F] [AddCommGroup T] [Module k[X] F] [Module k[X] T]
    (hT : Module.IsTorsion k[X] T) :
    Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] (F × T)) =
      Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] F) := by
  let K := FractionRing k[X]
  have hsub : Subsingleton (K ⊗[k[X]] T) := subsingleton_baseChange_fractionRing_of_isTorsion hT
  let e : K ⊗[k[X]] (F × T) ≃ₗ[K] K ⊗[k[X]] F :=
    (TensorProduct.prodRight k[X] K K F T).trans
      { toFun := Prod.fst
        invFun := fun x ↦ (x, 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (hsub.elim 0 y)
        right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

end BaseChangeRankModels

/-! ### 3. Finite-product torsion order and PID structure theorem -/

section FinitePi

variable {k ι : Type*} [CommSemiring k] [Finite ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k[X] (M i)]

private lemma mem_torsion_pi_iff (x : ∀ i : ι, M i) :
    x ∈ Submodule.torsion k[X] (∀ i : ι, M i) ↔
      ∀ i : ι, x i ∈ Submodule.torsion k[X] (M i) := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · intro hx i
    exact (LinearMap.proj (R := k[X]) i).le_comap_torsion hx
  · intro hx
    choose r hr using fun i ↦ (Submodule.mem_torsion_iff (x i)).mp (hx i)
    refine (Submodule.mem_torsion_iff x).mpr ⟨∏ i : ι, r i, ?_⟩
    ext i
    rw [Submonoid.smul_def, Pi.smul_apply, Pi.zero_apply]
    have hfac : ((∏ j : ι, r j : k[X]⁰) : k[X]) =
        (∏ j ∈ Finset.univ.erase i, (r j : k[X])) * (r i : k[X]) := by
      have hprod : ((∏ j : ι, r j : k[X]⁰) : k[X]) = ∏ j : ι, (r j : k[X]) :=
        map_prod (Submonoid.subtype (k[X]⁰)) r Finset.univ
      rw [hprod, mul_comm,
        Finset.mul_prod_erase Finset.univ (fun j ↦ (r j : k[X])) (Finset.mem_univ i)]
    rw [hfac, mul_smul]
    have hri : (r i : k[X]) • x i = 0 := hr i
    rw [hri, smul_zero]

/-- For a finite family of $k[X]$-modules, `IsXPowTorsionBoundedBy` holds on the product if and
only if it holds on every factor. -/
theorem isXPowTorsionBoundedBy_pi_iff (m : ℕ) :
    IsXPowTorsionBoundedBy k (∀ i : ι, M i) m ↔ ∀ i : ι, IsXPowTorsionBoundedBy k (M i) m := by
  classical
  constructor
  · intro h i
    rw [isXPowTorsionBoundedBy_iff]
    intro x hx
    let y : ∀ j : ι, M j := Function.update 0 i x
    have hy : y ∈ Submodule.torsion k[X] (∀ j : ι, M j) := by
      rw [mem_torsion_pi_iff]
      intro j
      by_cases hji : j = i
      · subst hji; simpa [y] using hx
      · simp [y, hji]
    have hann := congrFun (isXPowTorsionBoundedBy_iff.mp h y hy) i
    simpa [y] using hann
  · intro h
    rw [isXPowTorsionBoundedBy_iff]
    intro x hx
    ext i
    exact isXPowTorsionBoundedBy_iff.mp (h i) (x i) ((mem_torsion_pi_iff x).mp hx i)

/-- A finite product of $k[X]$-modules has bounded $X$-power torsion if and only if every factor
does. -/
theorem hasBoundedXPowTorsion_pi_iff :
    HasBoundedXPowTorsion k (∀ i : ι, M i) ↔ ∀ i : ι, HasBoundedXPowTorsion k (M i) := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · intro h i
    obtain ⟨m, hm⟩ := hasBoundedXPowTorsion_iff.mp h
    exact hasBoundedXPowTorsion_iff.mpr ⟨m, (isXPowTorsionBoundedBy_pi_iff m).mp hm i⟩
  · intro h
    choose m hm using fun i ↦ hasBoundedXPowTorsion_iff.mp (h i)
    refine hasBoundedXPowTorsion_iff.mpr
      ⟨Finset.univ.sup m, (isXPowTorsionBoundedBy_pi_iff _).mpr fun i ↦ ?_⟩
    exact (hm i).mono (Finset.le_sup (f := m) (Finset.mem_univ i))

end FinitePi

section FintypePi

variable {k ι : Type*} [CommSemiring k] [Fintype ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k[X] (M i)]

/-- The polynomial torsion order of a finite product of bounded $X$-power torsion $k[X]$-modules
equals the supremum of the polynomial torsion orders of its factors. -/
theorem polyTorsionOrder_pi (hb : ∀ i : ι, HasBoundedXPowTorsion k (M i)) :
    polyTorsionOrder k (∀ i : ι, M i) = Finset.univ.sup (fun i ↦ polyTorsionOrder k (M i)) := by
  have hbPi : HasBoundedXPowTorsion k (∀ i : ι, M i) := hasBoundedXPowTorsion_pi_iff.mpr hb
  refine le_antisymm ?_ ?_
  · rw [polyTorsionOrder_le_iff hbPi, isXPowTorsionBoundedBy_pi_iff]
    intro i
    exact (isXPowTorsionBoundedBy_polyTorsionOrder (hb i)).mono
      (Finset.le_sup (f := fun j ↦ polyTorsionOrder k (M j)) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ ↦ ?_
    exact polyTorsionOrder_le_of_isXPowTorsionBoundedBy
      ((isXPowTorsionBoundedBy_pi_iff _).mp (isXPowTorsionBoundedBy_polyTorsionOrder hbPi) i)

end FintypePi

section FinitePiQuotient

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Over a nontrivial commutative ring $k$, the polynomial torsion order of a finite product of
truncated polynomial quotients $\prod_{i : \mathrm{Fin}\,d} k[X]/(X^{n_i})$ equals
$\sup_i n_i$. -/
@[simp]
theorem polyTorsionOrder_pi_quotient_span_X_pow {d : ℕ} (n : Fin d → ℕ) :
    polyTorsionOrder k (∀ i : Fin d, k[X] ⧸ Ideal.span {(X : k[X]) ^ n i}) =
      Finset.univ.sup n := by
  rw [polyTorsionOrder_pi (fun i ↦ hasBoundedXPowTorsion_quotient_span_X_pow k (n i))]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact polyTorsionOrder_quotient_span_X_pow k (n i)

end FinitePiQuotient

section PIDStructure

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k[X] M] [Module.Finite k[X] M]

/-- Every finitely generated $k[X]$-module $M$ over a field $k$ splits as the product of a finite
free $k[X]$-module of rank $\dim_{\mathrm{Frac}(k[X])}(\mathrm{Frac}(k[X]) \otimes_{k[X]} M)$ and
its torsion submodule `Submodule.torsion k[X] M`. -/
theorem exists_equiv_free_prod_torsion_of_finite :
    Nonempty (M ≃ₗ[k[X]]
      (Fin (Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] M)) → k[X]) ×
        Submodule.torsion k[X] M) := by
  obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) k[X] (M ⧸ Submodule.torsion k[X] M) :=
    Module.basisOfFiniteTypeTorsionFree'
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property _ LinearMap.id (Submodule.torsion k[X] M).mkQ_surjective
  let eSplit : M ≃ₗ[k[X]] Submodule.torsion k[X] M × (M ⧸ Submodule.torsion k[X] M) :=
    (lequivProdOfRightSplitExact (Submodule.torsion k[X] M).injective_subtype
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hs).symm
  let e : M ≃ₗ[k[X]] (Fin r → k[X]) × Submodule.torsion k[X] M :=
    eSplit.trans (((LinearEquiv.refl k[X] _).prodCongr b.equivFun).trans
      (LinearEquiv.prodComm k[X] _ _))
  have hr : Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] M) = r := by
    have heq := (HasMutualXPowMaps.of_linearEquiv e).finrank_baseChange_fractionRing_eq
    rw [heq,
      finrank_baseChange_fractionRing_prod_of_isTorsion (@Submodule.torsion_isTorsion k[X] M _ _ _),
      finrank_baseChange_fractionRing_fin]
  exact ⟨hr ▸ e⟩

/-- Every finitely generated $k[X]$-module $M$ over a field $k$ whose base change to
`FractionRing k[X]` has dimension $1$ splits as $k[X] \times \mathrm{torsion}_{k[X]}(M)$. -/
theorem exists_equiv_self_prod_torsion_of_finrank_eq_one
    (hr : Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] M) = 1) :
    Nonempty (M ≃ₗ[k[X]] k[X] × Submodule.torsion k[X] M) := by
  obtain ⟨e⟩ := exists_equiv_free_prod_torsion_of_finite (k := k) (M := M)
  rw [hr] at e
  exact ⟨e.trans ((LinearEquiv.funUnique (Fin 1) k[X] k[X]).prodCongr (LinearEquiv.refl k[X] _))⟩

/-- Over a field $k$, the torsion submodule of any finitely generated $k[X]$-module with bounded
$X$-power torsion decomposes as a finite product of cyclic $X$-primary quotients
$k[X] / (X^{n_i})$ with every exponent $n_i \ge 1$. -/
theorem exists_equiv_pi_quotient_span_X_pow_of_hasBoundedXPowTorsion
    (hb : HasBoundedXPowTorsion k M) :
    ∃ (d : ℕ) (n : Fin d → ℕ), (∀ i, 1 ≤ n i) ∧
      Nonempty (Submodule.torsion k[X] M ≃ₗ[k[X]]
        (∀ i : Fin d, k[X] ⧸ Ideal.span {(X : k[X]) ^ n i})) := by
  classical
  obtain ⟨N, hN⟩ := hasBoundedXPowTorsion_iff.mp hb
  have hT : Module.IsTorsion' (Submodule.torsion k[X] M) (Submonoid.powers (X : k[X])) := by
    rw [Submodule.isTorsion'_powers_iff]
    intro x
    exact ⟨N, Subtype.ext (isXPowTorsionBoundedBy_iff.mp hN x.1 x.2)⟩
  obtain ⟨d₀, n₀, ⟨eDS⟩⟩ :=
    Module.torsion_by_prime_power_decomposition (Polynomial.irreducible_X (R := k)) hT
  let Q : Fin d₀ → Type _ := fun i ↦ k[X] ⧸ Ideal.span {(X : k[X]) ^ n₀ i}
  let eFun : Submodule.torsion k[X] M ≃ₗ[k[X]] (∀ i : Fin d₀, Q i) :=
    eDS.trans ((DirectSum.linearEquivFunOnFintype k[X] (Fin d₀) _).trans
      (LinearEquiv.piCongrRight fun i ↦
        Submodule.quotEquivOfEq _ _ Ideal.submodule_span_eq))
  let P := {i : Fin d₀ // 1 ≤ n₀ i}
  let eFilter : (∀ i : Fin d₀, Q i) ≃ₗ[k[X]] (∀ p : P, Q p.1) :=
    { toFun := fun f p ↦ f p.1
      invFun := fun g i ↦ if h : 1 ≤ n₀ i then g ⟨i, h⟩ else 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by
        ext i
        by_cases h : 1 ≤ n₀ i
        · simp [h]
        · have hn0 : n₀ i = 0 := by omega
          have hsub : Subsingleton (Q i) := by
            dsimp only [Q]
            rw [hn0, pow_zero, Ideal.span_singleton_one, Submodule.Quotient.subsingleton_iff]
          exact hsub.elim _ _
      right_inv := fun g ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  let σ : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let eReindex : (∀ p : P, Q p.1) ≃ₗ[k[X]] (∀ j : Fin (Fintype.card P), Q (σ j).1) :=
    (LinearEquiv.piCongrLeft k[X] (fun p : P ↦ Q p.1) σ).symm
  exact ⟨Fintype.card P, fun j ↦ n₀ (σ j).1, fun j ↦ (σ j).2,
    ⟨eFun.trans (eFilter.trans eReindex)⟩⟩

/-- PID structure decomposition for rank-one bounded $X$-power torsion $k[X]$-modules over a field
$k$: $M \simeq_{k[X]} k[X] \times \prod_{i : \mathrm{Fin}\,d} k[X]/(X^{n_i})$ with every $n_i \ge 1$
and `polyTorsionOrder k M = Finset.univ.sup n`. -/
theorem exists_pid_decomposition_of_finrank_eq_one
    (hb : HasBoundedXPowTorsion k M)
    (hr : Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] M) = 1) :
    ∃ (d : ℕ) (n : Fin d → ℕ), (∀ i, 1 ≤ n i) ∧
      polyTorsionOrder k M = Finset.univ.sup n ∧
      Nonempty (M ≃ₗ[k[X]] k[X] × (∀ i : Fin d, k[X] ⧸ Ideal.span {(X : k[X]) ^ n i})) := by
  obtain ⟨e₁⟩ := exists_equiv_self_prod_torsion_of_finrank_eq_one hr
  obtain ⟨d, n, hn, ⟨e₂⟩⟩ := exists_equiv_pi_quotient_span_X_pow_of_hasBoundedXPowTorsion hb
  let e := e₁.trans ((LinearEquiv.refl k[X] k[X]).prodCongr e₂)
  have hord : polyTorsionOrder k M = Finset.univ.sup n := by
    rw [polyTorsionOrder_eq_of_linearEquiv e,
      polyTorsionOrder_prod (hasBoundedXPowTorsion_self k)
        (hasBoundedXPowTorsion_pi_iff.mpr fun i ↦
          hasBoundedXPowTorsion_quotient_span_X_pow k (n i)),
      polyTorsionOrder_self, polyTorsionOrder_pi_quotient_span_X_pow, Nat.zero_max]
  exact ⟨d, n, hn, hord, ⟨e⟩⟩

/-- For a finitely generated rank-one $k[X]$-module over a field $k$ with bounded $X$-power
torsion, `polyTorsionOrder k M ≤ 1` holds if and only if $M$ splits as
$k[X] \times (k[X]/(X))^d$ for some $d \in \mathbb{N}$. -/
theorem polyTorsionOrder_le_one_iff_exists_equiv_self_prod_quotient_X
    (hb : HasBoundedXPowTorsion k M)
    (hr : Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]] M) = 1) :
    polyTorsionOrder k M ≤ 1 ↔
      ∃ d : ℕ, Nonempty (M ≃ₗ[k[X]] k[X] × (Fin d → k[X] ⧸ Ideal.span {(X : k[X])})) := by
  constructor
  · intro hle
    obtain ⟨d, n, hn1, hord, ⟨e⟩⟩ := exists_pid_decomposition_of_finrank_eq_one hb hr
    have hni : ∀ i : Fin d, n i = 1 := fun i ↦ by
      have hi_le : n i ≤ 1 :=
        (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (hord ▸ hle)
      have hi_ge : 1 ≤ n i := hn1 i
      omega
    let eQ : (∀ i : Fin d, k[X] ⧸ Ideal.span {(X : k[X]) ^ n i}) ≃ₗ[k[X]]
        (Fin d → k[X] ⧸ Ideal.span {(X : k[X])}) :=
      LinearEquiv.piCongrRight fun i ↦
        Submodule.quotEquivOfEq _ _ (by rw [hni i, pow_one])
    exact ⟨d, ⟨e.trans ((LinearEquiv.refl k[X] k[X]).prodCongr eQ)⟩⟩
  · rintro ⟨d, ⟨e⟩⟩
    let e1 : (Fin d → k[X] ⧸ Ideal.span {(X : k[X])}) ≃ₗ[k[X]]
        (∀ _ : Fin d, k[X] ⧸ Ideal.span {(X : k[X]) ^ (1 : ℕ)}) :=
      LinearEquiv.piCongrRight fun _ ↦ Submodule.quotEquivOfEq _ _ (by rw [pow_one])
    let e' := e.trans ((LinearEquiv.refl k[X] k[X]).prodCongr e1)
    rw [polyTorsionOrder_eq_of_linearEquiv e',
      polyTorsionOrder_prod (hasBoundedXPowTorsion_self k)
        (hasBoundedXPowTorsion_pi_iff.mpr fun _ ↦
          hasBoundedXPowTorsion_quotient_span_X_pow k 1),
      polyTorsionOrder_self, polyTorsionOrder_pi_quotient_span_X_pow k (fun _ : Fin d ↦ 1),
      Nat.zero_max]
    exact Finset.sup_le fun _ _ ↦ le_rfl

end PIDStructure

/-! ### 4. Concrete witnesses for element orders and mixed rank-one models -/

section Witnesses

/-- Negative witness for `HasXPowTorsion`: over any nontrivial commutative semiring $k$, the unit
$1 \in k[X]$ is not annihilated by any power of $X$. -/
theorem not_hasXPowTorsion_self_one (k : Type*) [CommSemiring k] [Nontrivial k] :
    ¬ HasXPowTorsion k (1 : k[X]) := by
  rintro ⟨n, hn⟩
  rw [smul_eq_mul, mul_one] at hn
  have hc := congrArg (fun p : k[X] ↦ p.coeff n) hn
  rw [coeff_X_pow_self, coeff_zero] at hc
  exact one_ne_zero hc

/-- Over any nontrivial commutative ring $k$, the unit coset $1 \in k[X]/(X^m)$ has polynomial
torsion order $m$. -/
@[simp]
theorem polyTorsionElemOrder_quotient_span_X_pow_one (k : Type*) [CommRing k] [Nontrivial k]
    (m : ℕ) :
    polyTorsionElemOrder k (1 : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) = m := by
  have h1mem : (1 : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) ∈
      Submodule.torsion k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) := by
    rw [torsion_quotient_span_X_pow]; exact Submodule.mem_top
  have hxt := (hasBoundedXPowTorsion_quotient_span_X_pow k m).hasXPowTorsion_of_mem_torsion h1mem
  refine le_antisymm ?_ ?_
  · exact (polyTorsionElemOrder_le_polyTorsionOrder
      (hasBoundedXPowTorsion_quotient_span_X_pow k m) h1mem).trans_eq
      (polyTorsionOrder_quotient_span_X_pow k m)
  · by_contra! hlt
    have hann : (X ^ polyTorsionElemOrder k (1 : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) : k[X]) •
        (Submodule.Quotient.mk (1 : k[X]) : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) = 0 :=
      X_pow_polyTorsionElemOrder_smul hxt
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton] at hann
    obtain ⟨q, hq⟩ := hann
    have hc := congrArg (fun p : k[X] ↦ p.coeff
      (polyTorsionElemOrder k (1 : k[X] ⧸ Ideal.span {(X ^ m : k[X])}))) hq
    rw [coeff_X_pow_self, coeff_X_pow_mul', ite_eq_right hlt.not_ge] at hc
    exact one_ne_zero hc

/-- Over any nontrivial commutative ring $k$, the monomial coset $[X^j] \in k[X]/(X^m)$ has
polynomial torsion order $m - j$. -/
theorem polyTorsionElemOrder_quotient_span_X_pow_X_pow (k : Type*) [CommRing k] [Nontrivial k]
    (m j : ℕ) :
    polyTorsionElemOrder k
      (Submodule.Quotient.mk (X ^ j : k[X]) : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) = m - j := by
  have h1mem : (1 : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) ∈
      Submodule.torsion k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) := by
    rw [torsion_quotient_span_X_pow]; exact Submodule.mem_top
  have hxt := (hasBoundedXPowTorsion_quotient_span_X_pow k m).hasXPowTorsion_of_mem_torsion h1mem
  have hmk : (Submodule.Quotient.mk (X ^ j : k[X]) : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) =
      (X ^ j : k[X]) • (1 : k[X] ⧸ Ideal.span {(X ^ m : k[X])}) := by
    change Submodule.Quotient.mk (X ^ j : k[X]) =
      (X ^ j : k[X]) • (Submodule.Quotient.mk (1 : k[X]) : k[X] ⧸ Ideal.span {(X ^ m : k[X])})
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hmk, polyTorsionElemOrder_X_pow_smul hxt j, polyTorsionElemOrder_quotient_span_X_pow_one]

/-- Concrete rank-one mixed model witness: over any nontrivial commutative ring $k$, the module
$k[X] \times (k[X]/(X) \times k[X]/(X^3))$ has polynomial torsion order $3$. -/
theorem polyTorsionOrder_self_prod_quotient_X_prod_X_cube (k : Type*) [CommRing k] [Nontrivial k] :
    polyTorsionOrder k
      (k[X] × ((k[X] ⧸ Ideal.span {(X : k[X])}) × (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])}))) = 3 := by
  let e1 : (k[X] ⧸ Ideal.span {(X : k[X])}) ≃ₗ[k[X]] (k[X] ⧸ Ideal.span {(X ^ 1 : k[X])}) :=
    Submodule.quotEquivOfEq _ _ (by rw [pow_one])
  let e := (LinearEquiv.refl k[X] k[X]).prodCongr
    (e1.prodCongr (LinearEquiv.refl k[X] (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})))
  rw [polyTorsionOrder_eq_of_linearEquiv e,
    polyTorsionOrder_prod (hasBoundedXPowTorsion_self k)
      (hasBoundedXPowTorsion_prod_iff.mpr
        ⟨hasBoundedXPowTorsion_quotient_span_X_pow k 1,
         hasBoundedXPowTorsion_quotient_span_X_pow k 3⟩),
    polyTorsionOrder_prod (hasBoundedXPowTorsion_quotient_span_X_pow k 1)
      (hasBoundedXPowTorsion_quotient_span_X_pow k 3),
    polyTorsionOrder_self, polyTorsionOrder_quotient_span_X_pow,
    polyTorsionOrder_quotient_span_X_pow]
  decide

/-- Over any integral domain $k$, the concrete mixed model
$k[X] \times (k[X]/(X) \times k[X]/(X^3))$ has base-change $\mathrm{Frac}(k[X])$-dimension $1$. -/
theorem finrank_baseChange_fractionRing_self_prod_quotient_X_prod_X_cube
    (k : Type*) [CommRing k] [IsDomain k] :
    Module.finrank (FractionRing k[X]) (FractionRing k[X] ⊗[k[X]]
      (k[X] × ((k[X] ⧸ Ideal.span {(X : k[X])}) × (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})))) = 1 := by
  let e1 : (k[X] ⧸ Ideal.span {(X : k[X])}) ≃ₗ[k[X]] (k[X] ⧸ Ideal.span {(X ^ 1 : k[X])}) :=
    Submodule.quotEquivOfEq _ _ (by rw [pow_one])
  let e := (LinearEquiv.refl k[X] k[X]).prodCongr
    (e1.prodCongr (LinearEquiv.refl k[X] (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})))
  rw [(HasMutualXPowMaps.of_linearEquiv e).finrank_baseChange_fractionRing_eq]
  have htor : Module.IsTorsion k[X]
      ((k[X] ⧸ Ideal.span {(X ^ 1 : k[X])}) × (k[X] ⧸ Ideal.span {(X ^ 3 : k[X])})) := by
    intro ⟨x, y⟩
    have hT1 := isTorsion_quotient_span_X_pow k 1
    have hT3 := isTorsion_quotient_span_X_pow k 3
    obtain ⟨⟨a, ha⟩, hax⟩ := @hT1 x
    obtain ⟨⟨b, hb⟩, hby⟩ := @hT3 y
    refine ⟨⟨a * b, mul_mem ha hb⟩, Prod.ext ?_ ?_⟩
    · change (a * b) • x = 0
      rw [mul_comm, mul_smul]
      have hax' : a • x = 0 := hax
      rw [hax', smul_zero]
    · change (a * b) • y = 0
      rw [mul_smul]
      have hby' : b • y = 0 := hby
      rw [hby', smul_zero]
  rw [finrank_baseChange_fractionRing_prod_of_isTorsion htor, finrank_baseChange_fractionRing_self]

end Witnesses

end Module
