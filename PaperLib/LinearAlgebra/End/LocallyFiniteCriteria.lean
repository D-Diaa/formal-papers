module

public import PaperLib.LinearAlgebra.End.Cyclic
public import PaperLib.LinearAlgebra.End.LocallyFinite
public import PaperLib.LinearAlgebra.End.LocallyNilpotent
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Krylov, Algebraic Closure, and Polynomial Criteria for Locally Finite Endomorphisms

This module develops Krylov-orbit, algebraic-closure, annihilating-polynomial, scalar-extension,
and polynomial-operator criteria for locally finite endomorphisms `Module.End.IsLocallyFinite`:

- **Krylov-orbit and nilpotency criteria**:
  `Module.End.isLocallyFinite_of_forall_finite_krylovSubmodule`,
  `Module.End.isLocallyFinite_iff_forall_finite_krylovSubmodule`, and
  `Module.End.IsLocallyNilpotent.isLocallyFinite`.
- **Intertwiner, quotient, restriction, and commuting-pair closure**:
  `Module.End.IsLocallyFinite.of_surjective_intertwine`, `Module.End.IsLocallyFinite.mapQ`,
  `Module.End.exists_finite_invtSubmodule_mem_pair`, `Module.End.isLocallyFinite_of_finite`,
  `Module.End.isLocallyFinite_iff_exists_invtSubmodule_finite`,
  `Module.End.IsLocallyFinite.restrict`, `Module.End.IsLocallyFinite.pow`,
  `Module.End.IsLocallyFinite.smul`, `Module.End.IsLocallyFinite.neg`,
  `Module.End.isLocallyFinite_neg_iff`, `Module.End.IsLocallyFinite.add`,
  `Module.End.IsLocallyFinite.sub`, `Module.End.IsLocallyFinite.mul_left`,
  `Module.End.IsLocallyFinite.mul_right`, and `Module.End.IsLocallyFinite.prodMap`.
- **Field annihilator criteria, scalar extension, and polynomial witnesses**:
  `Module.End.isLocallyFinite_iff_exists_monic_aeval_apply_eq_zero`,
  `Module.End.isLocallyFinite_iff_exists_ne_zero_aeval_apply_eq_zero`,
  `Module.End.IsLocallyFinite.baseChange`, `Polynomial.isLocallyFinite_derivative'`,
  `Polynomial.isLocallyFinite_euler`, and `Polynomial.not_isLocallyFinite_mul_X`.
-/

public section

open Finset Polynomial
open scoped TensorProduct

namespace Module.End

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If every Krylov orbit submodule $K_f(x)$ is finitely generated over $R$, then $f$ is locally
finite. -/
theorem isLocallyFinite_of_forall_finite_krylovSubmodule {f : End R M}
    (h : ∀ x : M, Module.Finite R (f.krylovSubmodule x)) : f.IsLocallyFinite :=
  isLocallyFinite_iff.mpr fun x ↦
    ⟨f.krylovSubmodule x, Module.Finite.iff_fg.mp (h x), f.mem_krylovSubmodule_self x,
      fun _ hu ↦ f.apply_mem_krylovSubmodule hu⟩

/-- Every locally nilpotent endomorphism is locally finite. -/
theorem IsLocallyNilpotent.isLocallyFinite {f : End R M} (hf : f.IsLocallyNilpotent) :
    f.IsLocallyFinite :=
  isLocallyFinite_of_forall_finite_krylovSubmodule fun x ↦ by
    obtain ⟨n, hn⟩ := hf x
    have heq : f.krylovSubmodule x =
        Submodule.span R (Set.range fun i : Fin n ↦ (f ^ (i : ℕ)) x) := by
      rw [krylovSubmodule_def]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨m, rfl⟩
        by_cases hm : m < n
        · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
        · have hm0 : (f ^ m) x = 0 := Module.End.pow_map_zero_of_le (not_lt.mp hm) hn
          dsimp only
          rw [hm0]
          exact Submodule.zero_mem _
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(i : ℕ), rfl⟩
    rw [heq]
    exact Module.Finite.span_of_finite R (Set.finite_range _)

/-- Local finiteness pushes forward along a surjective intertwining linear map. -/
theorem IsLocallyFinite.of_surjective_intertwine {ψ : M →ₗ[R] N} {f : End R M} {g : End R N}
    (hψ : ψ ∘ₗ f = g ∘ₗ ψ) (hsurj : Function.Surjective ψ) (hf : f.IsLocallyFinite) :
    g.IsLocallyFinite := by
  rw [isLocallyFinite_iff] at hf ⊢
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨U, hUFG, hxU, hUinv⟩ := hf x
  refine ⟨U.map ψ, hUFG.map ψ, Submodule.mem_map_of_mem hxU, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hcomm : g (ψ u) = ψ (f u) := (LinearMap.congr_fun hψ u).symm
  rw [hcomm]
  exact Submodule.mem_map_of_mem (hUinv u hu)

end Semiring

section Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Local finiteness passes to the quotient endomorphism induced on $M / p$ by an $f$-invariant
submodule $p \le M$. -/
theorem IsLocallyFinite.mapQ {f : End R M} (hf : f.IsLocallyFinite)
    {p : Submodule R M} (hp : p ≤ p.comap f) :
    IsLocallyFinite (p.mapQ p f hp) :=
  hf.of_surjective_intertwine (ψ := p.mkQ) rfl (Submodule.mkQ_surjective p)

end Quotient

section NoetherianCommRing

variable {R M N : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

omit [IsNoetherianRing R] in
private lemma invtSubmodule_pow_of_invtSubmodule {f : End R M} {W : Submodule R M}
    (hW : W ∈ f.invtSubmodule) (k : ℕ) : W ∈ (f ^ k).invtSubmodule := by
  rw [mem_invtSubmodule] at hW ⊢
  intro y hy
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [Submodule.mem_comap] at ih ⊢
    rw [pow_succ', mul_apply_eq_comp]
    exact hW ih

/-- Over a Noetherian commutative ring $R$, an endomorphism $f$ is locally finite if and only if
every Krylov orbit submodule $K_f(x)$ is finitely generated over $R$. -/
theorem isLocallyFinite_iff_forall_finite_krylovSubmodule {f : End R M} :
    f.IsLocallyFinite ↔ ∀ x : M, Module.Finite R (f.krylovSubmodule x) := by
  refine ⟨fun hf x ↦ ?_, isLocallyFinite_of_forall_finite_krylovSubmodule⟩
  obtain ⟨U, hUFG, hxU, hUinv⟩ := isLocallyFinite_iff.mp hf x
  have hmem : U ∈ f.invtSubmodule := (mem_invtSubmodule (f := f) (p := U)).mpr hUinv
  have hle : f.krylovSubmodule x ≤ U := (f.krylovSubmodule_le_iff_mem hmem).mpr hxU
  have : Module.Finite R U := Module.Finite.iff_fg.mpr hUFG
  have : IsNoetherian R U := isNoetherian_of_isNoetherianRing_of_finite R U
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Every endomorphism of a finitely generated module over a Noetherian commutative ring (in
particular, of any finite-dimensional vector space) is locally finite. -/
theorem isLocallyFinite_of_finite [Module.Finite R M] (f : End R M) : f.IsLocallyFinite :=
  isLocallyFinite_of_forall_finite_krylovSubmodule fun _ ↦ inferInstance

/-- Over a Noetherian commutative ring $R$, an endomorphism $f$ is locally finite if and only if
every vector $x \in M$ lies in a finitely generated $f$-invariant $R$-submodule of $M$. -/
theorem isLocallyFinite_iff_exists_invtSubmodule_finite {f : End R M} :
    f.IsLocallyFinite ↔
      ∀ x : M, ∃ W ∈ f.invtSubmodule, x ∈ W ∧ Module.Finite R W := by
  rw [isLocallyFinite_iff_forall_finite_krylovSubmodule]
  refine ⟨fun hf x ↦ ⟨f.krylovSubmodule x, f.krylovSubmodule_mem_invtSubmodule x,
    f.mem_krylovSubmodule_self x, hf x⟩, fun h x ↦ ?_⟩
  obtain ⟨W, hW, hxW, hfin⟩ := h x
  have hle : f.krylovSubmodule x ≤ W := (f.krylovSubmodule_le_iff_mem hW).mpr hxW
  have : IsNoetherian R W := isNoetherian_of_isNoetherianRing_of_finite R W
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Local finiteness passes to restrictions to invariant submodules over a Noetherian commutative
ring. -/
theorem IsLocallyFinite.restrict {f : End R M} (hf : f.IsLocallyFinite)
    {p : Submodule R M} (hp : p ∈ f.invtSubmodule) :
    IsLocallyFinite (f.restrict hp : End R p) := by
  rw [isLocallyFinite_iff_forall_finite_krylovSubmodule] at hf ⊢
  intro x
  let fp : End R p := f.restrict hp
  have hinter : p.subtype ∘ₗ fp = f ∘ₗ p.subtype := rfl
  have heq : (fp.krylovSubmodule x).map p.subtype = f.krylovSubmodule x.1 :=
    map_krylovSubmodule_of_intertwine hinter x
  have hfin : Module.Finite R ((fp.krylovSubmodule x).map p.subtype) := by
    rw [heq]
    exact hf x.1
  let e : fp.krylovSubmodule x ≃ₗ[R] ((fp.krylovSubmodule x).map p.subtype) :=
    (fp.krylovSubmodule x).equivMapOfInjective p.subtype p.subtype_injective
  exact Module.Finite.equiv e.symm

/-- Given commuting locally finite endomorphisms $f, g \in \mathrm{End}_R(M)$ over a Noetherian
commutative ring $R$ and any vector $x \in M$, there exists a finitely generated $R$-submodule
$W \le M$ containing $x$ that is simultaneously invariant under $f$ and $g$. -/
theorem exists_finite_invtSubmodule_mem_pair {f g : End R M}
    (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite) (hfg : Commute f g) (x : M) :
    ∃ W : Submodule R M,
      x ∈ W ∧ W ∈ f.invtSubmodule ∧ W ∈ g.invtSubmodule ∧ Module.Finite R W := by
  classical
  rw [isLocallyFinite_iff_forall_finite_krylovSubmodule] at hf hg
  have hUfin : (f.krylovSubmodule x).FG := Module.Finite.iff_fg.mp (hf x)
  obtain ⟨s, hs⟩ := hUfin
  let W : Submodule R M := ⨆ u : s, g.krylovSubmodule u.1
  have hspan_le : Submodule.span R (s : Set M) ≤ W := by
    rw [Submodule.span_le]
    intro u hu
    exact le_iSup (fun v : s ↦ g.krylovSubmodule v.1) ⟨u, hu⟩
      (g.mem_krylovSubmodule_self u)
  have hxW : x ∈ W := by
    have hxU : x ∈ f.krylovSubmodule x := f.mem_krylovSubmodule_self x
    rw [← hs] at hxU
    exact hspan_le hxU
  have hWg : W ∈ g.invtSubmodule := by
    rw [mem_invtSubmodule]
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem u z hz =>
      exact le_iSup (fun v : s ↦ g.krylovSubmodule v.1) u
        (g.apply_mem_krylovSubmodule hz)
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  have hWf : W ∈ f.invtSubmodule := by
    rw [mem_invtSubmodule]
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem u z hz =>
      have hfu_mem : f u.1 ∈ W := by
        have huU : u.1 ∈ f.krylovSubmodule x := by
          rw [← hs]
          exact Submodule.subset_span u.2
        have hfuU : f u.1 ∈ f.krylovSubmodule x := f.apply_mem_krylovSubmodule huU
        rw [← hs] at hfuU
        exact hspan_le hfuU
      have hmap : (g.krylovSubmodule u.1).map f ≤ W := by
        rw [map_krylovSubmodule_of_intertwine hfg.eq]
        exact (g.krylovSubmodule_le_iff_mem hWg).mpr hfu_mem
      exact hmap (Submodule.mem_map_of_mem hz)
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  have hWfin : Module.Finite R W :=
    Module.Finite.iff_fg.mpr
      (Submodule.fg_iSup (fun u : s ↦ g.krylovSubmodule u.1) fun u ↦
        Module.Finite.iff_fg.mp (hg u.1))
  exact ⟨W, hxW, hWf, hWg, hWfin⟩

/-- Every power $f^k$ of a locally finite endomorphism is locally finite over a Noetherian
commutative ring. -/
theorem IsLocallyFinite.pow {f : End R M} (hf : f.IsLocallyFinite) (k : ℕ) :
    (f ^ k).IsLocallyFinite := by
  have hfk := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf
  rw [isLocallyFinite_iff_exists_invtSubmodule_finite]
  intro x
  exact ⟨f.krylovSubmodule x,
    invtSubmodule_pow_of_invtSubmodule (f.krylovSubmodule_mem_invtSubmodule x) k,
    f.mem_krylovSubmodule_self x, hfk x⟩

/-- Every scalar multiple $c \cdot f$ of a locally finite endomorphism is locally finite over a
Noetherian commutative ring. -/
theorem IsLocallyFinite.smul {f : End R M} (hf : f.IsLocallyFinite) (c : R) :
    (c • f).IsLocallyFinite := by
  have hfk := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf
  rw [isLocallyFinite_iff_exists_invtSubmodule_finite]
  intro x
  refine ⟨f.krylovSubmodule x, ?_, f.mem_krylovSubmodule_self x, hfk x⟩
  intro y hy
  rw [Submodule.mem_comap, LinearMap.smul_apply]
  exact (f.krylovSubmodule x).smul_mem c (f.apply_mem_krylovSubmodule hy)

/-- The negation $-f$ of a locally finite endomorphism is locally finite over a Noetherian
commutative ring. -/
theorem IsLocallyFinite.neg {f : End R M} (hf : f.IsLocallyFinite) : (-f).IsLocallyFinite := by
  simpa using hf.smul (-1)

/-- An endomorphism $-f$ is locally finite if and only if $f$ is locally finite over a Noetherian
commutative ring. -/
@[simp]
theorem isLocallyFinite_neg_iff {f : End R M} : (-f).IsLocallyFinite ↔ f.IsLocallyFinite :=
  ⟨fun h ↦ by simpa using h.neg, IsLocallyFinite.neg⟩

/-- The sum of two commuting locally finite endomorphisms is locally finite over a Noetherian
commutative ring. -/
theorem IsLocallyFinite.add {f g : End R M} (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite)
    (hfg : Commute f g) : (f + g).IsLocallyFinite := by
  rw [isLocallyFinite_iff_exists_invtSubmodule_finite]
  intro x
  obtain ⟨W, hxW, hWf, hWg, hWfin⟩ := exists_finite_invtSubmodule_mem_pair hf hg hfg x
  exact ⟨W, invtSubmodule_inf_invtSubmodule_le_invtSubmodule_add f g ⟨hWf, hWg⟩, hxW, hWfin⟩

/-- The difference of two commuting locally finite endomorphisms is locally finite over a
Noetherian commutative ring. -/
theorem IsLocallyFinite.sub {f g : End R M} (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite)
    (hfg : Commute f g) : (f - g).IsLocallyFinite := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg hfg.neg_right

/-- If $f$ and $g$ commute and are both locally finite, then $f \circ g$ is locally finite over a
Noetherian commutative ring. -/
theorem IsLocallyFinite.mul_left {f g : End R M} (hf : f.IsLocallyFinite)
    (hg : g.IsLocallyFinite) (hfg : Commute f g) : (f * g).IsLocallyFinite := by
  rw [isLocallyFinite_iff_exists_invtSubmodule_finite]
  intro x
  obtain ⟨W, hxW, hWf, hWg, hWfin⟩ := exists_finite_invtSubmodule_mem_pair hf hg hfg x
  refine ⟨W, ?_, hxW, hWfin⟩
  intro y hy
  rw [Submodule.mem_comap, mul_apply_eq_comp]
  exact hWf (hWg hy)

/-- If $f$ and $g$ commute and are both locally finite, then $g \circ f$ is locally finite over a
Noetherian commutative ring. -/
theorem IsLocallyFinite.mul_right {f g : End R M} (hf : f.IsLocallyFinite)
    (hg : g.IsLocallyFinite) (hfg : Commute f g) : (g * f).IsLocallyFinite := by
  rw [← hfg.eq]
  exact hf.mul_left hg hfg

/-- Local finiteness is preserved by binary products of endomorphisms over a Noetherian commutative
ring. -/
theorem IsLocallyFinite.prodMap {f : End R M} {g : End R N}
    (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite) :
    IsLocallyFinite (f.prodMap g) := by
  have hfk := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf
  have hgk := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hg
  rw [isLocallyFinite_iff_exists_invtSubmodule_finite]
  rintro ⟨x, y⟩
  refine ⟨(f.krylovSubmodule x).prod (g.krylovSubmodule y), ?_,
    ⟨f.mem_krylovSubmodule_self x, g.mem_krylovSubmodule_self y⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨f.apply_mem_krylovSubmodule ha, g.apply_mem_krylovSubmodule hb⟩
  · have := hfk x
    have := hgk y
    let e : (f.krylovSubmodule x × g.krylovSubmodule y) ≃ₗ[R]
        ((f.krylovSubmodule x).prod (g.krylovSubmodule y)) :=
      { toFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Module.Finite.equiv e

end NoetherianCommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, an endomorphism $f \in \mathrm{End}_K(V)$ is locally finite if and only if
every vector $v \in V$ is annihilated by $p(f)$ for some monic polynomial $p \in K[X]$. -/
theorem isLocallyFinite_iff_exists_monic_aeval_apply_eq_zero {f : End K V} :
    f.IsLocallyFinite ↔ ∀ v : V, ∃ p : K[X], p.Monic ∧ aeval f p v = 0 := by
  rw [isLocallyFinite_iff_forall_finite_krylovSubmodule]
  constructor
  · intro hf v
    have : FiniteDimensional K (f.krylovSubmodule v) := hf v
    let fW : End K (f.krylovSubmodule v) := f.restrict (f.krylovSubmodule_mem_invtSubmodule v)
    refine ⟨minpoly K fW, minpoly.monic (Algebra.IsIntegral.isIntegral fW), ?_⟩
    have hpow_n : ∀ (n : ℕ) (w : f.krylovSubmodule v), ((f ^ n) w.1) = ((fW ^ n) w).1 := by
      intro n
      induction n with
      | zero => intro w; rfl
      | succ n ih =>
        intro w
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        exact congrArg f (ih w)
    have hpow : ∀ (q : K[X]) (w : f.krylovSubmodule v),
        ((aeval f q w.1 : V)) = (aeval fW q w : V) := by
      intro q w
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
      | monomial n a =>
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one]
        rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, LinearMap.smul_apply,
          LinearMap.smul_apply, Submodule.coe_smul, hpow_n]
    have hmin := LinearMap.congr_fun (minpoly.aeval K fW) ⟨v, f.mem_krylovSubmodule_self v⟩
    have hmin_val := congrArg Subtype.val hmin
    rw [hpow (minpoly K fW) ⟨v, f.mem_krylovSubmodule_self v⟩]
    simpa only [LinearMap.zero_apply, Submodule.coe_zero] using hmin_val
  · intro h v
    obtain ⟨p, hpMonic, hpv⟩ := h v
    rw [krylovSubmodule_eq_span_fin_of_aeval_eq_zero hpMonic hpv]
    exact Module.Finite.span_of_finite K (Set.finite_range _)

/-- Over a field $K$, an endomorphism $f \in \mathrm{End}_K(V)$ is locally finite if and only if
every vector $v \in V$ is annihilated by $p(f)$ for some nonzero polynomial $p \in K[X]$. -/
theorem isLocallyFinite_iff_exists_ne_zero_aeval_apply_eq_zero {f : End K V} :
    f.IsLocallyFinite ↔ ∀ v : V, ∃ p : K[X], p ≠ 0 ∧ aeval f p v = 0 := by
  rw [isLocallyFinite_iff_exists_monic_aeval_apply_eq_zero]
  constructor
  · exact fun h v ↦ let ⟨p, hp, hv⟩ := h v; ⟨p, hp.ne_zero, hv⟩
  · intro h v
    obtain ⟨p, hp0, hpv⟩ := h v
    refine ⟨p.leadingCoeff⁻¹ • p, monic_of_natDegree_le_of_coeff_eq_one p.natDegree ?_ ?_, ?_⟩
    · exact natDegree_smul_le _ _
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← leadingCoeff,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0)]
    · rw [map_smul, LinearMap.smul_apply, hpv, smul_zero]

/-- Scalar extension to any commutative $K$-algebra $L$ preserves local finiteness of
endomorphisms over a field $K$. -/
theorem IsLocallyFinite.baseChange (L : Type*) [CommRing L] [Algebra K L]
    {f : End K V} (hf : f.IsLocallyFinite) :
    Module.End.IsLocallyFinite (f.baseChange L) := by
  rw [isLocallyFinite_iff_exists_monic_aeval_apply_eq_zero] at hf
  refine isLocallyFinite_of_forall_finite_krylovSubmodule fun z ↦ ?_
  have hex : ∃ p : K[X], p.Monic ∧ aeval (f.baseChange L) (p.map (algebraMap K L)) z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul s v =>
      obtain ⟨p, hpMonic, hpv⟩ := hf v
      refine ⟨p, hpMonic, ?_⟩
      have hcomm : (algebraMap L (End L (L ⊗[K] V))).comp (algebraMap K L) =
          (Module.End.baseChangeHom K L V).toRingHom.comp (algebraMap K (End K V)) := by
        refine RingHom.ext fun c ↦ ?_
        rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K L]
        exact ((Module.End.baseChangeHom K L V).commutes c).symm
      have haev := (Polynomial.map_aeval_eq_aeval_map hcomm p f).symm
      change (aeval ((Module.End.baseChangeHom K L V).toRingHom f) (p.map (algebraMap K L)))
        (s ⊗ₜ[K] v) = 0
      rw [haev]
      change (aeval f p).baseChange L (s ⊗ₜ[K] v) = 0
      rw [LinearMap.baseChange_tmul, hpv, TensorProduct.tmul_zero]
    | add x y hx hy =>
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨q, hq, hqy⟩ := hy
      refine ⟨p * q, hp.mul hq, ?_⟩
      rw [Polynomial.map_mul, map_mul, map_add]
      have h1 : (aeval (f.baseChange L) (p.map (algebraMap K L)) *
          aeval (f.baseChange L) (q.map (algebraMap K L))) x = 0 := by
        rw [← map_mul, mul_comm, map_mul, _root_.mul_apply_eq_comp, hpx, map_zero]
      have h2 : (aeval (f.baseChange L) (p.map (algebraMap K L)) *
          aeval (f.baseChange L) (q.map (algebraMap K L))) y = 0 := by
        rw [_root_.mul_apply_eq_comp, hqy, map_zero]
      rw [h1, h2, add_zero]
  obtain ⟨p, hpMonic, hpz⟩ := hex
  rw [krylovSubmodule_eq_span_fin_of_aeval_eq_zero (hpMonic.map (algebraMap K L)) hpz]
  exact Module.Finite.span_of_finite L (Set.finite_range _)

end Field

end Module.End

namespace Polynomial

/-- The formal derivative $D = \frac{\mathrm{d}}{\mathrm{d}X}$ on $R[X]$ is locally finite
over any commutative semiring $R$. -/
theorem isLocallyFinite_derivative' {R : Type*} [CommSemiring R] :
    Module.End.IsLocallyFinite (derivative' : Derivation R R[X] R[X]).toLinearMap :=
  (isLocallyNilpotent_derivative' (R := R)).isLocallyFinite

/-- The Euler operator $X \frac{\mathrm{d}}{\mathrm{d}X}$ on $R[X]$ is locally finite over any
Noetherian commutative ring $R$. -/
theorem isLocallyFinite_euler {R : Type*} [CommRing R] [IsNoetherianRing R] :
    Module.End.IsLocallyFinite
      ((X : R[X]) • (derivative' : Derivation R R[X] R[X])).toLinearMap := by
  rw [Module.End.isLocallyFinite_iff_exists_invtSubmodule_finite]
  intro p
  have hp_mem : p ∈ Polynomial.degreeLT R (p.natDegree + 1) := by
    rw [Polynomial.mem_degreeLT]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  have hfin : Module.Finite R (Polynomial.degreeLT R (p.natDegree + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv R (p.natDegree + 1)).symm
  refine ⟨Polynomial.degreeLT R (p.natDegree + 1), ?_, hp_mem, hfin⟩
  intro q hq
  rw [Submodule.mem_comap]
  rw [Polynomial.mem_degreeLT] at hq ⊢
  change (X * q.derivative).degree < ↑(p.natDegree + 1)
  by_cases hq0 : q.derivative = 0
  · simp [hq0]
  · have hqn : q ≠ 0 := fun h ↦ hq0 (by simp [h])
    have hq1 : 1 ≤ q.natDegree := by
      by_contra hlt
      have hdeg0 : q.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
      simp at hq0
    have hq_nat : q.natDegree < p.natDegree + 1 := by
      rw [degree_eq_natDegree hqn] at hq
      exact WithBot.coe_lt_coe.mp hq
    have hnat : (X * q.derivative).natDegree ≤ p.natDegree := by
      calc (X * q.derivative).natDegree
          ≤ X.natDegree + q.derivative.natDegree := natDegree_mul_le
        _ ≤ 1 + (q.natDegree - 1) := by
            gcongr
            · exact natDegree_X_le
            · exact natDegree_derivative_le q
        _ ≤ p.natDegree := by omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))

/-- **Sharpness witness**: multiplication by $X$ on $\mathbb{Q}[X]$ is not locally finite, as
its iterates on $1$ are the linearly independent monomials $X^n$. -/
theorem not_isLocallyFinite_mul_X :
    ¬ Module.End.IsLocallyFinite (LinearMap.mul ℚ ℚ[X] X) := by
  rw [Module.End.isLocallyFinite_iff_exists_ne_zero_aeval_apply_eq_zero]
  push Not
  refine ⟨1, fun p hp0 hp ↦ ?_⟩
  have heval : ∀ (q : ℚ[X]) (y : ℚ[X]), aeval (LinearMap.mul ℚ ℚ[X] X) q y = q * y := by
    intro q y
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb, add_mul]
    | monomial n c =>
      have hpow : ∀ k : ℕ, ((LinearMap.mul ℚ ℚ[X] X) ^ k) y = X ^ k * y := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', _root_.mul_apply_eq_comp, LinearMap.mul_apply', ih, ← mul_assoc,
            ← pow_succ']
      simp [Algebra.algebraMap_eq_smul_one, hpow, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul,
        mul_assoc]
  rw [heval p 1, mul_one] at hp
  exact hp0 hp

end Polynomial
