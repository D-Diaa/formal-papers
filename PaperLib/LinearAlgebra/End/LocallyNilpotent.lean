module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.LinearAlgebra.End.Exp
public import TauCeti.RingTheory.Nilpotent.Log

import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Locally Nilpotent Endomorphisms, Commuting Perturbations, and Pointwise Logarithms

An endomorphism $f \in \mathrm{End}_R(M)$ of a module $M$ over a semiring $R$ is *locally
nilpotent* if every vector $x \in M$ is annihilated by some finite power $f^n(x) = 0$,
equivalently $\bigsqcup_{n \in \mathbb{N}} \ker(f^n) = \top$. When $M$ is an additive group, an
endomorphism $u \in \mathrm{End}_R(M)$ is *locally unipotent* if $u - 1$ is locally nilpotent.
Building on TauCeti's `Module.End.locallyNilpotentExp`,
`Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero`, and `IsNilpotent.log`, this module
develops closure and functoriality properties, commuting invertible perturbations with pointwise
Neumann series, the pointwise logarithm and exponential–logarithm bijection, filtration kernel and
range preservation, and the infinite-dimensional derivative witness on $\mathbb{Q}[X]$.

## Main declarations

- `Module.End.IsLocallyNilpotent`, `Module.End.isLocallyNilpotent_iff_iSup_ker_eq_top`,
  `Module.End.IsLocallyUnipotent`, `Module.End.isLocallyNilpotent_iff_isNilpotent`,
  `Module.End.IsLocallyNilpotent.add`, `Module.End.IsLocallyNilpotent.mul_left`,
  `Module.End.IsLocallyNilpotent.restrict`, `Module.End.IsLocallyNilpotent.mapQ`,
  `LinearEquiv.isLocallyNilpotent_conj_iff`, `Module.End.IsLocallyNilpotent.prodMap`,
  `DirectSum.isLocallyNilpotent_lmap_iff`, `Module.End.jointNilpotentSubmodule`:
  predicates, closure, functoriality, and finitely generated jointly invariant reduction.
- `LinearEquiv.subOfCommuteIsLocallyNilpotent`,
  `LinearEquiv.subOfCommuteIsLocallyNilpotent_symm_apply_eq_sum`,
  `LinearEquiv.addOfCommuteIsLocallyNilpotent`,
  `LinearEquiv.addOfCommuteIsLocallyNilpotent_symm_apply_eq_sum`: commuting invertible-minus- and
  invertible-plus-locally-nilpotent perturbations with finite Neumann series inverses.
- `Module.End.locallyNilpotentLog`, `Module.End.locallyNilpotentLog_apply_eq_sum`,
  `Module.End.locallyNilpotentLog_one_sub_apply_eq_sum`, `Module.End.locallyNilpotentExpEquiv`,
  `Module.End.locallyNilpotentExp_add`, `Module.End.locallyNilpotentLog_mul`,
  `Module.End.ker_pow_locallyNilpotentExp_sub_one`, `Module.End.ker_pow_locallyNilpotentLog`,
  `Module.End.range_locallyNilpotentExp_sub_one`, `Module.End.range_one_sub_locallyNilpotentExp`,
  `Module.End.range_locallyNilpotentLog`, `Polynomial.isLocallyNilpotent_derivative'`,
  `Polynomial.not_isNilpotent_derivative'`, `Polynomial.locallyNilpotentExp_derivative'_apply`:
  pointwise logarithm, bijection, commuting laws, kernel/range preservation, and $\mathbb{Q}[X]$
  derivative witness.
-/

public section

open Finset

/-! ### Locally nilpotent and locally unipotent predicates -/

namespace Module.End

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- An endomorphism $f \in \mathrm{End}_R(M)$ is *locally nilpotent* if every vector $x \in M$ is
annihilated by some finite power $f^n(x) = 0$. -/
@[expose]
def IsLocallyNilpotent (f : End R M) : Prop :=
  ∀ x : M, ∃ n : ℕ, (f ^ n) x = 0

/-- Definitional unfolding of `Module.End.IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_def (f : End R M) :
    f.IsLocallyNilpotent ↔ ∀ x : M, ∃ n : ℕ, (f ^ n) x = 0 := by rfl

/-- An endomorphism $f \in \mathrm{End}_R(M)$ is locally nilpotent if and only if the ascending
chain of kernels $\ker(f^n)$ exhausts $M$. -/
theorem isLocallyNilpotent_iff_iSup_ker_eq_top {f : End R M} :
    f.IsLocallyNilpotent ↔ ⨆ n : ℕ, LinearMap.ker (f ^ n) = ⊤ := by
  have hmono : Monotone fun n : ℕ ↦ LinearMap.ker (f ^ n) := by
    intro a b hab x hx
    exact Module.End.pow_map_zero_of_le hab hx
  simp only [isLocallyNilpotent_def, Submodule.eq_top_iff',
    Submodule.mem_iSup_of_directed _ hmono.directed_le, LinearMap.mem_ker]

/-- The zero endomorphism is locally nilpotent. -/
@[simp]
theorem isLocallyNilpotent_zero : (0 : End R M).IsLocallyNilpotent :=
  fun _ ↦ ⟨1, by simp⟩

/-- A globally nilpotent endomorphism is locally nilpotent. -/
theorem _root_.IsNilpotent.isLocallyNilpotent {f : End R M} (hf : IsNilpotent f) :
    f.IsLocallyNilpotent :=
  hf.exists_pow_apply_eq_zero

/-- If $f$ and $g$ commute and $f$ is locally nilpotent, then $f \circ g$ is locally nilpotent. -/
theorem IsLocallyNilpotent.mul_left {f g : End R M} (hf : f.IsLocallyNilpotent)
    (hfg : Commute f g) : (f * g).IsLocallyNilpotent := by
  intro x
  obtain ⟨n, hn⟩ := hf x
  refine ⟨n, ?_⟩
  rw [hfg.mul_pow, (hfg.pow_pow n n).eq, _root_.mul_apply_eq_comp, hn, map_zero]

/-- If $f$ and $g$ commute and $f$ is locally nilpotent, then $g \circ f$ is locally nilpotent. -/
theorem IsLocallyNilpotent.mul_right {f g : End R M} (hf : f.IsLocallyNilpotent)
    (hfg : Commute f g) : (g * f).IsLocallyNilpotent := by
  rw [← hfg.eq]
  exact hf.mul_left hfg

/-- The sum of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem IsLocallyNilpotent.add {f g : End R M} (hf : f.IsLocallyNilpotent)
    (hg : g.IsLocallyNilpotent) (hfg : Commute f g) : (f + g).IsLocallyNilpotent := by
  intro x
  obtain ⟨k, hk⟩ := hf x
  obtain ⟨l, hl⟩ := hg x
  refine ⟨k + l, ?_⟩
  rw [hfg.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [(Nat.cast_commute ((k + l).choose j) (f ^ j * g ^ (k + l - j))).symm.eq,
    _root_.mul_apply_eq_comp]
  have hterm : (f ^ j * g ^ (k + l - j)) x = 0 := by
    rcases le_or_gt k j with hkj | hkj
    · rw [(hfg.pow_pow j (k + l - j)).eq, _root_.mul_apply_eq_comp,
        Module.End.pow_map_zero_of_le hkj hk, map_zero]
    · have hlj : l ≤ k + l - j := by omega
      rw [_root_.mul_apply_eq_comp, Module.End.pow_map_zero_of_le hlj hl, map_zero]
  rw [hterm, map_zero]

/-- Every positive power of a locally nilpotent endomorphism is locally nilpotent. -/
theorem IsLocallyNilpotent.pow {f : End R M} (hf : f.IsLocallyNilpotent) {k : ℕ} (hk : k ≠ 0) :
    (f ^ k).IsLocallyNilpotent := by
  intro x
  obtain ⟨n, hn⟩ := hf x
  refine ⟨n, ?_⟩
  rw [← pow_mul]
  exact Module.End.pow_map_zero_of_le (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)) hn

/-- Local nilpotence passes to restrictions to invariant submodules. -/
theorem IsLocallyNilpotent.restrict {f : End R M} (hf : f.IsLocallyNilpotent)
    {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p) :
    IsLocallyNilpotent (f.restrict hp) := by
  intro x
  obtain ⟨n, hn⟩ := hf x.1
  refine ⟨n, Subtype.ext ?_⟩
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, hn, Submodule.coe_zero]

/-- Local nilpotence is preserved by binary products of endomorphisms. -/
theorem IsLocallyNilpotent.prodMap {f : End R M} {g : End R N}
    (hf : f.IsLocallyNilpotent) (hg : g.IsLocallyNilpotent) :
    IsLocallyNilpotent (f.prodMap g) := by
  rintro ⟨x, y⟩
  obtain ⟨k, hk⟩ := hf x
  obtain ⟨l, hl⟩ := hg y
  refine ⟨max k l, ?_⟩
  have hpow (n : ℕ) : (f.prodMap g ^ n) (x, y) = ((f ^ n) x, (g ^ n) y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih, LinearMap.prodMap_apply, pow_succ', pow_succ',
        _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
  rw [hpow, Module.End.pow_map_zero_of_le (le_max_left k l) hk,
    Module.End.pow_map_zero_of_le (le_max_right k l) hl]
  rfl

end Semiring

section AddCommGroup

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- An endomorphism $u \in \mathrm{End}_R(M)$ of an additive-group $R$-module is *locally
unipotent* if $u - 1$ is locally nilpotent. -/
@[expose]
def IsLocallyUnipotent (u : End R M) : Prop :=
  IsLocallyNilpotent (u - 1)

/-- Definitional unfolding of `Module.End.IsLocallyUnipotent`. -/
theorem isLocallyUnipotent_def (u : End R M) :
    u.IsLocallyUnipotent ↔ (u - 1).IsLocallyNilpotent := by rfl

/-- An endomorphism $u \in \mathrm{End}_R(M)$ is locally unipotent if and only if every vector is
annihilated by some power of $u - 1$. -/
@[grind =]
theorem isLocallyUnipotent_iff {u : End R M} :
    u.IsLocallyUnipotent ↔ ∀ x : M, ∃ n : ℕ, ((u - 1) ^ n) x = 0 := by rfl

/-- The identity endomorphism is locally unipotent. -/
@[simp]
theorem isLocallyUnipotent_one : (1 : End R M).IsLocallyUnipotent := by
  rw [isLocallyUnipotent_def, sub_self]
  exact isLocallyNilpotent_zero

/-- Negating a locally nilpotent endomorphism yields a locally nilpotent endomorphism. -/
theorem IsLocallyNilpotent.neg {f : End R M} (hf : f.IsLocallyNilpotent) :
    (-f).IsLocallyNilpotent := by
  intro x
  obtain ⟨n, hn⟩ := hf x
  exact ⟨n, (Module.End.neg_pow_apply_eq_zero_iff f n x).2 hn⟩

/-- An endomorphism $-f$ is locally nilpotent if and only if $f$ is locally nilpotent. -/
@[simp]
theorem isLocallyNilpotent_neg_iff {f : End R M} :
    (-f).IsLocallyNilpotent ↔ f.IsLocallyNilpotent :=
  ⟨fun h ↦ by simpa using h.neg, IsLocallyNilpotent.neg⟩

/-- The difference of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem IsLocallyNilpotent.sub {f g : End R M} (hf : f.IsLocallyNilpotent)
    (hg : g.IsLocallyNilpotent) (hfg : Commute f g) : (f - g).IsLocallyNilpotent := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg hfg.neg_right

/-- The product of two commuting locally unipotent endomorphisms is locally unipotent. -/
theorem IsLocallyUnipotent.mul {u v : End R M} (hu : u.IsLocallyUnipotent)
    (hv : v.IsLocallyUnipotent) (huv : Commute u v) : (u * v).IsLocallyUnipotent := by
  rw [isLocallyUnipotent_def] at hu hv ⊢
  have hcomm : Commute (u - 1) (v - 1) :=
    (huv.sub_left (Commute.one_left v)).sub_right (Commute.one_right (u - 1))
  have hdecomp : u * v - 1 = (u - 1) + (v - 1) + (u - 1) * (v - 1) := by
    calc
      u * v - 1 = u * (v - 1) + (u - 1) := by rw [mul_sub, mul_one, sub_add_sub_cancel]
      _ = ((u - 1) + 1) * (v - 1) + (u - 1) := by rw [sub_add_cancel]
      _ = (u - 1) * (v - 1) + (v - 1) + (u - 1) := by rw [add_mul, one_mul]
      _ = (u - 1) + (v - 1) + (u - 1) * (v - 1) := by abel
  rw [hdecomp]
  have hcomm2 : Commute ((u - 1) + (v - 1)) ((u - 1) * (v - 1)) :=
    ((Commute.refl (u - 1)).mul_right hcomm).add_left (hcomm.symm.mul_right (Commute.refl (v - 1)))
  exact (hu.add hv hcomm).add (hu.mul_left hcomm) hcomm2

end AddCommGroup

section Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Local nilpotence passes to the quotient endomorphism induced on $M / p$ by an $f$-invariant
submodule $p \le M$. -/
theorem IsLocallyNilpotent.mapQ {f : End R M} (hf : f.IsLocallyNilpotent)
    {p : Submodule R M} (hp : p ≤ p.comap f) :
    IsLocallyNilpotent (p.mapQ p f hp) := by
  intro q
  refine Submodule.Quotient.induction_on p q fun x ↦ ?_
  obtain ⟨n, hn⟩ := hf x
  refine ⟨n, ?_⟩
  rw [← Submodule.mapQ_pow p hp n, Submodule.mapQ_apply, hn, Submodule.Quotient.mk_zero]

end Quotient

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- On a finitely generated module over a commutative semiring, an endomorphism is locally
nilpotent if and only if it is globally nilpotent. -/
theorem isLocallyNilpotent_iff_isNilpotent [Module.Finite R M] {f : End R M} :
    f.IsLocallyNilpotent ↔ IsNilpotent f := by
  refine ⟨fun hf ↦ ?_, IsNilpotent.isLocallyNilpotent⟩
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let bound : M → ℕ := fun x ↦ (hf x).choose
  refine ⟨s.sup bound, ?_⟩
  have hle : (⊤ : Submodule R M) ≤ LinearMap.ker (f ^ s.sup bound) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    exact Module.End.pow_map_zero_of_le (Finset.le_sup (f := bound) hx) (hf x).choose_spec
  ext x
  exact hle Submodule.mem_top

/-- Given commuting endomorphisms $f, g \in \mathrm{End}_R(M)$, a vector $x \in M$, and bounds
$k, l \in \mathbb{N}$ with $f^k(x) = 0$ and $g^l(x) = 0$, the submodule
$W_{f,g}(x) = \mathrm{span}_R \{f^i(g^j(x)) \mid i < k,\; j < l\}$ is finitely generated, contains
$x$ when $1 \le k$ and $1 \le l$, is invariant under both $f$ and $g$, and satisfies
$(f|_{W_{f,g}(x)})^k = 0$ and $(g|_{W_{f,g}(x)})^l = 0$. -/
def jointNilpotentSubmodule (f g : End R M) (x : M) (k l : ℕ) : Submodule R M :=
  Submodule.span R {y : M | ∃ i < k, ∃ j < l, (f ^ i) ((g ^ j) x) = y}

/-- Definitional unfolding of `Module.End.jointNilpotentSubmodule`. -/
theorem jointNilpotentSubmodule_def (f g : End R M) (x : M) (k l : ℕ) :
    jointNilpotentSubmodule f g x k l =
      Submodule.span R {y : M | ∃ i < k, ∃ j < l, (f ^ i) ((g ^ j) x) = y} := by
  rfl

/-- The generating set of `jointNilpotentSubmodule f g x k l` is finite, so the submodule is
finitely generated over $R$. -/
theorem finite_jointNilpotentSubmodule (f g : End R M) (x : M) (k l : ℕ) :
    Module.Finite R (jointNilpotentSubmodule f g x k l) := by
  rw [jointNilpotentSubmodule_def]
  refine Module.Finite.span_of_finite R ?_
  have hsub : {y : M | ∃ i < k, ∃ j < l, (f ^ i) ((g ^ j) x) = y} ⊆
      Set.range (fun ij : Fin k × Fin l ↦ (f ^ (ij.1 : ℕ)) ((g ^ (ij.2 : ℕ)) x)) := by
    rintro y ⟨i, hi, j, hj, rfl⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  exact (Set.finite_range _).subset hsub

/-- When $1 \le k$ and $1 \le l$, the vector $x$ belongs to `jointNilpotentSubmodule f g x k l`. -/
theorem mem_jointNilpotentSubmodule_self {f g : End R M} {x : M} {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) : x ∈ jointNilpotentSubmodule f g x k l := by
  rw [jointNilpotentSubmodule_def]
  exact Submodule.subset_span ⟨0, by omega, 0, by omega, by simp⟩

/-- When $f$ and $g$ commute and $f^k(x) = 0$, the submodule `jointNilpotentSubmodule f g x k l`
is invariant under $f$. -/
theorem mapsTo_jointNilpotentSubmodule_left {f g : End R M} {x : M} {k : ℕ} (l : ℕ)
    (hfg : Commute f g) (hk : (f ^ k) x = 0) :
    ∀ y ∈ jointNilpotentSubmodule f g x k l, f y ∈ jointNilpotentSubmodule f g x k l := by
  intro y hy
  rw [jointNilpotentSubmodule_def] at hy ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
  rintro _ ⟨i, hi, j, hj, rfl⟩
  rw [← _root_.mul_apply_eq_comp, ← pow_succ']
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi' | hi'
  · exact Submodule.subset_span ⟨i + 1, hi', j, hj, rfl⟩
  · have hi'' : i + 1 = k := hi'
    rw [hi'', ← _root_.mul_apply_eq_comp, (hfg.pow_pow k j).eq, _root_.mul_apply_eq_comp, hk,
      map_zero]
    exact Submodule.zero_mem _

/-- When $f$ and $g$ commute and $g^l(x) = 0$, the submodule `jointNilpotentSubmodule f g x k l`
is invariant under $g$. -/
theorem mapsTo_jointNilpotentSubmodule_right {f g : End R M} {x : M} (k : ℕ) {l : ℕ}
    (hfg : Commute f g) (hl : (g ^ l) x = 0) :
    ∀ y ∈ jointNilpotentSubmodule f g x k l, g y ∈ jointNilpotentSubmodule f g x k l := by
  intro y hy
  rw [jointNilpotentSubmodule_def] at hy ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
  rintro _ ⟨i, hi, j, hj, rfl⟩
  have hcomm : g ((f ^ i) ((g ^ j) x)) = (f ^ i) ((g ^ (j + 1)) x) := by
    rw [← _root_.mul_apply_eq_comp g, (hfg.pow_left i).symm.eq, _root_.mul_apply_eq_comp]
    congr 1
    rw [← _root_.mul_apply_eq_comp, ← pow_succ']
  rw [hcomm]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj' | hj'
  · exact Submodule.subset_span ⟨i, hi, j + 1, hj', rfl⟩
  · have hj'' : j + 1 = l := hj'
    rw [hj'', hl, map_zero]
    exact Submodule.zero_mem _

/-- On `jointNilpotentSubmodule f g x k l`, the $k$-th power of the restriction of $f$ vanishes. -/
theorem pow_restrict_jointNilpotentSubmodule_left {f g : End R M} {x : M} {k : ℕ} (l : ℕ)
    (hfg : Commute f g) (hk : (f ^ k) x = 0) :
    f.restrict (mapsTo_jointNilpotentSubmodule_left l hfg hk) ^ k = 0 := by
  ext ⟨y, hy⟩
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, LinearMap.zero_apply,
    Submodule.coe_zero]
  change (f ^ k) y = 0
  rw [jointNilpotentSubmodule_def] at hy
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
  rintro _ ⟨i, _, j, _, rfl⟩
  rw [← _root_.mul_apply_eq_comp (f ^ k), ← pow_add, add_comm, pow_add, _root_.mul_apply_eq_comp]
  rw [← _root_.mul_apply_eq_comp (f ^ k), (hfg.pow_pow k j).eq, _root_.mul_apply_eq_comp, hk,
    map_zero, map_zero]

/-- On `jointNilpotentSubmodule f g x k l`, the $l$-th power of the restriction of $g$ vanishes. -/
theorem pow_restrict_jointNilpotentSubmodule_right {f g : End R M} {x : M} (k : ℕ) {l : ℕ}
    (hfg : Commute f g) (hl : (g ^ l) x = 0) :
    g.restrict (mapsTo_jointNilpotentSubmodule_right k hfg hl) ^ l = 0 := by
  ext ⟨y, hy⟩
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, LinearMap.zero_apply,
    Submodule.coe_zero]
  change (g ^ l) y = 0
  rw [jointNilpotentSubmodule_def] at hy
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
  rintro _ ⟨i, _, j, _, rfl⟩
  rw [← _root_.mul_apply_eq_comp (g ^ l), (hfg.pow_pow i l).symm.eq, _root_.mul_apply_eq_comp]
  rw [← _root_.mul_apply_eq_comp (g ^ l), ← pow_add, add_comm, pow_add, _root_.mul_apply_eq_comp,
    hl, map_zero, map_zero]

end CommSemiring

end Module.End

/-! ### Functoriality under linear equivalences and direct sums -/

namespace LinearEquiv

section Semiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Conjugating an endomorphism by a linear equivalence preserves and reflects local
nilpotence. -/
@[simp]
theorem isLocallyNilpotent_conj_iff (e : M ≃ₗ[R] N) {f : Module.End R M} :
    (e.conj f).IsLocallyNilpotent ↔ f.IsLocallyNilpotent := by
  have hpow (n : ℕ) (y : N) : ((e.conj f) ^ n) y = e ((f ^ n) (e.symm y)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih, conj_apply_apply, symm_apply_apply, pow_succ',
        _root_.mul_apply_eq_comp]
  constructor
  · intro hf x
    obtain ⟨n, hn⟩ := hf (e x)
    refine ⟨n, e.injective ?_⟩
    simpa [hpow, symm_apply_apply] using hn
  · intro hf y
    obtain ⟨n, hn⟩ := hf (e.symm y)
    exact ⟨n, by rw [hpow, hn, map_zero]⟩

end Semiring

end LinearEquiv

namespace DirectSum

variable {R ι : Type*} [Semiring R] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- An indexed direct sum $\bigoplus_{i \in \iota} f_i$ of endomorphisms is locally nilpotent if
and only if each component $f_i$ is locally nilpotent (with no uniform nilpotency bound across
$\iota$ required). -/
theorem isLocallyNilpotent_lmap_iff (f : ∀ i, Module.End R (M i)) :
    Module.End.IsLocallyNilpotent (DirectSum.lmap f) ↔ ∀ i, (f i).IsLocallyNilpotent := by
  classical
  have hpow (n : ℕ) (x : ⨁ i, M i) (i : ι) : ((DirectSum.lmap f) ^ n) x i = ((f i) ^ n) (x i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, DirectSum.lmap_apply, ih, pow_succ',
        _root_.mul_apply_eq_comp]
  constructor
  · intro hf i v
    obtain ⟨n, hn⟩ := hf (DirectSum.of M i v)
    refine ⟨n, ?_⟩
    have h := DFunLike.congr_fun hn i
    rw [hpow, DirectSum.of_eq_same, DirectSum.zero_apply] at h
    exact h
  · intro hf x
    let bound : ι → ℕ := fun i ↦ (hf i (x i)).choose
    refine ⟨x.support.sup bound, ?_⟩
    ext i
    rw [hpow, DFinsupp.zero_apply]
    by_cases hi : i ∈ x.support
    · exact Module.End.pow_map_zero_of_le (Finset.le_sup (f := bound) hi) (hf i (x i)).choose_spec
    · rw [DFinsupp.notMem_support_iff.1 hi, map_zero]

end DirectSum

/-! ### Commuting invertible-minus-locally-nilpotent perturbations -/

namespace LinearEquiv

section Perturbation

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

private lemma commute_symm_of_commute (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) :
    Commute (F.symm : Module.End R M) G := by
  ext x
  apply F.injective
  have h1 : F (G (F.symm x)) = G x := by
    have := LinearMap.congr_fun hFG.eq (F.symm x)
    simpa [_root_.mul_apply_eq_comp] using this
  have h2 : F (F.symm (G x)) = G x := F.apply_symm_apply (G x)
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
  change F (F.symm (G x)) = F (G (F.symm x))
  rw [h2, h1]

private lemma isLocallyNilpotent_mul_symm (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) :
    (G * (F.symm : Module.End R M)).IsLocallyNilpotent :=
  hG.mul_left (commute_symm_of_commute F hFG).symm

/-- Given an $R$-linear automorphism $F \in \mathrm{Aut}_R(M)$ and a commuting locally nilpotent
endomorphism $G \in \mathrm{End}_R(M)$, the perturbed operator $F - G$ is an $R$-linear
automorphism of $M$. -/
noncomputable def subOfCommuteIsLocallyNilpotent (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) : M ≃ₗ[R] M :=
  have hU : IsUnit (1 + -(G * (F.symm : Module.End R M))) :=
    Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _
      (isLocallyNilpotent_mul_symm F hFG hG).neg
  have hsub : ((F : Module.End R M) - G) =
      (1 + -(G * (F.symm : Module.End R M))) * (F : Module.End R M) := by
    ext x
    simp [sub_eq_add_neg]
  have hF : IsUnit (F : Module.End R M) :=
    (Module.End.isUnit_iff _).2 F.bijective
  LinearEquiv.ofBijective ((F : Module.End R M) - G) <|
    (Module.End.isUnit_iff _).1 (hsub ▸ hU.mul hF)

/-- Applying `LinearEquiv.subOfCommuteIsLocallyNilpotent F hFG hG` evaluates to $F(x) - G(x)$. -/
@[simp, grind =]
theorem subOfCommuteIsLocallyNilpotent_apply (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) (x : M) :
    F.subOfCommuteIsLocallyNilpotent hFG hG x = F x - G x := by
  rfl

/-- As a linear map, `LinearEquiv.subOfCommuteIsLocallyNilpotent F hFG hG` is $F - G$. -/
theorem subOfCommuteIsLocallyNilpotent_toLinearMap (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) :
    (F.subOfCommuteIsLocallyNilpotent hFG hG : Module.End R M) = (F : Module.End R M) - G := by
  rfl

/-- **Finite Neumann series for $(F - G)^{-1}$.** When $F \in \mathrm{Aut}_R(M)$ and a locally
nilpotent $G \in \mathrm{End}_R(M)$ commute, at any vector $x \in M$ with $G^n(x) = 0$ the inverse
of $F - G$ is given by the truncated Neumann series
$(F - G)^{-1}(x) = \sum_{k=0}^{n-1} G^k (F^{-(k+1)}(x))$. -/
theorem subOfCommuteIsLocallyNilpotent_symm_apply_eq_sum (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent)
    {x : M} {n : ℕ} (hn : (G ^ n) x = 0) :
    (F.subOfCommuteIsLocallyNilpotent hFG hG).symm x =
      ∑ k ∈ Finset.range n, (G ^ k) (((F.symm : Module.End R M) ^ (k + 1)) x) := by
  have hFsymmG : Commute (F.symm : Module.End R M) G := commute_symm_of_commute F hFG
  apply (F.subOfCommuteIsLocallyNilpotent hFG hG).injective
  rw [apply_symm_apply, subOfCommuteIsLocallyNilpotent_apply, map_sum, map_sum]
  have h1 : ∑ k ∈ Finset.range n, F ((G ^ k) (((F.symm : Module.End R M) ^ (k + 1)) x)) =
      ∑ k ∈ Finset.range n, (G ^ k) (((F.symm : Module.End R M) ^ k) x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (F : Module.End R M) ((G ^ k) (((F.symm : Module.End R M) ^ (k + 1)) x)) = _
    rw [← _root_.mul_apply_eq_comp, (hFG.pow_right k).eq, _root_.mul_apply_eq_comp]
    congr 1
    rw [pow_succ', _root_.mul_apply_eq_comp]
    exact F.apply_symm_apply _
  have h2 : ∑ k ∈ Finset.range n, G ((G ^ k) (((F.symm : Module.End R M) ^ (k + 1)) x)) =
      ∑ k ∈ Finset.range n, (G ^ (k + 1)) (((F.symm : Module.End R M) ^ (k + 1)) x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← _root_.mul_apply_eq_comp, ← pow_succ']
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have htele := Finset.sum_range_sub'
    (fun k ↦ (G ^ k) (((F.symm : Module.End R M) ^ k) x)) n
  rw [htele]
  simp only [pow_zero, _root_.one_apply_eq_self]
  have hzero : (G ^ n) (((F.symm : Module.End R M) ^ n) x) = 0 := by
    rw [← _root_.mul_apply_eq_comp, (hFsymmG.pow_pow n n).symm.eq, _root_.mul_apply_eq_comp, hn,
      map_zero]
  rw [hzero, sub_zero]

/-- Given an $R$-linear automorphism $F \in \mathrm{Aut}_R(M)$ and a commuting locally nilpotent
endomorphism $G \in \mathrm{End}_R(M)$, the perturbed operator $F + G$ is an $R$-linear
automorphism of $M$. -/
noncomputable def addOfCommuteIsLocallyNilpotent (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) : M ≃ₗ[R] M :=
  F.subOfCommuteIsLocallyNilpotent hFG.neg_right hG.neg

/-- Applying `LinearEquiv.addOfCommuteIsLocallyNilpotent F hFG hG` evaluates to $F(x) + G(x)$. -/
@[simp, grind =]
theorem addOfCommuteIsLocallyNilpotent_apply (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) (x : M) :
    F.addOfCommuteIsLocallyNilpotent hFG hG x = F x + G x := by
  simp [addOfCommuteIsLocallyNilpotent, sub_neg_eq_add]

/-- As a linear map, `LinearEquiv.addOfCommuteIsLocallyNilpotent F hFG hG` is $F + G$. -/
theorem addOfCommuteIsLocallyNilpotent_toLinearMap (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent) :
    (F.addOfCommuteIsLocallyNilpotent hFG hG : Module.End R M) = (F : Module.End R M) + G := by
  ext x
  simp

/-- **Finite alternating Neumann series for $(F + G)^{-1}$.** When $F \in \mathrm{Aut}_R(M)$ and a
locally nilpotent $G \in \mathrm{End}_R(M)$ commute, at any vector $x \in M$ with $G^n(x) = 0$ the
inverse of $F + G$ is given by the truncated series
$(F + G)^{-1}(x) = \sum_{k=0}^{n-1} (-G)^k (F^{-(k+1)}(x))$. -/
theorem addOfCommuteIsLocallyNilpotent_symm_apply_eq_sum (F : M ≃ₗ[R] M) {G : Module.End R M}
    (hFG : Commute (F : Module.End R M) G) (hG : G.IsLocallyNilpotent)
    {x : M} {n : ℕ} (hn : (G ^ n) x = 0) :
    (F.addOfCommuteIsLocallyNilpotent hFG hG).symm x =
      ∑ k ∈ Finset.range n, ((-G) ^ k) (((F.symm : Module.End R M) ^ (k + 1)) x) :=
  F.subOfCommuteIsLocallyNilpotent_symm_apply_eq_sum hFG.neg_right hG.neg
    ((Module.End.neg_pow_apply_eq_zero_iff G n x).2 hn)

end Perturbation

end LinearEquiv

/-! ### Pointwise logarithm and exponential–logarithm bijection -/

namespace Module.End

section RatModule

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Module ℚ M]

private theorem toRatLinearMap_apply (f : End R M) (x : M) :
    f.toAddMonoidHom.toRatLinearMap x = f x := by
  rw [AddMonoidHom.coe_toRatLinearMap, LinearMap.toAddMonoidHom_coe]

private theorem toRatLinearMap_pow_apply (f : End R M) (n : ℕ) (x : M) :
    (f.toAddMonoidHom.toRatLinearMap ^ n) x = (f ^ n) x := by
  rw [_root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate, AddMonoidHom.coe_toRatLinearMap,
    LinearMap.toAddMonoidHom_coe]

private theorem toRatLinearMap_sub_one (u : End R M) :
    (u - 1).toAddMonoidHom.toRatLinearMap = u.toAddMonoidHom.toRatLinearMap - 1 := by
  ext x
  simp [toRatLinearMap_apply]

private theorem commute_toRatLinearMap {f g : End R M} (hfg : Commute f g) :
    Commute f.toAddMonoidHom.toRatLinearMap g.toAddMonoidHom.toRatLinearMap := by
  ext x
  have h := LinearMap.congr_fun hfg.eq x
  simpa [_root_.mul_apply_eq_comp, toRatLinearMap_apply] using h

private noncomputable def logFun (u : End R M) (hu : u.IsLocallyUnipotent) (x : M) : M :=
  ∑ i ∈ Finset.range (hu x).choose, ((-1 : ℚ) ^ (i + 1) / i) • ((u - 1) ^ i) x

private theorem logFun_eq_sum (u : End R M) (hu : u.IsLocallyUnipotent)
    {x : M} {k : ℕ} (hk : ((u - 1) ^ k) x = 0) :
    logFun u hu x = ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ (i + 1) / i) • ((u - 1) ^ i) x := by
  rw [logFun, ← Module.End.sum_range_smul_pow_apply_eq_of_le (u - 1) _ (hu x).choose_spec
      (le_max_left _ k),
    Module.End.sum_range_smul_pow_apply_eq_of_le (u - 1) _ hk (le_max_right _ k)]

/-- **Pointwise logarithm of a locally unipotent endomorphism.** Given a locally unipotent
$u \in \mathrm{End}_R(M)$ on a module $M$ equipped with a $\mathbb{Q}$-vector space structure,
`locallyNilpotentLog u hu` is the $R$-linear endomorphism sending each vector $x \in M$ killed by
$(u - 1)^k$ to $\sum_{i=0}^{k-1} \frac{(-1)^{i+1}}{i} (u - 1)^i(x)$. -/
noncomputable def locallyNilpotentLog (u : End R M) (hu : u.IsLocallyUnipotent) : End R M where
  toFun := logFun u hu
  map_add' x y := by
    obtain ⟨k, hx⟩ := hu x
    obtain ⟨l, hy⟩ := hu y
    have hx' := Module.End.pow_map_zero_of_le (le_max_left k l) hx
    have hy' := Module.End.pow_map_zero_of_le (le_max_right k l) hy
    have hxy : ((u - 1) ^ max k l) (x + y) = 0 := by rw [map_add, hx', hy', add_zero]
    rw [logFun_eq_sum u hu hx', logFun_eq_sum u hu hy', logFun_eq_sum u hu hxy,
      ← Finset.sum_add_distrib]
    simp only [map_add, smul_add]
  map_smul' c x := by
    obtain ⟨k, hx⟩ := hu x
    have hcx : ((u - 1) ^ k) (c • x) = 0 := by rw [map_smul, hx, smul_zero]
    rw [logFun_eq_sum u hu hx, logFun_eq_sum u hu hcx, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_comm]

/-- **Truncated logarithm series.** At a vector $x$ annihilated by $(u - 1)^k$, the pointwise
logarithm of $u$ equals the truncated Mercator series of length $k$. -/
theorem locallyNilpotentLog_apply_eq_sum (u : End R M) (hu : u.IsLocallyUnipotent)
    {x : M} {k : ℕ} (hk : ((u - 1) ^ k) x = 0) :
    locallyNilpotentLog u hu x =
      ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ (i + 1) / i) • ((u - 1) ^ i) x :=
  logFun_eq_sum u hu hk

/-- **Truncated logarithm series for $1 - \delta$.** For a locally nilpotent endomorphism $\delta$
with $\delta^k(x) = 0$,
$\log_{\mathrm{loc}}(1 - \delta)(x) = -\sum_{i=1}^{k-1} i^{-1} \delta^i(x)$. -/
theorem locallyNilpotentLog_one_sub_apply_eq_sum {δ : End R M} (hδ : δ.IsLocallyNilpotent)
    {x : M} {k : ℕ} (hk : (δ ^ k) x = 0) :
    locallyNilpotentLog (1 - δ) (by simpa [IsLocallyUnipotent, sub_sub_cancel_left] using hδ.neg)
        x =
      -∑ i ∈ Finset.Ico 1 k, (i : ℚ)⁻¹ • (δ ^ i) x := by
  have hk' : (((1 - δ) - 1) ^ k) x = 0 := by
    rw [sub_sub_cancel_left]
    exact (Module.End.neg_pow_apply_eq_zero_iff δ k x).2 hk
  rw [locallyNilpotentLog_apply_eq_sum (1 - δ) _ hk']
  rcases k with _ | k
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
    simp only [Nat.cast_zero, div_zero, zero_smul, add_zero, sub_sub_cancel_left,
      Nat.add_sub_cancel]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : ((-δ) ^ (i + 1)) x = ((-1 : ℚ) ^ (i + 1)) • (δ ^ (i + 1)) x := by
      rw [neg_pow, _root_.mul_apply_eq_comp]
      rcases Nat.even_or_odd (i + 1) with he | ho
      · rw [he.neg_one_pow, he.neg_one_pow, _root_.one_apply_eq_self, one_smul]
      · rw [ho.neg_one_pow, ho.neg_one_pow, LinearMap.neg_apply, _root_.one_apply_eq_self,
          neg_one_smul]
    rw [hpow, smul_smul, ← neg_smul, Nat.add_comm 1 i]
    congr 1
    rw [div_eq_mul_inv, mul_right_comm, pow_succ (-1 : ℚ) (i + 1), mul_right_comm _ (-1 : ℚ),
      ← mul_pow]
    have hsq : ((-1 : ℚ) * (-1 : ℚ)) ^ (i + 1) = 1 := by norm_num
    rw [hsq, one_mul]
    ring

/-- On a $u$-stable $\mathbb{Q}$-subspace $V \le M$ where $(u|_V - 1)^n = 0$, the pointwise
logarithm of $u$ agrees with the uniform finite logarithm `IsNilpotent.log` of the restriction of
$u$ to $V$. -/
theorem locallyNilpotentLog_apply_eq_log_restrict (u : End R M) (hu : u.IsLocallyUnipotent)
    {V : Submodule ℚ M} (hV : ∀ v ∈ V, u.toAddMonoidHom.toRatLinearMap v ∈ V) {n : ℕ}
    (hn : (u.toAddMonoidHom.toRatLinearMap.restrict hV - 1) ^ n = 0) (v : V) :
    locallyNilpotentLog u hu v =
      (IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) v : M) := by
  have hsub : ∀ w ∈ V, (u - 1).toAddMonoidHom.toRatLinearMap w ∈ V := fun w hw ↦ by
    rw [toRatLinearMap_sub_one, LinearMap.sub_apply, _root_.one_apply_eq_self]
    exact V.sub_mem (hV w hw) hw
  have hrest : (u - 1).toAddMonoidHom.toRatLinearMap.restrict hsub =
      u.toAddMonoidHom.toRatLinearMap.restrict hV - 1 := by
    ext w
    simp [toRatLinearMap_apply]
  have hpow (i : ℕ) :
      (((u.toAddMonoidHom.toRatLinearMap.restrict hV - 1) ^ i) v : M) = ((u - 1) ^ i) v := by
    rw [← hrest, Module.End.pow_restrict, LinearMap.coe_restrict_apply, toRatLinearMap_pow_apply]
  have hv : ((u - 1) ^ n) v = 0 := by
    rw [← hpow, hn, LinearMap.zero_apply, Submodule.coe_zero]
  rw [locallyNilpotentLog_apply_eq_sum u hu hv, IsNilpotent.log_eq_sum hn, LinearMap.sum_apply,
    Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.smul_apply, Submodule.coe_smul, hpow]

private lemma mapsTo_ker_pow_rat (f : End R M) (k : ℕ) :
    ∀ v ∈ LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ k),
      f.toAddMonoidHom.toRatLinearMap v ∈ LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ k) :=
  fun _ hv ↦ by
    rw [LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ',
      _root_.mul_apply_eq_comp, LinearMap.mem_ker.1 hv, map_zero]

private lemma pow_restrict_ker_pow_rat (f : End R M) (k : ℕ) :
    f.toAddMonoidHom.toRatLinearMap.restrict (mapsTo_ker_pow_rat f k) ^ k = 0 := by
  ext v
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, LinearMap.zero_apply,
    Submodule.coe_zero]
  exact v.2

private lemma mapsTo_ker_pow_sub_one_rat (u : End R M) (k : ℕ) :
    ∀ v ∈ LinearMap.ker ((u - 1).toAddMonoidHom.toRatLinearMap ^ k),
      u.toAddMonoidHom.toRatLinearMap v ∈
        LinearMap.ker ((u - 1).toAddMonoidHom.toRatLinearMap ^ k) :=
  fun v hv ↦ by
    have h := (LinearMap.ker ((u - 1).toAddMonoidHom.toRatLinearMap ^ k)).add_mem
      (mapsTo_ker_pow_rat (u - 1) k v hv) hv
    simpa [toRatLinearMap_sub_one] using h

private lemma pow_restrict_ker_pow_sub_one_rat (u : End R M) (k : ℕ) :
    (u.toAddMonoidHom.toRatLinearMap.restrict (mapsTo_ker_pow_sub_one_rat u k) - 1) ^ k = 0 := by
  have hrest : (u - 1).toAddMonoidHom.toRatLinearMap.restrict (mapsTo_ker_pow_rat (u - 1) k) =
      u.toAddMonoidHom.toRatLinearMap.restrict (mapsTo_ker_pow_sub_one_rat u k) - 1 := by
    ext w
    simp [toRatLinearMap_apply]
  rw [← hrest]
  exact pow_restrict_ker_pow_rat (u - 1) k

/-- The pointwise logarithm preserves pointwise nilpotency bounds: if $(u - 1)^k(x) = 0$, then
$(\log_{\mathrm{loc}}(u))^k(x) = 0$. -/
theorem pow_locallyNilpotentLog_apply_eq_zero (u : End R M) (hu : u.IsLocallyUnipotent)
    {x : M} {k : ℕ} (hk : ((u - 1) ^ k) x = 0) :
    (locallyNilpotentLog u hu ^ k) x = 0 := by
  set V := LinearMap.ker ((u - 1).toAddMonoidHom.toRatLinearMap ^ k)
  have hV := mapsTo_ker_pow_sub_one_rat u k
  have hnil := pow_restrict_ker_pow_sub_one_rat u k
  have hpow (i : ℕ) : ∀ v : V,
      (locallyNilpotentLog u hu ^ i) v =
        ((IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) ^ i) v : M) := by
    induction i with
    | zero => intro v; simp
    | succ i ih =>
      intro v
      rw [pow_succ, _root_.mul_apply_eq_comp, pow_succ, _root_.mul_apply_eq_comp,
        locallyNilpotentLog_apply_eq_log_restrict u hu hV hnil v, ih]
  have hx : x ∈ V := by rwa [LinearMap.mem_ker, toRatLinearMap_pow_apply]
  rw [show x = (⟨x, hx⟩ : V) from rfl, hpow k ⟨x, hx⟩, IsNilpotent.pow_log_eq_zero hnil,
    LinearMap.zero_apply, Submodule.coe_zero]

/-- The pointwise logarithm of a locally unipotent endomorphism is locally nilpotent. -/
theorem isLocallyNilpotent_locallyNilpotentLog (u : End R M) (hu : u.IsLocallyUnipotent) :
    (locallyNilpotentLog u hu).IsLocallyNilpotent := fun x ↦ by
  obtain ⟨k, hk⟩ := hu x
  exact ⟨k, pow_locallyNilpotentLog_apply_eq_zero u hu hk⟩

/-- When $u - 1$ is globally nilpotent, the pointwise logarithm agrees with the uniform finite
logarithm `IsNilpotent.log u`. -/
theorem locallyNilpotentLog_eq_log (u : End R M) (hnil : IsNilpotent (u - 1)) :
    locallyNilpotentLog u hnil.isLocallyNilpotent = IsNilpotent.log u := by
  have ⟨k, hk⟩ := hnil
  ext x
  rw [locallyNilpotentLog_apply_eq_sum u hnil.isLocallyNilpotent (by rw [hk, LinearMap.zero_apply]),
    IsNilpotent.log_eq_sum hk, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- **Naturality of the pointwise logarithm.** Any additive map $g$ intertwining locally unipotent
endomorphisms $u$ and $u'$ (possibly over different base semirings) intertwines their pointwise
logarithms. -/
theorem map_locallyNilpotentLog {S N F : Type*} [Semiring S] [AddCommGroup N] [Module S N]
    [Module ℚ N] [FunLike F M N] [AddMonoidHomClass F M N] {u : End R M}
    (hu : u.IsLocallyUnipotent) {u' : End S N} (hu' : u'.IsLocallyUnipotent)
    (g : F) (hg : Function.Semiconj g u u') (x : M) :
    g (locallyNilpotentLog u hu x) = locallyNilpotentLog u' hu' (g x) := by
  have hgsub : Function.Semiconj g (u - 1 : End R M) (u' - 1 : End S N) := fun y ↦ by
    simp only [LinearMap.sub_apply, _root_.one_apply_eq_self, map_sub, hg y]
  have hpow (i : ℕ) : ((u' - 1) ^ i) (g x) = g (((u - 1) ^ i) x) := by
    rw [_root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate]
    exact (hgsub.iterate_right i x).symm
  obtain ⟨k, hk⟩ := hu x
  rw [locallyNilpotentLog_apply_eq_sum u hu hk,
    locallyNilpotentLog_apply_eq_sum u' hu' (k := k) (by rw [hpow, hk, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hpow, map_rat_smul]

/-- The pointwise exponential preserves pointwise nilpotency bounds: if $f^k(x) = 0$, then
$(\exp_{\mathrm{loc}}(f) - 1)^k(x) = 0$. -/
theorem pow_locallyNilpotentExp_sub_one_apply_eq_zero (f : End R M) (hf : f.IsLocallyNilpotent)
    {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    (((locallyNilpotentExp f hf : End R M) - 1) ^ k) x = 0 := by
  set V := LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ k)
  have hV := mapsTo_ker_pow_rat f k
  have hnil := pow_restrict_ker_pow_rat f k
  have hsub (v : V) :
      ((locallyNilpotentExp f hf : End R M) - 1) v =
        ((IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) - 1) v : M) := by
    rw [LinearMap.sub_apply, _root_.one_apply_eq_self, LinearEquiv.coe_coe,
      locallyNilpotentExp_apply_eq_exp_restrict f hf hV hnil v]
    rfl
  have hpow (i : ℕ) : ∀ v : V,
      (((locallyNilpotentExp f hf : End R M) - 1) ^ i) v =
        (((IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) - 1) ^ i) v : M) := by
    induction i with
    | zero => intro v; simp
    | succ i ih =>
      intro v
      rw [pow_succ, _root_.mul_apply_eq_comp, pow_succ, _root_.mul_apply_eq_comp, hsub v, ih]
  have hx : x ∈ V := by rwa [LinearMap.mem_ker, toRatLinearMap_pow_apply]
  rw [show x = (⟨x, hx⟩ : V) from rfl, hpow k ⟨x, hx⟩, IsNilpotent.pow_exp_sub_one_eq_zero hnil,
    LinearMap.zero_apply, Submodule.coe_zero]

/-- The pointwise exponential of a locally nilpotent endomorphism is locally unipotent. -/
theorem isLocallyUnipotent_locallyNilpotentExp (f : End R M) (hf : f.IsLocallyNilpotent) :
    IsLocallyUnipotent (locallyNilpotentExp f hf : End R M) := fun x ↦ by
  obtain ⟨k, hk⟩ := hf x
  exact ⟨k, pow_locallyNilpotentExp_sub_one_apply_eq_zero f hf hk⟩

/-- The pointwise logarithm undoes the pointwise exponential of a locally nilpotent endomorphism. -/
@[simp]
theorem locallyNilpotentLog_locallyNilpotentExp (f : End R M) (hf : f.IsLocallyNilpotent) :
    locallyNilpotentLog (locallyNilpotentExp f hf : End R M)
      (isLocallyUnipotent_locallyNilpotentExp f hf) = f := by
  ext x
  obtain ⟨k, hk⟩ := hf x
  set V := LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ k)
  have hV := mapsTo_ker_pow_rat f k
  have hnil := pow_restrict_ker_pow_rat f k
  have hVexp : ∀ v ∈ V, (locallyNilpotentExp f hf : End R M).toAddMonoidHom.toRatLinearMap v ∈ V :=
    fun v hv ↦ by
      rw [toRatLinearMap_apply, LinearEquiv.coe_coe,
        locallyNilpotentExp_apply_eq_exp_restrict f hf hV hnil ⟨v, hv⟩]
      exact (IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) ⟨v, hv⟩).2
  have hrest : (locallyNilpotentExp f hf : End R M).toAddMonoidHom.toRatLinearMap.restrict hVexp =
      IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) := by
    ext v
    rw [LinearMap.coe_restrict_apply, toRatLinearMap_apply, LinearEquiv.coe_coe,
      locallyNilpotentExp_apply_eq_exp_restrict f hf hV hnil v]
  have hnilExp :
      ((locallyNilpotentExp f hf : End R M).toAddMonoidHom.toRatLinearMap.restrict hVexp - 1) ^ k =
        0 := hrest.symm ▸ IsNilpotent.pow_exp_sub_one_eq_zero hnil
  have hx : x ∈ V := by rwa [LinearMap.mem_ker, toRatLinearMap_pow_apply]
  rw [show x = (⟨x, hx⟩ : V) from rfl,
    locallyNilpotentLog_apply_eq_log_restrict (locallyNilpotentExp f hf : End R M)
      (isLocallyUnipotent_locallyNilpotentExp f hf) hVexp hnilExp ⟨x, hx⟩, hrest]
  let : Algebra ℚ (End ℚ V) :=
    Algebra.ofModule smul_mul_assoc fun r a b ↦ (smul_comm r a b).symm
  rw [IsNilpotent.log_exp ⟨k, hnil⟩, LinearMap.coe_restrict_apply, toRatLinearMap_apply]

/-- The pointwise exponential undoes the pointwise logarithm of a locally unipotent endomorphism. -/
@[simp]
theorem locallyNilpotentExp_locallyNilpotentLog (u : End R M) (hu : u.IsLocallyUnipotent) :
    (locallyNilpotentExp (locallyNilpotentLog u hu)
      (isLocallyNilpotent_locallyNilpotentLog u hu) : End R M) = u := by
  ext x
  obtain ⟨k, hk⟩ := hu x
  set V := LinearMap.ker ((u - 1).toAddMonoidHom.toRatLinearMap ^ k)
  have hV := mapsTo_ker_pow_sub_one_rat u k
  have hnil := pow_restrict_ker_pow_sub_one_rat u k
  have hVlog : ∀ v ∈ V, (locallyNilpotentLog u hu).toAddMonoidHom.toRatLinearMap v ∈ V :=
    fun v hv ↦ by
      rw [toRatLinearMap_apply, locallyNilpotentLog_apply_eq_log_restrict u hu hV hnil ⟨v, hv⟩]
      exact (IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) ⟨v, hv⟩).2
  have hrest : (locallyNilpotentLog u hu).toAddMonoidHom.toRatLinearMap.restrict hVlog =
      IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) := by
    ext v
    rw [LinearMap.coe_restrict_apply, toRatLinearMap_apply,
      locallyNilpotentLog_apply_eq_log_restrict u hu hV hnil v]
  have hnilLog :
      (locallyNilpotentLog u hu).toAddMonoidHom.toRatLinearMap.restrict hVlog ^ k = 0 :=
    hrest.symm ▸ IsNilpotent.pow_log_eq_zero hnil
  have hx : x ∈ V := by rwa [LinearMap.mem_ker, toRatLinearMap_pow_apply]
  have hlogNil : ∀ y, ∃ n, (locallyNilpotentLog u hu ^ n) y = 0 :=
    isLocallyNilpotent_locallyNilpotentLog u hu
  rw [show x = (⟨x, hx⟩ : V) from rfl, LinearEquiv.coe_coe,
    locallyNilpotentExp_apply_eq_exp_restrict (locallyNilpotentLog u hu) hlogNil hVlog hnilLog
      ⟨x, hx⟩, hrest]
  let : Algebra ℚ (End ℚ V) :=
    Algebra.ofModule smul_mul_assoc fun r a b ↦ (smul_comm r a b).symm
  rw [IsNilpotent.exp_log ⟨k, hnil⟩, LinearMap.coe_restrict_apply, toRatLinearMap_apply]

/-- The mutually inverse bijection between locally nilpotent and locally unipotent endomorphisms of
$M$ given by $\exp_{\mathrm{loc}}$ and $\log_{\mathrm{loc}}$. -/
noncomputable def locallyNilpotentExpEquiv :
    {f : End R M // f.IsLocallyNilpotent} ≃ {u : End R M // u.IsLocallyUnipotent} where
  toFun f := ⟨(locallyNilpotentExp f.1 f.2 : End R M),
    isLocallyUnipotent_locallyNilpotentExp f.1 f.2⟩
  invFun u := ⟨locallyNilpotentLog u.1 u.2, isLocallyNilpotent_locallyNilpotentLog u.1 u.2⟩
  left_inv f := Subtype.ext (locallyNilpotentLog_locallyNilpotentExp f.1 f.2)
  right_inv u := Subtype.ext (locallyNilpotentExp_locallyNilpotentLog u.1 u.2)

/-- Applying `locallyNilpotentExpEquiv` yields `locallyNilpotentExp`. -/
@[simp]
theorem locallyNilpotentExpEquiv_apply (f : {f : End R M // f.IsLocallyNilpotent}) :
    (locallyNilpotentExpEquiv f : End R M) = (locallyNilpotentExp f.1 f.2 : End R M) := by
  rfl

/-- Applying the inverse of `locallyNilpotentExpEquiv` yields `locallyNilpotentLog`. -/
@[simp]
theorem locallyNilpotentExpEquiv_symm_apply (u : {u : End R M // u.IsLocallyUnipotent}) :
    (locallyNilpotentExpEquiv.symm u : End R M) = locallyNilpotentLog u.1 u.2 := by
  rfl

/-- **Commuting exponential addition law.** For commuting locally nilpotent endomorphisms
$f, g \in \mathrm{End}_R(M)$,
$\exp_{\mathrm{loc}}(f + g) = \exp_{\mathrm{loc}}(f) \circ \exp_{\mathrm{loc}}(g)$. -/
theorem locallyNilpotentExp_add {f g : End R M} (hf : f.IsLocallyNilpotent)
    (hg : g.IsLocallyNilpotent) (hfg : Commute f g) :
    locallyNilpotentExp (f + g) (hf.add hg hfg) =
      (locallyNilpotentExp f hf).trans (locallyNilpotentExp g hg) := by
  ext x
  obtain ⟨k, hk⟩ := hf x
  obtain ⟨l, hl⟩ := hg x
  have hk' : (f.toAddMonoidHom.toRatLinearMap ^ (k + 1)) x = 0 := by
    rw [toRatLinearMap_pow_apply]
    exact Module.End.pow_map_zero_of_le (Nat.le_succ k) hk
  have hl' : (g.toAddMonoidHom.toRatLinearMap ^ (l + 1)) x = 0 := by
    rw [toRatLinearMap_pow_apply]
    exact Module.End.pow_map_zero_of_le (Nat.le_succ l) hl
  have hcomm : Commute f.toAddMonoidHom.toRatLinearMap g.toAddMonoidHom.toRatLinearMap :=
    commute_toRatLinearMap hfg
  set W := jointNilpotentSubmodule f.toAddMonoidHom.toRatLinearMap g.toAddMonoidHom.toRatLinearMap
    x (k + 1) (l + 1)
  have hWf := mapsTo_jointNilpotentSubmodule_left (l + 1) hcomm hk'
  have hWg := mapsTo_jointNilpotentSubmodule_right (k + 1) hcomm hl'
  have hWfg : ∀ v ∈ W, (f + g).toAddMonoidHom.toRatLinearMap v ∈ W := fun v hv ↦ by
    have hadd : (f + g).toAddMonoidHom.toRatLinearMap v =
        f.toAddMonoidHom.toRatLinearMap v + g.toAddMonoidHom.toRatLinearMap v := by
      simp [toRatLinearMap_apply]
    rw [hadd]
    exact W.add_mem (hWf v hv) (hWg v hv)
  let fW := f.toAddMonoidHom.toRatLinearMap.restrict hWf
  let gW := g.toAddMonoidHom.toRatLinearMap.restrict hWg
  have hfW : fW ^ (k + 1) = 0 := pow_restrict_jointNilpotentSubmodule_left (l + 1) hcomm hk'
  have hgW : gW ^ (l + 1) = 0 := pow_restrict_jointNilpotentSubmodule_right (k + 1) hcomm hl'
  have hcommW : Commute fW gW := by
    ext v
    have h := LinearMap.congr_fun hcomm.eq v.1
    simpa [fW, gW, _root_.mul_apply_eq_comp] using h
  have hfgW : (f + g).toAddMonoidHom.toRatLinearMap.restrict hWfg = fW + gW := by
    ext v
    simp [fW, gW, toRatLinearMap_apply]
  obtain ⟨m, hm⟩ := hcommW.isNilpotent_add ⟨k + 1, hfW⟩ ⟨l + 1, hgW⟩
  have hnilfg : (f + g).toAddMonoidHom.toRatLinearMap.restrict hWfg ^ m = 0 := by
    rwa [hfgW]
  have hxW : x ∈ W := mem_jointNilpotentSubmodule_self (Nat.succ_pos k) (Nat.succ_pos l)
  have hfgNil : ∀ y, ∃ n, ((f + g) ^ n) y = 0 := hf.add hg hfg
  change locallyNilpotentExp (f + g) hfgNil x =
    locallyNilpotentExp g hg (locallyNilpotentExp f hf x)
  rw [show x = (⟨x, hxW⟩ : W) from rfl,
    locallyNilpotentExp_apply_eq_exp_restrict (f + g) hfgNil hWfg hnilfg ⟨x, hxW⟩,
    locallyNilpotentExp_apply_eq_exp_restrict f hf hWf hfW ⟨x, hxW⟩,
    locallyNilpotentExp_apply_eq_exp_restrict g hg hWg hgW
      (IsNilpotent.exp fW ⟨x, hxW⟩),
    hfgW, add_comm fW gW, IsNilpotent.exp_add_of_commute hcommW.symm ⟨l + 1, hgW⟩ ⟨k + 1, hfW⟩]
  rfl

/-- Pointwise exponentials of commuting locally nilpotent endomorphisms commute. -/
theorem commute_locallyNilpotentExp {f g : End R M} (hf : f.IsLocallyNilpotent)
    (hg : g.IsLocallyNilpotent) (hfg : Commute f g) :
    Commute (locallyNilpotentExp f hf : End R M) (locallyNilpotentExp g hg : End R M) := by
  ext x
  have h1 := LinearEquiv.congr_fun (locallyNilpotentExp_add hf hg hfg) x
  have h2 := LinearEquiv.congr_fun (locallyNilpotentExp_add hg hf hfg.symm) x
  have hfgNil : ∀ y, ∃ n, ((f + g) ^ n) y = 0 := hf.add hg hfg
  have hgfNil : ∀ y, ∃ n, ((g + f) ^ n) y = 0 := hg.add hf hfg.symm
  have hadd : locallyNilpotentExp (f + g) hfgNil x = locallyNilpotentExp (g + f) hgfNil x := by
    obtain ⟨n, hn⟩ := hfgNil x
    rw [locallyNilpotentExp_apply_eq_sum (f + g) hfgNil hn,
      locallyNilpotentExp_apply_eq_sum (g + f) hgfNil (k := n) (by rwa [add_comm])]
    simp only [add_comm f g]
  simpa [_root_.mul_apply_eq_comp, LinearEquiv.trans_apply] using h2.symm.trans (hadd.symm.trans h1)

/-- Pointwise logarithms of commuting locally unipotent endomorphisms commute. -/
theorem commute_locallyNilpotentLog {u v : End R M} (hu : u.IsLocallyUnipotent)
    (hv : v.IsLocallyUnipotent) (huv : Commute u v) :
    Commute (locallyNilpotentLog u hu) (locallyNilpotentLog v hv) := by
  ext x
  obtain ⟨k, hk⟩ := hu x
  obtain ⟨l, hl⟩ := hv x
  have hk' : ((u - 1).toAddMonoidHom.toRatLinearMap ^ (k + 1)) x = 0 := by
    rw [toRatLinearMap_pow_apply]
    exact Module.End.pow_map_zero_of_le (Nat.le_succ k) hk
  have hl' : ((v - 1).toAddMonoidHom.toRatLinearMap ^ (l + 1)) x = 0 := by
    rw [toRatLinearMap_pow_apply]
    exact Module.End.pow_map_zero_of_le (Nat.le_succ l) hl
  have hcommSub : Commute (u - 1) (v - 1) :=
    (huv.sub_left (Commute.one_left v)).sub_right (Commute.one_right (u - 1))
  have hcomm :
      Commute (u - 1).toAddMonoidHom.toRatLinearMap (v - 1).toAddMonoidHom.toRatLinearMap :=
    commute_toRatLinearMap hcommSub
  set W := jointNilpotentSubmodule (u - 1).toAddMonoidHom.toRatLinearMap
    (v - 1).toAddMonoidHom.toRatLinearMap x (k + 1) (l + 1)
  have hWuSub := mapsTo_jointNilpotentSubmodule_left (l + 1) hcomm hk'
  have hWvSub := mapsTo_jointNilpotentSubmodule_right (k + 1) hcomm hl'
  have hWu : ∀ w ∈ W, u.toAddMonoidHom.toRatLinearMap w ∈ W := fun w hw ↦ by
    have h := W.add_mem (hWuSub w hw) hw
    simpa [toRatLinearMap_sub_one] using h
  have hWv : ∀ w ∈ W, v.toAddMonoidHom.toRatLinearMap w ∈ W := fun w hw ↦ by
    have h := W.add_mem (hWvSub w hw) hw
    simpa [toRatLinearMap_sub_one] using h
  let uW := u.toAddMonoidHom.toRatLinearMap.restrict hWu
  let vW := v.toAddMonoidHom.toRatLinearMap.restrict hWv
  have huW : (uW - 1) ^ (k + 1) = 0 := by
    have hrest : (u - 1).toAddMonoidHom.toRatLinearMap.restrict hWuSub = uW - 1 := by
      ext w
      simp [uW, toRatLinearMap_apply]
    rw [← hrest]
    exact pow_restrict_jointNilpotentSubmodule_left (l + 1) hcomm hk'
  have hvW : (vW - 1) ^ (l + 1) = 0 := by
    have hrest : (v - 1).toAddMonoidHom.toRatLinearMap.restrict hWvSub = vW - 1 := by
      ext w
      simp [vW, toRatLinearMap_apply]
    rw [← hrest]
    exact pow_restrict_jointNilpotentSubmodule_right (k + 1) hcomm hl'
  have hcommW : Commute uW vW := by
    ext w
    have h := LinearMap.congr_fun huv.eq w.1
    simpa [uW, vW, _root_.mul_apply_eq_comp, toRatLinearMap_apply] using h
  have hxW : x ∈ W := mem_jointNilpotentSubmodule_self (Nat.succ_pos k) (Nat.succ_pos l)
  let : Algebra ℚ (End ℚ W) :=
    Algebra.ofModule smul_mul_assoc fun r a b ↦ (smul_comm r a b).symm
  have hlogComm := LinearMap.congr_fun hcommW.nilpotentLog.eq ⟨x, hxW⟩
  simp only [_root_.mul_apply_eq_comp]
  rw [show x = (⟨x, hxW⟩ : W) from rfl,
    locallyNilpotentLog_apply_eq_log_restrict v hv hWv hvW ⟨x, hxW⟩,
    locallyNilpotentLog_apply_eq_log_restrict u hu hWu huW (IsNilpotent.log vW ⟨x, hxW⟩),
    locallyNilpotentLog_apply_eq_log_restrict u hu hWu huW ⟨x, hxW⟩,
    locallyNilpotentLog_apply_eq_log_restrict v hv hWv hvW (IsNilpotent.log uW ⟨x, hxW⟩)]
  exact congrArg Subtype.val hlogComm

/-- **Commuting logarithm product law.** For commuting locally unipotent endomorphisms
$u, v \in \mathrm{End}_R(M)$,
$\log_{\mathrm{loc}}(u \circ v) = \log_{\mathrm{loc}}(u) + \log_{\mathrm{loc}}(v)$. -/
theorem locallyNilpotentLog_mul {u v : End R M} (hu : u.IsLocallyUnipotent)
    (hv : v.IsLocallyUnipotent) (huv : Commute u v) :
    locallyNilpotentLog (u * v) (hu.mul hv huv) =
      locallyNilpotentLog u hu + locallyNilpotentLog v hv := by
  have hlogComm := commute_locallyNilpotentLog hu hv huv
  have hlogU := isLocallyNilpotent_locallyNilpotentLog u hu
  have hlogV := isLocallyNilpotent_locallyNilpotentLog v hv
  have huvNil : ∀ y, ∃ n, ((locallyNilpotentLog u hu + locallyNilpotentLog v hv) ^ n) y = 0 :=
    hlogU.add hlogV hlogComm
  have hvuNil : ∀ y, ∃ n, ((locallyNilpotentLog v hv + locallyNilpotentLog u hu) ^ n) y = 0 :=
    hlogV.add hlogU hlogComm.symm
  have hexp :
      (locallyNilpotentExp (locallyNilpotentLog u hu + locallyNilpotentLog v hv) huvNil : End R M) =
        u * v := by
    ext x
    have h1 := LinearMap.congr_fun (locallyNilpotentExp_locallyNilpotentLog u hu) (v x)
    have h2 := LinearMap.congr_fun (locallyNilpotentExp_locallyNilpotentLog v hv) x
    have hadd :
        locallyNilpotentExp (locallyNilpotentLog u hu + locallyNilpotentLog v hv) huvNil x =
        locallyNilpotentExp (locallyNilpotentLog v hv + locallyNilpotentLog u hu) hvuNil x := by
      obtain ⟨n, hn⟩ := huvNil x
      rw [locallyNilpotentExp_apply_eq_sum _ huvNil hn,
        locallyNilpotentExp_apply_eq_sum _ hvuNil (k := n) (by rwa [add_comm])]
      simp only [add_comm (locallyNilpotentLog u hu)]
    have htrans := LinearEquiv.congr_fun (locallyNilpotentExp_add hlogV hlogU hlogComm.symm) x
    rw [LinearEquiv.coe_coe, hadd, htrans, LinearEquiv.trans_apply, _root_.mul_apply_eq_comp]
    exact (congrArg (locallyNilpotentExp (locallyNilpotentLog u hu) hlogU) h2).trans h1
  have h := locallyNilpotentLog_locallyNilpotentExp
    (locallyNilpotentLog u hu + locallyNilpotentLog v hv) huvNil
  ext x
  obtain ⟨n, hn⟩ := (hu.mul hv huv) x
  have hn' : (((locallyNilpotentExp (locallyNilpotentLog u hu + locallyNilpotentLog v hv)
      huvNil : End R M) - 1) ^ n) x = 0 := by
    rwa [hexp]
  rw [locallyNilpotentLog_apply_eq_sum (u * v) (hu.mul hv huv) hn, ← h,
    locallyNilpotentLog_apply_eq_sum _ _ hn']
  simp only [hexp]

/-- **Filtration kernel preservation for the pointwise exponential.** For every locally nilpotent
endomorphism $f \in \mathrm{End}_R(M)$ and every $k \in \mathbb{N}$,
$\ker((\exp_{\mathrm{loc}}(f) - 1)^k) = \ker(f^k)$. -/
@[simp]
theorem ker_pow_locallyNilpotentExp_sub_one (f : End R M) (hf : f.IsLocallyNilpotent) (k : ℕ) :
    LinearMap.ker (((locallyNilpotentExp f hf : End R M) - 1) ^ k) = LinearMap.ker (f ^ k) := by
  ext x
  simp only [LinearMap.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ pow_locallyNilpotentExp_sub_one_apply_eq_zero f hf hx⟩
  have h := pow_locallyNilpotentLog_apply_eq_zero (locallyNilpotentExp f hf : End R M)
    (isLocallyUnipotent_locallyNilpotentExp f hf) hx
  rwa [locallyNilpotentLog_locallyNilpotentExp f hf] at h

/-- **Filtration kernel preservation for the pointwise logarithm.** For every locally unipotent
endomorphism $u \in \mathrm{End}_R(M)$ and every $k \in \mathbb{N}$,
$\ker((\log_{\mathrm{loc}}(u))^k) = \ker((u - 1)^k)$. -/
@[simp]
theorem ker_pow_locallyNilpotentLog (u : End R M) (hu : u.IsLocallyUnipotent) (k : ℕ) :
    LinearMap.ker (locallyNilpotentLog u hu ^ k) = LinearMap.ker ((u - 1) ^ k) := by
  simpa only [locallyNilpotentExp_locallyNilpotentLog u hu] using
    (ker_pow_locallyNilpotentExp_sub_one (locallyNilpotentLog u hu)
      (isLocallyNilpotent_locallyNilpotentLog u hu) k).symm

/-- **Range preservation for $\exp_{\mathrm{loc}}(f) - 1$.** For every locally nilpotent
endomorphism $f \in \mathrm{End}_R(M)$,
$\mathrm{im}(\exp_{\mathrm{loc}}(f) - 1) = \mathrm{im}(f)$. -/
@[simp]
theorem range_locallyNilpotentExp_sub_one (f : End R M) (hf : f.IsLocallyNilpotent) :
    LinearMap.range ((locallyNilpotentExp f hf : End R M) - 1) = LinearMap.range f := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := hf x
    have hk' : (f ^ (k + 1)) x = 0 := Module.End.pow_map_zero_of_le (Nat.le_succ k) hk
    refine ⟨∑ i ∈ Finset.range k, ((i + 1).factorial : ℚ)⁻¹ • (f ^ i) x, ?_⟩
    rw [LinearMap.sub_apply, _root_.one_apply_eq_self, LinearEquiv.coe_coe,
      locallyNilpotentExp_apply_eq_sum f hf hk', Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, _root_.one_apply_eq_self,
      one_smul, add_sub_cancel_right, map_sum, map_rat_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← _root_.mul_apply_eq_comp, ← pow_succ']
  · rintro _ ⟨x, rfl⟩
    have hu := isLocallyUnipotent_locallyNilpotentExp f hf
    obtain ⟨k, hk⟩ := hu x
    have hk' : (((locallyNilpotentExp f hf : End R M) - 1) ^ (k + 1)) x = 0 :=
      Module.End.pow_map_zero_of_le (Nat.le_succ k) hk
    refine ⟨∑ i ∈ Finset.range k,
        ((-1 : ℚ) ^ (i + 2) / (i + 1 : ℕ)) • (((locallyNilpotentExp f hf : End R M) - 1) ^ i) x,
      ?_⟩
    have hlog := LinearMap.congr_fun (locallyNilpotentLog_locallyNilpotentExp f hf) x
    rw [← hlog, locallyNilpotentLog_apply_eq_sum _ hu hk', Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, zero_smul, add_zero, map_sum, map_rat_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← _root_.mul_apply_eq_comp, ← pow_succ']

/-- **Range preservation for $1 - \exp_{\mathrm{loc}}(f)$.** For every locally nilpotent
endomorphism $f \in \mathrm{End}_R(M)$,
$\mathrm{im}(1 - \exp_{\mathrm{loc}}(f)) = \mathrm{im}(f)$. -/
@[simp]
theorem range_one_sub_locallyNilpotentExp (f : End R M) (hf : f.IsLocallyNilpotent) :
    LinearMap.range (1 - (locallyNilpotentExp f hf : End R M)) = LinearMap.range f := by
  have hneg : LinearMap.range (1 - (locallyNilpotentExp f hf : End R M)) =
      LinearMap.range ((locallyNilpotentExp f hf : End R M) - 1) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by simp [map_neg, sub_eq_add_neg, add_comm]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by simp [map_neg, sub_eq_add_neg, add_comm]⟩
  rw [hneg, range_locallyNilpotentExp_sub_one f hf]

/-- **Range preservation for the pointwise logarithm.** For every locally unipotent endomorphism
$u \in \mathrm{End}_R(M)$, $\mathrm{im}(\log_{\mathrm{loc}}(u)) = \mathrm{im}(u - 1)$. -/
@[simp]
theorem range_locallyNilpotentLog (u : End R M) (hu : u.IsLocallyUnipotent) :
    LinearMap.range (locallyNilpotentLog u hu) = LinearMap.range (u - 1) := by
  simpa only [locallyNilpotentExp_locallyNilpotentLog u hu] using
    (range_locallyNilpotentExp_sub_one (locallyNilpotentLog u hu)
      (isLocallyNilpotent_locallyNilpotentLog u hu)).symm

end RatModule

end Module.End

/-! ### Infinite-dimensional non-nilpotent Taylor-shift witness on $\mathbb{Q}[X]$ -/

namespace Polynomial

/-- The formal derivative $D = \frac{\mathrm{d}}{\mathrm{d}X} \in \mathrm{End}_R(R[X])$ is locally
nilpotent over any commutative semiring $R$. -/
theorem isLocallyNilpotent_derivative' {R : Type*} [CommSemiring R] :
    Module.End.IsLocallyNilpotent (derivative' : Derivation R R[X] R[X]).toLinearMap := by
  intro p
  obtain ⟨n, hn⟩ := exists_iterate_smul_derivative'_apply_eq_zero (R := R) 1 p
  refine ⟨n, ?_⟩
  rw [_root_.pow_apply_eq_iterate]
  simpa using hn

/-- On $\mathbb{Q}[X]$, the formal derivative $\frac{\mathrm{d}}{\mathrm{d}X}$ is not globally
nilpotent: its $n$-th power sends $X^n$ to $n! \neq 0$. -/
theorem not_isNilpotent_derivative' :
    ¬ IsNilpotent (derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap := by
  rintro ⟨n, hn⟩
  have h := LinearMap.congr_fun hn (X ^ n)
  rw [LinearMap.zero_apply, _root_.pow_apply_eq_iterate, Derivation.coeFn_coe, coe_derivative',
    iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_self] at h
  have h0 : (n.factorial : ℚ) = 0 := by
    have := congrArg (·.coeff 0) h
    simpa using this
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n) h0

/-- On $\mathbb{Q}[X]$, the pointwise exponential of the formal derivative
$\frac{\mathrm{d}}{\mathrm{d}X}$ is the unit Taylor shift $p(X) \mapsto p(X + 1)$. -/
theorem locallyNilpotentExp_derivative'_apply (p : ℚ[X]) :
    Module.End.locallyNilpotentExp (derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap
      (isLocallyNilpotent_derivative' (R := ℚ)) p = p.comp (X + 1) := by
  have h1 := Derivation.taylorExp_apply_eq_locallyNilpotentExp
    (D := (1 • derivative' : Derivation ℚ ℚ[X] ℚ[X]))
    (exists_iterate_smul_derivative'_apply_eq_zero 1) p
  have h2 := AlgHom.congr_fun (taylorExp_smul_derivative' (R := ℚ) 1) p
  have h3 : (1 • derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap =
      (derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap := by
    ext q
    simp
  have hd : ∀ q : ℚ[X], ∃ n, ((derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap ^ n) q = 0 :=
    isLocallyNilpotent_derivative' (R := ℚ)
  have h1d : ∀ q : ℚ[X], ∃ n, ((1 • derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap ^ n) q = 0 :=
    fun b ↦ (exists_iterate_smul_derivative'_apply_eq_zero 1 b).imp fun _ hn ↦ by
      rwa [_root_.pow_apply_eq_iterate, Derivation.coeFn_coe]
  have h4 :
      Module.End.locallyNilpotentExp (1 • derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap
        h1d p =
      Module.End.locallyNilpotentExp (derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap hd p := by
    obtain ⟨k, hk⟩ := hd p
    rw [Module.End.locallyNilpotentExp_apply_eq_sum _ h1d (k := k) (by rwa [h3]),
      Module.End.locallyNilpotentExp_apply_eq_sum _ hd hk]
    simp only [h3]
  exact h4.symm.trans (h1.symm.trans (by rw [h2, taylorAlgHom_apply, taylor_apply, map_one]))

end Polynomial
