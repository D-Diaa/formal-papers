module

public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.LinearAlgebra.End.RangePow
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Iterated Kernels and Ranges, Indecomposable Products, and Duo Modules

This module develops endomorphism chain properties, direct-product decomposability for
indecomposable modules, and the structure of duo modules over semirings and rings:

1. **Iterated kernels and ranges of endomorphisms** (`LinearMap.ker_pow_mono`,
   `LinearMap.range_pow_antitone`): monotonicity of $n \mapsto \ker(f^n)$, antitonicity of
   $n \mapsto \mathrm{im}(f^n)$, one-step stabilization criteria
   (`LinearMap.ker_pow_eq_of_ker_pow_eq_succ`, `LinearMap.range_pow_eq_of_range_pow_eq_succ`
   building on `LinearMap.range_pow_add_eq_of_range_pow_succ_eq`), compatibility with conjugation
   by linear equivalences (`LinearMap.conj_pow`), direct products (`LinearMap.prodMap_pow`), and
   surjectivity and injectivity of powers (via `Module.End.iterate_surjective` and
   `Module.End.iterate_injective`), together with disjointness, codisjointness, and direct-sum
   complement equivalences (`LinearMap.disjoint_ker_pow_range_pow_iff`,
   `LinearMap.codisjoint_ker_pow_range_pow_iff`, `LinearMap.isCompl_ker_pow_range_pow_iff`).
2. **Indecomposable modules and direct products** (`LinearEquiv.isIndecomposableModule_iff`,
   `TauCeti.not_isIndecomposableModule_prod`): linear-equivalence invariance and decomposability
   of products of nontrivial modules for `TauCeti.IsIndecomposableModule`, with concrete witnesses
   over $\mathbb{Z}$ (`TauCeti.isIndecomposableModule_zmod_two`,
   `TauCeti.not_isIndecomposableModule_zmod_two_prod`,
   `TauCeti.not_isIndecomposableModule_int_prod_int`).
3. **Duo modules and subsingleton semisimplicity** (`Module.IsDuo`,
   `Module.isSemisimpleModule_of_subsingleton`): modules in which every submodule is fully
   invariant (`Submodule.IsFullyInvariant`), basic invariance and non-duo product properties,
   commutative regular modules (`Module.isDuo_self_of_commSemiring`) and commutative ring quotients
   (`Module.isDuo_quotient_of_commRing`), centrality of idempotent endomorphisms
   (`Module.IsDuo.commute_of_isIdempotentElem`), simplicity of isotypic components in semisimple
   duo modules (`Module.IsDuo.isotypicComponent_eq_self`), semisimplicity of subsingleton modules,
   and non-semisimplicity witnesses over $\mathbb{Z}$ (`Module.not_isSemisimpleModule_int`,
   `not_isSemisimpleRing_int`).

## Main declarations

- `LinearMap.ker_pow_le_succ`, `LinearMap.ker_pow_mono`,
  `LinearMap.ker_pow_add_eq_of_ker_pow_eq_succ`, `LinearMap.ker_pow_eq_of_ker_pow_eq_succ`
- `LinearMap.range_pow_succ_le`, `LinearMap.range_pow_antitone`,
  `LinearMap.range_pow_eq_of_range_pow_eq_succ`
- `LinearMap.conj_pow`, `LinearMap.prodMap_pow`
- `LinearMap.ker_inf_range_eq_bot_iff_ker_sq_eq_ker`,
  `LinearMap.disjoint_ker_range_iff_ker_sq_eq_ker`, `LinearMap.ker_pow_inf_range_pow_eq_bot_iff`,
  `LinearMap.disjoint_ker_pow_range_pow_iff`
- `LinearMap.ker_sup_range_eq_top_iff_range_sq_eq_range`,
  `LinearMap.codisjoint_ker_range_iff_range_sq_eq_range`,
  `LinearMap.ker_pow_sup_range_pow_eq_top_iff`, `LinearMap.codisjoint_ker_pow_range_pow_iff`,
  `LinearMap.isCompl_ker_range_iff`, `LinearMap.isCompl_ker_pow_range_pow_iff`
- `LinearEquiv.isIndecomposableModule_iff`, `TauCeti.not_isIndecomposableModule_prod`,
  `TauCeti.isIndecomposableModule_zmod_two`, `TauCeti.not_isIndecomposableModule_zmod_two_prod`,
  `TauCeti.not_isIndecomposableModule_int_prod_int`
- `Module.IsDuo`, `Module.isDuo_def`, `Module.isDuo_iff`, `Module.IsDuo.isFullyInvariant`,
  `Module.IsDuo.map_le`, `Module.IsDuo.of_subsingleton`, `Module.IsDuo.of_linearEquiv`,
  `LinearEquiv.isDuo_iff`, `Module.isDuo_self_of_commSemiring`,
  `Module.isDuo_quotient_of_commRing`, `Module.not_isDuo_prod_self`, `Module.isDuo_int`,
  `Module.not_isDuo_int_prod_int`, `Module.IsDuo.commute_of_isIdempotentElem`,
  `Module.IsDuo.isotypicComponent_eq_self`
- `Module.isSemisimpleModule_of_subsingleton`, `Module.not_isSemisimpleModule_int`,
  `not_isSemisimpleRing_int`
-/

@[expose] public section

namespace LinearMap

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$ and any
$n \in \mathbb{N}$, the kernel of $f^n$ is contained in the kernel of $f^{n+1}$. -/
theorem ker_pow_le_succ (f : Module.End R M) (n : ℕ) :
    ker (f ^ n) ≤ ker (f ^ (n + 1)) :=
  f.iterateKer.monotone (Nat.le_succ n)

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$, the sequence of
iterated kernels $n \mapsto \ker(f^n)$ is monotone increasing. -/
theorem ker_pow_mono (f : Module.End R M) : Monotone (fun n : ℕ ↦ ker (f ^ n)) :=
  f.iterateKer.monotone

/-- If $\ker(f^n) = \ker(f^{n+1})$ for an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a
semiring $R$, then $\ker(f^{n+k}) = \ker(f^n)$ for every $k \in \mathbb{N}$. -/
theorem ker_pow_add_eq_of_ker_pow_eq_succ {f : Module.End R M} {n : ℕ}
    (h : ker (f ^ n) = ker (f ^ (n + 1))) (k : ℕ) :
    ker (f ^ (n + k)) = ker (f ^ n) := by
  induction k with
  | zero => rw [Nat.add_zero]
  | succ k ih =>
    refine le_antisymm (fun x hx ↦ ?_) (ker_pow_mono f (Nat.le_add_right n (k + 1)))
    rw [mem_ker, ← Nat.add_assoc, pow_succ, _root_.mul_apply_eq_comp] at hx
    have hfx : f x ∈ ker (f ^ n) := ih ▸ hx
    have hx' : x ∈ ker (f ^ (n + 1)) := by
      rw [mem_ker, pow_succ, _root_.mul_apply_eq_comp]
      exact hfx
    rwa [← h] at hx'

/-- If $\ker(f^n) = \ker(f^{n+1})$ for an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a
semiring $R$, then $\ker(f^m) = \ker(f^n)$ for every $m \ge n$. -/
theorem ker_pow_eq_of_ker_pow_eq_succ {f : Module.End R M} {n : ℕ}
    (h : ker (f ^ n) = ker (f ^ (n + 1))) {m : ℕ} (hm : n ≤ m) :
    ker (f ^ m) = ker (f ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ker_pow_add_eq_of_ker_pow_eq_succ h k

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$ and any
$n \in \mathbb{N}$, the range of $f^{n+1}$ is contained in the range of $f^n$. -/
theorem range_pow_succ_le (f : Module.End R M) (n : ℕ) :
    range (f ^ (n + 1)) ≤ range (f ^ n) :=
  f.iterateRange.monotone (Nat.le_succ n)

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$, the sequence of
iterated ranges $n \mapsto \mathrm{im}(f^n)$ is antitone. -/
theorem range_pow_antitone (f : Module.End R M) : Antitone (fun n : ℕ ↦ range (f ^ n)) :=
  f.iterateRange.monotone

/-- If $\mathrm{im}(f^n) = \mathrm{im}(f^{n+1})$ for an endomorphism $f \in \mathrm{End}_R(M)$ of a
module over a semiring $R$, then $\mathrm{im}(f^m) = \mathrm{im}(f^n)$ for every $m \ge n$. -/
theorem range_pow_eq_of_range_pow_eq_succ {f : Module.End R M} {n : ℕ}
    (h : range (f ^ n) = range (f ^ (n + 1))) {m : ℕ} (hm : n ≤ m) :
    range (f ^ m) = range (f ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact range_pow_add_eq_of_range_pow_succ_eq h.symm k

/-- Conjugating an endomorphism $f \in \mathrm{End}_R(M)$ by an $R$-linear equivalence
$e : M \simeq_R N$ over a semiring $R$ commutes with taking $n$-th powers. -/
theorem conj_pow (e : M ≃ₗ[R] N) (f : Module.End R M) (n : ℕ) :
    (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap : Module.End R N) ^ n =
      e.toLinearMap ∘ₗ (f ^ n) ∘ₗ e.symm.toLinearMap := by
  induction n with
  | zero =>
    ext x
    simp
  | succ n ih =>
    ext x
    simp [pow_succ, ih]

/-- The $n$-th power of the direct-product endomorphism $f \times g \in \mathrm{End}_R(M \times N)$
over a semiring $R$ equals the direct product $f^n \times g^n$ of the $n$-th powers. -/
theorem prodMap_pow (f : Module.End R M) (g : Module.End R N) (n : ℕ) :
    (f.prodMap g : Module.End R (M × N)) ^ n = (f ^ n).prodMap (g ^ n) := by
  induction n with
  | zero => exact LinearMap.prodMap_one.symm
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, LinearMap.prodMap_mul]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$, the intersection
$\ker(f) \cap \mathrm{im}(f)$ is trivial if and only if $\ker(f^2) = \ker(f)$. -/
theorem ker_inf_range_eq_bot_iff_ker_sq_eq_ker (f : Module.End R M) :
    ker f ⊓ range f = ⊥ ↔ ker (f ^ 2) = ker f := by
  rw [eq_bot_iff]
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) (by simpa [sq] using ker_pow_le_succ f 1),
    fun h x hx ↦ ?_⟩
  · have hfx : f x ∈ ker f ⊓ range f := by
      refine ⟨?_, mem_range_self f x⟩
      rw [mem_ker, sq, _root_.mul_apply_eq_comp] at hx
      exact hx
    exact (Submodule.mem_bot R).mp (h hfx)
  · rcases hx with ⟨hxk, ⟨y, rfl⟩⟩
    have hy : y ∈ ker (f ^ 2) := by
      rw [mem_ker, sq, _root_.mul_apply_eq_comp]
      exact hxk
    rw [h, mem_ker] at hy
    rw [Submodule.mem_bot, hy]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$, $\ker(f)$ and
$\mathrm{im}(f)$ are disjoint if and only if $\ker(f^2) = \ker(f)$. -/
theorem disjoint_ker_range_iff_ker_sq_eq_ker (f : Module.End R M) :
    Disjoint (ker f) (range f) ↔ ker (f ^ 2) = ker f := by
  rw [disjoint_iff, ker_inf_range_eq_bot_iff_ker_sq_eq_ker]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$ and any
$n \in \mathbb{N}$, $\ker(f^n) \cap \mathrm{im}(f^n) = \{0\}$ if and only if
$\ker(f^{2n}) = \ker(f^n)$. -/
theorem ker_pow_inf_range_pow_eq_bot_iff (f : Module.End R M) (n : ℕ) :
    ker (f ^ n) ⊓ range (f ^ n) = ⊥ ↔ ker (f ^ (2 * n)) = ker (f ^ n) := by
  rw [Nat.mul_comm 2 n, pow_mul, ker_inf_range_eq_bot_iff_ker_sq_eq_ker]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of a module over a semiring $R$ and any
$n \in \mathbb{N}$, $\ker(f^n)$ and $\mathrm{im}(f^n)$ are disjoint if and only if
$\ker(f^{2n}) = \ker(f^n)$. -/
theorem disjoint_ker_pow_range_pow_iff (f : Module.End R M) (n : ℕ) :
    Disjoint (ker (f ^ n)) (range (f ^ n)) ↔ ker (f ^ (2 * n)) = ker (f ^ n) := by
  rw [disjoint_iff, ker_pow_inf_range_pow_eq_bot_iff]

end Semiring

section AddCommGroup

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of an additive-group module over a semiring $R$,
$\ker(f) + \mathrm{im}(f) = M$ if and only if $\mathrm{im}(f^2) = \mathrm{im}(f)$. -/
theorem ker_sup_range_eq_top_iff_range_sq_eq_range (f : Module.End R M) :
    ker f ⊔ range f = ⊤ ↔ range (f ^ 2) = range f := by
  refine ⟨fun h ↦ le_antisymm (by simpa [sq] using range_pow_succ_le f 1) ?_,
    fun h ↦ (codisjoint_ker_range_of_range_sq_eq h).eq_top⟩
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ ker f ⊔ range f := h ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hx with ⟨k, hk, _, ⟨y, rfl⟩, rfl⟩
  refine ⟨y, ?_⟩
  rw [sq, _root_.mul_apply_eq_comp, map_add, mem_ker.mp hk, zero_add]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of an additive-group module over a semiring $R$,
$\ker(f)$ and $\mathrm{im}(f)$ are codisjoint if and only if $\mathrm{im}(f^2) = \mathrm{im}(f)$. -/
theorem codisjoint_ker_range_iff_range_sq_eq_range (f : Module.End R M) :
    Codisjoint (ker f) (range f) ↔ range (f ^ 2) = range f := by
  rw [codisjoint_iff, ker_sup_range_eq_top_iff_range_sq_eq_range]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of an additive-group module over a semiring $R$
and any $n \in \mathbb{N}$, $\ker(f^n) + \mathrm{im}(f^n) = M$ if and only if
$\mathrm{im}(f^{2n}) = \mathrm{im}(f^n)$. -/
theorem ker_pow_sup_range_pow_eq_top_iff (f : Module.End R M) (n : ℕ) :
    ker (f ^ n) ⊔ range (f ^ n) = ⊤ ↔ range (f ^ (2 * n)) = range (f ^ n) := by
  rw [Nat.mul_comm 2 n, pow_mul, ker_sup_range_eq_top_iff_range_sq_eq_range]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of an additive-group module over a semiring $R$
and any $n \in \mathbb{N}$, $\ker(f^n)$ and $\mathrm{im}(f^n)$ are codisjoint if and only if
$\mathrm{im}(f^{2n}) = \mathrm{im}(f^n)$. -/
theorem codisjoint_ker_pow_range_pow_iff (f : Module.End R M) (n : ℕ) :
    Codisjoint (ker (f ^ n)) (range (f ^ n)) ↔ range (f ^ (2 * n)) = range (f ^ n) := by
  rw [codisjoint_iff, ker_pow_sup_range_pow_eq_top_iff]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of an additive-group module over a semiring $R$,
$\ker(f)$ and $\mathrm{im}(f)$ are complementary in $M$ if and only if $\ker(f^2) = \ker(f)$ and
$\mathrm{im}(f^2) = \mathrm{im}(f)$. -/
theorem isCompl_ker_range_iff (f : Module.End R M) :
    IsCompl (ker f) (range f) ↔ ker (f ^ 2) = ker f ∧ range (f ^ 2) = range f := by
  rw [isCompl_iff, disjoint_ker_range_iff_ker_sq_eq_ker, codisjoint_ker_range_iff_range_sq_eq_range]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ of an additive-group module over a semiring $R$
and any $n \in \mathbb{N}$, $\ker(f^n)$ and $\mathrm{im}(f^n)$ are complementary in $M$ if and only
if $\ker(f^{2n}) = \ker(f^n)$ and $\mathrm{im}(f^{2n}) = \mathrm{im}(f^n)$. -/
theorem isCompl_ker_pow_range_pow_iff (f : Module.End R M) (n : ℕ) :
    IsCompl (ker (f ^ n)) (range (f ^ n)) ↔
      ker (f ^ (2 * n)) = ker (f ^ n) ∧ range (f ^ (2 * n)) = range (f ^ n) := by
  rw [isCompl_iff, disjoint_ker_pow_range_pow_iff, codisjoint_ker_pow_range_pow_iff]

end AddCommGroup

end LinearMap

section Indecomposable

/-- Two $R$-linearly equivalent modules over a semiring $R$ are simultaneously indecomposable. -/
theorem LinearEquiv.isIndecomposableModule_iff {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    TauCeti.IsIndecomposableModule R M ↔ TauCeti.IsIndecomposableModule R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

namespace TauCeti

/-- The direct product $M \times N$ of two nontrivial modules over a semiring $R$ is not
indecomposable over $R$. -/
theorem not_isIndecomposableModule_prod (R M N : Type*) [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Nontrivial M] [Nontrivial N] :
    ¬ TauCeti.IsIndecomposableModule R (M × N) := by
  intro h
  rcases h.eq_bot_or_eq_bot LinearMap.isCompl_range_inl_inr with hbot | hbot
  · obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have hmem : (x, (0 : N)) ∈ LinearMap.range (LinearMap.inl R M N) := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx (congrArg Prod.fst hmem)
  · obtain ⟨y, hy⟩ := exists_ne (0 : N)
    have hmem : ((0 : M), y) ∈ LinearMap.range (LinearMap.inr R M N) := ⟨y, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hy (congrArg Prod.snd hmem)

/-- Non-vacuity witness: $\mathbb{Z}/2\mathbb{Z}$ is an indecomposable $\mathbb{Z}$-module. -/
theorem isIndecomposableModule_zmod_two : TauCeti.IsIndecomposableModule ℤ (ZMod 2) := by
  have : IsSimpleModule ℤ (ZMod 2) :=
    (isSimpleModule_iff ℤ (ZMod 2)).mpr
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun K ↦ by
          by_cases hK : K = ⊥
          · exact Or.inl hK
          · right
            obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
            have hx1 : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
            have h1 : (1 : ZMod 2) ∈ K := hx1 x hx0 ▸ hxK
            rw [Submodule.eq_top_iff']
            intro y
            have hy : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
            rcases hy y with rfl | rfl
            · exact K.zero_mem
            · exact h1 }
  exact IsSimpleModule.isIndecomposableModule

/-- Non-tautology witness: $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ is not an
indecomposable $\mathbb{Z}$-module. -/
theorem not_isIndecomposableModule_zmod_two_prod :
    ¬ TauCeti.IsIndecomposableModule ℤ (ZMod 2 × ZMod 2) :=
  not_isIndecomposableModule_prod ℤ (ZMod 2) (ZMod 2)

/-- Non-tautology witness: $\mathbb{Z} \times \mathbb{Z}$ is not an indecomposable
$\mathbb{Z}$-module. -/
theorem not_isIndecomposableModule_int_prod_int :
    ¬ TauCeti.IsIndecomposableModule ℤ (ℤ × ℤ) :=
  not_isIndecomposableModule_prod ℤ ℤ ℤ

end TauCeti

end Indecomposable

section Duo

namespace Module

section Semiring

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- A left $R$-module $M$ over a semiring $R$ is a *duo module* if every $R$-submodule of $M$ is
fully invariant under $\mathrm{End}_R(M)$. -/
def IsDuo : Prop :=
  ∀ K : Submodule R M, K.IsFullyInvariant

variable {R M}

/-- Definitional equation for `Module.IsDuo`. -/
theorem isDuo_def : IsDuo R M = ∀ K : Submodule R M, K.IsFullyInvariant :=
  rfl

/-- Equivalence between `Module.IsDuo R M` and full invariance of every $R$-submodule of $M$. -/
@[simp, grind =]
theorem isDuo_iff : IsDuo R M ↔ ∀ K : Submodule R M, K.IsFullyInvariant :=
  Iff.rfl

/-- Every submodule of a duo module is fully invariant. -/
theorem IsDuo.isFullyInvariant (h : IsDuo R M) (K : Submodule R M) : K.IsFullyInvariant :=
  h K

/-- Every endomorphism $f \in \mathrm{End}_R(M)$ of a duo module $M$ maps every submodule $K \le M$
into $K$. -/
theorem IsDuo.map_le (h : IsDuo R M) (K : Submodule R M) (f : Module.End R M) :
    K.map f ≤ K :=
  Submodule.map_le_iff_le_comap.mpr (h K f)

/-- Every subsingleton module over a semiring $R$ is a duo module. -/
theorem IsDuo.of_subsingleton [Subsingleton M] : IsDuo R M :=
  fun K f ↦ (Subsingleton.elim K (K.comap f)).le

/-- Being a duo module transfers across an $R$-linear equivalence $e : M \simeq_R N$ over a
semiring $R$. -/
theorem IsDuo.of_linearEquiv {N : Type*} [AddCommMonoid N] [Module R N]
    (h : IsDuo R M) (e : M ≃ₗ[R] N) : IsDuo R N := by
  intro K f x hx
  rw [Submodule.mem_comap]
  have hinv := h (K.comap e.toLinearMap) (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap)
  have hx' : e.symm x ∈ K.comap e.toLinearMap := by
    simpa [Submodule.mem_comap] using hx
  have hfx := hinv hx'
  simpa [Submodule.mem_comap] using hfx

/-- Two $R$-linearly equivalent modules over a semiring $R$ are simultaneously duo modules. -/
theorem _root_.LinearEquiv.isDuo_iff {N : Type*} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) : IsDuo R M ↔ IsDuo R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

variable (R M) in
/-- For any semiring $R$ and any nontrivial $R$-module $M$, the direct product $M \times M$ is not a
duo $R$-module. -/
theorem not_isDuo_prod_self [Nontrivial M] : ¬ IsDuo R (M × M) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let K : Submodule R (M × M) := LinearMap.range (LinearMap.inl R M M)
  have hswap := h K (LinearEquiv.prodComm R M M).toLinearMap
  have hxK : (x, (0 : M)) ∈ K := ⟨x, rfl⟩
  have hmem : ((0 : M), x) ∈ K := hswap hxK
  rcases hmem with ⟨y, hy⟩
  exact hx (congrArg Prod.snd hy).symm

end Semiring

/-- Over a commutative semiring $R$, the regular module $R$ is a duo $R$-module. -/
theorem isDuo_self_of_commSemiring (R : Type*) [CommSemiring R] : IsDuo R R := by
  intro K f x hx
  rw [Submodule.mem_comap]
  have hfx : f x = f (x • 1) := by simp
  rw [hfx, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul]
  exact K.smul_mem (f 1) hx

/-- Over a commutative ring $R$, the quotient module $R / I$ by any ideal $I \le R$ is a duo
$R$-module. -/
theorem isDuo_quotient_of_commRing {R : Type*} [CommRing R] (I : Ideal R) :
    IsDuo R (R ⧸ I) := by
  intro K f q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective I (f (Submodule.Quotient.mk 1))
  rw [Submodule.mem_comap]
  have hfq : f (Submodule.Quotient.mk x) = a • (Submodule.Quotient.mk x : R ⧸ I) := by
    calc
      f (Submodule.Quotient.mk x) = f (x • Submodule.Quotient.mk 1) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      _ = x • Submodule.Quotient.mk a := by rw [map_smul, ha]
      _ = Submodule.Quotient.mk (x * a) := by rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = Submodule.Quotient.mk (a * x) := by rw [mul_comm]
      _ = a • Submodule.Quotient.mk x := by rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
  rw [hfq]
  exact K.smul_mem a hq

/-- Non-vacuity witness: $\mathbb{Z}$ is a nontrivial duo $\mathbb{Z}$-module. -/
theorem isDuo_int : IsDuo ℤ ℤ :=
  isDuo_self_of_commSemiring ℤ

/-- Non-tautology witness: $\mathbb{Z} \times \mathbb{Z}$ is not a duo $\mathbb{Z}$-module. -/
theorem not_isDuo_int_prod_int : ¬ IsDuo ℤ (ℤ × ℤ) :=
  not_isDuo_prod_self ℤ ℤ

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- In a duo left $R$-module $M$ over a ring $R$, every idempotent endomorphism
$e \in \mathrm{End}_R(M)$ commutes with every endomorphism $f \in \mathrm{End}_R(M)$. -/
theorem IsDuo.commute_of_isIdempotentElem (hM : IsDuo R M) {e : Module.End R M}
    (he : IsIdempotentElem e) (f : Module.End R M) : Commute e f :=
  (LinearMap.IsIdempotentElem.commute_iff he).mpr
    ⟨hM (LinearMap.range e) f, hM (LinearMap.ker e) f⟩

/-- In a semisimple duo left $R$-module $M$ over a ring $R$, every simple submodule $S \le M$ equals
its own $S$-isotypic component in $M$. -/
theorem IsDuo.isotypicComponent_eq_self [IsSemisimpleModule R M] (hM : IsDuo R M)
    (S : Submodule R M) [IsSimpleModule R S] : isotypicComponent R M S = S :=
  le_antisymm ((isFullyInvariant_iff_le_imp_isotypicComponent_le.mp (hM S)) S le_rfl)
    S.le_isotypicComponent

/-- Every subsingleton module over a ring $R$ has a complemented submodule lattice and is therefore
a semisimple $R$-module. -/
instance (priority := low) isSemisimpleModule_of_subsingleton [Subsingleton M] :
    IsSemisimpleModule R M :=
  (_root_.isSemisimpleModule_iff R M).mpr Subsingleton.instComplementedLattice

/-- Non-tautology witness: $\mathbb{Z}$ is not a semisimple $\mathbb{Z}$-module. -/
theorem not_isSemisimpleModule_int : ¬ IsSemisimpleModule ℤ ℤ := by
  intro h
  obtain ⟨C, hC⟩ := exists_isCompl (Submodule.span ℤ {(2 : ℤ)})
  have h1 : (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)} ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨a, ha, c, hc, hac⟩
  rw [Ideal.mem_span_singleton] at ha
  rcases ha with ⟨k, rfl⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  have h2c : 2 * c ∈ Submodule.span ℤ {(2 : ℤ)} ⊓ C :=
    ⟨Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, by simpa [zsmul_eq_mul] using C.smul_mem 2 hc⟩
  rw [hC.inf_eq_bot, Submodule.mem_bot] at h2c
  omega

/-- Non-tautology witness: $\mathbb{Z}$ is not a semisimple ring. -/
theorem _root_.not_isSemisimpleRing_int : ¬ IsSemisimpleRing ℤ :=
  not_isSemisimpleModule_int

end Ring

end Module

end Duo
