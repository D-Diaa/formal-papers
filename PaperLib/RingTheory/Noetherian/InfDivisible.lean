module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Infinitely Divisible Submodules, Inverse Systems, and Laurent Polynomial Evaluation

For a module `V` over a semiring `R` and an `R`-linear endomorphism `t : V →ₗ[R] V`, this module
develops the infinitely `t`-divisible submodule `PaperLib.LinearMap.infDivisibleSubmodule t`
(`⨅ n : ℕ, range (t ^ n)`) and its restricted endomorphism
`PaperLib.LinearMap.infDivisibleEndo t`. Over a ring `R`, we construct the submodule
`PaperLib.LinearMap.invDivisibleSystem t` of compatible inverse `t`-divisible sequences
`(m_n)_{n ≥ 0}` satisfying `t (m (n + 1)) = m n`, the zero-term evaluation map
`PaperLib.LinearMap.invDivisibleEvalZero t`, and the canonical `R`-linear extension to
`ℤ`-indexed orbits `PaperLib.LinearMap.intSeqOfInvDivisibleSystem t`. When `V` is a left
Noetherian `R`-module, stabilization of the ascending chain `ker (t ^ n)` forces
`PaperLib.LinearMap.infDivisibleEndo t` to be an `R`-linear automorphism
(`PaperLib.LinearMap.infDivisibleEndoEquiv t`) and `PaperLib.LinearMap.invDivisibleEvalZero t` to be
an `R`-linear isomorphism (`PaperLib.LinearMap.invDivisibleEvalZeroEquiv t`). Over a commutative
ring `R`, we identify `t`-equivariant homomorphisms out of `LaurentPolynomial R`
(`PaperLib.LinearMap.laurentEquivariantHom t`) and `LaurentPolynomial ℤ`
(`PaperLib.LinearMap.intLaurentEquivariantHom t`) with `PaperLib.LinearMap.invDivisibleSystem t`
and, in the Noetherian case, with `PaperLib.LinearMap.infDivisibleSubmodule t` via evaluation at
`1 = T 0`.

## Main declarations

- `PaperLib.LinearMap.infDivisibleSubmodule`, `PaperLib.LinearMap.infDivisibleEndo`,
  `PaperLib.LinearMap.infDivisibleEndoEquiv`: the infinitely `t`-divisible submodule
  `⨅ n, range (t ^ n)`, its restricted `R`-linear endomorphism, and its Noetherian `R`-linear
  automorphism.
- `PaperLib.LinearMap.invDivisibleSystemDefect`, `PaperLib.LinearMap.invDivisibleSystem`,
  `PaperLib.LinearMap.invDivisibleEvalZero`, `PaperLib.LinearMap.invDivisibleEvalZeroEquiv`: the
  defect map and submodule of compatible `t`-divisible sequences `ℕ → V`, zero-term evaluation, and
  its Noetherian `R`-linear isomorphism with `PaperLib.LinearMap.infDivisibleSubmodule`.
- `PaperLib.LinearMap.intSeqOfInvDivisibleSystem`,
  `PaperLib.LinearMap.intSeqOfInvDivisibleSystemLinearMap`: `R`-linear extension of compatible
  inverse systems from `ℕ` to `ℤ`.
- `PaperLib.LinearMap.laurentEquivariantDefect`, `PaperLib.LinearMap.laurentEquivariantHom`,
  `PaperLib.LinearMap.laurentHomOfIntSeq`, `PaperLib.LinearMap.laurentHomOfIntSeqLinearMap`,
  `PaperLib.LinearMap.laurentEquivariantHomEquiv`, `PaperLib.LinearMap.laurentEvalOneEquiv`:
  `t`-equivariant `R`-linear maps `LaurentPolynomial R →ₗ[R] V` and their canonical `R`-linear
  isomorphisms.
- `PaperLib.LinearMap.intLaurentEquivariantDefect`, `PaperLib.LinearMap.intLaurentEquivariantHom`,
  `PaperLib.LinearMap.intLaurentHomOfIntSeqLinearMap`,
  `PaperLib.LinearMap.intLaurentEquivariantHomEquiv`,
  `PaperLib.LinearMap.intLaurentEvalOneEquiv`: `t`-equivariant `ℤ`-linear maps
  `LaurentPolynomial ℤ →ₗ[ℤ] V` and their canonical `R`-linear isomorphisms.

## References

- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999,
  `doi:10.1007/978-1-4612-0525-8`.
- Frank W. Anderson and Kent R. Fuller, *Rings and Categories of Modules*, Springer, 1992,
  `doi:10.1007/978-1-4612-4418-9`.
-/

public section

namespace PaperLib

namespace LinearMap

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- For an `R`-module `V` over a semiring `R` and an `R`-linear endomorphism `t : V →ₗ[R] V`, the
*infinitely `t`-divisible submodule* is `⨅ n : ℕ, LinearMap.range (t ^ n)`. -/
@[expose] def infDivisibleSubmodule (t : V →ₗ[R] V) : Submodule R V :=
  ⨅ n : ℕ, LinearMap.range (t ^ n)

/-- Explicit definitional unfolding of `PaperLib.LinearMap.infDivisibleSubmodule`. -/
theorem infDivisibleSubmodule_def (t : V →ₗ[R] V) :
    infDivisibleSubmodule t = ⨅ n : ℕ, LinearMap.range (t ^ n) :=
  rfl

/-- An element `v ∈ V` belongs to `infDivisibleSubmodule t` if and only if it lies in the image of
`t ^ n` for every `n : ℕ`. -/
@[grind =]
theorem mem_infDivisibleSubmodule_iff (t : V →ₗ[R] V) {v : V} :
    v ∈ infDivisibleSubmodule t ↔ ∀ n : ℕ, ∃ w : V, (t ^ n) w = v := by
  simp [infDivisibleSubmodule, Submodule.mem_iInf, LinearMap.mem_range]

/-- The infinitely `t`-divisible submodule `infDivisibleSubmodule t` is stable under `t`. -/
theorem apply_mem_infDivisibleSubmodule (t : V →ₗ[R] V) {v : V}
    (hv : v ∈ infDivisibleSubmodule t) : t v ∈ infDivisibleSubmodule t := by
  rw [mem_infDivisibleSubmodule_iff] at hv ⊢
  intro n
  obtain ⟨w, hw⟩ := hv n
  refine ⟨t w, ?_⟩
  rw [← mul_apply_eq_comp (t ^ n) t, ← pow_succ, pow_succ', mul_apply_eq_comp, hw]

/-- The infinitely `t`-divisible submodule `infDivisibleSubmodule t` is stable under every iterate
`t ^ k`. -/
theorem pow_apply_mem_infDivisibleSubmodule (t : V →ₗ[R] V) {v : V}
    (hv : v ∈ infDivisibleSubmodule t) (k : ℕ) : (t ^ k) v ∈ infDivisibleSubmodule t := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact apply_mem_infDivisibleSubmodule t ih

/-- The restriction of `t : V →ₗ[R] V` to an `R`-linear endomorphism of
`infDivisibleSubmodule t`. -/
@[expose] def infDivisibleEndo (t : V →ₗ[R] V) :
    infDivisibleSubmodule t →ₗ[R] infDivisibleSubmodule t :=
  t.restrict fun _ hv ↦ apply_mem_infDivisibleSubmodule t hv

/-- Explicit definitional unfolding of `PaperLib.LinearMap.infDivisibleEndo`. -/
theorem infDivisibleEndo_def (t : V →ₗ[R] V) :
    infDivisibleEndo t = t.restrict fun _ hv ↦ apply_mem_infDivisibleSubmodule t hv :=
  rfl

/-- Applying `infDivisibleEndo t` to `x : infDivisibleSubmodule t` coerces to `t x` in `V`. -/
@[simp, grind =]
theorem coe_infDivisibleEndo_apply (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    ((infDivisibleEndo t x : infDivisibleSubmodule t) : V) = t x :=
  rfl

/-- Applying the `k`-th iterate `infDivisibleEndo t ^ k` coerces to `(t ^ k) x` in `V`. -/
@[simp, grind =]
theorem coe_infDivisibleEndo_pow_apply (t : V →ₗ[R] V) (k : ℕ) (x : infDivisibleSubmodule t) :
    (((infDivisibleEndo t ^ k) x : infDivisibleSubmodule t) : V) = (t ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, coe_infDivisibleEndo_apply, ih]

end Semiring

section Ring

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Over a ring `R`, the `R`-linear defect map `(m_n)_{n ≥ 0} ↦ (t (m (n + 1)) - m n)_{n ≥ 0}` on
sequences `ℕ → V`, whose kernel is the submodule of compatible inverse `t`-divisible systems. -/
@[expose] def invDivisibleSystemDefect (t : V →ₗ[R] V) : (ℕ → V) →ₗ[R] (ℕ → V) :=
  LinearMap.pi fun n ↦
    t.comp (LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ V) (n + 1)) -
      LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ V) n

/-- Explicit definitional unfolding of `PaperLib.LinearMap.invDivisibleSystemDefect`. -/
theorem invDivisibleSystemDefect_def (t : V →ₗ[R] V) :
    invDivisibleSystemDefect t =
      LinearMap.pi fun n ↦
        t.comp (LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ V) (n + 1)) -
          LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ V) n :=
  rfl

/-- Coordinatewise evaluation of `invDivisibleSystemDefect t`: its `n`-th entry is
`t (m (n + 1)) - m n`. -/
@[simp, grind =]
theorem invDivisibleSystemDefect_apply (t : V →ₗ[R] V) (m : ℕ → V) (n : ℕ) :
    invDivisibleSystemDefect t m n = t (m (n + 1)) - m n :=
  rfl

/-- Over a ring `R`, the `R`-submodule of compatible inverse `t`-divisible sequences `m : ℕ → V`
satisfying `t (m (n + 1)) = m n` for all `n : ℕ`, defined as the kernel of
`invDivisibleSystemDefect t`. -/
@[expose] def invDivisibleSystem (t : V →ₗ[R] V) : Submodule R (ℕ → V) :=
  LinearMap.ker (invDivisibleSystemDefect t)

/-- Explicit definitional unfolding of `PaperLib.LinearMap.invDivisibleSystem`. -/
theorem invDivisibleSystem_def (t : V →ₗ[R] V) :
    invDivisibleSystem t = LinearMap.ker (invDivisibleSystemDefect t) :=
  rfl

/-- A sequence `m : ℕ → V` lies in `invDivisibleSystem t` if and only if `t (m (n + 1)) = m n` for
every `n : ℕ`. -/
@[grind =]
theorem mem_invDivisibleSystem_iff (t : V →ₗ[R] V) {m : ℕ → V} :
    m ∈ invDivisibleSystem t ↔ ∀ n : ℕ, t (m (n + 1)) = m n := by
  simp [invDivisibleSystem, funext_iff, sub_eq_zero]

/-- For a compatible inverse `t`-divisible sequence `m`, applying `t ^ k` to `m (n + k)` recovers
`m n`. -/
theorem invDivisibleSystem_pow_apply {t : V →ₗ[R] V} {m : ℕ → V} (hm : m ∈ invDivisibleSystem t)
    (n k : ℕ) : (t ^ k) (m (n + k)) = m n := by
  rw [mem_invDivisibleSystem_iff] at hm
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ← Nat.add_assoc, hm (n + k), ih n]

/-- Every coordinate `m.1 n` of a compatible inverse `t`-divisible system `m` belongs to
`infDivisibleSubmodule t`. -/
theorem invDivisibleSystem_apply_mem_infDivisibleSubmodule {t : V →ₗ[R] V}
    (m : invDivisibleSystem t) (n : ℕ) : m.1 n ∈ infDivisibleSubmodule t := by
  rw [mem_infDivisibleSubmodule_iff]
  intro k
  exact ⟨m.1 (n + k), invDivisibleSystem_pow_apply m.2 n k⟩

/-- The canonical zero-term evaluation `R`-linear map
`invDivisibleSystem t →ₗ[R] infDivisibleSubmodule t` sending `(m_n)_{n ≥ 0}` to `m_0`. -/
@[expose] def invDivisibleEvalZero (t : V →ₗ[R] V) :
    invDivisibleSystem t →ₗ[R] infDivisibleSubmodule t :=
  LinearMap.codRestrict (infDivisibleSubmodule t)
    ((LinearMap.proj 0).comp (invDivisibleSystem t).subtype)
    fun m ↦ invDivisibleSystem_apply_mem_infDivisibleSubmodule m 0

/-- Explicit definitional unfolding of `PaperLib.LinearMap.invDivisibleEvalZero`. -/
theorem invDivisibleEvalZero_def (t : V →ₗ[R] V) :
    invDivisibleEvalZero t =
      LinearMap.codRestrict (infDivisibleSubmodule t)
        ((LinearMap.proj 0).comp (invDivisibleSystem t).subtype)
        fun m ↦ invDivisibleSystem_apply_mem_infDivisibleSubmodule m 0 :=
  rfl

/-- Applying `invDivisibleEvalZero t` to a compatible inverse system `m` coerces to `m.1 0` in `V`.
-/
@[simp, grind =]
theorem coe_invDivisibleEvalZero_apply (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    ((invDivisibleEvalZero t m : infDivisibleSubmodule t) : V) = m.1 0 :=
  rfl

/-- Extension of a compatible inverse `t`-divisible sequence `m ∈ invDivisibleSystem t` to `ℤ → V`
by setting `g (k : ℤ) = (t ^ k) (m.1 0)` for `k : ℕ` and `g (-(n + 1 : ℤ)) = m.1 (n + 1)` for
negative integers. -/
@[expose] def intSeqOfInvDivisibleSystem (t : V →ₗ[R] V) (m : invDivisibleSystem t) : ℤ → V
  | Int.ofNat k => (t ^ k) (m.1 0)
  | Int.negSucc n => m.1 (n + 1)

/-- On non-negative integers `(k : ℤ)`, `intSeqOfInvDivisibleSystem t m` evaluates to
`(t ^ k) (m.1 0)`. -/
@[simp, grind =]
theorem intSeqOfInvDivisibleSystem_natCast (t : V →ₗ[R] V) (m : invDivisibleSystem t) (k : ℕ) :
    intSeqOfInvDivisibleSystem t m (k : ℤ) = (t ^ k) (m.1 0) :=
  rfl

/-- At `0 : ℤ`, `intSeqOfInvDivisibleSystem t m` evaluates to `m.1 0`. -/
@[simp, grind =]
theorem intSeqOfInvDivisibleSystem_zero (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    intSeqOfInvDivisibleSystem t m 0 = m.1 0 :=
  rfl

/-- At `1 : ℤ`, `intSeqOfInvDivisibleSystem t m` evaluates to `t (m.1 0)`. -/
@[simp, grind =]
theorem intSeqOfInvDivisibleSystem_one (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    intSeqOfInvDivisibleSystem t m 1 = t (m.1 0) := by
  simpa using intSeqOfInvDivisibleSystem_natCast t m 1

/-- On non-positive integers `-(n : ℤ)`, `intSeqOfInvDivisibleSystem t m` evaluates to `m.1 n`. -/
@[simp, grind =]
theorem intSeqOfInvDivisibleSystem_neg_natCast (t : V →ₗ[R] V) (m : invDivisibleSystem t)
    (n : ℕ) : intSeqOfInvDivisibleSystem t m (-(n : ℤ)) = m.1 n := by
  cases n with
  | zero => simp
  | succ n => rfl

/-- The extended `ℤ`-indexed sequence `intSeqOfInvDivisibleSystem t m` satisfies
`g (z + 1) = t (g z)` for all `z : ℤ`. -/
theorem intSeqOfInvDivisibleSystem_add_one (t : V →ₗ[R] V) (m : invDivisibleSystem t) (z : ℤ) :
    intSeqOfInvDivisibleSystem t m (z + 1) = t (intSeqOfInvDivisibleSystem t m z) := by
  have hm := (mem_invDivisibleSystem_iff t).mp m.2
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · have hk : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hk, intSeqOfInvDivisibleSystem_natCast, intSeqOfInvDivisibleSystem_natCast,
      pow_succ', mul_apply_eq_comp]
  · cases k with
    | zero => simp
    | succ n =>
      have hn : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [hn, intSeqOfInvDivisibleSystem_neg_natCast, intSeqOfInvDivisibleSystem_neg_natCast, hm n]

/-- The `R`-linear map sending a compatible inverse `t`-divisible system `m` to its `ℤ`-indexed
extension `intSeqOfInvDivisibleSystem t m`. -/
@[expose] def intSeqOfInvDivisibleSystemLinearMap (t : V →ₗ[R] V) :
    invDivisibleSystem t →ₗ[R] (ℤ → V) where
  toFun := intSeqOfInvDivisibleSystem t
  map_add' m₁ m₂ := by
    ext (_ | _) <;> simp [intSeqOfInvDivisibleSystem]
  map_smul' c m := by
    ext (_ | _) <;> simp [intSeqOfInvDivisibleSystem]

/-- The underlying function of `intSeqOfInvDivisibleSystemLinearMap t` is
`intSeqOfInvDivisibleSystem t`. -/
theorem intSeqOfInvDivisibleSystemLinearMap_def (t : V →ₗ[R] V) :
    ⇑(intSeqOfInvDivisibleSystemLinearMap t) = intSeqOfInvDivisibleSystem t :=
  rfl

/-- Applying `intSeqOfInvDivisibleSystemLinearMap t` to `m` yields
`intSeqOfInvDivisibleSystem t m`. -/
@[simp, grind =]
theorem intSeqOfInvDivisibleSystemLinearMap_apply (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    intSeqOfInvDivisibleSystemLinearMap t m = intSeqOfInvDivisibleSystem t m :=
  rfl

private theorem restrictNeg_mem_invDivisibleSystem {t : V →ₗ[R] V} {g : ℤ → V}
    (hg : ∀ z : ℤ, g (z + 1) = t (g z)) :
    (fun n : ℕ ↦ g (-(n : ℤ))) ∈ invDivisibleSystem t := by
  rw [mem_invDivisibleSystem_iff]
  intro n
  have hf := hg (-((n + 1 : ℕ) : ℤ))
  have hz : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
  rw [hz] at hf
  exact hf.symm

private theorem apply_natCast_of_add_one {t : V →ₗ[R] V} {g : ℤ → V}
    (hg : ∀ z : ℤ, g (z + 1) = t (g z)) (k : ℕ) :
    g (k : ℤ) = (t ^ k) (g 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [hg k, ih, ← mul_apply_eq_comp t (t ^ k), ← pow_succ']

private theorem intSeqOfInvDivisibleSystem_restrictNeg {t : V →ₗ[R] V} {g : ℤ → V}
    (hg : ∀ z : ℤ, g (z + 1) = t (g z)) (z : ℤ) :
    intSeqOfInvDivisibleSystem t ⟨fun n ↦ g (-(n : ℤ)), restrictNeg_mem_invDivisibleSystem hg⟩ z =
      g z := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · simpa [intSeqOfInvDivisibleSystem_natCast] using (apply_natCast_of_add_one hg k).symm
  · simp [intSeqOfInvDivisibleSystem_neg_natCast]

end Ring

section IsNoetherian

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [IsNoetherian R V]

/-- In a left Noetherian `R`-module `V` over a ring `R`, the ascending chain of kernels
`LinearMap.ker (t ^ n)` of an `R`-linear endomorphism `t : V →ₗ[R] V` stabilizes at some index
`n₀ : ℕ`: `LinearMap.ker (t ^ (n₀ + k)) = LinearMap.ker (t ^ n₀)` for all `k : ℕ`. -/
theorem exists_ker_pow_eq_of_isNoetherian (t : V →ₗ[R] V) :
    ∃ n₀ : ℕ, ∀ k : ℕ, LinearMap.ker (t ^ (n₀ + k)) = LinearMap.ker (t ^ n₀) := by
  have hmono : Monotone fun n : ℕ ↦ LinearMap.ker (t ^ n) := by
    intro a b hab x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]
  obtain ⟨n₀, hn₀⟩ :=
    WellFoundedGT.monotone_chain_condition ⟨fun n ↦ LinearMap.ker (t ^ n), hmono⟩
  exact ⟨n₀, fun k ↦ (hn₀ (n₀ + k) (Nat.le_add_right n₀ k)).symm⟩

/-- In a left Noetherian `R`-module `V` over a ring `R`, the kernel of `t` intersects the
infinitely `t`-divisible submodule `infDivisibleSubmodule t` trivially. -/
theorem ker_inf_infDivisibleSubmodule_eq_bot (t : V →ₗ[R] V) :
    LinearMap.ker t ⊓ infDivisibleSubmodule t = ⊥ := by
  obtain ⟨n₀, hn₀⟩ := exists_ker_pow_eq_of_isNoetherian t
  rw [eq_bot_iff]
  rintro v ⟨hvker, hvdiv⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hvker
  rw [SetLike.mem_coe, mem_infDivisibleSubmodule_iff] at hvdiv
  obtain ⟨w, hw⟩ := hvdiv n₀
  have hw' : w ∈ LinearMap.ker (t ^ (n₀ + 1)) := by
    rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, hw, hvker]
  rw [hn₀ 1, LinearMap.mem_ker] at hw'
  rw [Submodule.mem_bot, ← hw, hw']

/-- In a left Noetherian `R`-module `V` over a ring `R`, the restricted endomorphism
`infDivisibleEndo t` is injective. -/
theorem injective_infDivisibleEndo (t : V →ₗ[R] V) :
    Function.Injective (infDivisibleEndo t) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_infDivisibleEndo_apply, Submodule.coe_zero] at hx
  have hmem : (x : V) ∈ LinearMap.ker t ⊓ infDivisibleSubmodule t :=
    ⟨LinearMap.mem_ker.mpr hx, x.2⟩
  rw [ker_inf_infDivisibleSubmodule_eq_bot t, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- In a left Noetherian `R`-module `V` over a ring `R`, the restricted endomorphism
`infDivisibleEndo t` is surjective. -/
theorem surjective_infDivisibleEndo (t : V →ₗ[R] V) :
    Function.Surjective (infDivisibleEndo t) := by
  obtain ⟨n₀, hn₀⟩ := exists_ker_pow_eq_of_isNoetherian t
  intro y
  have hy := (mem_infDivisibleSubmodule_iff t).mp y.2
  obtain ⟨u₀, hu₀⟩ := hy (n₀ + 1)
  have hw_mem : (t ^ n₀) u₀ ∈ infDivisibleSubmodule t := by
    rw [mem_infDivisibleSubmodule_iff]
    intro m
    obtain ⟨um, hum⟩ := hy (n₀ + m + 1)
    have hdiff : u₀ - (t ^ m) um ∈ LinearMap.ker (t ^ (n₀ + 1)) := by
      rw [LinearMap.mem_ker, map_sub, hu₀, ← mul_apply_eq_comp (t ^ (n₀ + 1)) (t ^ m), ← pow_add]
      have hadd : n₀ + 1 + m = n₀ + m + 1 := by omega
      rw [hadd, hum, sub_self]
    rw [hn₀ 1, LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff
    refine ⟨(t ^ n₀) um, ?_⟩
    rw [← mul_apply_eq_comp (t ^ m) (t ^ n₀), ← pow_add, add_comm, pow_add, mul_apply_eq_comp,
      ← hdiff]
  refine ⟨⟨(t ^ n₀) u₀, hw_mem⟩, Subtype.ext ?_⟩
  rw [coe_infDivisibleEndo_apply, ← mul_apply_eq_comp t (t ^ n₀), ← pow_succ', hu₀]

/-- In a left Noetherian `R`-module `V` over a ring `R`, the restriction of `t` to
`infDivisibleSubmodule t` is an `R`-linear automorphism. -/
@[expose] noncomputable def infDivisibleEndoEquiv (t : V →ₗ[R] V) :
    infDivisibleSubmodule t ≃ₗ[R] infDivisibleSubmodule t :=
  LinearEquiv.ofBijective (infDivisibleEndo t)
    ⟨injective_infDivisibleEndo t, surjective_infDivisibleEndo t⟩

/-- Explicit definitional unfolding of `PaperLib.LinearMap.infDivisibleEndoEquiv`. -/
theorem infDivisibleEndoEquiv_def (t : V →ₗ[R] V) :
    infDivisibleEndoEquiv t =
      LinearEquiv.ofBijective (infDivisibleEndo t)
        ⟨injective_infDivisibleEndo t, surjective_infDivisibleEndo t⟩ :=
  rfl

/-- Applying `infDivisibleEndoEquiv t` agrees with applying `infDivisibleEndo t`. -/
@[simp, grind =]
theorem infDivisibleEndoEquiv_apply (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    infDivisibleEndoEquiv t x = infDivisibleEndo t x :=
  rfl

/-- `(infDivisibleEndoEquiv t).symm` is a left inverse to `infDivisibleEndo t`. -/
@[simp, grind =]
theorem infDivisibleEndoEquiv_symm_apply (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    (infDivisibleEndoEquiv t).symm (infDivisibleEndo t x) = x :=
  (infDivisibleEndoEquiv t).symm_apply_apply x

/-- Applying `infDivisibleEndoEquiv t` to `x : infDivisibleSubmodule t` coerces to `t x` in `V`.
-/
@[grind =]
theorem coe_infDivisibleEndoEquiv_apply (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    ((infDivisibleEndoEquiv t x : infDivisibleSubmodule t) : V) = t x :=
  rfl

/-- Applying `t` to the coercion of `(infDivisibleEndoEquiv t).symm x` recovers `(x : V)`. -/
@[simp, grind =]
theorem apply_coe_infDivisibleEndoEquiv_symm_apply (t : V →ₗ[R] V)
    (x : infDivisibleSubmodule t) : t ((infDivisibleEndoEquiv t).symm x : V) = x := by
  rw [← coe_infDivisibleEndoEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Applying the `k`-th iterate `infDivisibleEndoEquiv t ^ k` coerces to `(t ^ k) x` in `V`. -/
@[simp, grind =]
theorem coe_infDivisibleEndoEquiv_pow_apply (t : V →ₗ[R] V) (k : ℕ)
    (x : infDivisibleSubmodule t) :
    (((infDivisibleEndoEquiv t ^ k) x : infDivisibleSubmodule t) : V) = (t ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      coe_infDivisibleEndoEquiv_apply, ih]

/-- Iterating `(infDivisibleEndoEquiv t).symm` on `x ∈ infDivisibleSubmodule t` produces a
compatible inverse `t`-divisible sequence. -/
theorem invDivisibleSeq_mem (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    (fun n : ℕ ↦ ((((infDivisibleEndoEquiv t).symm ^ n) x : infDivisibleSubmodule t) : V)) ∈
      invDivisibleSystem t := by
  rw [mem_invDivisibleSystem_iff]
  intro n
  rw [pow_succ', mul_apply_eq_comp, apply_coe_infDivisibleEndoEquiv_symm_apply]

/-- For a left Noetherian `R`-module `V` over a ring `R` and `t : V →ₗ[R] V`, zero-term evaluation
gives a canonical `R`-linear isomorphism `invDivisibleSystem t ≃ₗ[R] infDivisibleSubmodule t`. -/
@[expose] noncomputable def invDivisibleEvalZeroEquiv (t : V →ₗ[R] V) :
    invDivisibleSystem t ≃ₗ[R] infDivisibleSubmodule t :=
  LinearEquiv.ofLinearMap (invDivisibleEvalZero t)
    { toFun := fun x ↦
        ⟨fun n ↦ ((((infDivisibleEndoEquiv t).symm ^ n) x : infDivisibleSubmodule t) : V),
          invDivisibleSeq_mem t x⟩
      map_add' := fun x y ↦ by ext n; simp [map_add]
      map_smul' := fun r x ↦ by ext n; simp [map_smul] }
    (by ext x; simp)
    (by
      ext m n
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        LinearMap.id_coe, id_eq]
      have h_eq : (((infDivisibleEndoEquiv t).symm ^ n) (invDivisibleEvalZero t m) :
          infDivisibleSubmodule t) =
          ⟨m.1 n, invDivisibleSystem_apply_mem_infDivisibleSubmodule m n⟩ := by
        apply (infDivisibleEndoEquiv t ^ n).injective
        have h1 : (infDivisibleEndoEquiv t ^ n)
            (((infDivisibleEndoEquiv t).symm ^ n) (invDivisibleEvalZero t m)) =
              invDivisibleEvalZero t m := by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
              LinearEquiv.apply_symm_apply, ih]
        rw [h1]
        ext
        simpa using (invDivisibleSystem_pow_apply m.2 0 n).symm
      exact congrArg Subtype.val h_eq)

/-- The underlying `R`-linear map of `invDivisibleEvalZeroEquiv t` is
`invDivisibleEvalZero t`. -/
theorem invDivisibleEvalZeroEquiv_def (t : V →ₗ[R] V) :
    (invDivisibleEvalZeroEquiv t).toLinearMap = invDivisibleEvalZero t :=
  rfl

/-- Applying `invDivisibleEvalZeroEquiv t` agrees with applying `invDivisibleEvalZero t`. -/
@[simp, grind =]
theorem invDivisibleEvalZeroEquiv_apply (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    invDivisibleEvalZeroEquiv t m = invDivisibleEvalZero t m :=
  rfl

/-- Applying `invDivisibleEvalZeroEquiv t` to a compatible inverse system `m` coerces to `m.1 0` in
`V`. -/
@[grind =]
theorem coe_invDivisibleEvalZeroEquiv_apply (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    ((invDivisibleEvalZeroEquiv t m : infDivisibleSubmodule t) : V) = m.1 0 :=
  rfl

/-- The `n`-th coordinate of `(invDivisibleEvalZeroEquiv t).symm x` is
`(((infDivisibleEndoEquiv t).symm ^ n) x : V)`. -/
@[simp, grind =]
theorem invDivisibleEvalZeroEquiv_symm_apply_coe (t : V →ₗ[R] V) (x : infDivisibleSubmodule t)
    (n : ℕ) :
    ((invDivisibleEvalZeroEquiv t).symm x).1 n =
      ((((infDivisibleEndoEquiv t).symm ^ n) x : infDivisibleSubmodule t) : V) :=
  rfl

end IsNoetherian

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Over a commutative ring `R`, the `R`-linear defect map on `LaurentPolynomial R →ₗ[R] V`
measuring failure of `t`-equivariance on the Laurent monomials `T z`. -/
@[expose] noncomputable def laurentEquivariantDefect (t : V →ₗ[R] V) :
    (LaurentPolynomial R →ₗ[R] V) →ₗ[R] (ℤ → V) :=
  LinearMap.pi fun z ↦
    LinearMap.applyₗ (LaurentPolynomial.T (z + 1) : LaurentPolynomial R) -
      t.comp (LinearMap.applyₗ (LaurentPolynomial.T z : LaurentPolynomial R))

/-- Explicit definitional unfolding of `PaperLib.LinearMap.laurentEquivariantDefect`. -/
theorem laurentEquivariantDefect_def (t : V →ₗ[R] V) :
    laurentEquivariantDefect t =
      LinearMap.pi fun z ↦
        LinearMap.applyₗ (LaurentPolynomial.T (z + 1) : LaurentPolynomial R) -
          t.comp (LinearMap.applyₗ (LaurentPolynomial.T z : LaurentPolynomial R)) :=
  rfl

/-- Coordinatewise evaluation of `laurentEquivariantDefect t` at `f` and `z : ℤ`. -/
@[simp, grind =]
theorem laurentEquivariantDefect_apply (t : V →ₗ[R] V) (f : LaurentPolynomial R →ₗ[R] V) (z : ℤ) :
    laurentEquivariantDefect t f z =
      f (LaurentPolynomial.T (z + 1) : LaurentPolynomial R) -
        t (f (LaurentPolynomial.T z : LaurentPolynomial R)) :=
  rfl

/-- Over a commutative ring `R`, the `R`-submodule of `R`-linear maps
`f : LaurentPolynomial R →ₗ[R] V` satisfying `f (T (z + 1)) = t (f (T z))` for all `z : ℤ`. -/
@[expose] noncomputable def laurentEquivariantHom (t : V →ₗ[R] V) :
    Submodule R (LaurentPolynomial R →ₗ[R] V) :=
  LinearMap.ker (laurentEquivariantDefect t)

/-- Explicit definitional unfolding of `PaperLib.LinearMap.laurentEquivariantHom`. -/
theorem laurentEquivariantHom_def (t : V →ₗ[R] V) :
    laurentEquivariantHom t = LinearMap.ker (laurentEquivariantDefect t) :=
  rfl

/-- An `R`-linear map `f : LaurentPolynomial R →ₗ[R] V` lies in `laurentEquivariantHom t` if and
only if `f (T (z + 1)) = t (f (T z))` for every `z : ℤ`. -/
@[grind =]
theorem mem_laurentEquivariantHom_iff (t : V →ₗ[R] V) {f : LaurentPolynomial R →ₗ[R] V} :
    f ∈ laurentEquivariantHom t ↔
      ∀ z : ℤ, f (LaurentPolynomial.T (z + 1) : LaurentPolynomial R) =
        t (f (LaurentPolynomial.T z : LaurentPolynomial R)) := by
  simp [laurentEquivariantHom, funext_iff, sub_eq_zero]

/-- Evaluating `f ∈ laurentEquivariantHom t` at non-positive powers `T (-n)` defines a compatible
inverse `t`-divisible sequence. -/
theorem laurentEquivariantHom_restrictNeg_mem (t : V →ₗ[R] V) (f : laurentEquivariantHom t) :
    (fun n : ℕ ↦ f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial R)) ∈
      invDivisibleSystem t :=
  restrictNeg_mem_invDivisibleSystem (t := t) (g := fun z ↦ f.1 (LaurentPolynomial.T z))
    ((mem_laurentEquivariantHom_iff t).mp f.2)

/-- Any `f ∈ laurentEquivariantHom t` satisfies `f (T k) = (t ^ k) (f (T 0))` for all `k : ℕ`. -/
theorem laurentEquivariantHom_apply_T_ofNat (t : V →ₗ[R] V) (f : laurentEquivariantHom t)
    (k : ℕ) :
    f.1 (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial R) =
      (t ^ k) (f.1 (LaurentPolynomial.T 0 : LaurentPolynomial R)) :=
  apply_natCast_of_add_one (t := t) (g := fun z ↦ f.1 (LaurentPolynomial.T z))
    ((mem_laurentEquivariantHom_iff t).mp f.2) k

variable (R) in
/-- Given a sequence `g : ℤ → V`, the `R`-linear map `LaurentPolynomial R →ₗ[R] V` sending the
Laurent monomial basis element `T z` to `g z`. -/
@[expose] noncomputable def laurentHomOfIntSeq (g : ℤ → V) : LaurentPolynomial R →ₗ[R] V :=
  (AddMonoidAlgebra.basis ℤ R).constr R g

variable (R) in
/-- Explicit definitional unfolding of `PaperLib.LinearMap.laurentHomOfIntSeq`. -/
theorem laurentHomOfIntSeq_def (g : ℤ → V) :
    laurentHomOfIntSeq R g = (AddMonoidAlgebra.basis ℤ R).constr R g :=
  rfl

/-- Evaluating `PaperLib.LinearMap.laurentHomOfIntSeq R g` on the Laurent monomial `T z` yields
`g z`. -/
@[simp, grind =]
theorem laurentHomOfIntSeq_T (g : ℤ → V) (z : ℤ) :
    laurentHomOfIntSeq R g (LaurentPolynomial.T z : LaurentPolynomial R) = g z :=
  (AddMonoidAlgebra.basis ℤ R).constr_basis R g z

/-- Two `R`-linear maps `LaurentPolynomial R →ₗ[R] V` are equal if they agree on every Laurent
monomial `T z` (`z : ℤ`). -/
theorem laurentHom_ext {f₁ f₂ : LaurentPolynomial R →ₗ[R] V}
    (h : ∀ z : ℤ, f₁ (LaurentPolynomial.T z : LaurentPolynomial R) =
      f₂ (LaurentPolynomial.T z : LaurentPolynomial R)) : f₁ = f₂ :=
  (AddMonoidAlgebra.basis ℤ R).ext h

variable (R) in
/-- The `R`-linear map `(ℤ → V) →ₗ[R] (LaurentPolynomial R →ₗ[R] V)` induced by
`PaperLib.LinearMap.laurentHomOfIntSeq`. -/
@[expose] noncomputable def laurentHomOfIntSeqLinearMap :
    (ℤ → V) →ₗ[R] (LaurentPolynomial R →ₗ[R] V) :=
  ((AddMonoidAlgebra.basis ℤ R).constr R).toLinearMap

variable (R) in
/-- Explicit definitional unfolding of `PaperLib.LinearMap.laurentHomOfIntSeqLinearMap`. -/
theorem laurentHomOfIntSeqLinearMap_def :
    (laurentHomOfIntSeqLinearMap R : (ℤ → V) →ₗ[R] (LaurentPolynomial R →ₗ[R] V)) =
      ((AddMonoidAlgebra.basis ℤ R).constr R).toLinearMap :=
  rfl

/-- Applying `PaperLib.LinearMap.laurentHomOfIntSeqLinearMap R` to `g` yields
`PaperLib.LinearMap.laurentHomOfIntSeq R g`. -/
@[simp, grind =]
theorem laurentHomOfIntSeqLinearMap_apply (g : ℤ → V) :
    laurentHomOfIntSeqLinearMap R g = laurentHomOfIntSeq R g :=
  rfl

/-- Over a commutative ring `R`, restricting `t`-equivariant `R`-linear maps
`LaurentPolynomial R →ₗ[R] V` to non-positive powers `T (-n)` yields a canonical `R`-linear
isomorphism `laurentEquivariantHom t ≃ₗ[R] invDivisibleSystem t`. -/
@[expose] noncomputable def laurentEquivariantHomEquiv (t : V →ₗ[R] V) :
    laurentEquivariantHom t ≃ₗ[R] invDivisibleSystem t :=
  LinearEquiv.ofLinearMap
    { toFun := fun f ↦ ⟨fun n ↦ f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial R),
        laurentEquivariantHom_restrictNeg_mem t f⟩
      map_add' := fun f g ↦ by ext n; simp
      map_smul' := fun r f ↦ by ext n; simp }
    (LinearMap.codRestrict (laurentEquivariantHom t)
      ((laurentHomOfIntSeqLinearMap R).comp (intSeqOfInvDivisibleSystemLinearMap t))
      fun m ↦ by
        rw [mem_laurentEquivariantHom_iff]
        intro z
        simp [intSeqOfInvDivisibleSystem_add_one])
    (by ext m n; simp)
    (by
      ext f : 1
      apply Subtype.ext
      refine laurentHom_ext fun z ↦ ?_
      simpa using intSeqOfInvDivisibleSystem_restrictNeg (t := t)
        (g := fun z ↦ f.1 (LaurentPolynomial.T z))
        ((mem_laurentEquivariantHom_iff t).mp f.2) z)

/-- Explicit formula for the underlying function of `laurentEquivariantHomEquiv t`. -/
theorem laurentEquivariantHomEquiv_def (t : V →ₗ[R] V) :
    ⇑(laurentEquivariantHomEquiv t) =
      fun f ↦ ⟨fun n ↦ f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial R),
        laurentEquivariantHom_restrictNeg_mem t f⟩ :=
  rfl

/-- The `n`-th coordinate of `laurentEquivariantHomEquiv t f` is `f (T (-n))`. -/
@[simp, grind =]
theorem laurentEquivariantHomEquiv_apply_coe (t : V →ₗ[R] V) (f : laurentEquivariantHom t)
    (n : ℕ) :
    (laurentEquivariantHomEquiv t f).1 n =
      f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial R) :=
  rfl

/-- The underlying `R`-linear map of `(laurentEquivariantHomEquiv t).symm m` is
`PaperLib.LinearMap.laurentHomOfIntSeq R (intSeqOfInvDivisibleSystem t m)`. -/
@[simp, grind =]
theorem coe_laurentEquivariantHomEquiv_symm_apply (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    (((laurentEquivariantHomEquiv t).symm m : laurentEquivariantHom t) :
        LaurentPolynomial R →ₗ[R] V) =
      laurentHomOfIntSeq R (intSeqOfInvDivisibleSystem t m) :=
  rfl

/-- Over a commutative ring `R`, the `R`-linear defect map on `LaurentPolynomial ℤ →ₗ[ℤ] V`
measuring failure of `t`-equivariance on the integral Laurent monomials `T z`. -/
@[expose] noncomputable def intLaurentEquivariantDefect (t : V →ₗ[R] V) :
    (LaurentPolynomial ℤ →ₗ[ℤ] V) →ₗ[R] (ℤ → V) :=
  LinearMap.pi fun z ↦
    { toFun := fun f ↦ f (LaurentPolynomial.T (z + 1) : LaurentPolynomial ℤ) -
        t (f (LaurentPolynomial.T z : LaurentPolynomial ℤ))
      map_add' := fun f g ↦ by simp [sub_add_sub_comm]
      map_smul' := fun r f ↦ by simp [smul_sub] }

/-- Explicit formula for the underlying function of `intLaurentEquivariantDefect t`. -/
theorem intLaurentEquivariantDefect_def (t : V →ₗ[R] V) :
    ⇑(intLaurentEquivariantDefect t) =
      fun (f : LaurentPolynomial ℤ →ₗ[ℤ] V) (z : ℤ) ↦
        f (LaurentPolynomial.T (z + 1) : LaurentPolynomial ℤ) -
          t (f (LaurentPolynomial.T z : LaurentPolynomial ℤ)) :=
  rfl

/-- Coordinatewise evaluation of `intLaurentEquivariantDefect t` at `f` and `z : ℤ`. -/
@[simp, grind =]
theorem intLaurentEquivariantDefect_apply (t : V →ₗ[R] V) (f : LaurentPolynomial ℤ →ₗ[ℤ] V)
    (z : ℤ) :
    intLaurentEquivariantDefect t f z =
      f (LaurentPolynomial.T (z + 1) : LaurentPolynomial ℤ) -
        t (f (LaurentPolynomial.T z : LaurentPolynomial ℤ)) :=
  rfl

/-- Over a commutative ring `R`, the `R`-submodule of `ℤ`-linear maps
`f : LaurentPolynomial ℤ →ₗ[ℤ] V` satisfying `f (T (z + 1)) = t (f (T z))` for all `z : ℤ`. -/
@[expose] noncomputable def intLaurentEquivariantHom (t : V →ₗ[R] V) :
    Submodule R (LaurentPolynomial ℤ →ₗ[ℤ] V) :=
  LinearMap.ker (intLaurentEquivariantDefect t)

/-- Explicit definitional unfolding of `PaperLib.LinearMap.intLaurentEquivariantHom`. -/
theorem intLaurentEquivariantHom_def (t : V →ₗ[R] V) :
    intLaurentEquivariantHom t = LinearMap.ker (intLaurentEquivariantDefect t) :=
  rfl

/-- A `ℤ`-linear map `f : LaurentPolynomial ℤ →ₗ[ℤ] V` lies in `intLaurentEquivariantHom t` if
and only if `f (T (z + 1)) = t (f (T z))` for every `z : ℤ`. -/
@[grind =]
theorem mem_intLaurentEquivariantHom_iff (t : V →ₗ[R] V) {f : LaurentPolynomial ℤ →ₗ[ℤ] V} :
    f ∈ intLaurentEquivariantHom t ↔
      ∀ z : ℤ, f (LaurentPolynomial.T (z + 1) : LaurentPolynomial ℤ) =
        t (f (LaurentPolynomial.T z : LaurentPolynomial ℤ)) := by
  simp [intLaurentEquivariantHom, funext_iff, sub_eq_zero]

variable (R) in
/-- The `R`-linear map `(ℤ → V) →ₗ[R] (LaurentPolynomial ℤ →ₗ[ℤ] V)` sending `g` to
`PaperLib.LinearMap.laurentHomOfIntSeq ℤ g`. -/
@[expose] noncomputable def intLaurentHomOfIntSeqLinearMap :
    (ℤ → V) →ₗ[R] (LaurentPolynomial ℤ →ₗ[ℤ] V) where
  toFun := laurentHomOfIntSeq ℤ
  map_add' g₁ g₂ := laurentHom_ext fun z ↦ by simp
  map_smul' r g := laurentHom_ext fun z ↦ by simp

variable (R) in
/-- The underlying function of `PaperLib.LinearMap.intLaurentHomOfIntSeqLinearMap R` is
`PaperLib.LinearMap.laurentHomOfIntSeq ℤ`. -/
theorem intLaurentHomOfIntSeqLinearMap_def :
    ⇑(intLaurentHomOfIntSeqLinearMap R : (ℤ → V) →ₗ[R] (LaurentPolynomial ℤ →ₗ[ℤ] V)) =
      laurentHomOfIntSeq ℤ :=
  rfl

/-- Applying `PaperLib.LinearMap.intLaurentHomOfIntSeqLinearMap R` to `g` yields
`PaperLib.LinearMap.laurentHomOfIntSeq ℤ g`. -/
@[simp, grind =]
theorem intLaurentHomOfIntSeqLinearMap_apply (g : ℤ → V) :
    intLaurentHomOfIntSeqLinearMap R g = laurentHomOfIntSeq ℤ g :=
  rfl

/-- Evaluating `f ∈ intLaurentEquivariantHom t` at non-positive powers `T (-n)` defines a
compatible inverse `t`-divisible sequence. -/
theorem intLaurentEquivariantHom_restrictNeg_mem (t : V →ₗ[R] V)
    (f : intLaurentEquivariantHom t) :
    (fun n : ℕ ↦ f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℤ)) ∈
      invDivisibleSystem t :=
  restrictNeg_mem_invDivisibleSystem (t := t) (g := fun z ↦ f.1 (LaurentPolynomial.T z))
    ((mem_intLaurentEquivariantHom_iff t).mp f.2)

/-- Any `f ∈ intLaurentEquivariantHom t` satisfies `f (T k) = (t ^ k) (f (T 0))` for all
`k : ℕ`. -/
theorem intLaurentEquivariantHom_apply_T_ofNat (t : V →ₗ[R] V) (f : intLaurentEquivariantHom t)
    (k : ℕ) :
    f.1 (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial ℤ) =
      (t ^ k) (f.1 (LaurentPolynomial.T 0 : LaurentPolynomial ℤ)) :=
  apply_natCast_of_add_one (t := t) (g := fun z ↦ f.1 (LaurentPolynomial.T z))
    ((mem_intLaurentEquivariantHom_iff t).mp f.2) k

/-- Over a commutative ring `R`, restricting `t`-equivariant `ℤ`-linear maps
`LaurentPolynomial ℤ →ₗ[ℤ] V` to non-positive powers `T (-n)` yields a canonical `R`-linear
isomorphism `intLaurentEquivariantHom t ≃ₗ[R] invDivisibleSystem t`. -/
@[expose] noncomputable def intLaurentEquivariantHomEquiv (t : V →ₗ[R] V) :
    intLaurentEquivariantHom t ≃ₗ[R] invDivisibleSystem t :=
  LinearEquiv.ofLinearMap
    { toFun := fun f ↦ ⟨fun n ↦ f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℤ),
        intLaurentEquivariantHom_restrictNeg_mem t f⟩
      map_add' := fun f g ↦ by ext n; simp
      map_smul' := fun r f ↦ by ext n; simp }
    (LinearMap.codRestrict (intLaurentEquivariantHom t)
      ((intLaurentHomOfIntSeqLinearMap R).comp (intSeqOfInvDivisibleSystemLinearMap t))
      fun m ↦ by
        rw [mem_intLaurentEquivariantHom_iff]
        intro z
        simp [intSeqOfInvDivisibleSystem_add_one])
    (by ext m n; simp)
    (by
      ext f : 1
      apply Subtype.ext
      refine laurentHom_ext fun z ↦ ?_
      simpa using intSeqOfInvDivisibleSystem_restrictNeg (t := t)
        (g := fun z ↦ f.1 (LaurentPolynomial.T z))
        ((mem_intLaurentEquivariantHom_iff t).mp f.2) z)

/-- Explicit formula for the underlying function of `intLaurentEquivariantHomEquiv t`. -/
theorem intLaurentEquivariantHomEquiv_def (t : V →ₗ[R] V) :
    ⇑(intLaurentEquivariantHomEquiv t) =
      fun f ↦ ⟨fun n ↦ f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℤ),
        intLaurentEquivariantHom_restrictNeg_mem t f⟩ :=
  rfl

/-- The `n`-th coordinate of `intLaurentEquivariantHomEquiv t f` is `f (T (-n))`. -/
@[simp, grind =]
theorem intLaurentEquivariantHomEquiv_apply_coe (t : V →ₗ[R] V) (f : intLaurentEquivariantHom t)
    (n : ℕ) :
    (intLaurentEquivariantHomEquiv t f).1 n =
      f.1 (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℤ) :=
  rfl

/-- The underlying `ℤ`-linear map of `(intLaurentEquivariantHomEquiv t).symm m` is
`PaperLib.LinearMap.laurentHomOfIntSeq ℤ (intSeqOfInvDivisibleSystem t m)`. -/
@[simp, grind =]
theorem coe_intLaurentEquivariantHomEquiv_symm_apply (t : V →ₗ[R] V) (m : invDivisibleSystem t) :
    (((intLaurentEquivariantHomEquiv t).symm m : intLaurentEquivariantHom t) :
        LaurentPolynomial ℤ →ₗ[ℤ] V) =
      laurentHomOfIntSeq ℤ (intSeqOfInvDivisibleSystem t m) :=
  rfl

end CommRing

section CommRingIsNoetherian

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [IsNoetherian R V]

/-- Over a commutative ring `R` and a Noetherian `R`-module `V`, evaluation at `1 = T 0` defines a
canonical `R`-linear isomorphism `laurentEquivariantHom t ≃ₗ[R] infDivisibleSubmodule t`. -/
@[expose] noncomputable def laurentEvalOneEquiv (t : V →ₗ[R] V) :
    laurentEquivariantHom t ≃ₗ[R] infDivisibleSubmodule t :=
  (laurentEquivariantHomEquiv t).trans (invDivisibleEvalZeroEquiv t)

/-- Explicit definitional unfolding of `PaperLib.LinearMap.laurentEvalOneEquiv`. -/
theorem laurentEvalOneEquiv_def (t : V →ₗ[R] V) :
    laurentEvalOneEquiv t = (laurentEquivariantHomEquiv t).trans (invDivisibleEvalZeroEquiv t) :=
  rfl

/-- Applying `laurentEvalOneEquiv t` to `f` coerces to `f (T 0)` in `V`. -/
@[simp, grind =]
theorem coe_laurentEvalOneEquiv_apply (t : V →ₗ[R] V) (f : laurentEquivariantHom t) :
    ((laurentEvalOneEquiv t f : infDivisibleSubmodule t) : V) =
      f.1 (LaurentPolynomial.T 0 : LaurentPolynomial R) :=
  rfl

/-- The underlying `R`-linear map of `(laurentEvalOneEquiv t).symm x` is obtained by extending the
compatible inverse system `(invDivisibleEvalZeroEquiv t).symm x` to `LaurentPolynomial R`. -/
@[simp, grind =]
theorem coe_laurentEvalOneEquiv_symm_apply (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    (((laurentEvalOneEquiv t).symm x : laurentEquivariantHom t) :
        LaurentPolynomial R →ₗ[R] V) =
      laurentHomOfIntSeq R (intSeqOfInvDivisibleSystem t ((invDivisibleEvalZeroEquiv t).symm x)) :=
  rfl

/-- Over a commutative ring `R` and a Noetherian `R`-module `V`, evaluation at `1 = T 0` defines a
canonical `R`-linear isomorphism `intLaurentEquivariantHom t ≃ₗ[R] infDivisibleSubmodule t`. -/
@[expose] noncomputable def intLaurentEvalOneEquiv (t : V →ₗ[R] V) :
    intLaurentEquivariantHom t ≃ₗ[R] infDivisibleSubmodule t :=
  (intLaurentEquivariantHomEquiv t).trans (invDivisibleEvalZeroEquiv t)

/-- Explicit definitional unfolding of `PaperLib.LinearMap.intLaurentEvalOneEquiv`. -/
theorem intLaurentEvalOneEquiv_def (t : V →ₗ[R] V) :
    intLaurentEvalOneEquiv t =
      (intLaurentEquivariantHomEquiv t).trans (invDivisibleEvalZeroEquiv t) :=
  rfl

/-- Applying `intLaurentEvalOneEquiv t` to `f` coerces to `f (T 0)` in `V`. -/
@[simp, grind =]
theorem coe_intLaurentEvalOneEquiv_apply (t : V →ₗ[R] V) (f : intLaurentEquivariantHom t) :
    ((intLaurentEvalOneEquiv t f : infDivisibleSubmodule t) : V) =
      f.1 (LaurentPolynomial.T 0 : LaurentPolynomial ℤ) :=
  rfl

/-- The underlying `ℤ`-linear map of `(intLaurentEvalOneEquiv t).symm x` is obtained by extending
the compatible inverse system `(invDivisibleEvalZeroEquiv t).symm x` to `LaurentPolynomial ℤ`. -/
@[simp, grind =]
theorem coe_intLaurentEvalOneEquiv_symm_apply (t : V →ₗ[R] V) (x : infDivisibleSubmodule t) :
    (((intLaurentEvalOneEquiv t).symm x : intLaurentEquivariantHom t) :
        LaurentPolynomial ℤ →ₗ[ℤ] V) =
      laurentHomOfIntSeq ℤ (intSeqOfInvDivisibleSystem t ((invDivisibleEvalZeroEquiv t).symm x)) :=
  rfl

end CommRingIsNoetherian

section Witnesses

/-- Non-vacuity witness for `PaperLib.LinearMap.infDivisibleSubmodule` on the nontrivial
`ℤ`-module `ℤ × ℤ` under the coordinate-swap endomorphism: the nonzero vector `(1, 0)` satisfies
`t (1, 0) ≠ (1, 0)` and belongs to `infDivisibleSubmodule t`. -/
theorem exists_mem_infDivisibleSubmodule_int_prod :
    ∃ (t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (v : ℤ × ℤ),
      v ≠ 0 ∧ t v ≠ 0 ∧ t v ≠ v ∧ v ∈ infDivisibleSubmodule t := by
  let e : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) := LinearEquiv.prodComm ℤ ℤ ℤ
  refine ⟨e.toLinearMap, (1, 0), by decide, by decide, by decide, ?_⟩
  rw [mem_infDivisibleSubmodule_iff]
  intro n
  refine ⟨(e.symm.toLinearMap ^ n) (1, 0), ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have hinv : e.toLinearMap (e.symm.toLinearMap (1, 0)) = (1, 0) := e.apply_symm_apply (1, 0)
    simpa [hinv] using ih

/-- Non-vacuity witness for `PaperLib.LinearMap.invDivisibleSystem` on `ℤ × ℤ`: under the
coordinate-swap endomorphism `t`, the alternating sequence `n ↦ (t ^ n) (1, 0)` is a non-constant,
nonzero compatible inverse `t`-divisible system. -/
theorem exists_mem_invDivisibleSystem_int_prod :
    ∃ (t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (m : ℕ → ℤ × ℤ),
      m 0 ≠ 0 ∧ m 1 ≠ m 0 ∧ m ∈ invDivisibleSystem t := by
  let t : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  refine ⟨t, fun n ↦ (t ^ n) (1, 0), by decide, by decide, ?_⟩
  rw [mem_invDivisibleSystem_iff]
  intro n
  have h2 : ∀ x : ℤ × ℤ, t (t x) = x := fun _ ↦ rfl
  rw [pow_succ', mul_apply_eq_comp, h2]

/-- The element `1 : ℤ` is not infinitely divisible by `2 • LinearMap.id` in `ℤ`. -/
theorem not_mem_infDivisibleSubmodule_two_smul_one :
    (1 : ℤ) ∉ infDivisibleSubmodule ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  rw [mem_infDivisibleSubmodule_iff]
  intro h
  obtain ⟨w, hw⟩ := h 1
  simp only [pow_one, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hw
  omega

/-- Non-tautology witness for `PaperLib.LinearMap.infDivisibleSubmodule` on the nontrivial module
`ℤ`. -/
theorem exists_not_mem_infDivisibleSubmodule_int :
    ∃ (t : ℤ →ₗ[ℤ] ℤ) (v : ℤ), v ∉ infDivisibleSubmodule t :=
  ⟨(2 : ℤ) • LinearMap.id, 1, not_mem_infDivisibleSubmodule_two_smul_one⟩

/-- Non-tautology witness for `PaperLib.LinearMap.invDivisibleSystem` on the nontrivial module `ℤ`.
-/
theorem exists_not_mem_invDivisibleSystem_int :
    ∃ (t : ℤ →ₗ[ℤ] ℤ) (m : ℕ → ℤ), m ∉ invDivisibleSystem t := by
  refine ⟨(2 : ℤ) • LinearMap.id, fun _ ↦ 1, ?_⟩
  rw [mem_invDivisibleSystem_iff]
  intro h
  have h0 := h 0
  simp at h0

end Witnesses

end LinearMap

end PaperLib
