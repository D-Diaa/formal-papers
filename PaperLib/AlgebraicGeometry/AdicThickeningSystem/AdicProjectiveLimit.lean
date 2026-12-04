module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Adic Projective Limits and Successive-Approximation Finiteness

For a semiring `R` and an inverse system `(M n, θ n)_{n ≥ 0}` of `R`-modules, we construct
composite transition maps `IsAdicComplete.θLE`, the projective limit submodule
`IsAdicComplete.adicProjectiveLimit θ : Submodule R (∀ n : ℕ, M n)`, canonical projections
`IsAdicComplete.adicProjectiveLimitProj`, and functorial maps
`IsAdicComplete.adicProjectiveLimitMap`. Over an `I`-adically complete commutative ring `R`, when
`I ^ (n + 1) • ⊤ = ⊥` on `M n` and `θ n` is surjective with kernel `I ^ (n + 1) • ⊤`, successive
approximation lifts level-`0` generating families to `adicProjectiveLimit θ`, computes
`LinearMap.ker (adicProjectiveLimitProj θ n) = I ^ (n + 1) • ⊤` when `I` is finitely generated and
`M 0` is finite, and compares `adicProjectiveLimit θ` with `I`-adically complete modules.

## Main declarations
* `IsAdicComplete`: `θLE`, `θLE_succ_of_le`, `adicProjectiveLimit`, `adicProjectiveLimitProj`,
  `adicProjectiveLimitMap`, `θLE_surjective`, `ker_θLE`, `adicProjectiveLimitProj_surjective`,
  `adicProjectiveLimit_surjective_of_proj_zero_surjective`,
  `exists_fin_surjective_adicProjectiveLimit`, `finite_adicProjectiveLimit`,
  `ker_adicProjectiveLimitProj`, `adicProjectiveLimitQuotEquiv`,
  `equivAdicProjectiveLimitOfComplete`, `completeEquivAdicProjectiveLimitFactorPow`,
  `nontrivial_adicProjectiveLimit_factorPow`.
-/

public section

open Pointwise

namespace IsAdicComplete

section Semiring
variable {R : Type*} [Semiring R] {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)] [∀ n, Module R (M n)]

private def castLinear {m n : ℕ} (h : m = n) : M n →ₗ[R] M m where
  toFun x := h ▸ x
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

/-- The composite transition map `M n →ₗ[R] M m` (`m ≤ n`) of an inverse system `(M n, θ n)`. -/
def θLE (θ : ∀ n, M (n + 1) →ₗ[R] M n) : ∀ {m n : ℕ}, m ≤ n → (M n →ₗ[R] M m)
  | _, 0, _ => castLinear (by omega)
  | m, n + 1, _ => if h' : m ≤ n then (θLE θ h').comp (θ n) else castLinear (by omega)

@[simp, grind =]
theorem θLE_refl (θ : ∀ n, M (n + 1) →ₗ[R] M n) (m : ℕ) : θLE θ (le_refl m) = LinearMap.id := by
  cases m with
  | zero => ext x; rfl
  | succ m =>
    have hm : ¬ m + 1 ≤ m := by omega
    ext x; simp [θLE, hm, castLinear]

/-- Stepping the upper index of `θLE` precomposes with the one-step transition `θ n`. -/
theorem θLE_succ_of_le (θ : ∀ n, M (n + 1) →ₗ[R] M n) {m n : ℕ} (h : m ≤ n) :
    θLE θ (Nat.le_succ_of_le h) = (θLE θ h).comp (θ n) := by
  rw [θLE, dite_eq_left_of_eq_true (eq_true h)]

/-- Explicit order-recursion characterization of `θLE`. -/
theorem θLE_def (θ : ∀ n, M (n + 1) →ₗ[R] M n) {m n : ℕ} (h : m ≤ n) :
    θLE θ h = Nat.leRecOn (motive := fun k ↦ M k →ₗ[R] M m) h
      (fun {k} ih ↦ ih.comp (θ k)) LinearMap.id := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [θLE_refl, Nat.leRecOn_self]
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [θLE_succ_of_le θ hmn, Nat.leRecOn_succ hmn, ih hmn]
    · obtain rfl : m = n + 1 := by omega
      rw [θLE_refl, Nat.leRecOn_self]

@[simp, grind =]
theorem θLE_self_succ (θ : ∀ n, M (n + 1) →ₗ[R] M n) (n : ℕ) : θLE θ (Nat.le_succ n) = θ n := by
  rw [θLE_succ_of_le θ (le_refl n), θLE_refl, LinearMap.id_comp]

@[simp, grind =]
theorem θLE_comp (θ : ∀ n, M (n + 1) →ₗ[R] M n) {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (θLE θ h₁).comp (θLE θ h₂) = θLE θ (h₁.trans h₂) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [θLE_succ_of_le θ hmn, ← LinearMap.comp_assoc, ih hmn, ← θLE_succ_of_le θ (h₁.trans hmn)]
    · obtain rfl : m = n + 1 := by omega
      simp

@[simp, grind =]
theorem θLE_comp_apply (θ : ∀ n, M (n + 1) →ₗ[R] M n) {k m n : ℕ}
    (h₁ : k ≤ m) (h₂ : m ≤ n) (x : M n) : θLE θ h₁ (θLE θ h₂ x) = θLE θ (h₁.trans h₂) x := by
  rw [← LinearMap.comp_apply, θLE_comp]

/-- Every composite transition `θLE θ h` (`m ≤ n`) in a surjective inverse system is surjective. -/
theorem θLE_surjective {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hSurj : ∀ n, Function.Surjective (θ n)) {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (θLE θ h) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    simpa using Function.surjective_id
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [θLE_succ_of_le θ hmn]; exact (ih hmn).comp (hSurj n)
    · obtain rfl : m = n + 1 := by omega
      simpa using Function.surjective_id

/-- Projective limit submodule `{ x : ∀ n, M n | ∀ n, θ n (x (n + 1)) = x n }` of `(M n, θ n)`. -/
def adicProjectiveLimit (θ : ∀ n, M (n + 1) →ₗ[R] M n) : Submodule R (∀ n : ℕ, M n) where
  carrier := { x | ∀ n : ℕ, θ n (x (n + 1)) = x n }
  add_mem' hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  zero_mem' n := by rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  smul_mem' r x hx n := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx n]

/-- Explicit carrier description of `adicProjectiveLimit`. -/
theorem adicProjectiveLimit_def (θ : ∀ n, M (n + 1) →ₗ[R] M n) :
    (adicProjectiveLimit θ : Set (∀ n : ℕ, M n)) = { x | ∀ n : ℕ, θ n (x (n + 1)) = x n } := by rfl

@[simp, grind =]
theorem mem_adicProjectiveLimit_iff (θ : ∀ n, M (n + 1) →ₗ[R] M n) (x : ∀ n : ℕ, M n) :
    x ∈ adicProjectiveLimit θ ↔ ∀ n : ℕ, θ n (x (n + 1)) = x n := by rfl

/-- The canonical `R`-linear projection from `adicProjectiveLimit θ` to the `n`-th level `M n`. -/
def adicProjectiveLimitProj (θ : ∀ n, M (n + 1) →ₗ[R] M n) (n : ℕ) :
    adicProjectiveLimit θ →ₗ[R] M n := (LinearMap.proj n).comp (adicProjectiveLimit θ).subtype

/-- Explicit unfolding of `adicProjectiveLimitProj`. -/
theorem adicProjectiveLimitProj_def (θ : ∀ n, M (n + 1) →ₗ[R] M n) (n : ℕ) :
    adicProjectiveLimitProj θ n = (LinearMap.proj n).comp (adicProjectiveLimit θ).subtype := by rfl

@[simp, grind =]
theorem adicProjectiveLimitProj_apply (θ : ∀ n, M (n + 1) →ₗ[R] M n)
    (n : ℕ) (x : adicProjectiveLimit θ) : adicProjectiveLimitProj θ n x = x.1 n := by rfl

@[simp, grind =]
theorem θ_adicProjectiveLimit_val (θ : ∀ n, M (n + 1) →ₗ[R] M n)
    (n : ℕ) (x : adicProjectiveLimit θ) : θ n (x.1 (n + 1)) = x.1 n := x.2 n

@[simp, grind =]
theorem θ_comp_adicProjectiveLimitProj (θ : ∀ n, M (n + 1) →ₗ[R] M n) (n : ℕ) :
    (θ n).comp (adicProjectiveLimitProj θ (n + 1)) = adicProjectiveLimitProj θ n := by
  ext x; exact x.2 n

/-- Compatibility of `adicProjectiveLimitProj` with the one-step transition `θ n`. -/
@[grind =]
theorem θ_adicProjectiveLimitProj_apply (θ : ∀ n, M (n + 1) →ₗ[R] M n)
    (n : ℕ) (x : adicProjectiveLimit θ) :
    θ n (adicProjectiveLimitProj θ (n + 1) x) = adicProjectiveLimitProj θ n x := by simp

/-- Compatibility of `adicProjectiveLimitProj` with composite transitions `θLE θ h` (`m ≤ n`). -/
theorem θLE_adicProjectiveLimitProj_apply (θ : ∀ n, M (n + 1) →ₗ[R] M n)
    {m n : ℕ} (h : m ≤ n) (x : adicProjectiveLimit θ) :
    θLE θ h (adicProjectiveLimitProj θ n x) = adicProjectiveLimitProj θ m x := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [θLE_succ_of_le θ hmn, LinearMap.comp_apply, θ_adicProjectiveLimitProj_apply, ih hmn]
    · obtain rfl : m = n + 1 := by omega
      simp

/-- Every projection `adicProjectiveLimitProj θ n` of a surjective inverse system is surjective. -/
theorem adicProjectiveLimitProj_surjective {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n)) (n : ℕ) :
    Function.Surjective (adicProjectiveLimitProj θ n) := by
  intro y
  let u : ∀ k : ℕ, M (n + k) := Nat.rec y (fun k uk ↦ Classical.choose (hSurj (n + k) uk))
  have hu_step : ∀ k : ℕ, θ (n + k) (u (k + 1)) = u k := fun k ↦
    Classical.choose_spec (hSurj (n + k) (u k))
  have hu_le : ∀ (k m : ℕ) (hm : m ≤ n),
      θLE θ (hm.trans (Nat.le_add_right n k)) (u k) = θLE θ hm y := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro m hm
      rw [θLE_succ_of_le θ (hm.trans (Nat.le_add_right n k)), LinearMap.comp_apply,
        hu_step k, ih m hm]
  let seq : ∀ m : ℕ, M m := fun m ↦ θLE θ (Nat.le_add_left m n) (u m)
  have hseq : seq ∈ adicProjectiveLimit θ := fun m ↦ by
    dsimp only [seq]
    calc
      θ m (θLE θ (Nat.le_add_left (m + 1) n) (u (m + 1)))
        = θLE θ ((Nat.le_succ m).trans (Nat.le_add_left (m + 1) n)) (u (m + 1)) := by
          rw [← θLE_self_succ θ m, θLE_comp_apply]
      _ = θLE θ ((Nat.le_add_left m n).trans (Nat.le_succ (n + m))) (u (m + 1)) := rfl
      _ = θLE θ (Nat.le_add_left m n) (θ (n + m) (u (m + 1))) := by
          rw [θLE_succ_of_le θ (Nat.le_add_left m n), LinearMap.comp_apply]
      _ = θLE θ (Nat.le_add_left m n) (u m) := by rw [hu_step m]
  refine ⟨⟨seq, hseq⟩, ?_⟩
  change θLE θ (Nat.le_add_left n n) (u n) = y
  simpa using hu_le n n (le_refl n)

section FunctorialMap
variable {N P : ℕ → Type*} [∀ n, AddCommMonoid (N n)] [∀ n, Module R (N n)]
  [∀ n, AddCommMonoid (P n)] [∀ n, Module R (P n)]

/-- The `R`-linear map `adicProjectiveLimit θ →ₗ[R] adicProjectiveLimit θ'` induced levelwise by a
transition-compatible family `f : ∀ n, M n →ₗ[R] N n`. -/
def adicProjectiveLimitMap {θ : ∀ n, M (n + 1) →ₗ[R] M n} {θ' : ∀ n, N (n + 1) →ₗ[R] N n}
    (f : ∀ n, M n →ₗ[R] N n) (hf : ∀ (n : ℕ) (x : M (n + 1)), θ' n (f (n + 1) x) = f n (θ n x)) :
    adicProjectiveLimit θ →ₗ[R] adicProjectiveLimit θ' :=
  LinearMap.codRestrict (adicProjectiveLimit θ')
    (LinearMap.pi fun n ↦ (f n).comp (adicProjectiveLimitProj θ n))
    (fun x ↦ (mem_adicProjectiveLimit_iff θ' _).mpr fun n ↦ by
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, adicProjectiveLimitProj_apply]
      rw [hf n (x.1 (n + 1)), x.2 n])

/-- Explicit unfolding of `adicProjectiveLimitMap` as a `LinearMap.codRestrict`. -/
theorem adicProjectiveLimitMap_def {θ : ∀ n, M (n + 1) →ₗ[R] M n} {θ' : ∀ n, N (n + 1) →ₗ[R] N n}
    (f : ∀ n, M n →ₗ[R] N n) (hf : ∀ (n : ℕ) (x : M (n + 1)), θ' n (f (n + 1) x) = f n (θ n x)) :
    adicProjectiveLimitMap f hf = LinearMap.codRestrict (adicProjectiveLimit θ')
      (LinearMap.pi fun n ↦ (f n).comp (adicProjectiveLimitProj θ n))
      (fun x ↦ (mem_adicProjectiveLimit_iff θ' _).mpr fun n ↦ by
        simp only [LinearMap.pi_apply, LinearMap.comp_apply, adicProjectiveLimitProj_apply]
        rw [hf n (x.1 (n + 1)), x.2 n]) := by rfl

@[simp, grind =]
theorem adicProjectiveLimitMap_apply_val
    {θ : ∀ n, M (n + 1) →ₗ[R] M n} {θ' : ∀ n, N (n + 1) →ₗ[R] N n} (f : ∀ n, M n →ₗ[R] N n)
    (hf : ∀ (n : ℕ) (x : M (n + 1)), θ' n (f (n + 1) x) = f n (θ n x))
    (x : adicProjectiveLimit θ) (n : ℕ) :
    (adicProjectiveLimitMap f hf x).1 n = f n (x.1 n) := by rfl

@[simp, grind =]
theorem adicProjectiveLimitProj_comp_adicProjectiveLimitMap
    {θ : ∀ n, M (n + 1) →ₗ[R] M n} {θ' : ∀ n, N (n + 1) →ₗ[R] N n} (f : ∀ n, M n →ₗ[R] N n)
    (hf : ∀ (n : ℕ) (x : M (n + 1)), θ' n (f (n + 1) x) = f n (θ n x)) (n : ℕ) :
    (adicProjectiveLimitProj θ' n).comp (adicProjectiveLimitMap f hf) =
      (f n).comp (adicProjectiveLimitProj θ n) := by ext x; rfl

/-- Evaluation of `adicProjectiveLimitProj θ' n` on `adicProjectiveLimitMap f hf x`. -/
@[grind =]
theorem adicProjectiveLimitProj_adicProjectiveLimitMap_apply
    {θ : ∀ n, M (n + 1) →ₗ[R] M n} {θ' : ∀ n, N (n + 1) →ₗ[R] N n} (f : ∀ n, M n →ₗ[R] N n)
    (hf : ∀ (n : ℕ) (x : M (n + 1)), θ' n (f (n + 1) x) = f n (θ n x))
    (n : ℕ) (x : adicProjectiveLimit θ) :
    adicProjectiveLimitProj θ' n (adicProjectiveLimitMap f hf x) =
      f n (adicProjectiveLimitProj θ n x) := by rfl

@[simp, grind =]
theorem adicProjectiveLimitMap_id (θ : ∀ n, M (n + 1) →ₗ[R] M n) :
    adicProjectiveLimitMap (θ := θ) (θ' := θ) (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl) =
      LinearMap.id := by ext x n; rfl

/-- Composition of compatible families induces the composite of their `adicProjectiveLimitMap`s. -/
theorem adicProjectiveLimitMap_comp {θ : ∀ n, M (n + 1) →ₗ[R] M n} {θ' : ∀ n, N (n + 1) →ₗ[R] N n}
    {θ'' : ∀ n, P (n + 1) →ₗ[R] P n} (g : ∀ n, N n →ₗ[R] P n)
    (hg : ∀ (n : ℕ) (y : N (n + 1)), θ'' n (g (n + 1) y) = g n (θ' n y)) (f : ∀ n, M n →ₗ[R] N n)
    (hf : ∀ (n : ℕ) (x : M (n + 1)), θ' n (f (n + 1) x) = f n (θ n x)) :
    (adicProjectiveLimitMap g hg).comp (adicProjectiveLimitMap f hf) =
      adicProjectiveLimitMap (fun n ↦ (g n).comp (f n)) (fun n x ↦ by simp [hg, hf]) := by
  ext x n; rfl

end FunctorialMap
end Semiring

section CommRing
variable {R : Type*} [CommRing R] {I : Ideal R}
  {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

private lemma smul_top_map_le {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (J : Ideal R) :
    Submodule.map f (J • ⊤ : Submodule R A) ≤ (J • ⊤ : Submodule R B) := by
  rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top

private lemma cauchy_of_step_sub_mem {A : Type*} [AddCommGroup A] [Module R A]
    {s : ℕ → A} {a : ℕ → ℕ} (ha : Monotone a)
    (hstep : ∀ n : ℕ, s (n + 1) - s n ∈ (I ^ a n • ⊤ : Submodule R A))
    {m n : ℕ} (hmn : m ≤ n) : s m ≡ s n [SMOD (I ^ a m • ⊤ : Submodule R A)] := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact SModEq.refl _
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · refine (ih hmn').trans ?_
      rw [SModEq.sub_mem]
      have hle : (I ^ a n • ⊤ : Submodule R A) ≤ I ^ a m • ⊤ :=
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (ha hmn'))
      exact neg_mem_iff.mp (by simpa using hle (hstep n))
    · obtain rfl : m = n + 1 := by omega
      exact SModEq.refl _

/-- In an inverse system with `I ^ (n + 1) • ⊤ = ⊥` on `M n`, surjective transitions, and
`ker (θ n) = I ^ (n + 1) • ⊤`, `θLE θ h` (`m ≤ n`) has kernel `I ^ (m + 1) • ⊤`. -/
theorem ker_θLE {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    {m n : ℕ} (h : m ≤ n) :
    LinearMap.ker (θLE θ h) = (I ^ (m + 1) • ⊤ : Submodule R (M n)) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [θLE_refl, LinearMap.ker_id, hAnn 0]
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [θLE_succ_of_le θ hmn]
      refine le_antisymm (fun y hy ↦ ?_) ?_
      · rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, ih hmn] at hy
        have hmap : Submodule.map (θ n) (I ^ (m + 1) • ⊤ : Submodule R (M (n + 1))) =
            (I ^ (m + 1) • ⊤ : Submodule R (M n)) := by
          rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr (hSurj n)]
        rw [← hmap] at hy; obtain ⟨z, hz, hzy⟩ := hy
        have hsub : y - z ∈ LinearMap.ker (θ n) := by rw [LinearMap.mem_ker, map_sub, hzy, sub_self]
        rw [hKer n] at hsub
        have hle : (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))) ≤ I ^ (m + 1) • ⊤ :=
          Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))
        have hyz := add_mem (hle hsub) hz; rwa [sub_add_cancel] at hyz
      · rw [Submodule.smul_le]; intro r hr x _
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, map_smul]
        have hmem : r • θLE θ hmn (θ n x) ∈ (I ^ (m + 1) • ⊤ : Submodule R (M m)) :=
          Submodule.smul_mem_smul hr Submodule.mem_top
        rwa [hAnn m, Submodule.mem_bot] at hmem
    · obtain rfl : m = n + 1 := by omega
      rw [θLE_refl, LinearMap.ker_id, hAnn (n + 1)]

private lemma smul_eq_map_of_proj_zero_surjective {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    {r : ℕ} {Ψ : (Fin r → R) →ₗ[R] adicProjectiveLimit θ}
    (hΨ0 : Function.Surjective ((adicProjectiveLimitProj θ 0).comp Ψ))
    (k : ℕ) {a : R} (ha : a ∈ I ^ (k + 1)) (z : M (k + 1)) :
    ∃ b : Fin r → R, a • z = ((adicProjectiveLimitProj θ (k + 1)).comp Ψ) (a • b) := by
  obtain ⟨b, hb⟩ := hΨ0 (θLE θ (Nat.zero_le (k + 1)) z)
  refine ⟨b, ?_⟩
  have hdiff : z - ((adicProjectiveLimitProj θ (k + 1)).comp Ψ) b ∈
      LinearMap.ker (θLE θ (Nat.zero_le (k + 1))) := by
    rw [LinearMap.mem_ker, map_sub, LinearMap.comp_apply,
      θLE_adicProjectiveLimitProj_apply θ (Nat.zero_le (k + 1)) (Ψ b),
      ← LinearMap.comp_apply, hb, sub_self]
  rw [ker_θLE hAnn hSurj hKer (Nat.zero_le (k + 1)), pow_one] at hdiff
  have hkill : a • (z - ((adicProjectiveLimitProj θ (k + 1)).comp Ψ) b) = 0 := by
    have hmul : (I ^ (k + 1)) • (I • (⊤ : Submodule R (M (k + 1)))) ≤ I ^ (k + 2) • ⊤ := by
      rw [smul_smul, ← pow_succ]
    have hmem := hmul (Submodule.smul_mem_smul ha hdiff)
    rwa [hAnn (k + 1), Submodule.mem_bot] at hmem
  rw [smul_sub] at hkill; rw [map_smul, sub_eq_zero.mp hkill]

private lemma exists_fin_sum_smul_eq_of_mem_pow_smul_top {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    {r q : ℕ} {Ψ : (Fin r → R) →ₗ[R] adicProjectiveLimit θ}
    (hΨ0 : Function.Surjective ((adicProjectiveLimitProj θ 0).comp Ψ))
    {n : ℕ} {w : Fin q → R} (hw_span : Ideal.span (Set.range w) = I ^ (n + 1)) (j : ℕ)
    {d : M ((n + j) + 1)} (hd : d ∈ (I ^ ((n + j) + 1) • ⊤ : Submodule R (M ((n + j) + 1)))) :
    ∃ v : Fin q → (Fin r → R),
      (∀ α : Fin q, v α ∈ (I ^ j • ⊤ : Submodule R (Fin r → R))) ∧
      ((adicProjectiveLimitProj θ ((n + j) + 1)).comp Ψ) (∑ α : Fin q, w α • v α) = d := by
  let ψ := (adicProjectiveLimitProj θ ((n + j) + 1)).comp Ψ
  have hw_mem : ∀ α : Fin q, w α ∈ I ^ (n + 1) := fun α ↦ hw_span ▸ Ideal.subset_span ⟨α, rfl⟩
  let S : Submodule R (M ((n + j) + 1)) :=
    { carrier := { y | ∃ v : Fin q → (Fin r → R),
        (∀ α : Fin q, v α ∈ (I ^ j • ⊤ : Submodule R (Fin r → R))) ∧
        ψ (∑ α : Fin q, w α • v α) = y }
      zero_mem' := ⟨0, fun _ ↦ zero_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
        exact ⟨v₁ + v₂, fun α ↦ add_mem (hv₁ α) (hv₂ α),
          by simp [smul_add, Finset.sum_add_distrib, map_add]⟩
      smul_mem' := by
        rintro a _ ⟨v, hv, rfl⟩
        refine ⟨a • v, fun α ↦ Submodule.smul_mem _ a (hv α), ?_⟩
        have hsum : ∑ α : Fin q, w α • (a • v) α = a • ∑ α : Fin q, w α • v α := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun α _ ↦ smul_comm (w α) a (v α)
        rw [hsum, map_smul] }
  change d ∈ S
  have hpow : I ^ ((n + j) + 1) = Ideal.span (Set.range w) * I ^ j := by
    have hn : (n + j) + 1 = (n + 1) + j := by omega
    rw [hn, hw_span, pow_add]
  rw [hpow] at hd
  refine Submodule.smul_induction_on hd (fun a ha z _ ↦ ?_) (fun _ _ hx hy ↦ S.add_mem hx hy)
  refine Submodule.mul_induction_on ha (fun u hu c hc ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact S.add_mem h₁ h₂)
  refine Submodule.span_induction (fun u' hu' ↦ ?_) (by simp [S.zero_mem])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, add_smul]; exact S.add_mem h₁ h₂)
    (fun t _ _ hu'' ↦ by rw [smul_eq_mul, mul_assoc, mul_smul]; exact S.smul_mem t hu'') hu
  rcases hu' with ⟨α, rfl⟩
  have hwc : w α * c ∈ I ^ ((n + j) + 1) := by
    have hn : (n + j) + 1 = (n + 1) + j := by omega
    rw [hn, pow_add]; exact Ideal.mul_mem_mul (hw_mem α) hc
  obtain ⟨b, hb⟩ := smul_eq_map_of_proj_zero_surjective hAnn hSurj hKer hΨ0 (n + j) hwc z
  classical
  refine ⟨Pi.single α (c • b), fun β ↦ ?_, ?_⟩
  · by_cases hβα : β = α
    · subst hβα; rw [Pi.single_eq_same]; exact Submodule.smul_mem_smul hc Submodule.mem_top
    · simp [Pi.single_eq_of_ne hβα]
  · rw [Fintype.sum_eq_single α (fun β hβα ↦ by simp [Pi.single_eq_of_ne hβα]),
      Pi.single_eq_same, smul_smul]
    exact hb.symm

section CompleteRing
variable [IsAdicComplete I R]

/-- Over an `I`-adically complete ring `R`, any `Ψ : (Fin r → R) →ₗ[R] adicProjectiveLimit θ` whose
level-`0` composite is surjective is itself surjective. -/
theorem adicProjectiveLimit_surjective_of_proj_zero_surjective {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    {r : ℕ} (Ψ : (Fin r → R) →ₗ[R] adicProjectiveLimit θ)
    (hΨ0 : Function.Surjective ((adicProjectiveLimitProj θ 0).comp Ψ)) :
    Function.Surjective Ψ := by
  let ψ : ∀ n : ℕ, (Fin r → R) →ₗ[R] M n := fun n ↦ (adicProjectiveLimitProj θ n).comp Ψ
  have hstep : ∀ (n : ℕ) {y : M (n + 1)},
      y ∈ (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))) →
      ∃ u ∈ (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)), ψ (n + 1) u = y := fun n y hy ↦ by
    suffices y ∈ Submodule.map (ψ (n + 1)) (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)) by
      rcases this with ⟨u, hu, huy⟩; exact ⟨u, hu, huy⟩
    refine Submodule.smul_induction_on hy (fun c hc z _ ↦ ?_) (fun _ _ ha hb ↦ add_mem ha hb)
    obtain ⟨b, hb⟩ := smul_eq_map_of_proj_zero_surjective hAnn hSurj hKer hΨ0 n hc z
    exact hb ▸ Submodule.mem_map_of_mem (Submodule.smul_mem_smul hc Submodule.mem_top)
  intro x; obtain ⟨s₀, hs₀⟩ := hΨ0 (x.1 0)
  have hnext : ∀ (n : ℕ) (sn : { s : Fin r → R // ψ n s = x.1 n }),
      ∃ u : Fin r → R, u ∈ (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)) ∧
        ψ (n + 1) (sn.1 + u) = x.1 (n + 1) := fun n sn ↦ by
    have hmem : x.1 (n + 1) - ψ (n + 1) sn.1 ∈ LinearMap.ker (θ n) := by
      rw [LinearMap.mem_ker, map_sub, x.2 n, LinearMap.comp_apply,
        θ_adicProjectiveLimitProj_apply, ← LinearMap.comp_apply, sn.2, sub_self]
    rw [hKer n] at hmem; obtain ⟨u, hu, hu_eq⟩ := hstep n hmem
    exact ⟨u, hu, by rw [map_add, hu_eq, add_sub_cancel]⟩
  choose u hu_mem hu_eq using hnext
  let sPair : ∀ n : ℕ, { s : Fin r → R // ψ n s = x.1 n } :=
    Nat.rec ⟨s₀, hs₀⟩ (fun n sn ↦ ⟨sn.1 + u n sn, hu_eq n sn⟩)
  let s : ℕ → (Fin r → R) := fun n ↦ (sPair n).1
  have hs_step : ∀ n : ℕ, s (n + 1) - s n ∈ (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)) :=
    fun n ↦ by simpa [s, sPair] using hu_mem n (sPair n)
  have hs_diff : ∀ {m n : ℕ}, m ≤ n →
      s m ≡ s n [SMOD (I ^ m • ⊤ : Submodule R (Fin r → R))] := fun hmn ↦
    SModEq.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ _)))
      (cauchy_of_step_sub_mem (fun _ _ h ↦ Nat.succ_le_succ h) hs_step hmn)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I (Fin r → R)) hs_diff
  refine ⟨L, Subtype.ext (funext fun n ↦ ?_)⟩
  have hLn : s (n + 1) - L ∈ (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)) := by
    simpa [SModEq.sub_mem] using hL (n + 1)
  have hmap := smul_top_map_le (ψ (n + 1)) (I ^ (n + 1)) (Submodule.mem_map_of_mem hLn)
  rw [← hKer n, LinearMap.mem_ker, map_sub, (sPair (n + 1)).2, map_sub, x.2 n] at hmap
  have hθψ : θ n (ψ (n + 1) L) = ψ n L := θ_adicProjectiveLimitProj_apply θ n (Ψ L)
  rw [hθψ] at hmap; exact (sub_eq_zero.mp hmap).symm

/-- Every surjective `R`-linear map `(Fin r → R) →ₗ[R] M 0` lifts to a surjective `R`-linear map
`(Fin r → R) →ₗ[R] adicProjectiveLimit θ`. -/
theorem exists_fin_surjective_adicProjectiveLimit {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    {r : ℕ} (f₀ : (Fin r → R) →ₗ[R] M 0) (hf₀ : Function.Surjective f₀) :
    ∃ Ψ : (Fin r → R) →ₗ[R] adicProjectiveLimit θ,
      (adicProjectiveLimitProj θ 0).comp Ψ = f₀ ∧ Function.Surjective Ψ := by
  choose e he using fun i : Fin r ↦ adicProjectiveLimitProj_surjective hSurj 0 (f₀ (Pi.single i 1))
  let Ψ : (Fin r → R) →ₗ[R] adicProjectiveLimit θ := Fintype.linearCombination R e
  have hcomp : (adicProjectiveLimitProj θ 0).comp Ψ = f₀ := by
    refine LinearMap.pi_ext' fun i ↦ LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single]
    have hc : Pi.single i c = c • (Pi.single i (1 : R) : Fin r → R) := by
      ext j; simp [Pi.single_apply]
    rw [hc, map_smul, map_smul, map_smul, Fintype.linearCombination_apply_single, one_smul, he i]
  exact ⟨Ψ, hcomp,
    adicProjectiveLimit_surjective_of_proj_zero_surjective hAnn hSurj hKer Ψ (hcomp ▸ hf₀)⟩

/-- Over an `I`-adically complete ring `R`, the projective limit `adicProjectiveLimit θ` is a
finitely generated `R`-module whenever `M 0` is finitely generated. -/
theorem finite_adicProjectiveLimit {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    [Module.Finite R (M 0)] : Module.Finite R (adicProjectiveLimit θ) := by
  obtain ⟨r, f₀, hf₀⟩ := Module.Finite.exists_fin' R (M 0)
  obtain ⟨Ψ, -, hΨ⟩ := exists_fin_surjective_adicProjectiveLimit hAnn hSurj hKer f₀ hf₀
  exact Module.Finite.of_surjective Ψ hΨ

/-- When `I` is finitely generated and `M 0` is finite over the `I`-adically complete ring `R`,
every projection `adicProjectiveLimitProj θ n` has kernel `I ^ (n + 1) • ⊤`. -/
theorem ker_adicProjectiveLimitProj (hIfg : I.FG) {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    [Module.Finite R (M 0)] (n : ℕ) :
    LinearMap.ker (adicProjectiveLimitProj θ n) =
      (I ^ (n + 1) • ⊤ : Submodule R (adicProjectiveLimit θ)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, f₀, hf₀⟩ := Module.Finite.exists_fin' R (M 0)
    obtain ⟨Ψ, -, hΨ⟩ := exists_fin_surjective_adicProjectiveLimit hAnn hSurj hKer f₀ hf₀
    let ψ : ∀ k : ℕ, (Fin r → R) →ₗ[R] M k := fun k ↦ (adicProjectiveLimitProj θ k).comp Ψ
    have hΨ0 : Function.Surjective (ψ 0) := (adicProjectiveLimitProj_surjective hSurj 0).comp hΨ
    obtain ⟨q, w, hw_span⟩ :=
      Submodule.fg_iff_exists_fin_generating_family.mp (Ideal.FG.pow hIfg (n := n + 1))
    have hw_span' : Ideal.span (Set.range w) = I ^ (n + 1) := hw_span
    have hw_mem : ∀ α : Fin q, w α ∈ I ^ (n + 1) := fun α ↦ hw_span' ▸ Ideal.subset_span ⟨α, rfl⟩
    intro x hx; rw [LinearMap.mem_ker] at hx
    have hx_le : ∀ k : ℕ, k ≤ n → x.1 k = 0 := fun k hkn ↦ by
      have hproj := θLE_adicProjectiveLimitProj_apply θ hkn x
      rw [hx, map_zero, adicProjectiveLimitProj_apply] at hproj; exact hproj.symm
    have hV_init : ψ n (∑ α : Fin q, w α • (0 : Fin r → R)) = x.1 n := by
      simp [hx_le n (le_refl n)]
    have hnext : ∀ (j : ℕ)
        (Vj : { V : Fin q → (Fin r → R) // ψ (n + j) (∑ α : Fin q, w α • V α) = x.1 (n + j) }),
        ∃ v : Fin q → (Fin r → R),
          (∀ α : Fin q, v α ∈ (I ^ j • ⊤ : Submodule R (Fin r → R))) ∧
          ψ ((n + j) + 1) (∑ α : Fin q, w α • (Vj.1 α + v α)) = x.1 ((n + j) + 1) := fun j Vj ↦ by
      have hmem : x.1 ((n + j) + 1) - ψ ((n + j) + 1) (∑ α : Fin q, w α • Vj.1 α) ∈
          LinearMap.ker (θ (n + j)) := by
        rw [LinearMap.mem_ker, map_sub, x.2 (n + j), LinearMap.comp_apply,
          θ_adicProjectiveLimitProj_apply, ← LinearMap.comp_apply, Vj.2, sub_self]
      rw [hKer (n + j)] at hmem
      obtain ⟨v, hv_mem, hv_eq⟩ :=
        exists_fin_sum_smul_eq_of_mem_pow_smul_top hAnn hSurj hKer hΨ0 hw_span' j hmem
      refine ⟨v, hv_mem, ?_⟩
      have hsum : ∑ α : Fin q, w α • (Vj.1 α + v α) =
          (∑ α : Fin q, w α • Vj.1 α) + ∑ α : Fin q, w α • v α := by
        simp [smul_add, Finset.sum_add_distrib]
      rw [hsum, map_add, hv_eq, add_sub_cancel]
    choose v hv_mem hv_eq using hnext
    let VPair : ∀ j : ℕ,
        { V : Fin q → (Fin r → R) // ψ (n + j) (∑ α : Fin q, w α • V α) = x.1 (n + j) } :=
      Nat.rec ⟨0, hV_init⟩ (fun j Vj ↦ ⟨Vj.1 + v j Vj, hv_eq j Vj⟩)
    let V : ℕ → Fin q → (Fin r → R) := fun j α ↦ (VPair j).1 α
    have hV_step : ∀ (α : Fin q) (j : ℕ),
        V (j + 1) α - V j α ∈ (I ^ j • ⊤ : Submodule R (Fin r → R)) := fun α j ↦ by
      simpa [V, VPair] using hv_mem j (VPair j) α
    choose L hL using fun α : Fin q ↦
      IsPrecomplete.prec (inferInstance : IsPrecomplete I (Fin r → R))
        (cauchy_of_step_sub_mem (s := fun j ↦ V j α) monotone_id (hV_step α))
    let s : Fin r → R := ∑ α : Fin q, w α • L α
    have hs_mem : s ∈ (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)) :=
      sum_mem fun α _ ↦ Submodule.smul_mem_smul (hw_mem α) Submodule.mem_top
    have hΨs : Ψ s = x := by
      refine Subtype.ext (funext fun k ↦ ?_)
      by_cases hkn : k ≤ n
      · rw [hx_le k hkn]; change ψ k s = 0
        have hle : (I ^ (n + 1) • ⊤ : Submodule R (Fin r → R)) ≤ I ^ (k + 1) • ⊤ :=
          Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.succ_le_succ hkn))
        have h1 := smul_top_map_le (ψ k) (I ^ (k + 1)) (Submodule.mem_map_of_mem (hle hs_mem))
        rwa [hAnn k, Submodule.mem_bot] at h1
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = n + j := ⟨k - n, by omega⟩
        change ψ (n + j) s = x.1 (n + j)
        rw [← (VPair j).2, ← sub_eq_zero, ← map_sub]
        have hdiff_sum : s - ∑ α : Fin q, w α • V j α = ∑ α : Fin q, w α • (L α - V j α) := by
          simp [s, smul_sub, Finset.sum_sub_distrib]
        rw [hdiff_sum]
        have hmem_sum : ∑ α : Fin q, w α • (L α - V j α) ∈
            (I ^ (n + j + 1) • ⊤ : Submodule R (Fin r → R)) := by
          refine sum_mem fun α _ ↦ ?_
          have hLj : L α - V j α ∈ (I ^ j • ⊤ : Submodule R (Fin r → R)) :=
            neg_mem_iff.mp (by simpa using SModEq.sub_mem.mp (hL α j))
          have hmul : (I ^ (n + 1)) • (I ^ j • (⊤ : Submodule R (Fin r → R))) ≤
              I ^ (n + j + 1) • ⊤ := by
            have hn : n + j + 1 = (n + 1) + j := by omega
            rw [smul_smul, ← pow_add, hn]
          exact hmul (Submodule.smul_mem_smul (hw_mem α) hLj)
        have hmap := smul_top_map_le (ψ (n + j)) (I ^ (n + j + 1))
          (Submodule.mem_map_of_mem hmem_sum)
        rwa [hAnn (n + j), Submodule.mem_bot] at hmap
    rw [← hΨs]; exact smul_top_map_le Ψ (I ^ (n + 1)) (Submodule.mem_map_of_mem hs_mem)
  · rw [Submodule.smul_le]; intro r hr x _
    rw [LinearMap.mem_ker, map_smul]
    have hmem : r • adicProjectiveLimitProj θ n x ∈ (I ^ (n + 1) • ⊤ : Submodule R (M n)) :=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rwa [hAnn n, Submodule.mem_bot] at hmem

/-- Under the hypotheses of `ker_adicProjectiveLimitProj`, `(adicProjectiveLimit θ) ⧸ (I ^ (n + 1) •
⊤)` is canonically `R`-linearly isomorphic to `M n` via `adicProjectiveLimitProj θ n`. -/
noncomputable def adicProjectiveLimitQuotEquiv (hIfg : I.FG) {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    [Module.Finite R (M 0)] (n : ℕ) :
    (adicProjectiveLimit θ ⧸ (I ^ (n + 1) • ⊤ : Submodule R (adicProjectiveLimit θ))) ≃ₗ[R] M n :=
  (Submodule.quotEquivOfEq _ _ (ker_adicProjectiveLimitProj hIfg hAnn hSurj hKer n).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (adicProjectiveLimitProj_surjective hSurj n))

/-- Explicit unfolding of `adicProjectiveLimitQuotEquiv` as a composite of quotient equivalences. -/
theorem adicProjectiveLimitQuotEquiv_def (hIfg : I.FG) {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    [Module.Finite R (M 0)] (n : ℕ) : adicProjectiveLimitQuotEquiv hIfg hAnn hSurj hKer n =
      (Submodule.quotEquivOfEq _ _ (ker_adicProjectiveLimitProj hIfg hAnn hSurj hKer n).symm).trans
        (LinearMap.quotKerEquivOfSurjective _ (adicProjectiveLimitProj_surjective hSurj n)) := by
  rfl

@[simp, grind =]
theorem adicProjectiveLimitQuotEquiv_mk (hIfg : I.FG) {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (hAnn : ∀ n : ℕ, (I ^ (n + 1) • ⊤ : Submodule R (M n)) = ⊥)
    (hSurj : ∀ n : ℕ, Function.Surjective (θ n))
    (hKer : ∀ n : ℕ, LinearMap.ker (θ n) = (I ^ (n + 1) • ⊤ : Submodule R (M (n + 1))))
    [Module.Finite R (M 0)] (n : ℕ) (x : adicProjectiveLimit θ) :
    adicProjectiveLimitQuotEquiv hIfg hAnn hSurj hKer n (Submodule.Quotient.mk x) = x.1 n := by rfl

end CompleteRing
section CompleteModule
/-- An `I`-adically complete `R`-module `N` equipped with compatible surjective `R`-linear maps
`u n : N →ₗ[R] M n` of kernel `I ^ (n + 1) • ⊤` is canonically `R`-linearly isomorphic to
`adicProjectiveLimit θ`. -/
noncomputable def equivAdicProjectiveLimitOfComplete
    {N : Type*} [AddCommGroup N] [Module R N] [IsAdicComplete I N] {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    (u : ∀ n, N →ₗ[R] M n) (hcompat : ∀ (n : ℕ) (x : N), θ n (u (n + 1) x) = u n x)
    (hsurj : ∀ n : ℕ, Function.Surjective (u n))
    (hker : ∀ n : ℕ, LinearMap.ker (u n) = (I ^ (n + 1) • ⊤ : Submodule R N)) :
    N ≃ₗ[R] adicProjectiveLimit θ :=
  let e : ∀ n : ℕ, (N ⧸ (I ^ (n + 1) • ⊤ : Submodule R N)) ≃ₗ[R] M n := fun n ↦
    (Submodule.quotEquivOfEq _ _ (hker n).symm).trans
      (LinearMap.quotKerEquivOfSurjective (u n) (hsurj n))
  let f : ∀ n : ℕ, adicProjectiveLimit θ →ₗ[R] N ⧸ (I ^ (n + 1) • ⊤ : Submodule R N) :=
    fun n ↦ (e n).symm.toLinearMap.comp (adicProjectiveLimitProj θ n)
  have hf : ∀ {m : ℕ}, Submodule.factorPow I N (Nat.le_succ (m + 1)) ∘ₗ f (m + 1) = f m := by
    intro m; ext z; apply (e m).injective
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (f (m + 1) z)
    have hux : u (m + 1) x = z.1 (m + 1) := by
      have he_mk : e (m + 1) (Submodule.Quotient.mk x) = u (m + 1) x := rfl
      rw [← he_mk, hx]
      change e (m + 1) ((e (m + 1)).symm (adicProjectiveLimitProj θ (m + 1) z)) = z.1 (m + 1)
      rw [(e (m + 1)).apply_symm_apply, adicProjectiveLimitProj_apply]
    simp only [LinearMap.comp_apply]; rw [← hx]
    change u m x = e m ((e m).symm (adicProjectiveLimitProj θ m z))
    rw [(e m).apply_symm_apply, adicProjectiveLimitProj_apply, ← hcompat m x, hux, z.2 m]
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict (adicProjectiveLimit θ) (LinearMap.pi u)
      (fun x ↦ (mem_adicProjectiveLimit_iff θ _).mpr fun n ↦ hcompat n x))
    (StrictMono.lift I (strictMono_id.add_const 1) f hf)
    (by
      ext z n; change u n (StrictMono.lift I (strictMono_id.add_const 1) f hf z) = z.1 n
      have he_mk : e n (Submodule.Quotient.mk (StrictMono.lift I (strictMono_id.add_const 1)
          f hf z)) = u n (StrictMono.lift I (strictMono_id.add_const 1) f hf z) := rfl
      rw [← he_mk, StrictMono.mk_lift]
      change e n ((e n).symm (adicProjectiveLimitProj θ n z)) = z.1 n
      rw [(e n).apply_symm_apply, adicProjectiveLimitProj_apply])
    (by
      refine DFunLike.coe_injective
        (IsHausdorff.StrictMono.funext I (strictMono_id.add_const 1) fun n y ↦ ?_)
      simp only [LinearMap.coe_comp, Function.comp_apply, StrictMono.mk_lift, LinearMap.id_coe,
        id_eq]
      apply (e n).injective; change e n ((e n).symm (adicProjectiveLimitProj θ n _)) = u n y
      rw [(e n).apply_symm_apply, adicProjectiveLimitProj_apply]; rfl)

/-- Explicit description of the forward `R`-linear map of `equivAdicProjectiveLimitOfComplete`. -/
theorem equivAdicProjectiveLimitOfComplete_def {N : Type*} [AddCommGroup N] [Module R N]
    [IsAdicComplete I N] {θ : ∀ n, M (n + 1) →ₗ[R] M n} (u : ∀ n, N →ₗ[R] M n)
    (hcompat : ∀ (n : ℕ) (x : N), θ n (u (n + 1) x) = u n x)
    (hsurj : ∀ n : ℕ, Function.Surjective (u n))
    (hker : ∀ n : ℕ, LinearMap.ker (u n) = (I ^ (n + 1) • ⊤ : Submodule R N)) :
    (equivAdicProjectiveLimitOfComplete (I := I) u hcompat hsurj hker).toLinearMap =
      LinearMap.codRestrict (adicProjectiveLimit θ) (LinearMap.pi u)
        (fun x ↦ (mem_adicProjectiveLimit_iff θ _).mpr fun n ↦ hcompat n x) := by rfl

@[simp, grind =]
theorem equivAdicProjectiveLimitOfComplete_apply_val {N : Type*} [AddCommGroup N] [Module R N]
    [IsAdicComplete I N] {θ : ∀ n, M (n + 1) →ₗ[R] M n} (u : ∀ n, N →ₗ[R] M n)
    (hcompat : ∀ (n : ℕ) (x : N), θ n (u (n + 1) x) = u n x)
    (hsurj : ∀ n : ℕ, Function.Surjective (u n))
    (hker : ∀ n : ℕ, LinearMap.ker (u n) = (I ^ (n + 1) • ⊤ : Submodule R N)) (x : N) (n : ℕ) :
    (equivAdicProjectiveLimitOfComplete (I := I) u hcompat hsurj hker x).1 n = u n x := by rfl

@[simp, grind =]
theorem adicProjectiveLimitProj_comp_equivAdicProjectiveLimitOfComplete {N : Type*} [AddCommGroup N]
    [Module R N] [IsAdicComplete I N] {θ : ∀ n, M (n + 1) →ₗ[R] M n} (u : ∀ n, N →ₗ[R] M n)
    (hcompat : ∀ (n : ℕ) (x : N), θ n (u (n + 1) x) = u n x)
    (hsurj : ∀ n : ℕ, Function.Surjective (u n))
    (hker : ∀ n : ℕ, LinearMap.ker (u n) = (I ^ (n + 1) • ⊤ : Submodule R N)) (n : ℕ) :
    (adicProjectiveLimitProj θ n).comp
      (equivAdicProjectiveLimitOfComplete (I := I) u hcompat hsurj hker).toLinearMap = u n := by
  ext x; rfl

/-- Projecting `equivAdicProjectiveLimitOfComplete` to level `n` recovers `u n`. -/
@[grind =]
theorem adicProjectiveLimitProj_equivAdicProjectiveLimitOfComplete {N : Type*} [AddCommGroup N]
    [Module R N] [IsAdicComplete I N] {θ : ∀ n, M (n + 1) →ₗ[R] M n} (u : ∀ n, N →ₗ[R] M n)
    (hcompat : ∀ (n : ℕ) (x : N), θ n (u (n + 1) x) = u n x)
    (hsurj : ∀ n : ℕ, Function.Surjective (u n))
    (hker : ∀ n : ℕ, LinearMap.ker (u n) = (I ^ (n + 1) • ⊤ : Submodule R N)) (n : ℕ) (x : N) :
    adicProjectiveLimitProj θ n
      (equivAdicProjectiveLimitOfComplete (I := I) u hcompat hsurj hker x) = u n x := by rfl

@[simp]
theorem u_equivAdicProjectiveLimitOfComplete_symm_apply {N : Type*} [AddCommGroup N] [Module R N]
    [IsAdicComplete I N] {θ : ∀ n, M (n + 1) →ₗ[R] M n} (u : ∀ n, N →ₗ[R] M n)
    (hcompat : ∀ (n : ℕ) (x : N), θ n (u (n + 1) x) = u n x)
    (hsurj : ∀ n : ℕ, Function.Surjective (u n))
    (hker : ∀ n : ℕ, LinearMap.ker (u n) = (I ^ (n + 1) • ⊤ : Submodule R N))
    (z : adicProjectiveLimit θ) (n : ℕ) :
    u n ((equivAdicProjectiveLimitOfComplete (I := I) u hcompat hsurj hker).symm z) = z.1 n := by
  have h := (equivAdicProjectiveLimitOfComplete (I := I) u hcompat hsurj hker).apply_symm_apply z
  exact (equivAdicProjectiveLimitOfComplete_apply_val (I := I) u hcompat hsurj hker _ n).symm.trans
    (congrFun (congrArg Subtype.val h) n)

end CompleteModule
end CommRing
section FactorPowWitness
/-- Canonical `R`-linear isomorphism between an `I`-adically complete `R`-module `N` and the
projective limit of its mod-`I ^ (n + 1)` quotients along `Submodule.factorPow`. -/
noncomputable def completeEquivAdicProjectiveLimitFactorPow {R : Type*} [CommRing R] (I : Ideal R)
    (N : Type*) [AddCommGroup N] [Module R N] [IsAdicComplete I N] :
    N ≃ₗ[R] adicProjectiveLimit (M := fun n ↦ N ⧸ (I ^ (n + 1) • ⊤ : Submodule R N))
      (fun n ↦ Submodule.factorPow I N (Nat.le_succ (n + 1))) :=
  equivAdicProjectiveLimitOfComplete (I := I) (M := fun n ↦ N ⧸ (I ^ (n + 1) • ⊤ : Submodule R N))
    (fun n ↦ Submodule.mkQ (I ^ (n + 1) • ⊤ : Submodule R N))
    (fun _ _ ↦ rfl) (fun _ ↦ Submodule.mkQ_surjective _) (fun _ ↦ Submodule.ker_mkQ _)

/-- Explicit unfolding of `completeEquivAdicProjectiveLimitFactorPow`. -/
theorem completeEquivAdicProjectiveLimitFactorPow_def {R : Type*} [CommRing R] (I : Ideal R)
    (N : Type*) [AddCommGroup N] [Module R N] [IsAdicComplete I N] :
    completeEquivAdicProjectiveLimitFactorPow I N = equivAdicProjectiveLimitOfComplete (I := I)
      (M := fun n ↦ N ⧸ (I ^ (n + 1) • ⊤ : Submodule R N))
      (fun n ↦ Submodule.mkQ (I ^ (n + 1) • ⊤ : Submodule R N))
      (fun _ _ ↦ rfl) (fun _ ↦ Submodule.mkQ_surjective _) (fun _ ↦ Submodule.ker_mkQ _) := by rfl

@[simp, grind =]
theorem completeEquivAdicProjectiveLimitFactorPow_apply_val {R : Type*} [CommRing R] (I : Ideal R)
    (N : Type*) [AddCommGroup N] [Module R N] [IsAdicComplete I N] (x : N) (n : ℕ) :
    (completeEquivAdicProjectiveLimitFactorPow I N x).1 n =
      Submodule.Quotient.mk (p := (I ^ (n + 1) • ⊤ : Submodule R N)) x := by rfl

/-- Over any nontrivial `I`-adically complete commutative ring `R`, the projective limit of the
mod-`I ^ (n + 1)` quotients `R ⧸ (I ^ (n + 1) • ⊤)` is nontrivial. -/
theorem nontrivial_adicProjectiveLimit_factorPow
    (R : Type*) [CommRing R] [Nontrivial R] (I : Ideal R) [IsAdicComplete I R] :
    Nontrivial (adicProjectiveLimit (M := fun n ↦ R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R))
      (fun n ↦ Submodule.factorPow I R (Nat.le_succ (n + 1)))) :=
  (completeEquivAdicProjectiveLimitFactorPow I R).symm.toEquiv.nontrivial

end FactorPowWitness
end IsAdicComplete
