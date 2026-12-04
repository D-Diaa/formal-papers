module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Weighted Filtrations and Associated Graded Structures for Gabber's Involutivity Theorem

This module constructs the weighted filtrations `G_{p, q}^n` and their associated graded rings
and modules used in Gabber's proof of the involutivity of characteristic varieties (O. Gabber,
*The integrability of the characteristic variety*, *Amer. J. Math.* **103** (1981), no. 3,
445–468, Theorem I; DOI `10.2307/2374101`).

## Main definitions and results

* `PaperLib.Gabber.LocalDeformation`: Abstract local completed ring-module data
  `(R, s, κ, ρ, M, ℓ, a, b, c)` extracted from an `s`-adic completion at a minimal prime `𝔭`,
  packaged with a surjective residue homomorphism `ρ : R →+* κ` (`I₁ = ker ρ`) and the
  explicit nilpotency hypothesis `I₁^ℓ • M ⊆ s • M`.
* `PaperLib.Gabber.LocalDeformation.G`, `PaperLib.Gabber.LocalDeformation.GM`: The `(p, q)`-weighted
  two-sided ideal filtration on `R` and induced module filtration on `M`, indexed by `ℤ`.
* `PaperLib.Gabber.LocalDeformation.comm_mem_G`: Commutator drop
  `[G_{p,q}^n, G_{p,q}^m] ⊆ G_{p,q}^{n + m + p - 2q}` for all `n, m : ℤ`.
* `PaperLib.Gabber.LocalDeformation.GrRing`, `PaperLib.Gabber.LocalDeformation.GrMod`: The
  `ℕ`-graded associated graded ring and module (negative degrees vanish since `G p q n = ⊤` for
  `n ≤ 0`), proved commutative, finitely generated over `κ`, Noetherian, and finite when
  `2 * q < p`.
* `PaperLib.Gabber.LocalDeformation.sum_finrank_grM_le`: The dimension bound
  `∑_{n < p k} finrank_κ (GrM p q n) ≤ k * ℓ`.

## References

* O. Gabber, *The integrability of the characteristic variety*, *Amer. J. Math.* **103** (1981),
  no. 3, 445–468, DOI `10.2307/2374101`.
-/

public section

namespace PaperLib.Gabber

universe u

/-- Left `R`-submodule `s • M` for a central element `s : R`. -/
@[expose] def centralSmulSubmodule (R : Type u) [Ring R] (s : R) (hs : ∀ x : R, s * x = x * s)
    (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := { m | ∃ m' : M, m = s • m' }
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, (smul_add s x y).symm⟩
  zero_mem' := ⟨0, (smul_zero s).symm⟩
  smul_mem' := by
    rintro r _ ⟨m, rfl⟩; exact ⟨r • m, by rw [smul_smul, ← hs r, ← smul_smul]⟩

/-- Membership criterion for `centralSmulSubmodule`. -/
theorem mem_centralSmulSubmodule_iff {R : Type u} [Ring R] {s : R} (hs : ∀ x : R, s * x = x * s)
    {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    m ∈ centralSmulSubmodule R s hs M ↔ ∃ m' : M, m = s • m' := Iff.rfl

/-- Abstract local completed ring-module data for Gabber's slope analysis. -/
structure LocalDeformation : Type (u + 1) where
  /-- The local completed ring `Â`. -/
  R : Type u
  [instRing : Ring R]
  [instAlgRat : Algebra ℚ R]
  /-- Central regular deformation parameter `ŝ`. -/
  s : R
  s_central : ∀ x : R, s * x = x * s
  s_reg : ∀ x : R, s * x = 0 → x = 0
  /-- Residue field `κ = C_𝔭 / 𝔭 C_𝔭`. -/
  κ : Type u
  [instField : Field κ]
  [instCharZero : CharZero κ]
  /-- Residue homomorphism `ρ : Â →+* κ`. -/
  ρ : R →+* κ
  ρ_surj : Function.Surjective ρ
  ρ_s : ρ s = 0
  /-- Every commutator in `Â` lies in `ŝ · Â`. -/
  comm_mem_s : ∀ x y : R, ∃ z : R, x * y - y * x = s * z
  /-- Number of generators of `I_1 = ker ρ` modulo `ŝ`. -/
  numGen : ℕ
  /-- Generators `g_1, ..., g_h ∈ ker ρ` of `I_1` modulo `ŝ`. -/
  gen : Fin numGen → R
  gen_mem : ∀ i, ρ (gen i) = 0
  gen_span : ∀ x : R, ρ x = 0 → ∃ (c : Fin numGen → R) (y : R), x = (∑ i, c i * gen i) + s * y
  /-- Finitely generated `Â`-module `M̂`. -/
  M : Type u
  [instAddCommGroup : AddCommGroup M]
  [instModule : Module R M]
  [instFinite : Module.Finite R M]
  s_reg_M : ∀ m : M, s • m = 0 → m = 0
  /-- Positive length `ℓ = length_Â(M̂ / ŝ M̂)`. -/
  ℓ : ℕ
  ℓ_pos : 1 ≤ ℓ
  length_quot_s : Module.length R (M ⧸ centralSmulSubmodule R s s_central M) = ℓ
  /-- Nilpotency bound `I_1^ℓ • M̂ ⊆ ŝ • M̂` (reflecting locality of `Â` at `I_1`). -/
  I1_pow_smul : ∀ (f : Fin ℓ → R), (∀ i, ρ (f i) = 0) →
    ∀ m : M, ∃ m' : M, (List.ofFn f).prod • m = s • m'
  /-- First witness element `a ∈ ker ρ`. -/
  a : R
  /-- Second witness element `b ∈ ker ρ`. -/
  b : R
  /-- Commutator quotient `c` with `a * b - b * a = s * c` and `ρ c ≠ 0`. -/
  c : R
  ρ_a : ρ a = 0
  ρ_b : ρ b = 0
  comm_ab : a * b - b * a = s * c
  ρ_c_ne : ρ c ≠ 0

attribute [instance] LocalDeformation.instRing LocalDeformation.instAlgRat
  LocalDeformation.instField LocalDeformation.instCharZero LocalDeformation.instAddCommGroup
  LocalDeformation.instModule LocalDeformation.instFinite

namespace LocalDeformation

variable (L : LocalDeformation.{u})

/-! ### 1. Powers of `I_1 = ker ρ`, `s`, and Commutator Bounds -/
/-- `s^j` is central in `L.R`. -/
theorem s_pow_central (j : ℕ) (x : L.R) : L.s ^ j * x = x * L.s ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, L.s_central, ← mul_assoc, ih, mul_assoc]
/-- The two-sided ideal `I_1 = ker ρ` as a left `L.R`-submodule of `L.R`. -/
@[expose] def I1 : Submodule L.R L.R where
  carrier := { x | L.ρ x = 0 }
  add_mem' := fun hx hy ↦ by change L.ρ (_ + _) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero L.ρ
  smul_mem' := by intro r x hx; change L.ρ (r * x) = 0; rw [map_mul, hx, mul_zero]
/-- Membership characterization for `I_1`. -/
theorem mem_I1_iff {x : L.R} : x ∈ L.I1 ↔ L.ρ x = 0 := by rfl
/-- `I_1` is closed under right multiplication. -/
theorem I1_mul_right {x : L.R} (hx : x ∈ L.I1) (r : L.R) : x * r ∈ L.I1 := by
  change L.ρ (x * r) = 0; rw [map_mul, L.mem_I1_iff.mp hx, zero_mul]
/-- `s ∈ I_1`. -/
theorem s_mem_I1 : L.s ∈ L.I1 := L.ρ_s
/-- Powers `I_1^i` as left `L.R`-submodules of `L.R`. -/
def I1Pow : ℕ → Submodule L.R L.R
  | 0 => ⊤
  | i + 1 => I1Pow i * L.I1
/-- `I_1^0 = ⊤`. -/
theorem I1Pow_zero : L.I1Pow 0 = ⊤ := by rfl
/-- `I_1^(i+1) = I_1^i * I_1`. -/
theorem I1Pow_succ (i : ℕ) : L.I1Pow (i + 1) = L.I1Pow i * L.I1 := by rfl
/-- `I_1^1 = I_1`. -/
theorem I1Pow_one : L.I1Pow 1 = L.I1 := by
  apply le_antisymm
  · rw [I1Pow_succ, I1Pow_zero, Submodule.mul_le]
    intro r _ x hx; exact L.I1.smul_mem r hx
  · intro x hx; rw [I1Pow_succ, I1Pow_zero]
    simpa [one_mul] using
      Submodule.mul_mem_mul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial) hx
/-- `I_1^i` is closed under right multiplication. -/
theorem I1Pow_mul_right (i : ℕ) {x : L.R} (hx : x ∈ L.I1Pow i) (r : L.R) :
    x * r ∈ L.I1Pow i := by
  cases i with
  | zero => trivial
  | succ i =>
    rw [I1Pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb; rw [mul_assoc]; exact Submodule.mul_mem_mul ha (L.I1_mul_right hb r)
    · intro a b ha hb; rw [add_mul]; exact add_mem ha hb
/-- `I_1^i * I_1^j = I_1^(i + j)`. -/
theorem I1Pow_mul_I1Pow (i j : ℕ) : L.I1Pow i * L.I1Pow j = L.I1Pow (i + j) := by
  induction j with
  | zero =>
    rw [add_zero, I1Pow_zero]
    apply le_antisymm
    · rw [Submodule.mul_le]; intro a ha r _; exact L.I1Pow_mul_right i ha r
    · intro a ha
      simpa [mul_one] using
        Submodule.mul_mem_mul ha (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
  | succ j ih =>
    rw [I1Pow_succ, ← Nat.add_assoc, I1Pow_succ, ← ih]
    apply le_antisymm
    · rw [Submodule.mul_le]; intro a ha x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro b hb c hc; rw [← mul_assoc]
        exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hb) hc
      · intro u v hu hv; rw [mul_add]; exact add_mem hu hv
    · rw [Submodule.mul_le]; intro x hx c hc
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb; rw [mul_assoc]
        exact Submodule.mul_mem_mul ha (Submodule.mul_mem_mul hb hc)
      · intro u v hu hv; rw [add_mul]; exact add_mem hu hv
/-- `I_1^i` is antitone in `i`. -/
theorem I1Pow_antitone : Antitone L.I1Pow := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [← L.I1Pow_mul_I1Pow, Submodule.mul_le]
  intro a ha b _; exact L.I1Pow_mul_right i ha b
/-- Principal two-sided ideal `(s^j)` as a left `L.R`-submodule of `L.R`. -/
@[expose] def sIdeal (j : ℕ) : Submodule L.R L.R where
  carrier := { x | ∃ y : L.R, x = y * L.s ^ j }
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (add_mul a b _).symm⟩
  zero_mem' := ⟨0, (zero_mul _).symm⟩
  smul_mem' := by rintro r _ ⟨y, rfl⟩; exact ⟨r * y, (mul_assoc r y _).symm⟩
/-- `s^j ∈ sIdeal j`. -/
theorem s_pow_mem_sIdeal (j : ℕ) : L.s ^ j ∈ L.sIdeal j := ⟨1, (one_mul _).symm⟩
/-- `sIdeal j` is closed under right multiplication. -/
theorem sIdeal_mul_right (j : ℕ) {x : L.R} (hx : x ∈ L.sIdeal j) (r : L.R) :
    x * r ∈ L.sIdeal j := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨y * r, by rw [mul_assoc, L.s_pow_central j r, ← mul_assoc]⟩
/-- `(s^j₁) * (s^j₂) = (s^(j₁ + j₂))`. -/
theorem sIdeal_mul_sIdeal (j₁ j₂ : ℕ) : L.sIdeal j₁ * L.sIdeal j₂ = L.sIdeal (j₁ + j₂) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨a * b, ?_⟩
    rw [mul_assoc, ← mul_assoc (L.s ^ j₁), L.s_pow_central j₁ b, mul_assoc, ← pow_add, ← mul_assoc]
  · rintro _ ⟨a, rfl⟩
    have h1 : a * L.s ^ j₁ ∈ L.sIdeal j₁ := ⟨a, rfl⟩
    have h2 : L.s ^ j₂ ∈ L.sIdeal j₂ := L.s_pow_mem_sIdeal j₂
    simpa [pow_add, mul_assoc] using Submodule.mul_mem_mul h1 h2
/-- `sIdeal j` commutes past `I1Pow i`. -/
theorem sIdeal_mul_I1Pow (j i : ℕ) : L.sIdeal j * L.I1Pow i = L.I1Pow i * L.sIdeal j := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ x hx
    have h : a * L.s ^ j * x = (a * x) * L.s ^ j := by
      rw [mul_assoc, L.s_pow_central j x, ← mul_assoc]
    rw [h]
    exact Submodule.mul_mem_mul ((L.I1Pow i).smul_mem a hx) (L.s_pow_mem_sIdeal j)
  · rw [Submodule.mul_le]
    rintro x hx _ ⟨a, rfl⟩
    have h : x * (a * L.s ^ j) = L.s ^ j * (x * a) := by
      rw [← mul_assoc, L.s_pow_central j (x * a)]
    rw [h]
    exact Submodule.mul_mem_mul (L.s_pow_mem_sIdeal j) (L.I1Pow_mul_right i hx a)
/-- `I1Pow i * sIdeal j` is closed under right multiplication. -/
theorem I1Pow_mul_sIdeal_mul_right (i j : ℕ) {x : L.R} (hx : x ∈ L.I1Pow i * L.sIdeal j)
    (r : L.R) : x * r ∈ L.I1Pow i * L.sIdeal j := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb; rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (L.sIdeal_mul_right j hb r)
  · intro a b ha hb; rw [add_mul]; exact add_mem ha hb
/-- Every commutator `[r, x]` with `x ∈ I_1^i` lies in `I_1^(i-1) * (s)`. -/
theorem comm_mem_I1Pow_mul_s (i : ℕ) (r : L.R) {x : L.R} (hx : x ∈ L.I1Pow i) :
    r * x - x * r ∈ L.I1Pow (i - 1) * L.sIdeal 1 := by
  induction i generalizing x with
  | zero =>
    obtain ⟨z, hz⟩ := L.comm_mem_s r x
    rw [Nat.zero_sub, I1Pow_zero, hz, L.s_central, ← one_mul (z * L.s)]
    exact Submodule.mul_mem_mul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
      ⟨z, by rw [pow_one]⟩
  | succ i ih =>
    rw [Nat.add_sub_cancel]
    rw [I1Pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hid : r * (a * b) - (a * b) * r = (r * a - a * r) * b + a * (r * b - b * r) := by
        noncomm_ring
      rw [hid]
      refine add_mem ?_ ?_
      · have h1 : r * a - a * r ∈ L.I1Pow (i - 1) * L.sIdeal 1 := ih ha
        have h2 : (r * a - a * r) * b ∈ L.I1Pow (i - 1) * L.sIdeal 1 * L.I1 :=
          Submodule.mul_mem_mul h1 hb
        have hle : L.I1Pow (i - 1) * L.sIdeal 1 * L.I1 ≤ L.I1Pow i * L.sIdeal 1 := by
          rw [Submodule.mul_le]; intro u hu v hv
          refine Submodule.mul_induction_on hu ?_ ?_
          · intro w hw z hz
            have hzw : z * v ∈ L.I1 * L.sIdeal 1 := by
              rw [← L.I1Pow_one, ← L.sIdeal_mul_I1Pow, L.I1Pow_one]
              exact Submodule.mul_mem_mul hz hv
            rw [mul_assoc]
            refine Submodule.mul_induction_on
              (C := fun t ↦ w * t ∈ L.I1Pow i * L.sIdeal 1) hzw ?_ ?_
            · intro p hp q hq
              rw [← mul_assoc w p q]
              have hwp : w * p ∈ L.I1Pow i := by
                have hle' : L.I1Pow (i - 1) * L.I1 ≤ L.I1Pow i := by
                  rw [← I1Pow_succ]; exact L.I1Pow_antitone (by omega)
                exact hle' (Submodule.mul_mem_mul hw hp)
              exact Submodule.mul_mem_mul hwp hq
            · intro c d hc hd; rw [mul_add]; exact add_mem hc hd
          · intro c d hc hd; rw [add_mul]; exact add_mem hc hd
        exact hle h2
      · obtain ⟨z, hz⟩ := L.comm_mem_s r b
        rw [hz, L.s_central]
        exact Submodule.mul_mem_mul ha ⟨z, by rw [pow_one]⟩
    · intro u v hu hv
      have hid : r * (u + v) - (u + v) * r = (r * u - u * r) + (r * v - v * r) := by noncomm_ring
      rw [hid]; exact add_mem hu hv
/-- Commutator of `x ∈ I_1^{i₁}` and `y ∈ I_1^{i₂}` lies in `I_1^{(i₁ - 1) + (i₂ - 1)} * (s)`. -/
theorem comm_I1Pow_I1Pow (i₁ i₂ : ℕ) {x y : L.R} (hx : x ∈ L.I1Pow i₁) (hy : y ∈ L.I1Pow i₂) :
    x * y - y * x ∈ L.I1Pow ((i₁ - 1) + (i₂ - 1)) * L.sIdeal 1 := by
  induction i₁ generalizing x with
  | zero =>
    rw [Nat.zero_sub, zero_add]; exact L.comm_mem_I1Pow_mul_s i₂ x hy
  | succ i₁ ih =>
    rw [Nat.add_sub_cancel]
    rw [I1Pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hid : (a * b) * y - y * (a * b) = a * (b * y - y * b) + (a * y - y * a) * b := by
        noncomm_ring
      rw [hid]
      refine add_mem ?_ ?_
      · have h1 : b * y - y * b ∈ L.I1Pow (i₂ - 1) * L.sIdeal 1 := L.comm_mem_I1Pow_mul_s i₂ b hy
        refine Submodule.mul_induction_on h1 ?_ ?_
        · intro u hu v hv
          rw [← mul_assoc]
          have hau : a * u ∈ L.I1Pow (i₁ + (i₂ - 1)) := by
            rw [← L.I1Pow_mul_I1Pow]; exact Submodule.mul_mem_mul ha hu
          exact Submodule.mul_mem_mul hau hv
        · intro u v hu hv; rw [mul_add]; exact add_mem hu hv
      · have h1 : a * y - y * a ∈ L.I1Pow ((i₁ - 1) + (i₂ - 1)) * L.sIdeal 1 := ih ha
        refine Submodule.mul_induction_on h1 ?_ ?_
        · intro u hu v hv
          have hvb : v * b ∈ L.I1 * L.sIdeal 1 := by
            rw [← L.I1Pow_one, ← L.sIdeal_mul_I1Pow, L.I1Pow_one]
            exact Submodule.mul_mem_mul hv hb
          rw [mul_assoc]
          refine Submodule.mul_induction_on
            (C := fun t ↦ u * t ∈ L.I1Pow (i₁ + (i₂ - 1)) * L.sIdeal 1) hvb ?_ ?_
          · intro p hp q hq
            rw [← mul_assoc u p q]
            have hup : u * p ∈ L.I1Pow (i₁ + (i₂ - 1)) := by
              have hle : L.I1Pow ((i₁ - 1) + (i₂ - 1)) * L.I1 ≤ L.I1Pow (i₁ + (i₂ - 1)) := by
                rw [← I1Pow_succ]; exact L.I1Pow_antitone (by omega)
              exact hle (Submodule.mul_mem_mul hu hp)
            exact Submodule.mul_mem_mul hup hq
          · intro c d hc hd; rw [mul_add]; exact add_mem hc hd
        · intro u v hu hv; rw [add_mul]; exact add_mem hu hv
    · intro u v hu hv
      have hid : (u + v) * y - y * (u + v) = (u * y - y * u) + (v * y - y * v) := by noncomm_ring
      rw [hid]; exact add_mem hu hv

/-! ### 2. The Weighted Filtrations `G_{p, q}` on `L.R` and `L.M` -/
/-- The `(p, q)`-weighted filtration `G_{p, q}^n` on `L.R` for `n : ℤ`. -/
@[expose] def G (p q : ℕ) (n : ℤ) : Submodule L.R L.R :=
  if n ≤ 0 then ⊤
  else ⨆ (i : ℕ) (j : ℕ) (_ : n ≤ (q : ℤ) * i + (p : ℤ) * j), L.I1Pow i * L.sIdeal j
/-- Definitional unfolding of `G`. -/
theorem G_def (p q : ℕ) (n : ℤ) :
    L.G p q n = if n ≤ 0 then ⊤
      else ⨆ (i : ℕ) (j : ℕ) (_ : n ≤ (q : ℤ) * i + (p : ℤ) * j), L.I1Pow i * L.sIdeal j := rfl
/-- `G p q n = ⊤` for `n ≤ 0`. -/
@[simp] theorem G_of_nonpos (p q : ℕ) {n : ℤ} (hn : n ≤ 0) : L.G p q n = ⊤ := by
  simp [G, hn]
/-- For `n ≤ q * i + p * j`, `I_1^i * (s^j) ≤ G p q n`. -/
theorem I1Pow_mul_sIdeal_le_G (p q : ℕ) {n : ℤ} {i j : ℕ}
    (h : n ≤ (q : ℤ) * i + (p : ℤ) * j) :
    L.I1Pow i * L.sIdeal j ≤ L.G p q n := by
  unfold G
  split_ifs with hn
  · exact le_top
  · exact le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le h le_rfl))
/-- `G p q` is antitone on `ℤ`. -/
theorem G_antitone (p q : ℕ) : Antitone (L.G p q) := by
  intro n m hnm
  unfold G
  split_ifs with hm hn
  · exact le_rfl
  · omega
  · exact le_top
  · exact iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun h ↦
      le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le (hnm.trans h) le_rfl))

/-- Induction principle for elements of `G p q n` when `0 < n`. -/
theorem G_induction (p q : ℕ) {n : ℤ} {P : L.R → Prop} {x : L.R}
    (hx : x ∈ L.G p q n) (hn : 0 < n)
    (hmem : ∀ (i j : ℕ), n ≤ (q : ℤ) * i + (p : ℤ) * j → ∀ u ∈ L.I1Pow i * L.sIdeal j, P u)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v)) : P x := by
  have hG : L.G p q n = ⨆ (i : ℕ), ⨆ (j : ℕ),
      ⨆ (_ : n ≤ (q : ℤ) * i + (p : ℤ) * j), L.I1Pow i * L.sIdeal j := by
    simp [G, show ¬ n ≤ 0 by omega]
  rw [hG] at hx
  refine Submodule.iSup_induction (motive := P) _ hx ?_ h0 hadd
  intro i u hu
  refine Submodule.iSup_induction (motive := P) _ hu ?_ h0 hadd
  intro j u hu
  exact Submodule.iSup_induction (motive := P) _ hu (fun hij u hu ↦ hmem i j hij u hu) h0 hadd

/-- `G p q n` is closed under right multiplication. -/
theorem G_mul_right (p q : ℕ) (n : ℤ) {x : L.R} (hx : x ∈ L.G p q n) (r : L.R) :
    x * r ∈ L.G p q n := by
  by_cases hn : n ≤ 0
  · rw [L.G_of_nonpos p q hn]; trivial
  · refine L.G_induction p q (P := fun u ↦ u * r ∈ L.G p q n) hx (by omega)
      (fun i j hij u hu ↦ ?_)
      (by rw [zero_mul]; exact zero_mem _) (fun a b ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    exact L.I1Pow_mul_sIdeal_le_G p q hij (L.I1Pow_mul_sIdeal_mul_right i j hu r)

/-- Helper: product of `I1Pow i₁ * sIdeal j₁` and `I1Pow i₂ * sIdeal j₂` lies in
`I1Pow (i₁ + i₂) * sIdeal (j₁ + j₂)`. -/
private theorem mul_I1Pow_sIdeal_le (i₁ j₁ i₂ j₂ : ℕ) :
    (L.I1Pow i₁ * L.sIdeal j₁) * (L.I1Pow i₂ * L.sIdeal j₂) ≤
      L.I1Pow (i₁ + i₂) * L.sIdeal (j₁ + j₂) := by
  rw [Submodule.mul_le]; intro a ha b hb
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro a₁ ha₁ a₂ ha₂
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro b₁ hb₁ b₂ hb₂
      have heq : a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by noncomm_ring
      rw [heq]
      have hswap : a₂ * b₁ ∈ L.I1Pow i₂ * L.sIdeal j₁ := by
        rw [← L.sIdeal_mul_I1Pow]; exact Submodule.mul_mem_mul ha₂ hb₁
      refine Submodule.mul_induction_on hswap ?_ ?_
      · intro c hc d hd
        have : a₁ * (c * d) * b₂ = (a₁ * c) * (d * b₂) := by noncomm_ring
        rw [this]
        exact Submodule.mul_mem_mul
          (L.I1Pow_mul_I1Pow i₁ i₂ ▸ Submodule.mul_mem_mul ha₁ hc)
          (L.sIdeal_mul_sIdeal j₁ j₂ ▸ Submodule.mul_mem_mul hd hb₂)
      · intro c d hc hd
        have : a₁ * (c + d) * b₂ = a₁ * c * b₂ + a₁ * d * b₂ := by noncomm_ring
        rw [this]; exact add_mem hc hd
    · intro c d hc hd; rw [mul_add]; exact add_mem hc hd
  · intro c d hc hd; rw [add_mul]; exact add_mem hc hd

/-- Multiplicativity `G p q n * G p q m ≤ G p q (n + m)` for all `n, m : ℤ`. -/
theorem G_mul_le (p q : ℕ) (n m : ℤ) : L.G p q n * L.G p q m ≤ L.G p q (n + m) := by
  by_cases hn : n ≤ 0
  · rw [L.G_of_nonpos p q hn, Submodule.mul_le]
    intro r _ y hy; exact L.G_antitone p q (by omega) ((L.G p q m).smul_mem r hy)
  · by_cases hm : m ≤ 0
    · rw [L.G_of_nonpos p q hm, Submodule.mul_le]
      intro x hx r _; exact L.G_antitone p q (by omega) (L.G_mul_right p q n hx r)
    · rw [Submodule.mul_le]; intro x hx y hy
      refine L.G_induction p q (P := fun u ↦ u * y ∈ L.G p q (n + m)) hx (by omega)
        (fun i₁ j₁ h₁ u hu ↦ ?_)
        (by rw [zero_mul]; exact zero_mem _) (fun a b ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
      refine L.G_induction p q (P := fun v ↦ u * v ∈ L.G p q (n + m)) hy (by omega)
        (fun i₂ j₂ h₂ v hv ↦ ?_)
        (by rw [mul_zero]; exact zero_mem _) (fun a b ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      exact L.I1Pow_mul_sIdeal_le_G p q (by push_cast; linarith)
        (L.mul_I1Pow_sIdeal_le i₁ j₁ i₂ j₂ (Submodule.mul_mem_mul hu hv))

/-- `s^j ∈ G p q (p * j)`. -/
theorem s_pow_mem_G (p q j : ℕ) : L.s ^ j ∈ L.G p q ((p : ℤ) * j) := by
  apply L.I1Pow_mul_sIdeal_le_G p q (i := 0) (j := j) (by simp)
  simpa [I1Pow_zero, one_mul] using
    Submodule.mul_mem_mul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
      (L.s_pow_mem_sIdeal j)

/-- `I_1 ≤ G p q q`. -/
theorem I1_le_G (p q : ℕ) : L.I1 ≤ L.G p q q := by
  intro x hx
  apply L.I1Pow_mul_sIdeal_le_G p q (i := 1) (j := 0) (by simp)
  rw [I1Pow_one]
  simpa [mul_one] using Submodule.mul_mem_mul hx (L.s_pow_mem_sIdeal 0)

/-- Commutator with an arbitrary element `r : L.R`:
`[r, G_{p, q}^n] ⊆ G_{p, q}^{n + p - q}` for all `n : ℤ`. -/
theorem comm_mem_G_left (p q : ℕ) (n : ℤ) (r : L.R) {x : L.R} (hx : x ∈ L.G p q n) :
    r * x - x * r ∈ L.G p q (n + p - q) := by
  by_cases hn : n ≤ 0
  · obtain ⟨z, hz⟩ := L.comm_mem_s r x
    have hs : r * x - x * r ∈ L.G p q p := by
      rw [hz]
      exact L.G_mul_right p q p (by simpa using L.s_pow_mem_G p q 1) z
    exact L.G_antitone p q (by omega) hs
  · refine L.G_induction p q (P := fun u ↦ r * u - u * r ∈ L.G p q (n + p - q)) hx (by omega)
      (fun i j hij u hu ↦ ?_)
      (by rw [mul_zero, zero_mul, sub_self]; exact zero_mem _)
      (fun u v hu hv ↦ by
        have : r * (u + v) - (u + v) * r = (r * u - u * r) + (r * v - v * r) := by noncomm_ring
        rw [this]; exact add_mem hu hv)
    refine Submodule.mul_induction_on hu ?_ ?_
    · rintro a ha _ ⟨y, rfl⟩
      have hcomm : r * (a * (y * L.s ^ j)) - (a * (y * L.s ^ j)) * r =
          (r * (a * y) - (a * y) * r) * L.s ^ j := by
        have h1 := L.s_pow_central j r
        calc r * (a * (y * L.s ^ j)) - a * (y * L.s ^ j) * r
            = r * (a * y) * L.s ^ j - (a * y) * (L.s ^ j * r) := by noncomm_ring
          _ = r * (a * y) * L.s ^ j - (a * y) * (r * L.s ^ j) := by rw [h1]
          _ = (r * (a * y) - (a * y) * r) * L.s ^ j := by noncomm_ring
      rw [hcomm]
      have h1 : r * (a * y) - (a * y) * r ∈ L.I1Pow (i - 1) * L.sIdeal 1 :=
        L.comm_mem_I1Pow_mul_s i r (L.I1Pow_mul_right i ha y)
      have hsj : L.s ^ j ∈ L.I1Pow 0 * L.sIdeal j := by
        rw [I1Pow_zero, ← one_mul (L.s ^ j)]
        exact Submodule.mul_mem_mul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
          (L.s_pow_mem_sIdeal j)
      have h2 : (r * (a * y) - (a * y) * r) * L.s ^ j ∈ L.I1Pow (i - 1) * L.sIdeal (j + 1) := by
        have hmul := L.mul_I1Pow_sIdeal_le (i - 1) 1 0 j
        rw [add_zero, add_comm 1 j] at hmul
        exact hmul (Submodule.mul_mem_mul h1 hsj)
      refine L.I1Pow_mul_sIdeal_le_G p q ?_ h2
      cases i with
      | zero => simp at hij ⊢; linarith
      | succ i => push_cast at hij ⊢; linarith
    · intro u v hu hv
      have : r * (u + v) - (u + v) * r = (r * u - u * r) + (r * v - v * r) := by noncomm_ring
      rw [this]; exact add_mem hu hv

/-- Commutator drop `[G_{p, q}^n, G_{p, q}^m] ⊆ G_{p, q}^{n + m + p - 2q}` for all `n, m : ℤ`. -/
theorem comm_mem_G (p q : ℕ) (n m : ℤ) {x y : L.R}
    (hx : x ∈ L.G p q n) (hy : y ∈ L.G p q m) :
    x * y - y * x ∈ L.G p q (n + m + p - 2 * q) := by
  by_cases hn : n ≤ 0
  · exact L.G_antitone p q (by omega) (L.comm_mem_G_left p q m x hy)
  · by_cases hm : m ≤ 0
    · have h := L.comm_mem_G_left p q n y hx
      have hneg : x * y - y * x = -(y * x - x * y) := by noncomm_ring
      rw [hneg]; exact neg_mem (L.G_antitone p q (by omega) h)
    · refine L.G_induction p q (P := fun u ↦ u * y - y * u ∈ L.G p q (n + m + p - 2 * q))
        hx (by omega) (fun i₁ j₁ h₁ u hu ↦ ?_)
        (by rw [zero_mul, mul_zero, sub_self]; exact zero_mem _)
        (fun c d hc hd ↦ by
          have : (c + d) * y - y * (c + d) = (c * y - y * c) + (d * y - y * d) := by noncomm_ring
          rw [this]; exact add_mem hc hd)
      refine L.G_induction p q (P := fun v ↦ u * v - v * u ∈ L.G p q (n + m + p - 2 * q))
        hy (by omega) (fun i₂ j₂ h₂ v hv ↦ ?_)
        (by rw [mul_zero, zero_mul, sub_self]; exact zero_mem _)
        (fun c d hc hd ↦ by
          have : u * (c + d) - (c + d) * u = (u * c - c * u) + (u * d - d * u) := by noncomm_ring
          rw [this]; exact add_mem hc hd)
      refine Submodule.mul_induction_on hu ?_ ?_
      · rintro a ha _ ⟨y₁, rfl⟩
        refine Submodule.mul_induction_on hv ?_ ?_
        · rintro b hb _ ⟨y₂, rfl⟩
          have hcomm :
              (a * (y₁ * L.s ^ j₁)) * (b * (y₂ * L.s ^ j₂)) -
                (b * (y₂ * L.s ^ j₂)) * (a * (y₁ * L.s ^ j₁)) =
              ((a * y₁) * (b * y₂) - (b * y₂) * (a * y₁)) * L.s ^ (j₁ + j₂) := by
            have hc1 := L.s_pow_central j₁ (b * y₂)
            have hc2 := L.s_pow_central j₂ (a * y₁)
            have hc3 := L.s_pow_central j₁ (L.s ^ j₂)
            calc a * (y₁ * L.s ^ j₁) * (b * (y₂ * L.s ^ j₂)) -
                  b * (y₂ * L.s ^ j₂) * (a * (y₁ * L.s ^ j₁))
                = (a * y₁) * (L.s ^ j₁ * (b * y₂)) * L.s ^ j₂ -
                    (b * y₂) * (L.s ^ j₂ * (a * y₁)) * L.s ^ j₁ := by noncomm_ring
              _ = (a * y₁) * ((b * y₂) * L.s ^ j₁) * L.s ^ j₂ -
                    (b * y₂) * ((a * y₁) * L.s ^ j₂) * L.s ^ j₁ := by rw [hc1, hc2]
              _ = (a * y₁) * (b * y₂) * (L.s ^ j₁ * L.s ^ j₂) -
                    (b * y₂) * (a * y₁) * (L.s ^ j₂ * L.s ^ j₁) := by noncomm_ring
              _ = (a * y₁) * (b * y₂) * (L.s ^ j₁ * L.s ^ j₂) -
                    (b * y₂) * (a * y₁) * (L.s ^ j₁ * L.s ^ j₂) := by rw [hc3]
              _ = ((a * y₁) * (b * y₂) - (b * y₂) * (a * y₁)) * L.s ^ (j₁ + j₂) := by
                  rw [pow_add]; noncomm_ring
          rw [hcomm]
          have hc := L.comm_I1Pow_I1Pow i₁ i₂
            (L.I1Pow_mul_right i₁ ha y₁) (L.I1Pow_mul_right i₂ hb y₂)
          have hmul := L.mul_I1Pow_sIdeal_le ((i₁ - 1) + (i₂ - 1)) 1 0 (j₁ + j₂)
          rw [add_zero, add_comm 1 (j₁ + j₂)] at hmul
          have hsj : L.s ^ (j₁ + j₂) ∈ L.I1Pow 0 * L.sIdeal (j₁ + j₂) := by
            rw [I1Pow_zero, ← one_mul (L.s ^ (j₁ + j₂))]
            exact Submodule.mul_mem_mul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
              (L.s_pow_mem_sIdeal (j₁ + j₂))
          have hmem : ((a * y₁) * (b * y₂) - (b * y₂) * (a * y₁)) * L.s ^ (j₁ + j₂) ∈
              L.I1Pow ((i₁ - 1) + (i₂ - 1)) * L.sIdeal (j₁ + j₂ + 1) :=
            hmul (Submodule.mul_mem_mul hc hsj)
          refine L.I1Pow_mul_sIdeal_le_G p q ?_ hmem
          cases i₁ <;> cases i₂ <;> push_cast at h₁ h₂ ⊢ <;> linarith
        · intro c d hc hd
          have : (a * (y₁ * L.s ^ j₁)) * (c + d) - (c + d) * (a * (y₁ * L.s ^ j₁)) =
              ((a * (y₁ * L.s ^ j₁)) * c - c * (a * (y₁ * L.s ^ j₁))) +
              ((a * (y₁ * L.s ^ j₁)) * d - d * (a * (y₁ * L.s ^ j₁))) := by noncomm_ring
          rw [this]; exact add_mem hc hd
      · intro c d hc hd
        have : (c + d) * v - v * (c + d) = (c * v - v * c) + (d * v - v * d) := by noncomm_ring
        rw [this]; exact add_mem hc hd

/-- The induced `(p, q)`-weighted filtration `G_{p, q}^n M = G_{p, q}^n • M` on `L.M`. -/
@[expose] def GM (p q : ℕ) (n : ℤ) : Submodule L.R L.M :=
  L.G p q n • (⊤ : Submodule L.R L.M)
/-- Definitional unfolding of `GM`. -/
theorem GM_def (p q : ℕ) (n : ℤ) : L.GM p q n = L.G p q n • (⊤ : Submodule L.R L.M) := rfl
/-- `GM p q n = ⊤` for `n ≤ 0`. -/
@[simp] theorem GM_of_nonpos (p q : ℕ) {n : ℤ} (hn : n ≤ 0) : L.GM p q n = ⊤ := by
  rw [GM, L.G_of_nonpos p q hn]
  apply le_antisymm le_top
  intro m _
  rw [← one_smul L.R m]
  exact Submodule.smul_mem_smul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial) trivial

/-- `GM p q` is antitone on `ℤ`. -/
theorem GM_antitone (p q : ℕ) : Antitone (L.GM p q) := by
  intro n m hnm
  rw [GM, GM, Submodule.smul_le]
  intro r hr x hx
  exact Submodule.smul_mem_smul (L.G_antitone p q hnm hr) hx

/-- `G p q n • GM p q m ≤ GM p q (n + m)` for all `n, m : ℤ`. -/
theorem G_smul_GM_le (p q : ℕ) (n m : ℤ) : L.G p q n • L.GM p q m ≤ L.GM p q (n + m) := by
  rw [GM, GM, Submodule.smul_le]
  intro r hr x hx
  refine Submodule.smul_induction_on hx ?_ (fun u v hu hv ↦ by rw [smul_add]; exact add_mem hu hv)
  intro r' hr' y _
  rw [smul_smul]
  exact Submodule.smul_mem_smul (L.G_mul_le p q n m (Submodule.mul_mem_mul hr hr')) trivial

/-- `r ∈ G p q n` and `x ∈ GM p q m` imply `r • x ∈ GM p q (n + m)`. -/
theorem smul_mem_GM (p q : ℕ) {n m : ℤ} {r : L.R} {x : L.M}
    (hr : r ∈ L.G p q n) (hx : x ∈ L.GM p q m) : r • x ∈ L.GM p q (n + m) :=
  L.G_smul_GM_le p q n m (Submodule.smul_mem_smul hr hx)

/-- `s^k • M` as an `L.R`-submodule of `L.M`. -/
@[expose] def sPowSubmodule (k : ℕ) : Submodule L.R L.M :=
  centralSmulSubmodule L.R (L.s ^ k) (L.s_pow_central k) L.M

/-- `sPowSubmodule k ≤ GM p q (p * k)`. -/
theorem sPowSubmodule_le_GM (p q k : ℕ) : L.sPowSubmodule k ≤ L.GM p q ((p : ℤ) * k) := by
  rintro _ ⟨m, rfl⟩
  exact Submodule.smul_mem_smul (L.s_pow_mem_G p q k) trivial

/-! ### 3. Associated Graded Pieces `GrR`, `GrM` and `κ`-Vector Space Structures -/

/-- Degree-`n` graded piece `G_{p, q}^n / G_{p, q}^{n+1}` of `L.R`. -/
abbrev GrR (p q n : ℕ) : Type u :=
  L.G p q n ⧸ (L.G p q (n + 1)).comap (L.G p q n).subtype

/-- Degree-`n` graded piece `G_{p, q}^n M / G_{p, q}^{n+1} M` of `L.M`. -/
abbrev GrM (p q n : ℕ) : Type u :=
  L.GM p q n ⧸ (L.GM p q (n + 1)).comap (L.GM p q n).subtype

/-- Quotient map `G_{p, q}^n →ₗ[L.R] GrR p q n`. -/
@[expose] noncomputable def mkGrR (p q n : ℕ) : L.G p q n →ₗ[L.R] L.GrR p q n :=
  Submodule.mkQ _

/-- Quotient map `G_{p, q}^n M →ₗ[L.R] GrM p q n`. -/
@[expose] noncomputable def mkGrM (p q n : ℕ) : L.GM p q n →ₗ[L.R] L.GrM p q n :=
  Submodule.mkQ _

/-- Kernel characterization for `mkGrR`. -/
theorem mkGrR_eq_zero_iff (p q n : ℕ) (x : L.G p q n) :
    L.mkGrR p q n x = 0 ↔ x.1 ∈ L.G p q (n + 1) := by
  rw [mkGrR, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl

/-- Kernel characterization for `mkGrM`. -/
theorem mkGrM_eq_zero_iff (p q n : ℕ) (x : L.GM p q n) :
    L.mkGrM p q n x = 0 ↔ x.1 ∈ L.GM p q (n + 1) := by
  rw [mkGrM, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl

/-- `I_1` annihilates `GrR p q n` whenever `1 ≤ q`. -/
theorem I1_smul_grR_eq_zero {p q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    {r : L.R} (hr : L.ρ r = 0) (x : L.GrR p q n) : r • x = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change L.mkGrR p q n (r • u) = 0
  rw [L.mkGrR_eq_zero_iff]
  have h1 : r * u.1 ∈ L.G p q (q + n) :=
    L.G_mul_le p q q n (Submodule.mul_mem_mul (L.I1_le_G p q hr) u.2)
  exact L.G_antitone p q (by omega) h1

/-- `I_1` annihilates `GrM p q n` whenever `1 ≤ q`. -/
theorem I1_smul_grM_eq_zero {p q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    {r : L.R} (hr : L.ρ r = 0) (x : L.GrM p q n) : r • x = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change L.mkGrM p q n (r • u) = 0
  rw [L.mkGrM_eq_zero_iff]
  have h1 : r • u.1 ∈ L.GM p q (q + n) := L.smul_mem_GM p q (L.I1_le_G p q hr) u.2
  exact L.GM_antitone p q (by omega) h1

/-- Any `L.R`-module killed by `I_1 = ker ρ` inherits a canonical `L.κ`-vector space structure. -/
@[instance_reducible]
noncomputable def moduleKappaOfI1Zero {N : Type u} [AddCommGroup N] [Module L.R N]
    (hkill : ∀ r : L.R, L.ρ r = 0 → ∀ x : N, r • x = 0) : Module L.κ N where
  smul c x := (L.ρ_surj c).choose • x
  one_smul x := by
    have h : L.ρ ((L.ρ_surj 1).choose - 1) = 0 := by
      rw [map_sub, (L.ρ_surj 1).choose_spec, map_one, sub_self]
    have h0 := hkill _ h x
    rw [sub_smul, one_smul, sub_eq_zero] at h0; exact h0
  mul_smul c₁ c₂ x := by
    have h : L.ρ ((L.ρ_surj (c₁ * c₂)).choose -
        (L.ρ_surj c₁).choose * (L.ρ_surj c₂).choose) = 0 := by
      rw [map_sub, map_mul, (L.ρ_surj _).choose_spec, (L.ρ_surj c₁).choose_spec,
        (L.ρ_surj c₂).choose_spec, sub_self]
    have h0 := hkill _ h x
    rw [sub_smul, mul_smul, sub_eq_zero] at h0; exact h0
  smul_zero c := smul_zero _
  smul_add c x y := smul_add _ x y
  add_smul c₁ c₂ x := by
    have h : L.ρ ((L.ρ_surj (c₁ + c₂)).choose -
        ((L.ρ_surj c₁).choose + (L.ρ_surj c₂).choose)) = 0 := by
      rw [map_sub, map_add, (L.ρ_surj _).choose_spec, (L.ρ_surj c₁).choose_spec,
        (L.ρ_surj c₂).choose_spec, sub_self]
    have h0 := hkill _ h x
    rw [sub_smul, add_smul, sub_eq_zero] at h0; exact h0
  zero_smul x := by
    have h : L.ρ (L.ρ_surj 0).choose = 0 := (L.ρ_surj 0).choose_spec
    exact hkill _ h x

/-- Formula for the induced `L.κ`-action: `(L.ρ r) • x = r • x`. -/
theorem moduleKappaOfI1Zero_smul {N : Type u} [AddCommGroup N] [Module L.R N]
    (hkill : ∀ r : L.R, L.ρ r = 0 → ∀ x : N, r • x = 0) (r : L.R) (x : N) :
    let _ := L.moduleKappaOfI1Zero hkill
    L.ρ r • x = r • x := by
  let _ := L.moduleKappaOfI1Zero hkill
  change (L.ρ_surj (L.ρ r)).choose • x = r • x
  have h : L.ρ ((L.ρ_surj (L.ρ r)).choose - r) = 0 := by
    rw [map_sub, (L.ρ_surj (L.ρ r)).choose_spec, sub_self]
  have h0 := hkill _ h x
  rwa [sub_smul, sub_eq_zero] at h0

/-- The `L.R`-length equals the `L.κ`-length on any `L.R`-module killed by `I_1 = ker ρ`. -/
theorem length_eq_length_kappa_of_I1Zero {N : Type u} [AddCommGroup N] [Module L.R N]
    (hkill : ∀ r : L.R, L.ρ r = 0 → ∀ x : N, r • x = 0) :
    let _ := L.moduleKappaOfI1Zero hkill
    Module.length L.R N = Module.length L.κ N := by
  let _ := L.moduleKappaOfI1Zero hkill
  have _ : RingHomSurjective L.ρ := ⟨L.ρ_surj⟩
  let idS : N →ₛₗ[L.ρ] N :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (L.moduleKappaOfI1Zero_smul hkill r x).symm }
  unfold Module.length; rw [WithBot.unbot_inj]
  exact Order.krullDim_eq_of_orderIso
    (Submodule.orderIsoMapComapOfBijective idS Function.bijective_id)

/-! ### 4. Length and Dimension Bound `∑_{n < p k} finrank_κ (GrM p q n) ≤ k * ℓ` -/

/-- `Module.length L.R (L.M ⧸ L.sPowSubmodule k) = k * L.ℓ`. -/
theorem length_quot_s_pow (k : ℕ) :
    Module.length L.R (L.M ⧸ L.sPowSubmodule k) = (k : ℕ∞) * L.ℓ := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Module.length_eq_zero_iff]
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq]
    exact ⟨a - b, by simp⟩
  | succ k ih =>
    have hle : L.sPowSubmodule (k + 1) ≤ L.sPowSubmodule k := by
      rintro _ ⟨m, rfl⟩; exact ⟨L.s • m, by rw [pow_succ, mul_smul]⟩
    let π : (L.M ⧸ L.sPowSubmodule (k + 1)) →ₗ[L.R] (L.M ⧸ L.sPowSubmodule k) :=
      Submodule.factor hle
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
    let f0 : L.M →ₗ[L.R] (L.M ⧸ L.sPowSubmodule (k + 1)) :=
      { toFun := fun m ↦ Submodule.Quotient.mk (L.s ^ k • m)
        map_add' := fun x y ↦ by rw [smul_add, Submodule.Quotient.mk_add]
        map_smul' := fun r m ↦ by
          change Submodule.Quotient.mk (L.s ^ k • (r • m)) =
            r • Submodule.Quotient.mk (L.s ^ k • m)
          rw [smul_smul, L.s_pow_central, ← smul_smul]; rfl }
    have hf0_ker : LinearMap.ker f0 = centralSmulSubmodule L.R L.s L.s_central L.M := by
      ext m; rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (L.s ^ k • m) = (0 : L.M ⧸ L.sPowSubmodule (k + 1)) ↔
        ∃ m', m = L.s • m'
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨m', hm'⟩
        have hreg : ∀ j (x : L.M), L.s ^ j • x = 0 → x = 0 := by
          intro j; induction j with
          | zero => intro x hx; simpa using hx
          | succ j ihj =>
            intro x hx; rw [pow_succ', mul_smul] at hx
            exact ihj _ (L.s_reg_M _ hx)
        refine ⟨m', sub_eq_zero.mp (hreg k _ ?_)⟩
        rw [smul_sub, hm', pow_succ, mul_smul, sub_self]
      · rintro ⟨m', rfl⟩; exact ⟨m', by rw [pow_succ, mul_smul]⟩
    let ι : (L.M ⧸ centralSmulSubmodule L.R L.s L.s_central L.M) →ₗ[L.R]
        (L.M ⧸ L.sPowSubmodule (k + 1)) :=
      Submodule.liftQ _ f0 (hf0_ker ▸ le_rfl)
    have hι_inj : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hf0_ker, Submodule.mkQ_map_self]
    have hexact : Function.Exact ι π := by
      rw [LinearMap.exact_iff]; ext x; rw [LinearMap.mem_ker, LinearMap.mem_range]
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk m = (0 : L.M ⧸ L.sPowSubmodule k) ↔
        ∃ y, ι y = Submodule.Quotient.mk m
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨Submodule.Quotient.mk u, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hdiff : L.s ^ k • u - m ∈ L.sPowSubmodule (k + 1) :=
          (Submodule.Quotient.eq _).mp hy
        have hm : m = L.s ^ k • u - (L.s ^ k • u - m) := by abel
        rw [hm]; exact sub_mem ⟨u, rfl⟩ (hle hdiff)
    rw [Module.length_eq_add_of_exact ι π hι_inj hπ_surj hexact, L.length_quot_s, ih]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Sum of `L.R`-lengths of `GrM p q n` for `n < N` equals
`Module.length L.R (L.M ⧸ L.GM p q N)`. -/
theorem sum_length_grM_eq (p q N : ℕ) :
    ∑ n ∈ Finset.range N, Module.length L.R (L.GrM p q n) =
      Module.length L.R (L.M ⧸ L.GM p q N) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, Nat.cast_zero, L.GM_of_nonpos p q le_rfl]
    symm; rw [Module.length_eq_zero_iff]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : L.GM p q (N + 1 : ℕ) ≤ L.GM p q (N : ℕ) := L.GM_antitone p q (by omega)
    let π : (L.M ⧸ L.GM p q (N + 1 : ℕ)) →ₗ[L.R] (L.M ⧸ L.GM p q (N : ℕ)) :=
      Submodule.factor hle
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
    let f0 : L.GM p q (N : ℕ) →ₗ[L.R] (L.M ⧸ L.GM p q (N + 1 : ℕ)) :=
      (Submodule.mkQ (L.GM p q (N + 1 : ℕ))).comp (L.GM p q (N : ℕ)).subtype
    have hf0_ker : LinearMap.ker f0 =
        (L.GM p q ((N : ℤ) + 1)).comap (L.GM p q (N : ℕ)).subtype := by
      ext ⟨x, hx⟩; simp [f0, Submodule.Quotient.mk_eq_zero]
    let ι : L.GrM p q N →ₗ[L.R] (L.M ⧸ L.GM p q (N + 1 : ℕ)) :=
      Submodule.liftQ _ f0 (hf0_ker ▸ le_rfl)
    have hι_inj : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hf0_ker, Submodule.mkQ_map_self]
    have hexact : Function.Exact ι π := by
      rw [LinearMap.exact_iff]; ext x; rw [LinearMap.mem_ker, LinearMap.mem_range]
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk m = (0 : L.M ⧸ L.GM p q (N : ℕ)) ↔
        ∃ y, ι y = Submodule.Quotient.mk m
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hm; exact ⟨Submodule.Quotient.mk ⟨m, hm⟩, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hdiff : u - m ∈ L.GM p q (N + 1 : ℕ) := (Submodule.Quotient.eq _).mp hy
        have hm : m = u - (u - m) := by abel
        rw [hm]; exact sub_mem hu (hle hdiff)
    rw [Module.length_eq_add_of_exact ι π hι_inj hπ_surj hexact, add_comm]

/-- `Module.length L.R (L.M ⧸ L.GM p q (p * k)) ≤ k * L.ℓ`. -/
theorem length_quot_GM_le (p q k : ℕ) :
    Module.length L.R (L.M ⧸ L.GM p q (p * k : ℕ)) ≤ (k : ℕ∞) * L.ℓ := by
  have hle : L.sPowSubmodule k ≤ L.GM p q (p * k : ℕ) := by
    simpa [Nat.cast_mul] using L.sPowSubmodule_le_GM p q k
  have hsurj := Submodule.factor_surjective hle
  rw [← L.length_quot_s_pow k]
  exact Module.length_le_of_surjective (Submodule.factor hle) hsurj

/-- The canonical `L.κ`-vector space structure on `GrM p q n` when `1 ≤ q`. -/
@[expose, instance_reducible]
noncomputable def grMModuleKappa {p q : ℕ} (hq : 1 ≤ q) (n : ℕ) : Module L.κ (L.GrM p q n) :=
  L.moduleKappaOfI1Zero (fun _ hr x ↦ L.I1_smul_grM_eq_zero hq n hr x)

/-- Each `GrM p q n` has finite `L.κ`-dimension whenever `1 ≤ p` and `1 ≤ q`. -/
theorem finite_grM {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (n : ℕ) :
    let _ : Module L.κ (L.GrM p q n) := L.grMModuleKappa hq n
    Module.Finite L.κ (L.GrM p q n) := by
  let _ : Module L.κ (L.GrM p q n) := L.grMModuleKappa hq n
  have hlt : Module.length L.κ (L.GrM p q n) < ⊤ := by
    rw [← L.length_eq_length_kappa_of_I1Zero (fun _ hr x ↦ L.I1_smul_grM_eq_zero hq n hr x)]
    have hmem : n ∈ Finset.range (p * (n + 1)) := by
      rw [Finset.mem_range]; nlinarith
    have h1 : Module.length L.R (L.GrM p q n) ≤
        ∑ m ∈ Finset.range (p * (n + 1)), Module.length L.R (L.GrM p q m) :=
      Finset.single_le_sum (f := fun m ↦ Module.length L.R (L.GrM p q m)) (fun _ _ ↦ bot_le) hmem
    rw [L.sum_length_grM_eq] at h1
    exact lt_of_le_of_lt (h1.trans (L.length_quot_GM_le p q (n + 1)))
      (WithTop.mul_lt_top (WithTop.coe_lt_top _) (WithTop.coe_lt_top _))
  have hnoeth : IsNoetherian L.κ (L.GrM p q n) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlt.ne)).1
  exact Module.Finite.of_fg_top (hnoeth.noetherian ⊤)

/-- Key dimension bound: `∑_{n < p * k} finrank_κ (GrM p q n) ≤ k * ℓ`. -/
theorem sum_finrank_grM_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : ℕ) :
    ∑ n ∈ Finset.range (p * k),
      @Module.finrank L.κ (L.GrM p q n) _ _ (L.grMModuleKappa hq n) ≤ k * L.ℓ := by
  have hcast :
      ((∑ n ∈ Finset.range (p * k),
        @Module.finrank L.κ (L.GrM p q n) _ _ (L.grMModuleKappa hq n) : ℕ) : ℕ∞) ≤
        ((k * L.ℓ : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum, Nat.cast_mul]
    calc ∑ n ∈ Finset.range (p * k),
          ((@Module.finrank L.κ (L.GrM p q n) _ _ (L.grMModuleKappa hq n) : ℕ) : ℕ∞)
        = ∑ n ∈ Finset.range (p * k), Module.length L.R (L.GrM p q n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          let _ : Module L.κ (L.GrM p q n) := L.grMModuleKappa hq n
          have _ : Module.Finite L.κ (L.GrM p q n) := L.finite_grM hp hq n
          rw [L.length_eq_length_kappa_of_I1Zero (fun _ hr x ↦ L.I1_smul_grM_eq_zero hq n hr x),
            Module.length_eq_finrank L.κ (L.GrM p q n)]
      _ = Module.length L.R (L.M ⧸ L.GM p q (p * k : ℕ)) := L.sum_length_grM_eq p q (p * k)
      _ ≤ (k : ℕ∞) * L.ℓ := L.length_quot_GM_le p q k
  exact_mod_cast hcast

/-! ### 5. Graded Multiplication, Commutativity, Finite Generation, and Noetherianity -/

/-- Left multiplication by `x : G p q n` as `GrR p q m →+ GrR p q (n + m)`. -/
noncomputable def grRMulLeft (p q n m : ℕ) (x : L.G p q n) :
    L.GrR p q m →+ L.GrR p q (n + m) :=
  QuotientAddGroup.lift ((L.G p q (m + 1)).comap (L.G p q m).subtype).toAddSubgroup
    { toFun := fun y ↦ L.mkGrR p q (n + m)
        ⟨x.1 * y.1, by
          have h := L.G_mul_le p q n m (Submodule.mul_mem_mul x.2 y.2)
          simpa [Nat.cast_add] using h⟩
      map_zero' := by
        change L.mkGrR p q (n + m) ⟨x.1 * 0, _⟩ = 0; rw [L.mkGrR_eq_zero_iff]; simp
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]
        exact congrArg (L.mkGrR p q (n + m)) (Subtype.ext (mul_add x.1 y₁.1 y₂.1)) } <| by
    intro y hy
    change y.1 ∈ L.G p q ((m : ℤ) + 1) at hy
    change L.mkGrR p q (n + m) ⟨x.1 * y.1, _⟩ = 0
    rw [L.mkGrR_eq_zero_iff]
    have h := L.G_mul_le p q n ((m : ℤ) + 1) (Submodule.mul_mem_mul x.2 hy)
    exact L.G_antitone p q (by push_cast; omega) h

/-- Homogeneous multiplication `GrR p q n →+ GrR p q m →+ GrR p q (n + m)`. -/
noncomputable def grRMul (p q n m : ℕ) : L.GrR p q n →+ L.GrR p q m →+ L.GrR p q (n + m) :=
  QuotientAddGroup.lift ((L.G p q (n + 1)).comap (L.G p q n).subtype).toAddSubgroup
    { toFun := L.grRMulLeft p q n m
      map_zero' := by
        ext y; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change L.mkGrR p q (n + m) ⟨0 * u.1, _⟩ = 0; rw [L.mkGrR_eq_zero_iff]; simp
      map_add' := fun x₁ x₂ ↦ by
        ext y; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change L.mkGrR p q (n + m) ⟨(x₁.1 + x₂.1) * u.1, _⟩ =
          L.mkGrR p q (n + m) ⟨x₁.1 * u.1, _⟩ + L.mkGrR p q (n + m) ⟨x₂.1 * u.1, _⟩
        rw [← map_add]
        exact congrArg (L.mkGrR p q (n + m)) (Subtype.ext (add_mul x₁.1 x₂.1 u.1)) } <| by
    intro x hx
    change x.1 ∈ L.G p q ((n : ℤ) + 1) at hx
    ext y; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change L.mkGrR p q (n + m) ⟨x.1 * u.1, _⟩ = 0
    rw [L.mkGrR_eq_zero_iff]
    have h := L.G_mul_le p q ((n : ℤ) + 1) m (Submodule.mul_mem_mul hx u.2)
    exact L.G_antitone p q (by push_cast; omega) h

/-- Formula for `grRMul` on generators. -/
theorem grRMul_mk (p q n m : ℕ) (x : L.G p q n) (y : L.G p q m) :
    L.grRMul p q n m (L.mkGrR p q n x) (L.mkGrR p q m y) =
      L.mkGrR p q (n + m) ⟨x.1 * y.1, by
        simpa [Nat.cast_add] using L.G_mul_le p q n m (Submodule.mul_mem_mul x.2 y.2)⟩ := by rfl

/-- Homogeneous scalar multiplication `GrR p q n →+ GrM p q m →+ GrM p q (n + m)`. -/
noncomputable def grMSmul (p q n m : ℕ) : L.GrR p q n →+ L.GrM p q m →+ L.GrM p q (n + m) :=
  QuotientAddGroup.lift _
    { toFun := fun x ↦
        QuotientAddGroup.lift _
          { toFun := fun y ↦ L.mkGrM p q (n + m)
              ⟨x.1 • y.1, by
                simpa [Nat.cast_add] using L.smul_mem_GM p q x.2 y.2⟩
            map_zero' := by
              change L.mkGrM p q (n + m) ⟨x.1 • 0, _⟩ = 0; rw [L.mkGrM_eq_zero_iff]; simp
            map_add' := fun y₁ y₂ ↦ by
              rw [← map_add]
              exact congrArg (L.mkGrM p q (n + m)) (Subtype.ext (smul_add x.1 y₁.1 y₂.1)) } <| by
          intro y hy
          change y.1 ∈ L.GM p q ((m : ℤ) + 1) at hy
          change L.mkGrM p q (n + m) ⟨x.1 • y.1, _⟩ = 0
          rw [L.mkGrM_eq_zero_iff]
          exact L.GM_antitone p q (by push_cast; omega) (L.smul_mem_GM p q x.2 hy)
      map_zero' := by
        ext y; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change L.mkGrM p q (n + m) ⟨(0 : L.R) • u.1, _⟩ = 0; rw [L.mkGrM_eq_zero_iff]; simp
      map_add' := fun x₁ x₂ ↦ by
        ext y; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change L.mkGrM p q (n + m) ⟨(x₁.1 + x₂.1) • u.1, _⟩ =
          L.mkGrM p q (n + m) ⟨x₁.1 • u.1, _⟩ + L.mkGrM p q (n + m) ⟨x₂.1 • u.1, _⟩
        rw [← map_add]
        exact congrArg (L.mkGrM p q (n + m)) (Subtype.ext (add_smul x₁.1 x₂.1 u.1)) } <| by
    intro x hx
    change x.1 ∈ L.G p q ((n : ℤ) + 1) at hx
    ext y; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change L.mkGrM p q (n + m) ⟨x.1 • u.1, _⟩ = 0
    rw [L.mkGrM_eq_zero_iff]
    exact L.GM_antitone p q (by push_cast; omega) (L.smul_mem_GM p q hx u.2)

/-- Formula for `grMSmul` on generators. -/
theorem grMSmul_mk (p q n m : ℕ) (x : L.G p q n) (y : L.GM p q m) :
    L.grMSmul p q n m (L.mkGrR p q n x) (L.mkGrM p q m y) =
      L.mkGrM p q (n + m) ⟨x.1 • y.1, by
        simpa [Nat.cast_add] using L.smul_mem_GM p q x.2 y.2⟩ := by rfl

/-- Helper for heterogeneous equality in `GrR p q`. -/
private theorem mkGrR_heq (p q : ℕ) {n m : ℕ} (h : n = m) (x : L.G p q n) (y : L.G p q m)
    (hxy : x.1 = y.1) : HEq (L.mkGrR p q n x) (L.mkGrR p q m y) := by
  subst h; rw [heq_eq_eq]; exact congrArg (L.mkGrR p q n) (Subtype.ext hxy)

/-- `GradedMonoid.GOne` instance on `L.GrR p q`. -/
noncomputable instance grRingGOne (p q : ℕ) : GradedMonoid.GOne (L.GrR p q) where
  one := L.mkGrR p q 0 ⟨1, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩

/-- `GradedMonoid.GMul` instance on `L.GrR p q`. -/
noncomputable instance grRingGMul (p q : ℕ) : GradedMonoid.GMul (L.GrR p q) where
  mul {i j} x y := L.grRMul p q i j x y

/-- `DirectSum.GRing` instance on `L.GrR p q`. -/
noncomputable instance grRingGRing (p q : ℕ) : DirectSum.GRing (L.GrR p q) where
  one_mul := by
    rintro ⟨i, x⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact Sigma.ext (zero_add i) (L.mkGrR_heq p q (zero_add i) _ _ (one_mul u.1))
  mul_one := by
    rintro ⟨i, x⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact Sigma.ext (add_zero i) (L.mkGrR_heq p q (add_zero i) _ _ (mul_one u.1))
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact Sigma.ext (add_assoc i j k)
      (L.mkGrR_heq p q (add_assoc i j k) _ _ (mul_assoc u.1 v.1 w.1))
  mul_zero _ := map_zero _
  zero_mul {i j} y := by change (L.grRMul p q i j 0) y = 0; rw [map_zero]; rfl
  mul_add _ _ _ := map_add _ _ _
  add_mul {i j} x₁ x₂ y := by
    change L.grRMul p q i j (x₁ + x₂) y = L.grRMul p q i j x₁ y + L.grRMul p q i j x₂ y
    rw [map_add]; rfl
  natCast n := L.mkGrR p q 0 ⟨(n : L.R), by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩
  natCast_zero := by
    rw [L.mkGrR_eq_zero_iff]; simp
  natCast_succ n := by
    change L.mkGrR p q 0 ⟨((n + 1 : ℕ) : L.R), _⟩ =
      L.mkGrR p q 0 ⟨(n : L.R), _⟩ + L.mkGrR p q 0 ⟨1, _⟩
    rw [← map_add]; exact congrArg (L.mkGrR p q 0) (Subtype.ext (Nat.cast_succ n))
  intCast n := L.mkGrR p q 0 ⟨(n : L.R), by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩
  intCast_ofNat n := congrArg (L.mkGrR p q 0) (Subtype.ext (Int.cast_natCast n))
  intCast_negSucc_ofNat n := by
    rw [← map_neg]; exact congrArg (L.mkGrR p q 0) (Subtype.ext (Int.cast_negSucc n))

/-- The `ℕ`-graded associated graded ring `gr_{p, q} Â = ⨁_{n : ℕ} GrR p q n`
(negative degrees vanish because `G p q n = ⊤` for `n ≤ 0`). -/
abbrev GrRing (p q : ℕ) : Type u := DirectSum ℕ (L.GrR p q)

/-- The `ℕ`-graded associated graded module `gr_{p, q} M̂ = ⨁_{n : ℕ} GrM p q n`
(negative degrees vanish because `GM p q n = ⊤` for `n ≤ 0`). -/
abbrev GrMod (p q : ℕ) : Type u := DirectSum ℕ (L.GrM p q)

/-- Formula for `1` in `GrRing p q`. -/
theorem grRing_one (p q : ℕ) :
    (1 : L.GrRing p q) = DirectSum.of (L.GrR p q) 0
      (L.mkGrR p q 0 ⟨1, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩) := by
  rfl

/-- Formula for `of i x * of j y` in `GrRing p q`. -/
theorem grRing_of_mul_of (p q i j : ℕ) (x : L.GrR p q i) (y : L.GrR p q j) :
    (DirectSum.of (L.GrR p q) i x : L.GrRing p q) *
      (DirectSum.of (L.GrR p q) j y : L.GrRing p q) =
      DirectSum.of (L.GrR p q) (i + j) (L.grRMul p q i j x y) := by
  rw [DirectSum.of_mul_of]; rfl

/-- Commutativity of `GrRing p q` when `2 * q < p`. -/
theorem grRing_mul_comm {p q : ℕ} (hpq : 2 * q < p) (a b : L.GrRing p q) : a * b = b * a := by
  induction a using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | add a₁ a₂ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => rw [mul_zero, zero_mul]
    | add b₁ b₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | of j y =>
      rw [L.grRing_of_mul_of, L.grRing_of_mul_of]
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change DirectSum.of _ (i + j) (L.grRMul p q i j (L.mkGrR p q i u) (L.mkGrR p q j v)) =
        DirectSum.of _ (j + i) (L.grRMul p q j i (L.mkGrR p q j v) (L.mkGrR p q i u))
      rw [L.grRMul_mk, L.grRMul_mk]
      have hcomm : i + j = j + i := add_comm i j
      have heq_sub : L.mkGrR p q (i + j) ⟨u.1 * v.1, by
            simpa [Nat.cast_add] using L.G_mul_le p q i j (Submodule.mul_mem_mul u.2 v.2)⟩ =
          L.mkGrR p q (i + j) ⟨v.1 * u.1, by
            simpa [Nat.cast_add, add_comm] using
              L.G_mul_le p q j i (Submodule.mul_mem_mul v.2 u.2)⟩ := by
        rw [← sub_eq_zero, ← map_sub]
        change L.mkGrR p q (i + j) ⟨u.1 * v.1 - v.1 * u.1, _⟩ = 0
        rw [L.mkGrR_eq_zero_iff]
        exact L.G_antitone p q (by push_cast; omega) (L.comm_mem_G p q i j u.2 v.2)
      refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext hcomm ?_)
      rw [heq_sub]
      exact L.mkGrR_heq p q hcomm _ _ rfl

/-- `CommRing` structure on `GrRing p q` when `2 * q < p`, extending `DirectSum.ring`. -/
@[expose, instance_reducible]
noncomputable def commRingGrRing {p q : ℕ} (hpq : 2 * q < p) : CommRing (L.GrRing p q) :=
  { DirectSum.ring (L.GrR p q) with
    mul_comm := L.grRing_mul_comm hpq }

/-- Helper for heterogeneous equality in `GrM p q`. -/
private theorem mkGrM_heq (p q : ℕ) {n m : ℕ} (h : n = m) (x : L.GM p q n) (y : L.GM p q m)
    (hxy : x.1 = y.1) : HEq (L.mkGrM p q n x) (L.mkGrM p q m y) := by
  subst h; rw [heq_eq_eq]; exact congrArg (L.mkGrM p q n) (Subtype.ext hxy)

/-- Action homomorphism `GrRing p q →+ GrMod p q →+ GrMod p q`. -/
noncomputable def grModAct (p q : ℕ) : L.GrRing p q →+ L.GrMod p q →+ L.GrMod p q :=
  DirectSum.toAddMonoid fun i ↦
    { toFun := fun x ↦
        DirectSum.toAddMonoid fun j ↦
          (DirectSum.of (L.GrM p q) (i + j)).comp (L.grMSmul p q i j x)
      map_zero' := by
        refine DirectSum.addHom_ext' fun j ↦ ?_; ext y
        simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, AddMonoidHom.zero_apply]
        rw [map_zero, AddMonoidHom.zero_apply, map_zero]
      map_add' := fun x₁ x₂ ↦ by
        refine DirectSum.addHom_ext' fun j ↦ ?_; ext y
        simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, AddMonoidHom.add_apply]
        rw [map_add, AddMonoidHom.add_apply, map_add] }

/-- Formula for `grModAct` on homogeneous elements. -/
theorem grModAct_of (p q i j : ℕ) (x : L.GrR p q i) (y : L.GrM p q j) :
    L.grModAct p q (DirectSum.of _ i x) (DirectSum.of _ j y) =
      DirectSum.of _ (i + j) (L.grMSmul p q i j x y) := by
  simp [grModAct]

/-- Multiplicativity of `grModAct`. -/
theorem grModAct_mul (p q : ℕ) (r₁ r₂ : L.GrRing p q) (m : L.GrMod p q) :
    L.grModAct p q (r₁ * r₂) m = L.grModAct p q r₁ (L.grModAct p q r₂ m) := by
  induction r₁ using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
  | of i x =>
    induction r₂ using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, AddMonoidHom.zero_apply, map_zero]
    | of j y =>
      induction m using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | of k z =>
        rw [L.grRing_of_mul_of, L.grModAct_of, L.grModAct_of, L.grModAct_of]
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change DirectSum.of _ (i + j + k)
            (L.grMSmul p q (i + j) k (L.grRMul p q i j (L.mkGrR p q i u) (L.mkGrR p q j v))
              (L.mkGrM p q k w)) =
          DirectSum.of _ (i + (j + k))
            (L.grMSmul p q i (j + k) (L.mkGrR p q i u)
              (L.grMSmul p q j k (L.mkGrR p q j v) (L.mkGrM p q k w)))
        rw [L.grRMul_mk, L.grMSmul_mk, L.grMSmul_mk, L.grMSmul_mk]
        exact DirectSum.of_eq_of_gradedMonoid_eq
          (Sigma.ext (add_assoc i j k)
            (L.mkGrM_heq p q (add_assoc i j k) _ _ (mul_smul u.1 v.1 w.1)))
      | add m₁ m₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | add r₂₁ r₂₂ ih₁ ih₂ =>
      rw [mul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
        map_add, ih₁, ih₂]
  | add r₁₁ r₁₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ih₁, ih₂]

/-- Canonical `GrRing p q`-module structure on `GrMod p q`. -/
noncomputable instance instModuleGrMod (p q : ℕ) : Module (L.GrRing p q) (L.GrMod p q) where
  smul r m := L.grModAct p q r m
  one_smul m := by
    induction m using DirectSum.induction_on with
    | zero => exact map_zero _
    | of j y =>
      change L.grModAct p q 1 (DirectSum.of _ j y) = DirectSum.of _ j y
      rw [L.grRing_one, L.grModAct_of]
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change DirectSum.of _ (0 + j) (L.grMSmul p q 0 j (L.mkGrR p q 0 _) (L.mkGrM p q j v)) = _
      rw [L.grMSmul_mk]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.ext (zero_add j) (L.mkGrM_heq p q (zero_add j) _ _ (one_smul L.R v.1)))
    | add m₁ m₂ ih₁ ih₂ => exact (map_add _ m₁ m₂).trans (congrArg₂ (· + ·) ih₁ ih₂)
  mul_smul r₁ r₂ m := L.grModAct_mul p q r₁ r₂ m
  smul_zero r := map_zero (L.grModAct p q r)
  smul_add r m₁ m₂ := map_add (L.grModAct p q r) m₁ m₂
  add_smul r₁ r₂ m := by
    change L.grModAct p q (r₁ + r₂) m = L.grModAct p q r₁ m + L.grModAct p q r₂ m
    rw [map_add]; rfl
  zero_smul m := by
    change L.grModAct p q 0 m = 0; rw [map_zero]; rfl

/-- Formula for `of i x • of j y` in `GrMod p q`. -/
theorem grMod_of_smul_of (p q i j : ℕ) (x : L.GrR p q i) (y : L.GrM p q j) :
    (DirectSum.of (L.GrR p q) i x : L.GrRing p q) •
      (DirectSum.of (L.GrM p q) j y : L.GrMod p q) =
      DirectSum.of (L.GrM p q) (i + j) (L.grMSmul p q i j x y) :=
  L.grModAct_of p q i j x y

/-- Canonical ring homomorphism `κ →+* GrRing p q` landing in degree `0`. -/
noncomputable def kappaToGrRing {p q : ℕ} (hq : 1 ≤ q) : L.κ →+* L.GrRing p q where
  toFun c := DirectSum.of (L.GrR p q) 0
    (L.mkGrR p q 0 ⟨(L.ρ_surj c).choose, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩)
  map_one' := by
    rw [L.grRing_one]; congr 1; rw [← sub_eq_zero, ← map_sub]
    change L.mkGrR p q 0 ⟨(L.ρ_surj 1).choose - 1, _⟩ = 0
    rw [L.mkGrR_eq_zero_iff]
    have h1 : (L.ρ_surj 1).choose - 1 ∈ L.I1 := by
      rw [L.mem_I1_iff, map_sub, (L.ρ_surj 1).choose_spec, map_one, sub_self]
    exact L.G_antitone p q (by omega) (L.I1_le_G p q h1)
  map_mul' c₁ c₂ := by
    rw [L.grRing_of_mul_of, L.grRMul_mk]
    congr 1; rw [← sub_eq_zero, ← map_sub]
    change L.mkGrR p q 0 ⟨(L.ρ_surj (c₁ * c₂)).choose -
      (L.ρ_surj c₁).choose * (L.ρ_surj c₂).choose, _⟩ = 0
    rw [L.mkGrR_eq_zero_iff]
    have h1 : (L.ρ_surj (c₁ * c₂)).choose - (L.ρ_surj c₁).choose * (L.ρ_surj c₂).choose ∈ L.I1 := by
      rw [L.mem_I1_iff, map_sub, map_mul, (L.ρ_surj _).choose_spec, (L.ρ_surj c₁).choose_spec,
        (L.ρ_surj c₂).choose_spec, sub_self]
    exact L.G_antitone p q (by omega) (L.I1_le_G p q h1)
  map_zero' := by
    rw [← map_zero (DirectSum.of (L.GrR p q) 0)]; congr 1
    rw [L.mkGrR_eq_zero_iff]
    exact L.G_antitone p q (by omega) (L.I1_le_G p q (L.ρ_surj 0).choose_spec)
  map_add' c₁ c₂ := by
    rw [← map_add (DirectSum.of (L.GrR p q) 0), ← map_add]
    congr 1; rw [← sub_eq_zero, ← map_sub]
    change L.mkGrR p q 0 ⟨(L.ρ_surj (c₁ + c₂)).choose -
      ((L.ρ_surj c₁).choose + (L.ρ_surj c₂).choose), _⟩ = 0
    rw [L.mkGrR_eq_zero_iff]
    have h1 : (L.ρ_surj (c₁ + c₂)).choose -
        ((L.ρ_surj c₁).choose + (L.ρ_surj c₂).choose) ∈ L.I1 := by
      rw [L.mem_I1_iff, map_sub, map_add, (L.ρ_surj _).choose_spec, (L.ρ_surj c₁).choose_spec,
        (L.ρ_surj c₂).choose_spec, sub_self]
    exact L.G_antitone p q (by omega) (L.I1_le_G p q h1)

/-- `kappaToGrRing` agrees with `mkGrR 0` on any lift `r : L.R`. -/
theorem kappaToGrRing_rho {p q : ℕ} (hq : 1 ≤ q) (r : L.R) :
    L.kappaToGrRing hq (L.ρ r) =
      DirectSum.of (L.GrR p q) 0
        (L.mkGrR p q 0 ⟨r, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩) := by
  change DirectSum.of (L.GrR p q) 0 _ = DirectSum.of (L.GrR p q) 0 _
  congr 1; rw [← sub_eq_zero, ← map_sub]
  change L.mkGrR p q 0 ⟨(L.ρ_surj (L.ρ r)).choose - r, _⟩ = 0
  rw [L.mkGrR_eq_zero_iff]
  have h1 : (L.ρ_surj (L.ρ r)).choose - r ∈ L.I1 := by
    rw [L.mem_I1_iff, map_sub, (L.ρ_surj (L.ρ r)).choose_spec, sub_self]
  exact L.G_antitone p q (by omega) (L.I1_le_G p q h1)

/-- `kappaToGrRing` lands in the center of `GrRing p q` whenever `1 ≤ q < p`. -/
theorem kappaToGrRing_comm {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) (c : L.κ) (x : L.GrRing p q) :
    L.kappaToGrRing hq c * x = x * L.kappaToGrRing hq c := by
  obtain ⟨r, rfl⟩ := L.ρ_surj c
  rw [L.kappaToGrRing_rho hq r]
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add x₁ x₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
  | of j y =>
    rw [L.grRing_of_mul_of, L.grRing_of_mul_of]
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change DirectSum.of _ (0 + j) (L.grRMul p q 0 j (L.mkGrR p q 0 _) (L.mkGrR p q j v)) =
      DirectSum.of _ (j + 0) (L.grRMul p q j 0 (L.mkGrR p q j v) (L.mkGrR p q 0 _))
    rw [L.grRMul_mk, L.grRMul_mk]
    have hdeg : 0 + j = j + 0 := by omega
    have hsub : L.mkGrR p q (0 + j) ⟨r * v.1, by
          simpa using L.G_mul_le p q 0 j (Submodule.mul_mem_mul
            (show r ∈ L.G p q 0 by rw [L.G_of_nonpos p q le_rfl]; trivial) v.2)⟩ =
        L.mkGrR p q (0 + j) ⟨v.1 * r, by
          simpa [zero_add] using L.G_mul_right p q j v.2 r⟩ := by
      rw [← sub_eq_zero, ← map_sub]
      change L.mkGrR p q (0 + j) ⟨r * v.1 - v.1 * r, _⟩ = 0
      rw [L.mkGrR_eq_zero_iff]
      exact L.G_antitone p q (by push_cast; omega) (L.comm_mem_G_left p q j r v.2)
    refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext hdeg ?_)
    rw [hsub]
    exact L.mkGrR_heq p q hdeg _ _ rfl

/-- `L.κ`-algebra structure on `GrRing p q` whenever `1 ≤ q < p`. -/
@[expose, instance_reducible]
noncomputable def algebraKappaGrRing {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) :
    Algebra L.κ (L.GrRing p q) :=
  (L.kappaToGrRing hq).toAlgebra' (L.kappaToGrRing_comm hq hqp)

/-- Homogeneous degree-`p` image `s̄_p` of `s` in `GrRing p q`. -/
@[expose] noncomputable def grS (p q : ℕ) : L.GrRing p q :=
  DirectSum.of (L.GrR p q) p (L.mkGrR p q p ⟨L.s, by simpa using L.s_pow_mem_G p q 1⟩)
/-- Definitional unfolding of `grS`. -/
theorem grS_def (p q : ℕ) : L.grS p q =
    DirectSum.of (L.GrR p q) p (L.mkGrR p q p ⟨L.s, by simpa using L.s_pow_mem_G p q 1⟩) := rfl
/-- Homogeneous degree-`q` image `ḡ_t` of generator `gen t` in `GrRing p q`. -/
@[expose] noncomputable def grGen (p q : ℕ) (t : Fin L.numGen) : L.GrRing p q :=
  DirectSum.of (L.GrR p q) q (L.mkGrR p q q ⟨L.gen t, L.I1_le_G p q (L.gen_mem t)⟩)
/-- Definitional unfolding of `grGen`. -/
theorem grGen_def (p q : ℕ) (t : Fin L.numGen) : L.grGen p q t =
    DirectSum.of (L.GrR p q) q (L.mkGrR p q q ⟨L.gen t, L.I1_le_G p q (L.gen_mem t)⟩) := rfl
/-- Homogeneous degree-`q` image `ā_q` of `a` in `GrRing p q`. -/
@[expose] noncomputable def grA (p q : ℕ) : L.GrRing p q :=
  DirectSum.of (L.GrR p q) q (L.mkGrR p q q ⟨L.a, L.I1_le_G p q L.ρ_a⟩)
/-- Definitional unfolding of `grA`. -/
theorem grA_def (p q : ℕ) : L.grA p q =
    DirectSum.of (L.GrR p q) q (L.mkGrR p q q ⟨L.a, L.I1_le_G p q L.ρ_a⟩) := rfl
/-- Homogeneous degree-`q` image `b̄_q` of `b` in `GrRing p q`. -/
@[expose] noncomputable def grB (p q : ℕ) : L.GrRing p q :=
  DirectSum.of (L.GrR p q) q (L.mkGrR p q q ⟨L.b, L.I1_le_G p q L.ρ_b⟩)
/-- Definitional unfolding of `grB`. -/
theorem grB_def (p q : ℕ) : L.grB p q =
    DirectSum.of (L.GrR p q) q (L.mkGrR p q q ⟨L.b, L.I1_le_G p q L.ρ_b⟩) := rfl

/-- `grS^j` equals `DirectSum.of (GrR p q) (p * j) (mkGrR (p * j) (s^j))`. -/
theorem grS_pow (p q j : ℕ) :
    L.grS p q ^ j = DirectSum.of (L.GrR p q) (p * j)
      (L.mkGrR p q (p * j) ⟨L.s ^ j, by simpa [Nat.cast_mul] using L.s_pow_mem_G p q j⟩) := by
  induction j with
  | zero =>
    rw [pow_zero, L.grRing_one]
    exact DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.ext (mul_zero p).symm (L.mkGrR_heq p q (mul_zero p).symm _ _ (pow_zero L.s).symm))
  | succ j ih =>
    rw [pow_succ, ih, grS, L.grRing_of_mul_of, L.grRMul_mk]
    have hmul : p * j + p = p * (j + 1) := by ring
    exact DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.ext hmul (L.mkGrR_heq p q hmul _ _ (pow_succ L.s j).symm))

/-- For `1 ≤ q` and `2 * q < p`, `GrRing p q` is `κ`-generated by `grS` and `grGen`. -/
theorem adjoin_grS_grGen_eq_top {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : Algebra L.κ (L.GrRing p q) := L.algebraKappaGrRing hq (by omega)
    Algebra.adjoin L.κ (insert (L.grS p q) (Set.range (L.grGen p q))) = ⊤ := by
  let _ : Algebra L.κ (L.GrRing p q) := L.algebraKappaGrRing hq (by omega)
  let A : Subalgebra L.κ (L.GrRing p q) :=
    Algebra.adjoin L.κ (insert (L.grS p q) (Set.range (L.grGen p q)))
  have hS : L.grS p q ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hgen : ∀ t : Fin L.numGen, L.grGen p q t ∈ A :=
    fun t ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨t, rfl⟩)
  have h0 : ∀ r : L.R, DirectSum.of (L.GrR p q) 0
      (L.mkGrR p q 0 ⟨r, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩) ∈ A := by
    intro r; rw [← L.kappaToGrRing_rho hq r]; exact A.algebraMap_mem (L.ρ r)
  have hI1 : ∀ (i : ℕ) (x : L.R) (hx : x ∈ L.I1Pow i),
      ∃ hG : x ∈ L.G p q (q * i : ℕ),
        DirectSum.of (L.GrR p q) (q * i) (L.mkGrR p q (q * i) ⟨x, hG⟩) ∈ A := by
    intro i; induction i with
    | zero =>
      intro x _
      exact ⟨by rw [mul_zero, Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial,
        by simpa [mul_zero] using h0 x⟩
    | succ i ih =>
      intro x hx
      rw [I1Pow_succ] at hx
      refine Submodule.mul_induction_on
        (C := fun w ↦ ∃ hG : w ∈ L.G p q (q * (i + 1) : ℕ),
          DirectSum.of (L.GrR p q) (q * (i + 1)) (L.mkGrR p q (q * (i + 1)) ⟨w, hG⟩) ∈ A)
        hx ?_ ?_
      · intro a ha b hb
        have hab_G : a * b ∈ L.G p q (q * (i + 1) : ℕ) :=
          L.I1Pow_mul_sIdeal_le_G p q (i := i + 1) (j := 0) (by push_cast; ring_nf; omega)
            (by
              have hm : a * b ∈ L.I1Pow (i + 1) := by
                rw [I1Pow_succ]; exact Submodule.mul_mem_mul ha hb
              simpa [mul_one] using Submodule.mul_mem_mul hm (L.s_pow_mem_sIdeal 0))
        refine ⟨hab_G, ?_⟩
        obtain ⟨c, y, hby⟩ := L.gen_span b hb
        have hsy : a * (L.s * y) ∈ L.G p q ((q * (i + 1) : ℕ) + 1) := by
          have h1 : a ∈ L.I1Pow i * L.sIdeal 0 :=
            by simpa [mul_one] using Submodule.mul_mem_mul ha (L.s_pow_mem_sIdeal 0)
          have h2 : L.s * y ∈ L.I1Pow 0 * L.sIdeal 1 := by
            rw [L.s_central, ← one_mul (y * L.s)]
            exact Submodule.mul_mem_mul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
              ⟨y, by rw [pow_one]⟩
          have h3 := L.mul_I1Pow_sIdeal_le i 0 0 1 (Submodule.mul_mem_mul h1 h2)
          rw [add_zero, zero_add] at h3
          exact L.I1Pow_mul_sIdeal_le_G p q (by push_cast; ring_nf; omega) h3
        have hacG : ∀ t : Fin L.numGen, a * c t ∈ L.G p q (q * i : ℕ) := fun t ↦
          (ih (a * c t) (L.I1Pow_mul_right i ha (c t))).1
        have hsum_eq :
            DirectSum.of (L.GrR p q) (q * (i + 1)) (L.mkGrR p q (q * (i + 1)) ⟨a * b, hab_G⟩) =
              ∑ t : Fin L.numGen,
                DirectSum.of (L.GrR p q) (q * i) (L.mkGrR p q (q * i) ⟨a * c t, hacG t⟩) *
                  L.grGen p q t := by
          have hterm : ∀ t : Fin L.numGen,
              DirectSum.of (L.GrR p q) (q * i) (L.mkGrR p q (q * i) ⟨a * c t, hacG t⟩) *
                L.grGen p q t =
              DirectSum.of (L.GrR p q) (q * (i + 1))
                (L.mkGrR p q (q * (i + 1))
                  ⟨a * (c t * L.gen t), L.I1Pow_mul_sIdeal_le_G p q (i := i + 1) (j := 0)
                    (by push_cast; ring_nf; omega)
                    (by
                      have hm : a * (c t * L.gen t) ∈ L.I1Pow (i + 1) := by
                        rw [← mul_assoc, I1Pow_succ]
                        exact Submodule.mul_mem_mul (L.I1Pow_mul_right i ha (c t))
                          (L.mem_I1_iff.mpr (L.gen_mem t))
                      simpa [mul_one] using Submodule.mul_mem_mul hm (L.s_pow_mem_sIdeal 0))⟩) := by
            intro t
            rw [grGen, L.grRing_of_mul_of, L.grRMul_mk]
            have hdeg : q * i + q = q * (i + 1) := by ring
            exact DirectSum.of_eq_of_gradedMonoid_eq
              (Sigma.ext hdeg (L.mkGrR_heq p q hdeg _ _ (mul_assoc a (c t) (L.gen t))))
          simp_rw [hterm, ← map_sum (DirectSum.of (L.GrR p q) (q * (i + 1)))]
          congr 1; rw [← map_sum, ← sub_eq_zero, ← map_sub, L.mkGrR_eq_zero_iff]
          have hdiff : a * b - ∑ t : Fin L.numGen, a * (c t * L.gen t) = a * (L.s * y) := by
            rw [hby, mul_add, Finset.mul_sum, add_sub_cancel_left]
          simp only [Submodule.coe_sub, Submodule.coe_sum]
          rw [hdiff]; exact hsy
        rw [hsum_eq]
        exact A.sum_mem fun t _ ↦
          A.mul_mem (ih (a * c t) (L.I1Pow_mul_right i ha (c t))).2 (hgen t)
      · rintro u v ⟨huG, huA⟩ ⟨hvG, hvA⟩
        refine ⟨add_mem huG hvG, ?_⟩
        have hadd : DirectSum.of (L.GrR p q) (q * (i + 1))
            (L.mkGrR p q (q * (i + 1)) ⟨u + v, add_mem huG hvG⟩) =
            DirectSum.of (L.GrR p q) (q * (i + 1)) (L.mkGrR p q (q * (i + 1)) ⟨u, huG⟩) +
            DirectSum.of (L.GrR p q) (q * (i + 1)) (L.mkGrR p q (q * (i + 1)) ⟨v, hvG⟩) := by
          rw [← map_add, ← map_add]; rfl
        rw [hadd]; exact A.add_mem huA hvA
  have hmemA : ∀ z : L.GrRing p q, z ∈ A := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact A.zero_mem
    | add z₁ z₂ ih₁ ih₂ => exact A.add_mem ih₁ ih₂
    | of n x =>
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      cases n with
      | zero => exact h0 u
      | succ n =>
        let P : L.R → Prop := fun w ↦ ∃ hGw : w ∈ L.G p q (n + 1 : ℕ),
          DirectSum.of (L.GrR p q) (n + 1) (L.mkGrR p q (n + 1) ⟨w, hGw⟩) ∈ A
        have hP0 : P 0 := ⟨zero_mem _, by
          rw [show L.mkGrR p q (n + 1) ⟨0, zero_mem _⟩ = 0 by rw [L.mkGrR_eq_zero_iff]; simp,
            map_zero]
          exact A.zero_mem⟩
        have hPadd : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ + w₂) := by
          rintro w₁ w₂ ⟨h₁, hA₁⟩ ⟨h₂, hA₂⟩
          refine ⟨add_mem h₁ h₂, ?_⟩
          have hadd : DirectSum.of (L.GrR p q) (n + 1)
              (L.mkGrR p q (n + 1) ⟨w₁ + w₂, add_mem h₁ h₂⟩) =
              DirectSum.of (L.GrR p q) (n + 1) (L.mkGrR p q (n + 1) ⟨w₁, h₁⟩) +
              DirectSum.of (L.GrR p q) (n + 1) (L.mkGrR p q (n + 1) ⟨w₂, h₂⟩) := by
            rw [← map_add, ← map_add]; rfl
          rw [hadd]; exact A.add_mem hA₁ hA₂
        have hPu : P u := by
          refine L.G_induction p q (P := P) hu (by omega) (fun i j hij w hw ↦ ?_) hP0 hPadd
          by_cases hgt : ((n + 1 : ℕ) : ℤ) + 1 ≤ (q : ℤ) * i + (p : ℤ) * j
          · refine ⟨L.I1Pow_mul_sIdeal_le_G p q hij hw, ?_⟩
            have hzero : L.mkGrR p q (n + 1) ⟨w, L.I1Pow_mul_sIdeal_le_G p q hij hw⟩ = 0 := by
              rw [L.mkGrR_eq_zero_iff]; exact L.I1Pow_mul_sIdeal_le_G p q hgt hw
            rw [hzero, map_zero]; exact A.zero_mem
          · have heq : q * i + p * j = n + 1 := by omega
            refine Submodule.mul_induction_on (C := P) hw ?_ hPadd
            rintro a ha _ ⟨y, rfl⟩
            have hGw' : a * (y * L.s ^ j) ∈ L.G p q (n + 1 : ℕ) :=
              L.I1Pow_mul_sIdeal_le_G p q hij (Submodule.mul_mem_mul ha ⟨y, rfl⟩)
            refine ⟨hGw', ?_⟩
            have hiy := hI1 i (a * y) (L.I1Pow_mul_right i ha y)
            have hprod :
                DirectSum.of (L.GrR p q) (n + 1) (L.mkGrR p q (n + 1) ⟨a * (y * L.s ^ j), hGw'⟩) =
                DirectSum.of (L.GrR p q) (q * i) (L.mkGrR p q (q * i) ⟨a * y, hiy.1⟩) *
                  L.grS p q ^ j := by
              rw [L.grS_pow, L.grRing_of_mul_of, L.grRMul_mk]
              exact DirectSum.of_eq_of_gradedMonoid_eq
                (Sigma.ext heq.symm (L.mkGrR_heq p q heq.symm _ _ (mul_assoc a y (L.s ^ j)).symm))
            rw [hprod]
            exact A.mul_mem hiy.2 (A.pow_mem hS j)
        exact hPu.2
  rw [eq_top_iff]; intro z _; exact hmemA z

/-- `GrRing p q` is Noetherian when `1 ≤ q` and `2 * q < p`. -/
theorem isNoetherianRing_grRing {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    IsNoetherianRing (L.GrRing p q) := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Algebra L.κ (L.GrRing p q) := L.algebraKappaGrRing hq (by omega)
  have _ : Algebra.FiniteType L.κ (L.GrRing p q) := by
    refine ⟨⟨insert (L.grS p q) (Finset.univ.image (L.grGen p q)), ?_⟩⟩
    simpa [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      L.adjoin_grS_grGen_eq_top hq hpq
  exact Algebra.FiniteType.isNoetherianRing L.κ (L.GrRing p q)

/-- `GrMod p q` is a finitely generated `GrRing p q`-module. -/
theorem moduleFinite_grMod (p q : ℕ) : Module.Finite (L.GrRing p q) (L.GrMod p q) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.R) (M := L.M)
  let mk0 : L.M → L.GrMod p q := fun m ↦
    DirectSum.of (L.GrM p q) 0
      (L.mkGrM p q 0 ⟨m, by rw [Nat.cast_zero, L.GM_of_nonpos p q le_rfl]; trivial⟩)
  refine Module.Finite.of_fg_top ⟨S.image mk0, ?_⟩
  have hmem : ∀ z : L.GrMod p q,
      z ∈ Submodule.span (L.GrRing p q) (S.image mk0 : Set (L.GrMod p q)) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add z₁ z₂ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | of n x =>
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      let Q : L.M → Prop := fun w ↦ ∃ hGw : w ∈ L.GM p q n,
        DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨w, hGw⟩) ∈
          Submodule.span (L.GrRing p q) (S.image mk0 : Set (L.GrMod p q))
      have hQ0 : Q 0 := ⟨zero_mem _, by
        rw [show L.mkGrM p q n ⟨0, zero_mem _⟩ = 0 by rw [L.mkGrM_eq_zero_iff]; simp, map_zero]
        exact zero_mem _⟩
      have hQadd : ∀ w₁ w₂, Q w₁ → Q w₂ → Q (w₁ + w₂) := by
        rintro w₁ w₂ ⟨h₁, hS₁⟩ ⟨h₂, hS₂⟩
        refine ⟨add_mem h₁ h₂, ?_⟩
        have hadd : DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨w₁ + w₂, add_mem h₁ h₂⟩) =
            DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨w₁, h₁⟩) +
            DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨w₂, h₂⟩) := by
          rw [← map_add, ← map_add]; rfl
        rw [hadd]; exact add_mem hS₁ hS₂
      have hQu : Q u := by
        refine Submodule.smul_induction_on (p := Q) hu ?_ hQadd
        intro r hr m _
        have hm : m ∈ Submodule.span L.R (S : Set L.M) := by rw [hS]; trivial
        revert r hr
        refine Submodule.span_induction (p := fun m _ ↦ ∀ r ∈ L.G p q n, Q (r • m)) ?_ ?_ ?_ ?_ hm
        · intro m hmS r hr
          have hrm : r • m ∈ L.GM p q n := by
            have hm0 : m ∈ L.GM p q 0 := by rw [L.GM_of_nonpos p q le_rfl]; trivial
            simpa using L.smul_mem_GM p q hr hm0
          refine ⟨hrm, ?_⟩
          have hsm : DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨r • m, hrm⟩) =
              DirectSum.of (L.GrR p q) n (L.mkGrR p q n ⟨r, hr⟩) • mk0 m := by
            dsimp only [mk0]
            rw [L.grMod_of_smul_of, L.grMSmul_mk]
            have h0 : n + 0 = n := add_zero n
            exact DirectSum.of_eq_of_gradedMonoid_eq
              (Sigma.ext h0.symm (by cases h0; rfl))
          rw [hsm]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem mk0 hmS)))
        · intro r _; simpa [smul_zero] using hQ0
        · intro m₁ m₂ _ _ ih₁ ih₂ r hr
          simpa [smul_add] using hQadd _ _ (ih₁ r hr) (ih₂ r hr)
        · intro c m _ ih r hr
          have hrc : r * c ∈ L.G p q n := by
            have hc : c ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
            simpa using L.G_mul_le p q n 0 (Submodule.mul_mem_mul hr hc)
          simpa [smul_smul] using ih (r * c) hrc
      exact hQu.2
  rw [eq_top_iff]; intro z _; exact hmem z

end LocalDeformation

end PaperLib.Gabber
