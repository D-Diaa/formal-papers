module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Central Deformations, Ore Localization, and `s`-Adic Completion for Gabber's Theorem

Develops the central-deformation framework, truncated Ore localization on `A / s^(n+1) A`, and
`s`-adic inverse-limit completion `(Â, ŝ, M̂)` used in the proof of Gabber's involutivity theorem
(`Algebra.Filtration.gabber_characteristicIdeal_isCoisotropic`).

## Main definitions
* `PaperLib.Gabber.CentralDeformation`: a `ℚ`-algebra `A` with central regular element `s`,
  `[A, A] ⊆ s A`, and surjective quotient `π : A →+* C` onto a Noetherian commutative ring `C`
  with kernel `s A`.
* `PaperLib.Gabber.CentralDeformation.bracket`: the induced Poisson bracket on `C`.
* `PaperLib.Gabber.CentralDeformation.ModPow`, `PaperLib.Gabber.CentralDeformation.OreModPow`:
  the truncated rings `A / s^(n+1) A` and their left Ore localizations at `C \ 𝔭`.
* `PaperLib.Gabber.CentralDeformation.Completion`,
  `PaperLib.Gabber.CentralDeformation.ModCompletion`: the `s`-adic inverse-limit ring `Â` and
  module `M̂` over a prime ideal `𝔭` of `C`.

## Main results
* `PaperLib.Gabber.CentralDeformation.instOreSetTruncS`: the left Ore condition on `A / s^(n+1) A`
  via the commuting-endomorphism binomial identity.
* `PaperLib.Gabber.CentralDeformation.completion_s_regular`,
  `PaperLib.Gabber.CentralDeformation.modCompletion_s_regular`: `s`-regularity of `Â` and `M̂`.
* `PaperLib.Gabber.CentralDeformation.ker_completionToLoc`,
  `PaperLib.Gabber.CentralDeformation.ker_modCompletionToLoc`: exactness of the `s`-quotient
  maps `Â ↠ C_𝔭` and `M̂ ↠ N_𝔭`.
* `PaperLib.Gabber.CentralDeformation.moduleFinite_modCompletion`: finite generation of `M̂` over
  `Â` via `s`-adic completeness.

## References
* O. Gabber, *The integrability of the characteristic variety*, *Amer. J. Math.* **103** (1981),
  no. 3, 445--468, DOI `10.2307/2374101`.
-/

public section

namespace PaperLib.Gabber

universe u

/-- Build an `Algebra R S` from a central ring homomorphism `f : R →+* S`. -/
@[instance_reducible]
def algebraOfCentralHom {R S : Type*} [CommSemiring R] [Semiring S]
    (f : R →+* S) (hf : ∀ r x, f r * x = x * f r) : Algebra R S where
  smul r x := f r * x
  algebraMap := f
  commutes' := hf
  smul_def' _ _ := rfl

/-- A **central deformation** consists of a `ℚ`-algebra `A`, a central regular element `s : A`
with `[A, A] ⊆ s A`, and a surjective ring homomorphism `π : A →+* C` onto a commutative
Noetherian ring `C` with kernel `s A`. -/
structure CentralDeformation (A : Type u) (C : Type u) [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] where
  /-- The central regular deformation parameter `s : A`. -/
  s : A
  /-- Centrality of `s` in `A`. -/
  s_central : ∀ a : A, Commute s a
  /-- Regularity of `s` on `A`. -/
  s_reg : ∀ a : A, s * a = 0 → a = 0
  /-- Surjective reduction modulo `s`. -/
  π : A →+* C
  /-- Surjectivity of `π`. -/
  π_surj : Function.Surjective π
  /-- Kernel of `π` equals `s A`. -/
  ker_π : ∀ a : A, π a = 0 ↔ ∃ b : A, a = s * b

namespace CentralDeformation

section Basic

variable {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C] [IsNoetherianRing C]
variable (D : CentralDeformation A C)
/-- Powers of `s` are central in `A`. -/
theorem s_pow_central (k : ℕ) (a : A) : D.s ^ k * a = a * D.s ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, (D.s_central a).eq, ← mul_assoc, ih, mul_assoc]
/-- Powers of `s` are regular on `A`. -/
theorem s_pow_reg (k : ℕ) {a : A} (h : D.s ^ k * a = 0) : a = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc] at h; exact ih (D.s_reg _ h)
/-- `s` maps to `0` under `π`. -/
theorem map_s : D.π D.s = 0 :=
  (D.ker_π D.s).mpr ⟨1, (mul_one D.s).symm⟩
/-- Every commutator in `A` is divisible by `s`. -/
theorem commutator_mem_s (a b : A) : ∃ c : A, a * b - b * a = D.s * c := by
  rw [← D.ker_π]; simp [mul_comm]

/-- Unique quotient of `[a, b]` by `s`. -/
noncomputable def commDiv (a b : A) : A := (D.commutator_mem_s a b).choose

/-- Defining property of `commDiv`. -/
theorem s_mul_commDiv (a b : A) : D.s * D.commDiv a b = a * b - b * a :=
  (D.commutator_mem_s a b).choose_spec.symm

/-- `π (commDiv a b)` depends only on `π a` and `π b`. -/
theorem π_commDiv_eq_of_π_eq {a₁ a₂ b₁ b₂ : A} (ha : D.π a₁ = D.π a₂) (hb : D.π b₁ = D.π b₂) :
    D.π (D.commDiv a₁ b₁) = D.π (D.commDiv a₂ b₂) := by
  obtain ⟨u, hu⟩ := (D.ker_π (a₁ - a₂)).mp (by rw [map_sub, ha, sub_self])
  obtain ⟨v, hv⟩ := (D.ker_π (b₁ - b₂)).mp (by rw [map_sub, hb, sub_self])
  have ha' : a₁ = a₂ + D.s * u := eq_add_of_sub_eq' hu
  have hb' : b₁ = b₂ + D.s * v := eq_add_of_sub_eq' hv
  have h1 : D.s * (D.commDiv a₁ b₁ - D.commDiv a₂ b₂) =
      D.s * (D.s * (D.commDiv u b₂ + D.commDiv a₂ v + D.s * D.commDiv u v)) := by
    rw [mul_sub, D.s_mul_commDiv, D.s_mul_commDiv, ha', hb']
    have hsu : D.s * u * b₂ = D.s * (u * b₂) := mul_assoc _ _ _
    have hbu : b₂ * (D.s * u) = D.s * (b₂ * u) := by
      rw [← mul_assoc, ← (D.s_central b₂).eq, mul_assoc]
    have hav : a₂ * (D.s * v) = D.s * (a₂ * v) := by
      rw [← mul_assoc, ← (D.s_central a₂).eq, mul_assoc]
    have hsv : D.s * v * a₂ = D.s * (v * a₂) := mul_assoc _ _ _
    have huv1 : D.s * u * (D.s * v) = D.s * (D.s * (u * v)) := by
      rw [mul_assoc, ← mul_assoc u, ← (D.s_central u).eq, mul_assoc]
    have huv2 : D.s * v * (D.s * u) = D.s * (D.s * (v * u)) := by
      rw [mul_assoc, ← mul_assoc v, ← (D.s_central v).eq, mul_assoc]
    calc (a₂ + D.s * u) * (b₂ + D.s * v) - (b₂ + D.s * v) * (a₂ + D.s * u) -
          (a₂ * b₂ - b₂ * a₂)
        = (D.s * u * b₂ - b₂ * (D.s * u)) + (a₂ * (D.s * v) - D.s * v * a₂) +
          (D.s * u * (D.s * v) - D.s * v * (D.s * u)) := by simp only [add_mul, mul_add]; abel
      _ = D.s * (u * b₂ - b₂ * u) + D.s * (a₂ * v - v * a₂) +
          D.s * (D.s * (u * v - v * u)) := by
            rw [hsu, hbu, hav, hsv, huv1, huv2, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub]
      _ = D.s * (D.s * D.commDiv u b₂) + D.s * (D.s * D.commDiv a₂ v) +
          D.s * (D.s * (D.s * D.commDiv u v)) := by
            rw [← D.s_mul_commDiv, ← D.s_mul_commDiv, ← D.s_mul_commDiv]
      _ = D.s * (D.s * (D.commDiv u b₂ + D.commDiv a₂ v + D.s * D.commDiv u v)) := by
            simp only [mul_add]
  have h2 : D.commDiv a₁ b₁ - D.commDiv a₂ b₂ =
      D.s * (D.commDiv u b₂ + D.commDiv a₂ v + D.s * D.commDiv u v) :=
    sub_eq_zero.mp (D.s_reg _ (by rw [mul_sub, h1, sub_self]))
  have h3 := (D.ker_π (D.commDiv a₁ b₁ - D.commDiv a₂ b₂)).mpr ⟨_, h2⟩
  exact sub_eq_zero.mp (by rwa [map_sub] at h3)

/-- The semiclassical bracket on `C` induced by the central deformation `D`. -/
noncomputable def bracket (x y : C) : C :=
  D.π (D.commDiv (D.π_surj x).choose (D.π_surj y).choose)

/-- Formula for `D.bracket (D.π a) (D.π b)`. -/
theorem bracket_π (a b c : A) (h : a * b - b * a = D.s * c) :
    D.bracket (D.π a) (D.π b) = D.π c := by
  have hc : c = D.commDiv a b :=
    sub_eq_zero.mp (D.s_reg _ (by rw [mul_sub, D.s_mul_commDiv, ← h, sub_self]))
  rw [bracket, hc]
  exact D.π_commDiv_eq_of_π_eq (D.π_surj (D.π a)).choose_spec (D.π_surj (D.π b)).choose_spec

/-- `D.bracket` is additive in the first argument. -/
theorem bracket_add_left (x y z : C) :
    D.bracket (x + y) z = D.bracket x z + D.bracket y z := by
  obtain ⟨a, rfl⟩ := D.π_surj x; obtain ⟨b, rfl⟩ := D.π_surj y; obtain ⟨c, rfl⟩ := D.π_surj z
  rw [← map_add, D.bracket_π (a + b) c (D.commDiv a c + D.commDiv b c),
    D.bracket_π a c (D.commDiv a c) (D.s_mul_commDiv a c).symm,
    D.bracket_π b c (D.commDiv b c) (D.s_mul_commDiv b c).symm, map_add]
  rw [mul_add D.s, D.s_mul_commDiv, D.s_mul_commDiv, add_mul, mul_add]; abel

/-- `D.bracket` is additive in the second argument. -/
theorem bracket_add_right (x y z : C) :
    D.bracket x (y + z) = D.bracket x y + D.bracket x z := by
  obtain ⟨a, rfl⟩ := D.π_surj x; obtain ⟨b, rfl⟩ := D.π_surj y; obtain ⟨c, rfl⟩ := D.π_surj z
  rw [← map_add, D.bracket_π a (b + c) (D.commDiv a b + D.commDiv a c),
    D.bracket_π a b (D.commDiv a b) (D.s_mul_commDiv a b).symm,
    D.bracket_π a c (D.commDiv a c) (D.s_mul_commDiv a c).symm, map_add]
  rw [mul_add D.s, D.s_mul_commDiv, D.s_mul_commDiv, mul_add, add_mul]; abel

/-- `D.bracket` is antisymmetric. -/
theorem bracket_skew (x y : C) : D.bracket x y = -D.bracket y x := by
  obtain ⟨a, rfl⟩ := D.π_surj x; obtain ⟨b, rfl⟩ := D.π_surj y
  rw [D.bracket_π a b (-D.commDiv b a), D.bracket_π b a (D.commDiv b a) (D.s_mul_commDiv b a).symm,
    map_neg]
  rw [mul_neg, D.s_mul_commDiv]; abel

/-- `D.bracket` satisfies the Leibniz rule in the first argument. -/
theorem bracket_mul_left (x y z : C) :
    D.bracket (x * y) z = x * D.bracket y z + D.bracket x z * y := by
  obtain ⟨a, rfl⟩ := D.π_surj x; obtain ⟨b, rfl⟩ := D.π_surj y; obtain ⟨c, rfl⟩ := D.π_surj z
  rw [← map_mul, D.bracket_π (a * b) c (a * D.commDiv b c + D.commDiv a c * b),
    D.bracket_π b c (D.commDiv b c) (D.s_mul_commDiv b c).symm,
    D.bracket_π a c (D.commDiv a c) (D.s_mul_commDiv a c).symm, map_add, map_mul, map_mul]
  calc a * b * c - c * (a * b)
      = a * (b * c - c * b) + (a * c - c * a) * b := by
          simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = a * (D.s * D.commDiv b c) + (D.s * D.commDiv a c) * b := by
          rw [D.s_mul_commDiv, D.s_mul_commDiv]
    _ = D.s * (a * D.commDiv b c + D.commDiv a c * b) := by
          rw [mul_add, ← mul_assoc a D.s, ← (D.s_central a).eq, mul_assoc, mul_assoc]

/-- `D.bracket` satisfies the Leibniz rule in the second argument. -/
theorem bracket_mul_right (x y z : C) :
    D.bracket x (y * z) = y * D.bracket x z + D.bracket x y * z := by
  rw [D.bracket_skew x (y * z), D.bracket_mul_left, D.bracket_skew y x, D.bracket_skew z x]; ring

/-- `D.bracket` vanishes on `0` in the left argument. -/
theorem bracket_zero_left (y : C) : D.bracket 0 y = 0 := by
  have h := D.bracket_add_left 0 0 y; simpa using h

/-- `D.bracket` vanishes on `0` in the right argument. -/
theorem bracket_zero_right (x : C) : D.bracket x 0 = 0 := by
  have h := D.bracket_add_right x 0 0; simpa using h

include D in
/-- `CharZero C` holds whenever `C` is nontrivial (since `C` is a `ℚ`-algebra via `π`). -/
theorem charZero_of_nontrivial [Nontrivial C] : CharZero C :=
  ⟨fun m n h ↦ Nat.cast_injective <|
    (RingHom.comp D.π (algebraMap ℚ A)).injective (by simpa using h)⟩
end Basic

/-! ### 1. Truncated Rings `A / s^(n+1) A` and Modules `M / s^(n+1) M` -/

section Truncated

variable {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C] [IsNoetherianRing C]
variable (D : CentralDeformation A C)

/-- The ring congruence `a ≡ b (mod s^(n+1) A)`. -/
def sPowCon (n : ℕ) : RingCon A where
  r a b := ∃ c : A, a - b = D.s ^ (n + 1) * c
  iseqv :=
    { refl := fun a ↦ ⟨0, by simp⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨-c, by rw [mul_neg, ← hc, neg_sub]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [mul_add, ← h₁, ← h₂]; abel⟩ }
  add' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [mul_add, ← h₁, ← h₂]; abel⟩
  mul' := fun {a₁ b₁ a₂ b₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
    ⟨c₁ * a₂ + b₁ * c₂, by
      rw [mul_add, ← mul_assoc, ← h₁, ← mul_assoc, D.s_pow_central (n + 1) b₁, mul_assoc, ← h₂]
      simp only [sub_mul, mul_sub]; abel⟩

/-- The truncated ring `A_n = A / s^(n+1) A`. -/
abbrev ModPow (n : ℕ) : Type u := (D.sPowCon n).Quotient

/-- Canonical quotient ring homomorphism `A →+* A_n`. -/
def mkModPow (n : ℕ) : A →+* D.ModPow n := (D.sPowCon n).mk'

/-- Surjectivity of `mkModPow n`. -/
theorem mkModPow_surj (n : ℕ) : Function.Surjective (D.mkModPow n) := Quotient.mk''_surjective

/-- Kernel criterion for `mkModPow n`. -/
theorem mkModPow_eq_iff (n : ℕ) {a b : A} :
    D.mkModPow n a = D.mkModPow n b ↔ ∃ c : A, a - b = D.s ^ (n + 1) * c :=
  RingCon.eq (D.sPowCon n)

/-- Zero criterion for `mkModPow n`. -/
theorem mkModPow_eq_zero_iff (n : ℕ) {a : A} :
    D.mkModPow n a = 0 ↔ ∃ c : A, a = D.s ^ (n + 1) * c := by
  rw [← map_zero (D.mkModPow n), D.mkModPow_eq_iff, sub_zero]

/-- `s^(n+1)` vanishes in `A_n`. -/
theorem mkModPow_s_pow_eq_zero (n : ℕ) : (D.mkModPow n D.s) ^ (n + 1) = 0 := by
  rw [← map_pow, D.mkModPow_eq_zero_iff]; exact ⟨1, (mul_one _).symm⟩

/-- `mkModPow n D.s` is central in `A_n`. -/
theorem mkModPow_s_central (n : ℕ) (x : D.ModPow n) :
    D.mkModPow n D.s * x = x * D.mkModPow n D.s := by
  obtain ⟨a, rfl⟩ := D.mkModPow_surj n x; rw [← map_mul, ← map_mul, (D.s_central a).eq]

/-- Every commutator in `A_n` is divisible by `mkModPow n D.s`. -/
theorem modPow_commutator_mem_s (n : ℕ) (x y : D.ModPow n) :
    ∃ z : D.ModPow n, x * y - y * x = D.mkModPow n D.s * z := by
  obtain ⟨a, rfl⟩ := D.mkModPow_surj n x; obtain ⟨b, rfl⟩ := D.mkModPow_surj n y
  obtain ⟨c, hc⟩ := D.commutator_mem_s a b
  exact ⟨D.mkModPow n c, by rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, hc]⟩

/-- Reduction map `A_n →+* C` (since `s^(n+1) A ⊆ s A = ker π`). -/
def modPowToC (n : ℕ) : D.ModPow n →+* C :=
  RingCon.lift (D.sPowCon n) D.π <| fun {a b} ⟨c, hc⟩ ↦ by
    change D.π a = D.π b
    have h0 : D.π (a - b) = 0 := by
      rw [hc, map_mul, map_pow, D.map_s, zero_pow (Nat.succ_ne_zero n), zero_mul]
    exact sub_eq_zero.mp (by rwa [map_sub] at h0)

/-- `modPowToC n ∘ mkModPow n = π`. -/
theorem modPowToC_mkModPow (n : ℕ) (a : A) : D.modPowToC n (D.mkModPow n a) = D.π a := by rfl

/-- `modPowToC n` is surjective. -/
theorem modPowToC_surj (n : ℕ) : Function.Surjective (D.modPowToC n) := fun c ↦ by
  obtain ⟨a, rfl⟩ := D.π_surj c; exact ⟨D.mkModPow n a, D.modPowToC_mkModPow n a⟩

/-- `modPowToC 0 : A / s A ≃+* C` is a ring isomorphism. -/
noncomputable def modPowZeroEquivC : D.ModPow 0 ≃+* C :=
  RingEquiv.ofBijective (D.modPowToC 0) ⟨fun x y h ↦ by
    obtain ⟨a, rfl⟩ := D.mkModPow_surj 0 x; obtain ⟨b, rfl⟩ := D.mkModPow_surj 0 y
    rw [D.mkModPow_eq_iff]; rw [D.modPowToC_mkModPow, D.modPowToC_mkModPow] at h
    have h0 : D.π (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact h
    obtain ⟨c, hc⟩ := (D.ker_π (a - b)).mp h0; exact ⟨c, by simpa using hc⟩, D.modPowToC_surj 0⟩

/-- Transition homomorphism `A_{n+1} →+* A_n`. -/
def modPowTransition (n : ℕ) : D.ModPow (n + 1) →+* D.ModPow n :=
  RingCon.lift (D.sPowCon (n + 1)) (D.mkModPow n) <| fun {a b} ⟨c, hc⟩ ↦ by
    change D.mkModPow n a = D.mkModPow n b
    rw [D.mkModPow_eq_iff]; exact ⟨D.s * c, by rw [hc, pow_succ, mul_assoc]⟩

/-- Compatibility of `modPowTransition` with `mkModPow`. -/
theorem modPowTransition_mkModPow (n : ℕ) (a : A) :
    D.modPowTransition n (D.mkModPow (n + 1) a) = D.mkModPow n a := by rfl

/-- Compatibility of `modPowTransition` with `modPowToC`. -/
theorem modPowToC_transition (n : ℕ) (x : D.ModPow (n + 1)) :
    D.modPowToC n (D.modPowTransition n x) = D.modPowToC (n + 1) x := by
  obtain ⟨a, rfl⟩ := D.mkModPow_surj (n + 1) x
  rw [D.modPowTransition_mkModPow, D.modPowToC_mkModPow, D.modPowToC_mkModPow]

/-- `ℚ`-algebra structure on `A_n`. -/
scoped instance instAlgebraRatModPow (n : ℕ) : Algebra ℚ (D.ModPow n) :=
  algebraOfCentralHom ((D.mkModPow n).comp (algebraMap ℚ A)) fun q x ↦ by
    obtain ⟨a, rfl⟩ := D.mkModPow_surj n x
    change D.mkModPow n (algebraMap ℚ A q) * D.mkModPow n a =
      D.mkModPow n a * D.mkModPow n (algebraMap ℚ A q)
    rw [← map_mul, ← map_mul, Algebra.commutes]

/-! #### Truncated modules `M_n = M / s^(n+1) M` -/

section ModTrunc

/-- The `A`-submodule `s^(n+1) • M` of `M`. -/
def sPowSubmodule (M : Type u) [AddCommGroup M] [Module A M] (n : ℕ) : Submodule A M where
  carrier := {m : M | ∃ m' : M, m = D.s ^ (n + 1) • m'}
  add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by rw [smul_add, h₁, h₂]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun a _ ⟨m', hm'⟩ ↦ ⟨a • m', by
    rw [hm', smul_smul, ← D.s_pow_central (n + 1) a, ← smul_smul]⟩

/-- The truncated module `M_n = M / s^(n+1) M`. -/
abbrev ModTrunc (M : Type u) [AddCommGroup M] [Module A M] (n : ℕ) : Type u :=
  M ⧸ D.sPowSubmodule M n

/-- Canonical quotient map `M → M_n`. -/
def mkModTrunc (M : Type u) [AddCommGroup M] [Module A M] (n : ℕ) :
    M →ₗ[A] D.ModTrunc M n :=
  (D.sPowSubmodule M n).mkQ

variable {M : Type u} [AddCommGroup M] [Module A M]

/-- Surjectivity of `mkModTrunc`. -/
theorem mkModTrunc_surj (n : ℕ) : Function.Surjective (D.mkModTrunc M n) :=
  Submodule.Quotient.mk_surjective _

/-- Zero criterion for `mkModTrunc`. -/
theorem mkModTrunc_eq_zero_iff (n : ℕ) {m : M} :
    D.mkModTrunc M n m = 0 ↔ ∃ m' : M, m = D.s ^ (n + 1) • m' :=
  Submodule.Quotient.mk_eq_zero _

/-- `A_n`-module structure on `M_n`. -/
scoped instance instModuleModTrunc (n : ℕ) : Module (D.ModPow n) (D.ModTrunc M n) where
  smul x m :=
    Quotient.liftOn₂' x m (fun a u ↦ D.mkModTrunc M n (a • u)) <| by
      intro a₁ u₁ a₂ u₂ ha hu
      change (D.sPowCon n).r a₁ a₂ at ha
      obtain ⟨c, hc⟩ := ha
      obtain ⟨v, hv⟩ := (Submodule.quotientRel_def _).mp hu
      have hsub : a₁ • u₁ - a₂ • u₂ ∈ D.sPowSubmodule M n := by
        refine ⟨c • u₁ + a₂ • v, ?_⟩
        have h1 : a₁ • u₁ - a₂ • u₂ = (a₁ - a₂) • u₁ + a₂ • (u₁ - u₂) := by
          rw [sub_smul, smul_sub]; abel
        rw [h1, hc, hv, smul_add, smul_smul, smul_smul, ← D.s_pow_central (n + 1) a₂,
          mul_smul, mul_smul]
      exact (Submodule.Quotient.eq _).mpr hsub
  one_smul m := by
    obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) n m
    change D.mkModTrunc M n ((1 : A) • u) = D.mkModTrunc M n u; rw [one_smul]
  mul_smul x y m := by
    obtain ⟨a, rfl⟩ := D.mkModPow_surj n x; obtain ⟨b, rfl⟩ := D.mkModPow_surj n y
    obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) n m
    change D.mkModTrunc M n ((a * b) • u) = D.mkModTrunc M n (a • (b • u)); rw [mul_smul]
  smul_zero x := by
    obtain ⟨a, rfl⟩ := D.mkModPow_surj n x
    change D.mkModTrunc M n (a • (0 : M)) = 0; rw [smul_zero, map_zero]
  smul_add x m₁ m₂ := by
    obtain ⟨a, rfl⟩ := D.mkModPow_surj n x
    obtain ⟨u₁, rfl⟩ := D.mkModTrunc_surj (M := M) n m₁
    obtain ⟨u₂, rfl⟩ := D.mkModTrunc_surj (M := M) n m₂
    change D.mkModTrunc M n (a • (u₁ + u₂)) =
      D.mkModTrunc M n (a • u₁) + D.mkModTrunc M n (a • u₂); rw [smul_add, map_add]
  add_smul x y m := by
    obtain ⟨a, rfl⟩ := D.mkModPow_surj n x; obtain ⟨b, rfl⟩ := D.mkModPow_surj n y
    obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) n m
    change D.mkModTrunc M n ((a + b) • u) =
      D.mkModTrunc M n (a • u) + D.mkModTrunc M n (b • u); rw [add_smul, map_add]
  zero_smul m := by
    obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) n m
    change D.mkModTrunc M n ((0 : A) • u) = 0; rw [zero_smul, map_zero]

/-- Scalar multiplication formula on `M_n`. -/
theorem modTrunc_smul_mk (n : ℕ) (a : A) (u : M) :
    D.mkModPow n a • D.mkModTrunc M n u = D.mkModTrunc M n (a • u) := by rfl

/-- Transition map `M_{n+1} →+ M_n`. -/
def modTruncTransition (n : ℕ) : D.ModTrunc M (n + 1) →+ D.ModTrunc M n :=
  (Submodule.mapQ (D.sPowSubmodule M (n + 1)) (D.sPowSubmodule M n) LinearMap.id <| by
    rintro m ⟨m', hm'⟩; exact ⟨D.s • m', by rw [hm', pow_succ, mul_smul]; rfl⟩).toAddMonoidHom

/-- Compatibility of `modTruncTransition` with `mkModTrunc`. -/
theorem modTruncTransition_mk (n : ℕ) (u : M) :
    D.modTruncTransition (M := M) n (D.mkModTrunc M (n + 1) u) = D.mkModTrunc M n u := by rfl

/-- Compatibility of `modTruncTransition` with scalar multiplication. -/
theorem modTruncTransition_smul (n : ℕ) (x : D.ModPow (n + 1)) (m : D.ModTrunc M (n + 1)) :
    D.modTruncTransition (M := M) n (x • m) =
      D.modPowTransition n x • D.modTruncTransition (M := M) n m := by
  obtain ⟨a, rfl⟩ := D.mkModPow_surj (n + 1) x
  obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) (n + 1) m
  rw [D.modTrunc_smul_mk, D.modTruncTransition_mk, D.modPowTransition_mkModPow,
    D.modTruncTransition_mk, D.modTrunc_smul_mk]

/-- `C`-module structure on `M_0 = M / s M` via `modPowZeroEquivC`. -/
noncomputable scoped instance instModuleModTruncZeroC : Module C (D.ModTrunc M 0) :=
  Module.compHom (D.ModTrunc M 0) D.modPowZeroEquivC.symm.toRingHom

/-- Scalar action of `π a` on `M_0 = M / s M`. -/
theorem modTruncZero_smul_C (a : A) (u : M) :
    D.π a • D.mkModTrunc M 0 u = D.mkModTrunc M 0 (a • u) := by
  change D.modPowZeroEquivC.symm (D.modPowZeroEquivC (D.mkModPow 0 a)) • D.mkModTrunc M 0 u = _
  rw [RingEquiv.symm_apply_apply]; exact D.modTrunc_smul_mk 0 a u

end ModTrunc

end Truncated

/-! ### 2. Left Ore Set `S_n` in `A_n` via the Commuting-Endomorphism Binomial Identity -/

section OreTrunc

variable {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C] [IsNoetherianRing C]
variable (D : CentralDeformation A C)

/-- The multiplicative submonoid `S_n = {g ∈ A_n | modPowToC n g ∉ 𝔭}` for a prime `𝔭`. -/
def truncS (𝔭 : Ideal C) [𝔭.IsPrime] (n : ℕ) : Submonoid (D.ModPow n) :=
  𝔭.primeCompl.comap (D.modPowToC n).toMonoidHom

/-- Membership in `truncS`. -/
theorem mem_truncS_iff (𝔭 : Ideal C) [𝔭.IsPrime] (n : ℕ) {x : D.ModPow n} :
    x ∈ D.truncS 𝔭 n ↔ D.modPowToC n x ∉ 𝔭 := by rfl

/-- Iterated commutator `ad_g^k(u)` in `A_n` is divisible by `s^k`. -/
private theorem ad_pow_mem_s_pow (n : ℕ) (g : D.ModPow n) :
    ∀ k : ℕ, ∀ u : D.ModPow n,
      ∃ v : D.ModPow n,
        ((LinearMap.mulLeft ℤ g - LinearMap.mulRight ℤ g) ^ k) u =
          (D.mkModPow n D.s) ^ k * v := by
  intro k
  induction k with
  | zero => intro u; exact ⟨u, by simp⟩
  | succ k ih =>
    intro u
    obtain ⟨v, hv⟩ := ih u
    obtain ⟨w, hw⟩ := D.modPow_commutator_mem_s n g v
    refine ⟨w, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, hv]
    change g * ((D.mkModPow n D.s) ^ k * v) - ((D.mkModPow n D.s) ^ k * v) * g = _
    have hsc : ∀ z, (D.mkModPow n D.s) ^ k * z = z * (D.mkModPow n D.s) ^ k := fun z ↦ by
      obtain ⟨a, rfl⟩ := D.mkModPow_surj n z
      rw [← map_pow, ← map_mul, ← map_mul, D.s_pow_central]
    calc g * ((D.mkModPow n D.s) ^ k * v) - ((D.mkModPow n D.s) ^ k * v) * g
        = (D.mkModPow n D.s) ^ k * (g * v - v * g) := by
            rw [← mul_assoc, ← hsc g, mul_assoc, mul_assoc, ← mul_sub]
      _ = (D.mkModPow n D.s) ^ k * (D.mkModPow n D.s * w) := by rw [hw]
      _ = (D.mkModPow n D.s) ^ (k + 1) * w := by rw [pow_succ, mul_assoc]

/-- In `A_n`, `ad_g^(n+1)(u) = 0`. -/
private theorem ad_pow_succ_eq_zero (n : ℕ) (g u : D.ModPow n) :
    ((LinearMap.mulLeft ℤ g - LinearMap.mulRight ℤ g) ^ (n + 1)) u = 0 := by
  obtain ⟨v, hv⟩ := D.ad_pow_mem_s_pow n g (n + 1) u
  rw [hv, D.mkModPow_s_pow_eq_zero, zero_mul]

/-- Left multiplication power formula: `L_g^k u = g^k * u`. -/
private theorem mulLeft_pow_apply {R : Type*} [Ring R] (g u : R) :
    ∀ k : ℕ, ((LinearMap.mulLeft ℤ g) ^ k) u = g ^ k * u := by
  intro k; induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]; rfl

/-- Right multiplication power formula: `R_g^k u = u * g^k`. -/
private theorem mulRight_pow_apply {R : Type*} [Ring R] (g u : R) :
    ∀ k : ℕ, ((LinearMap.mulRight ℤ g) ^ k) u = u * g ^ k := by
  intro k; induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]; rfl

/-- Key binomial expansion of `g^(n+1) * u` in `A_n`. -/
private theorem pow_succ_mul_eq_sum (n : ℕ) (g u : D.ModPow n) :
    g ^ (n + 1) * u =
      ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose (j + 1)) •
          (((LinearMap.mulLeft ℤ g - LinearMap.mulRight ℤ g) ^ (n - j)) u * g ^ j * g) := by
  let L : Module.End ℤ (D.ModPow n) := LinearMap.mulLeft ℤ g
  let R : Module.End ℤ (D.ModPow n) := LinearMap.mulRight ℤ g
  let δ : Module.End ℤ (D.ModPow n) := L - R
  have hLR : Commute L R := by ext x; exact (mul_assoc g x g).symm
  have hRδ : Commute R δ := hLR.symm.sub_right (Commute.refl R)
  have hL : L = R + δ := by simp [δ]
  have hpow : L ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 2),
        R ^ j * δ ^ (n + 1 - j) * ((n + 1).choose j : Module.End ℤ (D.ModPow n)) := by
    rw [hL, hRδ.add_pow]
  rw [← mulLeft_pow_apply g u (n + 1)]
  change (L ^ (n + 1)) u = _
  rw [hpow, LinearMap.sum_apply, Finset.sum_range_succ']
  have hzero :
      (R ^ 0 * δ ^ (n + 1 - 0) * ((n + 1).choose 0 : Module.End ℤ (D.ModPow n))) u = 0 := by
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact D.ad_pow_succ_eq_zero n g u
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : n + 1 - (j + 1) = n - j := by omega
  rw [hsub, mul_apply_eq_comp, mul_apply_eq_comp]
  have hnat : (((n + 1).choose (j + 1) : Module.End ℤ (D.ModPow n))) u =
      ((n + 1).choose (j + 1)) • u := by simp
  rw [hnat, map_nsmul, map_nsmul, mulRight_pow_apply, pow_succ, ← mul_assoc]

/-- Left Ore condition for `truncS 𝔭 n` in `A_n`. -/
theorem truncS_ore_eq (𝔭 : Ideal C) [𝔭.IsPrime] (n : ℕ)
    (u : D.ModPow n) (g : D.truncS 𝔭 n) :
    ∃ (r' : D.ModPow n) (s' : D.truncS 𝔭 n), (s' : D.ModPow n) * u = r' * (g : D.ModPow n) := by
  refine ⟨∑ j ∈ Finset.range (n + 1),
      ((n + 1).choose (j + 1)) •
        (((LinearMap.mulLeft ℤ (g : D.ModPow n) - LinearMap.mulRight ℤ (g : D.ModPow n)) ^
          (n - j)) u * (g : D.ModPow n) ^ j),
    g ^ (n + 1), ?_⟩
  rw [SubmonoidClass.coe_pow, D.pow_succ_mul_eq_sum n (g : D.ModPow n) u, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_assoc _ _ _).symm

/-- Right-cancellation condition for `truncS 𝔭 n` in `A_n`. -/
theorem truncS_ore_right_cancel (𝔭 : Ideal C) [𝔭.IsPrime] (n : ℕ)
    (r₁ r₂ : D.ModPow n) (g : D.truncS 𝔭 n) (h : r₁ * (g : D.ModPow n) = r₂ * (g : D.ModPow n)) :
    ∃ s' : D.truncS 𝔭 n, (s' : D.ModPow n) * r₁ = (s' : D.ModPow n) * r₂ := by
  refine ⟨g ^ (n + 1), ?_⟩
  rw [← sub_eq_zero, ← mul_sub, SubmonoidClass.coe_pow]
  have hu : (r₁ - r₂) * (g : D.ModPow n) = 0 := by rw [sub_mul, h, sub_self]
  let L : Module.End ℤ (D.ModPow n) := LinearMap.mulLeft ℤ (g : D.ModPow n)
  let R : Module.End ℤ (D.ModPow n) := LinearMap.mulRight ℤ (g : D.ModPow n)
  let δ : Module.End ℤ (D.ModPow n) := L - R
  have hLR : Commute L R := by ext x; exact (mul_assoc _ x _).symm
  have hRδ : Commute R δ := hLR.symm.sub_right (Commute.refl R)
  have hL : L = R + δ := by simp [δ]
  have hpow : L ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 2),
        δ ^ (n + 1 - j) * R ^ j * ((n + 1).choose j : Module.End ℤ (D.ModPow n)) := by
    rw [hL, hRδ.add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hRδ.pow_left j).pow_right (n + 1 - j)]
  rw [← mulLeft_pow_apply (g : D.ModPow n) (r₁ - r₂) (n + 1)]
  change (L ^ (n + 1)) (r₁ - r₂) = 0
  rw [hpow, LinearMap.sum_apply, Finset.sum_range_succ']
  have hzero : (δ ^ (n + 1 - 0) * R ^ 0 * ((n + 1).choose 0 : Module.End ℤ (D.ModPow n)))
      (r₁ - r₂) = 0 := by
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
    exact D.ad_pow_succ_eq_zero n _ _
  rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have hnat : (((n + 1).choose (j + 1) : Module.End ℤ (D.ModPow n))) (r₁ - r₂) =
      ((n + 1).choose (j + 1)) • (r₁ - r₂) := by simp
  rw [hnat, map_nsmul, mulRight_pow_apply, pow_succ', ← mul_assoc, hu, zero_mul, smul_zero,
    map_zero]

/-- `truncS 𝔭 n` is a left Ore set in `A_n`. -/
noncomputable instance instOreSetTruncS (𝔭 : Ideal C) [𝔭.IsPrime] (n : ℕ) :
    OreLocalization.OreSet (D.truncS 𝔭 n) := by
  exact
    { ore_right_cancel := D.truncS_ore_right_cancel 𝔭 n
      oreNum := fun u g ↦ (D.truncS_ore_eq 𝔭 n u g).choose
      oreDenom := fun u g ↦ (D.truncS_ore_eq 𝔭 n u g).choose_spec.choose
      ore_eq := fun u g ↦ (D.truncS_ore_eq 𝔭 n u g).choose_spec.choose_spec }

/-- The Ore-localized truncated ring `Ã_n = S_n⁻¹ A_n`. -/
abbrev OreModPow (𝔭 : Ideal C) [𝔭.IsPrime] (n : ℕ) : Type u :=
  OreLocalization (D.truncS 𝔭 n) (D.ModPow n)

/-- The Ore-localized truncated module `M̃_n = S_n⁻¹ M_n`. -/
abbrev OreModTrunc (𝔭 : Ideal C) [𝔭.IsPrime] (M : Type u) [AddCommGroup M] [Module A M]
    (n : ℕ) : Type u :=
  OreLocalization (D.truncS 𝔭 n) (D.ModTrunc M n)

/-- Helper: `r /ₒ g = 0` in `OreLocalization` iff `∃ h ∈ S, h • r = 0`. -/
private theorem oreDiv_eq_zero_iff' {R : Type*} [Ring R] {S : Submonoid R}
    [OreLocalization.OreSet S] {X : Type*} [AddCommGroup X] [Module R X] {r : X} {g : S} :
    (r /ₒ g : OreLocalization S X) = 0 ↔ ∃ h : S, (h : R) • r = 0 := by
  rw [eq_comm, OreLocalization.zero_def, OreLocalization.oreDiv_eq_iff]
  constructor
  · rintro ⟨u, _, h₁, _⟩; exact ⟨u, by simpa [Submonoid.smul_def] using h₁⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, (h : R) * g, by simpa [Submonoid.smul_def] using hh, by simp⟩

/-- Helper: `(g : R) /ₒ g = 1` in `OreLocalization`. -/
private theorem oreDiv_self' {R : Type*} [Monoid R] {S : Submonoid R}
    [OreLocalization.OreSet S] (g : S) : ((g : R) /ₒ g : OreLocalization S R) = 1 := by
  rw [OreLocalization.one_def, OreLocalization.oreDiv_eq_iff]
  exact ⟨g, 1, by simp [Submonoid.smul_def], by simp⟩

section OreProps

variable (𝔭 : Ideal C) [𝔭.IsPrime]

/-- The image of `D.s` in `Ã_n`. -/
noncomputable def oreS (n : ℕ) : D.OreModPow 𝔭 n :=
  OreLocalization.numeratorRingHom (D.mkModPow n D.s)

/-- `oreS n` is central in `Ã_n`. -/
theorem oreS_central (n : ℕ) (x : D.OreModPow 𝔭 n) :
    D.oreS 𝔭 n * x = x * D.oreS 𝔭 n := by
  induction x using OreLocalization.ind with | _ a g
  change (D.mkModPow n D.s /ₒ 1) * (a /ₒ g) = (a /ₒ g) * (D.mkModPow n D.s /ₒ 1)
  rw [OreLocalization.mul_div_one,
    OreLocalization.oreDiv_mul_char _ _ _ _ (D.mkModPow n D.s) g
      (D.mkModPow_s_central n g).symm,
    D.mkModPow_s_central n a, mul_one]

/-- Transition ring homomorphism `Ã_{n+1} →+* Ã_n`. -/
noncomputable def oreTransition (n : ℕ) : D.OreModPow 𝔭 (n + 1) →+* D.OreModPow 𝔭 n :=
  OreLocalization.universalHom
    (OreLocalization.numeratorRingHom.comp (D.modPowTransition n))
    { toFun := fun g ↦
        let g' : D.truncS 𝔭 n := ⟨D.modPowTransition n g, by
          rw [D.mem_truncS_iff, D.modPowToC_transition]; exact g.2⟩
        { val := (g' : D.ModPow n) /ₒ 1
          inv := 1 /ₒ g'
          val_inv := by
            rw [OreLocalization.oreDiv_mul_char _ _ _ _ (g' : D.ModPow n) g' rfl,
              mul_one, mul_one, oreDiv_self']
          inv_val := by
            rw [OreLocalization.mul_div_one, one_mul, oreDiv_self'] }
      map_one' := by ext; simp [OreLocalization.one_def]
      map_mul' := fun _ _ ↦ by ext; simp }
    (fun _ ↦ rfl)

/-- Formula for `oreTransition` on fractions `a /ₒ g`. -/
theorem oreTransition_oreDiv (n : ℕ) (a : D.ModPow (n + 1)) (g : D.truncS 𝔭 (n + 1)) :
    D.oreTransition 𝔭 n (a /ₒ g) =
      D.modPowTransition n a /ₒ (⟨D.modPowTransition n g, by
        rw [D.mem_truncS_iff, D.modPowToC_transition]; exact g.2⟩ : D.truncS 𝔭 n) := by
  rw [oreTransition, OreLocalization.universalHom_apply]
  change (1 /ₒ (⟨D.modPowTransition n g, _⟩ : D.truncS 𝔭 n)) * (D.modPowTransition n a /ₒ 1) = _
  rw [OreLocalization.mul_div_one, one_mul]

/-- `oreTransition` maps `oreS (n+1)` to `oreS n`. -/
theorem oreTransition_oreS (n : ℕ) :
    D.oreTransition 𝔭 n (D.oreS 𝔭 (n + 1)) = D.oreS 𝔭 n := by
  change D.oreTransition 𝔭 n (D.mkModPow (n + 1) D.s /ₒ 1) = D.mkModPow n D.s /ₒ 1
  rw [D.oreTransition_oreDiv]; congr 1

/-- `oreTransition 𝔭 n` is surjective. -/
theorem oreTransition_surj (n : ℕ) : Function.Surjective (D.oreTransition 𝔭 n) := by
  intro x
  induction x using OreLocalization.ind with | _ a g
  obtain ⟨a₀, rfl⟩ := D.mkModPow_surj n a; obtain ⟨g₀, hg₀⟩ := D.mkModPow_surj n g.1
  have hg' : D.mkModPow (n + 1) g₀ ∈ D.truncS 𝔭 (n + 1) := by
    rw [D.mem_truncS_iff, D.modPowToC_mkModPow]
    have h2 : D.modPowToC n g.1 ∉ 𝔭 := g.2; rwa [← hg₀, D.modPowToC_mkModPow] at h2
  refine ⟨D.mkModPow (n + 1) a₀ /ₒ ⟨D.mkModPow (n + 1) g₀, hg'⟩, ?_⟩
  rw [D.oreTransition_oreDiv]; congr 1; exact Subtype.ext hg₀

/-- Kernel of `oreTransition 𝔭 n` is `(oreS (n+1))^(n+1) · Ã_{n+1}`. -/
theorem oreTransition_eq_zero_iff (n : ℕ) (x : D.OreModPow 𝔭 (n + 1)) :
    D.oreTransition 𝔭 n x = 0 ↔
      ∃ y : D.OreModPow 𝔭 (n + 1), x = (D.oreS 𝔭 (n + 1)) ^ (n + 1) * y := by
  constructor
  · intro hx
    induction x using OreLocalization.ind with | _ a g
    rw [D.oreTransition_oreDiv, oreDiv_eq_zero_iff'] at hx
    obtain ⟨h, hh⟩ := hx
    obtain ⟨h₀, hh₀⟩ := D.mkModPow_surj n h.1; obtain ⟨a₀, rfl⟩ := D.mkModPow_surj (n + 1) a
    have hh' : D.mkModPow (n + 1) h₀ ∈ D.truncS 𝔭 (n + 1) := by
      rw [D.mem_truncS_iff, D.modPowToC_mkModPow]
      have h2 : D.modPowToC n h.1 ∉ 𝔭 := h.2; rwa [← hh₀, D.modPowToC_mkModPow] at h2
    have hmul : D.mkModPow n (h₀ * a₀) = 0 := by rw [map_mul, hh₀]; exact hh
    obtain ⟨b₀, hb₀⟩ := (D.mkModPow_eq_zero_iff n).mp hmul
    let H : D.truncS 𝔭 (n + 1) := ⟨D.mkModPow (n + 1) h₀, hh'⟩
    refine ⟨D.mkModPow (n + 1) b₀ /ₒ (H * g), ?_⟩
    rw [OreLocalization.expand' (D.mkModPow (n + 1) a₀) g H]
    change (D.mkModPow (n + 1) h₀ * D.mkModPow (n + 1) a₀) /ₒ (H * g) = _
    rw [← map_mul, hb₀, map_mul, map_pow]
    have hs : (D.oreS 𝔭 (n + 1)) ^ (n + 1) = (D.mkModPow (n + 1) D.s) ^ (n + 1) /ₒ 1 := by
      rw [oreS, ← map_pow]; rfl
    rw [hs, OreLocalization.oreDiv_mul_char _ _ _ _
      ((D.mkModPow (n + 1) D.s) ^ (n + 1)) (H * g) (by
        obtain ⟨u, hu⟩ := D.mkModPow_surj (n + 1) (H * g).1
        rw [← hu, ← map_pow, ← map_mul, ← map_mul, D.s_pow_central]), mul_one]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, D.oreTransition_oreS]
    have hs0 : (D.oreS 𝔭 n) ^ (n + 1) = 0 := by
      rw [oreS, ← map_pow, D.mkModPow_s_pow_eq_zero, map_zero]
    rw [hs0, zero_mul]
/-- If `s * x = 0` in `Ã_{n+1}`, then `oreTransition 𝔭 n x = 0` in `Ã_n`. -/
theorem oreTransition_eq_zero_of_s_mul_eq_zero (n : ℕ) (x : D.OreModPow 𝔭 (n + 1))
    (hx : D.oreS 𝔭 (n + 1) * x = 0) : D.oreTransition 𝔭 n x = 0 := by
  induction x using OreLocalization.ind with | _ a g
  have hx' : (D.mkModPow (n + 1) D.s * a) /ₒ g = 0 := by
    rw [← hx, oreS]
    change (D.mkModPow (n + 1) D.s * a) /ₒ g = (D.mkModPow (n + 1) D.s /ₒ 1) * (a /ₒ g)
    rw [OreLocalization.oreDiv_mul_char _ _ _ _ (D.mkModPow (n + 1) D.s) g
      (D.mkModPow_s_central (n + 1) g).symm, mul_one]
  rw [oreDiv_eq_zero_iff'] at hx'
  obtain ⟨h, hh⟩ := hx'
  obtain ⟨h₀, hh₀⟩ := D.mkModPow_surj (n + 1) h.1; obtain ⟨a₀, rfl⟩ := D.mkModPow_surj (n + 1) a
  have h1 : D.mkModPow (n + 1) (D.s * (h₀ * a₀)) = 0 := by
    rw [map_mul, map_mul, hh₀, ← mul_assoc, D.mkModPow_s_central (n + 1) h.1, mul_assoc]; exact hh
  obtain ⟨b₀, hb₀⟩ := (D.mkModPow_eq_zero_iff (n + 1)).mp h1
  have h2 : h₀ * a₀ = D.s ^ (n + 1) * b₀ :=
    sub_eq_zero.mp (D.s_reg _ (by rw [mul_sub, hb₀, pow_succ', mul_assoc, sub_self]))
  rw [D.oreTransition_oreDiv, oreDiv_eq_zero_iff']
  refine ⟨⟨D.modPowTransition n h.1, by
    rw [D.mem_truncS_iff, D.modPowToC_transition]; exact h.2⟩, ?_⟩
  change D.modPowTransition n h.1 * D.mkModPow n a₀ = 0
  rw [← hh₀, D.modPowTransition_mkModPow, ← map_mul, h2, D.mkModPow_eq_zero_iff]
  exact ⟨b₀, rfl⟩
/-- `oreModPow 𝔭 0` is isomorphic to `Localization.AtPrime 𝔭`. -/
noncomputable def oreModPowZeroEquivLoc : D.OreModPow 𝔭 0 ≃+* Localization.AtPrime 𝔭 := by
  let e : D.ModPow 0 ≃+* C := D.modPowZeroEquivC
  let toFun : D.OreModPow 𝔭 0 →+* Localization.AtPrime 𝔭 :=
    OreLocalization.universalHom
      ((algebraMap C (Localization.AtPrime 𝔭)).comp e.toRingHom)
      { toFun := fun g ↦ (IsLocalization.map_units (Localization.AtPrime 𝔭)
          (⟨e g.1, g.2⟩ : 𝔭.primeCompl)).unit
        map_one' := by ext; simp
        map_mul' := fun _ _ ↦ by ext; simp }
      (fun _ ↦ rfl)
  have hnum : ∀ a : D.ModPow 0, toFun (a /ₒ 1) = algebraMap C (Localization.AtPrime 𝔭) (e a) :=
    fun _ ↦ OreLocalization.universalHom_commutes _ _ _
  have hmul_g : ∀ (a : D.ModPow 0) (g : D.truncS 𝔭 0), (a /ₒ g) * (g.1 /ₒ 1) = a /ₒ 1 := by
    intro a g
    have hc : g.1 * a = a * g.1 := e.injective (by rw [map_mul, map_mul, mul_comm])
    rw [OreLocalization.oreDiv_mul_char a g.1 g 1 a 1 (by simp), one_mul,
      OreLocalization.oreDiv_eq_iff]
    exact ⟨g, 1, by change g.1 * a = 1 * (a * g.1); rw [one_mul, hc], by simp⟩
  have hto : ∀ (a : D.ModPow 0) (g : D.truncS 𝔭 0),
      toFun (a /ₒ g) = Localization.mk (e a) ⟨e g.1, (D.mem_truncS_iff 𝔭 0).mp g.2⟩ := by
    intro a g
    have hg : e g.1 ∈ 𝔭.primeCompl := (D.mem_truncS_iff 𝔭 0).mp g.2
    apply (IsLocalization.map_units (Localization.AtPrime 𝔭) ⟨e g.1, hg⟩).mul_right_cancel
    rw [← hnum g.1, ← map_mul, hmul_g, hnum a, hnum g.1, Localization.mk_eq_mk',
      IsLocalization.mk'_spec]
  refine RingEquiv.ofBijective toFun
    ⟨(injective_iff_map_eq_zero toFun).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · induction x using OreLocalization.ind with | _ a g
    have h0 : algebraMap C (Localization.AtPrime 𝔭) (e a) = 0 := by
      rw [← hnum a, ← hmul_g a g, map_mul, hx, zero_mul]
    obtain ⟨h, hh⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl (Localization.AtPrime 𝔭) _).mp h0
    rw [oreDiv_eq_zero_iff']
    refine ⟨⟨e.symm h.1, (D.mem_truncS_iff 𝔭 0).mpr (by
        change e (e.symm h.1) ∉ 𝔭; rw [e.apply_symm_apply]; exact h.2)⟩,
      e.injective (by
        change e (e.symm h.1 * a) = e 0; rw [map_mul, e.apply_symm_apply, hh, map_zero])⟩
  · induction y using Localization.induction_on with | H p
    rcases p with ⟨c, g⟩
    refine ⟨e.symm c /ₒ ⟨e.symm g.1, (D.mem_truncS_iff 𝔭 0).mpr (by
      change e (e.symm g.1) ∉ 𝔭; rw [e.apply_symm_apply]; exact g.2)⟩, ?_⟩
    rw [hto]; congr 1
    · exact e.apply_symm_apply c
    · exact Subtype.ext (e.apply_symm_apply g.1)
/-- Formula for `oreModPowZeroEquivLoc` on `mkModPow 0 a /ₒ 1`. -/
theorem oreModPowZeroEquivLoc_mk (a : A) :
    D.oreModPowZeroEquivLoc 𝔭 (D.mkModPow 0 a /ₒ 1) =
      algebraMap C (Localization.AtPrime 𝔭) (D.π a) :=
  OreLocalization.universalHom_commutes _ _ (fun _ ↦ rfl)
/-! #### Transition maps on Ore-localized truncated modules `M̃_n` -/
section OreMod
variable {M : Type u} [AddCommGroup M] [Module A M]
/-- Transition map `M̃_{n+1} →+ M̃_n`. -/
noncomputable def oreModTransition (n : ℕ) :
    D.OreModTrunc 𝔭 M (n + 1) →+ D.OreModTrunc 𝔭 M n := by
  let liftFn : D.ModTrunc M (n + 1) × D.truncS 𝔭 (n + 1) → D.OreModTrunc 𝔭 M n :=
    fun p ↦ D.modTruncTransition (M := M) n p.1 /ₒ
      (⟨D.modPowTransition n p.2.1, by
        rw [D.mem_truncS_iff, D.modPowToC_transition]; exact p.2.2⟩ : D.truncS 𝔭 n)
  have hwd : ∀ (p q : D.ModTrunc M (n + 1) × D.truncS 𝔭 (n + 1)),
      OreLocalization.oreEqv (D.truncS 𝔭 (n + 1)) (D.ModTrunc M (n + 1)) p q →
      liftFn p = liftFn q := by
    rintro ⟨m₁, g₁⟩ ⟨m₂, g₂⟩ ⟨u, r, h₁, h₂⟩
    dsimp [liftFn]; rw [OreLocalization.oreDiv_eq_iff]
    refine ⟨⟨D.modPowTransition n u.1, by
        rw [D.mem_truncS_iff, D.modPowToC_transition]; exact u.2⟩,
      D.modPowTransition n r, ?_, ?_⟩
    · change D.modPowTransition n u.1 • D.modTruncTransition (M := M) n m₂ =
        D.modPowTransition n r • D.modTruncTransition (M := M) n m₁
      rw [← D.modTruncTransition_smul, ← D.modTruncTransition_smul]; exact congrArg _ h₁
    · change D.modPowTransition n u.1 * D.modPowTransition n g₂.1 =
        D.modPowTransition n r * D.modPowTransition n g₁.1
      rw [← map_mul, ← map_mul]; exact congrArg (D.modPowTransition n) h₂
  refine
    { toFun := @Quotient.lift _ _ (OreLocalization.oreEqv _ _) liftFn hwd
      map_zero' := by
        rw [← OreLocalization.zero_oreDiv (X := D.ModTrunc M (n + 1)) (1 : D.truncS 𝔭 (n + 1))]
        change D.modTruncTransition (M := M) n 0 /ₒ _ = 0
        rw [map_zero, OreLocalization.zero_oreDiv]
      map_add' := fun x y ↦ by
        induction x using OreLocalization.ind with | _ m₁ g₁
        induction y using OreLocalization.ind with | _ m₂ g₂
        rcases OreLocalization.oreDivAddChar' m₁ m₂ g₁ g₂ with ⟨r, u, hu, hadd⟩
        rw [hadd]
        change D.modTruncTransition (M := M) n (u.1 • m₁ + r • m₂) /ₒ
            ⟨D.modPowTransition n (u.1 * g₁.1), _⟩ =
          liftFn (m₁, g₁) + liftFn (m₂, g₂)
        dsimp [liftFn]
        rw [map_add, D.modTruncTransition_smul, D.modTruncTransition_smul]
        let g₁' : D.truncS 𝔭 n := ⟨D.modPowTransition n g₁.1, by
          rw [D.mem_truncS_iff, D.modPowToC_transition]; exact g₁.2⟩
        let g₂' : D.truncS 𝔭 n := ⟨D.modPowTransition n g₂.1, by
          rw [D.mem_truncS_iff, D.modPowToC_transition]; exact g₂.2⟩
        let u' : D.truncS 𝔭 n := ⟨D.modPowTransition n u.1, by
          rw [D.mem_truncS_iff, D.modPowToC_transition]; exact u.2⟩
        have hu' : (u' : D.ModPow n) * (g₁' : D.ModPow n) =
            D.modPowTransition n r * (g₂' : D.ModPow n) := by
          change D.modPowTransition n u.1 * D.modPowTransition n g₁.1 =
            D.modPowTransition n r * D.modPowTransition n g₂.1
          rw [← map_mul, ← map_mul]; exact congrArg (D.modPowTransition n) hu
        have hden : (⟨D.modPowTransition n (u.1 * g₁.1), by
            rw [D.mem_truncS_iff, D.modPowToC_transition]; exact (u * g₁).2⟩ : D.truncS 𝔭 n) =
            u' * g₁' := Subtype.ext (map_mul _ _ _)
        rw [hden]
        exact (OreLocalization.oreDiv_add_char _ _ (D.modPowTransition n r) u' hu').symm }

/-- Formula for `oreModTransition` on `m /ₒ g`. -/
theorem oreModTransition_oreDiv (n : ℕ) (m : D.ModTrunc M (n + 1)) (g : D.truncS 𝔭 (n + 1)) :
    D.oreModTransition 𝔭 (M := M) n (m /ₒ g) =
      D.modTruncTransition (M := M) n m /ₒ
        (⟨D.modPowTransition n g.1, by
          rw [D.mem_truncS_iff, D.modPowToC_transition]; exact g.2⟩ : D.truncS 𝔭 n) := by rfl

/-- Compatibility of `oreModTransition` with scalar multiplication. -/
theorem oreModTransition_smul (n : ℕ) (x : D.OreModPow 𝔭 (n + 1))
    (m : D.OreModTrunc 𝔭 M (n + 1)) :
    D.oreModTransition 𝔭 (M := M) n (x • m) =
      D.oreTransition 𝔭 n x • D.oreModTransition 𝔭 (M := M) n m := by
  induction x using OreLocalization.ind with | _ a g₁
  induction m using OreLocalization.ind with | _ u g₂
  rcases OreLocalization.oreDivSMulChar' a u g₁ g₂ with ⟨r, s', hs', hsmul⟩
  rw [hsmul, D.oreModTransition_oreDiv, D.oreTransition_oreDiv, D.oreModTransition_oreDiv]
  have hs'' : D.modPowTransition n s'.1 * D.modPowTransition n a =
      D.modPowTransition n r * D.modPowTransition n g₂.1 := by rw [← map_mul, ← map_mul, hs']
  symm
  rw [OreLocalization.oreDiv_smul_char _ _ _ _ (D.modPowTransition n r)
    (⟨D.modPowTransition n s'.1, by
      rw [D.mem_truncS_iff, D.modPowToC_transition]; exact s'.2⟩ : D.truncS 𝔭 n) hs'',
    D.modTruncTransition_smul]
  congr 1; exact Subtype.ext (map_mul _ _ _).symm

/-- `oreModTransition 𝔭 n` is surjective. -/
theorem oreModTransition_surj (n : ℕ) : Function.Surjective (D.oreModTransition 𝔭 (M := M) n) := by
  intro x
  induction x using OreLocalization.ind with | _ m g
  obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) n m; obtain ⟨g₀, hg₀⟩ := D.mkModPow_surj n g.1
  have hg' : D.mkModPow (n + 1) g₀ ∈ D.truncS 𝔭 (n + 1) := by
    rw [D.mem_truncS_iff, D.modPowToC_mkModPow]
    have h2 : D.modPowToC n g.1 ∉ 𝔭 := g.2; rwa [← hg₀, D.modPowToC_mkModPow] at h2
  refine ⟨D.mkModTrunc M (n + 1) u /ₒ ⟨D.mkModPow (n + 1) g₀, hg'⟩, ?_⟩
  rw [D.oreModTransition_oreDiv]; congr 1; exact Subtype.ext hg₀

/-- Kernel of `oreModTransition 𝔭 n` is `(oreS (n+1))^(n+1) • M̃_{n+1}`. -/
theorem oreModTransition_eq_zero_iff (n : ℕ) (m : D.OreModTrunc 𝔭 M (n + 1)) :
    D.oreModTransition 𝔭 (M := M) n m = 0 ↔
      ∃ m' : D.OreModTrunc 𝔭 M (n + 1), m = (D.oreS 𝔭 (n + 1)) ^ (n + 1) • m' := by
  constructor
  · intro hm
    induction m using OreLocalization.ind with | _ u g
    rw [D.oreModTransition_oreDiv, oreDiv_eq_zero_iff'] at hm
    obtain ⟨h, hh⟩ := hm
    obtain ⟨h₀, hh₀⟩ := D.mkModPow_surj n h.1
    obtain ⟨u₀, rfl⟩ := D.mkModTrunc_surj (M := M) (n + 1) u
    have hh' : D.mkModPow (n + 1) h₀ ∈ D.truncS 𝔭 (n + 1) := by
      rw [D.mem_truncS_iff, D.modPowToC_mkModPow]
      have h2 : D.modPowToC n h.1 ∉ 𝔭 := h.2; rwa [← hh₀, D.modPowToC_mkModPow] at h2
    have hmul : D.mkModTrunc M n (h₀ • u₀) = 0 := by rw [← D.modTrunc_smul_mk, hh₀]; exact hh
    obtain ⟨v₀, hv₀⟩ := (D.mkModTrunc_eq_zero_iff (M := M) n).mp hmul
    let H : D.truncS 𝔭 (n + 1) := ⟨D.mkModPow (n + 1) h₀, hh'⟩
    refine ⟨D.mkModTrunc M (n + 1) v₀ /ₒ (H * g), ?_⟩
    rw [OreLocalization.expand' (D.mkModTrunc M (n + 1) u₀) g H]
    change (D.mkModPow (n + 1) h₀ • D.mkModTrunc M (n + 1) u₀) /ₒ (H * g) = _
    rw [D.modTrunc_smul_mk, hv₀, ← D.modTrunc_smul_mk, map_pow]
    have hs : (D.oreS 𝔭 (n + 1)) ^ (n + 1) = (D.mkModPow (n + 1) D.s) ^ (n + 1) /ₒ 1 := by
      rw [oreS, ← map_pow]; rfl
    rw [hs, OreLocalization.oreDiv_smul_char _ _ _ _
      ((D.mkModPow (n + 1) D.s) ^ (n + 1)) (H * g) (by
        obtain ⟨a, ha⟩ := D.mkModPow_surj (n + 1) (H * g).1
        rw [← ha, ← map_pow, ← map_mul, ← map_mul, D.s_pow_central]), mul_one]
  · rintro ⟨m', rfl⟩
    rw [D.oreModTransition_smul, map_pow, D.oreTransition_oreS]
    have hs0 : (D.oreS 𝔭 n) ^ (n + 1) = 0 := by
      rw [oreS, ← map_pow, D.mkModPow_s_pow_eq_zero, map_zero]
    rw [hs0, zero_smul]

/-- If `s` is regular on `M` and `s • m = 0` in `M̃_{n+1}`, then `oreModTransition 𝔭 n m = 0`. -/
theorem oreModTransition_eq_zero_of_s_smul_eq_zero (hsM : ∀ m : M, D.s • m = 0 → m = 0)
    (n : ℕ) (m : D.OreModTrunc 𝔭 M (n + 1)) (hm : D.oreS 𝔭 (n + 1) • m = 0) :
    D.oreModTransition 𝔭 (M := M) n m = 0 := by
  induction m using OreLocalization.ind with | _ u g
  have hm' : (D.mkModPow (n + 1) D.s • u) /ₒ g = 0 := by
    rw [← hm, oreS]
    change (D.mkModPow (n + 1) D.s • u) /ₒ g = (D.mkModPow (n + 1) D.s /ₒ 1) • (u /ₒ g)
    rw [OreLocalization.oreDiv_smul_char _ _ _ _ (D.mkModPow (n + 1) D.s) g
      (D.mkModPow_s_central (n + 1) g).symm, mul_one]
  rw [oreDiv_eq_zero_iff'] at hm'
  obtain ⟨h, hh⟩ := hm'
  obtain ⟨h₀, hh₀⟩ := D.mkModPow_surj (n + 1) h.1
  obtain ⟨u₀, rfl⟩ := D.mkModTrunc_surj (M := M) (n + 1) u
  have h1 : D.mkModTrunc M (n + 1) (D.s • (h₀ • u₀)) = 0 := by
    rw [smul_smul, (D.s_central h₀).eq, ← smul_smul, ← D.modTrunc_smul_mk, ← D.modTrunc_smul_mk,
      hh₀]
    exact hh
  obtain ⟨v₀, hv₀⟩ := (D.mkModTrunc_eq_zero_iff (M := M) (n + 1)).mp h1
  have h2 : h₀ • u₀ = D.s ^ (n + 1) • v₀ :=
    sub_eq_zero.mp (hsM _ (by rw [smul_sub, hv₀, pow_succ', mul_smul, sub_self]))
  rw [D.oreModTransition_oreDiv, oreDiv_eq_zero_iff']
  refine ⟨⟨D.modPowTransition n h.1, by
    rw [D.mem_truncS_iff, D.modPowToC_transition]; exact h.2⟩, ?_⟩
  change D.modPowTransition n h.1 • D.mkModTrunc M n u₀ = 0
  rw [← hh₀, D.modPowTransition_mkModPow, D.modTrunc_smul_mk, h2, D.mkModTrunc_eq_zero_iff]
  exact ⟨v₀, rfl⟩

/-- Equivalence between `M̃_0` and `LocalizedModule 𝔭.primeCompl (M / s M)`. -/
noncomputable def oreModTruncZeroEquivLoc :
    D.OreModTrunc 𝔭 M 0 ≃+ LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0) := by
  let e := D.modPowZeroEquivC
  have hsmul : ∀ (a : D.ModPow 0) (m : D.ModTrunc M 0), e a • m = a • m := fun a m ↦ by
    change e.symm (e a) • m = a • m; rw [RingEquiv.symm_apply_apply]
  let toFun0 : D.ModTrunc M 0 × D.truncS 𝔭 0 → LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0) :=
    fun p ↦ LocalizedModule.mk p.1 ⟨e p.2.1, p.2.2⟩
  have hto : ∀ p q, OreLocalization.oreEqv (D.truncS 𝔭 0) (D.ModTrunc M 0) p q →
      toFun0 p = toFun0 q := by
    rintro ⟨m₁, g₁⟩ ⟨m₂, g₂⟩ ⟨u, r, h₁, h₂⟩
    dsimp [toFun0]; rw [LocalizedModule.mk_eq]; refine ⟨⟨e u.1, u.2⟩, ?_⟩
    have hmul : e u.1 * e g₂.1 = e r * e g₁.1 := by rw [← map_mul, ← map_mul, h₂]
    change e u.1 • (e g₂.1 • m₁) = e u.1 • (e g₁.1 • m₂)
    have h₁' : u.1 • m₂ = r • m₁ := h₁
    calc e u.1 • (e g₂.1 • m₁)
        = (e u.1 * e g₂.1) • m₁ := (mul_smul _ _ _).symm
      _ = (e r * e g₁.1) • m₁ := by rw [hmul]
      _ = e g₁.1 • (e r • m₁) := by rw [mul_comm, mul_smul]
      _ = g₁.1 • (r • m₁) := by rw [hsmul, hsmul]
      _ = g₁.1 • (u.1 • m₂) := by rw [← h₁']
      _ = e g₁.1 • (e u.1 • m₂) := by rw [hsmul, hsmul]
      _ = (e g₁.1 * e u.1) • m₂ := (mul_smul _ _ _).symm
      _ = e u.1 • (e g₁.1 • m₂) := by rw [mul_comm, mul_smul]
  let toFun : D.OreModTrunc 𝔭 M 0 → LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0) :=
    @Quotient.lift _ _ (OreLocalization.oreEqv _ _) toFun0 hto
  let invFun : LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0) → D.OreModTrunc 𝔭 M 0 :=
    fun x ↦ LocalizedModule.liftOn x
      (fun (p : D.ModTrunc M 0 × 𝔭.primeCompl) ↦ p.1 /ₒ (⟨e.symm p.2.1, by
        rw [D.mem_truncS_iff]; change e (e.symm p.2.1) ∉ 𝔭
        rw [RingEquiv.apply_symm_apply]; exact p.2.2⟩ : D.truncS 𝔭 0)) <| by
      rintro ⟨m₁, g₁⟩ ⟨m₂, g₂⟩ ⟨u, hu⟩
      rw [OreLocalization.oreDiv_eq_iff]
      refine ⟨⟨e.symm (u.1 * g₁.1), by
          rw [D.mem_truncS_iff]; change e (e.symm _) ∉ 𝔭
          rw [RingEquiv.apply_symm_apply]; exact (u * g₁).2⟩,
        e.symm (u.1 * g₂.1), ?_, ?_⟩
      · change e.symm (u.1 * g₁.1) • m₂ = e.symm (u.1 * g₂.1) • m₁
        rw [map_mul, map_mul, mul_smul, mul_smul]
        exact hu.symm
      · change e.symm (u.1 * g₁.1) * e.symm g₂.1 = e.symm (u.1 * g₂.1) * e.symm g₁.1
        rw [← map_mul, ← map_mul]; congr 1; ring
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        induction x using OreLocalization.ind with | _ m g
        change m /ₒ ⟨e.symm (e g.1), _⟩ = m /ₒ g
        congr 1; exact Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun y ↦ by
        induction y using LocalizedModule.induction_on with | h m g
        change LocalizedModule.mk m ⟨e (e.symm g.1), _⟩ = LocalizedModule.mk m g
        congr 1; exact Subtype.ext (e.apply_symm_apply g.1)
      map_add' := fun x y ↦ by
        induction x using OreLocalization.ind with | _ m₁ g₁
        induction y using OreLocalization.ind with | _ m₂ g₂
        rcases OreLocalization.oreDivAddChar' m₁ m₂ g₁ g₂ with ⟨r, u, hu, hadd⟩
        rw [hadd]
        have hg₁ : e g₁.1 ∈ 𝔭.primeCompl := (D.mem_truncS_iff 𝔭 0).mp g₁.2
        have hg₂ : e g₂.1 ∈ 𝔭.primeCompl := (D.mem_truncS_iff 𝔭 0).mp g₂.2
        have hgu : e (u.1 * g₁.1) ∈ 𝔭.primeCompl := (D.mem_truncS_iff 𝔭 0).mp (u * g₁).2
        change LocalizedModule.mk (u • m₁ + r • m₂) ⟨e (u.1 * g₁.1), hgu⟩ =
          LocalizedModule.mk m₁ ⟨e g₁.1, hg₁⟩ + LocalizedModule.mk m₂ ⟨e g₂.1, hg₂⟩
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
        have hmul : e u.1 * e g₁.1 = e r * e g₂.1 := by rw [← map_mul, ← map_mul, hu]
        change (1 : C) • ((e g₁.1 * e g₂.1) • (u.1 • m₁ + r • m₂)) =
          (1 : C) • (e (u.1 * g₁.1) • (e g₂.1 • m₁ + e g₁.1 • m₂))
        rw [one_smul, one_smul, smul_add, smul_add, ← hsmul u.1 m₁, ← hsmul r m₂,
          smul_smul, smul_smul, smul_smul, smul_smul, map_mul]
        congr 1
        · congr 1; ring
        · congr 1
          calc e g₁.1 * e g₂.1 * e r = e g₁.1 * (e r * e g₂.1) := by ring
            _ = e g₁.1 * (e u.1 * e g₁.1) := by rw [← hmul]
            _ = e u.1 * e g₁.1 * e g₁.1 := by ring }

/-- `oreModTruncZeroEquivLoc` is semilinear over `oreModPowZeroEquivLoc`. -/
theorem oreModTruncZeroEquivLoc_smul (x : D.OreModPow 𝔭 0) (m : D.OreModTrunc 𝔭 M 0) :
    D.oreModTruncZeroEquivLoc 𝔭 (M := M) (x • m) =
      D.oreModPowZeroEquivLoc 𝔭 x • D.oreModTruncZeroEquivLoc 𝔭 (M := M) m := by
  let e := D.modPowZeroEquivC
  induction x using OreLocalization.ind with | _ a g₁
  induction m using OreLocalization.ind with | _ u g₂
  rcases OreLocalization.oreDivSMulChar' a u g₁ g₂ with ⟨r, s', hs', hsmul⟩
  rw [hsmul]
  have hg₁ : e g₁.1 ∈ 𝔭.primeCompl := (D.mem_truncS_iff 𝔭 0).mp g₁.2
  have hg₂ : e g₂.1 ∈ 𝔭.primeCompl := (D.mem_truncS_iff 𝔭 0).mp g₂.2
  have hpow_num : ∀ b : D.ModPow 0,
      D.oreModPowZeroEquivLoc 𝔭 (b /ₒ 1) = algebraMap C (Localization.AtPrime 𝔭) (e b) := by
    intro b; obtain ⟨b₀, rfl⟩ := D.mkModPow_surj 0 b
    exact D.oreModPowZeroEquivLoc_mk 𝔭 b₀
  have hpow : D.oreModPowZeroEquivLoc 𝔭 (a /ₒ g₁) = Localization.mk (e a) ⟨e g₁.1, hg₁⟩ := by
    have hu : IsUnit (algebraMap C (Localization.AtPrime 𝔭) (e g₁.1)) :=
      IsLocalization.map_units (Localization.AtPrime 𝔭) ⟨e g₁.1, hg₁⟩
    apply hu.mul_right_cancel
    rw [← hpow_num g₁.1, ← map_mul]
    have hmul : (a /ₒ g₁) * (g₁.1 /ₒ 1) = a /ₒ 1 := by
      have hcomm : g₁.1 * a = a * g₁.1 := e.injective (by rw [map_mul, map_mul, mul_comm])
      rw [OreLocalization.oreDiv_mul_char a g₁.1 g₁ 1 a 1 (by simp), one_mul,
        OreLocalization.oreDiv_eq_iff]
      exact ⟨g₁, 1, by change g₁.1 * a = 1 * (a * g₁.1); rw [one_mul, hcomm], by simp⟩
    rw [hmul, hpow_num a, hpow_num g₁.1, Localization.mk_eq_mk', IsLocalization.mk'_spec]
  rw [hpow]
  have hmod : ∀ (v : D.ModTrunc M 0) (g : D.truncS 𝔭 0),
      D.oreModTruncZeroEquivLoc 𝔭 (M := M) (v /ₒ g) =
        LocalizedModule.mk v ⟨e g.1, (D.mem_truncS_iff 𝔭 0).mp g.2⟩ := fun _ _ ↦ rfl
  rw [hmod, hmod, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
  have hsmul' : ∀ (b : D.ModPow 0) (v : D.ModTrunc M 0), e b • v = b • v := fun b v ↦ by
    change e.symm (e b) • v = b • v; rw [RingEquiv.symm_apply_apply]
  have hs'' : e s'.1 * e a = e r * e g₂.1 := by rw [← map_mul, ← map_mul, hs']
  change (1 : C) • ((e g₁.1 * e g₂.1) • (r • u)) = (1 : C) • (e (s'.1 * g₁.1) • (e a • u))
  rw [one_smul, one_smul, ← hsmul' r u, smul_smul, smul_smul, map_mul]
  congr 1
  calc e g₁.1 * e g₂.1 * e r = e g₁.1 * (e r * e g₂.1) := by ring
    _ = e g₁.1 * (e s'.1 * e a) := by rw [← hs'']
    _ = e s'.1 * e g₁.1 * e a := by ring
end OreMod
end OreProps
end OreTrunc
/-! ### 3. The `s`-Adic Inverse-Limit Completion `(Â, ŝ, M̂)` -/
section Completion
variable {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C] [IsNoetherianRing C]
variable (D : CentralDeformation A C) (𝔭 : Ideal C) [𝔭.IsPrime]
/-- The `s`-adic completion `Â = lim_← S_n⁻¹ (A / s^(n+1) A)` at the prime `𝔭`. -/
structure Completion : Type u where
  /-- Component at level `n` in `S_n⁻¹ (A / s^(n+1) A)`. -/
  val : ∀ n : ℕ, D.OreModPow 𝔭 n
  /-- Inverse-system compatibility along `oreTransition`. -/
  compat : ∀ n : ℕ, D.oreTransition 𝔭 n (val (n + 1)) = val n
/-- Extensionality for `Completion`. -/
@[ext]
theorem Completion.ext {x y : D.Completion 𝔭} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; exact funext h
/-- `Ring` structure on `Â = D.Completion 𝔭`. -/
noncomputable instance instRingCompletion : Ring (D.Completion 𝔭) where
  zero := ⟨fun _ ↦ 0, fun n ↦ map_zero (D.oreTransition 𝔭 n)⟩
  one := ⟨fun _ ↦ 1, fun n ↦ map_one (D.oreTransition 𝔭 n)⟩
  add x y := ⟨fun n ↦ x.val n + y.val n, fun n ↦ by rw [map_add, x.compat n, y.compat n]⟩
  neg x := ⟨fun n ↦ -x.val n, fun n ↦ by rw [map_neg, x.compat n]⟩
  sub x y := ⟨fun n ↦ x.val n - y.val n, fun n ↦ by rw [map_sub, x.compat n, y.compat n]⟩
  mul x y := ⟨fun n ↦ x.val n * y.val n, fun n ↦ by rw [map_mul, x.compat n, y.compat n]⟩
  nsmul k x := ⟨fun n ↦ k • x.val n, fun n ↦ by rw [map_nsmul, x.compat n]⟩
  zsmul k x := ⟨fun n ↦ k • x.val n, fun n ↦ by rw [map_zsmul, x.compat n]⟩
  add_assoc x y z := Completion.ext D 𝔭 fun n ↦ add_assoc (x.val n) (y.val n) (z.val n)
  zero_add x := Completion.ext D 𝔭 fun n ↦ zero_add (x.val n)
  add_zero x := Completion.ext D 𝔭 fun n ↦ add_zero (x.val n)
  nsmul_zero x := Completion.ext D 𝔭 fun n ↦ zero_nsmul (x.val n)
  nsmul_succ k x := Completion.ext D 𝔭 fun n ↦ succ_nsmul (x.val n) k
  zsmul_zero' x := Completion.ext D 𝔭 fun n ↦ zero_zsmul (x.val n)
  zsmul_succ' k x := Completion.ext D 𝔭 fun n ↦ by
    change ((k.succ : ℕ) : ℤ) • x.val n = (k : ℤ) • x.val n + x.val n
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k x := Completion.ext D 𝔭 fun n ↦ by
    change Int.negSucc k • x.val n = -(((k.succ : ℕ) : ℤ) • x.val n)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg x y := Completion.ext D 𝔭 fun n ↦ sub_eq_add_neg (x.val n) (y.val n)
  neg_add_cancel x := Completion.ext D 𝔭 fun n ↦ neg_add_cancel (x.val n)
  add_comm x y := Completion.ext D 𝔭 fun n ↦ add_comm (x.val n) (y.val n)
  mul_assoc x y z := Completion.ext D 𝔭 fun n ↦ mul_assoc (x.val n) (y.val n) (z.val n)
  one_mul x := Completion.ext D 𝔭 fun n ↦ one_mul (x.val n)
  mul_one x := Completion.ext D 𝔭 fun n ↦ mul_one (x.val n)
  left_distrib x y z := Completion.ext D 𝔭 fun n ↦ left_distrib (x.val n) (y.val n) (z.val n)
  right_distrib x y z := Completion.ext D 𝔭 fun n ↦ right_distrib (x.val n) (y.val n) (z.val n)
  zero_mul x := Completion.ext D 𝔭 fun n ↦ zero_mul (x.val n)
  mul_zero x := Completion.ext D 𝔭 fun n ↦ mul_zero (x.val n)
private theorem completion_zero_val (n : ℕ) : (0 : D.Completion 𝔭).val n = 0 := by rfl
private theorem completion_one_val (n : ℕ) : (1 : D.Completion 𝔭).val n = 1 := by rfl
private theorem completion_add_val (x y : D.Completion 𝔭) (n : ℕ) :
    (x + y).val n = x.val n + y.val n := by rfl
private theorem completion_mul_val (x y : D.Completion 𝔭) (n : ℕ) :
    (x * y).val n = x.val n * y.val n := by rfl
/-- Canonical ring homomorphism `A →+* Â`. -/
noncomputable def toCompletion : A →+* D.Completion 𝔭 where
  toFun a := ⟨fun n ↦ OreLocalization.numeratorRingHom (D.mkModPow n a), fun n ↦ by
    change D.oreTransition 𝔭 n (D.mkModPow (n + 1) a /ₒ 1) = D.mkModPow n a /ₒ 1
    rw [D.oreTransition_oreDiv]; congr 1⟩
  map_one' := Completion.ext D 𝔭 fun n ↦ by
    rw [D.completion_one_val]
    exact map_one (OreLocalization.numeratorRingHom.comp (D.mkModPow n))
  map_mul' a b := Completion.ext D 𝔭 fun n ↦ by
    rw [D.completion_mul_val]
    exact map_mul (OreLocalization.numeratorRingHom.comp (D.mkModPow n)) a b
  map_zero' := Completion.ext D 𝔭 fun n ↦ by
    rw [D.completion_zero_val]
    exact map_zero (OreLocalization.numeratorRingHom.comp (D.mkModPow n))
  map_add' a b := Completion.ext D 𝔭 fun n ↦ by
    rw [D.completion_add_val]
    exact map_add (OreLocalization.numeratorRingHom.comp (D.mkModPow n)) a b

private theorem toCompletion_val (a : A) (n : ℕ) :
    (D.toCompletion 𝔭 a).val n = D.mkModPow n a /ₒ 1 := by rfl

/-- `ℚ`-algebra structure on `Â`. -/
noncomputable instance instAlgebraRatCompletion : Algebra ℚ (D.Completion 𝔭) :=
  algebraOfCentralHom ((D.toCompletion 𝔭).comp (algebraMap ℚ A)) fun q x ↦
    Completion.ext D 𝔭 fun n ↦ by
      rw [D.completion_mul_val, D.completion_mul_val]
      exact Algebra.commutes q (x.val n)

/-- The central regular element `ŝ ∈ Â`. -/
noncomputable def completionS : D.Completion 𝔭 := D.toCompletion 𝔭 D.s
/-- The canonical map `toCompletion` sends `D.s` to `completionS`. -/
@[simp] theorem toCompletion_s : D.toCompletion 𝔭 D.s = D.completionS 𝔭 := by
  unfold completionS; rfl
/-- Component `n` of `completionS` is `oreS n`. -/
theorem completionS_val (n : ℕ) : (D.completionS 𝔭).val n = D.oreS 𝔭 n :=
  D.toCompletion_val 𝔭 D.s n

/-- `ŝ` is central in `Â`. -/
theorem completionS_central (x : D.Completion 𝔭) :
    D.completionS 𝔭 * x = x * D.completionS 𝔭 :=
  Completion.ext D 𝔭 fun n ↦ by
    rw [D.completion_mul_val, D.completion_mul_val, D.completionS_val]
    exact D.oreS_central 𝔭 n (x.val n)

/-- `ŝ` is regular on `Â`. -/
theorem completion_s_regular (x : D.Completion 𝔭) (hx : D.completionS 𝔭 * x = 0) : x = 0 :=
  Completion.ext D 𝔭 fun n ↦ by
    have h1 := congrArg (fun z : D.Completion 𝔭 ↦ z.val (n + 1)) hx
    rw [D.completion_mul_val, D.completionS_val, D.completion_zero_val] at h1
    have h2 := D.oreTransition_eq_zero_of_s_mul_eq_zero 𝔭 n (x.val (n + 1)) h1
    rwa [x.compat n] at h2

/-- Projection homomorphism `Â →+* Ã_n`. -/
noncomputable def completionProj (n : ℕ) : D.Completion 𝔭 →+* D.OreModPow 𝔭 n where
  toFun x := x.val n
  map_one' := D.completion_one_val 𝔭 n
  map_mul' x y := D.completion_mul_val 𝔭 x y n
  map_zero' := D.completion_zero_val 𝔭 n
  map_add' x y := D.completion_add_val 𝔭 x y n

/-- Surjectivity of `completionProj 0 : Â →+* Ã_0`. -/
theorem completionProj_zero_surj : Function.Surjective (D.completionProj 𝔭 0) := by
  intro y₀
  let seq : ∀ n : ℕ, D.OreModPow 𝔭 n :=
    Nat.rec y₀ (fun n prev ↦ (D.oreTransition_surj 𝔭 n prev).choose)
  have hseq : ∀ n : ℕ, D.oreTransition 𝔭 n (seq (n + 1)) = seq n :=
    fun n ↦ (D.oreTransition_surj 𝔭 n (seq n)).choose_spec
  exact ⟨⟨seq, hseq⟩, rfl⟩

/-- Reduction homomorphism `π̂ : Â →+* Localization.AtPrime 𝔭`. -/
noncomputable def completionToLoc : D.Completion 𝔭 →+* Localization.AtPrime 𝔭 :=
  (D.oreModPowZeroEquivLoc 𝔭).toRingHom.comp (D.completionProj 𝔭 0)

/-- `π̂ ∘ toCompletion = algebraMap C C_𝔭 ∘ π`. -/
theorem completionToLoc_toCompletion (a : A) :
    D.completionToLoc 𝔭 (D.toCompletion 𝔭 a) =
      algebraMap C (Localization.AtPrime 𝔭) (D.π a) := by
  exact D.oreModPowZeroEquivLoc_mk 𝔭 a

/-- `π̂ : Â →+* C_𝔭` is surjective. -/
theorem completionToLoc_surj : Function.Surjective (D.completionToLoc 𝔭) :=
  (D.oreModPowZeroEquivLoc 𝔭).surjective.comp (D.completionProj_zero_surj 𝔭)

/-- Auxiliary: if `x ∈ Â` has `x.val 0 = 0`, then `x.val (n+1) ∈ s · Ã_{n+1}` for all `n`. -/
private theorem exists_oreS_mul_of_val_zero (x : D.Completion 𝔭) (h0 : x.val 0 = 0) (n : ℕ) :
    ∃ z : D.OreModPow 𝔭 (n + 1), x.val (n + 1) = D.oreS 𝔭 (n + 1) * z := by
  induction n with
  | zero =>
    have h1 : D.oreTransition 𝔭 0 (x.val 1) = 0 := (x.compat 0).trans h0
    obtain ⟨z, hz⟩ := (D.oreTransition_eq_zero_iff 𝔭 0 (x.val 1)).mp h1
    exact ⟨z, by simpa using hz⟩
  | succ n ih =>
    obtain ⟨z₀, hz₀⟩ := ih
    obtain ⟨z₁, hz₁⟩ := D.oreTransition_surj 𝔭 (n + 1) z₀
    have hdiff : D.oreTransition 𝔭 (n + 1) (x.val (n + 2) - D.oreS 𝔭 (n + 2) * z₁) = 0 := by
      rw [map_sub, map_mul, D.oreTransition_oreS, x.compat (n + 1), hz₁, hz₀, sub_self]
    obtain ⟨w, hw⟩ := (D.oreTransition_eq_zero_iff 𝔭 (n + 1) _).mp hdiff
    refine ⟨z₁ + (D.oreS 𝔭 (n + 2)) ^ (n + 1) * w, ?_⟩
    rw [mul_add, ← mul_assoc, ← pow_succ', ← hw, add_sub_cancel]

/-- Kernel of `π̂ : Â →+* C_𝔭` is `ŝ · Â`. -/
theorem ker_completionToLoc (x : D.Completion 𝔭) :
    D.completionToLoc 𝔭 x = 0 ↔ ∃ y : D.Completion 𝔭, x = D.completionS 𝔭 * y := by
  constructor
  · intro hx
    have h0 : x.val 0 = 0 :=
      (D.oreModPowZeroEquivLoc 𝔭).injective (by simpa [completionToLoc, completionProj] using hx)
    let z : ∀ n : ℕ, D.OreModPow 𝔭 (n + 1) :=
      fun n ↦ (D.exists_oreS_mul_of_val_zero 𝔭 x h0 n).choose
    have hz : ∀ n : ℕ, x.val (n + 1) = D.oreS 𝔭 (n + 1) * z n :=
      fun n ↦ (D.exists_oreS_mul_of_val_zero 𝔭 x h0 n).choose_spec
    let y : D.Completion 𝔭 :=
      ⟨fun n ↦ D.oreTransition 𝔭 n (z n),
      fun n ↦ by
        have h1 : D.oreS 𝔭 (n + 1) * (D.oreTransition 𝔭 (n + 1) (z (n + 1)) - z n) = 0 := by
          rw [mul_sub, ← hz n, ← D.oreTransition_oreS 𝔭 (n + 1), ← map_mul, ← hz (n + 1),
            x.compat (n + 1), sub_self]
        have h2 := D.oreTransition_eq_zero_of_s_mul_eq_zero 𝔭 n _ h1
        exact sub_eq_zero.mp (by rwa [map_sub] at h2)⟩
    refine ⟨y, Completion.ext D 𝔭 fun n ↦ ?_⟩
    rw [D.completion_mul_val, D.completionS_val]
    change x.val n = D.oreS 𝔭 n * D.oreTransition 𝔭 n (z n)
    rw [← D.oreTransition_oreS, ← map_mul, ← hz n, x.compat n]
  · rintro ⟨y, rfl⟩
    rw [map_mul]
    have hs0 : D.completionToLoc 𝔭 (D.completionS 𝔭) = 0 := by
      rw [completionS, D.completionToLoc_toCompletion, D.map_s, map_zero]
    rw [hs0, zero_mul]

/-- Every commutator in `Â` lies in `ŝ · Â`. -/
theorem completion_commutator_mem_s (x y : D.Completion 𝔭) :
    ∃ z : D.Completion 𝔭, x * y - y * x = D.completionS 𝔭 * z := by
  rw [← D.ker_completionToLoc]; simp [mul_comm]

/-- Convergence of `ŝ`-adic power series `∑_{k=0}^∞ ŝ^k * r k` in `Â`. -/
noncomputable def completionSeries (r : ℕ → D.Completion 𝔭) : D.Completion 𝔭 :=
  ⟨fun n ↦ ∑ k ∈ Finset.range (n + 1), (D.oreS 𝔭 n) ^ k * (r k).val n,
  fun n ↦ by
    rw [map_sum, Finset.sum_range_succ]
    have hlast : D.oreTransition 𝔭 n
        ((D.oreS 𝔭 (n + 1)) ^ (n + 1) * (r (n + 1)).val (n + 1)) = 0 := by
      rw [map_mul, map_pow, D.oreTransition_oreS]
      have hs0 : (D.oreS 𝔭 n) ^ (n + 1) = 0 := by
        rw [oreS, ← map_pow, D.mkModPow_s_pow_eq_zero, map_zero]
      rw [hs0, zero_mul]
    rw [hlast, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_pow, D.oreTransition_oreS, (r k).compat n]⟩

/-! #### Completed module `M̂ = lim_← S_n⁻¹ (M / s^(n+1) M)` -/

section ModCompletion
/-- The `s`-adic completion `M̂ = lim_← S_n⁻¹ (M / s^(n+1) M)` at `𝔭`. -/
structure ModCompletion (M : Type u) [AddCommGroup M] [Module A M] : Type u where
  /-- Component at level `n` in `S_n⁻¹ (M / s^(n+1) M)`. -/
  val : ∀ n : ℕ, D.OreModTrunc 𝔭 M n
  /-- Inverse-system compatibility along `oreModTransition`. -/
  compat : ∀ n : ℕ, D.oreModTransition 𝔭 (M := M) n (val (n + 1)) = val n
variable {M : Type u} [AddCommGroup M] [Module A M]
/-- Extensionality for `ModCompletion`. -/
@[ext]
theorem ModCompletion.ext {m₁ m₂ : D.ModCompletion 𝔭 M} (h : ∀ n, m₁.val n = m₂.val n) :
    m₁ = m₂ := by
  cases m₁; cases m₂; congr; exact funext h

/-- `AddCommGroup` structure on `M̂`. -/
noncomputable instance instAddCommGroupModCompletion : AddCommGroup (D.ModCompletion 𝔭 M) where
  zero := ⟨fun _ ↦ 0, fun n ↦ map_zero (D.oreModTransition 𝔭 (M := M) n)⟩
  add x y := ⟨fun n ↦ x.val n + y.val n, fun n ↦ by rw [map_add, x.compat n, y.compat n]⟩
  neg x := ⟨fun n ↦ -x.val n, fun n ↦ by rw [map_neg, x.compat n]⟩
  sub x y := ⟨fun n ↦ x.val n - y.val n, fun n ↦ by rw [map_sub, x.compat n, y.compat n]⟩
  nsmul k x := ⟨fun n ↦ k • x.val n, fun n ↦ by rw [map_nsmul, x.compat n]⟩
  zsmul k x := ⟨fun n ↦ k • x.val n, fun n ↦ by rw [map_zsmul, x.compat n]⟩
  add_assoc x y z := ModCompletion.ext D 𝔭 fun n ↦ add_assoc (x.val n) (y.val n) (z.val n)
  zero_add x := ModCompletion.ext D 𝔭 fun n ↦ zero_add (x.val n)
  add_zero x := ModCompletion.ext D 𝔭 fun n ↦ add_zero (x.val n)
  nsmul_zero x := ModCompletion.ext D 𝔭 fun n ↦ zero_nsmul (x.val n)
  nsmul_succ k x := ModCompletion.ext D 𝔭 fun n ↦ succ_nsmul (x.val n) k
  zsmul_zero' x := ModCompletion.ext D 𝔭 fun n ↦ zero_zsmul (x.val n)
  zsmul_succ' k x := ModCompletion.ext D 𝔭 fun n ↦ by
    change ((k.succ : ℕ) : ℤ) • x.val n = (k : ℤ) • x.val n + x.val n
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k x := ModCompletion.ext D 𝔭 fun n ↦ by
    change Int.negSucc k • x.val n = -(((k.succ : ℕ) : ℤ) • x.val n)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg x y := ModCompletion.ext D 𝔭 fun n ↦ sub_eq_add_neg (x.val n) (y.val n)
  neg_add_cancel x := ModCompletion.ext D 𝔭 fun n ↦ neg_add_cancel (x.val n)
  add_comm x y := ModCompletion.ext D 𝔭 fun n ↦ add_comm (x.val n) (y.val n)
private theorem modCompletion_zero_val (n : ℕ) : (0 : D.ModCompletion 𝔭 M).val n = 0 := by rfl
private theorem modCompletion_add_val (x y : D.ModCompletion 𝔭 M) (n : ℕ) :
    (x + y).val n = x.val n + y.val n := by rfl
/-- `Â`-module structure on `M̂`. -/
noncomputable instance instModuleModCompletion :
    Module (D.Completion 𝔭) (D.ModCompletion 𝔭 M) where
  smul r m := ⟨fun n ↦ r.val n • m.val n,
    fun n ↦ by rw [D.oreModTransition_smul, r.compat n, m.compat n]⟩
  one_smul m := ModCompletion.ext D 𝔭 fun n ↦ one_smul _ (m.val n)
  mul_smul r₁ r₂ m := ModCompletion.ext D 𝔭 fun n ↦ mul_smul (r₁.val n) (r₂.val n) (m.val n)
  smul_zero r := ModCompletion.ext D 𝔭 fun n ↦ smul_zero (r.val n)
  smul_add r m₁ m₂ := ModCompletion.ext D 𝔭 fun n ↦ smul_add (r.val n) (m₁.val n) (m₂.val n)
  add_smul r₁ r₂ m := ModCompletion.ext D 𝔭 fun n ↦ add_smul (r₁.val n) (r₂.val n) (m.val n)
  zero_smul m := ModCompletion.ext D 𝔭 fun n ↦ zero_smul _ (m.val n)
private theorem modCompletion_smul_val (r : D.Completion 𝔭) (m : D.ModCompletion 𝔭 M) (n : ℕ) :
    (r • m).val n = r.val n • m.val n := by rfl
/-- `ŝ` is regular on `M̂` whenever `s` is regular on `M`. -/
theorem modCompletion_s_regular (hsM : ∀ m : M, D.s • m = 0 → m = 0)
    (m : D.ModCompletion 𝔭 M) (hm : D.completionS 𝔭 • m = 0) : m = 0 :=
  ModCompletion.ext D 𝔭 fun n ↦ by
    have h1 := congrArg (fun z : D.ModCompletion 𝔭 M ↦ z.val (n + 1)) hm
    rw [D.modCompletion_smul_val, D.completionS_val, D.modCompletion_zero_val] at h1
    have h2 := D.oreModTransition_eq_zero_of_s_smul_eq_zero 𝔭 hsM n (m.val (n + 1)) h1
    rwa [m.compat n] at h2
/-- Projection `M̂ →+ LocalizedModule 𝔭.primeCompl (M / s M)`. -/
noncomputable def modCompletionToLoc :
    D.ModCompletion 𝔭 M →+ LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0) :=
  (D.oreModTruncZeroEquivLoc 𝔭 (M := M)).toAddMonoidHom.comp
    { toFun := fun m ↦ m.val 0
      map_zero' := D.modCompletion_zero_val 𝔭 0
      map_add' := fun x y ↦ D.modCompletion_add_val 𝔭 x y 0 }
/-- `modCompletionToLoc` is semilinear over `completionToLoc`. -/
theorem modCompletionToLoc_smul (r : D.Completion 𝔭) (m : D.ModCompletion 𝔭 M) :
    D.modCompletionToLoc 𝔭 (M := M) (r • m) =
      D.completionToLoc 𝔭 r • D.modCompletionToLoc 𝔭 (M := M) m :=
  D.oreModTruncZeroEquivLoc_smul 𝔭 (M := M) (r.val 0) (m.val 0)
/-- `modCompletionToLoc` is surjective. -/
theorem modCompletionToLoc_surj : Function.Surjective (D.modCompletionToLoc 𝔭 (M := M)) := by
  intro z
  let y₀ : D.OreModTrunc 𝔭 M 0 := (D.oreModTruncZeroEquivLoc 𝔭 (M := M)).symm z
  let seq : ∀ n : ℕ, D.OreModTrunc 𝔭 M n :=
    Nat.rec y₀ (fun n prev ↦ (D.oreModTransition_surj 𝔭 (M := M) n prev).choose)
  exact ⟨⟨seq, fun n ↦ (D.oreModTransition_surj 𝔭 (M := M) n (seq n)).choose_spec⟩,
    (D.oreModTruncZeroEquivLoc 𝔭 (M := M)).apply_symm_apply z⟩

/-- Auxiliary: if `m ∈ M̂` has `m.val 0 = 0`, then `m.val (n+1) ∈ s • M̃_{n+1}` for all `n`. -/
private theorem exists_oreS_smul_of_val_zero (m : D.ModCompletion 𝔭 M) (h0 : m.val 0 = 0)
    (n : ℕ) : ∃ z : D.OreModTrunc 𝔭 M (n + 1), m.val (n + 1) = D.oreS 𝔭 (n + 1) • z := by
  induction n with
  | zero =>
    have h1 : D.oreModTransition 𝔭 (M := M) 0 (m.val 1) = 0 := (m.compat 0).trans h0
    obtain ⟨z, hz⟩ := (D.oreModTransition_eq_zero_iff 𝔭 (M := M) 0 (m.val 1)).mp h1
    exact ⟨z, by simpa using hz⟩
  | succ n ih =>
    obtain ⟨z₀, hz₀⟩ := ih
    obtain ⟨z₁, hz₁⟩ := D.oreModTransition_surj 𝔭 (M := M) (n + 1) z₀
    have hdiff : D.oreModTransition 𝔭 (M := M) (n + 1)
        (m.val (n + 2) - D.oreS 𝔭 (n + 2) • z₁) = 0 := by
      rw [map_sub, D.oreModTransition_smul, D.oreTransition_oreS, m.compat (n + 1), hz₁, hz₀,
        sub_self]
    obtain ⟨w, hw⟩ := (D.oreModTransition_eq_zero_iff 𝔭 (M := M) (n + 1) _).mp hdiff
    refine ⟨z₁ + (D.oreS 𝔭 (n + 2)) ^ (n + 1) • w, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', ← hw, add_sub_cancel]

/-- Kernel of `modCompletionToLoc` is `ŝ • M̂`. -/
theorem ker_modCompletionToLoc (hsM : ∀ m : M, D.s • m = 0 → m = 0)
    (m : D.ModCompletion 𝔭 M) :
    D.modCompletionToLoc 𝔭 (M := M) m = 0 ↔
      ∃ m' : D.ModCompletion 𝔭 M, m = D.completionS 𝔭 • m' := by
  constructor
  · intro hm
    have h0 : m.val 0 = 0 :=
      (D.oreModTruncZeroEquivLoc 𝔭 (M := M)).injective (by simpa [modCompletionToLoc] using hm)
    let z : ∀ n : ℕ, D.OreModTrunc 𝔭 M (n + 1) :=
      fun n ↦ (D.exists_oreS_smul_of_val_zero 𝔭 m h0 n).choose
    have hz : ∀ n : ℕ, m.val (n + 1) = D.oreS 𝔭 (n + 1) • z n :=
      fun n ↦ (D.exists_oreS_smul_of_val_zero 𝔭 m h0 n).choose_spec
    let m' : D.ModCompletion 𝔭 M :=
      ⟨fun n ↦ D.oreModTransition 𝔭 (M := M) n (z n),
      fun n ↦ by
        have h1 : D.oreS 𝔭 (n + 1) • (D.oreModTransition 𝔭 (M := M) (n + 1) (z (n + 1)) - z n) =
            0 := by
          rw [smul_sub, ← hz n, ← D.oreTransition_oreS 𝔭 (n + 1), ← D.oreModTransition_smul,
            ← hz (n + 1), m.compat (n + 1), sub_self]
        have h2 := D.oreModTransition_eq_zero_of_s_smul_eq_zero 𝔭 hsM n _ h1
        exact sub_eq_zero.mp (by rwa [map_sub] at h2)⟩
    refine ⟨m', ModCompletion.ext D 𝔭 fun n ↦ ?_⟩
    rw [D.modCompletion_smul_val, D.completionS_val]
    change m.val n = D.oreS 𝔭 n • D.oreModTransition 𝔭 (M := M) n (z n)
    rw [← D.oreTransition_oreS, ← D.oreModTransition_smul, ← hz n, m.compat n]
  · rintro ⟨m', rfl⟩
    rw [D.modCompletionToLoc_smul]
    have hs0 : D.completionToLoc 𝔭 (D.completionS 𝔭) = 0 := by
      rw [completionS, D.completionToLoc_toCompletion, D.map_s, map_zero]
    rw [hs0, zero_smul]

/-- `M̂` is finitely generated over `Â` whenever `N_𝔭` is finitely generated over `C_𝔭`. -/
theorem moduleFinite_modCompletion (hsM : ∀ m : M, D.s • m = 0 → m = 0)
    (hfin : Module.Finite (Localization.AtPrime 𝔭)
      (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0))) :
    Module.Finite (D.Completion 𝔭) (D.ModCompletion 𝔭 M) := by
  classical
  obtain ⟨S, hS⟩ := Module.finite_def.mp hfin
  let e : S → D.ModCompletion 𝔭 M := fun g ↦ (D.modCompletionToLoc_surj 𝔭 (M := M) g.1).choose
  have he : ∀ g : S, D.modCompletionToLoc 𝔭 (M := M) (e g) = g.1 :=
    fun g ↦ (D.modCompletionToLoc_surj 𝔭 (M := M) g.1).choose_spec
  rw [Module.finite_def]
  refine ⟨Finset.univ.image e, eq_top_iff.mpr fun m _ ↦ ?_⟩
  have hstep : ∀ u : D.ModCompletion 𝔭 M,
      ∃ (c : S → D.Completion 𝔭) (u' : D.ModCompletion 𝔭 M),
        u - ∑ g : S, c g • e g = D.completionS 𝔭 • u' := by
    intro u
    have hmem : D.modCompletionToLoc 𝔭 (M := M) u ∈
        Submodule.span (Localization.AtPrime 𝔭) (S : Set _) := by rw [hS]; trivial
    rw [Submodule.mem_span_finset] at hmem
    obtain ⟨f, hf⟩ := hmem
    let c : S → D.Completion 𝔭 := fun g ↦ (D.completionToLoc_surj 𝔭 (f g)).choose
    have hc : ∀ g, D.completionToLoc 𝔭 (c g) = f g :=
      fun g ↦ (D.completionToLoc_surj 𝔭 (f g)).choose_spec
    have hker : D.modCompletionToLoc 𝔭 (M := M) (u - ∑ g : S, c g • e g) = 0 := by
      rw [map_sub, map_sum]; simp_rw [D.modCompletionToLoc_smul, hc, he]
      rw [Finset.sum_coe_sort S (fun g ↦ f g • g), hf.2, sub_self]
    obtain ⟨u', hu'⟩ := (D.ker_modCompletionToLoc 𝔭 hsM _).mp hker
    exact ⟨c, u', hu'⟩
  let recSeq : ℕ → D.ModCompletion 𝔭 M :=
    Nat.rec m (fun _ prev ↦ (hstep prev).choose_spec.choose)
  let coeff : ℕ → S → D.Completion 𝔭 := fun k ↦ (hstep (recSeq k)).choose
  have hrec : ∀ k : ℕ,
      recSeq k - ∑ g : S, coeff k g • e g = D.completionS 𝔭 • recSeq (k + 1) :=
    fun k ↦ (hstep (recSeq k)).choose_spec.choose_spec
  have htelescope : ∀ n : ℕ,
      m - ∑ k ∈ Finset.range n, ∑ g : S, (D.completionS 𝔭 ^ k * coeff k g) • e g =
        D.completionS 𝔭 ^ n • recSeq n := by
    intro n; induction n with
    | zero => simp [recSeq]
    | succ n ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
      calc D.completionS 𝔭 ^ n • recSeq n -
            ∑ g : S, (D.completionS 𝔭 ^ n * coeff n g) • e g
          = D.completionS 𝔭 ^ n • (recSeq n - ∑ g : S, coeff n g • e g) := by
              rw [smul_sub, Finset.smul_sum]; congr 1
              exact Finset.sum_congr rfl fun g _ ↦ mul_smul _ _ _
        _ = D.completionS 𝔭 ^ n • (D.completionS 𝔭 • recSeq (n + 1)) := by rw [hrec n]
        _ = D.completionS 𝔭 ^ (n + 1) • recSeq (n + 1) := by rw [pow_succ, mul_smul]
  have hsum : m = ∑ g : S, D.completionSeries 𝔭 (fun k ↦ coeff k g) • e g := by
    apply ModCompletion.ext D 𝔭; intro n
    let valHom : D.ModCompletion 𝔭 M →+ D.OreModTrunc 𝔭 M n :=
      { toFun := fun z ↦ z.val n
        map_zero' := D.modCompletion_zero_val 𝔭 n
        map_add' := fun x y ↦ D.modCompletion_add_val 𝔭 x y n }
    have ht := congrArg valHom (htelescope (n + 1))
    have hval_pow : ∀ k, (D.completionS 𝔭 ^ k).val n = (D.oreS 𝔭 n) ^ k := by
      intro k; induction k with
      | zero => exact D.completion_one_val 𝔭 n
      | succ k ih => rw [pow_succ, pow_succ, D.completion_mul_val, D.completionS_val, ih]
    have hzero : valHom (D.completionS 𝔭 ^ (n + 1) • recSeq (n + 1)) = 0 := by
      change (D.completionS 𝔭 ^ (n + 1) • recSeq (n + 1)).val n = 0
      rw [D.modCompletion_smul_val, hval_pow]
      have hs0 : (D.oreS 𝔭 n) ^ (n + 1) = 0 := by
        rw [oreS, ← map_pow, D.mkModPow_s_pow_eq_zero, map_zero]
      rw [hs0, zero_smul]
    rw [hzero, map_sub, sub_eq_zero, map_sum] at ht
    change valHom m = valHom (∑ g : S, D.completionSeries 𝔭 (fun k ↦ coeff k g) • e g)
    rw [ht, map_sum]; simp_rw [map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change ∑ k ∈ Finset.range (n + 1), ((D.completionS 𝔭 ^ k * coeff k g) • e g).val n =
      (D.completionSeries 𝔭 (fun k ↦ coeff k g) • e g).val n
    rw [D.modCompletion_smul_val]
    change _ = (∑ k ∈ Finset.range (n + 1), (D.oreS 𝔭 n) ^ k * (coeff k g).val n) • (e g).val n
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [D.modCompletion_smul_val, D.completion_mul_val, hval_pow]
  rw [hsum]
  exact Submodule.sum_mem _ fun g _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem e (Finset.mem_univ g)))
/-- The `Â`-submodule `ŝ • M̂` of `M̂`. -/
noncomputable def completionSSubmodule : Submodule (D.Completion 𝔭) (D.ModCompletion 𝔭 M) where
  carrier := { m | ∃ m', m = D.completionS 𝔭 • m' }
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (smul_add _ _ _).symm⟩
  zero_mem' := ⟨0, (smul_zero _).symm⟩
  smul_mem' := by
    rintro r _ ⟨m, rfl⟩; exact ⟨r • m, by rw [smul_smul, ← D.completionS_central, ← smul_smul]⟩
/-- Membership criterion for `completionSSubmodule`. -/
theorem mem_completionSSubmodule_iff (m : D.ModCompletion 𝔭 M) :
    m ∈ D.completionSSubmodule 𝔭 (M := M) ↔ ∃ m', m = D.completionS 𝔭 • m' := by
  unfold completionSSubmodule; rfl
/-- The quotient `M̂ / ŝ M̂` has the same length over `Â` as `N_𝔭` over `C_𝔭`. -/
theorem length_modCompletion_quot_s (hsM : ∀ m : M, D.s • m = 0 → m = 0) :
    Module.length (D.Completion 𝔭) (D.ModCompletion 𝔭 M ⧸ D.completionSSubmodule 𝔭 (M := M)) =
      Module.length (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0)) := by
  let Nloc := LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0)
  let _ : Module (D.Completion 𝔭) Nloc := Module.compHom Nloc (D.completionToLoc 𝔭)
  let φ : D.ModCompletion 𝔭 M →ₗ[D.Completion 𝔭] Nloc :=
    { toFun := D.modCompletionToLoc 𝔭 (M := M)
      map_add' := map_add _
      map_smul' := fun r m ↦ D.modCompletionToLoc_smul 𝔭 r m }
  have hker : LinearMap.ker φ = D.completionSSubmodule 𝔭 (M := M) := by
    ext m; rw [LinearMap.mem_ker]; exact D.ker_modCompletionToLoc 𝔭 hsM m
  let eQ : (D.ModCompletion 𝔭 M ⧸ LinearMap.ker φ) ≃ₗ[D.Completion 𝔭] Nloc :=
    LinearMap.quotKerEquivOfSurjective φ (D.modCompletionToLoc_surj 𝔭 (M := M))
  rw [← hker, eQ.length_eq]
  have _ : RingHomSurjective (D.completionToLoc 𝔭) := ⟨D.completionToLoc_surj 𝔭⟩
  let idS : Nloc →ₛₗ[D.completionToLoc 𝔭] Nloc :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [Module.length, Module.length, WithBot.unbot_inj]
  exact Order.krullDim_eq_of_orderIso
    (Submodule.orderIsoMapComapOfBijective idS Function.bijective_id)
end ModCompletion
end Completion
end CentralDeformation
end PaperLib.Gabber
