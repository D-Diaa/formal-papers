/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.LieCharPoly.HighestWeightCharacters
public import PaperLib.Combinatorics.SignedPermutation.Basic
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.Basis
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.Killing
public import TauCeti.Algebra.Lie.HighestWeight.Basis
public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-!
# Type-$B_{m+1}$ Weyl Group, Hyperoctahedral Action, Weyl Vector, and Weyl Denominator

Establishes the group-theoretic and root-system foundations for split type-$B_{m+1}$ root systems
and odd orthogonal Lie algebras over a field `K` of characteristic zero:

1. **Hyperoctahedral action and sign homomorphism**: faithful linear representation
   `signedPermLinEquivHom` of `SignedPerm r` on `Fin r → R` over any commutative ring `R` with
   `2 ≠ 0`, together with the sign homomorphism `signedPermSignHom : SignedPerm r →* ℤˣ`.
2. **Abstract type-$B_{m+1}$ Weyl group isomorphism**: for any crystallographic reduced root pairing
   whose simple reflections act by adjacent swaps and the last-coordinate sign flip,
   `weylGroupMulEquivSignedPerm` upgrades the correspondence to a group isomorphism
   `P.weylGroup ≃* SignedPerm (m + 1)` intertwining the Weyl sign `TauCeti.weylSign` with
   `signedPermSign`.
3. **Split type-$B_{m+1}$ root system and Weyl denominator identity**: explicit evaluation of simple
   roots (`typeB_baseSupp_eq`), the Weyl vector `ρ` (`typeB_weylVector_eq`), the Weyl group
   isomorphism (`typeBWeylGroupMulEquivSignedPerm`), and the Weyl denominator identity
   `weylDenominator = weylNumerator 0`.
-/

public section

namespace PaperLib.RootSystem.TypeB

open scoped Matrix

/-! ### 1. Signed Permutations and Linear Action on Coordinate Space -/

section SignedPermAction

/-- The linear automorphism of `Fin r → R` induced by a signed permutation `a : SignedPerm r`,
sending basis vector `eₖ` to `(±1) e_{a.perm k}` so that `a ↦ signedPermLinEquiv R a` is a left
group action / monoid homomorphism. -/
@[expose] noncomputable def signedPermLinEquiv (R : Type*) [CommRing R] {r : ℕ}
    (a : SignedPerm r) : (Fin r → R) ≃ₗ[R] (Fin r → R) where
  toFun μ k := (if a.sign (a.perm⁻¹ k) then (-1 : R) else 1) * μ (a.perm⁻¹ k)
  invFun μ k := (if a.sign k then (-1 : R) else 1) * μ (a.perm k)
  left_inv μ := by
    funext k
    dsimp only
    change (if a.sign k then (-1 : R) else 1) *
      ((if a.sign (a.perm.symm (a.perm k)) then (-1 : R) else 1) * μ (a.perm.symm (a.perm k))) = μ k
    rw [Equiv.symm_apply_apply]
    cases a.sign k <;> simp
  right_inv μ := by
    funext k
    dsimp only
    change (if a.sign (a.perm.symm k) then (-1 : R) else 1) *
      ((if a.sign (a.perm.symm k) then (-1 : R) else 1) * μ (a.perm (a.perm.symm k))) = μ k
    rw [Equiv.apply_symm_apply]
    cases a.sign (a.perm.symm k) <;> simp
  map_add' μ ν := by funext k; simp [mul_add]
  map_smul' c μ := by funext k; simp [mul_left_comm]

@[simp]
lemma signedPermLinEquiv_apply (R : Type*) [CommRing R] {r : ℕ} (a : SignedPerm r)
    (μ : Fin r → R) (k : Fin r) :
    signedPermLinEquiv R a μ k = (if a.sign (a.perm⁻¹ k) then (-1 : R) else 1) * μ (a.perm⁻¹ k) :=
  rfl

@[simp]
lemma signedPermLinEquiv_symm_apply (R : Type*) [CommRing R] {r : ℕ} (a : SignedPerm r)
    (μ : Fin r → R) (k : Fin r) :
    (signedPermLinEquiv R a).symm μ k = (if a.sign k then (-1 : R) else 1) * μ (a.perm k) := rfl

lemma signedPermLinEquiv_one (R : Type*) [CommRing R] (r : ℕ) :
    signedPermLinEquiv R (1 : SignedPerm r) = LinearEquiv.refl R (Fin r → R) := by
  ext μ k; simp

lemma signedPermLinEquiv_mul (R : Type*) [CommRing R] {r : ℕ} (a b : SignedPerm r) :
    signedPermLinEquiv R (a * b) = signedPermLinEquiv R a * signedPermLinEquiv R b := by
  ext μ k
  change signedPermLinEquiv R (a * b) μ k = signedPermLinEquiv R a (signedPermLinEquiv R b μ) k
  simp only [signedPermLinEquiv_apply, SignedPerm.mul_perm, SignedPerm.mul_sign]
  change (if xor (a.sign (b.perm ((b.perm⁻¹ * a.perm⁻¹) k))) (b.sign ((b.perm⁻¹ * a.perm⁻¹) k))
      then (-1 : R) else 1) * μ ((b.perm⁻¹ * a.perm⁻¹) k) =
    (if a.sign (a.perm.symm k) then (-1 : R) else 1) *
      ((if b.sign (b.perm.symm (a.perm.symm k)) then (-1 : R) else 1) *
        μ (b.perm.symm (a.perm.symm k)))
  have hp : (b.perm⁻¹ * a.perm⁻¹) k = b.perm.symm (a.perm.symm k) := rfl
  have hba : b.perm (b.perm.symm (a.perm.symm k)) = a.perm.symm k :=
    b.perm.apply_symm_apply (a.perm.symm k)
  rw [hp, hba]
  cases a.sign (a.perm.symm k) <;> cases b.sign (b.perm.symm (a.perm.symm k)) <;> simp

/-- Group homomorphism embedding `SignedPerm r` into `GL(Fin r → R)` via `signedPermLinEquiv`. -/
@[expose] noncomputable def signedPermLinEquivHom (R : Type*) [CommRing R] (r : ℕ) :
    SignedPerm r →* ((Fin r → R) ≃ₗ[R] (Fin r → R)) where
  toFun := signedPermLinEquiv R
  map_one' := signedPermLinEquiv_one R r
  map_mul' := signedPermLinEquiv_mul R

@[simp]
lemma signedPermLinEquivHom_apply (R : Type*) [CommRing R] {r : ℕ} (a : SignedPerm r) :
    signedPermLinEquivHom R r a = signedPermLinEquiv R a := rfl

/-- Over any commutative ring `R` with `2 ≠ 0`, `signedPermLinEquivHom R r` is injective. -/
theorem signedPermLinEquivHom_injective (R : Type*) [CommRing R] [NeZero (2 : R)] (r : ℕ) :
    Function.Injective (signedPermLinEquivHom R r) := by
  intro a b h
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h1ne : (1 : R) ≠ -1 := fun heq ↦ h2 (by linear_combination heq)
  have h10 : (1 : R) ≠ 0 := fun heq ↦ h2 (by rw [← one_add_one_eq_two, heq, add_zero])
  have hperm : a.perm = b.perm := by
    refine Equiv.ext fun k ↦ ?_
    have hk := congrFun (congrArg (fun f : (Fin r → R) ≃ₗ[R] (Fin r → R) ↦
      f (Pi.single k (1 : R))) h) (a.perm k)
    simp only [signedPermLinEquivHom_apply, signedPermLinEquiv_apply] at hk
    change (if a.sign (a.perm.symm (a.perm k)) then (-1 : R) else 1) *
        (Pi.single k (1 : R) : Fin r → R) (a.perm.symm (a.perm k)) =
      (if b.sign (b.perm.symm (a.perm k)) then (-1 : R) else 1) *
        (Pi.single k (1 : R) : Fin r → R) (b.perm.symm (a.perm k)) at hk
    rw [a.perm.symm_apply_apply, Pi.single_eq_same, mul_one] at hk
    by_contra hne
    have hne' : b.perm.symm (a.perm k) ≠ k := fun heq ↦
      hne (by have h' := congrArg b.perm heq; simpa using h')
    rw [Pi.single_eq_of_ne hne', mul_zero] at hk
    cases ha : a.sign k <;> simp [ha, h10, neg_ne_zero.mpr h10] at hk
  have hsign : a.sign = b.sign := by
    funext k
    have hk := congrFun (congrArg (fun f : (Fin r → R) ≃ₗ[R] (Fin r → R) ↦
      f (Pi.single k (1 : R))) h) (a.perm k)
    simp only [signedPermLinEquivHom_apply, signedPermLinEquiv_apply, hperm] at hk
    change (if a.sign (b.perm.symm (b.perm k)) then (-1 : R) else 1) *
        (Pi.single k (1 : R) : Fin r → R) (b.perm.symm (b.perm k)) =
      (if b.sign (b.perm.symm (b.perm k)) then (-1 : R) else 1) *
        (Pi.single k (1 : R) : Fin r → R) (b.perm.symm (b.perm k)) at hk
    rw [b.perm.symm_apply_apply, Pi.single_eq_same, mul_one, mul_one] at hk
    cases ha : a.sign k <;> cases hb : b.sign k
    · rfl
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hk
      exact False.elim (h1ne hk)
    · simp only [ha, hb, ↓reduceIte] at hk
      exact False.elim (h1ne hk.symm)
    · rfl
  exact SignedPerm.ext hperm hsign

/-- Sign character of `SignedPerm r` in `ℤˣ`: product of `Equiv.Perm.sign a.perm` and the
coordinate sign flips. -/
@[expose] def signedPermSign {r : ℕ} (a : SignedPerm r) : ℤˣ :=
  Equiv.Perm.sign a.perm * ∏ k : Fin r, if a.sign k then (-1 : ℤˣ) else 1

@[simp]
lemma signedPermSign_one (r : ℕ) : signedPermSign (1 : SignedPerm r) = 1 := by
  simp [signedPermSign]

lemma signedPermSign_mul {r : ℕ} (a b : SignedPerm r) :
    signedPermSign (a * b) = signedPermSign a * signedPermSign b := by
  simp only [signedPermSign, SignedPerm.mul_perm, SignedPerm.mul_sign, map_mul]
  have hprod : (∏ k : Fin r, if xor (a.sign (b.perm k)) (b.sign k) then (-1 : ℤˣ) else 1) =
      (∏ k : Fin r, if a.sign (b.perm k) then (-1 : ℤˣ) else 1) *
        (∏ k : Fin r, if b.sign k then (-1 : ℤˣ) else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases a.sign (b.perm k) <;> cases b.sign k <;> decide
  have hperm : (∏ k : Fin r, if a.sign (b.perm k) then (-1 : ℤˣ) else 1) =
      ∏ k : Fin r, if a.sign k then (-1 : ℤˣ) else 1 :=
    Equiv.prod_comp b.perm (fun k ↦ if a.sign k then (-1 : ℤˣ) else 1)
  rw [hprod, hperm]
  ac_rfl

/-- Multiplicative sign homomorphism `SignedPerm r →* ℤˣ`. -/
@[expose] def signedPermSignHom (r : ℕ) : SignedPerm r →* ℤˣ where
  toFun := signedPermSign
  map_one' := signedPermSign_one r
  map_mul' := signedPermSign_mul

@[simp]
lemma signedPermSignHom_apply {r : ℕ} (a : SignedPerm r) :
    signedPermSignHom r a = signedPermSign a := rfl

/-- Adjacent transposition `(j, j+1)` as an element of `SignedPerm (m + 1)`. -/
@[expose] def adjSwapSignedPerm {m : ℕ} (j : Fin m) : SignedPerm (m + 1) :=
  ⟨Equiv.swap j.castSucc j.succ, fun _ ↦ false⟩

/-- Sign flip on the last coordinate `Fin.last m` as an element of `SignedPerm (m + 1)`. -/
@[expose] def lastFlipSignedPerm (m : ℕ) : SignedPerm (m + 1) :=
  ⟨1, fun k ↦ decide (k = Fin.last m)⟩

@[simp]
lemma adjSwapSignedPerm_inv {m : ℕ} (j : Fin m) :
    (adjSwapSignedPerm j)⁻¹ = adjSwapSignedPerm j := by
  ext k
  · simp [adjSwapSignedPerm, Equiv.swap_inv]
  · simp [adjSwapSignedPerm]

@[simp]
lemma lastFlipSignedPerm_inv (m : ℕ) :
    (lastFlipSignedPerm m)⁻¹ = lastFlipSignedPerm m := by
  ext k
  · simp [lastFlipSignedPerm]
  · simp [lastFlipSignedPerm]

@[simp]
lemma signedPermSign_adjSwap {m : ℕ} (j : Fin m) :
    signedPermSign (adjSwapSignedPerm j) = -1 := by
  simp [signedPermSign, adjSwapSignedPerm, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]

@[simp]
lemma signedPermSign_lastFlip (m : ℕ) :
    signedPermSign (lastFlipSignedPerm m) = -1 := by
  simp only [signedPermSign, lastFlipSignedPerm, map_one, one_mul]
  rw [Finset.prod_eq_single (Fin.last m)]
  · simp
  · intro k _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma signedPermLinEquiv_adjSwap (R : Type*) [CommRing R] {m : ℕ} (j : Fin m)
    (μ : Fin (m + 1) → R) (k : Fin (m + 1)) :
    signedPermLinEquiv R (adjSwapSignedPerm j) μ k = μ (Equiv.swap j.castSucc j.succ k) := by
  simp [signedPermLinEquiv_apply, adjSwapSignedPerm, Equiv.swap_inv]

lemma signedPermLinEquiv_lastFlip (R : Type*) [CommRing R] (m : ℕ)
    (μ : Fin (m + 1) → R) (k : Fin (m + 1)) :
    signedPermLinEquiv R (lastFlipSignedPerm m) μ k =
      (if k = Fin.last m then (-1 : R) else 1) * μ k := by
  simp [signedPermLinEquiv_apply, lastFlipSignedPerm]

end SignedPermAction

/-! ### 2. Abstract Type-$B_{m+1}$ Weyl Group Identification -/

section AbstractSignedPermWeyl

variable {ι R M N : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)
  {m : ℕ} (e : (Fin (m + 1) → R) ≃ₗ[R] M)

/-- Action of an abstract Weyl group element conjugated along `e` to `Fin (m + 1) → R`. -/
@[expose] noncomputable def weylToLinEquiv :
    P.weylGroup →* ((Fin (m + 1) → R) ≃ₗ[R] (Fin (m + 1) → R)) where
  toFun w := e.trans ((RootPairing.Equiv.weightHom P w.1).trans e.symm)
  map_one' := LinearEquiv.ext fun μ ↦ by
    change e.symm ((RootPairing.Equiv.weightHom P (1 : P.Equiv P)) (e μ)) = μ
    rw [map_one]
    exact e.symm_apply_apply μ
  map_mul' w₁ w₂ := LinearEquiv.ext fun μ ↦ by
    change e.symm ((RootPairing.Equiv.weightHom P (w₁.1 * w₂.1)) (e μ)) =
      e.symm ((RootPairing.Equiv.weightHom P w₁.1)
        (e (e.symm ((RootPairing.Equiv.weightHom P w₂.1) (e μ)))))
    rw [map_mul, mul_apply_eq_comp, e.apply_symm_apply]

/-- `weylToLinEquiv P e` is injective whenever the weight action of `P.Equiv P` is faithful. -/
theorem weylToLinEquiv_injective : Function.Injective (weylToLinEquiv P e) := by
  intro w₁ w₂ h
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  refine LinearEquiv.ext fun x ↦ ?_
  have hx := congrArg (fun f : (Fin (m + 1) → R) ≃ₗ[R] (Fin (m + 1) → R) ↦
    e (f (e.symm x))) h
  simpa only [weylToLinEquiv, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] using hx

lemma weylToLinEquiv_apply_smul (w : P.weylGroup) (μ : Fin (m + 1) → R) :
    w • e μ = e (weylToLinEquiv P e w μ) := by
  simp only [weylToLinEquiv, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, RootPairing.Equiv.weightHom_apply]
  rfl

section WithBase

variable (b : P.Base) (baseEquiv : Fin (m + 1) ≃ b.support)
  (hsimple : ∀ (i : Fin (m + 1)) (μ : Fin (m + 1) → R),
    RootPairing.weylGroup.ofIdx P (baseEquiv i : ι) • e μ =
      e (Fin.lastCases
        (signedPermLinEquiv R (lastFlipSignedPerm m) μ)
        (fun j ↦ signedPermLinEquiv R (adjSwapSignedPerm j) μ) i))

include b baseEquiv hsimple

private lemma weylToLinEquiv_simple (i : Fin (m + 1)) :
    weylToLinEquiv P e (RootPairing.weylGroup.ofIdx P (baseEquiv i : ι)) =
      Fin.lastCases
        (signedPermLinEquiv R (lastFlipSignedPerm m))
        (fun j ↦ signedPermLinEquiv R (adjSwapSignedPerm j)) i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · refine LinearEquiv.ext fun μ ↦ ?_
    have h := hsimple (Fin.last m) μ
    rw [weylToLinEquiv_apply_smul, Fin.lastCases_last] at h
    rw [Fin.lastCases_last]
    exact e.injective h
  · refine LinearEquiv.ext fun μ ↦ ?_
    have h := hsimple j.castSucc μ
    rw [weylToLinEquiv_apply_smul, Fin.lastCases_castSucc] at h
    rw [Fin.lastCases_castSucc]
    exact e.injective h

private lemma exists_weyl_of_adjSwap (j : Fin m) :
    ∃ w : P.weylGroup,
      weylToLinEquiv P e w = signedPermLinEquiv R (adjSwapSignedPerm j) := by
  refine ⟨RootPairing.weylGroup.ofIdx P (baseEquiv j.castSucc : ι), ?_⟩
  simpa using weylToLinEquiv_simple P e b baseEquiv hsimple j.castSucc

private lemma exists_weyl_of_perm (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ w : P.weylGroup,
      weylToLinEquiv P e w = signedPermLinEquiv R ⟨σ, fun _ ↦ false⟩ := by
  let H : Subgroup (Equiv.Perm (Fin (m + 1))) :=
    { carrier := {τ | ∃ w, weylToLinEquiv P e w = signedPermLinEquiv R ⟨τ, fun _ ↦ false⟩}
      one_mem' := ⟨1, by
        rw [map_one]
        change LinearEquiv.refl R (Fin (m + 1) → R) = _
        rw [← signedPermLinEquiv_one R (m + 1)]
        rfl⟩
      mul_mem' := by
        rintro τ₁ τ₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
        refine ⟨w₁ * w₂, ?_⟩
        rw [map_mul, hw₁, hw₂, ← signedPermLinEquiv_mul]
        congr 1
      inv_mem' := by
        rintro τ ⟨w, hw⟩
        refine ⟨w⁻¹, ?_⟩
        rw [map_inv, hw]
        ext μ k
        change (signedPermLinEquiv R ⟨τ, fun _ ↦ false⟩).symm μ k = _
        simp [signedPermLinEquiv_symm_apply, signedPermLinEquiv_apply] }
  have hadj : ∀ j : Fin m, Equiv.swap j.castSucc j.succ ∈ H :=
    exists_weyl_of_adjSwap P e b baseEquiv hsimple
  have hswap_le : ∀ (a b' : Fin (m + 1)), a.1 ≤ b'.1 → Equiv.swap a b' ∈ H := by
    intro a b' hab
    induction hdiff : b'.1 - a.1 generalizing a b' with
    | zero =>
      have heq : a = b' := Fin.ext (by omega)
      subst heq
      rw [Equiv.swap_self]
      exact H.one_mem
    | succ d ih =>
      by_cases hd : d = 0
      · subst hd
        let j : Fin m := ⟨a.1, by omega⟩
        have hja : j.castSucc = a := Fin.ext rfl
        have hjb : j.succ = b' := Fin.ext (by simp [j]; omega)
        rw [← hja, ← hjb]
        exact hadj j
      · let c : Fin (m + 1) := ⟨a.1 + 1, by omega⟩
        let j : Fin m := ⟨a.1, by omega⟩
        have hja : j.castSucc = a := Fin.ext rfl
        have hjc : j.succ = c := Fin.ext rfl
        have hac : Equiv.swap a c ∈ H := by rw [← hja, ← hjc]; exact hadj j
        have hcb : Equiv.swap c b' ∈ H := ih c b' (by simp [c]; omega) (by simp [c]; omega)
        have hconj : Equiv.swap a b' = Equiv.swap a c * Equiv.swap c b' * Equiv.swap a c := by
          ext x
          have hne_ac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; simp [c] at this
          have hne_cb : c ≠ b' := fun h ↦ by have := congrArg Fin.val h; simp [c] at this; omega
          have hne_ab : a ≠ b' := fun h ↦ by have := congrArg Fin.val h; omega
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases hxa : x = a
          · subst hxa; simp [Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_cb.symm]
          · by_cases hxb : x = b'
            · subst hxb; simp [Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_cb.symm]
            · by_cases hxc : x = c
              · subst hxc
                simp [Equiv.swap_apply_of_ne_of_ne hne_ac.symm hne_cb,
                  Equiv.swap_apply_of_ne_of_ne hne_ac hne_ab]
              · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                  Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxc hxb]
        rw [hconj]
        exact H.mul_mem (H.mul_mem hac hcb) hac
  have hswap : ∀ a b' : Fin (m + 1), Equiv.swap a b' ∈ H := fun a b' ↦ by
    rcases le_total a.1 b'.1 with h | h
    · exact hswap_le a b' h
    · rw [Equiv.swap_comm]; exact hswap_le b' a h
  exact Equiv.Perm.swap_induction_on σ H.one_mem (fun f x y _ hf ↦ H.mul_mem (hswap x y) hf)

private lemma exists_weyl_of_signedPerm (a : SignedPerm (m + 1)) :
    ∃ w : P.weylGroup, weylToLinEquiv P e w = signedPermLinEquiv R a := by
  have hflip_last : ∃ w, weylToLinEquiv P e w =
      signedPermLinEquiv R (lastFlipSignedPerm m) :=
    ⟨RootPairing.weylGroup.ofIdx P (baseEquiv (Fin.last m) : ι), by
      simpa using weylToLinEquiv_simple P e b baseEquiv hsimple (Fin.last m)⟩
  have hflip_one : ∀ a0 : Fin (m + 1), ∃ w, weylToLinEquiv P e w =
      signedPermLinEquiv R ⟨1, fun k ↦ decide (k = a0)⟩ := by
    intro a0
    obtain ⟨wl, hwl⟩ := hflip_last
    obtain ⟨ws, hws⟩ := exists_weyl_of_perm P e b baseEquiv hsimple (Equiv.swap a0 (Fin.last m))
    refine ⟨ws * wl * ws, ?_⟩
    rw [map_mul, map_mul, hws, hwl, ← signedPermLinEquiv_mul, ← signedPermLinEquiv_mul]
    congr 1
    refine SignedPerm.ext ?_ (funext fun k ↦ ?_)
    · ext k
      simp [lastFlipSignedPerm]
    · simp only [SignedPerm.mul_sign, lastFlipSignedPerm]
      by_cases hk : k = a0
      · subst hk; simp
      · by_cases hl : k = Fin.last m
        · subst hl; simp [hk, Ne.symm hk]
        · simp [hk, hl, Equiv.swap_apply_of_ne_of_ne hk hl]
  have hflip_finset : ∀ S : Finset (Fin (m + 1)), ∃ w, weylToLinEquiv P e w =
      signedPermLinEquiv R ⟨1, fun k ↦ decide (k ∈ S)⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_⟩
      rw [map_one]
      change LinearEquiv.refl R (Fin (m + 1) → R) = _
      rw [← signedPermLinEquiv_one R (m + 1)]
      congr 1
    | @insert a0 S ha0 ih =>
      obtain ⟨w1, hw1⟩ := hflip_one a0
      obtain ⟨wS, hwS⟩ := ih
      refine ⟨w1 * wS, ?_⟩
      rw [map_mul, hw1, hwS, ← signedPermLinEquiv_mul]
      congr 1
      refine SignedPerm.ext (mul_one _) (funext fun k ↦ ?_)
      simp only [SignedPerm.mul_sign, Equiv.Perm.coe_one, id_eq, Finset.mem_insert]
      by_cases hk : k = a0
      · subst hk; simp [ha0]
      · simp [hk]
  obtain ⟨wσ, hwσ⟩ := exists_weyl_of_perm P e b baseEquiv hsimple a.perm
  obtain ⟨wε, hwε⟩ := hflip_finset (Finset.univ.filter fun k ↦ a.sign (a.perm⁻¹ k) = true)
  refine ⟨wε * wσ, ?_⟩
  rw [map_mul, hwε, hwσ, ← signedPermLinEquiv_mul]
  congr 1
  refine SignedPerm.ext (one_mul _) (funext fun k ↦ ?_)
  simp [SignedPerm.mul_sign]

section WithCryst

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

private lemma weylToLinEquiv_mem_signedPerm_and_sign (w : P.weylGroup) :
    ∃ a : SignedPerm (m + 1),
      weylToLinEquiv P e w = signedPermLinEquiv R a ∧
        TauCeti.weylSign P b w = signedPermSign a := by
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · rw [TauCeti.wordProd_nil, map_one]
      change LinearEquiv.refl R (Fin (m + 1) → R) = _
      exact (signedPermLinEquiv_one R (m + 1)).symm
    · rw [TauCeti.wordProd_nil, map_one, signedPermSign_one]
  | cons α l ih =>
    obtain ⟨a, hlin, hsgn⟩ := ih
    let i : Fin (m + 1) := baseEquiv.symm α
    have hα : (α : ι) = (baseEquiv i : ι) := by simp [i]
    have hsimple' := weylToLinEquiv_simple P e b baseEquiv hsimple i
    rw [← hα] at hsimple'
    have hsgn_α : TauCeti.weylSign P b (RootPairing.weylGroup.ofIdx P (α : ι)) = -1 :=
      TauCeti.weylSign_ofIdx P b (α : ι)
    rw [TauCeti.wordProd_cons, map_mul, map_mul, hlin, hsimple', hsgn_α, hsgn]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine ⟨lastFlipSignedPerm m * a, ?_, ?_⟩
      · rw [Fin.lastCases_last, signedPermLinEquiv_mul]
      · rw [signedPermSign_mul, signedPermSign_lastFlip]
    · refine ⟨adjSwapSignedPerm j * a, ?_, ?_⟩
      · rw [Fin.lastCases_castSucc, signedPermLinEquiv_mul]
      · rw [signedPermSign_mul, signedPermSign_adjSwap]

/-- **Type-$B_{m+1}$ Weyl group isomorphism**: canonical multiplicative isomorphism
`P.weylGroup ≃* SignedPerm (m + 1)` identifying an abstract crystallographic reduced type-$B_{m+1}$
Weyl group with the signed-permutation hyperoctahedral group. -/
noncomputable def weylGroupMulEquivSignedPerm :
    P.weylGroup ≃* SignedPerm (m + 1) := by
  let toFun : P.weylGroup → SignedPerm (m + 1) :=
    fun w ↦ (weylToLinEquiv_mem_signedPerm_and_sign P e b baseEquiv hsimple w).choose
  have htoFun : ∀ w, weylToLinEquiv P e w = signedPermLinEquiv R (toFun w) :=
    fun w ↦ (weylToLinEquiv_mem_signedPerm_and_sign P e b baseEquiv hsimple w).choose_spec.1
  have hbij : Function.Bijective toFun := by
    refine ⟨fun w₁ w₂ h ↦ ?_, fun a ↦ ?_⟩
    · exact weylToLinEquiv_injective P e
        ((htoFun w₁).trans ((congrArg (signedPermLinEquiv R) h).trans (htoFun w₂).symm))
    · obtain ⟨w, hw⟩ := exists_weyl_of_signedPerm P e b baseEquiv hsimple a
      exact ⟨w, signedPermLinEquivHom_injective R (m + 1) ((htoFun w).symm.trans hw)⟩
  let eqv : P.weylGroup ≃ SignedPerm (m + 1) := Equiv.ofBijective toFun hbij
  refine { eqv with
    map_mul' := fun w₁ w₂ ↦ ?_ }
  apply signedPermLinEquivHom_injective R (m + 1)
  change signedPermLinEquiv R (eqv (w₁ * w₂)) =
    signedPermLinEquiv R (eqv w₁ * eqv w₂)
  have heqv : ∀ w, eqv w = toFun w := fun _ ↦ rfl
  rw [heqv (w₁ * w₂), heqv w₁, heqv w₂, ← htoFun (w₁ * w₂), map_mul, htoFun w₁, htoFun w₂,
    ← signedPermLinEquiv_mul]

lemma signedPermLinEquiv_weylGroupMulEquivSignedPerm (w : P.weylGroup) :
    signedPermLinEquiv R (weylGroupMulEquivSignedPerm P e b baseEquiv hsimple w) =
      weylToLinEquiv P e w := by
  change signedPermLinEquiv R
    (weylToLinEquiv_mem_signedPerm_and_sign P e b baseEquiv hsimple w).choose = _
  exact (weylToLinEquiv_mem_signedPerm_and_sign P e b baseEquiv hsimple w).choose_spec.1.symm

lemma weylGroupMulEquivSignedPerm_smul (w : P.weylGroup) (μ : Fin (m + 1) → R) :
    w • e μ =
      e (signedPermLinEquiv R (weylGroupMulEquivSignedPerm P e b baseEquiv hsimple w) μ) := by
  rw [weylToLinEquiv_apply_smul, signedPermLinEquiv_weylGroupMulEquivSignedPerm]

lemma weylSign_eq_signedPermSign (w : P.weylGroup) :
    TauCeti.weylSign P b w =
      signedPermSign (weylGroupMulEquivSignedPerm P e b baseEquiv hsimple w) := by
  change _ = signedPermSign
    (weylToLinEquiv_mem_signedPerm_and_sign P e b baseEquiv hsimple w).choose
  exact (weylToLinEquiv_mem_signedPerm_and_sign P e b baseEquiv hsimple w).choose_spec.2

end WithCryst

end WithBase

end AbstractSignedPermWeyl

/-! ### 3. Concrete Split Type-$B_{m+1}$ Root System, Weyl Vector, and Weyl Denominator -/

section ConcreteTypeB

variable {K : Type*} [Field K] [CharZero K]

lemma typeBWeightEquiv_apply_h' (m : ℕ) (μ : Fin (m + 1) → K) (i : Fin (m + 1)) :
    TauCeti.typeBWeightEquiv μ ((TauCeti.typeBLieBasis (K := K) m).h' i) =
      Fin.lastCases (2 * μ (Fin.last m)) (fun j ↦ μ j.castSucc - μ j.succ) i := by
  rw [TauCeti.typeBWeightEquiv_apply]
  have hval : (((TauCeti.typeBLieBasis (K := K) m).h' i :
      TauCeti.typeBDiagonalCartan K (Fin (m + 1))) :
      LieAlgebra.Orthogonal.typeB (Fin (m + 1)) K) =
      TauCeti.typeBSimpleCorootGenerator (K := K) i :=
    TauCeti.typeBLieBasis_h (K := K) m i
  simp_rw [hval]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [TauCeti.typeBSimpleCorootGenerator_eq_diagonal, Pi.single_apply, mul_add,
      Finset.sum_add_distrib, two_mul]
  · simp [TauCeti.typeBSimpleCorootGenerator_eq_diagonal, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib]

/-- Explicit Bourbaki coordinates for the simple roots of the split type-$B_{m+1}$ Lie algebra:
$\alpha_j = e_j - e_{j+1}$ for $j < m$ and $\alpha_m = e_m$. -/
theorem typeB_baseSupp_eq (m : ℕ) (i : Fin (m + 1)) :
    (TauCeti.typeBLieBasis (K := K) m).baseSupp i =
      Fin.lastCases (TauCeti.typeBWeightEquiv (Pi.single (Fin.last m) (1 : K)))
        (fun j ↦ TauCeti.typeBWeightEquiv
          (Pi.single j.castSucc (1 : K) - Pi.single j.succ (1 : K))) i := by
  apply (TauCeti.typeBLieBasis (K := K) m).cartanBasis.ext
  intro k
  rw [LieAlgebra.Basis.cartanBasis_apply, LieAlgebra.Basis.baseSupp_apply_h',
    TauCeti.typeBLieBasis_A]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.lastCases_last, typeBWeightEquiv_apply_h']
    refine Fin.lastCases ?_ (fun l ↦ ?_) k
    · simp [CartanMatrix.B]
    · simp only [Fin.lastCases_castSucc, Pi.single_apply, CartanMatrix.B, Matrix.of_apply]
      have hne0 : Fin.last m ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
      have hnotlt : ¬ (Fin.last m).1 + 1 = l.castSucc.1 := by simp; omega
      simp only [hne0, ↓reduceIte, hnotlt]
      by_cases hlm : l.succ = Fin.last m
      · have hl1 : l.1 + 1 = m := by simpa [Fin.ext_iff] using hlm
        simp [hlm, hl1]
      · have hl1 : l.1 + 1 ≠ m := fun h ↦ hlm (Fin.ext h)
        simp [hlm, hl1]
  · simp only [Fin.lastCases_castSucc, typeBWeightEquiv_apply_h']
    refine Fin.lastCases ?_ (fun l ↦ ?_) k
    · simp only [Fin.lastCases_last, Pi.sub_apply, Pi.single_apply, CartanMatrix.B,
        Matrix.of_apply]
      have hne0 : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      have hnotgt : ¬ (Fin.last m).1 + 1 = j.castSucc.1 := by simp; omega
      simp only [hne0, ↓reduceIte, hnotgt]
      by_cases hjm : j.succ = Fin.last m
      · have hj1 : j.1 + 1 = m := by simpa [Fin.ext_iff] using hjm
        simp [hjm, hj1, hne0.symm]
      · have hj1 : j.1 + 1 ≠ m := fun h ↦ hjm (Fin.ext h)
        have hne1 : Fin.last m ≠ j.succ := fun h ↦ hjm h.symm
        simp [hne1, hj1, hne0.symm]
    · simp only [Fin.lastCases_castSucc, Pi.sub_apply, Pi.single_apply, CartanMatrix.B,
        Matrix.of_apply]
      by_cases hlj : l = j
      · subst hlj
        simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']; norm_num
      · have hne0 : j.castSucc ≠ l.castSucc := fun h ↦ hlj (Fin.castSucc_injective _ h).symm
        by_cases h1 : j.1 + 1 = l.1
        · have hls : l.castSucc = j.succ := Fin.ext h1.symm
          have hne2 : l.succ ≠ j.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne3 : l.succ ≠ j.succ := fun h ↦ hlj (Fin.succ_injective _ h)
          have hnm : l.1 ≠ m := by omega
          simp [hls, hne2, hne3, h1, hnm, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
        · by_cases h2 : l.1 + 1 = j.1
          · have hjs : l.succ = j.castSucc := Fin.ext h2
            have hne2 : l.castSucc ≠ j.succ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hne0, hjs, hne2, h1, h2, hlj, Fin.castSucc_lt_succ.ne]
          · have hne1 : l.castSucc ≠ j.castSucc := fun h ↦ hlj (Fin.castSucc_injective _ h)
            have hne2 : l.castSucc ≠ j.succ := fun h ↦ h1 (by
              have := congrArg Fin.val h; simp at this; omega)
            have hne3 : l.succ ≠ j.castSucc := fun h ↦ h2 (by
              have := congrArg Fin.val h; simp at this; omega)
            have hne4 : l.succ ≠ j.succ := fun h ↦ hlj (Fin.succ_injective _ h)
            simp [hne0, hne1, hne2, hne3, hne4, h1, h2]

/-- **Type-$B_{m+1}$ Weyl vector**: in Bourbaki coordinates,
$\rho = \sum_{a=0}^{m} \bigl(m + \tfrac{1}{2} - a\bigr) e_{a}$. -/
theorem typeB_weylVector_eq (m : ℕ) :
    let _ := (TauCeti.typeBLieBasis (K := K) m).isTriangularizable
    TauCeti.weylVector
        (LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1))))
        (TauCeti.typeBLieBasis (K := K) m).base =
      TauCeti.typeBWeightEquiv
        (fun a : Fin (m + 1) ↦ ((2 * (m + 1 : ℤ) - 2 * (a.1 : ℤ) - 1 : ℤ) : K) / 2) := by
  intro instTri
  let H := TauCeti.typeBDiagonalCartan K (Fin (m + 1))
  let B := TauCeti.typeBLieBasis (K := K) m
  apply B.cartanBasis.ext
  intro i
  rw [LieAlgebra.Basis.cartanBasis_apply]
  have h1 := TauCeti.coroot'_weylVector (LieAlgebra.IsKilling.rootSystem H)
    B.base (B.baseSupportEquiv i).2
  have hcor : (LieAlgebra.IsKilling.rootSystem H).coroot'
      (B.baseSupportEquiv i)
      (TauCeti.weylVector (LieAlgebra.IsKilling.rootSystem H) B.base) =
      TauCeti.weylVector (LieAlgebra.IsKilling.rootSystem H) B.base (B.h' i) := by
    change TauCeti.weylVector (LieAlgebra.IsKilling.rootSystem H) B.base
      ((LieAlgebra.IsKilling.rootSystem H).coroot (B.baseSupportEquiv i)) = _
    rw [LieAlgebra.IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h']
  rw [← hcor, h1, typeBWeightEquiv_apply_h']
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp; ring
  · simp; ring

private lemma rootPairing_ofIdx_smul_eq_of {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) (x : M)
    {c : R} {rt : M} (hc : P.coroot' i x = c) (hr : P.root i = rt) :
    RootPairing.weylGroup.ofIdx P i • x = x - c • rt := by
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, hc, hr]

/-- Simple reflections of the split type-$B_{m+1}$ root system act in Bourbaki coordinates by
adjacent transpositions and the last-coordinate sign flip. -/
theorem typeB_reflection_baseSupportEquiv (m : ℕ) (i : Fin (m + 1)) (μ : Fin (m + 1) → K) :
    let _ := (TauCeti.typeBLieBasis (K := K) m).isTriangularizable
    RootPairing.weylGroup.ofIdx
        (LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1))))
        ((TauCeti.typeBLieBasis (K := K) m).baseSupportEquiv i :
          (TauCeti.typeBDiagonalCartan K (Fin (m + 1))).root) •
        TauCeti.typeBWeightEquiv μ =
      TauCeti.typeBWeightEquiv
        (Fin.lastCases
          (signedPermLinEquiv K (lastFlipSignedPerm m) μ)
          (fun j ↦ signedPermLinEquiv K (adjSwapSignedPerm j) μ) i) := by
  intro instTri
  let H := TauCeti.typeBDiagonalCartan K (Fin (m + 1))
  let B := TauCeti.typeBLieBasis (K := K) m
  have hcor : (LieAlgebra.IsKilling.rootSystem H).coroot'
      (B.baseSupportEquiv i : H.root) (TauCeti.typeBWeightEquiv μ) =
      TauCeti.typeBWeightEquiv μ (B.h' i) := by
    change TauCeti.typeBWeightEquiv μ
      ((LieAlgebra.IsKilling.rootSystem H).coroot (B.baseSupportEquiv i)) = _
    rw [LieAlgebra.IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h']
  have hrt : (LieAlgebra.IsKilling.rootSystem H).root (B.baseSupportEquiv i : H.root) =
      B.baseSupp i := by
    rw [LieAlgebra.IsKilling.rootSystem_root_apply]
    rfl
  rw [rootPairing_ofIdx_smul_eq_of (LieAlgebra.IsKilling.rootSystem H)
      (B.baseSupportEquiv i : H.root) (TauCeti.typeBWeightEquiv μ) hcor hrt,
    typeBWeightEquiv_apply_h', typeB_baseSupp_eq]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.lastCases_last, ← map_smul, ← map_sub]
    congr 1; funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      signedPermLinEquiv_lastFlip]
    by_cases ha : a = Fin.last m
    · subst ha; simp; ring
    · simp [ha]
  · simp only [Fin.lastCases_castSucc, ← map_smul, ← map_sub]
    congr 1; funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      signedPermLinEquiv_adjSwap]
    by_cases ha0 : a = j.castSucc
    · subst ha0; simp [Fin.castSucc_lt_succ.ne]
    · by_cases ha1 : a = j.succ
      · subst ha1; simp [Fin.castSucc_lt_succ.ne']
      · simp [ha0, ha1, Equiv.swap_apply_of_ne_of_ne ha0 ha1]

/-- **Split type-$B_{m+1}$ Weyl group isomorphism**: canonical `MulEquiv` between the Weyl group
of `LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1)))` and the
hyperoctahedral group `SignedPerm (m + 1)`. -/
noncomputable def typeBWeylGroupMulEquivSignedPerm (m : ℕ) :
    let _ := (TauCeti.typeBLieBasis (K := K) m).isTriangularizable
    (LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1)))).weylGroup ≃*
      SignedPerm (m + 1) :=
  let _ := (TauCeti.typeBLieBasis (K := K) m).isTriangularizable
  weylGroupMulEquivSignedPerm
    (LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1))))
    (TauCeti.typeBWeightEquiv (K := K) (ι := Fin (m + 1)))
    (TauCeti.typeBLieBasis (K := K) m).base
    (TauCeti.typeBLieBasis (K := K) m).baseSupportEquiv
    (fun i μ ↦ typeB_reflection_baseSupportEquiv (K := K) m i μ)

/-- **Weyl denominator identity**: for the split type-$B_{m+1}$ Lie algebra over a
characteristic-zero field `K`, the Weyl denominator equals the Weyl numerator at weight `0`. -/
theorem typeB_weylDenominator_eq_weylNumerator_zero (m : ℕ) :
    let _ := (TauCeti.typeBLieBasis (K := K) m).isTriangularizable
    ∀ [Fintype (LieAlgebra.IsKilling.rootSystem
      (TauCeti.typeBDiagonalCartan K (Fin (m + 1)))).weylGroup],
    TauCeti.weylDenominator
        (LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1))))
        (TauCeti.typeBLieBasis (K := K) m).base =
      TauCeti.weylNumerator
        (LieAlgebra.IsKilling.rootSystem (TauCeti.typeBDiagonalCartan K (Fin (m + 1))))
        (TauCeti.typeBLieBasis (K := K) m).base 0 := by
  intro instTri _
  exact LieModule.weylDenominator_eq_weylNumerator_zero_of_isTriangularizable
    (TauCeti.typeBLieBasis (K := K) m).base

end ConcreteTypeB

end PaperLib.RootSystem.TypeB
