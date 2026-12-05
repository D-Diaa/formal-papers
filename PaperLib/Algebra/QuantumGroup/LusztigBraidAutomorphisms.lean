/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.LusztigIntegralForm

import Mathlib.Tactic.Ring
import PaperLib.Algebra.OreExtension.QuantumBorelTowerInterop.UqSl2OreBorelDrinfeldJimboBridge

/-!
# Rank-One Lusztig Braid Automorphisms and Integral Stability

Constructs Lusztig's rank-one braid group automorphisms ($q \in K^\times$) over an arbitrary field
$K$, proves the divided-power and Cartan binomial transformation formulas, proves non-vanishing of
$v \pm v^{-1}$ in $\mathbb{Q}(v)$, and establishes stability on Lusztig's integral form
$U_{\mathcal{A}}(\mathfrak{sl}_2)$. All results hold under standard Lean axioms.

## Main definitions

* `sl2BraidHom`, `sl2BraidInvHom`, `sl2Braid`, `sl2BraidIntegral`

## Main results

* `genericV_sub_inv_ne_zero`, `genericV_add_inv_ne_zero`
* `sl2Braid_eDiv`, `sl2Braid_fDiv`, `sl2Braid_cartanBinomial`, `sl2Braid_mem_lusztigForm`,
  `sl2Braid_symm_mem_lusztigForm`

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, 1995,
  ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.

## Tags

quantum group, Drinfeld-Jimbo, Lusztig braid automorphism, integral form
-/

public noncomputable section

namespace PaperLib.DrinfeldJimbo.Lusztig

open PaperLib.DrinfeldJimbo

universe u v w

/-! ### Shared helpers and generic parameter non-vanishing -/

section SharedHelpers

open RestrictScalars (ringEquiv)

private abbrev toGen {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV ≃+* GenericEnveloping D :=
  (ringEquiv LaurentRing GenericField (QuantizedEnveloping D genericV)).symm

private lemma sl2_qRoot {K : Type v} [Field K] (q : K) : qRoot sl2Datum q () = q :=
  Algebra.UqSl2CarrierInterop.qRoot_sl2Datum q ()

private lemma sl2_symm_eq : sl2Datum.symmetrizedMatrix () () = 2 := by
  have h1 : sl2Datum.symmetrizer () = 1 := by
    have h := sl2_qRoot (2 : ℚ); rw [qRoot_def] at h
    rcases hn : sl2Datum.symmetrizer () with _ | _ | n
    · rw [hn] at h; norm_num at h
    · rfl
    · rw [hn, pow_succ, pow_succ] at h
      have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num); linarith
  rw [sl2Datum.symmetrizedMatrix_apply, h1, sl2Datum.diag ()]; norm_num

private lemma signed_v_zpow_smul_mem {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (k : ℕ) (m : ℤ) {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) :
    toGen D (((-1 : GenericField) ^ k * genericV ^ m) • x) ∈ lusztigForm D := by
  have hsmul (a : LaurentRing) (y : QuantizedEnveloping D genericV) :
      toGen D (algebraMap LaurentRing GenericField a • y) = a • toGen D y := rfl
  rw [mul_smul, show (-1 : GenericField) ^ k =
      algebraMap LaurentRing GenericField ((-1 : LaurentRing) ^ k) by simp,
    ← algebraMap_T m, hsmul, hsmul]
  exact (lusztigForm D).smul_mem ((lusztigForm D).smul_mem hx _) _

private lemma mem_mul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    {x y : QuantizedEnveloping D genericV}
    (hx : toGen D x ∈ lusztigForm D) (hy : toGen D y ∈ lusztigForm D) :
    toGen D (x * y) ∈ lusztigForm D := by rw [map_mul]; exact (lusztigForm D).mul_mem hx hy

private lemma mem_pow {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) (n : ℕ) :
    toGen D (x ^ n) ∈ lusztigForm D := by rw [map_pow]; exact (lusztigForm D).pow_mem hx n

/-- In $\mathbb{Q}(v)$, $v - v^{-1} \neq 0$. -/
theorem genericV_sub_inv_ne_zero : genericV - genericV⁻¹ ≠ 0 := by
  simpa [sl2_qRoot] using qRoot_genericV_sub_inv_ne_zero sl2Datum ()

/-- In $\mathbb{Q}(v)$, $v + v^{-1} \neq 0$. -/
theorem genericV_add_inv_ne_zero : genericV + genericV⁻¹ ≠ 0 := by
  intro h
  have hsq : genericV ^ (2 : ℤ) = -1 := by
    have h1 : genericV * (genericV + genericV⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ genericV_ne_zero] at h1
    rw [show genericV ^ (2 : ℤ) = genericV * genericV by rw [zpow_two]]
    exact eq_neg_of_add_eq_zero_left h1
  exact genericV_zpow_ne_one (by decide : (4 : ℤ) ≠ 0) <| by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, zpow_add₀ genericV_ne_zero, hsq]; norm_num

private lemma algEquiv_mem_lusztig {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (φ : QuantizedEnveloping D genericV ≃ₐ[GenericField] QuantizedEnveloping D genericV)
    (he : ∀ i n, toGen D (φ (eDiv D genericV i n)) ∈ lusztigForm D)
    (hf : ∀ i n, toGen D (φ (fDiv D genericV i n)) ∈ lusztigForm D)
    (hk : ∀ i, toGen D (φ (k D genericV i)) ∈ lusztigForm D)
    (hkI : ∀ i, toGen D (φ (kInv D genericV i)) ∈ lusztigForm D)
    {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) :
    toGen D (φ x) ∈ lusztigForm D := by
  let ψ : GenericEnveloping D →ₐ[LaurentRing] GenericEnveloping D :=
    { toRingHom := (toGen D).toRingHom.comp (φ.toRingHom.comp (toGen D).symm.toRingHom)
      commutes' := fun a ↦ by
        change toGen D (φ (algebraMap GenericField _ (algebraMap LaurentRing GenericField a))) = _
        rw [φ.commutes]; rfl }
  exact lusztigForm_induction D (p := fun y ↦ ψ y ∈ lusztigForm D) he hf hk hkI
    (fun a ↦ by rw [AlgHom.commutes]; exact (lusztigForm D).algebraMap_mem a)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (lusztigForm D).add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact (lusztigForm D).mul_mem ha hb) hx

private def algEquivOfLusztig {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (φ : QuantizedEnveloping D genericV ≃ₐ[GenericField] QuantizedEnveloping D genericV)
    (h1 : ∀ {x : QuantizedEnveloping D genericV}, (x : GenericEnveloping D) ∈ lusztigForm D →
      ((φ x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈ lusztigForm D)
    (h2 : ∀ {x : QuantizedEnveloping D genericV}, (x : GenericEnveloping D) ∈ lusztigForm D →
      ((φ.symm x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈ lusztigForm D) :
    lusztigForm D ≃ₐ[LaurentRing] lusztigForm D :=
  let mk (ψ : QuantizedEnveloping D genericV ≃ₐ[GenericField] QuantizedEnveloping D genericV)
      (h : ∀ {x : QuantizedEnveloping D genericV}, (x : GenericEnveloping D) ∈ lusztigForm D →
        ((ψ x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈ lusztigForm D) :
      lusztigForm D →ₐ[LaurentRing] lusztigForm D :=
    { toFun := fun u ↦ ⟨toGen D (ψ ((toGen D).symm u.1)), h u.2⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp)
      commutes' := fun a ↦ Subtype.ext <| by
        change toGen D (ψ (algebraMap GenericField _ (algebraMap LaurentRing GenericField a))) = _
        rw [ψ.commutes]; rfl }
  AlgEquiv.ofAlgHom (mk φ h1) (mk φ.symm h2)
    (AlgHom.ext fun u ↦ Subtype.ext (by simp [mk])) (AlgHom.ext fun u ↦ Subtype.ext (by simp [mk]))

private lemma mul_pred_even (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma qPow_comm_pow {K : Type v} [Field K] {A : Type w} [Semiring A] [Algebra K A]
    {c : K} {x y : A} (h : y * x = c • (x * y)) (n : ℕ) :
    (x * y) ^ n = c ^ (n * (n - 1) / 2) • (x ^ n * y ^ n) := by
  have hyx (k : ℕ) : y ^ k * x = c ^ k • (x * y ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        pow_succ', mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc (x ^ n), ← mul_assoc (y ^ n), hyx, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc (x ^ n) (x * y ^ n), ← mul_assoc (x ^ n) x,
      ← pow_succ, mul_assoc (x ^ (n + 1)), ← pow_succ]; congr 2; rw [Nat.add_sub_cancel]
    have h1 := mul_pred_even n; have h2 := mul_pred_even (n + 1); rw [Nat.add_sub_cancel] at h2
    have h3 : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n <;> [rfl; (rw [Nat.add_sub_cancel]; ring)]
    omega

private lemma neg_qPow_div {K : Type v} [Field K] {A : Type w} [Ring A] [Algebra K A]
    {q s : K} {x y : A} (n : ℕ) (e : ℤ) (h : y * x = q ^ e • (x * y)) :
    s • (-(x * y)) ^ n =
      ((-1 : K) ^ n * q ^ (e * (n * (n - 1) / 2 : ℕ))) • (s • (x ^ n * y ^ n)) := by
  rw [← neg_one_smul K (x * y), smul_pow, qPow_comm_pow h n, smul_smul, smul_smul, smul_smul,
    ← zpow_natCast (q ^ e), ← zpow_mul]; congr 1; ring

end SharedHelpers

/-! ### 1. Rank-one Lusztig braid automorphisms -/

section RankOneBraid

variable {K : Type v} [Field K]

private abbrev sE (q : K) := e sl2Datum q ()

private abbrev sF (q : K) := f sl2Datum q ()

private abbrev sK (q : K) := k sl2Datum q ()

private abbrev sKI (q : K) := kInv sl2Datum q ()

/-- Rank-one Lusztig braid endomorphism $T_q : U_q(\mathfrak{sl}_2) \to U_q(\mathfrak{sl}_2)$
sending $E \mapsto -FK$, $F \mapsto -K^{-1}E$, $K \mapsto K^{-1}$, $K^{-1} \mapsto K$. -/
def sl2BraidHom {q : K} (hq : q ≠ 0) :
    QuantizedEnveloping sl2Datum q →ₐ[K] QuantizedEnveloping sl2Datum q :=
  lift sl2Datum q (fun _ ↦ -(sF q * sK q)) (fun _ ↦ -(sKI q * sE q)) (fun _ ↦ sKI q) (fun _ ↦ sK q)
    ⟨fun _ ↦ kInv_mul_k sl2Datum q (), fun _ ↦ k_mul_kInv sl2Datum q (), fun _ _ ↦ rfl,
     fun ⟨⟩ ⟨⟩ ↦ by
       have hkf := kInv_mul_f sl2Datum q () (); rw [sl2_symm_eq] at hkf
       rw [sl2_symm_eq, mul_neg, neg_mul, ← mul_assoc (sKI q), hkf, smul_mul_assoc,
         mul_assoc (sF q), kInv_mul_k, mul_one, mul_assoc (sF q), k_mul_kInv, mul_one, smul_neg],
     fun ⟨⟩ ⟨⟩ ↦ by
       have hke := kInv_mul_e sl2Datum q () (); rw [sl2_symm_eq] at hke
       rw [sl2_symm_eq, mul_neg, neg_mul, mul_assoc (sKI q), hke, mul_smul_comm, smul_neg],
     fun ⟨⟩ ↦ by
       simp only [neg_mul_neg, mul_assoc, k_mul_kInv_mul]
       have hke := kInv_mul_e sl2Datum q () (); have hkf := kInv_mul_f sl2Datum q () ()
       rw [sl2_symm_eq] at hke hkf
       have hKEFK : sKI q * (sE q * (sF q * sK q)) = sE q * sF q := by
         rw [← mul_assoc (sKI q), hke, smul_mul_assoc, mul_assoc (sE q), ← mul_assoc (sKI q), hkf,
           smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ hq, neg_add_cancel, zpow_zero,
           one_smul, mul_assoc (sF q), kInv_mul_k, mul_one]
       rw [hKEFK, ← neg_sub (sE q * sF q), e_mul_f_same, ← smul_neg, neg_sub],
     fun hij ↦ (hij rfl).elim, fun hij ↦ (hij rfl).elim, fun hij ↦ (hij rfl).elim⟩

/-- Inverse rank-one Lusztig braid endomorphism $T'_q : U_q(\mathfrak{sl}_2) \to
U_q(\mathfrak{sl}_2)$. -/
def sl2BraidInvHom {q : K} (hq : q ≠ 0) :
    QuantizedEnveloping sl2Datum q →ₐ[K] QuantizedEnveloping sl2Datum q :=
  (invParam sl2Datum q).symm.toAlgHom.comp
    ((sl2BraidHom (inv_ne_zero hq)).comp (invParam sl2Datum q).toAlgHom)

/-- Rank-one Lusztig braid automorphism $T_q : U_q(\mathfrak{sl}_2) \xrightarrow{\sim}
U_q(\mathfrak{sl}_2)$ for any field $K$ and $q \in K^\times$. -/
def sl2Braid {q : K} (hq : q ≠ 0) :
    QuantizedEnveloping sl2Datum q ≃ₐ[K] QuantizedEnveloping sl2Datum q :=
  AlgEquiv.ofAlgHom (sl2BraidHom hq) (sl2BraidInvHom hq)
    (hom_ext_of_k sl2Datum q (fun ⟨⟩ ↦ by simp [sl2BraidHom, sl2BraidInvHom])
      (fun ⟨⟩ ↦ by simp [sl2BraidHom, sl2BraidInvHom, mul_assoc])
      (fun ⟨⟩ ↦ by simp [sl2BraidHom, sl2BraidInvHom]))
    (hom_ext_of_k sl2Datum q (fun ⟨⟩ ↦ by simp [sl2BraidHom, sl2BraidInvHom, mul_assoc])
      (fun ⟨⟩ ↦ by simp [sl2BraidHom, sl2BraidInvHom])
      (fun ⟨⟩ ↦ by simp [sl2BraidHom, sl2BraidInvHom]))

@[simp] theorem sl2Braid_toAlgHom {q : K} (hq : q ≠ 0) :
    (sl2Braid hq).toAlgHom = sl2BraidHom hq :=
  AlgHom.ext fun _ ↦ rfl

@[simp] theorem sl2Braid_symm_toAlgHom {q : K} (hq : q ≠ 0) :
    (sl2Braid hq).symm.toAlgHom = sl2BraidInvHom hq :=
  AlgHom.ext fun _ ↦ rfl

@[simp] theorem sl2Braid_e {q : K} (hq : q ≠ 0) :
    sl2Braid hq (e sl2Datum q ()) = -(f sl2Datum q () * k sl2Datum q ()) :=
  lift_e sl2Datum q _ _ _ _ _ ()

@[simp] theorem sl2Braid_f {q : K} (hq : q ≠ 0) :
    sl2Braid hq (f sl2Datum q ()) = -(kInv sl2Datum q () * e sl2Datum q ()) :=
  lift_f sl2Datum q _ _ _ _ _ ()

@[simp] theorem sl2Braid_k {q : K} (hq : q ≠ 0) :
    sl2Braid hq (k sl2Datum q ()) = kInv sl2Datum q () := lift_k sl2Datum q _ _ _ _ _ ()

@[simp] theorem sl2Braid_kInv {q : K} (hq : q ≠ 0) :
    sl2Braid hq (kInv sl2Datum q ()) = k sl2Datum q () := lift_kInv sl2Datum q _ _ _ _ _ ()

@[simp] theorem sl2Braid_symm_e {q : K} (hq : q ≠ 0) :
    (sl2Braid hq).symm (e sl2Datum q ()) = -(kInv sl2Datum q () * f sl2Datum q ()) := by
  change sl2BraidInvHom hq (e sl2Datum q ()) = _; simp [sl2BraidInvHom, sl2BraidHom]

@[simp] theorem sl2Braid_symm_f {q : K} (hq : q ≠ 0) :
    (sl2Braid hq).symm (f sl2Datum q ()) = -(e sl2Datum q () * k sl2Datum q ()) := by
  change sl2BraidInvHom hq (f sl2Datum q ()) = _; simp [sl2BraidInvHom, sl2BraidHom]

@[simp] theorem sl2Braid_symm_k {q : K} (hq : q ≠ 0) :
    (sl2Braid hq).symm (k sl2Datum q ()) = kInv sl2Datum q () := by
  change sl2BraidInvHom hq (k sl2Datum q ()) = _; simp [sl2BraidInvHom, sl2BraidHom]

@[simp] theorem sl2Braid_symm_kInv {q : K} (hq : q ≠ 0) :
    (sl2Braid hq).symm (kInv sl2Datum q ()) = k sl2Datum q () := by
  change sl2BraidInvHom hq (kInv sl2Datum q ()) = _; simp [sl2BraidInvHom, sl2BraidHom]

/-- Action of $T_q$ on raising divided powers:
$T_q(E^{(n)}) = (-1)^n q^{-n(n-1)} F^{(n)} K^n$. -/
theorem sl2Braid_eDiv {q : K} (hq : q ≠ 0) (n : ℕ) :
    sl2Braid hq (eDiv sl2Datum q () n) =
      ((-1 : K) ^ n * q ^ (-((n * (n - 1) : ℕ) : ℤ))) •
        (fDiv sl2Datum q () n * k sl2Datum q () ^ n) := by
  rw [eDiv_def, fDiv_def, map_smul, map_pow, sl2Braid_e]
  have hkf := k_mul_f sl2Datum q () (); rw [sl2_symm_eq] at hkf
  rw [neg_qPow_div n (-2) hkf, smul_mul_assoc,
    show (-2 : ℤ) * ↑(n * (n - 1) / 2) = -↑(n * (n - 1)) by have := mul_pred_even n; omega]

/-- Action of $T_q$ on lowering divided powers:
$T_q(F^{(n)}) = (-1)^n q^{n(n-1)} K^{-n} E^{(n)}$. -/
theorem sl2Braid_fDiv {q : K} (hq : q ≠ 0) (n : ℕ) :
    sl2Braid hq (fDiv sl2Datum q () n) =
      ((-1 : K) ^ n * q ^ (n * (n - 1))) • (kInv sl2Datum q () ^ n * eDiv sl2Datum q () n) := by
  rw [fDiv_def, eDiv_def, map_smul, map_pow, sl2Braid_f]
  have hek := e_mul_kInv sl2Datum q () (); rw [sl2_symm_eq] at hek
  rw [neg_qPow_div n 2 hek, mul_smul_comm,
    show (2 : ℤ) * ↑(n * (n - 1) / 2) = ↑(n * (n - 1)) by have := mul_pred_even n; omega,
    zpow_natCast]

/-- Action of $T_q$ on Cartan binomial elements:
$T_q\binom{K; c}{t}_q = (-1)^t \binom{K; t - 1 - c}{t}_q$. -/
theorem sl2Braid_cartanBinomial {q : K} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    sl2Braid hq (cartanBinomial sl2Datum q () c t) =
      (-1 : K) ^ t • cartanBinomial sl2Datum q () ((t : ℤ) - 1 - c) t := by
  have hbr (d : ℤ) : sl2Braid hq (cartanBrace sl2Datum q () d) = -cartanBrace sl2Datum q () (-d) :=
    by rw [cartanBrace_def, cartanBrace_def, map_smul, map_sub, map_smul, map_smul, sl2Braid_k,
      sl2Braid_kInv, neg_neg, ← smul_neg, neg_sub]
  have hstep (d : ℤ) (m : ℕ) : cartanBrace sl2Datum q () (d + 1) * cartanFalling sl2Datum q () d m =
      cartanFalling sl2Datum q () (d + 1) (m + 1) := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [cartanFalling_succ sl2Datum q () d m, ← mul_assoc, ihm,
        cartanFalling_succ sl2Datum q () (d + 1) (m + 1),
        show d + 1 - ((m + 1 : ℕ) : ℤ) = d - (m : ℤ) by push_cast; omega]
  have hfall : ∀ t : ℕ, ∀ c : ℤ, sl2Braid hq (cartanFalling sl2Datum q () c t) =
      (-1 : K) ^ t • cartanFalling sl2Datum q () ((t : ℤ) - 1 - c) t := fun t ↦ by
    induction t with
    | zero => intro c; simp
    | succ t ih =>
      intro c
      rw [cartanFalling_succ, map_mul, ih, hbr, smul_mul_assoc, mul_neg,
        (commute_cartanBrace_cartanFalling sl2Datum q () () _ _ _).symm.eq, smul_neg, ← neg_smul,
        show -((-1 : K) ^ t) = (-1 : K) ^ (t + 1) by rw [pow_succ]; ring,
        show -(c - (t : ℤ)) = ((t : ℤ) - 1 - c) + 1 by omega,
        show (((t + 1 : ℕ) : ℤ) - 1 - c) = ((t : ℤ) - 1 - c) + 1 by push_cast; omega, hstep]
  rw [cartanBinomial_def, cartanBinomial_def, map_smul, hfall, smul_comm]

/-- $T_v$ maps $U_{\mathcal{A}}(\mathfrak{sl}_2)$ into itself. -/
theorem sl2Braid_mem_lusztigForm {x : QuantizedEnveloping sl2Datum genericV}
    (hx : (x : GenericEnveloping sl2Datum) ∈ lusztigForm sl2Datum) :
    ((sl2Braid genericV_ne_zero x : QuantizedEnveloping sl2Datum genericV) :
      GenericEnveloping sl2Datum) ∈ lusztigForm sl2Datum :=
  algEquiv_mem_lusztig sl2Datum (sl2Braid genericV_ne_zero)
    (fun ⟨⟩ n ↦ by
      rw [sl2Braid_eDiv genericV_ne_zero n]; exact signed_v_zpow_smul_mem _ n _
        (mem_mul _ (fDiv_mem_lusztigForm _ () n) (mem_pow _ (k_mem_lusztigForm _ ()) n)))
    (fun ⟨⟩ n ↦ by
      rw [sl2Braid_fDiv genericV_ne_zero n, ← zpow_natCast genericV]
      exact signed_v_zpow_smul_mem _ n _
        (mem_mul _ (mem_pow _ (kInv_mem_lusztigForm _ ()) n) (eDiv_mem_lusztigForm _ () n)))
    (fun ⟨⟩ ↦ by rw [sl2Braid_k]; exact kInv_mem_lusztigForm sl2Datum ())
    (fun ⟨⟩ ↦ by rw [sl2Braid_kInv]; exact k_mem_lusztigForm sl2Datum ()) hx

/-- $T'_v$ maps $U_{\mathcal{A}}(\mathfrak{sl}_2)$ into itself. -/
theorem sl2Braid_symm_mem_lusztigForm {x : QuantizedEnveloping sl2Datum genericV}
    (hx : (x : GenericEnveloping sl2Datum) ∈ lusztigForm sl2Datum) :
    (((sl2Braid genericV_ne_zero).symm x : QuantizedEnveloping sl2Datum genericV) :
      GenericEnveloping sl2Datum) ∈ lusztigForm sl2Datum :=
  algEquiv_mem_lusztig sl2Datum (sl2Braid genericV_ne_zero).symm
    (fun ⟨⟩ n ↦ by
      have hfk := f_mul_kInv sl2Datum genericV () (); rw [sl2_symm_eq] at hfk
      rw [eDiv_def, map_smul, map_pow, sl2Braid_symm_e, neg_qPow_div n (-2) hfk,
        ← mul_smul_comm, ← fDiv_def]
      exact signed_v_zpow_smul_mem _ n _
        (mem_mul _ (mem_pow _ (kInv_mem_lusztigForm _ ()) n) (fDiv_mem_lusztigForm _ () n)))
    (fun ⟨⟩ n ↦ by
      have hke := k_mul_e sl2Datum genericV () (); rw [sl2_symm_eq] at hke
      rw [fDiv_def, map_smul, map_pow, sl2Braid_symm_f, neg_qPow_div n 2 hke,
        ← smul_mul_assoc, ← eDiv_def]
      exact signed_v_zpow_smul_mem _ n _
        (mem_mul _ (eDiv_mem_lusztigForm _ () n) (mem_pow _ (k_mem_lusztigForm _ ()) n)))
    (fun ⟨⟩ ↦ by rw [sl2Braid_symm_k]; exact kInv_mem_lusztigForm sl2Datum ())
    (fun ⟨⟩ ↦ by rw [sl2Braid_symm_kInv]; exact k_mem_lusztigForm sl2Datum ()) hx

/-- Integral rank-one Lusztig braid $\mathcal{A}$-algebra automorphism
$T_{\mathcal{A}} : U_{\mathcal{A}}(\mathfrak{sl}_2) \xrightarrow{\sim}
U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2BraidIntegral : lusztigForm sl2Datum ≃ₐ[LaurentRing] lusztigForm sl2Datum :=
  algEquivOfLusztig sl2Datum (sl2Braid genericV_ne_zero)
    sl2Braid_mem_lusztigForm sl2Braid_symm_mem_lusztigForm

/-- Coercion of `sl2BraidIntegral u` agrees with `sl2Braid genericV_ne_zero`. -/
@[simp] theorem sl2BraidIntegral_coe (u : lusztigForm sl2Datum) :
    ((sl2BraidIntegral u : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      ((sl2Braid genericV_ne_zero (u : GenericEnveloping sl2Datum) :
        QuantizedEnveloping sl2Datum genericV) : GenericEnveloping sl2Datum) := by rfl

-- Concrete non-vacuity witness for rank-one braid automorphism
example : sl2Braid (by norm_num : (2 : ℚ) ≠ 0) (k sl2Datum (2 : ℚ) ()) =
    kInv sl2Datum (2 : ℚ) () := sl2Braid_k _

end RankOneBraid

end PaperLib.DrinfeldJimbo.Lusztig
