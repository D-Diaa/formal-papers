module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.WittVector.TeichmullerCoeff

import PaperLib.RingTheory.Frobenius.Perfect.Permanence
import PaperLib.RingTheory.WittVector.Dwork
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.WittVector.Compare
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-!
# Universal Adjunction of Perfect Witt Rings and Structure of Strict `p`-Rings

Over a perfect commutative ring `R` of prime characteristic `p`, every `p`-typical Witt vector
`x : WittVector p R` is uniquely determined by its Teichmüller coordinate sequence
`x.teichmullerCoeff : ℕ → R` (`TauCeti.RingTheory.WittVector.TeichmullerCoeff`). This module
constructs the inverse assembly `WittVector.ofTeichmullerCoeff` and bijection
`WittVector.teichmullerCoeffEquiv`, proves the Lazard–Illusie universal lifting adjunction
`WittVector.liftPerfectEquiv : (WittVector p R →+* A) ≃ (R →+* A ⧸ Ideal.span {(p : A)})` and
multiplicative Teichmüller lift `WittVector.teichmullerLift` into `p`-adically complete rings `A`,
defines `IsStrictPRing p A`, and establishes Serre's structure isomorphism
`IsStrictPRing.wittRingEquiv`, morphism bijection `IsStrictPRing.homEquiv`, unique Frobenius
automorphism `IsStrictPRing.frobeniusLiftEquiv`, and independence of the three axioms over
nontrivial commutative rings.

## Main declarations

* `WittVector.ofTeichmullerCoeff`, `WittVector.teichmullerCoeffEquiv`: inverse Teichmüller
  coordinate assembly and bijection `WittVector p R ≃ (ℕ → R)`.
* `IsAdicComplete.span_singleton_of_isNilpotent`, `WittVector.liftPerfect`,
  `WittVector.modPRingHom`, `WittVector.liftPerfectEquiv`, `WittVector.teichmullerLift`:
  nilpotent adic completeness, universal Witt lifting adjunction
  `(WittVector p R →+* A) ≃ (R →+* A ⧸ Ideal.span {(p : A)})`, and unique multiplicative
  Teichmüller section.
* `IsStrictPRing`, `WittVector.ringEquivOfStrictQuotient`, `IsStrictPRing.wittRingEquiv`,
  `IsStrictPRing.homEquiv`, `IsStrictPRing.frobeniusLift`, `IsStrictPRing.frobeniusLiftEquiv`,
  `IsStrictPRing.not_isStrictPRing_int`, `IsStrictPRing.not_isStrictPRing_zmod`,
  `IsStrictPRing.not_isStrictPRing_powerSeries_padicInt`: strict `p`-rings, Serre's structure
  theorem, morphism bijection, unique Frobenius automorphism, and axiom-separation witnesses.
-/

public section

namespace WittVector

/-! ### 1. Teichmüller Coordinate Bijection over Perfect Rings -/

section TeichmullerBijection

section Def
variable {p : ℕ} {R : Type*} [CommRing R]

/-- Assembles a `p`-typical Witt vector from `c : ℕ → R` with `n`-th Witt coordinate `c n ^ p ^ n`.
Over a perfect ring of characteristic `p`, this is inverse to `WittVector.teichmullerCoeff`. -/
@[expose] def ofTeichmullerCoeff (c : ℕ → R) : WittVector p R :=
  mk p fun n ↦ c n ^ p ^ n

/-- Definitional unfolding of `WittVector.ofTeichmullerCoeff`. -/
theorem ofTeichmullerCoeff_def (c : ℕ → R) :
    ofTeichmullerCoeff (p := p) c = mk p fun n ↦ c n ^ p ^ n := rfl

/-- The `n`-th Witt coordinate of `WittVector.ofTeichmullerCoeff c` is `c n ^ p ^ n`. -/
@[simp, grind =] theorem coeff_ofTeichmullerCoeff (c : ℕ → R) (n : ℕ) :
    (ofTeichmullerCoeff (p := p) c).coeff n = c n ^ p ^ n := by
  rw [ofTeichmullerCoeff_def, coeff_mk]

end Def

section Perfect
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

local notation "𝕎" => WittVector p

/-- Extracting the `n`-th Teichmüller coordinate of `WittVector.ofTeichmullerCoeff c` recovers
`c n`. -/
@[simp, grind =] theorem teichmullerCoeff_ofTeichmullerCoeff (c : ℕ → R) (n : ℕ) :
    (ofTeichmullerCoeff (p := p) c).teichmullerCoeff n = c n := by
  rw [teichmullerCoeff_eq_iff, coeff_ofTeichmullerCoeff]

/-- Reassembling a Witt vector `x` from its Teichmüller coordinate sequence recovers `x`. -/
@[simp, grind =] theorem ofTeichmullerCoeff_teichmullerCoeff (x : 𝕎 R) :
    ofTeichmullerCoeff x.teichmullerCoeff = x := by
  ext n; rw [coeff_ofTeichmullerCoeff, teichmullerCoeff_pow]

/-- Canonical Teichmüller coordinate bijection `WittVector p R ≃ (ℕ → R)` over a perfect
commutative ring `R` of prime characteristic `p`. -/
@[expose] noncomputable def teichmullerCoeffEquiv : 𝕎 R ≃ (ℕ → R) where
  toFun := teichmullerCoeff
  invFun := ofTeichmullerCoeff
  left_inv := ofTeichmullerCoeff_teichmullerCoeff
  right_inv c := funext (teichmullerCoeff_ofTeichmullerCoeff c)

/-- Definitional unfolding of `WittVector.teichmullerCoeffEquiv`. -/
theorem teichmullerCoeffEquiv_def :
    teichmullerCoeffEquiv (p := p) (R := R) =
      ⟨teichmullerCoeff, ofTeichmullerCoeff, ofTeichmullerCoeff_teichmullerCoeff,
        fun c ↦ funext (teichmullerCoeff_ofTeichmullerCoeff c)⟩ := rfl

/-- Applying `WittVector.teichmullerCoeffEquiv` returns `WittVector.teichmullerCoeff`. -/
@[simp, grind =] theorem teichmullerCoeffEquiv_apply (x : 𝕎 R) :
    teichmullerCoeffEquiv x = x.teichmullerCoeff := rfl

/-- Applying `(WittVector.teichmullerCoeffEquiv).symm` returns `WittVector.ofTeichmullerCoeff`. -/
@[simp, grind =] theorem teichmullerCoeffEquiv_symm_apply (c : ℕ → R) :
    teichmullerCoeffEquiv.symm c = ofTeichmullerCoeff (p := p) c := rfl

/-- Over a perfect commutative ring `R` of characteristic `p`, the `n`-th Teichmüller coordinate of
`frobenius x` equals `(x.teichmullerCoeff n) ^ p`. -/
@[simp, grind =] theorem teichmullerCoeff_frobenius (x : 𝕎 R) (n : ℕ) :
    (frobenius x).teichmullerCoeff n = x.teichmullerCoeff n ^ p := by
  rw [teichmullerCoeff_eq_iff, coeff_frobenius_charP, ← pow_mul, mul_comm, pow_mul,
    teichmullerCoeff_pow]

/-- Over a perfect commutative ring `R` of characteristic `p`, the `0`-th Teichmüller coordinate of
`verschiebung x` vanishes. -/
@[grind =] theorem teichmullerCoeff_verschiebung_zero (x : 𝕎 R) :
    (verschiebung x).teichmullerCoeff 0 = 0 := by
  rw [teichmullerCoeff_zero, verschiebung_coeff_zero]

/-- Over a perfect commutative ring `R` of characteristic `p`, the `(n + 1)`-st Teichmüller
coordinate of `verschiebung x` is `(_root_.frobeniusEquiv R p).symm (x.teichmullerCoeff n)`. -/
@[simp, grind =] theorem teichmullerCoeff_verschiebung_succ (x : 𝕎 R) (n : ℕ) :
    (verschiebung x).teichmullerCoeff (n + 1) =
      (_root_.frobeniusEquiv R p).symm (x.teichmullerCoeff n) := by
  rw [teichmullerCoeff_eq_iff, verschiebung_coeff_succ, pow_succ', pow_mul,
    frobeniusEquiv_symm_pow_p, teichmullerCoeff_pow]

end Perfect

end TeichmullerBijection

end WittVector

/-! ### 2. Universal Lifting from Perfect Witt Rings into `p`-Adically Complete Rings -/

/-- Every commutative ring `A` in which `a : A` is nilpotent is adically complete with respect to
the principal ideal `Ideal.span {a}`. -/
theorem IsAdicComplete.span_singleton_of_isNilpotent {A : Type*} [CommRing A] {a : A}
    (ha : IsNilpotent a) : IsAdicComplete (Ideal.span {a}) A := by
  obtain ⟨k, hk⟩ := ha
  exact TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := k) (by simp [Ideal.span_singleton_pow, hk])

namespace WittVector

private lemma eq_of_forall_pow_succ_dvd_sub (p : ℕ) {A : Type*} [CommRing A]
    [IsAdicComplete (Ideal.span {(p : A)}) A] {a b : A}
    (h : ∀ m : ℕ, (p : A) ^ (m + 1) ∣ a - b) : a = b :=
  sub_eq_zero.mp <| congrFun (TauCeti.eq_zero_of_forall_pow_dvd (ι := Unit) (p : A)
    (x := fun _ ↦ a - b) fun m _ ↦ (pow_dvd_pow (p : A) m.le_succ).trans (h m)) ()

section LiftPerfectHelpers
variable {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]

local notation "𝕎" => WittVector p

private noncomputable def liftSection (f : R →+* A ⧸ Ideal.span {(p : A)}) (y : 𝕎 R) : 𝕎 A :=
  mk p fun i ↦ (f (y.coeff i)).out

private lemma map_mk_liftSection (f : R →+* A ⧸ Ideal.span {(p : A)}) (y : 𝕎 R) :
    map (Ideal.Quotient.mk (Ideal.span {(p : A)})) (liftSection f y) = map f y := by
  ext i; simp [liftSection]

private lemma pow_dvd_liftSection_op (f : R →+* A ⧸ Ideal.span {(p : A)}) (m : ℕ)
    {y : 𝕎 R} {u : 𝕎 A} (hmap : map f y = map (Ideal.Quotient.mk (Ideal.span {(p : A)})) u) :
    (p : A) ^ (m + 1) ∣ ghostComponent m (liftSection f y) - ghostComponent m u := by
  rw [← map_sub]
  exact pow_dvd_ghostComponent_of_dvd_coeff fun i _ ↦ by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← map_coeff, map_sub,
      map_mk_liftSection, hmap, sub_self, zero_coeff]

section Approx
variable [CharP R p] [PerfectRing R p]

private noncomputable def liftPerfectApprox (f : R →+* A ⧸ Ideal.span {(p : A)}) (m : ℕ)
    (x : 𝕎 R) : A :=
  ghostComponent m (liftSection f ((frobeniusEquiv p R).symm^[m] x))

private lemma pow_dvd_liftPerfectApprox_succ_sub (f : R →+* A ⧸ Ideal.span {(p : A)}) (m : ℕ)
    (x : 𝕎 R) : (p : A) ^ (m + 1) ∣ liftPerfectApprox f (m + 1) x - liftPerfectApprox f m x := by
  set z : 𝕎 R := (frobeniusEquiv p R).symm^[m + 1] x
  have hzm : (frobeniusEquiv p R).symm^[m] x = frobenius z := by
    rw [← frobeniusEquiv_apply, show z = (frobeniusEquiv p R).symm ((frobeniusEquiv p R).symm^[m] x)
      from Function.iterate_succ_apply' _ m x, RingEquiv.apply_symm_apply]
  have hs_pow (i : ℕ) : (p : A) ∣ (f (z.coeff i)).out ^ p - (f (z.coeff i ^ p)).out := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, map_pow, sub_self]
  rw [liftPerfectApprox, liftPerfectApprox, show (frobeniusEquiv p R).symm^[m + 1] x = z from rfl,
    hzm, ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
    Finset.sum_range_succ, tsub_self, pow_zero, pow_one, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun i hi ↦ ?_) (dvd_mul_right _ _)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  simp only [liftSection, coeff_mk, coeff_frobenius_charP, show m + 1 - i = (m - i) + 1 by omega]
  rw [pow_succ' p (m - i), pow_mul, ← mul_sub, show m + 1 = i + (m - i + 1) by omega, pow_add]
  exact mul_dvd_mul_left _ (pow_succ_dvd_pow_prime_pow_sub (hs_pow i) (m - i))

/-- Induced mod-`p` ring homomorphism `R →+* A ⧸ Ideal.span {(p : A)}` attached to any ring
homomorphism `g : WittVector p R →+* A` out of a perfect Witt ring, characterized by sending
`x.coeff 0` to `Ideal.Quotient.mk (Ideal.span {(p : A)}) (g x)`. -/
@[expose] noncomputable def modPRingHom (g : 𝕎 R →+* A) : R →+* A ⧸ Ideal.span {(p : A)} :=
  (Ideal.quotientMap (I := Ideal.span {(p : 𝕎 R)}) (Ideal.span {(p : A)}) g
    (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
        exact Ideal.mem_span_singleton_self _)).comp
    (quotientPEquiv (p := p) (k := R)).symm.toRingHom

/-- Definitional unfolding of `WittVector.modPRingHom`. -/
theorem modPRingHom_def (g : 𝕎 R →+* A) :
    modPRingHom g =
      (Ideal.quotientMap (I := Ideal.span {(p : 𝕎 R)}) (Ideal.span {(p : A)}) g
        (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
            exact Ideal.mem_span_singleton_self _)).comp
        (quotientPEquiv (p := p) (k := R)).symm.toRingHom := rfl

/-- Evaluating `WittVector.modPRingHom g` at `x.coeff 0` gives the mod-`p` residue of `g x`. -/
@[grind =] theorem modPRingHom_apply_coeff_zero (g : 𝕎 R →+* A) (x : 𝕎 R) :
    modPRingHom g (x.coeff 0) = Ideal.Quotient.mk (Ideal.span {(p : A)}) (g x) := by
  have hq : (quotientPEquiv (p := p) (k := R)).symm (x.coeff 0) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝕎 R)}) x :=
    (quotientPEquiv (p := p) (k := R)).injective (by rw [RingEquiv.apply_symm_apply]; rfl)
  simp [modPRingHom_def, hq]

/-- Evaluating `WittVector.modPRingHom g` at `r` equals the mod-`p` residue of
`g (teichmuller p r)`. -/
@[grind =] theorem modPRingHom_teichmuller (g : 𝕎 R →+* A) (r : R) :
    modPRingHom g r = Ideal.Quotient.mk (Ideal.span {(p : A)}) (g (teichmuller p r)) := by
  simpa using modPRingHom_apply_coeff_zero g (teichmuller p r)

section Complete
variable [IsAdicComplete (Ideal.span {(p : A)}) A]

private lemma exists_liftPerfectFun (f : R →+* A ⧸ Ideal.span {(p : A)}) (x : 𝕎 R) :
    ∃ L : A, ∀ m : ℕ, (p : A) ^ (m + 1) ∣ L - liftPerfectApprox f m x := by
  obtain ⟨L, hL⟩ := TauCeti.exists_forall_pow_dvd_sub (ι := Unit) (p : A)
    (fun n _ ↦ liftPerfectApprox f (n - 1) x) fun
      | 0, _ => by simp
      | m + 1, _ => pow_dvd_liftPerfectApprox_succ_sub f m x
  exact ⟨L (), fun m ↦ hL (m + 1) ()⟩

/-- Universal Lazard–Illusie Witt ring homomorphism `WittVector p R →+* A` lifting a ring
homomorphism `f : R →+* A ⧸ Ideal.span {(p : A)}` from a perfect commutative ring `R` of prime
characteristic `p` into a `p`-adically complete commutative ring `A`. -/
noncomputable def liftPerfect (f : R →+* A ⧸ Ideal.span {(p : A)}) : 𝕎 R →+* A where
  toFun x := (exists_liftPerfectFun f x).choose
  map_zero' := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    have h2 : (p : A) ^ (m + 1) ∣ liftPerfectApprox f m 0 := by
      simpa [liftPerfectApprox] using pow_dvd_liftSection_op f m (u := 0) (by simp)
    simpa using dvd_add ((exists_liftPerfectFun f 0).choose_spec m) h2
  map_one' := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    have h2 : (p : A) ^ (m + 1) ∣ liftPerfectApprox f m 1 - 1 := by
      simpa [liftPerfectApprox] using pow_dvd_liftSection_op f m (u := 1) (by simp)
    simpa using dvd_add ((exists_liftPerfectFun f 1).choose_spec m) h2
  map_add' x y := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    obtain ⟨c₁, hc₁⟩ := (exists_liftPerfectFun f (x + y)).choose_spec m
    obtain ⟨c₂, hc₂⟩ := (exists_liftPerfectFun f x).choose_spec m
    obtain ⟨c₃, hc₃⟩ := (exists_liftPerfectFun f y).choose_spec m
    have hiter : (frobeniusEquiv p R).symm^[m] (x + y) =
        (frobeniusEquiv p R).symm^[m] x + (frobeniusEquiv p R).symm^[m] y :=
      iterate_map_add (frobeniusEquiv p R).symm m x y
    obtain ⟨c₄, hc₄⟩ : (p : A) ^ (m + 1) ∣
        liftPerfectApprox f m (x + y) - (liftPerfectApprox f m x + liftPerfectApprox f m y) := by
      rw [liftPerfectApprox, liftPerfectApprox, liftPerfectApprox, ← map_add (ghostComponent m)]
      exact pow_dvd_liftSection_op f m
        (by rw [hiter, map_add, map_add, map_mk_liftSection, map_mk_liftSection])
    exact ⟨c₁ + c₄ - c₂ - c₃, by linear_combination hc₁ + hc₄ - hc₂ - hc₃⟩
  map_mul' x y := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    set Ly := (exists_liftPerfectFun f y).choose
    obtain ⟨c₁, hc₁⟩ := (exists_liftPerfectFun f (x * y)).choose_spec m
    obtain ⟨c₂, hc₂⟩ := (exists_liftPerfectFun f x).choose_spec m
    obtain ⟨c₃, hc₃⟩ := (exists_liftPerfectFun f y).choose_spec m
    have hiter : (frobeniusEquiv p R).symm^[m] (x * y) =
        (frobeniusEquiv p R).symm^[m] x * (frobeniusEquiv p R).symm^[m] y :=
      iterate_map_mul (frobeniusEquiv p R).symm m x y
    obtain ⟨c₄, hc₄⟩ : (p : A) ^ (m + 1) ∣
        liftPerfectApprox f m (x * y) - liftPerfectApprox f m x * liftPerfectApprox f m y := by
      rw [liftPerfectApprox, liftPerfectApprox, liftPerfectApprox, ← map_mul (ghostComponent m)]
      exact pow_dvd_liftSection_op f m
        (by rw [hiter, map_mul, map_mul, map_mk_liftSection, map_mk_liftSection])
    exact ⟨c₁ + c₄ - c₂ * Ly - liftPerfectApprox f m x * c₃,
      by linear_combination hc₁ + hc₄ - hc₂ * Ly - liftPerfectApprox f m x * hc₃⟩

/-- Reducing `WittVector.liftPerfect f x` modulo `p` recovers `f (x.coeff 0)`. -/
@[simp, grind =] theorem mk_liftPerfect (f : R →+* A ⧸ Ideal.span {(p : A)}) (x : 𝕎 R) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (liftPerfect f x) = f (x.coeff 0) := by
  have h0 : (p : A) ∣ liftPerfect f x - liftPerfectApprox f 0 x := by
    simpa [pow_one] using (show (p : A) ^ 1 ∣ liftPerfect f x - liftPerfectApprox f 0 x from
      (exists_liftPerfectFun f x).choose_spec 0)
  have happrox : liftPerfectApprox f 0 x = (f (x.coeff 0)).out := by
    simp [liftPerfectApprox, liftSection, ghostComponent_apply]
  rw [happrox] at h0
  rwa [← sub_eq_zero, ← Ideal.Quotient.mk_out (f (x.coeff 0)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Uniqueness of the universal Witt lift: any ring homomorphism `g : WittVector p R →+* A` into a
`p`-adically complete ring `A` satisfying `mk (g x) = f (x.coeff 0)` equals `liftPerfect f`. -/
theorem liftPerfect_unique {f : R →+* A ⧸ Ideal.span {(p : A)}} {g : 𝕎 R →+* A}
    (hg : ∀ x : 𝕎 R, Ideal.Quotient.mk (Ideal.span {(p : A)}) (g x) = f (x.coeff 0)) :
    g = liftPerfect f := by
  ext x
  refine eq_of_forall_pow_succ_dvd_sub p fun m ↦ ?_
  let Im1 : Ideal A := Ideal.span {(p : A)} ^ (m + 1)
  let π : A →+* A ⧸ Im1 := Ideal.Quotient.mk Im1
  have hp_nil : IsNilpotent (p : A ⧸ Im1) := ⟨m + 1, by
    rw [← map_natCast π, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (m + 1)⟩
  have heq : π.comp g = π.comp (liftPerfect f) := by
    refine eq_of_apply_teichmuller_eq _ _ hp_nil fun r ↦ ?_
    simp only [RingHom.comp_apply, π, Ideal.Quotient.eq, Im1, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    let z : R := (_root_.frobeniusEquiv R p).symm^[m + 1] r
    have htr : teichmuller p r = teichmuller p z ^ p ^ (m + 1) := by
      rw [← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow R p r (m + 1)]
    rw [htr, map_pow, map_pow]
    have hmod : (p : A) ∣ g (teichmuller p z) - liftPerfect f (teichmuller p z) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hg,
        mk_liftPerfect, sub_self]
    exact (pow_dvd_pow (p : A) (Nat.le_succ (m + 1))).trans
      (pow_succ_dvd_pow_prime_pow_sub hmod (m + 1))
  simpa only [RingHom.comp_apply, π, Ideal.Quotient.eq, Im1, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] using RingHom.congr_fun heq x

/-- Taking the mod-`p` reduction of `WittVector.liftPerfect f` recovers `f`. -/
@[simp, grind =] theorem modPRingHom_liftPerfect (f : R →+* A ⧸ Ideal.span {(p : A)}) :
    modPRingHom (liftPerfect f) = f := by
  ext r; rw [modPRingHom_teichmuller, mk_liftPerfect, teichmuller_coeff_zero]

/-- Lifting the mod-`p` reduction `WittVector.modPRingHom g` recovers `g`. -/
@[simp, grind =] theorem liftPerfect_modPRingHom (g : 𝕎 R →+* A) :
    liftPerfect (modPRingHom g) = g :=
  (liftPerfect_unique fun x ↦ (modPRingHom_apply_coeff_zero g x).symm).symm

/-- Canonical universal adjunction bijection
`(WittVector p R →+* A) ≃ (R →+* A ⧸ Ideal.span {(p : A)})` for a perfect commutative ring `R` of
characteristic `p` and a `p`-adically complete commutative ring `A`. -/
@[expose] noncomputable def liftPerfectEquiv :
    (𝕎 R →+* A) ≃ (R →+* A ⧸ Ideal.span {(p : A)}) where
  toFun := modPRingHom
  invFun := liftPerfect
  left_inv := liftPerfect_modPRingHom
  right_inv := modPRingHom_liftPerfect

/-- Definitional unfolding of `WittVector.liftPerfectEquiv`. -/
theorem liftPerfectEquiv_def :
    liftPerfectEquiv (p := p) (R := R) (A := A) =
      ⟨modPRingHom, liftPerfect, liftPerfect_modPRingHom, modPRingHom_liftPerfect⟩ := rfl

/-- Applying `WittVector.liftPerfectEquiv` returns `WittVector.modPRingHom`. -/
@[simp, grind =] theorem liftPerfectEquiv_apply (g : 𝕎 R →+* A) :
    liftPerfectEquiv g = modPRingHom g := rfl

/-- Applying `(WittVector.liftPerfectEquiv).symm` returns `WittVector.liftPerfect`. -/
@[simp, grind =] theorem liftPerfectEquiv_symm_apply (f : R →+* A ⧸ Ideal.span {(p : A)}) :
    liftPerfectEquiv.symm f = liftPerfect f := rfl

/-- Unique multiplicative Teichmüller section `R →* A` lifting `f : R →+* A ⧸ Ideal.span {(p : A)}`
for a perfect commutative ring `R` of characteristic `p` and `p`-adically complete ring `A`. -/
@[expose] noncomputable def teichmullerLift (f : R →+* A ⧸ Ideal.span {(p : A)}) : R →* A :=
  (liftPerfect f).toMonoidHom.comp (teichmuller p)

/-- Definitional unfolding of `WittVector.teichmullerLift`. -/
theorem teichmullerLift_def (f : R →+* A ⧸ Ideal.span {(p : A)}) :
    teichmullerLift f = (liftPerfect f).toMonoidHom.comp (teichmuller p) := rfl

/-- Evaluating `WittVector.liftPerfect f` at `teichmuller p r` equals
`WittVector.teichmullerLift f r`. -/
@[simp, grind =] theorem liftPerfect_teichmuller (f : R →+* A ⧸ Ideal.span {(p : A)}) (r : R) :
    liftPerfect f (teichmuller p r) = teichmullerLift f r := rfl

/-- The multiplicative Teichmüller lift sends `0` to `0`. -/
@[simp, grind =] theorem teichmullerLift_zero (f : R →+* A ⧸ Ideal.span {(p : A)}) :
    teichmullerLift f 0 = 0 := by
  rw [teichmullerLift_def, MonoidHom.comp_apply, teichmuller_zero, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, map_zero]

/-- Reducing `WittVector.teichmullerLift f r` modulo `p` recovers `f r`. -/
@[simp, grind =] theorem mk_teichmullerLift (f : R →+* A ⧸ Ideal.span {(p : A)}) (r : R) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (teichmullerLift f r) = f r := by
  rw [← liftPerfect_teichmuller, mk_liftPerfect, teichmuller_coeff_zero]

/-- Uniqueness of the multiplicative Teichmüller lift: any multiplicative monoid homomorphism
`τ : R →* A` lifting `f : R →+* A ⧸ Ideal.span {(p : A)}` modulo `p` coincides with
`WittVector.teichmullerLift f`. -/
theorem teichmullerLift_unique {f : R →+* A ⧸ Ideal.span {(p : A)}} (τ : R →* A)
    (hτ : ∀ r : R, Ideal.Quotient.mk (Ideal.span {(p : A)}) (τ r) = f r) :
    τ = teichmullerLift f := by
  ext r
  refine eq_of_forall_pow_succ_dvd_sub p fun m ↦ ?_
  let z : R := (_root_.frobeniusEquiv R p).symm^[m] r
  have hmod : (p : A) ∣ τ z - teichmullerLift f z := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hτ,
      mk_teichmullerLift, sub_self]
  rw [← iterate_frobeniusEquiv_symm_pow_p_pow R p r m, map_pow, map_pow]
  exact pow_succ_dvd_pow_prime_pow_sub hmod m

/-- Frobenius equivariance of `WittVector.liftPerfect`: lifting `f.comp (_root_.frobenius R p)`
equals `(liftPerfect f).comp WittVector.frobenius`. -/
theorem liftPerfect_comp_frobenius (f : R →+* A ⧸ Ideal.span {(p : A)}) :
    liftPerfect (f.comp (_root_.frobenius R p)) = (liftPerfect f).comp frobenius :=
  (liftPerfect_unique fun x ↦ by
    rw [RingHom.comp_apply, mk_liftPerfect, coeff_frobenius_charP, RingHom.comp_apply,
      frobenius_def]).symm

/-- Precomposition functoriality of `WittVector.liftPerfect` along a ring homomorphism
`h : R' →+* R` between perfect commutative rings of characteristic `p`. -/
theorem liftPerfect_comp_map {R' : Type*} [CommRing R'] [CharP R' p] [PerfectRing R' p]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (h : R' →+* R) :
    liftPerfect (f.comp h) = (liftPerfect f).comp (map h) :=
  (liftPerfect_unique fun x ↦ by
    rw [RingHom.comp_apply, mk_liftPerfect, map_coeff, RingHom.comp_apply]).symm

/-- Postcomposition functoriality of `WittVector.liftPerfect` along a ring homomorphism
`ψ : A →+* B` between `p`-adically complete commutative rings. -/
theorem comp_liftPerfect {B : Type*} [CommRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (ψ : A →+* B) (f : R →+* A ⧸ Ideal.span {(p : A)})
    (hψ : Ideal.span {(p : A)} ≤ Ideal.comap ψ (Ideal.span {(p : B)}) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact Ideal.mem_span_singleton_self _) :
    ψ.comp (liftPerfect f) =
      liftPerfect ((Ideal.quotientMap (Ideal.span {(p : B)}) ψ hψ).comp f) :=
  liftPerfect_unique fun x ↦ by
    rw [RingHom.comp_apply, ← Ideal.quotientMap_mk (H := hψ), mk_liftPerfect, RingHom.comp_apply]

end Complete

/-- Specialization of `WittVector.liftPerfect` to a target commutative ring `S` in which `(p : S)`
is nilpotent. -/
@[expose] noncomputable def liftOfIsNilpotent {S : Type*} [CommRing S] (hp : IsNilpotent (p : S))
    (f : R →+* S ⧸ Ideal.span {(p : S)}) : 𝕎 R →+* S :=
  let _ := IsAdicComplete.span_singleton_of_isNilpotent hp
  liftPerfect f

/-- Definitional unfolding of `WittVector.liftOfIsNilpotent`. -/
theorem liftOfIsNilpotent_def {S : Type*} [CommRing S] (hp : IsNilpotent (p : S))
    (f : R →+* S ⧸ Ideal.span {(p : S)}) :
    liftOfIsNilpotent hp f =
      @liftPerfect p _ R S _ _ _ _ (IsAdicComplete.span_singleton_of_isNilpotent hp) f :=
  rfl

/-- Reducing `WittVector.liftOfIsNilpotent hp f x` modulo `p` recovers `f (x.coeff 0)`. -/
@[simp, grind =] theorem mk_liftOfIsNilpotent {S : Type*} [CommRing S] (hp : IsNilpotent (p : S))
    (f : R →+* S ⧸ Ideal.span {(p : S)}) (x : 𝕎 R) :
    Ideal.Quotient.mk (Ideal.span {(p : S)}) (liftOfIsNilpotent hp f x) = f (x.coeff 0) := by
  let _ := IsAdicComplete.span_singleton_of_isNilpotent hp
  exact mk_liftPerfect f x

/-- Specialization of `WittVector.liftPerfectEquiv` to a target commutative ring `S` in which
`(p : S)` is nilpotent. -/
@[expose] noncomputable def liftOfIsNilpotentEquiv {S : Type*} [CommRing S]
    (hp : IsNilpotent (p : S)) : (𝕎 R →+* S) ≃ (R →+* S ⧸ Ideal.span {(p : S)}) :=
  let _ := IsAdicComplete.span_singleton_of_isNilpotent hp
  liftPerfectEquiv

/-- Definitional unfolding of `WittVector.liftOfIsNilpotentEquiv`. -/
theorem liftOfIsNilpotentEquiv_def {S : Type*} [CommRing S] (hp : IsNilpotent (p : S)) :
    liftOfIsNilpotentEquiv (R := R) hp =
      @liftPerfectEquiv p _ R S _ _ _ _ (IsAdicComplete.span_singleton_of_isNilpotent hp) := rfl

/-- Applying `WittVector.liftOfIsNilpotentEquiv hp` returns `WittVector.modPRingHom`. -/
@[simp, grind =] theorem liftOfIsNilpotentEquiv_apply {S : Type*} [CommRing S]
    (hp : IsNilpotent (p : S)) (g : 𝕎 R →+* S) :
    liftOfIsNilpotentEquiv hp g = modPRingHom g := rfl

/-- Applying `(WittVector.liftOfIsNilpotentEquiv hp).symm` returns
`WittVector.liftOfIsNilpotent hp`. -/
@[simp, grind =] theorem liftOfIsNilpotentEquiv_symm_apply {S : Type*} [CommRing S]
    (hp : IsNilpotent (p : S)) (f : R →+* S ⧸ Ideal.span {(p : S)}) :
    (liftOfIsNilpotentEquiv hp).symm f = liftOfIsNilpotent hp f := rfl

end Approx

end LiftPerfectHelpers

/-! ### 3. Serre's Structure Theorem for Strict Quotients -/

/-- Serre's structure theorem for a `p`-adically complete, `p`-torsion-free commutative ring `A`
equipped with a surjective ring homomorphism `q : A →+* R` onto a perfect commutative ring `R` of
characteristic `p` with `RingHom.ker q = Ideal.span {(p : A)}`: the universal Witt lift gives a
canonical ring isomorphism `WittVector p R ≃+* A` lifting `q`. -/
noncomputable def ringEquivOfStrictQuotient {p : ℕ} [hp : Fact p.Prime] {A R : Type*}
    [CommRing A] [CommRing R] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hreg : IsSMulRegular A (p : A)) [CharP R p] [PerfectRing R p]
    (q : A →+* R) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q = Ideal.span {(p : A)}) : WittVector p R ≃+* A := by
  let qEquiv : A ⧸ Ideal.span {(p : A)} ≃+* R :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  let Φ : WittVector p R →+* A := liftPerfect qEquiv.symm.toRingHom
  have hΦ : ∀ x : WittVector p R, q (Φ x) = x.coeff 0 := fun x ↦ by
    change qEquiv (Ideal.Quotient.mk (Ideal.span {(p : A)}) (Φ x)) = x.coeff 0
    rw [mk_liftPerfect, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, qEquiv.apply_symm_apply]
  refine RingEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx0
    by_contra hx
    have hex : ∃ n, x.coeff n ≠ 0 := by
      by_contra! hall; exact hx (ext fun n ↦ by rw [hall n, zero_coeff])
    classical
    let m := Nat.find hex
    have hm_ne : x.coeff m ≠ 0 := Nat.find_spec hex
    have hmem : x ∈ Ideal.span {((p : WittVector p R) ^ m)} :=
      (mem_span_p_pow_iff_le_coeff_eq_zero x m).mpr fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    have hy0 : y.coeff 0 ^ p ^ m = x.coeff m := by
      have hc : x.coeff m = (y * (p : WittVector p R) ^ m).coeff (0 + m) := by
        rw [zero_add, mul_comm, ← hy]
      rwa [mul_pow_charP_coeff_succ, eq_comm] at hc
    have hΦy : Φ y = 0 := (hreg.pow m) <| by
      change (p : A) ^ m * Φ y = (p : A) ^ m * 0
      rw [mul_zero, ← map_natCast Φ, ← map_pow, ← map_mul, ← hy, hx0]
    rw [← hΦ y, hΦy, map_zero, zero_pow (pow_ne_zero m hp.out.ne_zero)] at hy0
    exact hm_ne hy0.symm
  · intro a
    have hstep : ∀ b : A, ∃ b' : A, b - Φ (teichmuller p (q b)) = (p : A) * b' := fun b ↦ by
      have hker : b - Φ (teichmuller p (q b)) ∈ RingHom.ker q := by
        rw [RingHom.mem_ker, map_sub, hΦ, teichmuller_coeff_zero, sub_self]
      rwa [hq_ker, Ideal.mem_span_singleton] at hker
    choose next hnext using hstep
    let seq : ℕ → A := fun n ↦ next^[n] a
    let c : ℕ → R := fun n ↦ q (seq n)
    have hsum : ∀ m : ℕ, a - ∑ i ∈ Finset.range m, Φ (teichmuller p (c i)) * (p : A) ^ i =
        (p : A) ^ m * seq m := fun m ↦ by
      induction m with
      | zero => simp [seq]
      | succ m ih =>
        have hsn : seq (m + 1) = next (seq m) := Function.iterate_succ_apply' next m a
        rw [Finset.sum_range_succ, ← sub_sub, ih, hsn]
        linear_combination (p : A) ^ m * hnext (seq m)
    let x : WittVector p R := ofTeichmullerCoeff c
    refine ⟨x, eq_of_forall_pow_succ_dvd_sub p fun m ↦ ?_⟩
    obtain ⟨w, hw⟩ := pow_dvd_sub_sum_teichmullerCoeff x m
    have hΦw : (p : A) ^ (m + 1) ∣
        Φ x - ∑ i ∈ Finset.range (m + 1), Φ (teichmuller p (c i)) * (p : A) ^ i := by
      refine ⟨Φ w, ?_⟩
      have hmap := congrArg Φ hw
      rw [map_sub, map_sum, map_mul, map_pow, map_natCast] at hmap
      rw [Nat.range_succ_eq_Iic]
      simpa only [map_mul, map_pow, map_natCast, teichmullerCoeff_ofTeichmullerCoeff, x] using hmap
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hΦw ⟨seq (m + 1), hsum (m + 1)⟩

/-- Evaluating `q` on `WittVector.ringEquivOfStrictQuotient` recovers the zeroth Witt coordinate. -/
@[simp, grind =] theorem q_ringEquivOfStrictQuotient {p : ℕ} [Fact p.Prime] {A R : Type*}
    [CommRing A] [CommRing R] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hreg : IsSMulRegular A (p : A)) [CharP R p] [PerfectRing R p]
    (q : A →+* R) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q = Ideal.span {(p : A)}) (x : WittVector p R) :
    q (ringEquivOfStrictQuotient hreg q hq_surj hq_ker x) = x.coeff 0 := by
  let qEquiv : A ⧸ Ideal.span {(p : A)} ≃+* R :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  change qEquiv (Ideal.Quotient.mk (Ideal.span {(p : A)}) (liftPerfect qEquiv.symm.toRingHom x)) =
    x.coeff 0
  rw [mk_liftPerfect, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, qEquiv.apply_symm_apply]

end WittVector

/-! ### 4. Strict `p`-Rings, Morphism Equivalence, and Unique Frobenius Automorphism -/

/-- A commutative ring `A` is a *strict `p`-ring* at a prime `p` (Serre, *Local Fields*, II.§5) if
`A` is `p`-adically complete (`IsAdicComplete (Ideal.span {(p : A)}) A`), multiplication by `p` is
injective on `A` (`IsSMulRegular A (p : A)`), and the residue quotient `A ⧸ Ideal.span {(p : A)}`
has bijective `p`-th power map (`PerfectRing (A ⧸ Ideal.span {(p : A)}) p`). -/
class IsStrictPRing (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] : Prop where
  /-- `A` is Hausdorff and precomplete for the principal ideal generated by `p`. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(p : A)}) A
  /-- Multiplication by `p` is injective on `A`. -/
  isSMulRegular_p : IsSMulRegular A (p : A)
  /-- The `p`-th power map on `A ⧸ Ideal.span {(p : A)}` is bijective. -/
  perfectRing_quotient : PerfectRing (A ⧸ Ideal.span {(p : A)}) p

attribute [instance] IsStrictPRing.isAdicComplete IsStrictPRing.perfectRing_quotient

/-- Unfolded characterization of `IsStrictPRing p A`. -/
theorem isStrictPRing_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    IsStrictPRing p A ↔ IsAdicComplete (Ideal.span {(p : A)}) A ∧ IsSMulRegular A (p : A) ∧
      PerfectRing (A ⧸ Ideal.span {(p : A)}) p :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `IsStrictPRing p A` by `p`-adic completeness, `p`-regularity, and
perfection of the mod-`p` quotient. -/
@[simp, grind =] theorem isStrictPRing_iff {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] :
    IsStrictPRing p A ↔ IsAdicComplete (Ideal.span {(p : A)}) A ∧ IsSMulRegular A (p : A) ∧
      PerfectRing (A ⧸ Ideal.span {(p : A)}) p :=
  isStrictPRing_def p A

private lemma isStrictPRing_of_ringEquiv {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) (hA : IsStrictPRing p A) : IsStrictPRing p B := by
  have hmap : Ideal.map (e : A →+* B) (Ideal.span {(p : A)}) = Ideal.span {(p : B)} := by
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, map_natCast]
  have hcomp : IsAdicComplete (Ideal.span {(p : B)}) B := by
    rw [← hmap]
    exact (IsAdicComplete.congr_ringEquiv (I := Ideal.span {(p : A)}) (e := e)).mpr
      hA.isAdicComplete
  have hreg : IsSMulRegular B (p : B) := fun x y hxy ↦ e.symm.injective <| hA.isSMulRegular_p <| by
    have hxy' : (p : B) * x = (p : B) * y := hxy
    simpa only [smul_eq_mul, map_mul, map_natCast] using congrArg e.symm hxy'
  have := hA.perfectRing_quotient
  exact ⟨hcomp, hreg,
    PaperLib.RingEquiv.perfectRing
      (Ideal.quotientEquiv (Ideal.span {(p : A)}) (Ideal.span {(p : B)}) e hmap.symm) p⟩

/-- Ring isomorphisms preserve and reflect `IsStrictPRing`. -/
theorem RingEquiv.isStrictPRing_iff {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) : IsStrictPRing p A ↔ IsStrictPRing p B :=
  ⟨isStrictPRing_of_ringEquiv e, isStrictPRing_of_ringEquiv e.symm⟩

/-- For every perfect commutative ring `R` of prime characteristic `p`, `WittVector p R` is a
strict `p`-ring. -/
instance WittVector.instIsStrictPRing {p : ℕ} [Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] [PerfectRing R p] : IsStrictPRing p (WittVector p R) where
  isAdicComplete := inferInstance
  isSMulRegular_p x y hxy := by
    refine sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero (x - y) ?_)
    have h : (p : WittVector p R) * x = (p : WittVector p R) * y := hxy
    linear_combination h
  perfectRing_quotient :=
    PaperLib.RingEquiv.perfectRing (WittVector.quotientPEquiv (p := p) (k := R)).symm p

/-- The ring of `p`-adic integers `ℤ_[p]` is a strict `p`-ring. -/
instance PadicInt.instIsStrictPRing (p : ℕ) [Fact p.Prime] : IsStrictPRing p ℤ_[p] :=
  (RingEquiv.isStrictPRing_iff (WittVector.equiv p)).mp inferInstance

namespace IsStrictPRing

/-- Every subsingleton commutative ring is vacuously a strict `p`-ring. -/
instance (priority := low) instOfSubsingleton (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Subsingleton A] : IsStrictPRing p A where
  isAdicComplete := inferInstance
  isSMulRegular_p _ _ _ := Subsingleton.elim _ _
  perfectRing_quotient := PaperLib.Subsingleton.instPerfectRing p

private lemma nontrivial_quotient_of_isAdicComplete (p : ℕ) {B : Type*} [CommRing B]
    [Nontrivial B] [IsAdicComplete (Ideal.span {(p : B)}) B] :
    Nontrivial (B ⧸ Ideal.span {(p : B)}) :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self (p : B))
      (Ideal.span_singleton_eq_top.mp htop)

/-- For any nontrivial strict `p`-ring `A`, the residue quotient `A ⧸ Ideal.span {(p : A)}` is
nontrivial. -/
instance instNontrivialQuotient {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A]
    [IsStrictPRing p A] : Nontrivial (A ⧸ Ideal.span {(p : A)}) :=
  nontrivial_quotient_of_isAdicComplete p

/-- For any nontrivial strict `p`-ring `A`, the residue quotient `A ⧸ Ideal.span {(p : A)}`
automatically has prime characteristic `p`. -/
instance instCharPQuotient {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A]
    [IsStrictPRing p A] : CharP (A ⧸ Ideal.span {(p : A)}) p :=
  CharP.quotient A p (IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self (p : A)))

/-- Serre's canonical structure isomorphism `WittVector p (A ⧸ Ideal.span {(p : A)}) ≃+* A` for any
strict `p`-ring `A` (valid unconditionally whether `A` is nontrivial or the zero ring). -/
noncomputable def wittRingEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : WittVector p (A ⧸ Ideal.span {(p : A)}) ≃+* A := by
  classical
  exact if hA : Subsingleton A then
    have hW : Subsingleton (WittVector p (A ⧸ Ideal.span {(p : A)})) :=
      ⟨fun x y ↦ WittVector.ext fun n ↦ Subsingleton.elim _ _⟩
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ hW.elim _ _,
      right_inv := fun _ ↦ hA.elim _ _, map_mul' := fun _ _ ↦ hA.elim _ _,
      map_add' := fun _ _ ↦ hA.elim _ _ }
  else
    let _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    WittVector.ringEquivOfStrictQuotient (IsStrictPRing.isSMulRegular_p (p := p) (A := A))
      (Ideal.Quotient.mk (Ideal.span {(p : A)})) Ideal.Quotient.mk_surjective
      (Ideal.mk_ker (I := Ideal.span {(p : A)}))

/-- Reducing `IsStrictPRing.wittRingEquiv p A x` modulo `p` recovers `x.coeff 0`. -/
@[simp, grind =] theorem mk_wittRingEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (x : WittVector p (A ⧸ Ideal.span {(p : A)})) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (wittRingEquiv p A x) = x.coeff 0 := by
  classical
  unfold wittRingEquiv
  split_ifs with hA
  · exact Subsingleton.elim _ _
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    exact WittVector.q_ringEquivOfStrictQuotient _ _ _ _ x

/-- The zeroth Witt coordinate of `(IsStrictPRing.wittRingEquiv p A).symm a` is the mod-`p`
residue of `a`. -/
@[simp, grind =] theorem coeff_zero_wittRingEquiv_symm (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [IsStrictPRing p A] (a : A) :
    ((wittRingEquiv p A).symm a).coeff 0 = Ideal.Quotient.mk (Ideal.span {(p : A)}) a := by
  rw [← mk_wittRingEquiv, RingEquiv.apply_symm_apply]

private def quotMap (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) :
    A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)} :=
  Ideal.quotientMap (I := Ideal.span {(p : A)}) (Ideal.span {(p : B)}) g <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _

/-- Canonical bijection `(A →+* B) ≃ (A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)})`
induced by reduction modulo `p`, for any strict `p`-ring `A` and any `p`-adically complete
commutative ring `B`. -/
noncomputable def homEquiv (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [IsStrictPRing p A] [IsAdicComplete (Ideal.span {(p : B)}) B] :
    (A →+* B) ≃ (A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)}) := by
  classical
  exact if hA : Subsingleton A then
    if hB : Subsingleton B then
      ⟨quotMap p, fun _ ↦
        { toFun := fun _ ↦ 0
          map_zero' := rfl
          map_one' := hB.elim _ _
          map_add' := fun _ _ ↦ hB.elim _ _
          map_mul' := fun _ _ ↦ hB.elim _ _ },
        fun _ ↦ RingHom.ext fun _ ↦ hB.elim _ _, fun _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
    else
      let _ : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
      let _ : Nontrivial (B ⧸ Ideal.span {(p : B)}) := nontrivial_quotient_of_isAdicComplete p
      have hno (fbar : A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)}) : False :=
        zero_ne_one (α := B ⧸ Ideal.span {(p : B)}) <| by
          rw [← map_zero fbar, ← map_one fbar, Subsingleton.elim (0 : A ⧸ Ideal.span {(p : A)}) 1]
      ⟨quotMap p, fun fbar ↦ (hno fbar).elim,
        fun g ↦ (zero_ne_one (α := B) (by rw [← map_zero g, ← map_one g, hA.elim 0 1])).elim,
        fun fbar ↦ (hno fbar).elim⟩
  else
    let _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    { toFun := quotMap p
      invFun := fun fbar ↦
        (WittVector.liftPerfect fbar).comp (wittRingEquiv p A).symm.toRingHom
      left_inv := fun g ↦ by
        have hg_comp :
            g.comp (wittRingEquiv p A).toRingHom = WittVector.liftPerfect (quotMap p g) :=
          WittVector.liftPerfect_unique fun x ↦ by
            change quotMap p g (Ideal.Quotient.mk _ (wittRingEquiv p A x)) = quotMap p g (x.coeff 0)
            rw [mk_wittRingEquiv]
        ext a
        have ha := RingHom.congr_fun hg_comp ((wittRingEquiv p A).symm a)
        simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply] using ha.symm
      right_inv := fun fbar ↦ Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
        change Ideal.Quotient.mk _ (WittVector.liftPerfect fbar ((wittRingEquiv p A).symm a)) =
          fbar (Ideal.Quotient.mk _ a)
        rw [WittVector.mk_liftPerfect, coeff_zero_wittRingEquiv_symm] }

/-- Evaluating `IsStrictPRing.homEquiv p A B g` on a mod-`p` residue class returns the mod-`p`
residue of `g a`. -/
@[simp, grind =] theorem homEquiv_apply_mk (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [IsStrictPRing p A] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (g : A →+* B) (a : A) :
    homEquiv p A B g (Ideal.Quotient.mk (Ideal.span {(p : A)}) a) =
      Ideal.Quotient.mk (Ideal.span {(p : B)}) (g a) := by
  classical
  unfold homEquiv
  split_ifs <;> rfl

/-- Reducing `(IsStrictPRing.homEquiv p A B).symm f a` modulo `p` recovers `f` applied to the
mod-`p` residue of `a`. -/
@[simp, grind =] theorem mk_homEquiv_symm_apply (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [IsStrictPRing p A] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (f : A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)}) (a : A) :
    Ideal.Quotient.mk (Ideal.span {(p : B)}) ((homEquiv p A B).symm f a) =
      f (Ideal.Quotient.mk (Ideal.span {(p : A)}) a) := by
  rw [← homEquiv_apply_mk p ((homEquiv p A B).symm f) a, Equiv.apply_symm_apply]

private noncomputable def quotFrobeniusEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : (A ⧸ Ideal.span {(p : A)}) ≃+* (A ⧸ Ideal.span {(p : A)}) :=
  RingEquiv.ofBijective
    ({ toFun := fun y ↦ y ^ p
       map_one' := one_pow p
       map_mul' := fun x y ↦ mul_pow x y p
       map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
       map_add' := fun x y ↦ by
         rcases subsingleton_or_nontrivial A with _ | _
         · exact Subsingleton.elim _ _
         · exact map_add (_root_.frobenius (A ⧸ Ideal.span {(p : A)}) p) x y } :
      (A ⧸ Ideal.span {(p : A)}) →+* (A ⧸ Ideal.span {(p : A)}))
    PerfectRing.bijective_frobenius

private lemma quotFrobeniusEquiv_apply (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (y : A ⧸ Ideal.span {(p : A)}) : quotFrobeniusEquiv p A y = y ^ p := rfl

/-- The unique ring endomorphism of a strict `p`-ring `A` lifting the `p`-th power map modulo
`p A`. -/
noncomputable def frobeniusLift (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : A →+* A :=
  (homEquiv p A A).symm (quotFrobeniusEquiv p A).toRingHom

/-- `IsStrictPRing.frobeniusLift p A` is the lift via `IsStrictPRing.homEquiv` of the `p`-th power
endomorphism on `A ⧸ Ideal.span {(p : A)}`. -/
theorem frobeniusLift_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsStrictPRing p A] :
    ∃ e : (A ⧸ Ideal.span {(p : A)}) →+* (A ⧸ Ideal.span {(p : A)}),
      (∀ y, e y = y ^ p) ∧ frobeniusLift p A = (homEquiv p A A).symm e :=
  ⟨(quotFrobeniusEquiv p A).toRingHom, fun _ ↦ rfl, rfl⟩

/-- The unique Frobenius lift `IsStrictPRing.frobeniusLift p A` satisfies
`(p : A) ∣ frobeniusLift p A a - a ^ p` for every `a : A`. -/
theorem dvd_frobeniusLift_sub_pow (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (a : A) : (p : A) ∣ frobeniusLift p A a - a ^ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
    frobeniusLift, mk_homEquiv_symm_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    quotFrobeniusEquiv_apply, sub_self]

/-- Uniqueness of the Frobenius lift on a strict `p`-ring `A`: any ring endomorphism `σ : A →+* A`
satisfying `(p : A) ∣ σ a - a ^ p` for all `a : A` equals `IsStrictPRing.frobeniusLift p A`. -/
theorem eq_frobeniusLift_of_dvd_sub_pow {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [IsStrictPRing p A] (σ : A →+* A) (hσ : ∀ a : A, (p : A) ∣ σ a - a ^ p) :
    σ = frobeniusLift p A := by
  apply (homEquiv p A A).injective
  rw [frobeniusLift, Equiv.apply_symm_apply]
  refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, homEquiv_apply_mk, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, quotFrobeniusEquiv_apply, ← map_pow, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hσ a

private lemma homEquiv_comp (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsStrictPRing p A]
    (f g : A →+* A) : homEquiv p A A (f.comp g) = (homEquiv p A A f).comp (homEquiv p A A g) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp

private lemma homEquiv_id (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsStrictPRing p A] :
    homEquiv p A A (RingHom.id A) = RingHom.id _ :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp

/-- The unique Frobenius lift `IsStrictPRing.frobeniusLift p A` on a strict `p`-ring `A` upgraded
to a ring automorphism `A ≃+* A` by lifting the inverse of Frobenius on
`A ⧸ Ideal.span {(p : A)}`. -/
noncomputable def frobeniusLiftEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : A ≃+* A :=
  RingEquiv.ofRingHom (frobeniusLift p A)
    ((homEquiv p A A).symm (quotFrobeniusEquiv p A).symm.toRingHom)
    ((homEquiv p A A).injective <| by
      rw [homEquiv_comp, homEquiv_id, frobeniusLift, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        RingEquiv.toRingHom_comp_symm_toRingHom])
    ((homEquiv p A A).injective <| by
      rw [homEquiv_comp, homEquiv_id, frobeniusLift, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        RingEquiv.symm_toRingHom_comp_toRingHom])

/-- Applying `IsStrictPRing.frobeniusLiftEquiv p A` coincides with
`IsStrictPRing.frobeniusLift p A`. -/
@[simp, grind =] theorem frobeniusLiftEquiv_apply (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (a : A) : frobeniusLiftEquiv p A a = frobeniusLift p A a := by
  rfl

/-- The underlying function of `IsStrictPRing.frobeniusLiftEquiv p A` equals
`IsStrictPRing.frobeniusLift p A`. -/
@[grind =] theorem coe_frobeniusLiftEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : (frobeniusLiftEquiv p A : A → A) = frobeniusLift p A := by
  ext a; rfl

/-- Raising the mod-`p` residue of `(IsStrictPRing.frobeniusLiftEquiv p A).symm a` to the `p`-th
power recovers the mod-`p` residue of `a`. -/
@[simp, grind =] theorem mk_frobeniusLiftEquiv_symm_pow (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [IsStrictPRing p A] (a : A) :
    (Ideal.Quotient.mk (Ideal.span {(p : A)}) ((frobeniusLiftEquiv p A).symm a)) ^ p =
      Ideal.Quotient.mk (Ideal.span {(p : A)}) a := by
  have h : (p : A) ∣ frobeniusLift p A ((frobeniusLiftEquiv p A).symm a) -
      ((frobeniusLiftEquiv p A).symm a) ^ p :=
    dvd_frobeniusLift_sub_pow p A ((frobeniusLiftEquiv p A).symm a)
  rw [← frobeniusLiftEquiv_apply, RingEquiv.apply_symm_apply, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at h
  exact h.symm

/-! ### 5. Independence of the Three Strict `p`-Ring Axioms on Nontrivial Rings -/

/-- Axiom-separation witness 1 (`ℤ`): `ℤ` is `p`-torsion-free and has perfect mod-`p` quotient
`ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* ZMod p`, but is not `p`-adically complete and hence is not a strict
`p`-ring. -/
theorem not_isStrictPRing_int (p : ℕ) [hp : Fact p.Prime] :
    IsSMulRegular ℤ (p : ℤ) ∧ PerfectRing (ℤ ⧸ Ideal.span {(p : ℤ)}) p ∧
      ¬ IsAdicComplete (Ideal.span {(p : ℤ)}) ℤ ∧ ¬ IsStrictPRing p ℤ := by
  have hreg : IsSMulRegular ℤ (p : ℤ) :=
    fun a b hab ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hab
  have hperf : PerfectRing (ℤ ⧸ Ideal.span {(p : ℤ)}) p :=
    PaperLib.RingEquiv.perfectRing (Int.quotientSpanNatEquivZMod p).symm p
  have hncomp : ¬ IsAdicComplete (Ideal.span {(p : ℤ)}) ℤ := fun hcomp ↦ by
    let _ := hcomp
    have hjac := IsAdicComplete.le_jacobson (Ideal.span {(p : ℤ)})
      (Ideal.mem_span_singleton_self (p : ℤ))
    rw [Ring.mem_jacobson_iff] at hjac
    have hu : IsUnit ((1 : ℤ) + p) := by convert hjac 1 using 1; ring
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> have := hp.out.two_le <;> omega
  exact ⟨hreg, hperf, hncomp, fun hs ↦ hncomp hs.isAdicComplete⟩

/-- Axiom-separation witness 2 (`ZMod p`): `ZMod p` is `p`-adically complete (as `(p : ZMod p) = 0`)
and has perfect mod-`p` quotient, but multiplication by `p` is not injective on `ZMod p`, so
`ZMod p` is not a strict `p`-ring. -/
theorem not_isStrictPRing_zmod (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) ∧
      PerfectRing (ZMod p ⧸ Ideal.span {(p : ZMod p)}) p ∧
      ¬ IsSMulRegular (ZMod p) (p : ZMod p) ∧ ¬ IsStrictPRing p (ZMod p) := by
  have hp0 : (p : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
  have hcomp : IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) := by
    rw [hp0]; exact IsAdicComplete.span_singleton_zero
  have hperf : PerfectRing (ZMod p ⧸ Ideal.span {(p : ZMod p)}) p :=
    PaperLib.RingEquiv.perfectRing
      ((Ideal.quotEquivOfEq (by rw [hp0, Ideal.span_singleton_zero])).trans
        (RingEquiv.quotientBot (ZMod p))).symm p
  have hnreg : ¬ IsSMulRegular (ZMod p) (p : ZMod p) := fun hreg ↦
    one_ne_zero (α := ZMod p) (hreg (by simp [smul_eq_mul]))
  exact ⟨hcomp, hperf, hnreg, fun hs ↦ hnreg hs.isSMulRegular_p⟩

/-- Axiom-separation witness 3 (`PowerSeries ℤ_[p]`): the formal power series ring `ℤ_[p]⟦X⟧` is
`p`-adically complete and `p`-torsion-free, but its mod-`p` quotient is not perfect (the image of
`X` is not a `p`-th power), so `PowerSeries ℤ_[p]` is not a strict `p`-ring. -/
theorem not_isStrictPRing_powerSeries_padicInt (p : ℕ) [hp : Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : PowerSeries ℤ_[p])}) (PowerSeries ℤ_[p]) ∧
      IsSMulRegular (PowerSeries ℤ_[p]) (p : PowerSeries ℤ_[p]) ∧
      ¬ PerfectRing (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p])}) p ∧
      ¬ IsStrictPRing p (PowerSeries ℤ_[p]) := by
  have hcomp : IsAdicComplete (Ideal.span {(p : PowerSeries ℤ_[p])}) (PowerSeries ℤ_[p]) := by
    refine IsAdicComplete.span_singleton_of_mem
      (I := IsLocalRing.maximalIdeal (PowerSeries ℤ_[p])) ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hc : IsUnit ((p : PowerSeries ℤ_[p]).constantCoeff) := hu.map PowerSeries.constantCoeff
    rw [map_natCast] at hc
    have hmem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hc
  have hreg : IsSMulRegular (PowerSeries ℤ_[p]) (p : PowerSeries ℤ_[p]) := fun f g hfg ↦
    PowerSeries.ext fun n ↦ by
      have hfg' : (p : PowerSeries ℤ_[p]) * f = (p : PowerSeries ℤ_[p]) * g := hfg
      have h1 := congrArg (PowerSeries.coeff n) hfg'
      rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) h1
  have hnperf : ¬ PerfectRing (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p])}) p := by
    intro hperf
    let I : Ideal (PowerSeries ℤ_[p]) := Ideal.span {(p : PowerSeries ℤ_[p])}
    obtain ⟨y, hy⟩ := hperf.bijective_frobenius.2 (Ideal.Quotient.mk I PowerSeries.X)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : f ^ p - PowerSeries.X ∈ I := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hc1 : PowerSeries.coeff 1 (f ^ p - PowerSeries.X) =
        (p : ℤ_[p]) * PowerSeries.coeff 1 g := by
      rw [hg, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]
    rw [map_sub, PowerSeries.coeff_one_pow, PowerSeries.coeff_one_X] at hc1
    have hzmod := congrArg PadicInt.toZMod hc1
    simp only [map_sub, map_mul, map_natCast, map_one, CharP.cast_eq_zero, zero_mul,
      zero_sub, neg_eq_zero] at hzmod
    exact one_ne_zero hzmod
  exact ⟨hcomp, hreg, hnperf, fun hs ↦ hnperf hs.perfectRing_quotient⟩

end IsStrictPRing

end
