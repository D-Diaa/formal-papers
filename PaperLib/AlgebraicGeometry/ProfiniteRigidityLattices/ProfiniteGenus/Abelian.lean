module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.GrothendieckPair
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.Torsion

/-!
# Profinite Classification of Finitely Generated Abelian Groups and Abelianization Invariance

This module proves that finitely generated commutative groups are classified up to abstract group
isomorphism by their profinite completions (via homomorphism counts into cyclic prime-power groups
`ZMod (ℓ ^ k)`), and deduces that the abelianization `Abelianization G` of a finitely generated
group is a complete profinite invariant.

## Main declarations

- `CommGroup.nonempty_mulEquiv_of_profinitelyIsomorphic`,
  `CommGroup.profinitelyIsomorphic_iff_nonempty_mulEquiv`,
  `CommGroup.inProfiniteGenus_iff_nonempty_mulEquiv`: profinite classification of finitely
  generated commutative groups.
- `Group.SameFiniteQuotients.abelianization`,
  `Group.ProfinitelyIsomorphic.abelianization`,
  `Group.ProfinitelyIsomorphic.nonempty_abelianization_mulEquiv`,
  `Group.InProfiniteGenus.nonempty_abelianization_mulEquiv`: profinite invariance of
  abelianization.
-/

public section

open scoped DirectSum

namespace CommGroup

universe u v

section FGAbelianClassification

private def prodAddMonoidHomEquiv (M N P : Type*) [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] : (M × N →+ P) ≃ (M →+ P) × (N →+ P) where
  toFun f := (f.comp (.inl M N), f.comp (.inr M N))
  invFun fg := fg.1.coprod fg.2
  left_inv f := by
    ext ⟨m, n⟩
    simp only [AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
      AddMonoidHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv fg := by ext <;> simp

private def directSumAddMonoidHomEquiv {ι : Type*} [DecidableEq ι] (β : ι → Type*)
    [∀ i, AddCommGroup (β i)] (P : Type*) [AddCommGroup P] :
    ((⨁ i, β i) →+ P) ≃ (∀ i, β i →+ P) where
  toFun F i := F.comp (DirectSum.of β i)
  invFun f := DirectSum.toAddMonoid f
  left_inv F := DirectSum.addHom_ext fun i x ↦ by simp
  right_inv f := funext fun i ↦ by ext x; simp

private def monoidHomMultiplicativeEquiv {G : Type*} [Group G] {N R : Type*}
    [AddGroup N] [AddGroup R] (eqv : Additive G ≃+ N) :
    (G →* Multiplicative R) ≃ (N →+ R) where
  toFun f :=
    { toFun := fun y ↦ Multiplicative.toAdd (f (Additive.toMul (eqv.symm y)))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  invFun g :=
    { toFun := fun x ↦ Multiplicative.ofAdd (g (eqv (Additive.ofMul x)))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp

private lemma natCard_zmod_addMonoidHom (a m : ℕ) [NeZero m] :
    Nat.card (ZMod a →+ ZMod m) = Nat.gcd a m := by
  let e₁ : (ZMod a →+ ZMod m) ≃ {x : ZMod m // (a : ℤ) • x = 0} :=
    (ZMod.lift a).symm.trans
      { toFun := fun f ↦ ⟨(zmultiplesHom (ZMod m)).symm f.1, by
          have hf := f.2
          rw [← (zmultiplesHom (ZMod m)).apply_symm_apply f.1] at hf
          simpa using hf⟩
        invFun := fun x ↦ ⟨zmultiplesHom (ZMod m) x.1, by simpa using x.2⟩
        left_inv := fun f ↦ Subtype.ext ((zmultiplesHom (ZMod m)).apply_symm_apply f.1)
        right_inv := fun x ↦ Subtype.ext ((zmultiplesHom (ZMod m)).symm_apply_apply x.1) }
  let d := Nat.gcd a m
  have hm0 : m ≠ 0 := NeZero.ne m
  have hd0 : d ≠ 0 := Nat.gcd_ne_zero_right hm0
  have hdiv0 : m / d ≠ 0 := fun h0 ↦
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.gcd_dvd_right a m))
      (not_le.mpr ((Nat.div_eq_zero_iff.mp h0).resolve_left hd0))
  let : NeZero d := ⟨hd0⟩
  let : NeZero (m / d) := ⟨hdiv0⟩
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)
  have htors : ∀ x : ZMod m, (a : ℤ) • x = 0 ↔ (d : ℤ) • x = 0 := fun x ↦ by
    have hmx : (m : ℤ) • x = 0 := by simp [zsmul_eq_mul]
    refine ⟨fun hax ↦ ?_, fun hdx ↦ ?_⟩
    · have hbez : (d : ℤ) = a * Nat.gcdA a m + m * Nat.gcdB a m := Nat.gcd_eq_gcd_ab a m
      rw [hbez, add_smul, mul_comm (a : ℤ), mul_smul, hax, smul_zero,
        mul_comm (m : ℤ), mul_smul, hmx, smul_zero, add_zero]
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a m
      rw [hk, Nat.cast_mul, mul_comm, mul_smul, hdx, smul_zero]
  let e₂ : {x : ZMod m // (a : ℤ) • x = 0} ≃ AddSubgroup.torsionBy (ZMod m) (d : ℤ) :=
    { toFun := fun x ↦ ⟨x.1, (Submodule.mem_torsionBy_iff (d : ℤ) x.1).mpr ((htors x.1).mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, (htors x.1).mpr ((Submodule.mem_torsionBy_iff (d : ℤ) x.1).mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₃ : AddSubgroup.torsionBy (ZMod m) (d : ℤ) ≃+ ZMod d :=
    (AddEquiv.torsionByCongr (ZMod.ringEquivCongr hmul.symm).toAddEquiv (d : ℤ)).trans
      (TauCeti.zmodTorsionByEquiv d (m / d)).symm
  exact (Nat.card_congr (e₁.trans (e₂.trans e₃.toEquiv))).trans (Nat.card_zmod d)

private lemma gcd_prime_pow_prime_pow {q ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime) (e k : ℕ) :
    Nat.gcd (q ^ e) (ℓ ^ k) = ℓ ^ (if q = ℓ then min e k else 0) := by
  split_ifs with h
  · subst h
    refine Nat.dvd_antisymm ?_
      (Nat.dvd_gcd (pow_dvd_pow q (min_le_left e k)) (pow_dvd_pow q (min_le_right e k)))
    obtain ⟨c, hce, hgcd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q ^ e) (q ^ k))
    have hck : c ≤ k :=
      (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hgcd ▸ Nat.gcd_dvd_right (q ^ e) (q ^ k))
    exact hgcd ▸ pow_dvd_pow q (le_min hce hck)
  · rw [pow_zero]
    exact ((hq.coprime_iff_not_dvd.mpr fun hd ↦
      h ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp hd)).pow e k).gcd_eq_one

private lemma natCard_normalForm_hom_zmod_prime_pow (r : ℕ) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    Nat.card (((Fin r →₀ ℤ) × ⨁ i : ι, ZMod (p i ^ e i)) →+ ZMod (ℓ ^ k)) =
      ℓ ^ (r * k + ∑ i : ι, if p i = ℓ then min (e i) k else 0) := by
  classical
  let : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  let eFree : ((Fin r →₀ ℤ) →+ ZMod (ℓ ^ k)) ≃ (Fin r → ZMod (ℓ ^ k)) :=
    Finsupp.liftAddHom.symm.toEquiv.trans
      (Equiv.arrowCongr (Equiv.refl (Fin r)) (zmultiplesHom (ZMod (ℓ ^ k))).symm)
  let eTors := directSumAddMonoidHomEquiv (fun i ↦ ZMod (p i ^ e i)) (ZMod (ℓ ^ k))
  let eAll := (prodAddMonoidHomEquiv _ _ (ZMod (ℓ ^ k))).trans (eFree.prodCongr eTors)
  rw [Nat.card_congr eAll, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    natCard_zmod_addMonoidHom]
  have hprod : (∏ i : ι, Nat.gcd (p i ^ e i) (ℓ ^ k)) =
      ℓ ^ (∑ i : ι, if p i = ℓ then min (e i) k else 0) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦ gcd_prime_pow_prime_pow (hp i) hℓ (e i) k
  rw [hprod, ← pow_mul, mul_comm k r, ← pow_add]

private def piNeZeroExponentAddEquiv {ι : Type*} (p e : ι → ℕ) :
    (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : {i : ι // e i ≠ 0}, ZMod (p i.1 ^ e i.1)) where
  toFun f i := f i.1
  invFun g i := by classical exact if h : e i ≠ 0 then g ⟨i, h⟩ else 0
  left_inv f := funext fun i ↦ by
    classical
    by_cases h : e i ≠ 0
    · simp [h]
    · push Not at h
      have : Subsingleton (ZMod (p i ^ e i)) := by rw [h, pow_zero]; infer_instance
      exact Subsingleton.elim _ _
  right_inv g := funext fun i ↦ by simp [i.2]
  map_add' _ _ := rfl

private lemma sum_min_succ_eq {ι : Type} [Fintype ι] [DecidableEq ℕ] (p e : ι → ℕ) (ℓ k : ℕ) :
    (∑ i : ι, if p i = ℓ then min (e i) (k + 1) else 0) =
      (∑ i : ι, if p i = ℓ then min (e i) k else 0) +
        (∑ i : ι, if p i = ℓ ∧ k + 1 ≤ e i then 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

private lemma sum_tail_succ_eq {ι : Type} [Fintype ι] [DecidableEq ℕ] (p e : ι → ℕ) (ℓ k : ℕ) :
    (∑ i : ι, if p i = ℓ ∧ k + 1 ≤ e i then (1 : ℕ) else 0) =
      (∑ i : ι, if p i = ℓ ∧ k + 2 ≤ e i then 1 else 0) +
        (∑ i : ι, if p i = ℓ ∧ e i = k + 1 then 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

private lemma card_neZero_fiber_succ {ι : Type} [Fintype ι] (p e : ι → ℕ) (ℓ k : ℕ)
    [Fintype {i : {i : ι // e i ≠ 0} // (p i.1, e i.1) = (ℓ, k + 1)}] :
    Fintype.card {i : {i : ι // e i ≠ 0} // (p i.1, e i.1) = (ℓ, k + 1)} =
      ∑ i : ι, if p i = ℓ ∧ e i = k + 1 then 1 else 0 := by
  classical
  let eqv : {i : {i : ι // e i ≠ 0} // (p i.1, e i.1) = (ℓ, k + 1)} ≃
      {i : ι // p i = ℓ ∧ e i = k + 1} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, Prod.ext_iff.mp hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, by omega⟩, Prod.ext hi.1 hi.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_subtype, Finset.card_filter]

private lemma nonempty_normalForm_addEquiv_of_natCard_hom_eq
    {r₁ r₂ : ℕ} {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    {p₁ : ι₁ → ℕ} (hp₁ : ∀ i, (p₁ i).Prime) {e₁ : ι₁ → ℕ}
    {p₂ : ι₂ → ℕ} (hp₂ : ∀ j, (p₂ j).Prime) {e₂ : ι₂ → ℕ}
    (hcard : ∀ (ℓ : ℕ), ℓ.Prime → ∀ k : ℕ,
      Nat.card (((Fin r₁ →₀ ℤ) × ⨁ i : ι₁, ZMod (p₁ i ^ e₁ i)) →+ ZMod (ℓ ^ k)) =
        Nat.card (((Fin r₂ →₀ ℤ) × ⨁ j : ι₂, ZMod (p₂ j ^ e₂ j)) →+ ZMod (ℓ ^ k))) :
    Nonempty (((Fin r₁ →₀ ℤ) × ⨁ i : ι₁, ZMod (p₁ i ^ e₁ i)) ≃+
      ((Fin r₂ →₀ ℤ) × ⨁ j : ι₂, ZMod (p₂ j ^ e₂ j))) := by
  classical
  let := Fintype.ofFinite ι₁
  let := Fintype.ofFinite ι₂
  have hexp : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ k : ℕ,
      r₁ * k + (∑ i : ι₁, if p₁ i = ℓ then min (e₁ i) k else 0) =
        r₂ * k + (∑ j : ι₂, if p₂ j = ℓ then min (e₂ j) k else 0) := fun hℓ k ↦ by
    have hc := hcard _ hℓ k
    rw [natCard_normalForm_hom_zmod_prime_pow r₁ p₁ hp₁ e₁ hℓ k,
      natCard_normalForm_hom_zmod_prime_pow r₂ p₂ hp₂ e₂ hℓ k] at hc
    exact Nat.pow_right_injective hℓ.two_le hc
  obtain ⟨ℓ₀, hℓ₀_ge, hℓ₀_prime⟩ :=
    Nat.exists_infinite_primes ((∑ i : ι₁, p₁ i) + (∑ j : ι₂, p₂ j) + 1)
  have hp₁_ne : ∀ i : ι₁, p₁ i ≠ ℓ₀ := fun i hEq ↦ by
    have hle : p₁ i ≤ ∑ i', p₁ i' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hp₂_ne : ∀ j : ι₂, p₂ j ≠ ℓ₀ := fun j hEq ↦ by
    have hle : p₂ j ≤ ∑ j', p₂ j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hr : r₁ = r₂ := by simpa [hp₁_ne, hp₂_ne] using hexp hℓ₀_prime 1
  subst hr
  have hsum : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ k : ℕ,
      (∑ i : ι₁, if p₁ i = ℓ then min (e₁ i) k else 0) =
        (∑ j : ι₂, if p₂ j = ℓ then min (e₂ j) k else 0) :=
    fun hℓ k ↦ Nat.add_left_cancel (hexp hℓ k)
  have htail : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ k : ℕ,
      (∑ i : ι₁, if p₁ i = ℓ ∧ k + 1 ≤ e₁ i then (1 : ℕ) else 0) =
        (∑ j : ι₂, if p₂ j = ℓ ∧ k + 1 ≤ e₂ j then (1 : ℕ) else 0) := fun {ℓ} hℓ k ↦ by
    have heq := hsum hℓ (k + 1)
    rw [sum_min_succ_eq p₁ e₁ ℓ k, sum_min_succ_eq p₂ e₂ ℓ k, hsum hℓ k] at heq
    exact Nat.add_left_cancel heq
  have hexact : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ k : ℕ,
      (∑ i : ι₁, if p₁ i = ℓ ∧ e₁ i = k + 1 then (1 : ℕ) else 0) =
        (∑ j : ι₂, if p₂ j = ℓ ∧ e₂ j = k + 1 then (1 : ℕ) else 0) := fun {ℓ} hℓ k ↦ by
    have heq := htail hℓ k
    rw [sum_tail_succ_eq p₁ e₁ ℓ k, sum_tail_succ_eq p₂ e₂ ℓ k, htail hℓ (k + 1)] at heq
    exact Nat.add_left_cancel heq
  let ι₁' := {i : ι₁ // e₁ i ≠ 0}
  let ι₂' := {j : ι₂ // e₂ j ≠ 0}
  let inv₁ : ι₁' → ℕ × ℕ := fun i ↦ (p₁ i.1, e₁ i.1)
  let inv₂ : ι₂' → ℕ × ℕ := fun j ↦ (p₂ j.1, e₂ j.1)
  have hfiber_card : ∀ x : ℕ × ℕ,
      Fintype.card {i : ι₁' // inv₁ i = x} = Fintype.card {j : ι₂' // inv₂ j = x} := by
    rintro ⟨ℓ, _ | k⟩
    · have : IsEmpty {i : ι₁' // inv₁ i = (ℓ, 0)} := ⟨fun ⟨i, hi⟩ ↦ i.2 (Prod.ext_iff.mp hi).2⟩
      have : IsEmpty {j : ι₂' // inv₂ j = (ℓ, 0)} := ⟨fun ⟨j, hj⟩ ↦ j.2 (Prod.ext_iff.mp hj).2⟩
      simp
    · by_cases hℓ : ℓ.Prime
      · rw [card_neZero_fiber_succ p₁ e₁ ℓ k, card_neZero_fiber_succ p₂ e₂ ℓ k]
        exact hexact hℓ k
      · have : IsEmpty {i : ι₁' // inv₁ i = (ℓ, k + 1)} :=
          ⟨fun ⟨i, hi⟩ ↦ by have h : p₁ i.1 = ℓ := (Prod.ext_iff.mp hi).1; exact hℓ (h ▸ hp₁ i.1)⟩
        have : IsEmpty {j : ι₂' // inv₂ j = (ℓ, k + 1)} :=
          ⟨fun ⟨j, hj⟩ ↦ by have h : p₂ j.1 = ℓ := (Prod.ext_iff.mp hj).1; exact hℓ (h ▸ hp₂ j.1)⟩
        simp
  let efiber (x : ℕ × ℕ) := Fintype.equivOfCardEq (hfiber_card x)
  let σ : ι₁' ≃ ι₂' := (Equiv.sigmaFiberEquiv inv₁).symm.trans
    ((Equiv.sigmaCongrRight efiber).trans (Equiv.sigmaFiberEquiv inv₂))
  have hpow : ∀ i : ι₁', p₁ i.1 ^ e₁ i.1 = p₂ (σ i).1 ^ e₂ (σ i).1 := fun i ↦ by
    have hσi : inv₂ (σ i) = inv₁ i := (efiber (inv₁ i) ⟨i, rfl⟩).2
    have hp_eq : p₂ (σ i).1 = p₁ i.1 := (Prod.ext_iff.mp hσi).1
    have he_eq : e₂ (σ i).1 = e₁ i.1 := (Prod.ext_iff.mp hσi).2
    rw [hp_eq, he_eq]
  let eReindex :
      (∀ i : ι₁', ZMod (p₂ (σ i).1 ^ e₂ (σ i).1)) ≃+ (∀ j : ι₂', ZMod (p₂ j.1 ^ e₂ j.1)) :=
    ({ Equiv.piCongrLeft' (fun j : ι₂' ↦ ZMod (p₂ j.1 ^ e₂ j.1)) σ.symm with
      map_add' := fun _ _ ↦ rfl } :
      (∀ j : ι₂', ZMod (p₂ j.1 ^ e₂ j.1)) ≃+
        (∀ i : ι₁', ZMod (p₂ (σ i).1 ^ e₂ (σ i).1))).symm
  let ePi' := (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hpow i)).toAddEquiv).trans
    eReindex
  let eTors : (⨁ i : ι₁, ZMod (p₁ i ^ e₁ i)) ≃+ (⨁ j : ι₂, ZMod (p₂ j ^ e₂ j)) :=
    (DirectSum.addEquivProd _).trans <| (piNeZeroExponentAddEquiv p₁ e₁).trans <|
      ePi'.trans <| (piNeZeroExponentAddEquiv p₂ e₂).symm.trans (DirectSum.addEquivProd _).symm
  exact ⟨(AddEquiv.refl (Fin r₁ →₀ ℤ)).prodCongr eTors⟩

/-- **Profinite rigidity of finitely generated commutative groups.** Two finitely generated
commutative groups whose profinite completions are topologically isomorphic are isomorphic as
abstract groups. -/
theorem nonempty_mulEquiv_of_profinitelyIsomorphic {A : Type u} {B : Type v}
    [CommGroup A] [Group.FG A] [CommGroup B] [Group.FG B]
    (h : Group.ProfinitelyIsomorphic A B) : Nonempty (A ≃* B) := by
  obtain ⟨r₁, ι₁, _, p₁, hp₁, e₁, ⟨eqvA⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive A)
  obtain ⟨r₂, ι₂, _, p₂, hp₂, e₂, ⟨eqvB⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive B)
  have hcard : ∀ (ℓ : ℕ), ℓ.Prime → ∀ k : ℕ,
      Nat.card (((Fin r₁ →₀ ℤ) × ⨁ i : ι₁, ZMod (p₁ i ^ e₁ i)) →+ ZMod (ℓ ^ k)) =
        Nat.card (((Fin r₂ →₀ ℤ) × ⨁ j : ι₂, ZMod (p₂ j ^ e₂ j)) →+ ZMod (ℓ ^ k)) := by
    intro ℓ hℓ k
    let : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
    have hcAB := h.natCard_monoidHom_eq (Multiplicative (ZMod (ℓ ^ k)))
    exact (Nat.card_congr (monoidHomMultiplicativeEquiv (R := ZMod (ℓ ^ k)) eqvA)).symm.trans
      (hcAB.trans (Nat.card_congr (monoidHomMultiplicativeEquiv (R := ZMod (ℓ ^ k)) eqvB)))
  obtain ⟨eqvMid⟩ := nonempty_normalForm_addEquiv_of_natCard_hom_eq hp₁ hp₂ hcard
  exact ⟨AddEquiv.toMultiplicative (eqvA.trans (eqvMid.trans eqvB.symm))⟩

/-- **Profinite classification of finitely generated abelian groups.** Two finitely generated
commutative groups are profinitely isomorphic if and only if they are isomorphic. -/
theorem profinitelyIsomorphic_iff_nonempty_mulEquiv {A : Type u} {B : Type v}
    [CommGroup A] [Group.FG A] [CommGroup B] [Group.FG B] :
    Group.ProfinitelyIsomorphic A B ↔ Nonempty (A ≃* B) :=
  ⟨nonempty_mulEquiv_of_profinitelyIsomorphic, fun ⟨e⟩ ↦ e.profinitelyIsomorphic⟩

/-- For finitely generated commutative groups in the same universe, membership in the profinite
genus is equivalent to abstract group isomorphism. -/
theorem inProfiniteGenus_iff_nonempty_mulEquiv {A B : Type u}
    [CommGroup A] [Group.FG A] [CommGroup B] [Group.FG B] :
    Group.InProfiniteGenus A B ↔ Nonempty (A ≃* B) := by
  have : Group.ResiduallyFinite A := CommGroup.residuallyFinite_of_fg A
  exact ⟨fun h ↦ nonempty_mulEquiv_of_profinitelyIsomorphic h.profinitelyIsomorphic,
    fun ⟨e⟩ ↦ e.inProfiniteGenus⟩

end FGAbelianClassification

end CommGroup

namespace Group

universe u

section AbelianizationInvariance

/-- **Abelianization preserves equality of finite quotient spectra.** If `G` and `H` have the
same finite quotients, then so do `Abelianization G` and `Abelianization H`. -/
theorem SameFiniteQuotients.abelianization {G H : Type u} [Group G] [Group H]
    (h : SameFiniteQuotients G H) :
    SameFiniteQuotients (Group.Abelianization G) (Group.Abelianization H) := by
  have aux : ∀ {A B : Type u} [Group A] [Group B], SameFiniteQuotients A B →
      ∀ (Q : Type u) [Group Q] [Finite Q],
        (∃ f : Group.Abelianization A →* Q, Function.Surjective f) →
          ∃ g : Group.Abelianization B →* Q, Function.Surjective g := by
    intro A B _ _ hAB Q _ _ ⟨f, hf⟩
    have : IsMulCommutative Q := ⟨⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y
      rw [← map_mul, mul_comm a b, map_mul]⟩⟩
    obtain ⟨g₀, hg₀⟩ := ((sameFiniteQuotients_iff.mp hAB) Q).mp
      ⟨f.comp Group.Abelianization.of, hf.comp QuotientGroup.mk_surjective⟩
    exact ⟨Group.Abelianization.lift g₀, fun q ↦
      let ⟨b, hb⟩ := hg₀ q; ⟨Group.Abelianization.of b,
        hb ▸ Group.Abelianization.lift_apply_of g₀ b⟩⟩
  exact sameFiniteQuotients_iff.mpr fun Q _ _ ↦ ⟨aux h Q, aux h.symm Q⟩

/-- **Profinite invariance of abelianization (completion form).** If `G` is finitely generated and
`G` is profinitely isomorphic to `H` in the same universe, then `Abelianization G` and
`Abelianization H` are profinitely isomorphic. -/
theorem ProfinitelyIsomorphic.abelianization {G H : Type u} [Group G] [Group.FG G] [Group H]
    (h : ProfinitelyIsomorphic G H) :
    ProfinitelyIsomorphic (Group.Abelianization G) (Group.Abelianization H) := by
  have : Group.FG (Group.Abelianization G) := QuotientGroup.fg (commutator G)
  exact profinitelyIsomorphic_iff_sameFiniteQuotients.mpr h.sameFiniteQuotients.abelianization

/-- **Profinite invariance of abelianization (isomorphism form).** Two finitely generated groups
in the same universe that are profinitely isomorphic have isomorphic abelianizations. -/
theorem ProfinitelyIsomorphic.nonempty_abelianization_mulEquiv {G H : Type u}
    [Group G] [Group.FG G] [Group H] [Group.FG H]
    (h : ProfinitelyIsomorphic G H) :
    Nonempty (Group.Abelianization G ≃* Group.Abelianization H) := by
  have : Group.FG (Group.Abelianization G) := QuotientGroup.fg (commutator G)
  have : Group.FG (Group.Abelianization H) := QuotientGroup.fg (commutator H)
  exact CommGroup.nonempty_mulEquiv_of_profinitelyIsomorphic h.abelianization

/-- If `G` is finitely generated and `H` lies in the profinite genus of `G`, then
`Abelianization G` and `Abelianization H` are isomorphic. -/
theorem InProfiniteGenus.nonempty_abelianization_mulEquiv {G H : Type u}
    [Group G] [Group.FG G] [Group H] (h : InProfiniteGenus G H) :
    Nonempty (Group.Abelianization G ≃* Group.Abelianization H) := by
  have : Group.FG H := h.fg
  exact h.profinitelyIsomorphic.nonempty_abelianization_mulEquiv

end AbelianizationInvariance

end Group

end
