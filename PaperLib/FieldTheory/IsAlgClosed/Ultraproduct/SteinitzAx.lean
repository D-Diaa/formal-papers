module

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.Order.Filter.Germ

import PaperLib.FieldTheory.IsAlgClosed.Ultraproduct.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Continuum Cardinality, Steinitz–Ax Isomorphisms, and Ultraproduct Separating Witnesses

This module establishes continuum cardinality bounds for countably incomplete ultraproducts,
combines them with Steinitz uncountable categoricity (`IsAlgClosed.ringEquiv_of_equiv_of_charZero`
and `IsAlgClosed.ringEquiv_of_equiv_of_char_eq`) to obtain the Steinitz–Ax isomorphisms, and
records separating witnesses showing the sharpness of nonprincipality, ultrafilter maximality, and
infinite-fiber hypotheses:

1. **Continuum cardinality of countably incomplete ultraproducts**:
   `Filter.Product.continuum_le_cardinalMk_of_countablyIncomplete`,
   `Filter.Product.cardinalMk_eq_continuum_of_countablyIncomplete`,
   `Filter.Product.cardinalMk_eq_continuum`, and
   `Filter.Product.cardinalMk_eq_continuum_of_infinite` show that countable nonprincipal
   ultraproducts of eventually unbounded fibers of cardinality at most `𝔠` have exact cardinality
   `𝔠`.
2. **Steinitz–Ax isomorphisms**:
   for any nonprincipal ultrafilter `φ` on `Nat.Primes`,
   `Filter.Product.nonempty_ringEquiv_complex_primes_of_cardinalMk_le` and
   `Filter.Product.nonempty_ringEquiv_complex_primes` identify the characteristic-zero ultraproduct
   of `AlgebraicClosure (ZMod p)` with `ℂ`; for any nonprincipal ultrafilter `φ` on `ℕ`,
   `Filter.Germ.nonempty_ringEquiv_complex_of_algebraicClosure_rat`,
   `Filter.Germ.nonempty_ringEquiv_complex`,
   `Filter.Germ.nonempty_ringEquiv_of_charP_of_cardinalMk_le_continuum`, and
   `Filter.Germ.nonempty_ringEquiv_algebraicClosure_laurentSeries` classify the ultrapowers of
   `AlgebraicClosure ℚ`, `ℂ`, and prime-characteristic algebraically closed fields of cardinality at
   most `𝔠`.
3. **Additional separating witnesses**:
   no ultraproduct of eventually finite fields is algebraically closed
   (`Filter.Product.not_isAlgClosed_of_eventually_finite`), cofinite reduced products of nontrivial
   rings admit zero divisors and are neither domains nor fields
   (`Filter.Product.cofinite_nat_exists_zero_divisor`, `Filter.Product.cofinite_nat_not_isDomain`,
   `Filter.Product.cofinite_complex_not_isDomain_and_not_isField`), and principal point-filter
   ultraproducts collapse to the chosen fiber (`Filter.Product.pureRingEquiv`,
   `Filter.Product.pure_nat_algebraicClosure_rat_iso_and_cardinalMk`).

## Main declarations

- `Filter.Product.continuum_le_cardinalMk_of_countablyIncomplete`,
  `Filter.Product.cardinalMk_eq_continuum_of_countablyIncomplete`,
  `Filter.Product.cardinalMk_eq_continuum`, `Filter.Product.cardinalMk_eq_continuum_of_infinite`
- `Filter.Product.nonempty_ringEquiv_complex_primes_of_cardinalMk_le`,
  `Filter.Product.nonempty_ringEquiv_complex_primes`
- `Filter.Germ.nonempty_ringEquiv_complex_of_algebraicClosure_rat`,
  `Filter.Germ.nonempty_ringEquiv_complex`,
  `Filter.Germ.nonempty_ringEquiv_of_charP_of_cardinalMk_le_continuum`,
  `Filter.Germ.nonempty_ringEquiv_algebraicClosure_laurentSeries`
- `Filter.Product.not_isAlgClosed_of_eventually_finite`,
  `Filter.Product.cofinite_nat_exists_zero_divisor`, `Filter.Product.cofinite_nat_not_isDomain`,
  `Filter.Product.cofinite_complex_not_isDomain_and_not_isField`,
  `Filter.Product.pureRingEquiv`, `Filter.Product.pureRingEquiv_def`,
  `Filter.Product.pureRingEquiv_coe`, `Filter.Product.pureRingEquiv_symm_const`,
  `Filter.Product.pure_nat_algebraicClosure_rat_iso_and_cardinalMk`
-/

@[expose] public section

open Filter Polynomial
open scoped Cardinal

/-! ### Continuum Cardinality and Steinitz–Ax Isomorphisms -/

section SteinitzAx

namespace Filter.Product

/-- **Continuum lower bound for countably incomplete ultraproducts**: if `φ : Ultrafilter α` is
countably incomplete (`∃ S : ℕ → Set α, (∀ n, S n ∈ (φ : Filter α)) ∧ ⋂ n, S n = ∅`) and the
nonempty fibers `R i` satisfy `∀ m : ℕ, ∀ᶠ i in (φ : Filter α), (m : Cardinal) ≤ #(R i)`, then
`𝔠 ≤ #((φ : Filter α).Product R)`. -/
theorem continuum_le_cardinalMk_of_countablyIncomplete {α : Type*} {φ : Ultrafilter α}
    {R : α → Type*}
    (hinc : ∃ S : ℕ → Set α, (∀ n, S n ∈ (φ : Filter α)) ∧ ⋂ n, S n = ∅)
    [∀ i, Nonempty (R i)]
    (hunb : ∀ m : ℕ, ∀ᶠ i in (φ : Filter α), (m : Cardinal) ≤ #(R i)) :
    𝔠 ≤ #((φ : Filter α).Product R) := by
  classical
  obtain ⟨S, hS_mem, hS_inter⟩ := hinc
  let T : ℕ → Set α := fun n ↦ match n with
    | 0 => Set.univ
    | k + 1 => (⋂ j ≤ k, S j) ∩ {i : α | ((2 ^ (k + 1) : ℕ) : Cardinal) ≤ #(R i)}
  have hT_mem : ∀ n, T n ∈ (φ : Filter α) := fun n ↦ by
    cases n with
    | zero => exact Filter.univ_mem
    | succ k =>
      exact Filter.inter_mem ((Filter.biInter_mem (Set.finite_le_nat k)).mpr fun j _ ↦ hS_mem j)
        (hunb (2 ^ (k + 1)))
  have hT_empty : ∀ i : α, ∃ n : ℕ, i ∉ T n := fun i ↦ by
    by_contra h; push Not at h
    exact (Set.mem_empty_iff_false i).mp
      (hS_inter ▸ Set.mem_iInter.mpr fun n ↦ Set.mem_iInter₂.mp (h (n + 1)).1 n le_rfl)
  let e : α → ℕ := fun i ↦ Nat.find (hT_empty i) - 1
  have hf_pos : ∀ i, 0 < Nat.find (hT_empty i) := fun i ↦
    Nat.pos_of_ne_zero fun h0 ↦ by
      have hspec := Nat.find_spec (hT_empty i)
      rw [h0] at hspec
      exact hspec (Set.mem_univ i)
  have he_mem : ∀ i, i ∈ T (e i) := fun i ↦ by
    have hlt : e i < Nat.find (hT_empty i) := Nat.sub_lt (hf_pos i) zero_lt_one
    by_contra hnot
    exact Nat.lt_le_asymm hlt (Nat.find_min' (hT_empty i) hnot)
  have he_tendsto : ∀ n, ∀ᶠ i in (φ : Filter α), n ≤ e i := fun n ↦
    Filter.mem_of_superset (hT_mem (n + 1)) fun i hi ↦ by
      by_contra hlt
      have hfm : Nat.find (hT_empty i) ≤ n := by dsimp [e] at hlt; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hf_pos i).ne'
      have hms : m + 1 ≤ n := by rw [hm] at hfm; exact hfm
      have hmn : m ≤ n := Nat.le_of_succ_le hms
      have hnot : i ∉ T (m + 1) := by
        have hspec := Nat.find_spec (hT_empty i)
        rwa [hm] at hspec
      have hpow : ((2 ^ (m + 1) : ℕ) : Cardinal) ≤ #(R i) :=
        le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_succ hmn)))
          (hi.2 : ((2 ^ (n + 1) : ℕ) : Cardinal) ≤ #(R i))
      exact hnot ⟨Set.iInter₂_mono' (fun k hk ↦ ⟨k, hk.trans hmn, subset_rfl⟩) hi.1, hpow⟩
  have hcard_e : ∀ i, ((2 ^ e i : ℕ) : Cardinal) ≤ #(R i) := fun i ↦ by
    cases h : e i with
    | zero =>
      simp only [pow_zero, Nat.cast_one]
      exact Cardinal.one_le_iff_pos.mpr (Cardinal.mk_ne_zero_iff.mpr inferInstance).bot_lt
    | succ k =>
      have hi := he_mem i
      rw [h] at hi
      exact hi.2
  have hι : ∀ i, Nonempty ((Fin (e i) → Bool) ↪ R i) := fun i ↦ by
    have hcard : Cardinal.lift #(Fin (e i) → Bool) ≤ Cardinal.lift.{0} #(R i) := by
      have h1 : #(Fin (e i) → Bool) = (2 ^ e i : ℕ) := by
        simp [Cardinal.mk_fintype, Fintype.card_bool]
      rw [h1, Cardinal.lift_natCast, Cardinal.lift_id']
      exact hcard_e i
    exact Cardinal.lift_mk_le'.mp hcard
  let ι : ∀ i : α, (Fin (e i) → Bool) ↪ R i := fun i ↦ (hι i).some
  let Φ : (ℕ → Bool) → (φ : Filter α).Product R := fun b ↦
    ((fun i ↦ ι i (fun k : Fin (e i) ↦ b k) : (i : α) → R i) : (φ : Filter α).Product R)
  have hΦ_inj : Function.Injective Φ := fun b₁ b₂ hb ↦ funext fun n ↦ by
    obtain ⟨i, hni, hli⟩ := ((he_tendsto (n + 1)).and (coe_eq.mp hb)).exists
    exact congrFun ((ι i).injective hli) ⟨n, hni⟩
  simpa [Cardinal.two_power_aleph0, Cardinal.lift_continuum] using
    Cardinal.lift_mk_le_lift_mk_of_injective hΦ_inj

/-- **Continuum cardinality for countably incomplete ultraproducts**: if `α` is countable,
`φ : Ultrafilter α` is countably incomplete, and the nonempty fibers `R i` have `φ`-eventually
unbounded cardinalities at most `𝔠`, then `#((φ : Filter α).Product R) = 𝔠`. -/
theorem cardinalMk_eq_continuum_of_countablyIncomplete {α : Type*} {φ : Ultrafilter α}
    {R : α → Type*} [Countable α]
    (hinc : ∃ S : ℕ → Set α, (∀ n, S n ∈ (φ : Filter α)) ∧ ⋂ n, S n = ∅)
    [∀ i, Nonempty (R i)]
    (hunb : ∀ m : ℕ, ∀ᶠ i in (φ : Filter α), (m : Cardinal) ≤ #(R i))
    (hR : ∀ i, #(R i) ≤ 𝔠) :
    #((φ : Filter α).Product R) = 𝔠 := by
  have hpi : #((i : α) → R i) ≤ 𝔠 := by
    rw [Cardinal.mk_pi]
    refine (Cardinal.prod_le_prod _ _ hR).trans ?_
    rw [Cardinal.prod_const, Cardinal.lift_continuum]
    have ha : Cardinal.lift #α ≤ ℵ₀ := by rw [Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0
    exact (Cardinal.power_le_power_left Cardinal.continuum_ne_zero ha).trans_eq
      Cardinal.continuum_power_aleph0
  exact le_antisymm ((Cardinal.mk_le_of_surjective Quot.mk_surjective).trans hpi)
    (continuum_le_cardinalMk_of_countablyIncomplete hinc hunb)

/-- **Continuum cardinality of countable nonprincipal ultraproducts**: for countable `α`,
`(φ : Filter α) ≤ cofinite`, and nonempty fibers `R i` of `φ`-eventually unbounded cardinalities
at most `𝔠`, `#((φ : Filter α).Product R) = 𝔠`. -/
theorem cardinalMk_eq_continuum {α : Type*} {φ : Ultrafilter α} {R : α → Type*}
    [Countable α] (hφ : (φ : Filter α) ≤ cofinite) [∀ i, Nonempty (R i)]
    (hunb : ∀ m : ℕ, ∀ᶠ i in (φ : Filter α), (m : Cardinal) ≤ #(R i))
    (hR : ∀ i, #(R i) ≤ 𝔠) :
    #((φ : Filter α).Product R) = 𝔠 := by
  have : Infinite α := not_finite_iff_infinite.mp fun _ ↦
    Filter.NeBot.ne inferInstance (le_bot_iff.mp (hφ.trans cofinite_eq_bot.le))
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := α) (β := ℕ)
  refine cardinalMk_eq_continuum_of_countablyIncomplete
    ⟨fun n ↦ {i : α | n ≤ e i}, fun n ↦ ?_, ?_⟩ hunb hR
  · have hfin : {i : α | e i < n}.Finite := (Set.finite_lt_nat n).preimage e.injective.injOn
    have hcompl : {i : α | n ≤ e i}ᶜ = {i : α | e i < n} := by ext i; simp
    exact hφ (Filter.mem_cofinite.mpr (hcompl ▸ hfin))
  · ext i
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨e i + 1, Nat.lt_succ_self (e i)⟩

/-- Specialization of `Filter.Product.cardinalMk_eq_continuum` to infinite fibers of cardinality
at most `𝔠`. -/
theorem cardinalMk_eq_continuum_of_infinite {α : Type*} {φ : Ultrafilter α} {R : α → Type*}
    [Countable α] (hφ : (φ : Filter α) ≤ cofinite) [∀ i, Infinite (R i)]
    (hR : ∀ i, #(R i) ≤ 𝔠) :
    #((φ : Filter α).Product R) = 𝔠 :=
  cardinalMk_eq_continuum hφ
    (fun _ ↦ Eventually.of_forall fun i ↦
      (Cardinal.natCast_lt_aleph0.le).trans (Cardinal.aleph0_le_mk (R i)))
    hR

/-- **Steinitz–Ax isomorphism (general fibers)**: for any nonprincipal ultrafilter
`φ : Ultrafilter Nat.Primes` and any family `K : Nat.Primes → Type*` of algebraically closed fields
with `CharP (K p) p` and `#(K p) ≤ 𝔠`, `(φ : Filter Nat.Primes).Product K ≃+* ℂ`. -/
theorem nonempty_ringEquiv_complex_primes_of_cardinalMk_le {φ : Ultrafilter Nat.Primes}
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) (K : Nat.Primes → Type*)
    [∀ p, Field (K p)] [∀ p, IsAlgClosed (K p)] [∀ p : Nat.Primes, CharP (K p) (p : ℕ)]
    (hK : ∀ p, #(K p) ≤ 𝔠) :
    Nonempty ((φ : Filter Nat.Primes).Product K ≃+* ℂ) := by
  have : CharZero ((φ : Filter Nat.Primes).Product K) := charZero_of_le_cofinite_primes hφ
  have hcard : #((φ : Filter Nat.Primes).Product K) = 𝔠 :=
    cardinalMk_eq_continuum_of_infinite hφ hK
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (hcard.symm ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.lift_mk_eq'.mp (by rw [hcard, Cardinal.mk_complex]; simp))

/-- **Steinitz–Ax isomorphism**: for any nonprincipal ultrafilter `φ : Ultrafilter Nat.Primes`,
the ultraproduct `(φ : Filter Nat.Primes).Product (fun p ↦ AlgebraicClosure (ZMod p))` is
ring-isomorphic to `ℂ`. -/
theorem nonempty_ringEquiv_complex_primes {φ : Ultrafilter Nat.Primes}
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) :
    Nonempty ((φ : Filter Nat.Primes).Product
      (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p)) ≃+* ℂ) :=
  nonempty_ringEquiv_complex_primes_of_cardinalMk_le hφ _ fun p ↦ by
    have : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
    exact (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) _).trans
      (max_le ((Cardinal.lt_aleph0_of_finite (ZMod p)).le.trans Cardinal.aleph0_le_continuum)
        Cardinal.aleph0_le_continuum)

end Filter.Product

namespace Filter.Germ

private lemma charZero_of_charZero {α β : Type*} {φ : Ultrafilter α} [CommRing β] [CharZero β] :
    CharZero (Germ (φ : Filter α) β) :=
  ⟨fun a b h ↦ by
    have h1 : ((fun _ : α ↦ (a : β)) : Germ (φ : Filter α) β) =
        ((fun _ : α ↦ (b : β)) : Germ (φ : Filter α) β) := h
    rw [Germ.coe_eq] at h1
    exact Nat.cast_injective (eventually_const.mp h1)⟩

private lemma charP_of_charP {α β : Type*} {φ : Ultrafilter α} [CommRing β] (p : ℕ) [CharP β p] :
    CharP (Germ (φ : Filter α) β) p :=
  ⟨fun n ↦ by
    have h : ((n : ℕ) : Germ (φ : Filter α) β) = ((fun _ : α ↦ (n : β)) : Germ (φ : Filter α) β) :=
      rfl
    have h0 : (0 : Germ (φ : Filter α) β) = ((fun _ : α ↦ (0 : β)) : Germ (φ : Filter α) β) := rfl
    rw [h, h0, Germ.coe_eq]
    change (∀ᶠ _ : α in (φ : Filter α), (n : β) = 0) ↔ p ∣ n
    rw [eventually_const]
    exact CharP.cast_eq_zero_iff β p n⟩

private lemma cardinalMk_eq_continuum_of_infinite {β : Type*} {φ : Ultrafilter ℕ}
    (hφ : (φ : Filter ℕ) ≤ cofinite) [CommRing β] [Infinite β] (hβ : #β ≤ 𝔠) :
    #(Germ (φ : Filter ℕ) β) = 𝔠 := by
  classical
  let e : Germ (φ : Filter ℕ) β ≃+* (φ : Filter ℕ).Product (fun _ : ℕ ↦ β) :=
    productRingEquiv (φ : Filter ℕ) β
  exact (Cardinal.mk_congr e.toEquiv).trans
    (Product.cardinalMk_eq_continuum_of_infinite hφ fun _ ↦ hβ)

/-- **Steinitz–Ax ultrapower isomorphism for `ℚ̄`**: for any nonprincipal ultrafilter `φ` on `ℕ`,
`Germ (φ : Filter ℕ) (AlgebraicClosure ℚ)` is ring-isomorphic to `ℂ`. -/
theorem nonempty_ringEquiv_complex_of_algebraicClosure_rat {φ : Ultrafilter ℕ}
    (hφ : (φ : Filter ℕ) ≤ cofinite) :
    Nonempty (Germ (φ : Filter ℕ) (AlgebraicClosure ℚ) ≃+* ℂ) := by
  have : CharZero (Germ (φ : Filter ℕ) (AlgebraicClosure ℚ)) := charZero_of_charZero
  have hcard : #(Germ (φ : Filter ℕ) (AlgebraicClosure ℚ)) = 𝔠 :=
    cardinalMk_eq_continuum_of_infinite hφ <|
      (Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans
        (max_le (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
          Cardinal.aleph0_le_continuum)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (hcard.symm ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (hcard.trans Cardinal.mk_complex.symm))

/-- **Steinitz–Ax ultrapower isomorphism for `ℂ`**: for any nonprincipal ultrafilter `φ` on `ℕ`,
`Germ (φ : Filter ℕ) ℂ` is ring-isomorphic to `ℂ`. -/
theorem nonempty_ringEquiv_complex {φ : Ultrafilter ℕ} (hφ : (φ : Filter ℕ) ≤ cofinite) :
    Nonempty (Germ (φ : Filter ℕ) ℂ ≃+* ℂ) := by
  have : CharZero (Germ (φ : Filter ℕ) ℂ) := charZero_of_charZero
  have hcard : #(Germ (φ : Filter ℕ) ℂ) = 𝔠 :=
    cardinalMk_eq_continuum_of_infinite hφ Cardinal.mk_complex.le
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (hcard.symm ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (hcard.trans Cardinal.mk_complex.symm))

/-- **Steinitz–Ax ultrapower isomorphism in prime characteristic**: for any nonprincipal
ultrafilter `φ` on `ℕ`, prime `p`, and algebraically closed field `K` of characteristic `p` with
`#K ≤ 𝔠`, `Germ (φ : Filter ℕ) K` is ring-isomorphic to
`Germ (φ : Filter ℕ) (AlgebraicClosure (ZMod p))`. -/
theorem nonempty_ringEquiv_of_charP_of_cardinalMk_le_continuum {φ : Ultrafilter ℕ}
    (hφ : (φ : Filter ℕ) ≤ cofinite) (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [IsAlgClosed K] [CharP K p] (hK : #K ≤ 𝔠) :
    Nonempty (Germ (φ : Filter ℕ) K ≃+* Germ (φ : Filter ℕ) (AlgebraicClosure (ZMod p))) := by
  have : CharP (Germ (φ : Filter ℕ) K) p := charP_of_charP p
  have : CharP (Germ (φ : Filter ℕ) (AlgebraicClosure (ZMod p))) p := charP_of_charP p
  have hcardK : #(Germ (φ : Filter ℕ) K) = 𝔠 := cardinalMk_eq_continuum_of_infinite hφ hK
  have hcardF : #(Germ (φ : Filter ℕ) (AlgebraicClosure (ZMod p))) = 𝔠 :=
    cardinalMk_eq_continuum_of_infinite hφ <|
      (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) _).trans
        (max_le ((Cardinal.lt_aleph0_of_finite (ZMod p)).le.trans Cardinal.aleph0_le_continuum)
          Cardinal.aleph0_le_continuum)
  exact IsAlgClosed.ringEquiv_of_equiv_of_char_eq p (hcardK.symm ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.lift_mk_eq'.mp (by rw [hcardK, hcardF]; simp))

/-- **Steinitz–Ax Laurent-series isomorphism in prime characteristic**: for any nonprincipal
ultrafilter `φ` on `ℕ`, prime `p`, and algebraically closed field `K` of characteristic `p` with
`#K ≤ 𝔠`, `Germ (φ : Filter ℕ) K` is ring-isomorphic to
`AlgebraicClosure (LaurentSeries (ZMod p))`. -/
theorem nonempty_ringEquiv_algebraicClosure_laurentSeries {φ : Ultrafilter ℕ}
    (hφ : (φ : Filter ℕ) ≤ cofinite) (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [IsAlgClosed K] [CharP K p] (hK : #K ≤ 𝔠) :
    Nonempty (Germ (φ : Filter ℕ) K ≃+* AlgebraicClosure (LaurentSeries (ZMod p))) := by
  have : CharP (Germ (φ : Filter ℕ) K) p := charP_of_charP p
  let _ : CharP (LaurentSeries (ZMod p)) p :=
    charP_of_injective_algebraMap
      (RingHom.injective (algebraMap (ZMod p) (LaurentSeries (ZMod p)))) p
  have hcardL : #(LaurentSeries (ZMod p)) = 𝔠 := by
    refine le_antisymm ?_ ?_
    · have hinj : Function.Injective (fun f : LaurentSeries (ZMod p) ↦ f.coeff) :=
        fun _ _ h ↦ HahnSeries.ext h
      have h2 : #(ℤ → ZMod p) = 𝔠 := by
        rw [Cardinal.mk_arrow, Cardinal.mk_int, Cardinal.mk_fintype, ZMod.card]
        simpa only [Cardinal.lift_natCast, Cardinal.lift_aleph0] using
          Cardinal.nat_power_aleph0 (Fact.out : p.Prime).two_le
      exact (Cardinal.mk_le_of_injective hinj).trans h2.le
    · let emb : (ℕ → ZMod p) → LaurentSeries (ZMod p) := fun f ↦
        HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.mk f)
      have hemb : Function.Injective emb := fun _ _ h ↦ funext fun n ↦ by
        simpa [emb, HahnSeries.ofPowerSeries_apply_coeff] using
          congrArg (fun s : LaurentSeries (ZMod p) ↦ s.coeff n) h
      have h2 : #(ℕ → ZMod p) = 𝔠 := by
        rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_fintype, ZMod.card]
        simpa only [Cardinal.lift_natCast, Cardinal.lift_aleph0] using
          Cardinal.nat_power_aleph0 (Fact.out : p.Prime).two_le
      exact h2 ▸ Cardinal.mk_le_of_injective hemb
  have hcardK : #(Germ (φ : Filter ℕ) K) = 𝔠 := cardinalMk_eq_continuum_of_infinite hφ hK
  have hcardA : #(AlgebraicClosure (LaurentSeries (ZMod p))) = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max (LaurentSeries (ZMod p)) _).trans
      (max_le hcardL.le Cardinal.aleph0_le_continuum))
    (hcardL ▸ Cardinal.mk_le_of_injective
      (RingHom.injective (algebraMap (LaurentSeries (ZMod p)) _)))
  exact IsAlgClosed.ringEquiv_of_equiv_of_char_eq p (hcardK.symm ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.lift_mk_eq'.mp (by rw [hcardK, hcardA]; simp))

end Filter.Germ

/-! ### Additional Separating Witnesses: Finite Fields, Cofinite Products, and Principal Filters -/

namespace Filter.Product

/-- No ultraproduct of finite fields can be algebraically closed, witnessed by the degree-two
Artin–Schreier polynomial `X ^ 2 + X - C c` avoiding the image of `x ↦ x ^ 2 + x`. -/
theorem not_isAlgClosed_of_eventually_finite {α : Type*} {φ : Ultrafilter α} {R : α → Type*}
    [∀ i, Field (R i)] (hfin : ∀ᶠ i in (φ : Filter α), Finite (R i)) :
    ¬ IsAlgClosed ((φ : Filter α).Product R) := by
  intro hclosed
  obtain ⟨i, hfi, hroot⟩ := (hfin.and ((isAlgClosed_iff_monic.mp hclosed) 2 (by omega))).exists
  let _ : Finite (R i) := hfi
  let g : R i → R i := fun x ↦ x ^ 2 + x
  have hnot_inj : ¬ Function.Injective g := fun hinj ↦
    zero_ne_one (α := R i) (by simpa using congrArg Neg.neg (hinj (by simp [g] : g 0 = g (-1))))
  have hnot_surj : ¬ Function.Surjective g :=
    fun hs ↦ hnot_inj (Finite.injective_iff_surjective.mpr hs)
  simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
  obtain ⟨c, hc⟩ := hnot_surj
  let f : (R i)[X] := X ^ 2 + (X - C c)
  have hf_deg : f.natDegree = 2 := by
    have hlt : (X - C c : (R i)[X]).natDegree < (X ^ 2 : (R i)[X]).natDegree := by simp
    simpa [f, natDegree_X_pow] using natDegree_add_eq_left_of_natDegree_lt hlt
  obtain ⟨x, hx⟩ := hroot f (monic_X_pow_add (by simp [degree_X_sub_C])) hf_deg
  exact hc x (sub_eq_zero.mp (by
    simpa [g, f, IsRoot.def, eval_add, eval_pow, eval_X, eval_sub, eval_C, ← add_sub_assoc] using
      hx))

/-- For any family of nontrivial commutative rings `R : ℕ → Type*`, the cofinite reduced product
`(cofinite : Filter ℕ).Product R` has nontrivial zero divisors. -/
theorem cofinite_nat_exists_zero_divisor {R : ℕ → Type*}
    [∀ n, CommRing (R n)] [∀ n, Nontrivial (R n)] :
    ∃ a b : (cofinite : Filter ℕ).Product R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  classical
  let eEven : (n : ℕ) → R n := fun n ↦ if Even n then 1 else 0
  let eOdd : (n : ℕ) → R n := fun n ↦ if Even n then 0 else 1
  refine ⟨eEven, eOdd, fun h0 ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · rw [← coe_zero, coe_eq, Nat.cofinite_eq_atTop, eventually_atTop] at h0
    obtain ⟨N, hN⟩ := h0
    have h1 : (if Even (2 * N) then (1 : R (2 * N)) else 0) = 0 := hN (2 * N) (by omega)
    exact one_ne_zero (ite_eq_left (even_two_mul N) ▸ h1)
  · rw [← coe_zero, coe_eq, Nat.cofinite_eq_atTop, eventually_atTop] at h0
    obtain ⟨N, hN⟩ := h0
    have h1 : (if Even (2 * N + 1) then (0 : R (2 * N + 1)) else 1) = 0 :=
      hN (2 * N + 1) (by omega)
    exact one_ne_zero (ite_eq_right (Nat.not_even_two_mul_add_one N) ▸ h1)
  · rw [← coe_mul, ← coe_zero, coe_eq]
    exact Eventually.of_forall fun n ↦ by by_cases hn : Even n <;> simp [eEven, eOdd, hn]

/-- For any family of nontrivial commutative rings `R : ℕ → Type*`, the reduced product
`(cofinite : Filter ℕ).Product R` is not an integral domain. -/
theorem cofinite_nat_not_isDomain {R : ℕ → Type*}
    [∀ n, CommRing (R n)] [∀ n, Nontrivial (R n)] :
    ¬ IsDomain ((cofinite : Filter ℕ).Product R) := by
  intro _
  obtain ⟨a, b, ha, hb, hab⟩ := cofinite_nat_exists_zero_divisor (R := R)
  exact (mul_eq_zero.mp hab).elim ha hb

/-- **Non-ultrafilter separating witness**: `(cofinite : Filter ℕ).Product (fun _ ↦ ℂ)` has zero
divisors and is neither an integral domain nor a field. -/
theorem cofinite_complex_not_isDomain_and_not_isField :
    (∃ a b : (cofinite : Filter ℕ).Product (fun _ : ℕ ↦ ℂ), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) ∧
      ¬ IsDomain ((cofinite : Filter ℕ).Product (fun _ : ℕ ↦ ℂ)) ∧
      ¬ IsField ((cofinite : Filter ℕ).Product (fun _ : ℕ ↦ ℂ)) :=
  ⟨cofinite_nat_exists_zero_divisor, cofinite_nat_not_isDomain,
    fun hf ↦ cofinite_nat_not_isDomain hf.isDomain⟩

/-- Canonical ring isomorphism identifying the point-filter product `(pure i₀ : Filter α).Product R`
with the fiber `R i₀`. -/
noncomputable def pureRingEquiv {α : Type*} (i₀ : α) (R : α → Type*) [∀ i, CommRing (R i)] :
    (pure i₀ : Filter α).Product R ≃+* R i₀ where
  toFun := @Quotient.lift _ _ ((pure i₀ : Filter α).productSetoid R) (fun f ↦ f i₀)
    fun _ _ h ↦ eventually_pure.mp h
  invFun := fun x ↦ by classical exact ((fun i ↦ if hi : i = i₀ then hi ▸ x else 0 :
    (i : α) → R i) : (pure i₀ : Filter α).Product R)
  left_inv x := by
    classical
    induction x using inductionOn with | h f =>
      change ((fun i ↦ if hi : i = i₀ then hi ▸ f i₀ else 0 : (i : α) → R i) :
        (pure i₀ : Filter α).Product R) = f
      rw [coe_eq, eventually_pure]; simp
  right_inv x := by classical change (if hi : i₀ = i₀ then hi ▸ x else 0) = x; simp
  map_mul' x y := by induction x, y using inductionOn₂ with | h _ _ => rfl
  map_add' x y := by induction x, y using inductionOn₂ with | h _ _ => rfl

/-- Definitional unfolding of `Filter.Product.pureRingEquiv`. -/
theorem pureRingEquiv_def {α : Type*} (i₀ : α) (R : α → Type*) [∀ i, CommRing (R i)] :
    (pureRingEquiv i₀ R : (pure i₀ : Filter α).Product R → R i₀) = @Quotient.lift _ _
      ((pure i₀ : Filter α).productSetoid R) (fun f ↦ f i₀) fun _ _ h ↦ eventually_pure.mp h := rfl

/-- Evaluation of `Filter.Product.pureRingEquiv i₀ R` on a coerced section equals `f i₀`. -/
@[simp, grind =]
theorem pureRingEquiv_coe {α : Type*} (i₀ : α) (R : α → Type*) [∀ i, CommRing (R i)]
    (f : (i : α) → R i) :
    pureRingEquiv i₀ R (f : (pure i₀ : Filter α).Product R) = f i₀ := rfl

/-- Applying `(pureRingEquiv i₀ _).symm` to a constant recovers the constant section class. -/
@[simp, grind =]
theorem pureRingEquiv_symm_const {α β : Type*} (i₀ : α) [CommRing β] (b : β) :
    (pureRingEquiv i₀ (fun _ : α ↦ β)).symm b =
      ((fun _ : α ↦ b : α → β) : (pure i₀ : Filter α).Product (fun _ ↦ β)) := by
  apply (pureRingEquiv i₀ (fun _ ↦ β)).injective
  rw [RingEquiv.apply_symm_apply, pureRingEquiv_coe]

/-- **Principal ultraproduct separating witness**: for `pure (0 : ℕ)`, the ultraproduct of constant
fibers `AlgebraicClosure ℚ` is isomorphic to `AlgebraicClosure ℚ` and has cardinality `ℵ₀`. -/
theorem pure_nat_algebraicClosure_rat_iso_and_cardinalMk :
    Nonempty (((pure (0 : ℕ) : Ultrafilter ℕ) : Filter ℕ).Product
      (fun _ : ℕ ↦ AlgebraicClosure ℚ) ≃+* AlgebraicClosure ℚ) ∧
      #(((pure (0 : ℕ) : Ultrafilter ℕ) : Filter ℕ).Product
        (fun _ : ℕ ↦ AlgebraicClosure ℚ)) = ℵ₀ := by
  rw [Ultrafilter.coe_pure]
  let e := pureRingEquiv (0 : ℕ) (fun _ : ℕ ↦ AlgebraicClosure ℚ)
  refine ⟨⟨e⟩, ?_⟩
  have hcard : #(AlgebraicClosure ℚ) = ℵ₀ := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
    (Cardinal.aleph0_le_mk _)
  simpa only [Cardinal.lift_id] using (Cardinal.mk_congr e.toEquiv).trans hcard

end Filter.Product

end SteinitzAx

end
