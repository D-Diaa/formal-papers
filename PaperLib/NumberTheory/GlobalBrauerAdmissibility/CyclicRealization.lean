module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.AdmissibleGroup
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex

import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Chebotarev.AuxiliaryPrime
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# Cyclic Galois Realizations, Two-Place Brauer Constructions, and Biquadratic Admissibility

Following M. Schacher (*Subfields of division rings, I*, Journal of Algebra **9** (1968), §§2–6),
this module establishes the inverse Galois realization and global Brauer admissibility of finite
cyclic groups over arbitrary number fields, general two-place local-degree criteria for Brauer
admissibility, local completion degrees of biquadratic extensions over $\mathbb{Q}$, and global
$\mathbb{Q}$-admissibility of the Klein four-group and its odd-order cyclic direct products, all
under standard Lean axioms:

1. **Full-local-degree primes and inverse Galois realization for cyclic groups**
   (`PaperLib.NumberField`):
   - For every finite cyclic Galois extension $L/K$ of number fields, infinitely many height-one
     primes $v$ of $\mathcal{O}_K$ satisfy $[L_w : K_v] = [L : K]$ at every prime $w \mid v$ of
     $\mathcal{O}_L$ (`infinite_setOf_forall_finrank_adicCompletion_eq_finrank`), furnishing at
     least two distinct finite places of full local degree
     (`exists_ne_forall_finrank_adicCompletion_eq_finrank`).
   - Over every number field $K$, every positive degree $m > 0$ is realized by a cyclic Galois
     number-field extension $L/K$ (`exists_isGalois_isCyclic_finrank_eq`), cut out inside a prime
     cyclotomic extension $K(\zeta_q)/K$ at an unramified rational prime $q \equiv 1 \pmod{m}$, and
     every finite cyclic group $G$ is realized as $\mathrm{Gal}(L/K)$
     (`exists_isGalois_mulEquiv_of_isCyclic`).
2. **Local completion degrees of biquadratic extensions over $\mathbb{Q}$**
   (`PaperLib.NumberField`):
   - For any quartic Galois number field $L/\mathbb{Q}$ containing square roots of a rational
     prime $p$ and a quadratic nonresidue $q \bmod p$, every prime $w$ of $\mathcal{O}_L$ above $p$
     has full local degree $[L_w : \mathbb{Q}_v] = 4$ (`finrank_adicCompletion_eq_four_of_sq_eq`).
3. **Two-place Brauer constructions and global admissibility** (`PaperLib.Algebra`):
   - Any finite number-field extension $L/K$ with two distinct finite places of full local degree
     admits global Brauer classes of index and period $[L : K]$ split by $L$ with prescribed
     opposite local Hasse invariants at those two places
     (`exists_brauerGroup_of_two_places_finrank_eq`), and is Brauer-admissible whenever $L/K$ is
     Galois (`isBrauerAdmissibleExtension_of_two_places_finrank_eq`).
   - Over every number field $K$, every finite cyclic Galois extension $L/K$ is Brauer-admissible
     (`isBrauerAdmissibleExtension_of_isCyclic`) and every finite cyclic group $G$ is $K$-admissible
     (`isBrauerAdmissibleGroup_of_isCyclic`).
   - Over $\mathbb{Q}$, the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` is
     $\mathbb{Q}$-admissible (`isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod`), as is
     `Multiplicative (ZMod 2 × ZMod 2) × H` for every finite cyclic group $H$ of odd order
     (`isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_prod_of_odd`).

## Main results

* `PaperLib.NumberField.infinite_setOf_forall_finrank_adicCompletion_eq_finrank`,
  `PaperLib.NumberField.exists_ne_forall_finrank_adicCompletion_eq_finrank`:
  Chebotarev infinitude and distinct-pair existence of full-local-degree finite places for cyclic
  Galois extensions of number fields.
* `PaperLib.NumberField.exists_isGalois_isCyclic_finrank_eq`,
  `PaperLib.NumberField.exists_isGalois_mulEquiv_of_isCyclic`:
  inverse Galois realization of every positive degree $m$ and every finite cyclic group $G$ over any
  number field $K$.
* `PaperLib.NumberField.finrank_adicCompletion_eq_four_of_sq_eq`:
  full local completion degree $4$ at a prime $p$ for quartic Galois number fields over $\mathbb{Q}$
  containing square roots of $p$ and a quadratic nonresidue modulo $p$.
* `PaperLib.Algebra.exists_brauerGroup_of_two_places_finrank_eq`,
  `PaperLib.Algebra.isBrauerAdmissibleExtension_of_two_places_finrank_eq`:
  global Brauer class realization and Brauer admissibility from two distinct finite places of full
  local degree.
* `PaperLib.Algebra.isBrauerAdmissibleExtension_of_isCyclic`,
  `PaperLib.Algebra.isBrauerAdmissibleGroup_of_isCyclic`:
  global Brauer admissibility of finite cyclic Galois extensions and finite cyclic groups over
  arbitrary number fields.
* `PaperLib.Algebra.isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod`,
  `PaperLib.Algebra.isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_prod_of_odd`:
  global $\mathbb{Q}$-admissibility of the Klein four-group and its direct products with finite
  cyclic groups of odd order.

## References

* M. M. Schacher, *Subfields of division rings, I*, Journal of Algebra **9** (1968), 451--477.
  DOI: `10.1016/0021-8693(68)90015-x`.
* D. J. Saltman, *Lectures on Division Algebras*, CBMS Regional Conference Series in Mathematics,
  vol. 94, American Mathematical Society, 1999. DOI: `10.1090/cbms/094`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 322,
  Springer-Verlag, Berlin, 1999. DOI: `10.1007/978-3-662-03983-0`.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der mathematischen Wissenschaften, vol. 323, Springer-Verlag, Berlin, 2008.
  DOI: `10.1007/978-3-540-37889-1`.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics, vol. 101, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9780511607219`.
* G. Malle and B. H. Matzat, *Inverse Galois Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 1999. DOI: `10.1007/978-3-662-12123-8`.
-/

public section

open IsDedekindDomain Module Polynomial IntermediateField
open scoped NumberField Pointwise AdicCompletionExtension IsMulCommutative

namespace PaperLib.NumberField

/-! ### Full-local-degree primes for cyclic Galois extensions of number fields -/

section CyclicLocalDegree

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

/-- **Chebotarev infinitude of full-local-degree places for cyclic extensions**: for every finite
cyclic Galois extension `L/K` of number fields, infinitely many height-one primes `v` of `𝓞 K`
satisfy `finrank (v.adicCompletion K) (w.adicCompletion L) = finrank K L` at every prime `w` of
`𝓞 L` lying above `v`. -/
theorem infinite_setOf_forall_finrank_adicCompletion_eq_finrank :
    {v : HeightOneSpectrum (𝓞 K) |
      ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        finrank (v.adicCompletion K) (w.adicCompletion L) = finrank K L}.Infinite := by
  obtain ⟨σ, hσ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic (L ≃ₐ[K] L)›
  refine (_root_.NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).mono ?_
  intro v hv w _
  obtain ⟨⟨Q, hQp, hQover⟩, hFrob⟩ :=
    _root_.NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have : Q.IsPrime := hQp
  have : Q.LiesOver v.asIdeal := hQover
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    _root_.NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  have hQstab : MulAction.stabilizer (L ≃ₐ[K] L) Q = ⊤ := by
    rw [← Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q hFrob, hσ]
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q w.asIdeal (L ≃ₐ[K] L)
  have hwstab : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊤ := by
    rw [← hτ, MulAction.stabilizer_smul_eq_stabilizer_map_conj, hQstab,
      Subgroup.map_top_of_surjective _ (MulAut.conj τ).surjective]
  rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w, hwstab,
    Subgroup.card_top, IsGalois.card_aut_eq_finrank]

/-- **Distinct full-local-degree places for cyclic extensions**: for every finite cyclic Galois
extension `L/K` of number fields, there exist two distinct height-one primes `v₁ ≠ v₂` of `𝓞 K`
such that every prime of `𝓞 L` above `v₁` or `v₂` has full local degree `finrank K L`. -/
theorem exists_ne_forall_finrank_adicCompletion_eq_finrank :
    ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
      (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
        finrank (v₁.adicCompletion K) (w₁.adicCompletion L) = finrank K L) ∧
      (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
        finrank (v₂.adicCompletion K) (w₂.adicCompletion L) = finrank K L) := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ :=
    (infinite_setOf_forall_finrank_adicCompletion_eq_finrank K L).nontrivial
  exact ⟨v₁, v₂, hne, hv₁, hv₂⟩

end CyclicLocalDegree

/-! ### Inverse Galois realization of finite cyclic groups over arbitrary number fields -/

section CyclicRealization

universe u v

/-- **Inverse Galois realization of cyclic extensions of prescribed degree**: over every number
field `K` and for every positive integer `m > 0`, there exists a cyclic Galois number-field
extension `L/K` with `finrank K L = m`. -/
theorem exists_isGalois_isCyclic_finrank_eq (K : Type u) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      IsCyclic (L ≃ₐ[K] L) ∧ finrank K L = m := by
  obtain ⟨q, hq, -, -, hmdvd, -, -, hirr⟩ := _root_.NumberField.exists_auxiliaryPrime K K m 0 hm.ne'
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let E := CyclotomicField q K
  have : NumberField E := IsCyclotomicExtension.numberField {q} K E
  have : IsGalois K E := IsCyclotomicExtension.isGalois {q} K E
  let e : (E ≃ₐ[K] E) ≃* (ZMod q)ˣ := IsCyclotomicExtension.autEquivPow E hirr
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  have : IsCyclic (E ≃ₐ[K] E) := e.symm.isCyclic.mp inferInstance
  have hcardE : Nat.card (E ≃ₐ[K] E) = q - 1 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E ≃ₐ[K] E)
  have hgz : Subgroup.zpowers g = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g).trans hg)
  let N : Subgroup (E ≃ₐ[K] E) := Subgroup.zpowers (g ^ (m : ℤ))
  have : N.Normal := Subgroup.normal_of_isMulCommutative N
  let L := IntermediateField.fixedField N
  have : NumberField L := _root_.NumberField.of_tower ℚ E L
  have : IsGalois K L := inferInstance
  let eQ : ((E ≃ₐ[K] E) ⧸ N) ≃* (L ≃ₐ[K] L) := IsGalois.normalAutEquivQuotient N
  have : IsCyclic ((E ≃ₐ[K] E) ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hcycL : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_surjective eQ eQ.surjective
  have hfinL : finrank K L = m := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr eQ.toEquiv, ← Subgroup.index_eq_card,
      Subgroup.index_zpowers_zpow hgz (m : ℤ), hg, hcardE, Int.gcd_natCast_natCast,
      Nat.gcd_eq_left hmdvd]
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hcycL, hfinL⟩

/-- **Inverse Galois realization of finite cyclic groups over number fields**: for every number
field `K` and every finite cyclic group `G`, there exists a finite Galois extension `L/K` of number
fields whose Galois group `L ≃ₐ[K] L` is multiplicatively isomorphic to `G`. -/
theorem exists_isGalois_mulEquiv_of_isCyclic (K : Type u) [Field K] [NumberField K]
    (G : Type v) [Group G] [Finite G] [IsCyclic G] :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      Nonempty ((L ≃ₐ[K] L) ≃* G) := by
  obtain ⟨L, hLf, hLnf, hLa, hLgal, hLcyc, hLdeg⟩ :=
    exists_isGalois_isCyclic_finrank_eq K (Nat.card_pos (α := G))
  let _ := hLf; let _ := hLnf; let _ := hLa
  exact ⟨L, hLf, hLnf, hLa, hLgal,
    ⟨mulEquivOfCyclicCardEq (IsGalois.card_aut_eq_finrank K L |>.trans hLdeg)⟩⟩

end CyclicRealization

/-! ### Local completion degree of biquadratic extensions over $\mathbb{Q}$ -/

section BiquadraticLocalDegree

/-- **Full local degree in biquadratic extensions over `ℚ`**: if `L/ℚ` is a quartic Galois number
field containing square roots `s` of a prime `p` and `t` of a quadratic nonresidue `q` modulo `p`,
then every prime `w` of `𝓞 L` lying above the finite place `v` of norm `p` has local completion
degree `[L_w : ℚ_v] = 4`. -/
theorem finrank_adicCompletion_eq_four_of_sq_eq
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] {p q : ℕ} (hp : p.Prime)
    (hq_nsq : ¬ IsSquare (q : ZMod p))
    {s t : L} (hs : s ^ 2 = (p : L)) (ht : t ^ 2 = (q : L))
    (hdeg : finrank ℚ L = 4)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    finrank (v.adicCompletion ℚ) (w.adicCompletion L) = 4 := by
  have hs_int : IsIntegral ℤ s := ⟨X ^ 2 - C (p : ℤ),
    monic_X_pow_sub_C _ two_ne_zero, by simp [hs]⟩
  have ht_int : IsIntegral ℤ t := ⟨X ^ 2 - C (q : ℤ),
    monic_X_pow_sub_C _ two_ne_zero, by simp [ht]⟩
  let s₀ : 𝓞 L := ⟨s, hs_int⟩
  let t₀ : 𝓞 L := ⟨t, ht_int⟩
  have hs₀ : s₀ ^ 2 = (p : 𝓞 L) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, map_natCast, show algebraMap (𝓞 L) L s₀ = s from rfl, hs]
  have ht₀ : t₀ ^ 2 = (q : 𝓞 L) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, map_natCast, show algebraMap (𝓞 L) L t₀ = t from rfl, ht]
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    have hlo := Rat.HeightOneSpectrum.liesOver_span_absNorm v w.asIdeal
    rwa [hv] at hlo
  have hram_dvd : 2 ∣ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    have hval := w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p)
    rw [← hs₀, map_pow] at hval
    have hs₀_ne : w.intValuation s₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hval
      exact WithZero.exp_ne_zero hval.symm
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hs₀_ne
    have hk' : w.intValuation s₀ = WithZero.exp k.toAdd := by
      simpa [WithZero.exp] using hk.symm
    rw [hk', ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hval
    have hkeq : 2 * k.toAdd = -(w.asIdeal.ramificationIdx ℤ : ℤ) := WithZero.exp_injective hval
    exact Int.ofNat_dvd.mp ⟨-k.toAdd, by omega⟩
  have hram_ge : 2 ≤ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
    refine Nat.le_of_dvd ?_ hram_dvd
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact w.asIdeal.ramificationIdx_pos ℤ
  have hinert_ge : 2 ≤ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
    rw [Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
    have hunder : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := (w.asIdeal.over_def _).symm
    have hpZ : (Ideal.span {(p : ℤ)}).IsMaximal :=
      have : Fact p.Prime := ⟨hp⟩
      Int.ideal_span_isMaximal_of_prime p
    have : (w.asIdeal.under ℤ).IsMaximal := hunder ▸ hpZ
    have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
    let _ := Ideal.Quotient.field (w.asIdeal.under ℤ)
    let _ := Ideal.Quotient.field w.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isMaximal (w.asIdeal.under ℤ) w.asIdeal]
    by_contra! hlt
    have hpos_f : 0 < finrank (ℤ ⧸ w.asIdeal.under ℤ) (𝓞 L ⧸ w.asIdeal) := finrank_pos
    have hf1 : finrank (ℤ ⧸ w.asIdeal.under ℤ) (𝓞 L ⧸ w.asIdeal) = 1 := by omega
    have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf1
    obtain ⟨a, ha⟩ := hbij.2 (Ideal.Quotient.mk w.asIdeal t₀)
    have ha2 : a ^ 2 = (q : ℤ ⧸ w.asIdeal.under ℤ) :=
      hbij.1 (by rw [map_pow, ha, ← map_pow, ht₀, map_natCast, map_natCast])
    let eZ : (ℤ ⧸ w.asIdeal.under ℤ) ≃+* ZMod p :=
      (Ideal.quotEquivOfEq hunder).trans (Int.quotientSpanNatEquivZMod p)
    exact hq_nsq ⟨eZ a, by rw [← sq, ← map_pow, ha2, map_natCast]⟩
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hge4 : 4 ≤ finrank (v.adicCompletion ℚ) (w.adicCompletion L) := by
    rw [HeightOneSpectrum.finrank_adicCompletion v w]
    exact le_trans (by norm_num : 4 ≤ 2 * 2) (Nat.mul_le_mul hram_ge hinert_ge)
  have hle4 : finrank (v.adicCompletion ℚ) (w.adicCompletion L) ≤ 4 := by
    rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w, ← hdeg,
      ← IsGalois.card_aut_eq_finrank ℚ L]
    exact Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)
  exact le_antisymm hle4 hge4

end BiquadraticLocalDegree

end PaperLib.NumberField

/-! ### Global Brauer admissibility of cyclic groups and non-cyclic biquadratic groups -/

namespace PaperLib.Algebra

open _root_.NumberField TauCeti.Algebra TauCeti.BrauerGroup

universe v

/-- **Two-place global Brauer class construction**: given a finite extension `L/K` of number fields
with two distinct height-one primes `v₁ ≠ v₂` of `𝓞 K` of full local degree `[L_w : K_{v_i}] =
[L : K]` and opposite local invariants `r₁ + r₂ = 0` in `ℚ/ℤ` of additive order `[L : K]`, there
exists `x : BrauerGroup K` of Schur index and period `[L : K]` split by `L`, with local Hasse
invariants `r₁` at `v₁`, `r₂` at `v₂`, and `0` at every other finite and archimedean place. -/
theorem exists_brauerGroup_of_two_places_finrank_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    (v₁ v₂ : HeightOneSpectrum (𝓞 K)) (hne : v₁ ≠ v₂)
    (r₁ r₂ : AddCircle (1 : ℚ)) (hr_sum : r₁ + r₂ = 0)
    (hr₁_ord : addOrderOf r₁ = finrank K L)
    (hv₁ : ∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
      finrank (v₁.adicCompletion K) (w₁.adicCompletion L) = finrank K L)
    (hv₂ : ∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
      finrank (v₂.adicCompletion K) (w₂.adicCompletion L) = finrank K L) :
    ∃ x : BrauerGroup K,
      PaperLib.BrauerGroup.index x = finrank K L ∧ _root_.orderOf x = finrank K L ∧
      baseChange K L x = 1 ∧
      finiteInvAt K v₁ (Additive.ofMul x) = r₁ ∧
      finiteInvAt K v₂ (Additive.ofMul x) = r₂ ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ≠ v₁ → v ≠ v₂ →
        finiteInvAt K v (Additive.ofMul x) = 0) ∧
      ∀ w : _root_.NumberField.InfinitePlace K, infiniteInvAt K w (Additive.ofMul x) = 0 := by
  have hr₂_neg : r₂ = -r₁ := eq_neg_of_add_eq_zero_right hr_sum
  obtain ⟨x, hx_idx, hx_ord, hinv₁, hinv₂, hinv_other, hinv_inf⟩ :=
    exists_brauerGroup_two_places K v₁ v₂ hne r₁
  have hsplit : baseChange K L x = 1 := by
    rw [baseChange_eq_one_iff_forall_places K L x]
    refine ⟨fun v w _ ↦ ?_, fun v w _ _ hram ↦ absurd (hinv_inf v) hram⟩
    rw [index_eq_addOrderOf_localInv, ← finiteInvAt_ofMul_eq_localInv_baseChange]
    by_cases h1 : v = v₁
    · subst h1; rw [hinv₁, hr₁_ord, hv₁ w]
    · by_cases h2 : v = v₂
      · subst h2; rw [hinv₂, addOrderOf_neg, hr₁_ord, hv₂ w]
      · rw [hinv_other v h1 h2, addOrderOf_zero]; exact one_dvd _
  exact ⟨x, hx_idx.trans hr₁_ord, hx_ord.trans hr₁_ord, hsplit, hinv₁,
    hr₂_neg ▸ hinv₂, hinv_other, hinv_inf⟩

/-- **Two-place global Brauer admissibility criterion**: a finite Galois extension `L/K` of number
fields admitting two distinct height-one primes `v₁ ≠ v₂` of `𝓞 K` at which every prime above
`v₁` or `v₂` has full local completion degree `[L_w : K_{v_i}] = [L : K]` is Brauer-admissible. -/
theorem isBrauerAdmissibleExtension_of_two_places_finrank_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    [IsGalois K L]
    (h : ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
      (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
        finrank (v₁.adicCompletion K) (w₁.adicCompletion L) = finrank K L) ∧
      (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
        finrank (v₂.adicCompletion K) (w₂.adicCompletion L) = finrank K L)) :
    IsBrauerAdmissibleExtension K L := by
  obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := h
  set n := finrank K L
  let qn : ℚ := (1 : ℚ) / (n : ℚ)
  let r : AddCircle (1 : ℚ) := (qn : AddCircle (1 : ℚ))
  have hr_ord : addOrderOf r = n :=
    AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (finrank_pos (R := K) (M := L))
  obtain ⟨x, hx_idx, -, hsplit, -⟩ :=
    exists_brauerGroup_of_two_places_finrank_eq K L v₁ v₂ hne r (-r) (add_neg_cancel r)
      hr_ord hv₁ hv₂
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  exact (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L)).mpr
    ⟨x, hsplit, hx_idx⟩

/-- **Global Brauer admissibility of cyclic Galois extensions**:
over every number field `K`, every finite cyclic Galois extension `L/K` is Brauer-admissible. -/
theorem isBrauerAdmissibleExtension_of_isCyclic
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    IsBrauerAdmissibleExtension K L :=
  isBrauerAdmissibleExtension_of_two_places_finrank_eq K L
    (PaperLib.NumberField.exists_ne_forall_finrank_adicCompletion_eq_finrank K L)

/-- **Global admissibility of finite cyclic groups over arbitrary number fields**: over every
number field `K`, every finite cyclic group `G` is `K`-admissible. -/
theorem isBrauerAdmissibleGroup_of_isCyclic
    (K : Type) [Field K] [NumberField K] (G : Type v) [Group G] [Finite G] [IsCyclic G] :
    IsBrauerAdmissibleGroup K G := by
  obtain ⟨L, hLf, hLnf, hLa, hLgal, ⟨eG⟩⟩ :=
    PaperLib.NumberField.exists_isGalois_mulEquiv_of_isCyclic K G
  let _ := hLf; let _ := hLnf; let _ := hLa; let _ := hLgal
  have : IsCyclic (L ≃ₐ[K] L) := eG.symm.isCyclic.mp inferInstance
  have hL : IsBrauerAdmissibleExtension K L := isBrauerAdmissibleExtension_of_isCyclic K L
  exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension (hL := hL) eG

private noncomputable def biquadraticGaloisEquivOfAdjoinEqTop
    {K L : Type*} [Field K] [Field L] [_root_.Algebra K L] [NeZero (2 : K)]
    {d : Fin 2 → K} {root : Fin 2 → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (htop : adjoin K (Set.range root) = ⊤)
    (hindep : ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    (L ≃ₐ[K] L) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  let eL : ↥(adjoin K (Set.range root)) ≃ₐ[K] L :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let eFin2 : (Fin 2 → ZMod 2) ≃+ ZMod 2 × ZMod 2 :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  eL.autCongr.symm.trans <|
    (TauCeti.Multiquadratic.galoisGroupEquiv hroot hindep).trans eFin2.toMultiplicative

private lemma exists_sq_eq_of_splittingField (p q : ℕ) :
    let L := Polynomial.SplittingField ((X ^ 2 - (p : ℚ[X])) * (X ^ 2 - (q : ℚ[X])))
    ∃ s t : L, s ^ 2 = (p : L) ∧ t ^ 2 = (q : L) ∧
      adjoin ℚ (Set.range (![s, t] : Fin 2 → L)) = ⊤ := by
  intro L
  let f : ℚ[X] := (X ^ 2 - (p : ℚ[X])) * (X ^ 2 - (q : ℚ[X]))
  have hCp : (p : ℚ[X]) = C (p : ℚ) := (map_natCast C p).symm
  have hCq : (q : ℚ[X]) = C (q : ℚ) := (map_natCast C q).symm
  have hfp : X ^ 2 - C (p : ℚ) ∣ f := ⟨X ^ 2 - (q : ℚ[X]), by dsimp only [f]; rw [hCp]⟩
  have hfq : X ^ 2 - C (q : ℚ) ∣ f := ⟨X ^ 2 - (p : ℚ[X]), by dsimp only [f]; rw [hCq, mul_comm]⟩
  have hf0 : f ≠ 0 :=
    mul_ne_zero (hCp ▸ X_pow_sub_C_ne_zero (by norm_num) (p : ℚ))
      (hCq ▸ X_pow_sub_C_ne_zero (by norm_num) (q : ℚ))
  have hspp : ((X ^ 2 - C (p : ℚ)).map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf0) (Polynomial.map_dvd _ hfp)
  have hspq : ((X ^ 2 - C (q : ℚ)).map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf0) (Polynomial.map_dvd _ hfq)
  obtain ⟨s, hs0⟩ := hspp.exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨t, ht0⟩ := hspq.exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)
  have hs : s ^ 2 = (p : L) := by simpa [sub_eq_zero] using hs0
  have ht : t ^ 2 = (q : L) := by simpa [sub_eq_zero] using ht0
  refine ⟨s, t, hs, ht, le_antisymm le_top ?_⟩
  have hs_mem : s ∈ adjoin ℚ (Set.range (![s, t] : Fin 2 → L)) :=
    subset_adjoin ℚ _ ⟨0, rfl⟩
  have ht_mem : t ∈ adjoin ℚ (Set.range (![s, t] : Fin 2 → L)) :=
    subset_adjoin ℚ _ ⟨1, rfl⟩
  have hsub :
      f.rootSet L ⊆ ((adjoin ℚ (Set.range (![s, t] : Fin 2 → L))).toSubalgebra : Set _) := by
    intro r hr
    rw [mem_rootSet_of_ne hf0, aeval_mul, mul_eq_zero] at hr
    rcases hr with hrp | hrq
    · have hr2 : r ^ 2 = s ^ 2 := by
        have : r ^ 2 = (p : L) := by
          rw [map_sub, map_pow, aeval_X, map_natCast, sub_eq_zero] at hrp
          exact hrp
        exact this.trans hs.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2 with rfl | rfl
      · exact hs_mem
      · exact neg_mem hs_mem
    · have hr2 : r ^ 2 = t ^ 2 := by
        have : r ^ 2 = (q : L) := by
          rw [map_sub, map_pow, aeval_X, map_natCast, sub_eq_zero] at hrq
          exact hrq
        exact this.trans ht.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2 with rfl | rfl
      · exact ht_mem
      · exact neg_mem ht_mem
  have halg : _root_.Algebra.adjoin ℚ (f.rootSet L) = ⊤ := SplittingField.adjoin_rootSet f
  intro x _
  have hx : x ∈ _root_.Algebra.adjoin ℚ (f.rootSet L) := by rw [halg]; trivial
  exact _root_.Algebra.adjoin_le
    (S := (adjoin ℚ (Set.range (![s, t] : Fin 2 → L))).toSubalgebra) hsub hx

/-- **Non-cyclic global admissibility over `ℚ`**: the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2 × ZMod 2)) := by
  let L := Polynomial.SplittingField ((X ^ 2 - (3 : ℚ[X])) * (X ^ 2 - (5 : ℚ[X])))
  have _ : NumberField L := _root_.NumberField.of_module_finite ℚ L
  obtain ⟨s, t, hs, ht, htop⟩ := exists_sq_eq_of_splittingField 3 5
  have hroot : ∀ i, (![s, t] : Fin 2 → L) i ^ 2 = algebraMap ℚ L ((![3, 5] : Fin 2 → ℕ) i : ℚ) := by
    intro i
    fin_cases i <;> simp [hs, ht]
  have hindep := TauCeti.Multiquadratic.not_isSquare_prod_primes_of_injective
    (![3, 5] : Fin 2 → ℕ) (by decide) (by decide)
  have _ : IsGalois ℚ L := TauCeti.Multiquadratic.isGalois_of_adjoin_eq_top hroot htop
  have hdeg : finrank ℚ L = 4 := by
    have h := TauCeti.Multiquadratic.finrank_adjoin_range hroot hindep
    rw [htop, IntermediateField.finrank_top'] at h
    simpa using h
  let e : (L ≃ₐ[ℚ] L) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    biquadraticGaloisEquivOfAdjoinEqTop hroot htop hindep
  obtain ⟨v₃, hv₃⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 3)
  obtain ⟨v₅, hv₅⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 5)
  have hne : v₃ ≠ v₅ := fun h ↦ by have := hv₃.symm.trans (h ▸ hv₅); omega
  have hL : IsBrauerAdmissibleExtension ℚ L :=
    isBrauerAdmissibleExtension_of_two_places_finrank_eq ℚ L
      ⟨v₃, v₅, hne,
        fun w₃ _ ↦ (PaperLib.NumberField.finrank_adicCompletion_eq_four_of_sq_eq
          (p := 3) (q := 5) (by decide) (by decide) hs ht hdeg v₃ hv₃ w₃).trans hdeg.symm,
        fun w₅ _ ↦ (PaperLib.NumberField.finrank_adicCompletion_eq_four_of_sq_eq
          (p := 5) (q := 3) (by decide) (by decide) ht hs hdeg v₅ hv₅ w₅).trans hdeg.symm⟩
  exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension (hL := hL) e

/-- For every finite cyclic group `H` of odd cardinality `Odd (Nat.card H)`, the direct product
`Multiplicative (ZMod 2 × ZMod 2) × H` is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_prod_of_odd
    (H : Type v) [Group H] [Finite H] [IsCyclic H] (hodd : Odd (Nat.card H)) :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2 × ZMod 2) × H) := by
  have : IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2 × ZMod 2)) :=
    isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod
  have : IsBrauerAdmissibleGroup ℚ H := isBrauerAdmissibleGroup_of_isCyclic ℚ H
  have hcard4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 2 × ZMod 2))) (Nat.card H) := by
    rw [hcard4]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow_left 2
  exact IsBrauerAdmissibleGroup.prod_of_coprime hcop

end PaperLib.Algebra
