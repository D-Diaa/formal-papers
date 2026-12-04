module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Polynomial.ContentIdeal

import PaperLib.RingTheory.Krull.CohenSeidenberg.PrimeChainDimension
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Rat.Init
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Prüfer Invertibility, Ideal Distributivity, Chinese Remainder, and Flatness

This module develops the multiplicative ideal theory of Prüfer domains via Mathlib's canonical
fractional-ideal invertibility condition for nonzero finitely generated ideals and its relation to
Bézout domains (`IsBezout`), culminating in Jensen's nine-fold characterization theorem (using
Mathlib's canonical `Polynomial.contentIdeal` for Gauss's content-ideal multiplicativity), ideal
arithmetic identities, flatness of torsion-free modules, overring permanence, polynomial Krull
dimension, and the Dedekind domain equivalence.

## Main Declarations

* `RingTheory.KrullPrueferHomol.pruefer_invertible_iff_fractionRing`,
  `RingTheory.KrullPrueferHomol.pruefer_invertible_of_isBezout`,
  `RingTheory.KrullPrueferHomol.pruefer_invertible_of_valuationRing`,
  `RingTheory.KrullPrueferHomol.pruefer_invertible_of_isDedekindDomain`: fraction-field
  independence and Bézout/valuation/Dedekind sufficiency for fractional-ideal invertibility.
* `RingTheory.KrullPrueferHomol.pruefer_tfae_invertible_distributive_chinese`: Jensen's
  nine-fold characterization via fractional-ideal invertibility of nonzero finitely generated
  ideals, two-generated invertibility, prime and maximal valuation localizations, ideal lattice
  distributivity, colon-ideal distributivity over finitely generated ideals, the finite Chinese
  remainder property, integral closure with `a * b = r * a ^ 2 + s * b ^ 2`, and Gauss's
  content-ideal multiplicativity
  `Polynomial.contentIdeal (f * g) = Polynomial.contentIdeal f * Polynomial.contentIdeal g`.
* `RingTheory.KrullPrueferHomol.pruefer_flat_iff_torsion_eq_bot`,
  `RingTheory.KrullPrueferHomol.pruefer_flat_iff_isTorsionFree`,
  `RingTheory.KrullPrueferHomol.pruefer_flat_ideal`,
  `RingTheory.KrullPrueferHomol.pruefer_overring_invertible`,
  `RingTheory.KrullPrueferHomol.pruefer_krullDim_polynomialRing`,
  `RingTheory.KrullPrueferHomol.pruefer_noetherian_iff_dedekind`: flatness criteria, overring
  permanence, univariate polynomial Krull dimension `dim R[X] = 1 + dim R`, and Dedekind
  equivalence.
* Concrete positive and negative separation witnesses on `ℤ`, `ℚ`, `ℤ[X]`, and
  `MvPolynomial (Fin 2) ℚ`.

All results are proved from standard Lean axioms.
-/

public section

open scoped nonZeroDivisors
open Polynomial

universe u v

namespace RingTheory.KrullPrueferHomol

/-! ### Fractional-Ideal Invertibility, Bézout Bridges, and Polynomial Content Ideals -/

/-- Fraction-field independence of the Prüfer invertibility property: for any fraction field `K`
of `R`, every nonzero finitely generated ideal of `R` is invertible in `FractionRing R` if and only
if every nonzero finitely generated ideal of `R` is invertible in `FractionalIdeal R⁰ K`. -/
theorem pruefer_invertible_iff_fractionRing {R : Type u} (K : Type v) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) *
        (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ I : Ideal R, I.FG → I ≠ ⊥ →
        (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 := by
  let e := FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K
  refine forall₃_congr fun I _ _ ↦ ?_
  rw [FractionalIdeal.mul_inv_cancel_iff_isUnit, FractionalIdeal.mul_inv_cancel_iff_isUnit]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [e, FractionalIdeal.canonicalEquiv_coeIdeal] using h.map e
  · have h' : IsUnit (e (I : FractionalIdeal R⁰ (FractionRing R))) := by
      simpa [e, FractionalIdeal.canonicalEquiv_coeIdeal] using h
    simpa [e] using h'.map e.symm

/-- Every Bézout domain (`[IsDomain R] [IsBezout R]`) has invertible nonzero finitely generated
ideals. -/
theorem pruefer_invertible_of_isBezout {R : Type u} [CommRing R] [IsDomain R] [IsBezout R] :
    ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ =
        1 := by
  intro I hfg hne
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG I hfg).principal
  have ha' : I = Ideal.span {a} := ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hne
    rw [ha', Ideal.span_singleton_eq_bot]
  rw [ha']
  exact FractionalIdeal.coeIdeal_span_singleton_mul_inv (FractionRing R) ha0

/-- Every valuation domain has invertible nonzero finitely generated ideals. -/
theorem pruefer_invertible_of_valuationRing {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] :
    ∀ I : Ideal V, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal V⁰ (FractionRing V)) * (I : FractionalIdeal V⁰ (FractionRing V))⁻¹ = 1 :=
  pruefer_invertible_of_isBezout

/-- Every Dedekind domain has invertible nonzero finitely generated ideals. -/
theorem pruefer_invertible_of_isDedekindDomain {R : Type u} [CommRing R] [IsDedekindDomain R] :
    ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 :=
  fun I _ hne ↦ FractionalIdeal.coeIdeal_mul_inv I hne

/-! ### Private Helpers for Jensen's Nine-Fold Characterization -/

private theorem exists_notMem_mul_mem_of_map_le {R : Type u} [CommRing R] [IsDomain R]
    {m : Ideal R} [m.IsPrime] {A B : Ideal R} {x : R}
    (hxAB : x ∈ A ⊔ B)
    (hAB : A.map (algebraMap R (Localization.AtPrime m)) ≤
      B.map (algebraMap R (Localization.AtPrime m))) :
    ∃ s ∉ m, s * x ∈ B := by
  let f := algebraMap R (Localization.AtPrime m)
  have hfx : f x ∈ B.map f := by
    have h1 : f x ∈ (A ⊔ B).map f := Ideal.mem_map_of_mem f hxAB
    rw [Ideal.map_sup, sup_eq_right.mpr hAB] at h1
    exact h1
  rw [IsLocalization.mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)] at hfx
  obtain ⟨⟨b, ⟨s, hs⟩⟩, hsb⟩ := hfx
  dsimp only [f] at hsb
  refine ⟨s, hs, ?_⟩
  have hsb' : s * x = b.1 := IsLocalization.injective (Localization.AtPrime m)
    m.primeCompl_le_nonZeroDivisors (by
      rw [map_mul, mul_comm (algebraMap R (Localization.AtPrime m) s)]
      exact hsb)
  exact hsb' ▸ b.2

private lemma mem_ideal_of_forall_maximal {R : Type u} [CommRing R] (I : Ideal R) (x : R)
    (h : ∀ (m : Ideal R) [m.IsMaximal], I.colon {x} ≤ m → False) : x ∈ I := by
  by_cases hL : I.colon {x} = ⊤
  · have h1 : (1 : R) ∈ I.colon {x} := hL ▸ Submodule.mem_top
    simpa [Submodule.mem_colon_singleton] using h1
  · obtain ⟨m, hm_max, hLm⟩ := Ideal.exists_le_maximal (I.colon {x}) hL
    let _ : m.IsMaximal := hm_max
    exact False.elim (h m hLm)

private theorem prufer_3_to_4 {R : Type u} [CommRing R] [IsDomain R]
    (h3 : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)) :
    ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  intro I J K
  refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  intro x ⟨hxI, hxJK⟩
  refine mem_ideal_of_forall_maximal ((I ⊓ J) ⊔ (I ⊓ K)) x fun m _ hLm ↦ ?_
  have : m.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hval : ValuationRing (Localization.AtPrime m) := h3 m
  rcases (PreValuationRing.iff_ideal_total.mp inferInstance).total
      (J.map (algebraMap R (Localization.AtPrime m)))
      (K.map (algebraMap R (Localization.AtPrime m))) with hJK | hKJ
  · obtain ⟨s, hsm, hsxK⟩ := exists_notMem_mul_mem_of_map_le hxJK hJK
    have hsx : s * x ∈ (I ⊓ J) ⊔ (I ⊓ K) :=
      Ideal.mem_sup_right ⟨I.mul_mem_left s hxI, hsxK⟩
    exact absurd (hLm (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hsx))) hsm
  · obtain ⟨s, hsm, hsxJ⟩ := exists_notMem_mul_mem_of_map_le (sup_comm J K ▸ hxJK) hKJ
    have hsx : s * x ∈ (I ⊓ J) ⊔ (I ⊓ K) :=
      Ideal.mem_sup_left ⟨I.mul_mem_left s hxI, hsxJ⟩
    exact absurd (hLm (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hsx))) hsm

private theorem dvd_of_mul_eq_mul_of_notMem {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    {u a b s : R} (hu : u ∉ p) (h : u * b = a * s) :
    algebraMap R (Localization.AtPrime p) a ∣ algebraMap R (Localization.AtPrime p) b := by
  obtain ⟨w, hw⟩ := IsLocalization.map_units (Localization.AtPrime p) (⟨u, hu⟩ : p.primeCompl)
  refine ⟨algebraMap R (Localization.AtPrime p) s * ↑w⁻¹, ?_⟩
  have h' := congrArg (algebraMap R (Localization.AtPrime p)) h
  rw [map_mul, map_mul, ← hw] at h'
  calc algebraMap R (Localization.AtPrime p) b
      = ↑w⁻¹ * (↑w * algebraMap R (Localization.AtPrime p) b) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = algebraMap R (Localization.AtPrime p) a *
          (algebraMap R (Localization.AtPrime p) s * ↑w⁻¹) := by rw [h']; ring

private theorem valuationRing_atPrime_of_bezout_partition {R : Type u} [CommRing R] [IsDomain R]
    (p : Ideal R) [hp : p.IsPrime]
    (hpart : ∀ a b : R, b ≠ 0 → ∃ u v r s : R, u + v = 1 ∧ u * b = s * a ∧ v * a = r * b) :
    ValuationRing (Localization.AtPrime p) := by
  rw [ValuationRing.iff_dvd_total]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨a₁, s₁⟩, hx⟩ := IsLocalization.surj p.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, hy⟩ := IsLocalization.surj p.primeCompl y
  let a : R := a₁ * s₂.1
  let b : R := a₂ * s₁.1
  by_cases hb0 : b = 0
  · have ha₂0 : a₂ = 0 := (mul_eq_zero.mp hb0).resolve_right
      (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s₁.2))
    obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units (Localization.AtPrime p) s₂
    have hy0 : y = 0 := by
      rw [← mul_one y, ← Units.mul_inv u₂, ← mul_assoc, hu₂, hy, ha₂0, map_zero, zero_mul]
    exact hy0 ▸ Or.inl (dvd_zero x)
  · obtain ⟨u, v, r, s, huv, hub, hva⟩ := hpart a b hb0
    obtain ⟨w₁, hw₁⟩ := IsLocalization.map_units (Localization.AtPrime p) s₁
    obtain ⟨w₂, hw₂⟩ := IsLocalization.map_units (Localization.AtPrime p) s₂
    let w : (Localization.AtPrime p)ˣ := w₁ * w₂
    have hxw : x * ↑w = algebraMap R (Localization.AtPrime p) a := by
      change x * (↑w₁ * ↑w₂) = algebraMap R (Localization.AtPrime p) (a₁ * s₂.1)
      rw [← mul_assoc, hw₁, hx, hw₂, map_mul]
    have hyw : y * ↑w = algebraMap R (Localization.AtPrime p) b := by
      change y * (↑w₁ * ↑w₂) = algebraMap R (Localization.AtPrime p) (a₂ * s₁.1)
      rw [mul_comm (w₁ : Localization.AtPrime p) ↑w₂, ← mul_assoc, hw₂, hy, hw₁, map_mul]
    by_cases hup : u ∉ p
    · left
      obtain ⟨c, hc⟩ := dvd_of_mul_eq_mul_of_notMem p hup
        (show u * b = a * s by rw [hub, mul_comm])
      rw [← hxw, ← hyw] at hc
      exact ⟨c, mul_right_cancel₀ w.ne_zero (by rw [hc]; ring)⟩
    · right
      push Not at hup
      have hvp : v ∉ p := fun hvp ↦
        hp.ne_top (Ideal.eq_top_of_isUnit_mem p (huv ▸ p.add_mem hup hvp) isUnit_one)
      obtain ⟨c, hc⟩ := dvd_of_mul_eq_mul_of_notMem p hvp
        (show v * a = b * r by rw [hva, mul_comm])
      rw [← hxw, ← hyw] at hc
      exact ⟨c, mul_right_cancel₀ w.ne_zero (by rw [hc]; ring)⟩

private theorem exists_partition_of_inf_sup_distrib {R : Type u} [CommRing R]
    (h4 : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (a b : R) :
    ∃ p q r s : R, p + q = 1 ∧ p * a = r * b ∧ q * b = s * a := by
  have hab : a + b ∈ Ideal.span {a + b} ⊓ (Ideal.span {a} ⊔ Ideal.span {b}) := by
    refine ⟨Ideal.subset_span rfl, ?_⟩
    exact (Ideal.span {a} ⊔ Ideal.span {b}).add_mem
      (Ideal.mem_sup_left (Ideal.subset_span rfl)) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [h4] at hab
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hab
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx.1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx.2
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hy.2
  refine ⟨1 - c, c, v - 1 + c, u - c, sub_add_cancel 1 c, ?_, ?_⟩
  · linear_combination -hxy + hc + hv
  · linear_combination -hc + hu

private theorem prufer_4_to_3 {R : Type u} [CommRing R] [IsDomain R]
    (h4 : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) :
    ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m) :=
  fun m hm ↦ @valuationRing_atPrime_of_bezout_partition R _ _ m hm.isPrime fun a b _ ↦ by
    obtain ⟨p, q, r, s, hpq, hpa, hqb⟩ := exists_partition_of_inf_sup_distrib h4 a b
    exact ⟨q, p, r, s, add_comm p q ▸ hpq, hqb, hpa⟩

private theorem ideal_sup_inf_of_inf_sup {R : Type u} [CommRing R]
    (h4 : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (I J K : Ideal R) :
    I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  rw [h4 (I ⊔ J) I K, inf_comm (I ⊔ J) I, inf_sup_self, inf_comm (I ⊔ J) K, h4 K I J,
    inf_comm K I, inf_comm K J, ← sup_assoc, sup_inf_self]

private theorem iInf_fin_succ {α : Type*} [CompleteLattice α] (n : ℕ) (f : Fin (n + 1) → α) :
    (⨅ i : Fin (n + 1), f i) = f 0 ⊓ ⨅ i : Fin n, f i.succ := by
  refine le_antisymm (le_inf (iInf_le f 0) (le_iInf fun i ↦ iInf_le f i.succ)) ?_
  refine le_iInf fun k ↦ Fin.cases inf_le_left (fun i ↦ inf_le_of_right_le (iInf_le _ i)) k

private theorem fin_iInf_sup_eq {R : Type u} [CommRing R]
    (hsup : ∀ I J K : Ideal R, I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K)) :
    ∀ (n : ℕ) (A : Fin n → Ideal R) (B : Ideal R),
      (⨅ i : Fin n, (A i ⊔ B)) = (⨅ i : Fin n, A i) ⊔ B
  | 0, _, _ => by simp
  | n + 1, A, B => by
    rw [iInf_fin_succ, iInf_fin_succ, fin_iInf_sup_eq hsup n (fun i ↦ A i.succ) B]
    rw [sup_comm (A 0) B, sup_comm (⨅ i : Fin n, A i.succ) B,
      sup_comm (A 0 ⊓ ⨅ i : Fin n, A i.succ) B]
    exact (hsup B (A 0) (⨅ i : Fin n, A i.succ)).symm

private theorem prufer_4_to_6 {R : Type u} [CommRing R]
    (h4 : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) :
    ∀ (n : ℕ) (I : Fin n → Ideal R) (x : Fin n → R),
      (∀ i j, x i - x j ∈ I i ⊔ I j) → ∃ y : R, ∀ i, y - x i ∈ I i := by
  have hsup := ideal_sup_inf_of_inf_sup h4
  intro n
  induction n with
  | zero =>
    intro _ _ _
    exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro I x hcompat
    obtain ⟨z, hz⟩ := ih (fun i ↦ I i.castSucc) (fun i ↦ x i.castSucc)
      fun i j ↦ hcompat i.castSucc j.castSucc
    have hz_last : z - x (Fin.last n) ∈ ⨅ i : Fin n, (I i.castSucc ⊔ I (Fin.last n)) := by
      rw [Ideal.mem_iInf]
      intro i
      have heq : z - x (Fin.last n) = (z - x i.castSucc) + (x i.castSucc - x (Fin.last n)) := by
        ring
      rw [heq]
      exact (I i.castSucc ⊔ I (Fin.last n)).add_mem
        (Ideal.mem_sup_left (hz i)) (hcompat i.castSucc (Fin.last n))
    rw [fin_iInf_sup_eq hsup] at hz_last
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hz_last
    refine ⟨z - u, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
    · have heq : (z - u) - x (Fin.last n) = v := by linear_combination -huv
      rw [heq]
      exact hv
    · have heq : (z - u) - x i.castSucc = (z - x i.castSucc) - u := by ring
      rw [heq]
      exact (I i.castSucc).sub_mem (hz i) (Ideal.mem_iInf.mp hu i)

private theorem prufer_6_to_4 {R : Type u} [CommRing R]
    (h6 : ∀ (n : ℕ) (I : Fin n → Ideal R) (x : Fin n → R),
      (∀ i j, x i - x j ∈ I i ⊔ I j) → ∃ y : R, ∀ i, y - x i ∈ I i) :
    ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  intro I J K
  refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  intro x ⟨hxI, hxJK⟩
  let L : Fin 3 → Ideal R := ![I, J, K]
  let a : Fin 3 → R := ![x, 0, x]
  have hcompat : ∀ i j : Fin 3, a i - a j ∈ L i ⊔ L j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [a]
    · simpa [L, a] using Ideal.mem_sup_left hxI
    · simp [a]
    · simpa [L, a] using Submodule.neg_mem _ (Ideal.mem_sup_right hxI)
    · simp [a]
    · simpa [L, a] using Submodule.neg_mem _ hxJK
    · simp [a]
    · simpa [L, a] using sup_comm J K ▸ hxJK
    · simp [a]
  obtain ⟨y, hy⟩ := h6 3 L a hcompat
  have hy0 : y - x ∈ I := hy 0
  have hy1 : y ∈ J := by simpa [L, a] using hy 1
  have hy2 : y - x ∈ K := hy 2
  have hx_eq : x = y + (x - y) := by ring
  rw [hx_eq]
  exact Submodule.add_mem_sup ⟨by simpa using I.add_mem hy0 hxI, hy1⟩
    ⟨by simpa using I.neg_mem hy0, by simpa using K.neg_mem hy2⟩

private theorem exists_notMem_dvd_mul_of_map_dvd {R : Type u} [CommRing R] (m : Ideal R)
    [m.IsPrime] {c y : R}
    (hdvd : algebraMap R (Localization.AtPrime m) c ∣ algebraMap R (Localization.AtPrime m) y) :
    ∃ t ∉ m, c ∣ t * y := by
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj m.primeCompl q
  have heq : algebraMap R (Localization.AtPrime m) (s.1 * y) =
      algebraMap R (Localization.AtPrime m) (c * a) := by
    rw [map_mul, map_mul, mul_comm (algebraMap R _ s.1), hq, mul_assoc, has]
  obtain ⟨r, hr⟩ := (IsLocalization.eq_iff_exists m.primeCompl (Localization.AtPrime m)).mp heq
  exact ⟨r.1 * s.1, m.primeCompl.mul_mem r.2 s.2, r.1 * a, by linear_combination hr⟩

private theorem exists_notMem_mul_mem_colon_of_dvd {R : Type u} [CommRing R]
    {m : Ideal R} [m.IsPrime] {s : Finset R} {A K : Ideal R} (hKs : Ideal.span (s : Set R) = K)
    {x c : R} (hcA : c ∈ A)
    (hdvd : ∀ a ∈ s, algebraMap R (Localization.AtPrime m) c ∣
      algebraMap R (Localization.AtPrime m) (x * a)) :
    ∃ T ∉ m, T * x ∈ A.colon (K : Set R) := by
  classical
  have hex : ∀ a : s, ∃ t ∉ m, c ∣ t * (x * a.1) :=
    fun a ↦ exists_notMem_dvd_mul_of_map_dvd m (hdvd a.1 a.2)
  choose t htm htdvd using hex
  let T : R := ∏ a : s, t a
  refine ⟨T, m.primeCompl.prod_mem fun a _ ↦ htm a, ?_⟩
  simp only [Submodule.mem_colon, smul_eq_mul]
  intro k hk
  rw [← hKs] at hk
  refine Submodule.span_induction (p := fun k _ ↦ (T * x) * k ∈ A)
    (fun a has ↦ ?_) (by simp)
    (fun y z _ _ hy hz ↦ by rw [mul_add]; exact A.add_mem hy hz)
    (fun r y _ hy ↦ by rw [smul_eq_mul, mul_left_comm]; exact A.mul_mem_left r hy) hk
  let a' : s := ⟨a, has⟩
  obtain ⟨q, hq⟩ := htdvd a'
  have hT : T = t a' * ∏ b ∈ Finset.univ.erase a', t b :=
    (Finset.mul_prod_erase Finset.univ t (Finset.mem_univ a')).symm
  have heq : (T * x) * a = (c * q) * ∏ b ∈ Finset.univ.erase a', t b := by
    rw [hT]
    calc ((t a' * ∏ b ∈ Finset.univ.erase a', t b) * x) * a
        = (t a' * (x * a)) * ∏ b ∈ Finset.univ.erase a', t b := by ring
      _ = (c * q) * ∏ b ∈ Finset.univ.erase a', t b := by rw [hq]
  rw [heq]
  exact A.mul_mem_right _ (A.mul_mem_right _ hcA)

private theorem prufer_3_to_5 {R : Type u} [CommRing R] [IsDomain R]
    (h3 : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)) :
    ∀ I J K : Ideal R, K.FG →
      (I ⊔ J).colon (K : Set R) = I.colon (K : Set R) ⊔ J.colon (K : Set R) := by
  intro I J K hK
  refine le_antisymm ?_ (sup_le (Submodule.colon_mono le_sup_left Set.Subset.rfl)
    (Submodule.colon_mono le_sup_right Set.Subset.rfl))
  intro x hx
  obtain ⟨s, hs⟩ := hK
  by_cases hs_ne : s.Nonempty
  · refine mem_ideal_of_forall_maximal (I.colon (K : Set R) ⊔ J.colon (K : Set R)) x
      fun m _ hLm ↦ ?_
    have : m.IsPrime := Ideal.IsMaximal.isPrime inferInstance
    have hval : ValuationRing (Localization.AtPrime m) := h3 m
    let f := algebraMap R (Localization.AtPrime m)
    obtain ⟨k₀, hk₀s, hk₀_dvd⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd hs_ne f
    have hxk₀ : x * k₀ ∈ I ⊔ J := by
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp hx k₀ (hs ▸ Ideal.subset_span hk₀s)
    obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Submodule.mem_sup.mp hxk₀
    rcases ValuationRing.dvd_total (f i₀) (f j₀) with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hfxk₀ : f i₀ ∣ f (x * k₀) := ⟨1 + c, by rw [← hij, map_add, hc]; ring⟩
      have hdvd : ∀ a ∈ s, f i₀ ∣ f (x * a) := fun a has ↦
        dvd_trans hfxk₀ (by rw [map_mul, map_mul]; exact mul_dvd_mul_left (f x) (hk₀_dvd a has))
      obtain ⟨T, hTm, hTx⟩ := exists_notMem_mul_mem_colon_of_dvd hs hi₀ hdvd
      exact absurd (hLm (Submodule.mem_colon_singleton.mpr
        (by simpa [smul_eq_mul] using Ideal.mem_sup_left hTx))) hTm
    · have hfxk₀ : f j₀ ∣ f (x * k₀) := ⟨1 + c, by rw [← hij, map_add, hc]; ring⟩
      have hdvd : ∀ a ∈ s, f j₀ ∣ f (x * a) := fun a has ↦
        dvd_trans hfxk₀ (by rw [map_mul, map_mul]; exact mul_dvd_mul_left (f x) (hk₀_dvd a has))
      obtain ⟨T, hTm, hTx⟩ := exists_notMem_mul_mem_colon_of_dvd hs hj₀ hdvd
      exact absurd (hLm (Submodule.mem_colon_singleton.mpr
        (by simpa [smul_eq_mul] using Ideal.mem_sup_right hTx))) hTm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs_ne, Finset.coe_empty, Ideal.span_empty] at hs
    subst hs
    have htop : I.colon ((⊥ : Ideal R) : Set R) = ⊤ := by ext y; simp [Submodule.mem_colon]
    rw [htop, top_sup_eq]
    exact Submodule.mem_top

private theorem exists_partition_of_colon_sup {R : Type u} [CommRing R]
    (h5 : ∀ I J K : Ideal R, K.FG →
      (I ⊔ J).colon (K : Set R) = I.colon (K : Set R) ⊔ J.colon (K : Set R))
    (a b : R) : ∃ u v r s : R, u + v = 1 ∧ u * b = s * a ∧ v * a = r * b := by
  let K : Ideal R := Ideal.span {a, b}
  have hKfg : K.FG := Submodule.fg_span (by simp)
  have hKeq : Ideal.span {a} ⊔ Ideal.span {b} = K := (Ideal.span_insert a {b}).symm
  have h1 : (1 : R) ∈ (Ideal.span {a} ⊔ Ideal.span {b}).colon (K : Set R) := by
    rw [hKeq, Submodule.mem_colon]
    intro k hk
    simpa using hk
  rw [h5 (Ideal.span {a}) (Ideal.span {b}) K hKfg] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  have hub : u * b ∈ Ideal.span {a} := by
    simpa [smul_eq_mul, mul_comm] using
      Submodule.mem_colon.mp hu b (Ideal.subset_span (by simp))
  have hva : v * a ∈ Ideal.span {b} := by
    simpa [smul_eq_mul, mul_comm] using
      Submodule.mem_colon.mp hv a (Ideal.subset_span (by simp))
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hub
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hva
  exact ⟨u, v, r, s, huv, by rw [hs, mul_comm], by rw [hr, mul_comm]⟩

private theorem prufer_5_to_3 {R : Type u} [CommRing R] [IsDomain R]
    (h5 : ∀ I J K : Ideal R, K.FG →
      (I ⊔ J).colon (K : Set R) = I.colon (K : Set R) ⊔ J.colon (K : Set R)) :
    ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m) :=
  fun m hm ↦ @valuationRing_atPrime_of_bezout_partition R _ _ m hm.isPrime
    fun a b _ ↦ exists_partition_of_colon_sup h5 a b

private theorem prufer_7_to_2 {R : Type u} [CommRing R] [IsDomain R]
    (h7 : IsIntegrallyClosed R ∧ ∀ a b : R, ∃ r s : R, a * b = r * a ^ 2 + s * b ^ 2) :
    ∀ (p : Ideal R) [p.IsPrime], ValuationRing (Localization.AtPrime p) := by
  obtain ⟨hic, hquad⟩ := h7
  intro p hp
  refine valuationRing_atPrime_of_bezout_partition p fun a b hb0 ↦ ?_
  obtain ⟨r, s, hab⟩ := hquad a b
  let K := FractionRing R
  let φ := algebraMap R K
  have hbK : φ b ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective R K)).mpr hb0
  let w : K := φ (r * a) / φ b
  have hint : IsIntegral R w := by
    refine ⟨X ^ 2 - X + C (r * s), ?_, ?_⟩
    · have hmon : (X ^ 2 - X + C (r * s) : R[X]) = X ^ 2 + (-X + C (r * s)) := by ring
      rw [hmon]
      refine Polynomial.monic_X_pow_add ?_
      compute_degree!
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hcalc : w ^ 2 - w + φ (r * s) =
          φ (r * (r * a ^ 2 - a * b + s * b ^ 2)) / φ b ^ 2 := by
        simp only [w, map_mul, map_sub, map_add, map_pow]
        field_simp
      rw [hcalc, show r * a ^ 2 - a * b + s * b ^ 2 = 0 by linear_combination -hab,
        mul_zero, map_zero, zero_div]
  obtain ⟨u, hu⟩ := (isIntegrallyClosed_iff K).mp hic hint
  have hub : u * b = r * a := IsFractionRing.injective R K (by
    rw [map_mul, hu]
    dsimp only [w, φ]
    rw [div_mul_cancel₀ _ hbK, map_mul])
  let v : R := 1 - u
  have hvab : v * a * b = (s * b) * b := by
    calc v * a * b = (1 - u) * a * b := rfl
      _ = a * b - (u * b) * a := by ring
      _ = (r * a ^ 2 + s * b ^ 2) - (r * a) * a := by rw [hab, hub]
      _ = (s * b) * b := by ring
  exact ⟨u, v, s, r, add_sub_cancel u 1, hub, mul_right_cancel₀ hb0 hvab⟩

private theorem coeff_mul_notMem_maximalIdeal_of_min {V : Type u} [CommRing V]
    [IsLocalRing V] (f₀ g₀ : V[X]) (i₀ j₀ : ℕ)
    (hi₀ : f₀.coeff i₀ ∉ IsLocalRing.maximalIdeal V)
    (hj₀ : g₀.coeff j₀ ∉ IsLocalRing.maximalIdeal V)
    (hi₀_min : ∀ i < i₀, f₀.coeff i ∈ IsLocalRing.maximalIdeal V)
    (hj₀_min : ∀ j < j₀, g₀.coeff j ∈ IsLocalRing.maximalIdeal V) :
    (f₀ * g₀).coeff (i₀ + j₀) ∉ IsLocalRing.maximalIdeal V := by
  classical
  let MV := IsLocalRing.maximalIdeal V
  have hMV_prime : MV.IsPrime := (IsLocalRing.maximalIdeal.isMaximal V).isPrime
  rw [Polynomial.coeff_mul]
  let S : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)
  change ∑ ij ∈ S, f₀.coeff ij.1 * g₀.coeff ij.2 ∉ MV
  have hmem : (i₀, j₀) ∈ S := by simp [S]
  rw [← Finset.add_sum_erase S (fun ij : ℕ × ℕ ↦ f₀.coeff ij.1 * g₀.coeff ij.2) hmem]
  have herase : ∑ ij ∈ S.erase (i₀, j₀),
      f₀.coeff ij.1 * g₀.coeff ij.2 ∈ MV := by
    refine Ideal.sum_mem MV fun ij hij ↦ ?_
    have hmemS : ij ∈ S := Finset.mem_of_mem_erase hij
    have hsum : ij.1 + ij.2 = i₀ + j₀ := by
      simpa [S] using hmemS
    have hne : ij ≠ (i₀, j₀) := Finset.ne_of_mem_erase hij
    have hlt : ij.1 < i₀ ∨ ij.2 < j₀ := by
      by_contra! hge
      exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with hi | hj
    · exact MV.mul_mem_right _ (hi₀_min ij.1 hi)
    · exact MV.mul_mem_left _ (hj₀_min ij.2 hj)
  intro htot
  have hprod : f₀.coeff i₀ * g₀.coeff j₀ ∈ MV := by
    have := MV.sub_mem htot herase
    simpa using this
  exact (hMV_prime.mul_mem_iff_mem_or_mem.mp hprod).elim hi₀ hj₀

private theorem exists_eq_C_mul_and_coeff_eq_one {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] {f : V[X]} (hf : f ≠ 0) :
    ∃ (c : V) (f₀ : V[X]),
      c ≠ 0 ∧ f = C c * f₀ ∧ (∀ n, c ∣ f.coeff n) ∧ ∃ j, f₀.coeff j = 1 := by
  obtain ⟨j, hj, hdiv⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd
    (Polynomial.support_nonempty.mpr hf) (fun i ↦ f.coeff i)
  let c := f.coeff j
  have hc : c ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hdiv_all (n : ℕ) : c ∣ f.coeff n :=
    if hn : n ∈ f.support then hdiv n hn else (Polynomial.notMem_support_iff.mp hn) ▸ dvd_zero c
  let f₀ : V[X] := ∑ i ∈ f.support, Polynomial.monomial i (hdiv_all i).choose
  have hcoeff (n : ℕ) : f₀.coeff n = if n ∈ f.support then (hdiv_all n).choose else 0 := by
    change (lcoeff V n) (∑ i ∈ f.support, monomial i (hdiv_all i).choose) = _
    rw [map_sum]
    simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq']
  refine ⟨c, f₀, hc, ?_, hdiv_all, j, ?_⟩
  · ext n
    rw [coeff_C_mul, hcoeff]
    split_ifs with hn
    · rw [← (hdiv_all n).choose_spec]
    · rw [mul_zero, Polynomial.notMem_support_iff.mp hn]
  · rw [hcoeff]
    split_ifs
    exact mul_left_cancel₀ hc ((hdiv_all j).choose_spec.symm.trans (mul_one c).symm)

private theorem prufer_3_to_8 {R : Type u} [CommRing R] [IsDomain R]
    (h3 : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)) :
    ∀ f g : R[X],
      Polynomial.contentIdeal (f * g) = Polynomial.contentIdeal f * Polynomial.contentIdeal g := by
  classical
  intro f g
  refine le_antisymm (Polynomial.contentIdeal_mul_le_mul_contentIdeal f g) ?_
  · rw [Polynomial.contentIdeal_def, Polynomial.contentIdeal_def, Ideal.span_mul_span,
      Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine mem_ideal_of_forall_maximal (Polynomial.contentIdeal (f * g)) (a * b)
      fun m _ hLm ↦ ?_
    have : m.IsPrime := Ideal.IsMaximal.isPrime inferInstance
    have hval : ValuationRing (Localization.AtPrime m) := h3 m
    let V := Localization.AtPrime m
    let φ := algebraMap R V
    have hφ_inj : Function.Injective φ :=
      IsLocalization.injective V m.primeCompl_le_nonZeroDivisors
    obtain ⟨n₁, hn₁, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    have ha0 : f.coeff n₁ ≠ 0 := Polynomial.mem_support_iff.mp hn₁
    obtain ⟨n₂, hn₂, rfl⟩ := Polynomial.mem_coeffs_iff.mp hb
    have hb0 : g.coeff n₂ ≠ 0 := Polynomial.mem_support_iff.mp hn₂
    let fV : V[X] := f.map φ
    let gV : V[X] := g.map φ
    have hfV0 : fV ≠ 0 := fun h ↦ ha0 (hφ_inj (by
      simpa [fV] using congrArg (fun p : V[X] ↦ p.coeff n₁) h))
    have hgV0 : gV ≠ 0 := fun h ↦ hb0 (hφ_inj (by
      simpa [gV] using congrArg (fun p : V[X] ↦ p.coeff n₂) h))
    obtain ⟨c₁, f₀, hc₁0, hfV_eq, hc₁_dvd, i₁, hi₁⟩ := exists_eq_C_mul_and_coeff_eq_one hfV0
    obtain ⟨c₂, g₀, hc₂0, hgV_eq, hc₂_dvd, j₁, hj₁⟩ := exists_eq_C_mul_and_coeff_eq_one hgV0
    have hf₀_ex : ∃ i, f₀.coeff i ∉ IsLocalRing.maximalIdeal V :=
      ⟨i₁, by rw [hi₁]; exact (IsLocalRing.maximalIdeal V).one_notMem⟩
    have hg₀_ex : ∃ j, g₀.coeff j ∉ IsLocalRing.maximalIdeal V :=
      ⟨j₁, by rw [hj₁]; exact (IsLocalRing.maximalIdeal V).one_notMem⟩
    let i₀ := Nat.find hf₀_ex
    let j₀ := Nat.find hg₀_ex
    have hnotMV := coeff_mul_notMem_maximalIdeal_of_min f₀ g₀ i₀ j₀
      (Nat.find_spec hf₀_ex) (Nat.find_spec hg₀_ex)
      (fun i hi ↦ not_not.mp (Nat.find_min hf₀_ex hi))
      (fun j hj ↦ not_not.mp (Nat.find_min hg₀_ex hj))
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnotMV
    have hfg_coeff : φ ((f * g).coeff (i₀ + j₀)) = (c₁ * c₂) * ↑u := by
      calc φ ((f * g).coeff (i₀ + j₀))
          = (fV * gV).coeff (i₀ + j₀) := by
            simp only [fV, gV, ← Polynomial.map_mul, Polynomial.coeff_map]
        _ = (C (c₁ * c₂) * (f₀ * g₀)).coeff (i₀ + j₀) := by
            rw [hfV_eq, hgV_eq, show C c₁ * f₀ * (C c₂ * g₀) =
              C (c₁ * c₂) * (f₀ * g₀) by rw [map_mul]; ring]
        _ = (c₁ * c₂) * ↑u := by rw [Polynomial.coeff_C_mul, hu]
    have hfg_ne0 : (f * g).coeff (i₀ + j₀) ≠ 0 := by
      intro h0
      have hV0 : (c₁ * c₂) * (u : V) = 0 := by rw [← hfg_coeff, h0, map_zero]
      rcases mul_eq_zero.mp hV0 with hc12 | hu0
      · exact (mul_eq_zero.mp hc12).elim hc₁0 hc₂0
      · exact u.ne_zero hu0
    have hfg_mem : (f * g).coeff (i₀ + j₀) ∈ Polynomial.contentIdeal (f * g) :=
      Ideal.subset_span (Polynomial.coeff_mem_coeffs hfg_ne0)
    have hc12_dvd : c₁ * c₂ ∣ φ (f.coeff n₁ * g.coeff n₂) := by
      rw [map_mul]
      exact mul_dvd_mul (by simpa [fV] using hc₁_dvd n₁) (by simpa [gV] using hc₂_dvd n₂)
    have hcoeff_dvd_c12 : φ ((f * g).coeff (i₀ + j₀)) ∣ c₁ * c₂ :=
      ⟨↑u⁻¹, by rw [hfg_coeff, mul_assoc, Units.mul_inv, mul_one]⟩
    obtain ⟨t, htm, q, hq⟩ :=
      exists_notMem_dvd_mul_of_map_dvd m (dvd_trans hcoeff_dvd_c12 hc12_dvd)
    have ht_mem : t * (f.coeff n₁ * g.coeff n₂) ∈ Polynomial.contentIdeal (f * g) := by
      rw [hq]
      exact (Polynomial.contentIdeal (f * g)).mul_mem_right q hfg_mem
    have htL : t ∈ (Polynomial.contentIdeal (f * g)).colon {f.coeff n₁ * g.coeff n₂} :=
      Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using ht_mem)
    exact absurd (hLm htL) htm

private theorem mem_span_singleton_mul_ideal {R : Type u} [CommRing R] (a : R) (J : Ideal R)
    {y : R} (hy : y ∈ Ideal.span {a} * J) : ∃ q ∈ J, y = a * q := by
  refine Submodule.mul_induction_on hy (fun r hr j hj ↦ ?_) (fun _ _ hu hv ↦ by
    obtain ⟨q₁, hq₁, rfl⟩ := hu; obtain ⟨q₂, hq₂, rfl⟩ := hv
    exact ⟨q₁ + q₂, J.add_mem hq₁ hq₂, by ring⟩)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨c * j, J.mul_mem_left c hj, by ring⟩

private theorem content_C_mul_X_sub_C {R : Type u} [CommRing R] (a b : R) :
    Polynomial.contentIdeal (C b * X - C a) = Ideal.span {a, b} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, ?_⟩))
  · rw [Polynomial.contentIdeal_def, Ideal.span_le]
    intro c hc
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rcases n with _ | _ | n
    · rw [coeff_sub, coeff_C_mul_X, coeff_C_zero, ite_eq_right (by decide), zero_sub]
      exact Submodule.neg_mem _ (Ideal.subset_span (Or.inl rfl))
    · rw [coeff_sub, coeff_C_mul_X, coeff_C_succ, sub_zero]
      exact Ideal.subset_span (Or.inr rfl)
    · have h0 : (C b * X - C a).coeff (n + 2) = 0 := by simp
      exact h0 ▸ Ideal.zero_mem _
  · have hmem := (Polynomial.contentIdeal (C b * X - C a)).neg_mem
      (Polynomial.coeff_mem_contentIdeal (C b * X - C a) 0)
    have h0 : -(C b * X - C a).coeff 0 = a := by simp
    rwa [h0] at hmem
  · rw [Set.singleton_subset_iff]
    have hmem := Polynomial.coeff_mem_contentIdeal (C b * X - C a) 1
    have h1 : (C b * X - C a).coeff 1 = b := by simp
    rwa [h1] at hmem

private theorem content_monic_eq_top {R : Type u} [CommRing R]
    {P : R[X]} (hP : P.Monic) : Polynomial.contentIdeal P = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← hP.leadingCoeff]
  exact Polynomial.coeff_mem_contentIdeal P P.natDegree

private theorem pow_mul_mem_span_of_eval₂_eq_zero {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {P : R[X]} (hP : P.Monic)
    {a b u r : R} (hb0 : b ≠ 0) (hub : u * b = r * a)
    (hPeval : Polynomial.eval₂ (algebraMap R K) (algebraMap R K a / algebraMap R K b) P = 0) :
    u ^ (P.natDegree - 1) * a ∈ Ideal.span {b} := by
  let n := P.natDegree
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hP1 := Polynomial.eq_one_of_monic_natDegree_zero hP (Nat.eq_zero_of_le_zero hn0)
    rw [hP1, Polynomial.eval₂_one] at hPeval
    exact one_ne_zero hPeval
  have hsumK : (∑ k ∈ Finset.range (n + 1),
      algebraMap R K (P.coeff k * a ^ k * b ^ (n - k))) = 0 := by
    have hbK : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    rw [Polynomial.eval₂_eq_sum_range] at hPeval
    have hmul := congrArg (· * algebraMap R K b ^ n) hPeval
    rw [zero_mul, Finset.sum_mul] at hmul
    refine Eq.trans (Finset.sum_congr rfl fun k hk ↦ ?_) hmul
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : algebraMap R K b ^ n = algebraMap R K b ^ k * algebraMap R K b ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    simp only [map_mul, map_pow, div_pow]
    rw [hpow]; field_simp
  have hsumR : ∑ k ∈ Finset.range (n + 1), P.coeff k * a ^ k * b ^ (n - k) = 0 :=
    IsFractionRing.injective R K (by simpa [map_sum] using hsumK)
  have hmulR : ∑ k ∈ Finset.range (n + 1), r ^ (n - 1) * (P.coeff k * a ^ k * b ^ (n - k)) = 0 := by
    rw [← Finset.mul_sum, hsumR, mul_zero]
  rw [Finset.sum_range_succ] at hmulR
  have htop_term : r ^ (n - 1) * (P.coeff n * a ^ n * b ^ (n - n)) =
      b ^ (n - 1) * (u ^ (n - 1) * a) := by
    rw [Nat.sub_self, pow_zero, mul_one, show P.coeff n = 1 from hP.leadingCoeff, one_mul,
      show a ^ n = a ^ (n - 1) * a by rw [← pow_succ, Nat.sub_add_cancel hn_pos],
      ← mul_assoc, ← mul_pow, ← hub, mul_pow]
    ring
  have hlow_term : ∀ k ∈ Finset.range n,
      r ^ (n - 1) * (P.coeff k * a ^ k * b ^ (n - k)) =
        b ^ (n - 1) * (P.coeff k * u ^ k * r ^ (n - 1 - k) * b) := by
    intro k hk
    have hkn : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
    have hbnk : b ^ (n - k) = b ^ (n - 1 - k) * b := by
      rw [← pow_succ, show (n - 1 - k) + 1 = n - k by omega]
    have hrn : r ^ (n - 1) = r ^ k * r ^ (n - 1 - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hbn : b ^ (n - 1) = b ^ (n - 1 - k) * b ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hrn, hbnk, hbn]
    calc (r ^ k * r ^ (n - 1 - k)) * (P.coeff k * a ^ k * (b ^ (n - 1 - k) * b))
        = P.coeff k * (r * a) ^ k * r ^ (n - 1 - k) * b ^ (n - 1 - k) * b := by rw [mul_pow]; ring
      _ = P.coeff k * (u * b) ^ k * r ^ (n - 1 - k) * b ^ (n - 1 - k) * b := by rw [hub]
      _ = b ^ (n - 1 - k) * b ^ k * (P.coeff k * u ^ k * r ^ (n - 1 - k) * b) := by
          rw [mul_pow]; ring
  rw [htop_term, Finset.sum_congr rfl hlow_term, ← Finset.mul_sum, ← mul_add] at hmulR
  have hmain : u ^ (n - 1) * a +
      ∑ k ∈ Finset.range n, P.coeff k * u ^ k * r ^ (n - 1 - k) * b = 0 :=
    mul_left_cancel₀ (pow_ne_zero (n - 1) hb0) (by rw [mul_zero, add_comm]; exact hmulR)
  rw [← Finset.sum_mul] at hmain
  refine Ideal.mem_span_singleton.mpr
    ⟨-(∑ k ∈ Finset.range n, P.coeff k * u ^ k * r ^ (n - 1 - k)), ?_⟩
  exact (eq_neg_of_add_eq_zero_left hmain).trans (by ring)

private theorem prufer_8_to_7 {R : Type u} [CommRing R] [IsDomain R]
    (h8 : ∀ f g : R[X],
      Polynomial.contentIdeal (f * g) = Polynomial.contentIdeal f * Polynomial.contentIdeal g) :
    IsIntegrallyClosed R ∧ ∀ a b : R, ∃ r s : R, a * b = r * a ^ 2 + s * b ^ 2 := by
  classical
  refine ⟨?_, fun a b ↦ ?_⟩
  · rw [isIntegrallyClosed_iff (FractionRing R)]
    intro x hx
    obtain ⟨⟨a, b⟩, hmk⟩ := IsLocalization.mk'_surjective R⁰ x
    dsimp only at hmk
    rw [← hmk, IsFractionRing.mk'_eq_div]
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    suffices hdvd : (b : R) ∣ a by
      obtain ⟨c, rfl⟩ := hdvd
      exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _
        ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb0)]⟩
    let L : Ideal R := (Ideal.span {(b : R)}).colon {a}
    by_cases hL : L = ⊤
    · exact Ideal.mem_span_singleton.mp
        (by simpa [L, Submodule.mem_colon_singleton] using (hL ▸ Submodule.mem_top : (1 : R) ∈ L))
    · exfalso
      obtain ⟨m, hm_max, hLm⟩ := Ideal.exists_le_maximal L hL
      have hm_prime : m.IsPrime := hm_max.isPrime
      obtain ⟨P, hP_monic, hP_eval⟩ := hx
      rw [← hmk, IsFractionRing.mk'_eq_div] at hP_eval
      let K := FractionRing R
      let φ := algebraMap R K
      have hφ_inj : Function.Injective φ := IsFractionRing.injective R K
      have hbK : φ b.1 ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hb0
      obtain ⟨Q₀, hPQ₀⟩ := Polynomial.dvd_iff_isRoot.mpr
        (by simpa [Polynomial.eval_map, φ] using hP_eval :
          Polynomial.eval (φ a / φ b.1) (P.map φ) = 0)
      obtain ⟨d, hQ_int⟩ :=
        IsLocalization.exist_integer_multiples R⁰ Q₀.support (fun i ↦ Q₀.coeff i)
      have hd0 : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
      have hQ_ex (n : ℕ) : ∃ r : R, algebraMap R K r = (d : R) • Q₀.coeff n :=
        if hn : n ∈ Q₀.support then hQ_int n hn else ⟨0, by
          rw [map_zero, Polynomial.notMem_support_iff.mp hn, smul_zero]⟩
      let Q : R[X] := ∑ i ∈ Q₀.support, Polynomial.monomial i (hQ_ex i).choose
      have hQ_coeff (n : ℕ) :
          Q.coeff n = if n ∈ Q₀.support then (hQ_ex n).choose else 0 := by
        change (lcoeff R n) (∑ i ∈ Q₀.support, monomial i (hQ_ex i).choose) = _
        rw [map_sum]
        simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq']
      have hQ_map : Q.map φ = C (φ d) * Q₀ := by
        ext n
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hQ_coeff n]
        split_ifs with hn
        · simpa [Algebra.smul_def, φ] using (hQ_ex n).choose_spec
        · rw [map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
      have hsub : C (φ b.1) * X - C (φ a) = C (φ b.1) * (X - C (φ a / φ b.1)) := by
        rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hbK]
      have hpolyK : ((C b.1 * X - C a) * Q).map φ = (C (b.1 * d) * P).map φ := by
        calc ((C b.1 * X - C a) * Q).map φ
            = (C (φ b.1) * X - C (φ a)) * (C (φ d) * Q₀) := by simp [hQ_map]
          _ = C (φ b.1) * (X - C (φ a / φ b.1)) * (C (φ d) * Q₀) := by rw [hsub]
          _ = (C (φ b.1) * C (φ d)) * ((X - C (φ a / φ b.1)) * Q₀) := by ring
          _ = (C (b.1 * d) * P).map φ := by rw [← hPQ₀]; simp
      have hcont := congrArg Polynomial.contentIdeal (Polynomial.map_injective φ hφ_inj hpolyK)
      rw [h8, h8, content_C_mul_X_sub_C, Polynomial.contentIdeal_C,
        content_monic_eq_top hP_monic, Ideal.mul_top] at hcont
      have hbd_mem : b.1 * d ∈ (Ideal.span {a} * Polynomial.contentIdeal Q) ⊔
          (Ideal.span {b.1} * Polynomial.contentIdeal Q) := by
        rw [← Ideal.sup_mul, ← Ideal.span_insert a {b.1}, hcont]
        exact Ideal.subset_span rfl
      obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Submodule.mem_sup.mp hbd_mem
      obtain ⟨q₁, hq₁, rfl⟩ := mem_span_singleton_mul_ideal a (Polynomial.contentIdeal Q) hy₁
      obtain ⟨q₂, hq₂, rfl⟩ := mem_span_singleton_mul_ideal b.1 (Polynomial.contentIdeal Q) hy₂
      have haS : a ∈ Ideal.span {a, b.1} := Ideal.subset_span (by simp)
      have hbS : b.1 ∈ Ideal.span {a, b.1} := Ideal.subset_span (by simp)
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hcont ▸ Ideal.mul_mem_mul haS hq₁)
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hcont ▸ Ideal.mul_mem_mul hbS hq₂)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hcont ▸ Ideal.mul_mem_mul hbS hq₁)
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hcont ▸ Ideal.mul_mem_mul haS hq₂)
      have huv1 : u + v = 1 :=
        mul_right_cancel₀ (mul_ne_zero hb0 hd0) (by linear_combination -hu - hv + hy12)
      have hq₁_eq : q₁ = r * d := mul_left_cancel₀ hb0 (by linear_combination hr)
      have hq₂_eq : q₂ = v * d := mul_left_cancel₀ hb0 (by linear_combination hv)
      have hub : u * b.1 = r * a := mul_right_cancel₀ hd0 <| by
        calc (u * b.1) * d = a * q₁ := by linear_combination -hu
          _ = (r * a) * d := by rw [hq₁_eq]; ring
      have hva : v * a = s * b.1 := mul_right_cancel₀ hd0 <| by
        calc (v * a) * d = a * q₂ := by rw [hq₂_eq]; ring
          _ = (s * b.1) * d := by linear_combination hs
      by_cases hum : u ∈ m
      · have hvm : v ∉ m := fun hvm ↦
          hm_prime.ne_top (Ideal.eq_top_of_isUnit_mem m (huv1 ▸ m.add_mem hum hvm) isUnit_one)
        have hvL : v ∈ L := Submodule.mem_colon_singleton.mpr (by
          rw [smul_eq_mul, hva]; exact Ideal.mem_span_singleton.mpr ⟨s, mul_comm s b.1⟩)
        exact hvm (hLm hvL)
      · have hpow_mem := pow_mul_mem_span_of_eval₂_eq_zero hP_monic hb0 hub hP_eval
        have huL : u ^ (P.natDegree - 1) ∈ L :=
          Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hpow_mem)
        exact hum (hm_prime.mem_of_pow_mem _ (hLm huL))
  · let f : R[X] := C a * X + C b
    let g : R[X] := C a * X - C b
    have haf : a ∈ Polynomial.contentIdeal f := by
      rw [show a = f.coeff 1 by simp [f]]
      exact Polynomial.coeff_mem_contentIdeal f 1
    have hbg : b ∈ Polynomial.contentIdeal g := by
      rw [show b = -g.coeff 0 by simp [g]]
      exact (Polynomial.contentIdeal g).neg_mem (Polynomial.coeff_mem_contentIdeal g 0)
    have hab_mem : a * b ∈ Polynomial.contentIdeal (f * g) :=
      h8 f g ▸ Ideal.mul_mem_mul haf hbg
    have hfg_eq : f * g = C (a ^ 2) * X ^ 2 - C (b ^ 2) := by
      simp only [f, g, map_pow]; ring
    have hle : Polynomial.contentIdeal (f * g) ≤ Ideal.span {a ^ 2, b ^ 2} := by
      rw [hfg_eq, Polynomial.contentIdeal_def, Ideal.span_le]
      intro c hc
      obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
      split_ifs
      · simp only [mul_one, sub_eq_add_neg]
        exact Ideal.add_mem _ (Ideal.subset_span (by simp))
          (Submodule.neg_mem _ (Ideal.subset_span (by simp)))
      · simpa using Ideal.subset_span (by simp)
      · simp only [mul_zero, zero_sub]
        exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
      · simp only [mul_zero, sub_zero]; exact Ideal.zero_mem _
    obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp (hle hab_mem)
    exact ⟨r, s, hrs.symm⟩

private theorem prufer_1_to_2 {R : Type u} [CommRing R] [IsDomain R]
    (h : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) *
        (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) :
    ∀ a b : R, (a ≠ 0 ∨ b ≠ 0) →
      (Ideal.span {a, b} : FractionalIdeal R⁰ (FractionRing R)) *
        (Ideal.span {a, b} : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 := by
  intro a b hab
  refine h (Ideal.span {a, b}) (Submodule.fg_span (by simp))
    fun hbot ↦ hab.elim
      (fun ha ↦ ha (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (by simp))))
      (fun hb ↦ hb (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (by simp))))

private theorem prufer_2_to_3 {R : Type u} [CommRing R] [IsDomain R]
    (h2 : ∀ a b : R, (a ≠ 0 ∨ b ≠ 0) →
      (Ideal.span {a, b} : FractionalIdeal R⁰ (FractionRing R)) *
        (Ideal.span {a, b} : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) :
    ∀ (p : Ideal R) [p.IsPrime], ValuationRing (Localization.AtPrime p) := by
  intro p hp
  refine valuationRing_atPrime_of_bezout_partition p fun a b hb0 ↦ ?_
  let K := FractionRing R
  let φ := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let I : FractionalIdeal R⁰ K := Ideal.span {a, b}
  have hI0 : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr fun hbot ↦
    hb0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (by simp)))
  have h1 : (1 : K) ∈ I * I⁻¹ := by
    rw [h2 a b (Or.inr hb0)]
    exact (FractionalIdeal.mem_one_iff R⁰).mpr ⟨1, map_one φ⟩
  let J : FractionalIdeal R⁰ K := I⁻¹
  have hsplit : ∀ z ∈ I * I⁻¹, ∃ x ∈ J, ∃ y ∈ J, z = φ a * x + φ b * y := by
    intro z hz
    refine FractionalIdeal.mul_induction_on hz ?_ ?_
    · rintro c₁ hc₁ w hw
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hc₁
      obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.mp hc
      refine ⟨α • w, FractionalIdeal.mem_coeToSubmodule.mp ((J : Submodule R K).smul_mem α hw),
        β • w, FractionalIdeal.mem_coeToSubmodule.mp ((J : Submodule R K).smul_mem β hw), ?_⟩
      simp only [map_add, map_mul, Algebra.smul_def, φ]
      ring
    · rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
      exact ⟨x₁ + x₂,
        FractionalIdeal.mem_coeToSubmodule.mp ((J : Submodule R K).add_mem hx₁ hx₂),
        y₁ + y₂,
        FractionalIdeal.mem_coeToSubmodule.mp ((J : Submodule R K).add_mem hy₁ hy₂), by ring⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hsplit 1 h1
  have haI : φ a ∈ I := FractionalIdeal.mem_coeIdeal_of_mem R⁰ (Ideal.subset_span (by simp))
  have hbI : φ b ∈ I := FractionalIdeal.mem_coeIdeal_of_mem R⁰ (Ideal.subset_span (by simp))
  obtain ⟨u, hu⟩ :=
    (FractionalIdeal.mem_one_iff R⁰).mp ((FractionalIdeal.mem_inv_iff hI0).mp hx _ haI)
  obtain ⟨s, hs⟩ :=
    (FractionalIdeal.mem_one_iff R⁰).mp ((FractionalIdeal.mem_inv_iff hI0).mp hx _ hbI)
  obtain ⟨v, hv⟩ :=
    (FractionalIdeal.mem_one_iff R⁰).mp ((FractionalIdeal.mem_inv_iff hI0).mp hy _ hbI)
  obtain ⟨r, hr⟩ :=
    (FractionalIdeal.mem_one_iff R⁰).mp ((FractionalIdeal.mem_inv_iff hI0).mp hy _ haI)
  refine ⟨u, v, r, s, hφ ?_, hφ ?_, hφ ?_⟩
  · rw [map_add, hu, hv, map_one]
    linear_combination -hxy
  · rw [map_mul, map_mul, hu, hs]; ring
  · rw [map_mul, map_mul, hv, hr]; ring

private theorem prufer_4_to_1 {R : Type u} [CommRing R] [IsDomain R]
    (h4 : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)) :
    ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) *
        (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 := by
  intro I hfg hne
  refine le_antisymm ?_ ?_
  · rw [FractionalIdeal.inv_eq]
    exact FractionalIdeal.mul_one_div_le_one
  · let K := FractionRing R
    let φ := algebraMap R K
    let P : FractionalIdeal R⁰ K := (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹
    let J : Ideal R := (P : Submodule R K).comap (Algebra.linearMap R K)
    have hJ : J = ⊤ := by
      by_contra hnt
      obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hnt
      have : m.IsPrime := hm_max.isPrime
      have : ValuationRing (Localization.AtPrime m) := h4 m
      obtain ⟨s, hs⟩ := hfg
      have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
        hne (by simpa [h0] using hs.symm)
      let ψ := algebraMap R (Localization.AtPrime m)
      obtain ⟨a, has, hadvd⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd hs_ne ψ
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hne
        rw [← hs, Ideal.span_eq_bot]
        intro b hbs
        have hb0 : ψ b = 0 := zero_dvd_iff.mp (by simpa [ψ] using hadvd b hbs)
        exact IsLocalization.injective (Localization.AtPrime m) m.primeCompl_le_nonZeroDivisors
          (hb0.trans (map_zero ψ).symm)
      have haK : φ a ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective R K)).mpr ha0
      have haI : a ∈ I := hs ▸ Ideal.subset_span has
      obtain ⟨T, hTm, hTcol⟩ :=
        exists_notMem_mul_mem_colon_of_dvd hs (Ideal.mem_span_singleton_self a)
          (x := 1) (c := a) (fun b hbs ↦ by simpa [one_mul, ψ] using hadvd b hbs)
      have hzinv : φ T / φ a ∈ (I : FractionalIdeal R⁰ K)⁻¹ := by
        rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hne)]
        intro w hw
        obtain ⟨y, hyI, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hw
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
          (by simpa [smul_eq_mul, one_mul] using Submodule.mem_colon.mp hTcol y hyI)
        refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨q, ?_⟩
        rw [div_mul_eq_mul_div, ← map_mul, hq, map_mul, mul_div_cancel_left₀ _ haK]
      have hTJ : T ∈ J := by
        change φ T ∈ (P : Submodule R K)
        rw [FractionalIdeal.mem_coeToSubmodule, show φ T = φ a * (φ T / φ a) by field_simp]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem R⁰ haI) hzinv
      exact hTm (hJm hTJ)
    exact FractionalIdeal.one_le.mpr (by simpa [J, φ] using (Ideal.eq_top_iff_one J).mp hJ)

private theorem isIntegrallyClosed_of_forall_isMaximal_valuationRing {R : Type u} [CommRing R]
    [IsDomain R] (h4 : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)) :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let K := FractionRing R
  let L : Ideal R := (Algebra.linearMap R K).range.comap (LinearMap.toSpanSingleton R K x)
  have hL : L = ⊤ := by
    by_contra hnt
    obtain ⟨m, hm_max, hLm⟩ := Ideal.exists_le_maximal L hnt
    have : m.IsPrime := hm_max.isPrime
    let V := Localization.AtPrime m
    have : ValuationRing V := h4 m
    have : IsDomain V := IsLocalization.isDomain_of_atPrime V m
    have hicV : IsIntegrallyClosed V := (ValuationRing.integers V K).isIntegrallyClosed
    obtain ⟨v, hv⟩ := (isIntegrallyClosed_iff K).mp hicV (hx.tower_top (A := V))
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj m.primeCompl v
    have hsL : s.1 ∈ L := by
      have hv' := congrArg (algebraMap V K) has
      rw [map_mul, hv, ← IsScalarTower.algebraMap_apply R V K,
        ← IsScalarTower.algebraMap_apply R V K] at hv'
      exact ⟨a, by simpa [Algebra.smul_def, mul_comm] using hv'.symm⟩
    exact s.2 (hLm hsL)
  obtain ⟨y, hy⟩ := (Ideal.eq_top_iff_one L).mp hL
  exact ⟨y, by simpa using hy⟩

/-! ### Jensen's Characterization Theorem and Ideal Lattice Equivalences -/

/-- **Jensen's characterization of Prüfer domains**: for an integral domain `R`, the following
nine conditions are equivalent:
0. every nonzero finitely generated ideal `I` of `R` is invertible in `FractionRing R`;
1. every nonzero two-generated ideal `(a, b)` is invertible in `FractionRing R`;
2. `Localization.AtPrime p` is a valuation domain for every prime ideal `p`;
3. `Localization.AtPrime m` is a valuation domain for every maximal ideal `m`;
4. the lattice of ideals of `R` is distributive (`I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)`);
5. ideal quotients by finitely generated ideals distribute over joins;
6. the Chinese remainder compatibility condition holds for every finite family of ideals;
7. `R` is integrally closed and `a * b ∈ (a^2, b^2)` for all `a, b : R`;
8. the polynomial content ideal is multiplicative (`c(f * g) = c(f) * c(g)`). -/
theorem pruefer_tfae_invertible_distributive_chinese (R : Type u) [CommRing R] [IsDomain R] :
    List.TFAE [
      ∀ I : Ideal R, I.FG → I ≠ ⊥ →
        (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1,
      ∀ a b : R, (a ≠ 0 ∨ b ≠ 0) →
        (Ideal.span {a, b} : FractionalIdeal R⁰ (FractionRing R)) *
          (Ideal.span {a, b} : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1,
      ∀ (p : Ideal R) [p.IsPrime], ValuationRing (Localization.AtPrime p),
      ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m),
      ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K),
      ∀ I J K : Ideal R, K.FG →
        (I ⊔ J).colon (K : Set R) = I.colon (K : Set R) ⊔ J.colon (K : Set R),
      ∀ (n : ℕ) (I : Fin n → Ideal R) (x : Fin n → R),
        (∀ i j, x i - x j ∈ I i ⊔ I j) → ∃ y : R, ∀ i, y - x i ∈ I i,
      IsIntegrallyClosed R ∧ ∀ a b : R, ∃ r s : R, a * b = r * a ^ 2 + s * b ^ 2,
      ∀ f g : R[X],
        Polynomial.contentIdeal (f * g) = Polynomial.contentIdeal f * Polynomial.contentIdeal g
    ] := by
  tfae_have 1 → 2 := prufer_1_to_2
  tfae_have 2 → 3 := prufer_2_to_3
  tfae_have 3 → 4 := fun h m hm ↦ @h m hm.isPrime
  tfae_have 4 → 1 := prufer_4_to_1
  tfae_have 4 → 5 := prufer_3_to_4
  tfae_have 5 → 4 := prufer_4_to_3
  tfae_have 5 → 7 := prufer_4_to_6
  tfae_have 7 → 5 := prufer_6_to_4
  tfae_have 4 → 6 := prufer_3_to_5
  tfae_have 6 → 4 := prufer_5_to_3
  tfae_have 6 → 8 := by
    intro h6
    refine ⟨isIntegrallyClosed_of_forall_isMaximal_valuationRing (prufer_5_to_3 h6), fun a b ↦ ?_⟩
    obtain ⟨u, v, r, s, huv, hub, hva⟩ := exists_partition_of_colon_sup h6 a b
    refine ⟨s, r, ?_⟩
    calc a * b = (u + v) * (a * b) := by rw [huv, one_mul]
      _ = (u * b) * a + (v * a) * b := by ring
      _ = s * a ^ 2 + r * b ^ 2 := by rw [hub, hva]; ring
  tfae_have 8 → 3 := prufer_7_to_2
  tfae_have 4 → 9 := prufer_3_to_8
  tfae_have 9 → 8 := prufer_8_to_7
  tfae_finish

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if
`Localization.AtPrime p` is a valuation domain for every prime ideal `p`. -/
theorem pruefer_invertible_iff_forall_isPrime_valuationRing {R : Type u} [CommRing R] [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ (p : Ideal R) [p.IsPrime], ValuationRing (Localization.AtPrime p) :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 3

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if
`Localization.AtPrime m` is a valuation domain for every maximal ideal `m`. -/
theorem pruefer_invertible_iff_forall_isMaximal_valuationRing {R : Type u} [CommRing R]
    [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m) :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 4

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if its
lattice of ideals satisfies `I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)` for all ideals `I, J, K`. -/
theorem pruefer_invertible_iff_ideal_inf_sup_distrib {R : Type u} [CommRing R] [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 5

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if its
lattice of ideals satisfies `I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K)` for all ideals `I, J, K`. -/
theorem pruefer_invertible_iff_ideal_sup_inf_distrib {R : Type u} [CommRing R] [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ I J K : Ideal R, I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  rw [pruefer_invertible_iff_ideal_inf_sup_distrib]
  refine ⟨ideal_sup_inf_of_inf_sup, fun hsup I J K ↦ ?_⟩
  rw [hsup (I ⊓ J) I K, sup_comm (I ⊓ J) I, sup_inf_self, sup_comm (I ⊓ J) K, hsup K I J,
    sup_comm K I, sup_comm K J, ← inf_assoc, inf_sup_self]

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if ideal
quotients by finitely generated ideals distribute over binary joins. -/
theorem pruefer_invertible_iff_colon_sup_eq {R : Type u} [CommRing R] [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ I J K : Ideal R, K.FG →
        (I ⊔ J).colon (K : Set R) = I.colon (K : Set R) ⊔ J.colon (K : Set R) :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 6

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if the
finite Chinese remainder compatibility condition holds for all finite families of ideals of `R`. -/
theorem pruefer_invertible_iff_chineseRemainder {R : Type u} [CommRing R] [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ (n : ℕ) (I : Fin n → Ideal R) (x : Fin n → R),
        (∀ i j, x i - x j ∈ I i ⊔ I j) → ∃ y : R, ∀ i, y - x i ∈ I i :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 7

/-- **Chinese remainder theorem for Prüfer domains**: over an integral domain `R` with invertible
nonzero finitely generated ideals, any finite pairwise-compatible system of congruences
`y ≡ x i [mod I i]` admits a simultaneous solution `y : R`. -/
theorem pruefer_chineseRemainder {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    {ι : Type v} [Finite ι] (I : ι → Ideal R) (x : ι → R)
    (hcompat : ∀ i j : ι, x i - x j ∈ I i ⊔ I j) :
    ∃ y : R, ∀ i : ι, y - x i ∈ I i := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hc := (pruefer_invertible_iff_chineseRemainder.mp hR) (Fintype.card ι)
    (fun k ↦ I (e.symm k)) (fun k ↦ x (e.symm k)) fun i j ↦ hcompat (e.symm i) (e.symm j)
  obtain ⟨y, hy⟩ := hc
  exact ⟨y, fun i ↦ by simpa using hy (e i)⟩

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if `R` is
integrally closed and `a * b ∈ Ideal.span {a ^ 2, b ^ 2}` for all `a, b : R`. -/
theorem pruefer_invertible_iff_isIntegrallyClosed_and_mul_mem_sq {R : Type u} [CommRing R]
    [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      IsIntegrallyClosed R ∧ ∀ a b : R, ∃ r s : R, a * b = r * a ^ 2 + s * b ^ 2 :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 8

/-- An integral domain `R` has invertible nonzero finitely generated ideals if and only if the
polynomial content ideal is multiplicative on `R[X]`. -/
theorem pruefer_invertible_iff_polynomialContentIdeal_mul {R : Type u} [CommRing R] [IsDomain R] :
    (∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ↔
      ∀ f g : R[X],
        Polynomial.contentIdeal (f * g) = Polynomial.contentIdeal f * Polynomial.contentIdeal g :=
  (pruefer_tfae_invertible_distributive_chinese R).out 1 9

/-- Every integral domain with invertible nonzero finitely generated ideals is integrally
closed. -/
theorem pruefer_isIntegrallyClosed_of_invertible {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) :
    IsIntegrallyClosed R :=
  (pruefer_invertible_iff_isIntegrallyClosed_and_mul_mem_sq.mp hR).1

/-- In an integral domain `R` with invertible nonzero finitely generated ideals,
`(I ⊔ J) ^ 2 = I ^ 2 ⊔ J ^ 2` for any two ideals `I, J : Ideal R`. -/
theorem pruefer_ideal_sup_sq {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    (I J : Ideal R) : (I ⊔ J) ^ 2 = I ^ 2 ⊔ J ^ 2 := by
  have hquad := (pruefer_invertible_iff_isIntegrallyClosed_and_mul_mem_sq.mp hR).2
  refine le_antisymm ?_ (sup_le (by gcongr; exact le_sup_left) (by gcongr; exact le_sup_right))
  rw [sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul, ← sq, ← sq, mul_comm J I]
  refine sup_le (sup_le le_sup_left ?_) (sup_le ?_ le_sup_right)
  all_goals
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨r, s, hab⟩ := hquad a b
    rw [hab]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ r (Ideal.pow_mem_pow ha 2)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ s (Ideal.pow_mem_pow hb 2)))

/-- In an integral domain `R` with invertible nonzero finitely generated ideals,
`(I ⊔ J) * (I ⊓ J) = I * J` for any two ideals `I, J : Ideal R`. -/
theorem pruefer_sup_mul_inf_eq_mul {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    (I J : Ideal R) : (I ⊔ J) * (I ⊓ J) = I * J := by
  have hcolon := pruefer_invertible_iff_colon_sup_eq.mp hR
  refine le_antisymm ?_ ?_
  · rw [Ideal.sup_mul]
    exact sup_le (Ideal.mul_mono_right inf_le_right)
      (mul_comm J (I ⊓ J) ▸ Ideal.mul_mono_left inf_le_left)
  · rw [Ideal.mul_le]
    intro a ha b hb
    let K : Ideal R := Ideal.span {a, b}
    have hKfg : K.FG := Submodule.fg_span (by simp)
    have h1 : (1 : R) ∈ (I ⊔ J).colon (K : Set R) := by
      rw [Submodule.mem_colon]
      intro k hk
      have hKIJ : K ≤ I ⊔ J := Ideal.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨Ideal.mem_sup_left ha, Set.singleton_subset_iff.mpr (Ideal.mem_sup_right hb)⟩)
      simpa using hKIJ hk
    rw [hcolon I J K hKfg] at h1
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    have hub : u * b ∈ I ⊓ J := ⟨by
      simpa [smul_eq_mul, mul_comm] using
        Submodule.mem_colon.mp hu b (Ideal.subset_span (by simp)),
      J.mul_mem_left u hb⟩
    have hva : v * a ∈ I ⊓ J := ⟨I.mul_mem_left v ha, by
      simpa [smul_eq_mul, mul_comm] using
        Submodule.mem_colon.mp hv a (Ideal.subset_span (by simp))⟩
    have hab_eq : a * b = a * (u * b) + b * (v * a) := by
      calc a * b = (u + v) * (a * b) := by rw [huv, one_mul]
        _ = a * (u * b) + b * (v * a) := by ring
    rw [hab_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.mem_sup_left ha) hub)
      (Ideal.mul_mem_mul (Ideal.mem_sup_right hb) hva)

/-! ### Flatness, Overrings, Krull Dimension, and Dedekind Equivalence -/

/-- Over an integral domain `R` with invertible nonzero finitely generated ideals, an `R`-module
`M` is flat if and only if its torsion submodule `Submodule.torsion R M` is `⊥`. -/
theorem pruefer_flat_iff_torsion_eq_bot {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    (M : Type v) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔ Submodule.torsion R M = ⊥ := by
  have hmax : ∀ (P : Ideal R) [P.IsMaximal], ValuationRing (Localization P.primeCompl) :=
    fun P hP ↦ pruefer_invertible_iff_forall_isMaximal_valuationRing.mp hR P
  exact Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal hmax

/-- Over an integral domain `R` with invertible nonzero finitely generated ideals, an `R`-module
`M` is flat if and only if `M` is torsion-free. -/
theorem pruefer_flat_iff_isTorsionFree {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    (M : Type v) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔ Module.IsTorsionFree R M :=
  (pruefer_flat_iff_torsion_eq_bot hR M).trans Submodule.isTorsionFree_iff_torsion_eq_bot.symm

/-- Every ideal `I` of an integral domain `R` with invertible nonzero finitely generated ideals is
flat as an `R`-module. -/
theorem pruefer_flat_ideal {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    (I : Ideal R) : Module.Flat R I :=
  (pruefer_flat_iff_isTorsionFree hR I).mpr inferInstance

private theorem overring_dvd_of_map_dvd {R : Type u} [CommRing R] [IsDomain R]
    {T : Subalgebra R (FractionRing R)} {Q : Ideal T} [Q.IsPrime]
    {x y : Localization.AtPrime Q} {a₁ a₂ : T} {s₁ s₂ : Q.primeCompl} {r₁ d₁ r₂ d₂ : R}
    (hd₁ : algebraMap R (FractionRing R) d₁ ≠ 0) (hd₂ : algebraMap R (FractionRing R) d₂ ≠ 0)
    (ha₁ : algebraMap R (FractionRing R) r₁ / algebraMap R (FractionRing R) d₁ = a₁.1)
    (ha₂ : algebraMap R (FractionRing R) r₂ / algebraMap R (FractionRing R) d₂ = a₂.1)
    (hx : x * algebraMap T (Localization.AtPrime Q) s₁.1 = algebraMap T _ a₁)
    (hy : y * algebraMap T (Localization.AtPrime Q) s₂.1 = algebraMap T _ a₂)
    (hdvd : algebraMap R (Localization.AtPrime (Q.comap (algebraMap R T))) (r₁ * d₂) ∣
      algebraMap R (Localization.AtPrime (Q.comap (algebraMap R T))) (r₂ * d₁)) :
    x ∣ y := by
  obtain ⟨t, htp, u, htu⟩ := exists_notMem_dvd_mul_of_map_dvd (Q.comap (algebraMap R T)) hdvd
  have hTeq : algebraMap R T t * a₂ = a₁ * algebraMap R T u := Subtype.ext <| by
    change algebraMap R (FractionRing R) t * a₂.1 = a₁.1 * algebraMap R (FractionRing R) u
    refine mul_right_cancel₀ (mul_ne_zero hd₁ hd₂) ?_
    rw [← ha₁, ← ha₂]
    have hmul := congrArg (algebraMap R (FractionRing R)) htu
    simp only [map_mul] at hmul
    field_simp
    linear_combination hmul
  obtain ⟨c, hc⟩ := dvd_of_mul_eq_mul_of_notMem Q htp hTeq
  obtain ⟨w₁, hw₁⟩ := IsLocalization.map_units (Localization.AtPrime Q) s₁
  obtain ⟨w₂, hw₂⟩ := IsLocalization.map_units (Localization.AtPrime Q) s₂
  refine ⟨↑w₁ * c * ↑w₂⁻¹, mul_right_cancel₀ w₂.ne_zero ?_⟩
  calc y * ↑w₂ = algebraMap T (Localization.AtPrime Q) a₂ := by rw [hw₂, hy]
    _ = algebraMap T (Localization.AtPrime Q) a₁ * c := hc
    _ = x * ↑w₁ * c := by rw [hw₁, hx]
    _ = x * (↑w₁ * c * ↑w₂⁻¹) * ↑w₂ := by
      rw [mul_assoc, mul_assoc, Units.inv_mul_cancel_right]

/-- **Overring permanence**: every `R`-subalgebra `T` of `FractionRing R` over an integral domain
`R` with invertible nonzero finitely generated ideals itself has invertible nonzero finitely
generated ideals. -/
theorem pruefer_overring_invertible {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1)
    (T : Subalgebra R (FractionRing R)) :
    ∀ J : Ideal T, J.FG → J ≠ ⊥ →
      (J : FractionalIdeal T⁰ (FractionRing T)) * (J : FractionalIdeal T⁰ (FractionRing T))⁻¹ =
        1 := by
  rw [pruefer_invertible_iff_forall_isPrime_valuationRing]
  intro Q hQ
  let p : Ideal R := Q.comap (algebraMap R T)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : ValuationRing (Localization.AtPrime p) :=
    pruefer_invertible_iff_forall_isPrime_valuationRing.mp hR p
  rw [ValuationRing.iff_dvd_total]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨a₁, s₁⟩, hx⟩ := IsLocalization.surj Q.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, hy⟩ := IsLocalization.surj Q.primeCompl y
  obtain ⟨r₁, d₁, hd₁, ha₁⟩ := IsFractionRing.div_surjective (A := R) a₁.1
  obtain ⟨r₂, d₂, hd₂, ha₂⟩ := IsFractionRing.div_surjective (A := R) a₂.1
  have hd₁0 : algebraMap R (FractionRing R) d₁ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hd₁
  have hd₂0 : algebraMap R (FractionRing R) d₂ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hd₂
  rcases ValuationRing.dvd_total
      (algebraMap R (Localization.AtPrime p) (r₁ * d₂))
      (algebraMap R (Localization.AtPrime p) (r₂ * d₁)) with hdvd | hdvd
  · exact Or.inl (overring_dvd_of_map_dvd hd₁0 hd₂0 ha₁ ha₂ hx hy hdvd)
  · exact Or.inr (overring_dvd_of_map_dvd hd₂0 hd₁0 ha₂ ha₁ hy hx hdvd)

/-- **Krull dimension of polynomial rings over Prüfer domains**: for any integral domain `R` with
invertible nonzero finitely generated ideals, `ringKrullDim R[X] = 1 + ringKrullDim R`. -/
theorem pruefer_krullDim_polynomialRing {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) :
    ringKrullDim R[X] = 1 + ringKrullDim R :=
  krullDim_polynomialRing_of_valuation_localizations R
    fun m _ ↦ pruefer_invertible_iff_forall_isMaximal_valuationRing.mp hR m

/-- An integral domain `R` is a Dedekind domain if and only if every nonzero finitely generated
ideal of `R` is invertible in `FractionRing R` and `R` is Noetherian. -/
theorem pruefer_noetherian_iff_dedekind (R : Type u) [CommRing R] [IsDomain R] :
    ((∀ I : Ideal R, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R)) * (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1) ∧
        IsNoetherianRing R) ↔ IsDedekindDomain R := by
  refine ⟨fun ⟨hP, hN⟩ ↦ ?_, fun _ ↦ ⟨pruefer_invertible_of_isDedekindDomain, inferInstance⟩⟩
  rw [isDedekindDomain_iff (A := R) (FractionRing R)]
  refine ⟨inferInstance, hN, ⟨fun {p} hp0 hp ↦ ?_⟩, fun {x} hx ↦
    (isIntegrallyClosed_iff (FractionRing R)).mp (pruefer_isIntegrallyClosed_of_invertible hP) hx⟩
  obtain ⟨q, hq_max, hpq⟩ := Ideal.exists_le_maximal p hp.ne_top
  have : q.IsPrime := hq_max.isPrime
  let V := Localization.AtPrime q
  have hV : ValuationRing V := pruefer_invertible_iff_forall_isMaximal_valuationRing.mp hP q
  have : IsDomain V := IsLocalization.isDomain_of_atPrime V q
  have : IsNoetherianRing V := IsLocalization.isNoetherianRing q.primeCompl V hN
  obtain ⟨_, huniq⟩ :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := V)).out 2 4).mp hV
  have hdisj_p : Disjoint (q.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun r hrq hrp ↦ hrq (hpq hrp)
  have hpV_prime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl V p hp hdisj_p
  have hpV_under : (p.map (algebraMap R V)).under R = p :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl V hp hdisj_p
  have hpV_ne : p.map (algebraMap R V) ≠ ⊥ := fun hbot ↦ hp0 (by simpa [hbot] using hpV_under.symm)
  have hpeq : p.map (algebraMap R V) = q.map (algebraMap R V) :=
    (huniq _ hpV_ne hpV_prime).trans (IsLocalization.AtPrime.map_eq_maximalIdeal q V).symm
  have hp_eq_q : p = q := by
    rw [← hpV_under, hpeq]
    exact IsLocalization.under_map_of_isPrime_disjoint q.primeCompl V ‹_›
      (Set.disjoint_left.mpr fun _ h ↦ h)
  exact hp_eq_q ▸ hq_max

/-! ### Concrete Positive and Negative Separation Witnesses -/

/-- The ring of integers `ℤ` is a Bézout domain and has invertible nonzero finitely generated
ideals. -/
theorem int_isBezout_and_pruefer_invertible :
    IsBezout ℤ ∧
      ∀ I : Ideal ℤ, I.FG → I ≠ ⊥ →
        (I : FractionalIdeal ℤ⁰ (FractionRing ℤ)) * (I : FractionalIdeal ℤ⁰ (FractionRing ℤ))⁻¹ =
          1 :=
  ⟨inferInstance, pruefer_invertible_of_isBezout⟩

/-- The field of rational numbers `ℚ` is a Bézout domain and has invertible nonzero finitely
generated ideals. -/
theorem rat_isBezout_and_pruefer_invertible :
    IsBezout ℚ ∧
      ∀ I : Ideal ℚ, I.FG → I ≠ ⊥ →
        (I : FractionalIdeal ℚ⁰ (FractionRing ℚ)) * (I : FractionalIdeal ℚ⁰ (FractionRing ℚ))⁻¹ =
          1 :=
  ⟨inferInstance, pruefer_invertible_of_isBezout⟩

/-- The univariate integer polynomial ring `ℤ[X]` is not a Bézout domain. -/
theorem not_isBezout_int_polynomial : ¬ IsBezout ℤ[X] := by
  intro h
  obtain ⟨d, hd⟩ := (h.isPrincipal_of_FG (Ideal.span {(2 : ℤ[X]), X})
    (Submodule.fg_span (by simp))).principal
  have hd' : Ideal.span {(2 : ℤ[X]), X} = Ideal.span {d} := hd
  have h2 : d ∣ (C (2 : ℤ) : ℤ[X]) := Ideal.mem_span_singleton.mp
    (by rw [← hd']; exact Ideal.subset_span (by simp))
  have hX : d ∣ X := Ideal.mem_span_singleton.mp
    (by rw [← hd']; exact Ideal.subset_span (by simp))
  have hdeg : d.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_le_of_dvd h2 (by norm_num)).trans (by simp))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hX
  obtain ⟨q, hq⟩ := hX
  have h1 : 1 = d.coeff 0 * q.coeff 1 := by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hq
    simpa using this
  have hunit : IsUnit d := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.isUnit_C]
    exact ⟨⟨d.coeff 0, q.coeff 1, h1.symm, by rw [mul_comm]; exact h1.symm⟩, rfl⟩
  have h1mem : (1 : ℤ[X]) ∈ Ideal.span {(2 : ℤ[X]), X} := by
    rw [hd']
    exact (Ideal.span_singleton_eq_top.mpr hunit).symm ▸ Submodule.mem_top
  obtain ⟨p, q', hpq⟩ := Ideal.mem_span_pair.mp h1mem
  have hev := congrArg (Polynomial.eval 0) hpq
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one, mul_zero, add_zero] at hev
  omega

/-- The bivariate rational polynomial ring `MvPolynomial (Fin 2) ℚ` does not satisfy Prüfer
invertibility. -/
theorem not_pruefer_invertible_mvPolynomial_fin_two_rat :
    ¬ ∀ I : Ideal (MvPolynomial (Fin 2) ℚ), I.FG → I ≠ ⊥ →
      (I : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰
          (FractionRing (MvPolynomial (Fin 2) ℚ))) *
        (I : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰
          (FractionRing (MvPolynomial (Fin 2) ℚ)))⁻¹ = 1 := by
  intro hR
  obtain ⟨_, hquad⟩ := pruefer_invertible_iff_isIntegrallyClosed_and_mul_mem_sq.mp hR
  obtain ⟨r, s, hrs⟩ := hquad (MvPolynomial.X 0) (MvPolynomial.X 1)
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hlhs : MvPolynomial.coeffAddMonoidHom m
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by
    simp [m]
  have hrhs : MvPolynomial.coeffAddMonoidHom m
      (r * (MvPolynomial.X 0) ^ 2 + s * (MvPolynomial.X 1) ^ 2 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [map_add, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      show r * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 =
        MvPolynomial.X 0 * (MvPolynomial.X 0 * r) by ring,
      show s * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 =
        MvPolynomial.X 1 * (MvPolynomial.X 1 * s) by ring]
    simp [MvPolynomial.coeff_X_mul', m]
  have h10 : (1 : ℚ) = 0 :=
    hlhs.symm.trans ((congrArg (MvPolynomial.coeffAddMonoidHom m) hrs).trans hrhs)
  exact one_ne_zero h10

end RingTheory.KrullPrueferHomol
