module

public import PaperLib.AlgebraicGeometry.TangentPositivity.OrderedCech
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.BaseChange

import Mathlib.RingTheory.Flat.Localization

/-!
# Ring Specialization, Generic Freeness, and Flat Base Change of Cohomology

This module collects the commutative-algebraic infrastructure used to deduce characteristic-zero
Kodaira vanishing from the characteristic-$p$ Deligne–Illusie / Cartier splitting theorem
(`CartierSplitting.lean`):

1. **Finite-field-squared specialization of finitely generated characteristic-zero subrings**:
   `exists_ringHom_zmod_sq_of_fg_subring` constructs, for any finitely generated subring
   $R \subset K$ of a characteristic-zero field $K$ and any bound $n : \mathbb{N}$, a prime $p > n$
   and a ring homomorphism $R \to \mathrm{ULift}(\mathbb{Z}/p^2\mathbb{Z})$ via a finite
   transcendence basis, the primitive element theorem, Schur's prime-divisor lemma, and a quadratic
   Hensel lift.
2. **Generic freeness and flat base change of sheaf cohomology**:
   `exists_ne_zero_free_baseChange` finds a single nonzero element $g \in R$ of an integral domain
   such that finitely many finitely generated $R$-modules become finite free after every flat base
   change inverting $g$, and `cohomology_flat_baseChange_equiv` shows that sheaf cohomology commutes
   with flat base change via the ordered Čech complex.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry

/-! ### Section 1: Ring specialization `R →+* ULift (ZMod (p ^ 2))` -/

section RingSpecialization

private theorem mvPoly_exists_eval_int_ne_zero_fin :
    ∀ (k : ℕ) (H : MvPolynomial (Fin k) ℤ), H ≠ 0 →
      ∃ a : Fin k → ℤ, MvPolynomial.eval a H ≠ 0
  | 0, H, hH => by
    refine ⟨Fin.elim0, ?_⟩
    have hEq : H = MvPolynomial.C (H.coeff 0) := by
      ext d
      have hd : d = 0 := by ext i; exact Fin.elim0 i
      rw [hd, MvPolynomial.coeff_C]
      simp
    have hc : H.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hEq
      exact hH hEq
    rw [hEq, MvPolynomial.eval_C]
    exact hc
  | k + 1, H, hH => by
    let P : Polynomial (MvPolynomial (Fin k) ℤ) := MvPolynomial.finSuccEquiv ℤ k H
    have hP : P ≠ 0 := fun h0 ↦ hH ((MvPolynomial.finSuccEquiv ℤ k).injective (by
      simpa [P] using h0))
    have hcoeff : ∃ d : ℕ, P.coeff d ≠ 0 := by
      by_contra h
      push Not at h
      exact hP (by ext d; rw [h d, Polynomial.coeff_zero])
    obtain ⟨d, hd⟩ := hcoeff
    obtain ⟨a', ha'⟩ := mvPoly_exists_eval_int_ne_zero_fin k (P.coeff d) hd
    let Q : Polynomial ℤ := P.map (MvPolynomial.eval a')
    have hQ : Q ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℤ ↦ p.coeff d) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact ha' this
    obtain ⟨a0, ha0⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
    refine ⟨Fin.cons a0 a', ?_⟩
    have hnotroot : Q.eval a0 ≠ 0 := by
      intro hr
      exact ha0 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hr))
    have heval : MvPolynomial.eval (Fin.cons a0 a') H = Q.eval a0 :=
      MvPolynomial.eval_eq_eval_mv_eval' a' a0 H
    rw [heval]
    exact hnotroot

private theorem mvPoly_exists_eval_int_ne_zero {ι : Type*} [Finite ι]
    (H : MvPolynomial ι ℤ) (hH : H ≠ 0) :
    ∃ a : ι → ℤ, MvPolynomial.eval a H ≠ 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let H' : MvPolynomial (Fin (Fintype.card ι)) ℤ := MvPolynomial.rename e H
  have hH' : H' ≠ 0 := fun h0 ↦ hH ((MvPolynomial.renameEquiv ℤ e).injective (by
    simpa [H'] using h0))
  obtain ⟨a, ha⟩ := mvPoly_exists_eval_int_ne_zero_fin (Fintype.card ι) H' hH'
  refine ⟨a ∘ e, ?_⟩
  have hev : MvPolynomial.eval (a ∘ e) H = MvPolynomial.eval a H' := by
    simpa [H'] using (MvPolynomial.eval_rename e a H).symm
  rw [hev]
  exact ha

private theorem schur_exists_prime_dvd_eval (Q : Polynomial ℤ) (hdeg : 1 ≤ Q.natDegree) (N : ℕ) :
    ∃ (p : ℕ) (x0 : ℤ), Nat.Prime p ∧ N < p ∧ (p : ℤ) ∣ Q.eval x0 := by
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  by_cases hc0 : Q.eval 0 = 0
  · obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 1)
    exact ⟨p, 0, hp, by omega, by rw [hc0]; exact dvd_zero _⟩
  · set c : ℤ := Q.eval 0
    have hcoeff0 : Q.coeff 0 = c := Polynomial.coeff_zero_eq_eval_zero Q
    set B : ℕ := N + 1
    set M : ℤ := (B.factorial : ℤ)
    have hMpos : 0 < M := Int.natCast_pos.mpr (Nat.factorial_pos B)
    have hcM : c * M ≠ 0 := mul_ne_zero hc0 (ne_of_gt hMpos)
    have hne_sub : ∀ v : ℤ, Q - Polynomial.C v ≠ 0 := fun v hv ↦ by
      have hEq : Q = Polynomial.C v := sub_eq_zero.mp hv
      rw [hEq, Polynomial.natDegree_C] at hdeg
      omega
    let bad : Finset ℤ :=
      (Q.roots.toFinset ∪ (Q - Polynomial.C c).roots.toFinset) ∪
        (Q - Polynomial.C (-c)).roots.toFinset
    let badK : Finset ℤ := bad.preimage (fun k : ℤ ↦ k * (c * M))
      (fun k1 _ k2 _ h ↦ mul_right_cancel₀ hcM h)
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset badK
    set x0 : ℤ := k * (c * M)
    have hx_notbad : x0 ∉ bad := fun hmem ↦ hk (Finset.mem_preimage.mpr hmem)
    have hval0 : Q.eval x0 ≠ 0 := fun h ↦ hx_notbad <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ <| Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr h)
    have hvalc : Q.eval x0 ≠ c := fun h ↦ hx_notbad <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ <| Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hne_sub c)).mpr (by simp [h]))
    have hvalnc : Q.eval x0 ≠ -c := fun h ↦ hx_notbad <| Finset.mem_union_right _ <|
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne_sub (-c))).mpr (by simp [h]))
    let R : Polynomial ℤ := Q.divX
    have hQsplit : Q = Polynomial.C c + Polynomial.X * R := by
      have h := Polynomial.X_mul_divX_add Q
      rw [hcoeff0] at h
      rw [← h, add_comm]
    set g : ℤ := 1 + k * M * R.eval x0
    have hQx0 : Q.eval x0 = c * g := by
      conv_lhs => rw [hQsplit]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        x0, g]
      ring
    have hg0 : g ≠ 0 := fun h ↦ hval0 (by rw [hQx0, h, mul_zero])
    have hg1 : g ≠ 1 := fun h ↦ hvalc (by rw [hQx0, h, mul_one])
    have hgn1 : g ≠ -1 := fun h ↦ hvalnc (by rw [hQx0, h, mul_neg_one])
    have hg_abs : g.natAbs ≠ 1 := by
      intro h1
      rcases Int.natAbs_eq_iff.mp h1 with h | h
      · exact hg1 (by simpa using h)
      · exact hgn1 (by simpa using h)
    set p : ℕ := g.natAbs.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_abs
    have hpg : (p : ℤ) ∣ g := Int.natCast_dvd.mpr (Nat.minFac_dvd g.natAbs)
    have hpQ : (p : ℤ) ∣ Q.eval x0 := by
      rw [hQx0]
      exact dvd_mul_of_dvd_right hpg c
    have hNp : N < p := by
      by_contra hle
      push Not at hle
      have hpB : p ≤ B := by omega
      have hpM : (p : ℤ) ∣ M := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpB)
      have hpterm : (p : ℤ) ∣ k * M * R.eval x0 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM k) _
      have hp1 : (p : ℤ) ∣ 1 := by
        have hsub : g - k * M * R.eval x0 = 1 := by dsimp only [g]; ring
        rw [← hsub]
        exact dvd_sub hpg hpterm
      have hp1nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
      exact hp.not_dvd_one hp1nat
    exact ⟨p, x0, hp, hNp, hpQ⟩

private theorem taylor_pow_dvd (x0 h : ℤ) :
    ∀ k : ℕ, h ^ 2 ∣ (x0 + h) ^ k - x0 ^ k - (k : ℤ) * h * x0 ^ (k - 1)
  | 0 => by simp
  | 1 => by simp
  | k + 1 => by
    have ih := taylor_pow_dvd x0 h k
    have h1 : (x0 + h) ^ (k + 1) - x0 ^ (k + 1) - ((k + 1 : ℕ) : ℤ) * h * x0 ^ k =
        (x0 + h) * ((x0 + h) ^ k - x0 ^ k - (k : ℤ) * h * x0 ^ (k - 1)) +
          h ^ 2 * ((k : ℤ) * x0 ^ (k - 1)) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
    rw [Nat.add_sub_cancel, h1]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

private theorem taylor_eval_dvd (Q : Polynomial ℤ) (x0 h : ℤ) :
    h ^ 2 ∣ Q.eval (x0 + h) - Q.eval x0 - h * Q.derivative.eval x0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (p + q).eval (x0 + h) - (p + q).eval x0 - h * (p + q).derivative.eval x0 =
        (p.eval (x0 + h) - p.eval x0 - h * p.derivative.eval x0) +
        (q.eval (x0 + h) - q.eval x0 - h * q.derivative.eval x0) := by
      simp only [Polynomial.eval_add, Polynomial.derivative_add]; ring
    rw [heq]
    exact dvd_add hp hq
  | monomial k c =>
    have hderiv : (Polynomial.monomial k c).derivative.eval x0 =
        c * (k : ℤ) * x0 ^ (k - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    have heq : (Polynomial.monomial k c).eval (x0 + h) - (Polynomial.monomial k c).eval x0 -
        h * (Polynomial.monomial k c).derivative.eval x0 =
        c * ((x0 + h) ^ k - x0 ^ k - (k : ℤ) * h * x0 ^ (k - 1)) := by
      rw [Polynomial.eval_monomial, Polynomial.eval_monomial, hderiv]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right (taylor_pow_dvd x0 h k) c

private theorem hensel_lift_zmod_sq (Q : Polynomial ℤ) {p : ℕ} (hp : Nat.Prime p)
    {x0 : ℤ} (hroot : (p : ℤ) ∣ Q.eval x0) (hndvd : ¬ (p : ℤ) ∣ Q.derivative.eval x0) :
    ∃ x1 : ℤ, ((p ^ 2 : ℕ) : ℤ) ∣ Q.eval x1 := by
  let q' : ℤ := Q.derivative.eval x0
  have hcop : Nat.Coprime p q'.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)
  have hgcd : Int.gcd (p : ℤ) q' = 1 := by
    change Nat.gcd (p : ℤ).natAbs q'.natAbs = 1
    rw [Int.natAbs_natCast]
    exact hcop
  have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) q' + q' * Int.gcdB (p : ℤ) q' := by
    simpa [hgcd] using Int.gcd_eq_gcd_ab (p : ℤ) q'
  let w : ℤ := Int.gcdB (p : ℤ) q'
  have hw_dvd : (p : ℤ) ∣ 1 - w * q' := ⟨Int.gcdA (p : ℤ) q', by dsimp only [w]; linarith⟩
  let h : ℤ := -Q.eval x0 * w
  let x1 : ℤ := x0 + h
  have hph : (p : ℤ) ∣ h := dvd_mul_of_dvd_left (dvd_neg.mpr hroot) w
  have hp2_h2 : ((p ^ 2 : ℕ) : ℤ) ∣ h ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow_of_dvd hph 2
  have hp2_lin : ((p ^ 2 : ℕ) : ℤ) ∣ Q.eval x0 + h * Q.derivative.eval x0 := by
    have heq : Q.eval x0 + h * Q.derivative.eval x0 =
        Q.eval x0 * (1 - w * Q.derivative.eval x0) := by dsimp only [h]; ring
    rw [heq, Nat.cast_pow, sq]
    exact mul_dvd_mul hroot hw_dvd
  have htay : ((p ^ 2 : ℕ) : ℤ) ∣ Q.eval x1 - (Q.eval x0 + h * Q.derivative.eval x0) := by
    have hsub : Q.eval x1 - (Q.eval x0 + h * Q.derivative.eval x0) =
        Q.eval (x0 + h) - Q.eval x0 - h * Q.derivative.eval x0 := by dsimp only [x1]; ring
    rw [hsub]
    exact hp2_h2.trans (taylor_eval_dvd Q x0 h)
  refine ⟨x1, ?_⟩
  have hadd : Q.eval x1 =
      (Q.eval x1 - (Q.eval x0 + h * Q.derivative.eval x0)) +
        (Q.eval x0 + h * Q.derivative.eval x0) := by ring
  rw [hadd]
  exact dvd_add htay hp2_lin

private theorem isUnit_intCast_zmod_pow_of_prime_gt {p : ℕ} (hp : Nat.Prime p) {z : ℤ}
    (hz : z ≠ 0) (hgt : z.natAbs < p) : IsUnit (z : ZMod (p ^ 2)) := by
  have hndvd : ¬ p ∣ z.natAbs := fun h ↦ by
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    exact absurd (Nat.le_of_dvd hpos h) (not_le.mpr hgt)
  have hcop : Nat.Coprime z.natAbs (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  have hu_abs : IsUnit ((z.natAbs : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime z.natAbs (p ^ 2)).mpr hcop
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    simpa using hu_abs
  · have hz' : z = -((z.natAbs : ℕ) : ℤ) := by omega
    rw [hz', Int.cast_neg, Int.cast_natCast]
    exact hu_abs.neg

private theorem exists_fraction_mvPoly_of_mem_adjoin {K : Type u} [Field K] [CharZero K]
    (t : Set K) (ht : AlgebraicIndependent ℚ ((↑) : t → K)) :
    let ev0 : MvPolynomial t ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) Subtype.val
    ∀ e ∈ IntermediateField.adjoin ℚ t,
      ∃ a b : MvPolynomial t ℤ, b ≠ 0 ∧ e = ev0 a / ev0 b := by
  intro ev0
  have hev0_inj : Function.Injective ev0 := by
    have hcomp : (MvPolynomial.aeval (R := ℚ) ((↑) : t → K)).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) = ev0 := by
      refine MvPolynomial.ringHom_ext (fun z ↦ ?_) (fun i ↦ ?_)
      · simp [ev0]
      · simp [ev0]
    rw [← hcomp]
    intro a b hab
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (ht hab)
  let S : Subfield K :=
    { carrier := { x : K | ∃ a b : MvPolynomial t ℤ, b ≠ 0 ∧ x = ev0 a / ev0 b }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
        refine ⟨a1 * b2 + a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
        have hb1' : ev0 b1 ≠ 0 := fun h ↦ hb1 (hev0_inj (by simpa using h))
        have hb2' : ev0 b2 ≠ 0 := fun h ↦ hb2 (hev0_inj (by simpa using h))
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1' hb2']
        ring
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
        refine ⟨a1 * a2, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [ha]
        · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin ℚ t ≤
      S.toIntermediateField (fun q ↦ by
        rw [eq_ratCast, Rat.cast_def]
        exact S.div_mem (S.intCast_mem q.num)
          (by rw [← Int.cast_natCast (R := K) q.den]; exact S.intCast_mem (q.den : ℤ))) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨MvPolynomial.X ⟨x, hx⟩, 1, one_ne_zero, by simp [ev0]⟩
  exact fun e he ↦ hle he

private theorem exists_finset_transcendence_basis {K : Type u} [Field K] [CharZero K]
    (s : Finset K) :
    ∃ t : Set K, AlgebraicIndepOn ℚ id t ∧ t ⊆ (s : Set K) ∧
      ∀ x ∈ (s : Set K), IsAlgebraic (IntermediateField.adjoin ℚ t) x := by
  have hind0 : AlgebraicIndepOn ℚ id (∅ : Set K) :=
    (algebraicIndependent_empty_iff ℚ K).mpr (FaithfulSMul.algebraMap_injective ℚ K)
  obtain ⟨t, -, ⟨ht_ind, hts⟩, ht_max⟩ :=
    exists_maximal_algebraicIndependent (R := ℚ) ∅ (s : Set K) (Set.empty_subset _) hind0
  refine ⟨t, ht_ind, hts, fun x hx ↦ ?_⟩
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ t
  by_cases hxt : x ∈ t
  · exact isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin ℚ t hxt⟩ : E)
  · have hnot : ¬ AlgebraicIndepOn ℚ id (insert x t) := by
      intro hind_ins
      have hle := ht_max ⟨hind_ins, Set.insert_subset_iff.mpr ⟨hx, hts⟩⟩ (Set.subset_insert x t)
      exact hxt (hle (Set.mem_insert x t))
    have hnot_opt : ¬ AlgebraicIndependent ℚ (fun o : Option t ↦ o.elim x fun i ↦ id i.1) := by
      intro hind_opt
      have hrange : Set.range (fun o : Option t ↦ o.elim x fun i ↦ id i.1) = insert x t := by
        ext y
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨o, rfl⟩
          cases o with
          | none => exact Or.inl rfl
          | some i => exact Or.inr i.2
        · rintro (rfl | hy)
          · exact ⟨none, rfl⟩
          · exact ⟨some ⟨y, hy⟩, rfl⟩
      have h1 := (algebraicIndependent_subtype_range hind_opt.injective).2 hind_opt
      rw [hrange] at h1
      exact hnot h1
    have halg_adjoin : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : t → K))) x := by
      by_contra hna
      exact hnot_opt ((ht_ind.option_iff_transcendental x).mpr hna)
    have hleE : Algebra.adjoin ℚ (Set.range ((↑) : t → K)) ≤ E.toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin ℚ t i.2
    let ιE : Algebra.adjoin ℚ (Set.range ((↑) : t → K)) →+* E :=
      (Subalgebra.inclusion hleE).toRingHom
    have hιE_inj : Function.Injective ιE :=
      fun a b hab ↦ Subtype.ext (congrArg (fun y : E ↦ (y : K)) hab)
    obtain ⟨p, hp0, hpx⟩ := halg_adjoin
    refine ⟨p.map ιE, fun h0 ↦ hp0 (Polynomial.map_injective ιE hιE_inj (by simpa using h0)), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpx

private theorem units_pow_mul_inv_pow {A : Type*} [CommRing A] (u : Aˣ) (a : A) (k1 k2 : ℕ) :
    (u : A) ^ k2 * a * (((u⁻¹ : Aˣ) : A) ^ k1 * ((u⁻¹ : Aˣ) : A) ^ k2) =
      a * ((u⁻¹ : Aˣ) : A) ^ k1 := by
  have hk : (u : A) ^ k2 * ((u⁻¹ : Aˣ) : A) ^ k2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  calc (u : A) ^ k2 * a * (((u⁻¹ : Aˣ) : A) ^ k1 * ((u⁻¹ : Aˣ) : A) ^ k2)
      = ((u : A) ^ k2 * ((u⁻¹ : Aˣ) : A) ^ k2) * (a * ((u⁻¹ : Aˣ) : A) ^ k1) := by ring
    _ = a * ((u⁻¹ : Aˣ) : A) ^ k1 := by rw [hk, one_mul]

private theorem ringHom_zmod_sq_of_presentation
    {K : Type u} [Field K] {ι : Type u} [Finite ι]
    (ev0 : MvPolynomial ι ℤ →+* K) (α : K)
    (P U0 V0 : Polynomial (MvPolynomial ι ℤ)) (D0 H : MvPolynomial ι ℤ)
    (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (hbezout : U0 * P + V0 * P.derivative = Polynomial.C D0)
    (hD0_dvd : D0 ∣ H) (hH_ne : H ≠ 0)
    (hker_dvd : ∀ G : Polynomial (MvPolynomial ι ℤ),
      Polynomial.eval₂RingHom ev0 α G = 0 → P ∣ G)
    (R : Subring K)
    (hR_pres : ∀ y ∈ R, ∃ (G : Polynomial (MvPolynomial ι ℤ)) (k : ℕ),
      ev0 H ^ k * y = Polynomial.eval₂RingHom ev0 α G)
    (n : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nonempty (R →+* ULift.{u} (ZMod (p ^ 2))) := by
  obtain ⟨a, haH⟩ := mvPoly_exists_eval_int_ne_zero H hH_ne
  let Q : Polynomial ℤ := P.map (MvPolynomial.eval a)
  have hQ_deg : 1 ≤ Q.natDegree := by rwa [hP_monic.natDegree_map]
  let N : ℕ := max n (MvPolynomial.eval a H).natAbs
  obtain ⟨p, x0, hp, hNp, hpQ⟩ := schur_exists_prime_dvd_eval Q hQ_deg N
  have hnp : n < p := lt_of_le_of_lt (le_max_left _ _) hNp
  have hHp : (MvPolynomial.eval a H).natAbs < p := lt_of_le_of_lt (le_max_right _ _) hNp
  have hD0_dvd_H : MvPolynomial.eval a D0 ∣ MvPolynomial.eval a H :=
    map_dvd (MvPolynomial.eval a) hD0_dvd
  have hp_ndvd_H : ¬ (p : ℤ) ∣ MvPolynomial.eval a H := fun h ↦ by
    have hnat : p ∣ (MvPolynomial.eval a H).natAbs := Int.natCast_dvd.mp h
    have hpos : 0 < (MvPolynomial.eval a H).natAbs := Int.natAbs_pos.mpr haH
    exact absurd (Nat.le_of_dvd hpos hnat) (not_le.mpr hHp)
  have hp_ndvd_D0 : ¬ (p : ℤ) ∣ MvPolynomial.eval a D0 := fun h ↦ hp_ndvd_H (h.trans hD0_dvd_H)
  have hp_ndvd_Q' : ¬ (p : ℤ) ∣ Q.derivative.eval x0 := by
    intro hQ'
    have hbez_ev := congrArg (fun q : Polynomial (MvPolynomial ι ℤ) ↦
      (q.map (MvPolynomial.eval a)).eval x0) hbezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] at hbez_ev
    have hdvd : (p : ℤ) ∣ MvPolynomial.eval a D0 := by
      rw [← hbez_ev]
      exact dvd_add (dvd_mul_of_dvd_right hpQ _) (dvd_mul_of_dvd_right hQ' _)
    exact hp_ndvd_D0 hdvd
  obtain ⟨x1, hx1⟩ := hensel_lift_zmod_sq Q hp hpQ hp_ndvd_Q'
  let evZ : MvPolynomial ι ℤ →+* ZMod (p ^ 2) :=
    (Int.castRingHom (ZMod (p ^ 2))).comp (MvPolynomial.eval a)
  let ψ : Polynomial (MvPolynomial ι ℤ) →+* ZMod (p ^ 2) :=
    Polynomial.eval₂RingHom evZ (x1 : ZMod (p ^ 2))
  let φ : Polynomial (MvPolynomial ι ℤ) →+* K := Polynomial.eval₂RingHom ev0 α
  have hφC (c : MvPolynomial ι ℤ) : φ (Polynomial.C c) = ev0 c := Polynomial.eval₂_C ev0 α
  have hψC (c : MvPolynomial ι ℤ) : ψ (Polynomial.C c) = evZ c :=
    Polynomial.eval₂_C evZ (x1 : ZMod (p ^ 2))
  have hψP : ψ P = 0 := by
    have h1 : ψ P = ((Q.eval x1 : ℤ) : ZMod (p ^ 2)) := by
      change Polynomial.eval₂ ((Int.castRingHom (ZMod (p ^ 2))).comp (MvPolynomial.eval a))
        (x1 : ZMod (p ^ 2)) P = Int.castRingHom (ZMod (p ^ 2)) (Q.eval x1)
      rw [← Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ Q (RingHom.id ℤ) (Int.castRingHom (ZMod (p ^ 2))) x1).symm
    rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hx1
  have hker_le : ∀ G : Polynomial (MvPolynomial ι ℤ), φ G = 0 → ψ G = 0 := fun G hG ↦ by
    obtain ⟨qG, rfl⟩ := hker_dvd G hG
    rw [map_mul ψ, hψP, zero_mul]
  have huH : IsUnit (evZ H) := isUnit_intCast_zmod_pow_of_prime_gt hp haH hHp
  let uH : (ZMod (p ^ 2))ˣ := huH.unit
  have huH_val : (uH : ZMod (p ^ 2)) = evZ H := huH.unit_spec
  have hwell : ∀ (y : K) (G1 G2 : Polynomial (MvPolynomial ι ℤ)) (k1 k2 : ℕ),
      ev0 H ^ k1 * y = φ G1 → ev0 H ^ k2 * y = φ G2 →
      ψ G1 * ((uH⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) ^ k1 =
        ψ G2 * ((uH⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) ^ k2 := by
    intro y G1 G2 k1 k2 h1 h2
    have hker : φ (Polynomial.C (H ^ k2) * G1 - Polynomial.C (H ^ k1) * G2) = 0 := by
      rw [map_sub φ, map_mul φ, map_mul φ, hφC, hφC, map_pow ev0, map_pow ev0, ← h1, ← h2]
      ring
    have hψ0 := hker_le _ hker
    rw [map_sub ψ, map_mul ψ, map_mul ψ, hψC, hψC, map_pow evZ, map_pow evZ, ← huH_val,
      sub_eq_zero] at hψ0
    rw [← units_pow_mul_inv_pow uH (ψ G1) k1 k2, hψ0,
      mul_comm (((uH⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) ^ k1),
      units_pow_mul_inv_pow uH (ψ G2) k2 k1]
  let χ : R →+* ZMod (p ^ 2) :=
    { toFun := fun y ↦
        let h := hR_pres y.1 y.2
        ψ h.choose * ((uH⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) ^ h.choose_spec.choose
      map_one' := by
        have h := hwell 1 (hR_pres 1 R.one_mem).choose 1 (hR_pres 1 R.one_mem).choose_spec.choose 0
          (hR_pres 1 R.one_mem).choose_spec.choose_spec (by simp)
        simpa using h
      map_zero' := by
        have h := hwell 0 (hR_pres 0 R.zero_mem).choose 0
          (hR_pres 0 R.zero_mem).choose_spec.choose 0
          (hR_pres 0 R.zero_mem).choose_spec.choose_spec (by simp)
        simpa using h
      map_mul' := fun y1 y2 ↦ by
        let G1 := (hR_pres y1.1 y1.2).choose
        let k1 := (hR_pres y1.1 y1.2).choose_spec.choose
        let h1 := (hR_pres y1.1 y1.2).choose_spec.choose_spec
        let G2 := (hR_pres y2.1 y2.2).choose
        let k2 := (hR_pres y2.1 y2.2).choose_spec.choose
        let h2 := (hR_pres y2.1 y2.2).choose_spec.choose_spec
        have hmul : ev0 H ^ (k1 + k2) * (y1 * y2).1 = φ (G1 * G2) := by
          rw [Subring.coe_mul, map_mul φ, ← h1, ← h2, pow_add]; ring
        have h := hwell (y1 * y2).1 (hR_pres (y1 * y2).1 (y1 * y2).2).choose (G1 * G2)
          (hR_pres (y1 * y2).1 (y1 * y2).2).choose_spec.choose (k1 + k2)
          (hR_pres (y1 * y2).1 (y1 * y2).2).choose_spec.choose_spec hmul
        rw [h, map_mul ψ, pow_add]
        ring
      map_add' := fun y1 y2 ↦ by
        let G1 := (hR_pres y1.1 y1.2).choose
        let k1 := (hR_pres y1.1 y1.2).choose_spec.choose
        let h1 := (hR_pres y1.1 y1.2).choose_spec.choose_spec
        let G2 := (hR_pres y2.1 y2.2).choose
        let k2 := (hR_pres y2.1 y2.2).choose_spec.choose
        let h2 := (hR_pres y2.1 y2.2).choose_spec.choose_spec
        have hadd : ev0 H ^ (k1 + k2) * (y1 + y2).1 =
            φ (Polynomial.C (H ^ k2) * G1 + Polynomial.C (H ^ k1) * G2) := by
          rw [Subring.coe_add, map_add φ, map_mul φ, map_mul φ, hφC, hφC, map_pow ev0,
            map_pow ev0, ← h1, ← h2, pow_add]
          ring
        have h := hwell (y1 + y2).1 (hR_pres (y1 + y2).1 (y1 + y2).2).choose
          (Polynomial.C (H ^ k2) * G1 + Polynomial.C (H ^ k1) * G2)
          (hR_pres (y1 + y2).1 (y1 + y2).2).choose_spec.choose (k1 + k2)
          (hR_pres (y1 + y2).1 (y1 + y2).2).choose_spec.choose_spec hadd
        rw [h, map_add ψ, map_mul ψ, map_mul ψ, hψC, hψC, map_pow evZ, map_pow evZ, ← huH_val,
          pow_add, add_mul, units_pow_mul_inv_pow uH (ψ G1) k1 k2,
          mul_comm (((uH⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) ^ k1),
          units_pow_mul_inv_pow uH (ψ G2) k2 k1] }
  let liftHom : ZMod (p ^ 2) →+* ULift.{u} (ZMod (p ^ 2)) :=
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨p, hp, hnp, ⟨liftHom.comp χ⟩⟩

/-- **Quadratic finite-field specialization**: every finitely generated subring `R` of a
characteristic-zero field `K` admits a ring homomorphism `R →+* ULift (ZMod (p ^ 2))` for some
prime `p > n`. -/
theorem exists_ringHom_zmod_sq_of_fg_subring
    {K : Type u} [Field K] [CharZero K] (R : Subring K)
    (hR : ∃ s : Finset K, R = Subring.closure (s : Set K)) (n : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nonempty (R →+* ULift.{u} (ZMod (p ^ 2))) := by
  obtain ⟨s, rfl⟩ := hR
  obtain ⟨t, ht_ind, hts, hs_alg⟩ := exists_finset_transcendence_basis s
  have ht_fin : t.Finite := s.finite_toSet.subset hts
  let _ : Fintype t := ht_fin.fintype
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ t
  let F : IntermediateField E K := IntermediateField.adjoin E (s : Set K)
  have _ : FiniteDimensional E F :=
    IntermediateField.finiteDimensional_adjoin (fun x hx ↦ (hs_alg x hx).isIntegral)
  have _ : CharZero E := RingHom.charZero E.val.toRingHom
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element E F
  let ev0 : MvPolynomial t ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) Subtype.val
  have hev0_mem : ∀ p : MvPolynomial t ℤ, ev0 p ∈ E := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C z =>
      simp [ev0]
    | add p q hp hq =>
      simpa [map_add] using E.add_mem hp hq
    | mul_X p i hp =>
      simpa [ev0, map_mul] using E.mul_mem hp (IntermediateField.subset_adjoin ℚ t i.2)
  let evE : MvPolynomial t ℤ →+* E := ev0.codRestrict E.toSubring hev0_mem
  have hev0_inj : Function.Injective ev0 := by
    have hcomp : (MvPolynomial.aeval (R := ℚ) ((↑) : t → K)).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) = ev0 := by
      refine MvPolynomial.ringHom_ext (fun z ↦ ?_) (fun i ↦ ?_)
      · simp [ev0]
      · simp [ev0]
    rw [← hcomp]
    intro a b hab
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (ht_ind hab)
  have hevE_inj : Function.Injective evE := fun p q hpq ↦
    hev0_inj (congrArg Subtype.val hpq)
  have hfrac : ∀ e : E, ∃ a b : MvPolynomial t ℤ, b ≠ 0 ∧ e = evE a / evE b := fun e ↦ by
    obtain ⟨a, b, hb, hEq⟩ := exists_fraction_mvPoly_of_mem_adjoin t ht_ind e.1 e.2
    refine ⟨a, b, hb, Subtype.ext ?_⟩
    simpa [evE, ev0] using hEq
  let μ0 : Polynomial E := minpoly E α0
  have hα0_int : _root_.IsIntegral E α0 := Algebra.IsIntegral.isIntegral α0
  have hμ0_monic : μ0.Monic := minpoly.monic hα0_int
  have hμ0_deg : 1 ≤ μ0.natDegree := minpoly.natDegree_pos hα0_int
  let m : ℕ := μ0.natDegree
  have hcoeff_frac : ∀ k : Fin m, ∃ a b : MvPolynomial t ℤ,
      b ≠ 0 ∧ μ0.coeff k.1 = evE a / evE b := fun k ↦ hfrac (μ0.coeff k.1)
  choose num den hden_ne hcoeff_eq using hcoeff_frac
  let δ : MvPolynomial t ℤ := ∏ k : Fin m, den k
  have hδ_ne : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hden_ne k)
  have hevE_δ : evE δ ≠ 0 := fun h0 ↦ hδ_ne (hevE_inj (by simpa using h0))
  let α : F := evE δ • α0
  have hα_gen : IntermediateField.adjoin E ({α} : Set F) = ⊤ := by
    rw [← hα0]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      change algebraMap E F (evE δ) * α0 ∈ IntermediateField.adjoin E ({α0} : Set F)
      exact mul_mem (IntermediateField.algebraMap_mem _ (evE δ))
        (IntermediateField.mem_adjoin_simple_self E α0)
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      have hα0_eq : α0 = algebraMap E F (evE δ)⁻¹ * α := by
        change α0 = (evE δ)⁻¹ • (evE δ • α0)
        rw [smul_smul, inv_mul_cancel₀ hevE_δ, one_smul]
      rw [hα0_eq]
      exact mul_mem (IntermediateField.algebraMap_mem _ (evE δ)⁻¹)
        (IntermediateField.mem_adjoin_simple_self E α)
  let coefP (k : Fin m) : MvPolynomial t ℤ :=
    δ ^ (m - k.1 - 1) * (∏ j ∈ Finset.univ.erase k, den j) * num k
  have hcoefP_ev (k : Fin m) : evE (coefP k) = evE δ ^ (m - k.1) * μ0.coeff k.1 := by
    have hsplit : δ = den k * ∏ j ∈ Finset.univ.erase k, den j :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ k)).symm
    have hpow : m - k.1 = (m - k.1 - 1) + 1 := by omega
    have hden_ev : evE (den k) ≠ 0 := fun h0 ↦ hden_ne k (hevE_inj (by simpa using h0))
    calc evE (coefP k)
        = evE δ ^ (m - k.1 - 1) * evE (∏ j ∈ Finset.univ.erase k, den j) * evE (num k) := by
          dsimp only [coefP]
          rw [map_mul evE, map_mul evE, map_pow evE]
      _ = evE δ ^ (m - k.1 - 1) * (evE (den k) * evE (∏ j ∈ Finset.univ.erase k, den j)) *
            (evE (num k) / evE (den k)) := by
          field_simp [hden_ev]
      _ = evE δ ^ (m - k.1 - 1) * evE δ * μ0.coeff k.1 := by
          rw [← map_mul evE, ← hsplit, hcoeff_eq k]
      _ = evE δ ^ (m - k.1) * μ0.coeff k.1 := by
          rw [← pow_succ, ← hpow]
  let P : Polynomial (MvPolynomial t ℤ) :=
    Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C (coefP k) * Polynomial.X ^ k.1
  have hsum_deg_lt :
      (∑ k : Fin m, Polynomial.C (coefP k) * Polynomial.X ^ k.1).degree < (m : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun k _ ↦
      (Polynomial.degree_C_mul_X_pow_le k.1 (coefP k)).trans_lt (WithBot.coe_lt_coe.mpr k.2)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add hsum_deg_lt
  have hP_natDeg : P.natDegree = m := by
    have hdeg_eq : P.degree = (m : WithBot ℕ) := by
      dsimp only [P]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hsum_deg_lt), Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hP_aeval : Polynomial.aeval α (P.map evE) = 0 := by
    have hmap : P.map evE = Polynomial.X ^ m +
        ∑ k : Fin m, Polynomial.C (evE (coefP k)) * Polynomial.X ^ k.1 := by
      simp [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul]
    rw [hmap, map_add, map_pow, map_sum, Polynomial.aeval_X]
    have hα_def : α = algebraMap E F (evE δ) * α0 := Algebra.smul_def (evE δ) α0
    have hsum : ∑ k : Fin m, (Polynomial.aeval α)
        (Polynomial.C (evE (coefP k)) * Polynomial.X ^ k.1) =
        algebraMap E F (evE δ) ^ m *
          ∑ k : Fin m, algebraMap E F (μ0.coeff k.1) * α0 ^ k.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hcoefP_ev k, map_mul,
        map_pow, hα_def, mul_pow]
      have hpow : m - k.1 + k.1 = m := Nat.sub_add_cancel (le_of_lt k.2)
      calc algebraMap E F (evE δ) ^ (m - k.1) * algebraMap E F (μ0.coeff k.1) *
              (algebraMap E F (evE δ) ^ k.1 * α0 ^ k.1)
          = (algebraMap E F (evE δ) ^ (m - k.1) * algebraMap E F (evE δ) ^ k.1) *
              (algebraMap E F (μ0.coeff k.1) * α0 ^ k.1) := by ring
        _ = algebraMap E F (evE δ) ^ m * (algebraMap E F (μ0.coeff k.1) * α0 ^ k.1) := by
            rw [← pow_add, hpow]
    rw [hsum, hα_def, mul_pow, ← mul_add]
    have hμ0_sum : α0 ^ m + ∑ k : Fin m, algebraMap E F (μ0.coeff k.1) * α0 ^ k.1 = 0 := by
      have h1 : Polynomial.aeval α0 μ0 = 0 := minpoly.aeval E α0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h1
      have hlead : μ0.coeff m = 1 := hμ0_monic.coeff_natDegree
      rw [hlead, map_one, one_mul, add_comm] at h1
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ algebraMap E F (μ0.coeff k) * α0 ^ k) m]
      exact h1
    rw [hμ0_sum, mul_zero]
  have hP_minpoly : P.map evE = minpoly E α := by
    have hα_int : _root_.IsIntegral E α := Algebra.IsIntegral.isIntegral α
    have hdvd : minpoly E α ∣ P.map evE := minpoly.dvd E α hP_aeval
    have hdeg_α : (minpoly E α).natDegree = m := by
      have h1 := IntermediateField.adjoin.finrank hα_int
      have h2 := IntermediateField.adjoin.finrank hα0_int
      rw [hα_gen] at h1
      rw [hα0] at h2
      exact h1.symm.trans h2
    have hmon_map : (P.map evE).Monic := hP_monic.map evE
    have hdeg_map : (P.map evE).natDegree = m := by
      rw [hP_monic.natDegree_map, hP_natDeg]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα_int) hmon_map
      hdvd (by omega)
  have hμ_sep : (P.map evE).Separable := by
    rw [hP_minpoly]
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral α)).separable
  obtain ⟨uE, vE, huvE⟩ := hμ_sep
  have hclear_poly : ∀ q : Polynomial E, ∃ (Q0 : Polynomial (MvPolynomial t ℤ))
      (d0 : MvPolynomial t ℤ), d0 ≠ 0 ∧ Q0.map evE = Polynomial.C (evE d0) * q := fun q ↦ by
    have hfc : ∀ i : Fin (q.natDegree + 1), ∃ a b : MvPolynomial t ℤ,
        b ≠ 0 ∧ q.coeff i.1 = evE a / evE b := fun i ↦ hfrac (q.coeff i.1)
    choose a b hb hab using hfc
    let d0 : MvPolynomial t ℤ := ∏ i : Fin (q.natDegree + 1), b i
    have hd0 : d0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i
    let Q0 : Polynomial (MvPolynomial t ℤ) :=
      ∑ i : Fin (q.natDegree + 1),
        Polynomial.C ((∏ j ∈ Finset.univ.erase i, b j) * a i) * Polynomial.X ^ i.1
    refine ⟨Q0, d0, hd0, ?_⟩
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hk : k < q.natDegree + 1
    · let ki : Fin (q.natDegree + 1) := ⟨k, hk⟩
      have hcoeffQ : Q0.coeff k = (∏ j ∈ Finset.univ.erase ki, b j) * a ki := by
        dsimp only [Q0]
        rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single ki]
        · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [ki, ↓reduceIte, mul_one]
        · intro j _ hjk
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne : k ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
          simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ ki) h
      rw [hcoeffQ, hab ki]
      have hsplit : d0 = b ki * ∏ j ∈ Finset.univ.erase ki, b j :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ ki)).symm
      have hb_ev : evE (b ki) ≠ 0 := fun h0 ↦ hb ki (hevE_inj (by simpa using h0))
      rw [hsplit, map_mul evE, map_mul evE]
      field_simp [hb_ev]
    · have hcoeffQ : Q0.coeff k = 0 := by
        dsimp only [Q0]
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : k ≠ j.1 := by omega
        simp only [hne, ↓reduceIte, mul_zero]
      rw [hcoeffQ, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  obtain ⟨U1, du, hdu, hU1⟩ := hclear_poly uE
  obtain ⟨V1, dv, hdv, hV1⟩ := hclear_poly vE
  let D0 : MvPolynomial t ℤ := du * dv
  have hD0_ne : D0 ≠ 0 := mul_ne_zero hdu hdv
  let U0 : Polynomial (MvPolynomial t ℤ) := Polynomial.C dv * U1
  let V0 : Polynomial (MvPolynomial t ℤ) := Polynomial.C du * V1
  have hbezout : U0 * P + V0 * P.derivative = Polynomial.C D0 := by
    apply Polynomial.map_injective evE hevE_inj
    dsimp only [U0, V0, D0]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      ← Polynomial.derivative_map, hU1, hV1, map_mul evE]
    calc Polynomial.C (evE dv) * (Polynomial.C (evE du) * uE) * P.map evE +
          Polynomial.C (evE du) * (Polynomial.C (evE dv) * vE) * (P.map evE).derivative
        = Polynomial.C (evE du * evE dv) * (uE * P.map evE + vE * (P.map evE).derivative) := by
          rw [map_mul]; ring
      _ = Polynomial.C (evE du * evE dv) := by rw [huvE, mul_one]
  have hs_expr : ∀ x : s, ∃ (Qx : Polynomial (MvPolynomial t ℤ)) (dx : MvPolynomial t ℤ),
      dx ≠ 0 ∧ ev0 dx * x.1 = Polynomial.eval₂ ev0 α.1 Qx := by
    intro x
    have hxF : x.1 ∈ F := IntermediateField.subset_adjoin E (s : Set K) x.2
    let xF : F := ⟨x.1, hxF⟩
    have hx_adj : xF ∈ Algebra.adjoin E ({α} : Set F) := by
      have hmem : xF ∈ (IntermediateField.adjoin E ({α} : Set F)).toSubalgebra := by
        change xF ∈ IntermediateField.adjoin E ({α} : Set F)
        rw [hα_gen]; trivial
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsIntegral.isIntegral α).isAlgebraic] at hmem
    obtain ⟨qx, hqx⟩ := Algebra.adjoin_singleton_eq_range_aeval E α ▸ hx_adj
    have hqx' : Polynomial.aeval α qx = xF := hqx
    obtain ⟨Qx, dx, hdx, hQx⟩ := hclear_poly qx
    refine ⟨Qx, dx, hdx, ?_⟩
    have hevalF : Polynomial.aeval α (Qx.map evE) = algebraMap E F (evE dx) * xF := by
      rw [hQx, map_mul, Polynomial.aeval_C, hqx']
    have hval := congrArg Subtype.val hevalF
    have hlhs : (Polynomial.aeval α (Qx.map evE)).1 = Polynomial.eval₂ ev0 α.1 Qx := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hval2 : ∀ q : Polynomial (MvPolynomial t ℤ),
          (Polynomial.eval₂ ((algebraMap E F).comp evE) α q).1 =
            Polynomial.eval₂ ev0 α.1 q := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add p1 p2 hp1 hp2 =>
          simp only [Polynomial.eval₂_add, IntermediateField.coe_add, hp1, hp2]
        | monomial k c =>
          simp [Polynomial.eval₂_monomial, evE]
      exact hval2 Qx
    rw [hlhs] at hval
    simpa [evE, xF] using hval.symm
  choose Qx dx hdx_ne hdx_eq using hs_expr
  let H : MvPolynomial t ℤ := D0 * ∏ x : s, dx x
  have hH_ne : H ≠ 0 :=
    mul_ne_zero hD0_ne (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hdx_ne x)
  let φ : Polynomial (MvPolynomial t ℤ) →+* K := Polynomial.eval₂RingHom ev0 α.1
  have hφC (c : MvPolynomial t ℤ) : φ (Polynomial.C c) = ev0 c := Polynomial.eval₂_C ev0 α.1
  have hφ_val : ∀ q : Polynomial (MvPolynomial t ℤ),
      (Polynomial.aeval α (q.map evE)).1 = φ q := fun q ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    induction q using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 =>
      simp only [Polynomial.eval₂_add, IntermediateField.coe_add, map_add, hp1, hp2]
    | monomial k c =>
      simp [Polynomial.eval₂_monomial, φ, evE]
  have hker_dvd : ∀ G : Polynomial (MvPolynomial t ℤ), φ G = 0 → P ∣ G := by
    intro G hG
    let rG := G %ₘ P
    let qG := G /ₘ P
    have hdiv : rG + P * qG = G := Polynomial.modByMonic_add_div G P
    have hφP : φ P = 0 := by
      have hval := congrArg Subtype.val hP_aeval
      rwa [hφ_val P] at hval
    have hφr : φ rG = 0 := by
      have h := congrArg φ hdiv
      rw [map_add φ, map_mul φ, hφP, zero_mul, add_zero, hG] at h
      exact h
    have hr_zero : rG = 0 := by
      have haeval_r : Polynomial.aeval α (rG.map evE) = 0 := by
        apply Subtype.ext
        rw [hφ_val rG, hφr]
        rfl
      have hdvd_r : P.map evE ∣ rG.map evE := by
        rw [hP_minpoly]
        exact minpoly.dvd E α haeval_r
      have hdeg_r : (rG.map evE).degree < (P.map evE).degree := by
        have hlt : rG.degree < P.degree := Polynomial.degree_modByMonic_lt G hP_monic
        refine (Polynomial.degree_map_le (f := evE) (p := rG)).trans_lt ?_
        rwa [hP_monic.degree_map]
      have hmap0 : rG.map evE = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_r hdeg_r
      exact Polynomial.map_injective evE hevE_inj (by simpa using hmap0)
    exact ⟨qG, by rw [← hdiv, hr_zero, zero_add]⟩
  let S0 : Subring K :=
    { carrier := { y : K | ∃ (G : Polynomial (MvPolynomial t ℤ)) (k : ℕ),
        ev0 H ^ k * y = φ G }
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro y1 y2 ⟨G1, k1, h1⟩ ⟨G2, k2, h2⟩
        refine ⟨Polynomial.C (H ^ k2) * G1 + Polynomial.C (H ^ k1) * G2, k1 + k2, ?_⟩
        rw [map_add φ, map_mul φ, map_mul φ, hφC, hφC, map_pow ev0, map_pow ev0, ← h1, ← h2,
          pow_add]
        ring
      neg_mem' := by
        rintro y ⟨G, k, h⟩
        refine ⟨-G, k, ?_⟩
        rw [map_neg φ, ← h]; ring
      mul_mem' := by
        rintro y1 y2 ⟨G1, k1, h1⟩ ⟨G2, k2, h2⟩
        refine ⟨G1 * G2, k1 + k2, ?_⟩
        rw [map_mul φ, ← h1, ← h2, pow_add]; ring }
  have hleS0 : Subring.closure (s : Set K) ≤ S0 := by
    let _ : DecidableEq s := Classical.decEq s
    rw [Subring.closure_le]
    intro x hx
    let xs : s := ⟨x, hx⟩
    let rest : MvPolynomial t ℤ := D0 * ∏ y ∈ Finset.univ.erase xs, dx y
    have hHsplit : H = rest * dx xs := by
      dsimp only [H, rest]
      rw [← Finset.prod_erase_mul Finset.univ dx (Finset.mem_univ xs)]
      ring
    refine ⟨Polynomial.C rest * Qx xs, 1, ?_⟩
    rw [pow_one, map_mul φ, hφC, hHsplit, map_mul ev0 rest, mul_assoc, hdx_eq xs]
    rfl
  exact ringHom_zmod_sq_of_presentation ev0 α.1 P U0 V0 D0 H hP_monic
    (hP_natDeg.symm ▸ hμ0_deg) hbezout (dvd_mul_right D0 _) hH_ne hker_dvd
    (Subring.closure (s : Set K)) (fun y hy ↦ hleS0 hy) n

end RingSpecialization

/-! ### Section 2: Generic freeness and flat base change of sheaf cohomology -/

section GenericFreeness

private theorem exists_ne_zero_free_baseChange_one {R : Type u} [CommRing R] [IsDomain R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (g : R) (d : ℕ), g ≠ 0 ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S],
        IsUnit (algebraMap R S g) → Nonempty (S ⊗[R] M ≃ₗ[S] (Fin d → S)) := by
  let K := FractionRing R
  obtain ⟨gen, hgen⟩ := Module.Finite.fg_top (R := R) (M := M)
  let v : gen → K ⊗[R] M := fun y ↦ (1 : K) ⊗ₜ[R] y.1
  have hv_span : Submodule.span K (Set.range v) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      have hm : m ∈ Submodule.span R (gen : Set M) := by rw [hgen]; trivial
      have hspan : (1 : K) ⊗ₜ[R] m ∈ Submodule.span K (Set.range v) := by
        refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
          (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy)
          (fun r x _ hx ↦ by
            rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K r _]
            exact Submodule.smul_mem _ _ hx) hm
      have ha : a ⊗ₜ[R] m = a • ((1 : K) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha]
      exact Submodule.smul_mem _ a hspan
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent K (Set.range v)
  have hI_fin : I.Finite := (Set.finite_range v).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  let d : ℕ := Fintype.card I
  let eI : Fin d ≃ I := (Fintype.equivFin I).symm
  have hchoose : ∀ j : Fin d, ∃ y : gen, v y = (eI j).1 := fun j ↦ hI_sub (eI j).2
  choose bgen hbgen using hchoose
  let b : Fin d → M := fun j ↦ (bgen j).1
  have hb_li : LinearIndependent K (fun j : Fin d ↦ (1 : K) ⊗ₜ[R] b j) := by
    have hcomp : (fun j : Fin d ↦ (1 : K) ⊗ₜ[R] b j) = (fun i : I ↦ i.1) ∘ eI := by
      ext j; exact hbgen j
    rw [hcomp]
    exact hI_li.comp eI eI.injective
  have hb_span : Submodule.span K (Set.range (fun j : Fin d ↦ (1 : K) ⊗ₜ[R] b j)) = ⊤ := by
    have hrange : Set.range (fun j : Fin d ↦ (1 : K) ⊗ₜ[R] b j) = I := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        change v (bgen j) ∈ I
        rw [hbgen j]
        exact (eI j).2
      · intro hz
        refine ⟨eI.symm ⟨z, hz⟩, ?_⟩
        change v (bgen _) = z
        rw [hbgen, Equiv.apply_symm_apply]
    rw [hrange, hI_span, hv_span]
  let φ : (Fin d → R) →ₗ[R] M := Fintype.linearCombination R b
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ∑ j : Fin d, (algebraMap R K (c j)) • ((1 : K) ⊗ₜ[R] b j) = 0 := by
      have h1 : (1 : K) ⊗ₜ[R] (∑ j : Fin d, c j • b j) = 0 := by
        have h2 := congrArg (TensorProduct.mk R K M 1) hc
        simpa only [TensorProduct.mk_apply, map_zero, φ, Fintype.linearCombination_apply] using h2
      rw [TensorProduct.tmul_sum] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K (c j) _]
    have hlin := Fintype.linearIndependent_iff.mp hb_li (fun j ↦ algebraMap R K (c j)) h0
    ext j
    exact IsFractionRing.injective R K (by simpa using hlin j)
  have hrel : ∀ y : gen, ∃ r : R, r ≠ 0 ∧ r • y.1 ∈ LinearMap.range φ := by
    intro y
    let bas : Module.Basis (Fin d) K (K ⊗[R] M) := Module.Basis.mk hb_li (le_of_eq hb_span.symm)
    let cK : Fin d → K := fun j ↦ bas.repr ((1 : K) ⊗ₜ[R] y.1) j
    have hrepr : ∑ j : Fin d, cK j • ((1 : K) ⊗ₜ[R] b j) = (1 : K) ⊗ₜ[R] y.1 := by
      have h := bas.sum_repr ((1 : K) ⊗ₜ[R] y.1)
      simpa [bas, cK] using h
    have hfrac : ∀ j : Fin d, ∃ a s : R, s ≠ 0 ∧ cK j = algebraMap R K a / algebraMap R K s :=
      fun j ↦ by
        obtain ⟨a, s, hs, hEq⟩ := IsFractionRing.div_surjective (A := R) (cK j)
        exact ⟨a, s, nonZeroDivisors.ne_zero hs, hEq.symm⟩
    choose num den hden hfrac_eq using hfrac
    let r0 : R := ∏ j : Fin d, den j
    have hr0_ne : r0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
    let coeff : Fin d → R := fun j ↦ (∏ i ∈ Finset.univ.erase j, den i) * num j
    have hcoeff_eq (j : Fin d) : algebraMap R K (coeff j) = algebraMap R K r0 * cK j := by
      have hsplit : r0 = den j * ∏ i ∈ Finset.univ.erase j, den i :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
      have hdenK : algebraMap R K (den j) ≠ 0 := fun h0 ↦
        hden j (IsFractionRing.injective R K (by simpa using h0))
      dsimp only [coeff]
      rw [hsplit, hfrac_eq j, map_mul, map_mul]
      field_simp [hdenK]
    have htmul0 : (1 : K) ⊗ₜ[R] (r0 • y.1 - φ coeff) = 0 := by
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul,
        ← IsScalarTower.algebraMap_smul K r0 _, ← hrepr, Finset.smul_sum]
      have hφ_tmul : (1 : K) ⊗ₜ[R] φ coeff =
          ∑ j : Fin d, (algebraMap R K r0 * cK j) • ((1 : K) ⊗ₜ[R] b j) := by
        dsimp only [φ]
        rw [Fintype.linearCombination_apply, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K (coeff j) _, hcoeff_eq j]
      rw [hφ_tmul]
      simp_rw [smul_smul]
      exact sub_self _
    have hloc := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)
      (TensorProduct.mk R K M 1)).mp htmul0
    obtain ⟨t, ht⟩ := hloc
    have ht_ne : (t : R) ≠ 0 := nonZeroDivisors.ne_zero t.2
    refine ⟨(t : R) * r0, mul_ne_zero ht_ne hr0_ne, ?_⟩
    have hsub0 : (t : R) • (r0 • y.1) - (t : R) • φ coeff = 0 := by
      change (t : R) • (r0 • y.1 - φ coeff) = 0 at ht
      rwa [smul_sub] at ht
    refine ⟨(t : R) • coeff, ?_⟩
    rw [map_smul, mul_smul]
    exact (sub_eq_zero.mp hsub0).symm
  choose ry hry_ne hry_mem using hrel
  let g : R := ∏ y : gen, ry y
  have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦ hry_ne y
  refine ⟨g, d, hg_ne, ?_⟩
  intro S _ _ _ hg_unit
  let φS : S ⊗[R] (Fin d → R) →ₗ[S] S ⊗[R] M := φ.baseChange S
  have hφS_inj : Function.Injective φS :=
    Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
  have hφS_surj : Function.Surjective φS := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul s m =>
      have hm : m ∈ Submodule.span R (gen : Set M) := by rw [hgen]; trivial
      have h1m : (1 : S) ⊗ₜ[R] m ∈ LinearMap.range φS := by
        refine Submodule.span_induction (fun y hy ↦ ?_)
          (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy)
          (fun r x _ hx ↦ by
            rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r _]
            exact Submodule.smul_mem _ (algebraMap R S r) hx) hm
        let yg : gen := ⟨y, hy⟩
        obtain ⟨c, hc⟩ := hry_mem yg
        have hdvd : ry yg ∣ g := Finset.dvd_prod_of_mem ry (Finset.mem_univ yg)
        have hu : IsUnit (algebraMap R S (ry yg)) :=
          isUnit_of_dvd_unit (map_dvd (algebraMap R S) hdvd) hg_unit
        refine ⟨((hu.unit⁻¹ : Sˣ) : S) ⊗ₜ[R] c, ?_⟩
        have hmul : (algebraMap R S (ry yg)) * ((hu.unit⁻¹ : Sˣ) : S) = 1 :=
          (congrArg (· * ((hu.unit⁻¹ : Sˣ) : S)) hu.unit_spec.symm).trans (Units.mul_inv hu.unit)
        rw [LinearMap.baseChange_tmul, hc, TensorProduct.tmul_smul,
          ← IsScalarTower.algebraMap_smul S (ry yg) _, TensorProduct.smul_tmul', smul_eq_mul,
          hmul]
      have hsm : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm]
      exact Submodule.smul_mem _ s h1m
  let e1 : S ⊗[R] (Fin d → R) ≃ₗ[S] S ⊗[R] M := LinearEquiv.ofBijective φS ⟨hφS_inj, hφS_surj⟩
  let e2 : S ⊗[R] (Fin d → R) ≃ₗ[S] (Fin d → S) :=
    (TensorProduct.piRight R S S (fun _ : Fin d ↦ R)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid R S S)
  exact ⟨e1.symm.trans e2⟩

/-- **Simultaneous generic freeness**: for finitely many finitely generated modules `M i` over an
integral domain `R`, there exist a nonzero element `g : R` and ranks `d i` such that every flat
`R`-algebra `S` in which `g` becomes a unit trivializes all `S ⊗[R] M i`. -/
theorem exists_ne_zero_free_baseChange {R : Type u} [CommRing R] [IsDomain R] {N : ℕ}
    (M : Fin N → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] :
    ∃ (g : R) (d : Fin N → ℕ), g ≠ 0 ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S],
        IsUnit (algebraMap R S g) → ∀ i : Fin N, Nonempty (S ⊗[R] M i ≃ₗ[S] (Fin (d i) → S)) := by
  have hone : ∀ i : Fin N, ∃ (gi : R) (di : ℕ), gi ≠ 0 ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S],
        IsUnit (algebraMap R S gi) → Nonempty (S ⊗[R] M i ≃ₗ[S] (Fin di → S)) :=
    fun i ↦ exists_ne_zero_free_baseChange_one (M i)
  choose g d hg hfree using hone
  refine ⟨∏ i : Fin N, g i, d, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg i, ?_⟩
  intro S _ _ _ hunit i
  have hui : IsUnit (algebraMap R S (g i)) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R S) (Finset.dvd_prod_of_mem g (Finset.mem_univ i)))
      hunit
  exact hfree i S hui

private theorem nonempty_cohom_baseChange_equiv_of_flat_aux
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {N : ℕ} (C : BoundedComplex R N) (q : ℕ) :
    Nonempty ((C.baseChange S).cohom q ≃ₗ[S] S ⊗[R] C.cohom q) := by
  let kerInc : LinearMap.ker (C.d q) →ₗ[R] C.obj q := (LinearMap.ker (C.d q)).subtype
  have hex_ker : Function.Exact kerInc (C.d q) := LinearMap.exact_subtype_ker_map (C.d q)
  have hex_ker_S : Function.Exact (LinearMap.lTensor S kerInc) (LinearMap.lTensor S (C.d q)) :=
    Module.Flat.lTensor_exact S hex_ker
  have hinj_ker_S : Function.Injective (LinearMap.lTensor S kerInc) :=
    Module.Flat.lTensor_preserves_injective_linearMap kerInc Subtype.val_injective
  let kerIncS : S ⊗[R] LinearMap.ker (C.d q) →ₗ[S] (C.baseChange S).obj q := kerInc.baseChange S
  have hker_eq : LinearMap.range kerIncS = LinearMap.ker ((C.baseChange S).d q) := by
    ext x
    change x ∈ LinearMap.range kerIncS ↔ ((C.baseChange S).d q) x = 0
    exact (hex_ker_S x).symm
  let eKer : S ⊗[R] LinearMap.ker (C.d q) ≃ₗ[S] LinearMap.ker ((C.baseChange S).d q) :=
    LinearEquiv.ofBijective
      (kerIncS.codRestrict (LinearMap.ker ((C.baseChange S).d q))
        (fun z ↦ hker_eq ▸ LinearMap.mem_range_self _ z))
      ⟨fun z1 z2 h ↦ hinj_ker_S (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by
          rw [← hker_eq] at hy
          obtain ⟨z, hz⟩ := hy
          exact ⟨z, Subtype.ext hz⟩⟩
  cases q with
  | zero =>
    let eBot : LinearMap.ker (C.d 0) ≃ₗ[R] C.cohom 0 :=
      (Submodule.quotEquivOfEqBot (C.bdry 0) rfl).symm
    let eBotS : LinearMap.ker ((C.baseChange S).d 0) ≃ₗ[S] (C.baseChange S).cohom 0 :=
      (Submodule.quotEquivOfEqBot ((C.baseChange S).bdry 0) rfl).symm
    exact ⟨eBotS.symm.trans (eKer.symm.trans (eBot.baseChange R S _ _))⟩
  | succ k =>
    let dToKer : C.obj k →ₗ[R] LinearMap.ker (C.d (k + 1)) :=
      (C.d k).codRestrict (LinearMap.ker (C.d (k + 1))) (fun x ↦ C.d_comp_d k x)
    let mkQ : LinearMap.ker (C.d (k + 1)) →ₗ[R] C.cohom (k + 1) := (C.bdry (k + 1)).mkQ
    have hex_q : Function.Exact dToKer mkQ := by
      intro x
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Iff.rfl
    have hex_q_S : Function.Exact (LinearMap.lTensor S dToKer) (LinearMap.lTensor S mkQ) :=
      Module.Flat.lTensor_exact S hex_q
    have hsurj_S : Function.Surjective (mkQ.baseChange S) :=
      LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _)
    let π : LinearMap.ker ((C.baseChange S).d (k + 1)) →ₗ[S] S ⊗[R] C.cohom (k + 1) :=
      (mkQ.baseChange S).comp eKer.symm.toLinearMap
    have hπ_surj : Function.Surjective π := hsurj_S.comp eKer.symm.surjective
    have hcomp : ∀ u : S ⊗[R] C.obj k,
        (eKer (dToKer.baseChange S u)).1 = ((C.baseChange S).d k) u := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul s x => rfl
      | add u1 u2 h1 h2 =>
        rw [map_add, map_add, Submodule.coe_add, h1, h2]
        exact (((C.baseChange S).d k).map_add u1 u2).symm
    have hπ_ker : LinearMap.ker π = (C.baseChange S).bdry (k + 1) := by
      ext z
      rw [LinearMap.mem_ker, BoundedComplex.mem_bdry_succ]
      have h1 : π z = 0 ↔ eKer.symm z ∈ LinearMap.range (dToKer.baseChange S) :=
        hex_q_S (eKer.symm z)
      rw [h1]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have hew := congrArg (fun u ↦ (eKer u).1) hw
        rw [LinearEquiv.apply_symm_apply, hcomp w] at hew
        exact hew
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        apply eKer.injective
        rw [LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        rw [hcomp w]
        exact hw
    let eQ : (C.baseChange S).cohom (k + 1) ≃ₗ[S] S ⊗[R] C.cohom (k + 1) :=
      (Submodule.quotEquivOfEq ((C.baseChange S).bdry (k + 1)) (LinearMap.ker π)
        hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
    exact ⟨eQ⟩

/-- **Flat base change for bounded complexes**: for any flat `R`-algebra `S`, cohomology commutes
with `BoundedComplex.baseChange S`. -/
theorem BoundedComplex.nonempty_cohom_baseChange_equiv_of_flat
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {N : ℕ} (C : BoundedComplex R N) (q : ℕ) :
    Nonempty ((C.baseChange S).cohom q ≃ₗ[S] S ⊗[R] C.cohom q) :=
  nonempty_cohom_baseChange_equiv_of_flat_aux C q

/-- **Flat base change of sheaf cohomology**: along any cartesian base-change square
`Y = X ×_R Spec S` with `S` flat over `R`, the cohomology of `g^* M` is canonically `S`-linearly
equivalent to `S ⊗[R] H^q(X, M)` whenever `X` admits a finite affine open cover with affine
nonempty finite intersections. -/
theorem cohomology_flat_baseChange_equiv
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (q : ℕ) :
    Nonempty (Cohomology ((Scheme.Modules.pullback g).obj M) q ≃ₗ[S] S ⊗[R] Cohomology M q) := by
  let U' : Fin N → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  have hU' : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U') := fun s hs ↦ by
    have heq : s.inf U' = g ⁻¹ᵁ (s.inf U) := by ext y; simp [U']
    rw [heq]
    have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
    exact (hU s hs).preimage g
  have hcover' : ⨆ i, U' i = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : g.base y ∈ ⨆ i, U i := hcover.symm ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  obtain ⟨e1⟩ := orderedCech_cohom_equiv_cohomology S U' hU' hcover' q
    ((Scheme.Modules.pullback g).obj M)
  obtain ⟨e2⟩ := orderedCech_baseChange_equiv H U M hU q
  obtain ⟨e3⟩ := BoundedComplex.nonempty_cohom_baseChange_equiv_of_flat (S := S)
    (orderedCech R U M) q
  obtain ⟨e4⟩ := orderedCech_cohom_equiv_cohomology R U hU hcover q M
  exact ⟨((e1.symm.trans e2.symm).trans e3).trans (e4.baseChange R S _ _)⟩

end GenericFreeness

end AlgebraicGeometry

end
