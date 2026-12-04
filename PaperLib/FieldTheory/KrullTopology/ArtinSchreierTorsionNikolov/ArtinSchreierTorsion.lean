module

public import PaperLib.FieldTheory.KrullTopology.InfiniteGalois.KrullSubgroupCorrespondence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.FieldTheory.RealClosure.QuadraticExtension
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Order

import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Data.Finset.NoncommProd
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.Topology.Algebra.Group.Profinite.Index.Tower
import TauCeti.Topology.Algebra.Group.Profinite.Lagrange
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Artin–Schreier Torsion, Real-Closed Fixed Fields, Krull Correspondence, and Steinitz Degrees

Five interconnected pillars of infinite Galois theory and the Artin–Schreier classification of
finite-codimension subfields of separably closed fields, proved under standard Lean axioms:

1. **Artin–Schreier theorem for finite separable closures**: for any finite-dimensional separable
   closure `S/K` with `1 < [S : K]`, proves `CharZero K`, `IsRealClosed K`, `[S : K] = 2`,
   `IsAlgClosed S`, `S ≃ₐ[K] QuadraticAlgebra K (-1) 0`, `Gal(S/K) ≃* Multiplicative (ZMod 2)`
   (`artinSchreier_finiteSepClosure_indexTwo`, `artinSchreier_separableClosure_indexTwo`,
   `artinSchreier_sepClosure_tfae`), plus positive-characteristic rigidity
   (`finrank_eq_one_of_isSepClosure_of_charP`, `isSepClosed_of_finiteDimensional_of_charP`).
2. **Absolute Galois torsion and finite subgroups**: every finite subgroup of `Gal(S/K)` has order
   `1` or `2` (`absGalois_finiteSubgroup_card_eq_one_or_two`), nontrivial finite subgroups and
   torsion elements are involutions fixing real closed subfields
   (`absGalois_nontrivial_finiteSubgroup_isRealClosed`, `absGalois_torsion_order_two_involution`),
   positive-characteristic Galois groups are torsion-free (`absGalois_torsionFree_of_charP`),
   and every semireal field admits such an involution (`exists_involution_of_isSemireal`).
3. **Krull–Stone–profinite Galois bijection**: `krullTopology_profiniteStone_galoisBijection` and
   `fixingSubgroupContinuousMulEquiv`.
4. **Steinitz degrees, tower multiplicativity, and Sylow pro-`p` theory**: `steinitzDegree`,
   `steinitzSupernaturalDegree_towerMult`, `galois_exists_sylowProP`, `galois_sylowProP_conjugate`,
   `galois_sylowProP_fixedField_steinitzDegree`, `abelianGaloisSylowProdEquiv`, and
   `abelianGalois_sylowProd_equiv`.
5. **Non-vacuity and sharpness witnesses**: concrete realizations for `ℝ ↪ ℂ`, `ℚ`, and `ZMod p`.
-/

public section

namespace FieldTheory.StengleRamificationKrull

universe u v w

open Polynomial IntermediateField
open scoped Pointwise Topology

/-! ### 1. Artin–Schreier Finite-Codimension Theorem for Separably Closed Fields -/

section ArtinSchreierSepClosed

private lemma not_isSquare_neg_one_of_semireal {R : Type*} [Field R] [IsSemireal R] :
    ¬ IsSquare (-1 : R) := fun ⟨x, hx⟩ ↦
  (isSemireal_iff_not_isSumSq_neg_one.mp inferInstance) (hx ▸ IsSumSq.mul_self x)

private lemma isSumSq_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {x : R}
    (hx : IsSumSq x) : IsSumSq (f x) := by
  induction hx with
  | zero => simp
  | sq_add a _ ih => simpa [map_add, map_mul] using IsSumSq.sq_add (f a) ih

private lemma charZero_of_algebraMap_to_charZero {E F : Type*} [Field E] [Field F] [Algebra E F]
    [CharZero F] : CharZero E :=
  ⟨fun m n h ↦ Nat.cast_injective (R := F) (by simpa using congrArg (algebraMap E F) h)⟩

private lemma mulEquiv_multiplicative_zmod_two {G : Type*} [Group G] (hcard : Nat.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic G := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf σ = 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hσ, hcard]
  have hσ2 : σ * σ = 1 := by simpa [hord, pow_two] using pow_orderOf_eq_one σ
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
  have hcases : ∀ g : G, g = 1 ∨ g = σ := fun g ↦ by
    obtain ⟨k, rfl⟩ := (orderOf_pos_iff.mp (by omega)).mem_powers_iff_mem_zpowers.mpr (hσ g)
    have hmod := pow_eq_pow_mod k (hord ▸ pow_orderOf_eq_one σ)
    have hlt : k % 2 < 2 := Nat.mod_lt k two_pos
    interval_cases h : k % 2 <;> [left; right] <;> simpa [h] using hmod
  refine ⟨{
    toFun := fun g ↦ if g = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
    invFun := fun c ↦ if c = 1 then 1 else σ
    left_inv := fun g ↦ by rcases hcases g with rfl | rfl <;> simp [hσ_ne]
    right_inv := fun c ↦ by
      have hc : c = 1 ∨ c = Multiplicative.ofAdd (1 : ZMod 2) := by
        generalize ha : Multiplicative.toAdd c = a
        fin_cases a
        · exact Or.inl (by
            have ha0 : Multiplicative.toAdd c = 0 := ha
            rw [← ofAdd_zero, ← ha0, ofAdd_toAdd])
        · exact Or.inr (by
            have ha1 : Multiplicative.toAdd c = 1 := ha
            rw [← ha1, ofAdd_toAdd])
      rcases hc with rfl | rfl <;> simp [hσ_ne]
    map_mul' := fun g h ↦ by
      rcases hcases g with rfl | rfl <;> rcases hcases h with rfl | rfl <;>
        simp [hσ_ne, hσ2, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl] }⟩

private lemma mem_range_algebraMap_of_eq_of_generator {F S : Type*} [Field F] [Field S]
    [Algebra F S] [FiniteDimensional F S] [IsGalois F S] {σ : S ≃ₐ[F] S}
    (hσ : ∀ τ : S ≃ₐ[F] S, τ ∈ Subgroup.zpowers σ) {x : S} (hx : σ x = x) :
    x ∈ (algebraMap F S).range := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpow (k : ℕ) : (σ ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (S ≃ₐ[F] S)) := fun ⟨τ, _⟩ ↦ by
    obtain ⟨k, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 (hσ τ); exact hpow k
  rwa [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem

private lemma trace_eq_sum_range_zpowers {F S : Type*} [Field F] [Field S] [Algebra F S]
    [FiniteDimensional F S] [IsGalois F S] {σ : S ≃ₐ[F] S}
    (hσ : ∀ τ : S ≃ₐ[F] S, τ ∈ Subgroup.zpowers σ) (y : S) :
    algebraMap F S (Algebra.trace F S y) = ∑ k ∈ Finset.range (Module.finrank F S), (σ ^ k) y := by
  classical
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hord : orderOf σ = Module.finrank F S := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  rw [trace_eq_sum_automorphisms, ← hord, Finset.sum_range]
  exact (Fintype.sum_equiv ((finEquivZPowers hfin).trans (Equiv.subtypeUnivEquiv hσ)) _ _
    fun j ↦ by simp [finEquivZPowers_apply]).symm

private lemma norm_eq_prod_range_zpowers {F S : Type*} [Field F] [Field S] [Algebra F S]
    [FiniteDimensional F S] [IsGalois F S] {σ : S ≃ₐ[F] S}
    (hσ : ∀ τ : S ≃ₐ[F] S, τ ∈ Subgroup.zpowers σ) (y : S) :
    algebraMap F S (Algebra.norm F y) = ∏ k ∈ Finset.range (Module.finrank F S), (σ ^ k) y := by
  classical
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hord : orderOf σ = Module.finrank F S := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  rw [Algebra.norm_eq_prod_automorphisms, ← hord, Finset.prod_range]
  exact (Fintype.prod_equiv ((finEquivZPowers hfin).trans (Equiv.subtypeUnivEquiv hσ)) _ _
    fun j ↦ by simp [finEquivZPowers_apply]).symm

/-- No separably closed field has a Galois subfield of prime codimension `p` in char `p`. -/
private lemma false_of_isSepClosed_finrank_prime_charP {F S : Type*} [Field F] [Field S]
    [Algebra F S] [IsSepClosed S] [FiniteDimensional F S] [IsGalois F S] {p : ℕ}
    (hp : p.Prime) (hdim : Module.finrank F S = p) [CharP F p] : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap F S).injective p
  have : IsCyclic (S ≃ₐ[F] S) := isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, hdim])
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := S ≃ₐ[F] S)
  obtain ⟨y, hy⟩ := Algebra.trace_surjective F S 1
  have hsum_y : ∑ k ∈ Finset.range p, (σ ^ k) y = 1 := by
    rw [← hdim, ← trace_eq_sum_range_zpowers hσ y, hy, map_one]
  let f : ℕ → S := fun j ↦ (j : S) * (σ ^ j) y
  let T : S := ∑ k ∈ Finset.range p, f k
  have hT : T = σ T + 1 := by
    have h1 : ∑ j ∈ Finset.range (p + 1), f j = T := by
      rw [Finset.sum_range_succ]; simp [f, T, CharP.cast_eq_zero]
    have h2 : ∑ j ∈ Finset.range (p + 1), f j = σ T + 1 := by
      rw [Finset.sum_range_succ']
      have hmap : ∑ k ∈ Finset.range p, f (k + 1) = σ T + σ (∑ k ∈ Finset.range p, (σ ^ k) y) := by
        simp only [f, T, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib,
          map_sum, map_mul, map_natCast, pow_succ']; rfl
      rw [hmap, hsum_y, map_one]; simp [f]
    exact h1.symm.trans h2
  let x : S := -T
  have hσx : σ x = x + 1 := by simp only [x, map_neg]; linear_combination hT
  have hfix : σ (x ^ p - x) = x ^ p - x := by
    rw [map_sub, map_pow, hσx, add_pow_char, one_pow]; ring
  obtain ⟨a₀, ha₀⟩ := mem_range_algebraMap_of_eq_of_generator hσ hfix
  obtain ⟨u, hu⟩ := Algebra.trace_surjective F S a₀
  obtain ⟨z, hz_eq⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (k := S) (n := p) 1 (-1) (-u) (CharP.cast_eq_zero S p) hp.two_le (neg_ne_zero.mpr one_ne_zero)
  have hz : z ^ p - z = u := by linear_combination hz_eq
  let w : S := algebraMap F S (Algebra.trace F S z)
  have hw : w ^ p - w = x ^ p - x := by
    simp only [w, trace_eq_sum_range_zpowers hσ z, hdim, sum_pow_char]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ by rw [← map_pow, ← map_sub, hz],
      ← hdim, ← trace_eq_sum_range_zpowers hσ u, hu, ha₀, hdim]
  have hbot : x - w ∈ (⊥ : Subfield S) :=
    (Subfield.mem_bot_iff_pow_eq_self S p).mpr (by rw [sub_pow_char]; linear_combination -hw)
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
  obtain ⟨c, hc⟩ := hbot
  have hσ_diff : σ (x - w) = x - w := by
    rw [← hc, ZMod.castHom_apply, ZMod.cast_eq_val, map_natCast]
  have hσ_diff' : σ (x - w) = (x - w) + 1 := by simp only [w, map_sub, hσx, AlgEquiv.commutes]; ring
  exact one_ne_zero (by linear_combination hσ_diff - hσ_diff' : (1 : S) = 0)

/-- No separably closed field has a Galois subfield of odd prime codimension `p` when `p ≠ 0`. -/
private lemma false_of_isSepClosed_finrank_odd_prime_charNe {F S : Type*} [Field F] [Field S]
    [Algebra F S] [IsSepClosed S] [FiniteDimensional F S] [IsGalois F S] {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hdim : Module.finrank F S = p) (hpF : (p : F) ≠ 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpS : (p : S) ≠ 0 := fun h0 ↦
    hpF ((algebraMap F S).injective (by rw [map_natCast, map_zero]; exact h0))
  have : NeZero (p : S) := ⟨hpS⟩
  have : IsCyclic (S ≃ₐ[F] S) := isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, hdim])
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := S ≃ₐ[F] S)
  let qF : F[X] := ∑ i ∈ Finset.range p, X ^ i
  have hqF_mul : (X - 1) * qF = X ^ p - 1 := by rw [mul_comm]; exact geom_sum_mul X p
  have hqF_ne : qF ≠ 0 := fun h0 ↦
    (by rw [← C_1]; exact monic_X_pow_sub_C 1 hp.ne_zero : (X ^ p - 1 : F[X]).Monic).ne_zero
      (by rw [← hqF_mul, h0, mul_zero])
  have hqF_natDeg : qF.natDegree = p - 1 := by
    have hdeg := congrArg Polynomial.natDegree hqF_mul
    rw [natDegree_mul (by rw [← C_1]; exact X_sub_C_ne_zero 1) hqF_ne,
      show (X - 1 : F[X]).natDegree = 1 by compute_degree!,
      show (X ^ p - 1 : F[X]).natDegree = p by rw [← C_1, natDegree_X_pow_sub_C]] at hdeg; omega
  have hqF_deg_ne : qF.degree ≠ 0 := by
    have hp2 : 2 < p :=
      lt_of_le_of_ne hp.two_le (by rintro rfl; exact Nat.not_odd_iff.mpr (by decide) hodd)
    exact ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hqF_natDeg]; omega))
  have hqF_sep : qF.Separable :=
    (by rw [← C_1]; exact Polynomial.separable_X_pow_sub_C 1 hpF one_ne_zero :
      (X ^ p - 1 : F[X]).Separable).of_dvd ⟨X - 1, by rw [mul_comm, hqF_mul]⟩
  obtain ⟨ζ, hζ_eval⟩ := IsSepClosed.exists_aeval_eq_zero (K := S) qF hqF_deg_ne hqF_sep
  have hζp : ζ ^ p = 1 := sub_eq_zero.mp (by
    simpa [map_mul, map_sub, map_pow, map_one, aeval_X, hζ_eval] using
      (congrArg (aeval ζ) hqF_mul).symm)
  have hζ1 : ζ ≠ 1 := fun h1 ↦ hpS <| by
    subst h1; simpa [qF, Finset.sum_const, Finset.card_range] using hζ_eval
  have hζ_prim : IsPrimitiveRoot ζ p := (IsPrimitiveRoot.iff hp.pos).mpr
    ⟨hζp, fun l hl0 hlp hl1 ↦ by
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζp) with h1 | hp'
      · exact hζ1 (orderOf_eq_one_iff.mp h1)
      · exact hlp.not_ge (Nat.le_of_dvd hl0 (hp' ▸ orderOf_dvd_of_pow_eq_one hl1))⟩
  obtain ⟨ζ₀, hζ₀⟩ : ζ ∈ (algebraMap F S).range := by
    have hle := (natDegree_le_of_dvd (minpoly.dvd F ζ hζ_eval) hqF_ne).trans_eq hqF_natDeg
    have hdvd_dim : (minpoly F ζ).natDegree ∣ p := by
      rw [← hdim, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ)]
      exact ⟨Module.finrank F⟮ζ⟯ S, (Module.finrank_mul_finrank F F⟮ζ⟯ S).symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd_dim with hdeg1 | hdegp
    · exact minpoly.mem_range_of_degree_eq_one F ζ
        ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hdeg1)
    · have := hp.pos; omega
  have hζ₀_pow : ζ₀ ^ p = 1 := (algebraMap F S).injective (by rw [map_pow, hζ₀, hζp, map_one])
  have hnorm_ζ : Algebra.norm F ζ = 1 := by rw [← hζ₀, Algebra.norm_algebraMap, hdim, hζ₀_pow]
  obtain ⟨xu, hxu⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hσ
    (x := Units.mk0 ζ (hζ_prim.ne_zero hp.ne_zero))).mpr hnorm_ζ
  let x : S := xu; have hx0 : x ≠ 0 := xu.ne_zero
  have hσx : σ x = ζ * x := (div_eq_iff hx0).mp (by
    simpa [AlgEquiv.smul_units_def, Units.val_div_eq_div_val] using congrArg Units.val hxu)
  have hx_notMem : x ∉ (algebraMap F S).range := fun ⟨x₀, hx₀⟩ ↦ hζ1 <| mul_right_cancel₀
    (hx₀ ▸ hx0) (by simpa [← hx₀, AlgEquiv.commutes] using hσx.symm)
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq x p
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (by simpa [hp.ne_zero] using hy.symm)
  let w : S := algebraMap F S (Algebra.norm F y)
  have hw0 : w ≠ 0 := by simp [w, Algebra.norm_ne_zero_iff.mpr hy0]
  have hσ_pow (k : ℕ) : (σ ^ k) x = ζ ^ k * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hσx, ← hζ₀, map_pow, AlgEquiv.commutes]
      simp only [hζ₀, pow_succ]; ring
  have hwp : w ^ p = x ^ p := by
    obtain ⟨m, hm⟩ : Even (p - 1) := Nat.Odd.sub_odd hodd odd_one
    have hsum : ∑ k ∈ Finset.range p, k = p * m := by
      rw [Finset.sum_range_id, hm, ← two_mul, ← mul_assoc, mul_comm p 2, mul_assoc,
        Nat.mul_div_right _ two_pos]
    calc w ^ p = algebraMap F S (Algebra.norm F x) := by rw [← map_pow, ← map_pow, hy]
      _ = ∏ k ∈ Finset.range p, (ζ ^ k * x) := by
        rw [norm_eq_prod_range_zpowers hσ x, hdim]; exact Finset.prod_congr rfl fun k _ ↦ hσ_pow k
      _ = ζ ^ (∑ k ∈ Finset.range p, k) * x ^ p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Finset.prod_pow_eq_pow_sum]
      _ = x ^ p := by rw [hsum, pow_mul, hζp, one_pow, one_mul]
  obtain ⟨i, _, hi⟩ := hζ_prim.eq_pow_of_pow_eq_one
    (by rw [div_pow, ← hwp, div_self (pow_ne_zero p hw0)] : (x / w) ^ p = 1)
  exact hx_notMem ⟨ζ₀ ^ i * Algebra.norm F y, by rw [map_mul, map_pow, hζ₀, hi,
    div_mul_cancel₀ x hw0]⟩

/-- If a separably closed field `S` is a quadratic Galois extension of `F` with `(2 : F) ≠ 0`,
then `F` is semireal. -/
private lemma isSemireal_of_isSepClosed_finrank_two {F S : Type*} [Field F] [Field S]
    [Algebra F S] [IsSepClosed S] [FiniteDimensional F S] [IsGalois F S]
    (hdim : Module.finrank F S = 2) (h2F : (2 : F) ≠ 0) : IsSemireal F := by
  have h2S : (2 : S) ≠ 0 := fun h0 ↦
    h2F ((algebraMap F S).injective (by rw [map_ofNat, map_zero]; exact h0))
  have : NeZero (2 : S) := ⟨h2S⟩
  have hcard : Nat.card (S ≃ₐ[F] S) = 2 := by rw [IsGalois.card_aut_eq_finrank, hdim]
  have : IsCyclic (S ≃ₐ[F] S) := isCyclic_of_prime_card (p := 2) hcard
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := S ≃ₐ[F] S)
  have hord : orderOf σ = 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hσ, hcard]
  have hσ2 : σ ^ 2 = 1 := hord ▸ pow_orderOf_eq_one σ
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
  have hσ_inv (x : S) : σ (σ x) = x := by simpa [pow_two] using DFunLike.congr_fun hσ2 x
  have hneg1_not_sq : ¬ IsSquare (-1 : F) := by
    rintro ⟨j, hj⟩
    have hj2 : (algebraMap F S j) ^ 2 = -1 := by rw [← map_pow, sq, ← hj, map_neg, map_one]
    obtain ⟨t, ht⟩ : ∃ t : S, σ t ≠ t := by by_contra h; push Not at h; exact hσ_ne (AlgEquiv.ext h)
    let α : S := t - σ t
    have hσα : σ α = -α := by simp only [α, map_sub, hσ_inv]; ring
    obtain ⟨β, hβ⟩ := IsSepClosed.isSquare α
    have hβ2 : β ^ 2 = α := by rw [sq, ← hβ]
    have hβ0 : β ≠ 0 := by rintro rfl; exact sub_ne_zero.mpr ht.symm (by simpa [α] using hβ2.symm)
    have hsq_eq : (σ β) ^ 2 = (algebraMap F S j * β) ^ 2 := by
      rw [← map_pow, hβ2, hσα, mul_pow, hj2, hβ2]; ring
    have hβ_neg : β = -β := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h <;>
        (have h1 := congrArg σ h; rw [hσ_inv] at h1;
          simp only [map_neg, map_mul, AlgEquiv.commutes, h] at h1;
          linear_combination h1 + β * hj2)
    exact (mul_ne_zero h2S hβ0) (by linear_combination hβ_neg : (2 : S) * β = 0)
  obtain ⟨i, hi⟩ := IsSepClosed.isSquare (-1 : S)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  have hσi : σ i = -i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hi2, map_neg, map_one] : (σ i) ^ 2 = i ^ 2) with hpos | hneg
    · exfalso; obtain ⟨j, hj⟩ := mem_range_algebraMap_of_eq_of_generator hσ hpos
      exact hneg1_not_sq
        ⟨j, (algebraMap F S).injective (by rw [map_neg, map_one, map_mul, hj, ← sq, hi2])⟩
    · exact hneg
  have hsum_two_sq : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2) := fun a b ↦ by
    obtain ⟨z, hz⟩ := IsSepClosed.isSquare (algebraMap F S a + algebraMap F S b * i)
    have hz2 : z ^ 2 = algebraMap F S a + algebraMap F S b * i := by rw [sq, ← hz]
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_eq_of_generator hσ
      (by rw [map_mul, hσ_inv, mul_comm] : σ (z * σ z) = z * σ z)
    refine ⟨c, (algebraMap F S).injective ?_⟩
    have hcalc : (algebraMap F S c) ^ 2 = algebraMap F S (a ^ 2 + b ^ 2) := by
      rw [hc, mul_pow, ← map_pow, hz2, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσi]
      simp only [map_add, map_pow]; linear_combination -(algebraMap F S b) ^ 2 * hi2
    simpa [sq, map_mul] using hcalc.symm
  have hsumSq_isSquare : ∀ x : F, IsSumSq x → IsSquare x := fun x hx ↦ by
    induction hx with
    | zero => exact ⟨0, by ring⟩
    | sq_add a _ ih =>
      obtain ⟨b, hb⟩ := ih
      rw [hb, show a * a + b * b = a ^ 2 + b ^ 2 by ring]; exact hsum_two_sq a b
  rw [isSemireal_iff_not_isSumSq_neg_one]
  exact fun hneg1 ↦ hneg1_not_sq (hsumSq_isSquare (-1) hneg1)

/-- No real closed field is a degree-`2` extension of any subfield. -/
private lemma finrank_ne_two_of_isRealClosed {E F : Type*} [Field E] [Field F] [Algebra E F]
    [IsRealClosed F] : Module.finrank E F ≠ 2 := by
  intro h2
  have : CharZero E := charZero_of_algebraMap_to_charZero (E := E) (F := F)
  have : Algebra.IsQuadraticExtension E F := ⟨h2⟩
  obtain ⟨a, b, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := E) (A := F)
  let τ : F ≃ₐ[E] F := (e.trans QuadraticAlgebra.starAlgEquiv).trans e.symm
  let z : QuadraticAlgebra E a b := ⟨-b, 2⟩
  have hstar_z : star z = -z := QuadraticAlgebra.ext
    (by simp only [z, QuadraticAlgebra.re_star, QuadraticAlgebra.re_neg]; ring) (by simp [z])
  let α : F := e.symm z
  have hα0 : α ≠ 0 := by simpa [α] using fun h0 ↦ two_ne_zero (congrArg QuadraticAlgebra.im h0)
  have hτα : τ α = -α := by simp [τ, α, hstar_z]
  have ⟨u, hu⟩ : IsSquare α := by
    rcases IsRealClosed.isSquare_or_isSquare_neg α with hsq | ⟨v, hv⟩
    · exact hsq
    · exact ⟨τ v, by have h1 := congrArg τ hv; rwa [map_neg, hτα, neg_neg, map_mul] at h1⟩
  have ⟨v, hv⟩ : IsSquare (-α) := ⟨τ u, by rw [← hτα, hu, map_mul]⟩
  exact not_isSquare_neg_one_of_semireal
    ⟨v / u, by rw [div_mul_div_comm, ← hv, ← hu, neg_div_self hα0]⟩

/-- If a separably closed field `S` is a prime-degree Galois extension of `F`, then `[S : F] = 2`,
`F` is real closed of characteristic zero, and `S` is algebraically closed. -/
theorem finrank_eq_two_of_isSepClosed_prime {F S : Type*} [Field F] [Field S] [Algebra F S]
    [IsSepClosed S] [FiniteDimensional F S] [IsGalois F S] (hp : (Module.finrank F S).Prime) :
    Module.finrank F S = 2 ∧ CharZero F ∧ IsRealClosed F ∧ IsAlgClosed S := by
  have hpF : ((Module.finrank F S : ℕ) : F) ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd _ ((CharP.cast_eq_zero_iff F _ _).mp h0) with h1 | hchar
    · exact CharP.char_ne_one F (ringChar F) h1
    · have : CharP F (Module.finrank F S) := hchar ▸ ringChar.charP F
      exact false_of_isSepClosed_finrank_prime_charP hp rfl
  have h2 : Module.finrank F S = 2 := by
    rcases hp.eq_two_or_odd' with h2 | hodd
    · exact h2
    · exact (false_of_isSepClosed_finrank_odd_prime_charNe hp hodd rfl hpF).elim
  have h2F : (2 : F) ≠ 0 := by rwa [h2, Nat.cast_ofNat] at hpF
  have : IsSemireal F := isSemireal_of_isSepClosed_finrank_two h2 h2F
  have : CharZero F := inferInstance
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap F S).injective
  have : PerfectField S := PerfectField.ofCharZero
  have : IsAlgClosed S := IsSepClosed.isAlgClosed_of_perfectField S
  have : Algebra.IsQuadraticExtension F S := ⟨h2⟩
  have : IsRealClosed F :=
    TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension (R := F) (K := S)
  exact ⟨h2, ‹_›, ‹_›, ‹_›⟩

/-- **Artin–Schreier Finite-Codimension Theorem for Separable Closures (degree dichotomy).**
Any finite-dimensional separable closure `S` of a field `K` has degree `1` or `2`. -/
theorem finrank_eq_one_or_two_of_isSepClosure (K S : Type*) [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] [FiniteDimensional K S] :
    Module.finrank K S = 1 ∨ Module.finrank K S = 2 := by
  have : IsGalois K S := IsSepClosure.isGalois
  have : IsSepClosed S := IsSepClosure.sep_closed (k := K)
  have hcard_eq : Nat.card Gal(S/K) = Module.finrank K S := IsGalois.card_aut_eq_finrank K S
  have hpos : 0 < Nat.card Gal(S/K) := hcard_eq.symm ▸ Module.finrank_pos
  have : Finite Gal(S/K) := (Nat.card_pos_iff.mp hpos).2
  have h2grp : IsPGroup 2 Gal(S/K) := by
    rw [isPGroup_iff_card_dvd_pow, Nat.exists_dvd_pow_iff hpos.ne' two_ne_zero]
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors hp)
    have hH : Module.finrank (IntermediateField.fixedField (Subgroup.zpowers g)) S = p := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hg]
    rw [hH.symm.trans (finrank_eq_two_of_isSepClosed_prime
      (F := IntermediateField.fixedField (Subgroup.zpowers g)) (S := S) (hH.symm ▸ hp_prime)).1]
    exact Nat.Prime.mem_primeFactors' Nat.prime_two dvd_rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := h2grp.exists_card_dvd_pow
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
  rcases k with _ | _ | k
  · exact Or.inl (by rw [← hcard_eq, hk, pow_zero])
  · exact Or.inr (by rw [← hcard_eq, hk, pow_one])
  · exfalso
    have hdvd4 : 2 ^ 2 ∣ Nat.card Gal(S/K) := hk ▸ Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(S/K)) 2 hdvd4
    obtain ⟨N, hN, hNH⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two H
      (n := 1) (by rw [hH]; decide)
    let E := IntermediateField.fixedField H; let F := IntermediateField.fixedField N
    let _ : Algebra E F :=
      (IntermediateField.inclusion (IntermediateField.fixedField_antitone hNH)).toAlgebra
    have : IsScalarTower E F S := IsScalarTower.of_algebraMap_eq' rfl
    have hFC : Module.finrank F S = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hN, pow_one]
    have hEC : Module.finrank E S = 4 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hH]; norm_num
    have : IsRealClosed F :=
      (finrank_eq_two_of_isSepClosed_prime (F := F) (S := S) (hFC.symm ▸ Nat.prime_two)).2.2.1
    have hmul := Module.finrank_mul_finrank E F S; rw [hFC, hEC] at hmul
    exact finrank_ne_two_of_isRealClosed (E := E) (F := F) (by omega)

/-- **Artin–Schreier Finite-Codimension Theorem for Separable Closures.** If `S` is a
finite-dimensional separable closure of `K` with `1 < [S : K]`, then `K` has characteristic zero,
`K` is real closed, `[S : K] = 2`, `S` is algebraically closed, `S ≃ₐ[K] QuadraticAlgebra K (-1) 0`,
and `Gal(S/K) ≃* Multiplicative (ZMod 2)`. -/
theorem artinSchreier_finiteSepClosure_indexTwo (K S : Type*) [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] [FiniteDimensional K S] (hgt : 1 < Module.finrank K S) :
    CharZero K ∧ IsRealClosed K ∧ Module.finrank K S = 2 ∧ IsAlgClosed S ∧
      Nonempty (S ≃ₐ[K] QuadraticAlgebra K (-1) 0) ∧
      Nonempty (Gal(S/K) ≃* Multiplicative (ZMod 2)) := by
  have : IsGalois K S := IsSepClosure.isGalois
  have : IsSepClosed S := IsSepClosure.sep_closed (k := K)
  have hdim2 : Module.finrank K S = 2 :=
    (finrank_eq_one_or_two_of_isSepClosure K S).resolve_left (ne_of_gt hgt)
  obtain ⟨_, hcharK, hrc, hAlgS⟩ :=
    finrank_eq_two_of_isSepClosed_prime (F := K) (S := S) (hdim2.symm ▸ Nat.prime_two)
  have : Fact (¬ IsSquare (-1 : K)) := ⟨not_isSquare_neg_one_of_semireal⟩
  have : IsAlgClosure K S :=
    { isAlgClosed := hAlgS, isAlgebraic := Algebra.IsAlgebraic.of_finite K S }
  have hAlgQ : IsAlgClosed (QuadraticAlgebra K (-1) 0) :=
    TauCeti.RealClosure.isAlgClosed_of_isQuadraticExtension (R := K)
      (K := QuadraticAlgebra K (-1) 0)
  have : IsAlgClosure K (QuadraticAlgebra K (-1) 0) :=
    { isAlgClosed := hAlgQ, isAlgebraic := Algebra.IsAlgebraic.of_finite K _ }
  exact ⟨hcharK, hrc, hdim2, hAlgS, ⟨IsAlgClosure.equiv K S (QuadraticAlgebra K (-1) 0)⟩,
    mulEquiv_multiplicative_zmod_two (by rw [IsGalois.card_aut_eq_finrank, hdim2])⟩

/-- Specialization of `artinSchreier_finiteSepClosure_indexTwo` to `SeparableClosure K`. -/
theorem artinSchreier_separableClosure_indexTwo (K : Type*) [Field K]
    [FiniteDimensional K (SeparableClosure K)]
    (hgt : 1 < Module.finrank K (SeparableClosure K)) :
    CharZero K ∧ IsRealClosed K ∧ Module.finrank K (SeparableClosure K) = 2 ∧
      IsAlgClosed (SeparableClosure K) ∧
      Nonempty (SeparableClosure K ≃ₐ[K] QuadraticAlgebra K (-1) 0) ∧
      Nonempty (Gal(SeparableClosure K / K) ≃* Multiplicative (ZMod 2)) :=
  artinSchreier_finiteSepClosure_indexTwo K (SeparableClosure K) hgt

/-- Four-way Artin–Schreier equivalence for a finite-dimensional separable closure `S` of `K`. -/
theorem artinSchreier_sepClosure_tfae (K S : Type*) [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] [FiniteDimensional K S] :
    List.TFAE
      [1 < Module.finrank K S, Module.finrank K S = 2, ¬ IsSepClosed K, IsRealClosed K] := by
  tfae_have 1 → 2 := fun h ↦ (artinSchreier_finiteSepClosure_indexTwo K S h).2.2.1
  tfae_have 2 → 4 := fun h ↦ (artinSchreier_finiteSepClosure_indexTwo K S (by omega)).2.1
  tfae_have 4 → 3 := fun hrc hsep ↦ by
    have : IsRealClosed K := hrc; have : IsSepClosed K := hsep
    have : CharZero K := inferInstance; have : PerfectField K := PerfectField.ofCharZero
    have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
    exact not_isSquare_neg_one_of_semireal ⟨i, by rw [← sq, hi]⟩
  tfae_have 3 → 1 := fun hnotsep ↦ by
    by_contra hle
    have h1 : Module.finrank K S = 1 := by have := Module.finrank_pos (R := K) (M := S); omega
    have hsurj : Function.Surjective (algebraMap K S) := fun x ↦ by
      have htop : (⊥ : IntermediateField K S).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq
        (by change Module.finrank K (⊥ : IntermediateField K S) = Module.finrank K S
            rw [IntermediateField.finrank_bot, h1])
      exact IntermediateField.mem_bot.mp
        (htop.symm ▸ Submodule.mem_top : x ∈ (⊥ : IntermediateField K S).toSubmodule)
    let e : K ≃+* S := RingEquiv.ofBijective (algebraMap K S) ⟨(algebraMap K S).injective, hsurj⟩
    have : IsSepClosed S := IsSepClosure.sep_closed (k := K)
    refine hnotsep (IsSepClosed.of_exists_root K fun p _ hirr hsep ↦ ?_)
    have hdeg : (p.map e.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (f := e.toRingHom) e.injective]
      exact fun h0 ↦ hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
    obtain ⟨y, hy⟩ := IsSepClosed.exists_root (p.map e.toRingHom) hdeg hsep.map
    refine ⟨e.symm y, e.injective ?_⟩
    change e.toRingHom (p.eval (e.symm y)) = e.toRingHom 0
    rw [map_zero, ← Polynomial.eval_map_apply]
    change (p.map e.toRingHom).eval (e (e.symm y)) = 0
    rw [e.apply_symm_apply]; exact hy
  tfae_finish

/-- Positive-characteristic finite-codimension rigidity for separably closed fields: a
finite-dimensional separable closure of a field of positive characteristic has degree `1`. -/
theorem finrank_eq_one_of_isSepClosure_of_charP (K S : Type*) [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] [FiniteDimensional K S] {p : ℕ} [CharP K p] (hp : p ≠ 0) :
    Module.finrank K S = 1 := by
  rcases finrank_eq_one_or_two_of_isSepClosure K S with h1 | h2
  · exact h1
  · have : CharZero K := (artinSchreier_finiteSepClosure_indexTwo K S (by omega)).1
    exact absurd (CharP.eq K ‹CharP K p› (CharP.ofCharZero K)) hp

/-- Positive-characteristic finite-codimension rigidity: if `S` is a finite-dimensional separable
closure of `K` and `CharP K p` with `p ≠ 0`, then `K` is already separably closed. -/
theorem isSepClosed_of_finiteDimensional_of_charP (K S : Type*) [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] [FiniteDimensional K S] {p : ℕ} [CharP K p] (hp : p ≠ 0) :
    IsSepClosed K := by
  by_contra hnot
  have hgt : 1 < Module.finrank K S := ((artinSchreier_sepClosure_tfae K S).out 3 1).mp hnot
  have h1 := finrank_eq_one_of_isSepClosure_of_charP K S hp
  omega

end ArtinSchreierSepClosed

/-! ### 2. Torsion and Finite Subgroup Classification in Absolute Galois Groups -/

section AbsoluteGaloisTorsion

/-- Artin's finite-dimensionality lemma for fixed fields of finite subgroups of `Gal(L/K)`. -/
theorem finiteDimensional_fixedField_of_finite {K L : Type*} [Field K] [Field L] [Algebra K L]
    (H : Subgroup Gal(L/K)) [Finite H] :
    FiniteDimensional (IntermediateField.fixedField H) L ∧
      Module.finrank (IntermediateField.fixedField H) L = Nat.card H :=
  ⟨IntermediateField.finiteDimensional_fixedField H, Subgroup.finrank_fixedField_eq_card H⟩

/-- Every finite subgroup of the Galois group of a separable closure has cardinality `1` or `2`. -/
theorem absGalois_finiteSubgroup_card_eq_one_or_two {K S : Type*} [Field K] [Field S]
    [Algebra K S] [IsSepClosure K S] (H : Subgroup Gal(S/K)) [Finite H] :
    Nat.card H = 1 ∨ Nat.card H = 2 := by
  let E := IntermediateField.fixedField H
  have : FiniteDimensional E S := IntermediateField.finiteDimensional_fixedField H
  have : Algebra.IsSeparable K S := IsSepClosure.isSeparable
  have : IsSepClosure E S :=
    { sep_closed := IsSepClosure.sep_closed (k := K)
      separable := Algebra.isSeparable_tower_top_of_isSeparable K E S }
  rw [← Subgroup.finrank_fixedField_eq_card H]
  exact finrank_eq_one_or_two_of_isSepClosure E S

/-- A nontrivial finite subgroup of the Galois group of a separable closure `S/K` has order `2`,
forces `CharZero K`, `IsSemireal K`, and `IsAlgClosed S`, and fixes a real closed subfield. -/
theorem absGalois_nontrivial_finiteSubgroup_isRealClosed {K S : Type*} [Field K] [Field S]
    [Algebra K S] [IsSepClosure K S] (H : Subgroup Gal(S/K)) [Finite H] (hH : H ≠ ⊥) :
    Nat.card H = 2 ∧ CharZero K ∧ IsSemireal K ∧
      IsRealClosed (IntermediateField.fixedField H) ∧ IsAlgClosed S := by
  let E := IntermediateField.fixedField H
  have : FiniteDimensional E S := IntermediateField.finiteDimensional_fixedField H
  have : Algebra.IsSeparable K S := IsSepClosure.isSeparable
  have : IsSepClosure E S :=
    { sep_closed := IsSepClosure.sep_closed (k := K)
      separable := Algebra.isSeparable_tower_top_of_isSeparable K E S }
  have hcard_ne1 : Nat.card H ≠ 1 := fun h1 ↦ hH <| eq_bot_iff.mpr fun x hx ↦ by
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) (1 : H))
  have hcard2 : Nat.card H = 2 :=
    (absGalois_finiteSubgroup_card_eq_one_or_two H).resolve_left hcard_ne1
  have hdim2 : Module.finrank E S = 2 := by rw [Subgroup.finrank_fixedField_eq_card H, hcard2]
  have hAS := artinSchreier_finiteSepClosure_indexTwo E S (by omega)
  have hrcE : IsRealClosed E := hAS.2.1
  have hsemirealK : IsSemireal K := isSemireal_iff_not_isSumSq_neg_one.mpr fun hsum ↦
    (isSemireal_iff_not_isSumSq_neg_one.mp hrcE.toIsSemireal)
      (by simpa [map_neg, map_one] using isSumSq_map_ringHom (algebraMap K E) hsum)
  exact ⟨hcard2, charZero_of_algebraMap_to_charZero (E := K) (F := E), hsemirealK, hrcE,
    hAS.2.2.2.1⟩

/-- Every nontrivial torsion element of the Galois group of a separable closure `S/K` is an
involution of order `2` fixing a real closed subfield, forcing `CharZero K`, `IsSemireal K`,
and `IsAlgClosed S`. -/
theorem absGalois_torsion_order_two_involution {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] {σ : Gal(S/K)} (hσ : σ ≠ 1) (hfin : IsOfFinOrder σ) :
    orderOf σ = 2 ∧ σ ^ 2 = 1 ∧ CharZero K ∧ IsSemireal K ∧
      IsRealClosed (IntermediateField.fixedField (Subgroup.zpowers σ)) ∧ IsAlgClosed S := by
  have : Finite (Subgroup.zpowers σ) := hfin.finite_zpowers
  have hres := absGalois_nontrivial_finiteSubgroup_isRealClosed (Subgroup.zpowers σ)
    (fun hbot ↦ hσ (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers σ)))
  have hord : orderOf σ = 2 := by rw [← Nat.card_zpowers]; exact hres.1
  exact ⟨hord, hord ▸ pow_orderOf_eq_one σ, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- The Galois group of a separable closure of any field of positive characteristic is
torsion-free. -/
theorem absGalois_torsionFree_of_charP {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsSepClosure K S] {p : ℕ} [CharP K p] (hp : p ≠ 0) :
    ∀ σ : Gal(S/K), IsOfFinOrder σ → σ = 1 := fun σ hfin ↦ by
  by_contra hσ
  have : CharZero K := (absGalois_torsion_order_two_involution hσ hfin).2.2.1
  exact hp (CharP.eq K ‹CharP K p› (CharP.ofCharZero K))

/-- Converse Artin–Schreier existence: if `K` is semireal and `S` is a separable closure of `K`,
then `Gal(S/K)` contains an involution of order `2` whose fixed field is real closed. -/
theorem exists_involution_of_isSemireal_of_isSepClosure {K : Type u} {S : Type v} [Field K]
    [Field S] [Algebra K S] [IsSepClosure K S] [IsSemireal K] :
    ∃ σ : Gal(S/K), σ ≠ 1 ∧ σ ^ 2 = 1 ∧ orderOf σ = 2 ∧
      IsRealClosed (IntermediateField.fixedField (Subgroup.zpowers σ)) := by
  have : CharZero K := inferInstance
  have : PerfectField K := PerfectField.ofCharZero
  have : IsAlgClosure K S := IsSepClosure.isAlgClosure_of_perfectField K S
  have : IsAlgClosed S := IsAlgClosure.isAlgClosed K
  have : IsGalois K S := IsSepClosure.isGalois
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := K)
  let _ : LinearOrder K := o; have : IsStrictOrderedRing K := ho
  obtain ⟨E, _, _, hrcE, _⟩ :=
    TauCeti.RealClosure.exists_intermediateField_isRealClosed (K := K) (L := S)
  have : IsRealClosed E := hrcE
  have : Fact (¬ IsSquare (-1 : E)) := ⟨not_isSquare_neg_one_of_semireal⟩
  have hAlgQ : IsAlgClosed (QuadraticAlgebra E (-1) 0) :=
    TauCeti.RealClosure.isAlgClosed_of_isQuadraticExtension (R := E)
      (K := QuadraticAlgebra E (-1) 0)
  have : Algebra.IsAlgebraic K S := IsAlgClosure.isAlgebraic
  have : IsAlgClosure E S :=
    { isAlgClosed := ‹_›, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) (L := E) (A := S) }
  have : IsAlgClosure E (QuadraticAlgebra E (-1) 0) :=
    { isAlgClosed := hAlgQ, isAlgebraic := Algebra.IsAlgebraic.of_finite E _ }
  let e : S ≃ₐ[E] QuadraticAlgebra E (-1) 0 := IsAlgClosure.equiv E S (QuadraticAlgebra E (-1) 0)
  have : FiniteDimensional E S := Module.Finite.equiv e.symm.toLinearEquiv
  have hdimES : Module.finrank E S = 2 := by
    rw [e.toLinearEquiv.finrank_eq]
    exact Algebra.IsQuadraticExtension.finrank_eq_two E (QuadraticAlgebra E (-1) 0)
  have : IsGalois E S := IsGalois.tower_top_of_isGalois K E S
  have hcardH : Nat.card E.fixingSubgroup = 2 := by
    rw [Nat.card_congr E.fixingSubgroupEquiv.toEquiv, IsGalois.card_aut_eq_finrank, hdimES]
  have : Finite E.fixingSubgroup := (Nat.card_pos_iff.mp (by omega)).2
  have : Nontrivial E.fixingSubgroup := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨σ, hσmem⟩, hσne⟩ := exists_ne (1 : E.fixingSubgroup)
  have hσ1 : σ ≠ 1 := fun h ↦ hσne (Subtype.ext h)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (⟨σ, hσmem⟩ : E.fixingSubgroup))
  have hinv := absGalois_torsion_order_two_involution hσ1
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val hpow⟩)
  have heq : Subgroup.zpowers σ = E.fixingSubgroup := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr hσmem) (by rw [Nat.card_zpowers, hinv.1, hcardH])
  exact ⟨σ, hσ1, hinv.2.1, hinv.1, by rwa [heq, InfiniteGalois.fixedField_fixingSubgroup]⟩

/-- If `K` is semireal, then `Gal(SeparableClosure K / K)` contains an order-`2` involution
whose fixed field is real closed. -/
theorem exists_involution_of_isSemireal (K : Type u) [Field K] [IsSemireal K] :
    ∃ σ : Gal(SeparableClosure K / K), σ ≠ 1 ∧ σ ^ 2 = 1 ∧ orderOf σ = 2 ∧
      IsRealClosed (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
  exists_involution_of_isSemireal_of_isSepClosure (K := K) (S := SeparableClosure K)

end AbsoluteGaloisTorsion

/-! ### 3. Krull–Stone–Profinite Galois Bijection -/

section KrullProfiniteBridge

private lemma continuous_fixingSubgroupEquiv_symm {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    Continuous (M.fixingSubgroupEquiv.symm : Gal(L/M) → M.fixingSubgroup) := by
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let φ : Gal(L/M) →* Gal(L/K) :=
    M.fixingSubgroup.subtype.comp M.fixingSubgroupEquiv.symm.toMonoidHom
  refine Continuous.subtype_mk (continuous_of_continuousAt_one φ ?_) _
  rw [ContinuousAt, map_one, Filter.tendsto_iff_comap]
  intro s hs
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  obtain ⟨E, hEfin, hEt⟩ := (krullTopology_mem_nhds_one_iff K L t).mp ht
  let b := Module.finBasis K E
  let S : Set L := Set.range fun i ↦ (b i : L)
  let E' : IntermediateField M L := IntermediateField.adjoin M S
  refine (krullTopology_mem_nhds_one_iff M L s).mpr
    ⟨E', IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x,
      fun σ hσ ↦ hts (hEt fun x ↦ ?_)⟩
  have hx : (x : L) ∈ Submodule.span K S := by
    rw [show (x : L) = ∑ i, b.repr x i • (b i : L) by
      simpa [map_sum, Algebra.smul_def] using congrArg (algebraMap E L) (b.sum_repr x).symm]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hσ ⟨(b i : L),
    IntermediateField.subset_adjoin M S ⟨i, rfl⟩⟩ :
    Submodule.span K S ≤ LinearMap.eqLocus (φ σ).toLinearMap LinearMap.id) hx

/-- The canonical topological group isomorphism `M.fixingSubgroup ≃ₜ* Gal(L/M)` for any
intermediate field `M` of a Galois extension `L/K`. -/
noncomputable def fixingSubgroupContinuousMulEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    M.fixingSubgroup ≃ₜ* Gal(L/M) :=
  let _ : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let hhomeo : Gal(L/M) ≃ₜ M.fixingSubgroup :=
    (continuous_fixingSubgroupEquiv_symm M).homeoOfEquivCompactToT2
      (f := M.fixingSubgroupEquiv.symm.toEquiv)
  { toMulEquiv := M.fixingSubgroupEquiv
    continuous_toFun := by convert hhomeo.symm.continuous; rfl
    continuous_invFun := by convert hhomeo.continuous; rfl }

/-- Definitional equation for the underlying group isomorphism of
`fixingSubgroupContinuousMulEquiv`. -/
theorem fixingSubgroupContinuousMulEquiv_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (M : IntermediateField K L) :
    (fixingSubgroupContinuousMulEquiv M).toMulEquiv = M.fixingSubgroupEquiv := by
  rfl

/-- Forward evaluation of `fixingSubgroupContinuousMulEquiv`. -/
@[simp]
theorem fixingSubgroupContinuousMulEquiv_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (M : IntermediateField K L) (σ : M.fixingSubgroup) (x : L) :
    fixingSubgroupContinuousMulEquiv M σ x = σ.1 x := by
  rfl

/-- Inverse evaluation of `fixingSubgroupContinuousMulEquiv`. -/
@[simp]
theorem fixingSubgroupContinuousMulEquiv_symm_apply {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (M : IntermediateField K L) (σ : Gal(L/M)) (x : L) :
    ((fixingSubgroupContinuousMulEquiv M).symm σ : Gal(L/K)) x = σ x := by
  rfl

/-- **Krull–Stone–Profinite Galois Bijection.** For any Galois extension `L/K`, `Gal(L/K)` is a
profinite (compact, Hausdorff, totally disconnected) topological group isomorphic to the inverse
limit of its finite Galois quotients, its closed subgroups correspond order-reversingly to
intermediate fields, open subgroups coincide with closed finite-index subgroups and with fixing
subgroups of finite subextensions, and quotients by closed normal subgroups are topologically
isomorphic to the Galois groups of the corresponding fixed fields. -/
theorem krullTopology_profiniteStone_galoisBijection (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsGalois K L] :
    CompactSpace Gal(L/K) ∧ T2Space Gal(L/K) ∧ TotallyDisconnectedSpace Gal(L/K) ∧
      Nonempty
        (Gal(L/K) ≃ₜ*
          ProfiniteGrp.limitConePtAux (InfiniteGalois.asProfiniteGaloisGroupFunctor K L)) ∧
      Nonempty (IntermediateField K L ≃o (ClosedSubgroup Gal(L/K))ᵒᵈ) ∧
      (∀ H : Subgroup Gal(L/K),
        IsOpen (H : Set Gal(L/K)) ↔ IsClosed (H : Set Gal(L/K)) ∧ H.FiniteIndex) ∧
      (∀ H : Subgroup Gal(L/K),
        IsOpen (H : Set Gal(L/K)) ↔
          ∃ M : IntermediateField K L, FiniteDimensional K M ∧ H = M.fixingSubgroup) ∧
      (∀ (H : ClosedSubgroup Gal(L/K)) [H.toSubgroup.Normal],
        Nonempty (Gal(L/K) ⧸ H.toSubgroup ≃ₜ*
          Gal(IntermediateField.fixedField H.toSubgroup / K))) :=
  ⟨inferInstance, krullTopology_t2, inferInstance,
    ⟨FieldTheory.KummerKrullRadical.krullGaloisContinuousMulEquivLimit K L⟩,
    ⟨(FieldTheory.KummerKrullRadical.krullClosedSubgroup_orderIso_intermediateField K L).symm⟩,
    fun H ↦ FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_isClosed_and_finiteIndex H,
    fun H ↦ FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_finiteSubextension H,
    fun H _ ↦ ⟨FieldTheory.KummerKrullRadical.krullQuotientContinuousMulEquivGal H⟩⟩

end KrullProfiniteBridge

/-! ### 4. Steinitz Supernatural Degrees, Tower Multiplicativity, and Sylow Pro-`p` Theory -/

section SteinitzDegreeAndSylow

/-- The **Steinitz supernatural degree** `[L : K]` of a field extension `L/K`, defined as the
supremum in `TauCeti.Supernatural` of the degrees of all finite-dimensional intermediate
subextensions. -/
noncomputable def steinitzDegree (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    TauCeti.Supernatural :=
  ⨆ E : {E : IntermediateField K L // FiniteDimensional K E},
    let _ := E.2; TauCeti.Supernatural.ofNat ⟨Module.finrank K E.1, Module.finrank_pos⟩

/-- Definitional equation for `steinitzDegree`. -/
theorem steinitzDegree_def (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    steinitzDegree K L =
      ⨆ E : {E : IntermediateField K L // FiniteDimensional K E},
        let _ := E.2; TauCeti.Supernatural.ofNat ⟨Module.finrank K E.1, Module.finrank_pos⟩ := by
  rfl

/-- Primewise evaluation of `steinitzDegree`. -/
@[simp]
theorem steinitzDegree_apply (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (p : Nat.Primes) :
    steinitzDegree K L p =
      ⨆ E : {E : IntermediateField K L // FiniteDimensional K E},
        (padicValNat p (Module.finrank K E.1) : ℕ∞) := by
  rw [steinitzDegree_def, TauCeti.Supernatural.iSup_apply]
  congr 1; ext E; have := E.2
  exact TauCeti.Supernatural.ofNat_apply ⟨Module.finrank K E.1, Module.finrank_pos⟩ p

/-- Every finite-dimensional intermediate subextension contributes a divisor of the Steinitz
supernatural degree. -/
theorem ofNat_finrank_le_steinitzDegree {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E] :
    TauCeti.Supernatural.ofNat ⟨Module.finrank K E, Module.finrank_pos⟩ ≤ steinitzDegree K L := by
  rw [steinitzDegree_def]
  exact le_iSup
    (fun F : {F : IntermediateField K L // FiniteDimensional K F} ↦
      let _ := F.2; TauCeti.Supernatural.ofNat ⟨Module.finrank K F.1, Module.finrank_pos⟩)
    ⟨E, inferInstance⟩

/-- For a finite-dimensional field extension `L/K`, the Steinitz supernatural degree equals the
natural supernatural number `ofNat [L : K]`. -/
theorem steinitzDegree_eq_ofNat_of_finiteDimensional (K : Type u) (L : Type v) [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] :
    steinitzDegree K L = TauCeti.Supernatural.ofNat ⟨Module.finrank K L, Module.finrank_pos⟩ := by
  apply le_antisymm
  · rw [steinitzDegree_def]; refine iSup_le fun E ↦ ?_; have := E.2
    exact TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr
      ⟨⟨Module.finrank E.1 L, Module.finrank_pos⟩,
        Subtype.ext (Module.finrank_mul_finrank K E.1 L).symm⟩
  · have : FiniteDimensional K (⊤ : IntermediateField K L) :=
      Module.Finite.equiv IntermediateField.topEquiv.symm.toLinearEquiv
    convert ofNat_finrank_le_steinitzDegree (⊤ : IntermediateField K L) using 1
    exact congrArg TauCeti.Supernatural.ofNat
      (Subtype.ext (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finrank_eq.symm)

private lemma steinitzDegree_le_of_algEquiv {K : Type u} {A : Type v} {B : Type w} [Field K]
    [Field A] [Field B] [Algebra K A] [Algebra K B] (f : A ≃ₐ[K] B) :
    steinitzDegree K A ≤ steinitzDegree K B := by
  rw [steinitzDegree_def]; refine iSup_le fun E ↦ ?_
  let E' : IntermediateField K B := E.1.map f.toAlgHom
  let eE : E.1 ≃ₐ[K] E' := E.1.equivMap f.toAlgHom
  have : FiniteDimensional K E.1 := E.2
  have : FiniteDimensional K E' := Module.Finite.equiv eE.toLinearEquiv
  convert ofNat_finrank_le_steinitzDegree (K := K) (L := B) E' using 1
  exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext eE.symm.toLinearEquiv.finrank_eq.symm)

/-- `K`-algebra isomorphisms preserve the Steinitz supernatural degree. -/
theorem steinitzDegree_congr {K : Type u} {L₁ : Type v} {L₂ : Type w} [Field K] [Field L₁]
    [Field L₂] [Algebra K L₁] [Algebra K L₂] (e : L₁ ≃ₐ[K] L₂) :
    steinitzDegree K L₁ = steinitzDegree K L₂ :=
  le_antisymm (steinitzDegree_le_of_algEquiv e) (steinitzDegree_le_of_algEquiv e.symm)

/-- For any intermediate field `M` of a Galois extension `L/K`, the profinite index of
`M.fixingSubgroup` in `Gal(L/K)` equals the Steinitz supernatural degree `steinitzDegree K M`. -/
theorem profiniteIndex_fixingSubgroup_eq_steinitzDegree {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    M.fixingSubgroup.profiniteIndex = steinitzDegree K M := by
  rw [Subgroup.profiniteIndex_eq_iSup_openSubgroup]
  apply le_antisymm
  · refine iSup_le fun U ↦ ?_
    obtain ⟨E, hEfin, hEU⟩ :=
      (FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_finiteSubextension
        U.1.toSubgroup).mp U.1.isOpen
    have hEM : E ≤ M := by
      have hff := IntermediateField.fixedField_antitone (hEU ▸ U.2)
      rwa [InfiniteGalois.fixedField_fixingSubgroup,
        InfiniteGalois.fixedField_fixingSubgroup] at hff
    let E' : IntermediateField K M := E.comap M.val
    let eE : E' ≃ₐ[K] E := AlgEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : E ↦ (z : L)) h)),
        fun y ↦ ⟨⟨⟨y.1, hEM y.2⟩, y.2⟩, rfl⟩⟩
    have : FiniteDimensional K E' := Module.Finite.equiv eE.symm.toLinearEquiv
    have hidx : U.1.toSubgroup.index = Module.finrank K E' := by
      rw [hEU, FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank E,
        eE.toLinearEquiv.finrank_eq]
    convert ofNat_finrank_le_steinitzDegree (K := K) (L := M) E' using 1
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext hidx)
  · rw [steinitzDegree_def]; refine iSup_le fun E' ↦ ?_
    let E : IntermediateField K L := E'.1.map M.val
    let eE : E'.1 ≃ₐ[K] E := E'.1.equivMap M.val
    have : FiniteDimensional K E'.1 := E'.2
    have : FiniteDimensional K E := Module.Finite.equiv eE.toLinearEquiv
    let U : OpenSubgroup Gal(L/K) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
    have hidx : U.toSubgroup.index = Module.finrank K E'.1 := by
      change E.fixingSubgroup.index = Module.finrank K E'.1
      rw [FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank E,
        eE.symm.toLinearEquiv.finrank_eq]
    convert le_iSup
      (fun V : {V : OpenSubgroup Gal(L/K) // M.fixingSubgroup ≤ V.toSubgroup} ↦
        TauCeti.Supernatural.ofNat
          ⟨V.1.toSubgroup.index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩)
      ⟨U, IntermediateField.fixingSubgroup_le (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩ using 1
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext hidx.symm)

/-- For any Galois extension `L/K`, the Steinitz supernatural degree `steinitzDegree K L` equals
the profinite order `TauCeti.profiniteOrder Gal(L/K)`. -/
theorem steinitzDegree_eq_profiniteOrder (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    steinitzDegree K L = TauCeti.profiniteOrder Gal(L/K) := by
  have hlag := Subgroup.profiniteOrder_eq_mul_profiniteIndex (⊥ : Subgroup Gal(L/K))
  have hbot_ord : TauCeti.profiniteOrder (⊥ : Subgroup Gal(L/K)) = 1 := by
    rw [TauCeti.Supernatural.one_eq_bot, TauCeti.profiniteOrder_eq_bot_iff]; infer_instance
  rw [hbot_ord, one_mul] at hlag
  rw [hlag, ← IntermediateField.fixingSubgroup_top, profiniteIndex_fixingSubgroup_eq_steinitzDegree]
  exact steinitzDegree_congr IntermediateField.topEquiv.symm

/-- For any intermediate field `M` of a Galois extension `L/K`, the profinite order of
`M.fixingSubgroup` equals the Steinitz supernatural degree `steinitzDegree M L`. -/
theorem profiniteOrder_fixingSubgroup_eq_steinitzDegree {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    TauCeti.profiniteOrder M.fixingSubgroup = steinitzDegree M L := by
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  rw [TauCeti.profiniteOrder_congr (fixingSubgroupContinuousMulEquiv M),
    ← steinitzDegree_eq_profiniteOrder M L]

/-- **Steinitz Supernatural Degree Tower Multiplicativity.** For any intermediate field `M` of a
Galois extension `L/K`, `steinitzDegree K M * steinitzDegree M L = steinitzDegree K L`. -/
theorem steinitzSupernaturalDegree_towerMult {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (M : IntermediateField K L) :
    steinitzDegree K M * steinitzDegree M L = steinitzDegree K L := by
  calc
    steinitzDegree K M * steinitzDegree M L
        = M.fixingSubgroup.profiniteIndex * TauCeti.profiniteOrder M.fixingSubgroup := by
          rw [profiniteIndex_fixingSubgroup_eq_steinitzDegree,
            profiniteOrder_fixingSubgroup_eq_steinitzDegree]
    _ = TauCeti.profiniteOrder M.fixingSubgroup * M.fixingSubgroup.profiniteIndex := mul_comm _ _
    _ = TauCeti.profiniteOrder Gal(L/K) :=
          (Subgroup.profiniteOrder_eq_mul_profiniteIndex M.fixingSubgroup).symm
    _ = steinitzDegree K L := (steinitzDegree_eq_profiniteOrder K L).symm

/-- Closed-subgroup form of Steinitz supernatural degree and tower multiplicativity: for every
closed subgroup `H ≤ Gal(L/K)`, `[L^H : K]` is the profinite index of `H`, `[L : L^H]` is the
profinite order of `H`, and `[L^H : K] * [L : L^H] = [L : K]`. -/
theorem steinitzDegree_fixedField_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (H : ClosedSubgroup Gal(L/K)) :
    steinitzDegree K (IntermediateField.fixedField H.toSubgroup) = H.toSubgroup.profiniteIndex ∧
      steinitzDegree (IntermediateField.fixedField H.toSubgroup) L =
        TauCeti.profiniteOrder H.toSubgroup ∧
      steinitzDegree K (IntermediateField.fixedField H.toSubgroup) *
        steinitzDegree (IntermediateField.fixedField H.toSubgroup) L = steinitzDegree K L := by
  let M := IntermediateField.fixedField H.toSubgroup
  have hfix : M.fixingSubgroup = H.toSubgroup :=
    FieldTheory.KummerKrullRadical.krullFixingSubgroup_fixedField H
  exact ⟨by rw [← profiniteIndex_fixingSubgroup_eq_steinitzDegree M, hfix],
    by rw [← profiniteOrder_fixingSubgroup_eq_steinitzDegree M, hfix],
    steinitzSupernaturalDegree_towerMult M⟩

private lemma steinitzDegree_le_of_ringEquiv {A : Type u} {B : Type v} {L : Type w} [Field A]
    [Field B] [Field L] [Algebra A L] [Algebra B L] (g : A ≃+* B)
    (hg : ∀ a, algebraMap B L (g a) = algebraMap A L a) :
    steinitzDegree A L ≤ steinitzDegree B L := by
  rw [steinitzDegree_def]; refine iSup_le fun E ↦ ?_
  let E' : IntermediateField B L :=
    { E.1.toSubfield with
      algebraMap_mem' := fun b ↦ by
        have := hg (g.symm b); rw [g.apply_symm_apply] at this
        rw [this]; exact E.1.algebraMap_mem (g.symm b) }
  have : FiniteDimensional A E.1 := E.2
  let b := Module.finBasis A E.1
  let v : Fin (Module.finrank A E.1) → E' := fun i ↦ ⟨(b i : L), (b i).2⟩
  have hsmul (a : A) (x : E.1) : (g a • (⟨(x : L), x.2⟩ : E') : L) = ((a • x : E.1) : L) := by
    simp [Algebra.smul_def, hg a]
  have hv_ind : LinearIndependent B v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hsumA : ∑ j, g.symm (c j) • b j = 0 := Subtype.ext <| by
      have hLHS : (∑ j, g.symm (c j) • b j : E.1).1 = ∑ j, (g.symm (c j) • b j : E.1).1 :=
        map_sum E.1.val _ _
      rw [hLHS, ZeroMemClass.coe_zero, ← show (∑ j, (c j • v j : E').1) = 0 by
        simpa [map_sum] using congrArg E'.val hc]
      exact Finset.sum_congr rfl fun j _ ↦ by simpa using (hsmul (g.symm (c j)) (b j)).symm
    have h0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsumA i
    exact g.symm.injective (h0.trans (map_zero g.symm).symm)
  have hv_span : ⊤ ≤ Submodule.span B (Set.range v) := fun y _ ↦ by
    let yA : E.1 := ⟨y.1, y.2⟩
    have hy : y = ∑ i, g (b.repr yA i) • v i := Subtype.ext <| by
      have hRHS : (∑ i, g (b.repr yA i) • v i : E').1 = ∑ i, (g (b.repr yA i) • v i : E').1 :=
        map_sum E'.val _ _
      have hL := congrArg E.1.val (b.sum_repr yA).symm; rw [map_sum] at hL
      rw [hRHS, show (y : L) = E.1.val yA from rfl, hL]
      exact Finset.sum_congr rfl fun i _ ↦ (hsmul (b.repr yA i) (b i)).symm
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin (Module.finrank A E.1)) B E' := Module.Basis.mk hv_ind hv_span
  have : FiniteDimensional B E' := Module.Finite.of_basis b'
  have hdim : Module.finrank B E' = Module.finrank A E.1 := by
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  convert ofNat_finrank_le_steinitzDegree (K := B) (L := L) E' using 1
  exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext hdim.symm)

/-- `IsScalarTower` variant of Steinitz supernatural degree tower multiplicativity for a Galois
extension `L/K` and an intermediate field `M`. -/
theorem steinitzSupernaturalDegree_towerMult_of_tower (K M L : Type*) [Field K] [Field M]
    [Field L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] [IsGalois K L] :
    steinitzDegree K M * steinitzDegree M L = steinitzDegree K L := by
  let f : M →ₐ[K] L := IsScalarTower.toAlgHom K M L
  let M' : IntermediateField K L := f.fieldRange
  let eM : M ≃ₐ[K] M' := AlgEquiv.ofInjective f f.injective
  have hML : steinitzDegree M L = steinitzDegree M' L :=
    le_antisymm (steinitzDegree_le_of_ringEquiv eM.toRingEquiv fun _ ↦ rfl)
      (steinitzDegree_le_of_ringEquiv eM.symm.toRingEquiv fun b ↦
        congrArg Subtype.val (eM.apply_symm_apply b))
  rw [steinitzDegree_congr eM, hML]; exact steinitzSupernaturalDegree_towerMult M'

/-- Two-step tower multiplicativity of profinite indices for closed subgroups `H₁ ≤ H₂` of
`Gal(L/K)`. -/
theorem steinitzDegree_closedSubgroup_tower {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {H₁ H₂ : ClosedSubgroup Gal(L/K)} (h12 : H₁ ≤ H₂) :
    (H₁.toSubgroup.subgroupOf H₂.toSubgroup).profiniteIndex * H₂.toSubgroup.profiniteIndex =
      H₁.toSubgroup.profiniteIndex ∧
      (H₁.toSubgroup.subgroupOf H₂.toSubgroup).profiniteIndex *
        steinitzDegree K (IntermediateField.fixedField H₂.toSubgroup) =
        steinitzDegree K (IntermediateField.fixedField H₁.toSubgroup) := by
  have hmul := Subgroup.profiniteIndex_subgroupOf_mul_profiniteIndex
    (H := H₁.toSubgroup) (K := H₂.toSubgroup) h12 H₂.isClosed'
  exact ⟨hmul, by
    rw [(steinitzDegree_fixedField_mul H₂).1, (steinitzDegree_fixedField_mul H₁).1]; exact hmul⟩

/-- **Existence of Sylow pro-`p` subgroups of Galois groups.** -/
theorem galois_exists_sylowProP (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] : ∃ P : Subgroup Gal(L/K), TauCeti.IsProPSylow p P :=
  TauCeti.exists_isProPSylow p Gal(L/K)

/-- **Conjugacy of Sylow pro-`p` subgroups of Galois groups.** -/
theorem galois_sylowProP_conjugate {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] {P Q : Subgroup Gal(L/K)}
    (hP : TauCeti.IsProPSylow p P) (hQ : TauCeti.IsProPSylow p Q) :
    ∃ σ : Gal(L/K), P.map (MulAut.conj σ).toMonoidHom = Q := hP.exists_map_conj_eq hQ

/-- **Steinitz-degree splitting for a Sylow pro-`q` subgroup.** For any Sylow pro-`q` subgroup
`P ≤ Gal(L/K)`, `[L : L^P]` is the `q`-primary part and `[L^P : K]` is the prime-to-`q` part of
`[L : K]`. -/
theorem galois_sylowProP_fixedField_steinitzDegree {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (q : Nat.Primes) {P : Subgroup Gal(L/K)} (hP : TauCeti.IsProPSylow q P) :
    steinitzDegree (IntermediateField.fixedField P) L =
        TauCeti.Supernatural.primaryPart q (steinitzDegree K L) ∧
      steinitzDegree K (IntermediateField.fixedField P) =
        TauCeti.Supernatural.primeToPart q (steinitzDegree K L) := by
  have hmul := steinitzDegree_fixedField_mul ⟨P, hP.isClosed⟩
  refine ⟨by rw [hmul.2.1, hP.profiniteOrder_eq, steinitzDegree_eq_profiniteOrder K L], ?_⟩
  rw [hmul.1, steinitzDegree_eq_profiniteOrder K L]; apply TauCeti.Supernatural.ext; intro ℓ
  rcases eq_or_ne ℓ q with rfl | hℓ
  · rw [TauCeti.Supernatural.primeToPart_apply_self]
    have hndvd :=
      ((TauCeti.isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex ℓ).mp hP).2.2
    rwa [TauCeti.Supernatural.coe_prime_dvd_iff, not_not] at hndvd
  · rw [TauCeti.Supernatural.primeToPart_apply_of_ne hℓ]
    have hlag := Subgroup.profiniteOrder_apply_eq_add_profiniteIndex P ℓ
    rw [hP.profiniteOrder_eq, TauCeti.Supernatural.primaryPart_apply_of_ne hℓ, zero_add] at hlag
    exact hlag.symm

/-- The unique Sylow pro-`p` subgroup of an abelian Galois group `Gal(L/K)`. -/
noncomputable def abelianGaloisUniqueSylow (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] (p : Nat.Primes) : Subgroup Gal(L/K) :=
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  (TauCeti.exists_isProPSylow (p : ℕ) Gal(L/K)).choose

/-- `abelianGaloisUniqueSylow K L p` is a Sylow pro-`p` subgroup of `Gal(L/K)`. -/
theorem abelianGaloisUniqueSylow_isProPSylow (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] (p : Nat.Primes) :
    TauCeti.IsProPSylow (p : ℕ) (abelianGaloisUniqueSylow K L p) := by
  unfold abelianGaloisUniqueSylow
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  exact (TauCeti.exists_isProPSylow (p : ℕ) Gal(L/K)).choose_spec

/-- Uniqueness of Sylow pro-`p` subgroups in an abelian Galois group. -/
theorem abelianGaloisUniqueSylow_eq_of_isProPSylow {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAbelianGalois K L] {p : Nat.Primes} {P : Subgroup Gal(L/K)}
    (hP : TauCeti.IsProPSylow (p : ℕ) P) :
    P = abelianGaloisUniqueSylow K L p := by
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  have hnorm : P.Normal := ⟨fun n hn g ↦ by
    rw [IsMulCommutative.is_comm.comm g n, mul_inv_cancel_right]; exact hn⟩
  exact TauCeti.IsProPSylow.eq_of_normal (p : ℕ) Gal(L/K) P (abelianGaloisUniqueSylow K L p)
    hP (abelianGaloisUniqueSylow_isProPSylow K L p) hnorm

private lemma sylow_eq_bot_of_not_dvd {H : Type*} [Group H] {q : ℕ} [hq : Fact q.Prime]
    (Q : Sylow q H) (hndvd : ¬ q ∣ Nat.card H) : (Q : Subgroup H) = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  obtain ⟨k, hk⟩ := Q.isPGroup.exists_orderOf_eq_pow ⟨x, hx⟩
  have hord : orderOf x = q ^ k := by rw [← Subgroup.orderOf_mk x hx, hk]
  have hdvd : q ^ k ∣ Nat.card H := hord ▸ orderOf_dvd_natCard x
  rcases k with _ | k
  · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (by simpa using hord))
  · exact (hndvd (dvd_trans (dvd_pow_self q (Nat.succ_ne_zero k)) hdvd)).elim

private lemma quotient_commute_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    (N : Subgroup G) [N.Normal] (x y : G ⧸ N) : Commute x y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  change (QuotientGroup.mk a : G ⧸ N) * QuotientGroup.mk b = QuotientGroup.mk b * QuotientGroup.mk a
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, IsMulCommutative.is_comm.comm a b]

section AbelianSylowHelpers

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAbelianGalois K L]

private lemma sylow_image_eq_one_of_not_dvd (U : OpenNormalSubgroup Gal(L/K)) (q : Nat.Primes)
    (x : abelianGaloisUniqueSylow K L q) (hndvd : ¬ (q : ℕ) ∣ Nat.card (Gal(L/K) ⧸ U.toSubgroup)) :
    ((x : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  have hmem : ((x : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) ∈
      ((abelianGaloisUniqueSylow_isProPSylow K L q).toSylow U : Subgroup _) := by
    rw [(abelianGaloisUniqueSylow_isProPSylow K L q).toSylow_coe]; exact ⟨x.1, x.2, rfl⟩
  rw [sylow_eq_bot_of_not_dvd _ hndvd] at hmem; exact Subgroup.mem_bot.mp hmem

private noncomputable def abelianGaloisLevelSylow (U : OpenNormalSubgroup Gal(L/K))
    (p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors) :
    Subgroup (Gal(L/K) ⧸ U.toSubgroup) :=
  (abelianGaloisUniqueSylow K L ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩).map
    (QuotientGroup.mk' U.toSubgroup)

private lemma abelianGaloisLevelComm (U : OpenNormalSubgroup Gal(L/K)) :
    Pairwise fun p₁ p₂ : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors ↦
      ∀ x y : Gal(L/K) ⧸ U.toSubgroup,
        x ∈ abelianGaloisLevelSylow U p₁ → y ∈ abelianGaloisLevelSylow U p₂ → Commute x y :=
  fun _ _ _ x y _ _ ↦ quotient_commute_of_isMulCommutative U.toSubgroup x y

private noncomputable def abelianGaloisLevelCoprod (U : OpenNormalSubgroup Gal(L/K)) :
    (∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors, abelianGaloisLevelSylow U p) →*
      (Gal(L/K) ⧸ U.toSubgroup) :=
  Subgroup.noncommPiCoprod (abelianGaloisLevelComm U)

private lemma abelianGaloisLevelCoprod_bijective (U : OpenNormalSubgroup Gal(L/K)) :
    Function.Bijective (abelianGaloisLevelCoprod (K := K) (L := L) U) := by
  classical
  let _ : ∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors,
      Fintype (abelianGaloisLevelSylow U p) := fun _ ↦ Fintype.ofFinite _
  have hS : ∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors,
      let q : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
      have : Fact (q : ℕ).Prime := ⟨q.prop⟩
      abelianGaloisLevelSylow U p =
        ((abelianGaloisUniqueSylow_isProPSylow K L q).toSylow U : Subgroup _) := fun p ↦ by
    let q : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
    have : Fact (q : ℕ).Prime := ⟨q.prop⟩
    exact ((abelianGaloisUniqueSylow_isProPSylow K L q).toSylow_coe U).symm
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
    refine Subgroup.independent_of_coprime_order (abelianGaloisLevelComm U) fun p₁ p₂ hne ↦ ?_
    let q₁ : Nat.Primes := ⟨p₁.1, Nat.prime_of_mem_primeFactors p₁.2⟩
    let q₂ : Nat.Primes := ⟨p₂.1, Nat.prime_of_mem_primeFactors p₂.2⟩
    have : Fact (q₁ : ℕ).Prime := ⟨q₁.prop⟩; have : Fact (q₂ : ℕ).Prime := ⟨q₂.prop⟩
    have hp₁ : IsPGroup q₁.1 (abelianGaloisLevelSylow U p₁) := by
      rw [hS p₁]; exact ((abelianGaloisUniqueSylow_isProPSylow K L q₁).toSylow U).isPGroup
    have hp₂ : IsPGroup q₂.1 (abelianGaloisLevelSylow U p₂) := by
      rw [hS p₂]; exact ((abelianGaloisUniqueSylow_isProPSylow K L q₂).toSylow U).isPGroup
    simpa only [Nat.card_eq_fintype_card] using
      IsPGroup.coprime_card_of_ne q₁.1 q₂.1 (fun h ↦ hne (Subtype.ext h)) _ _ hp₁ hp₂
  · rw [Nat.card_pi]
    have hcard_p : ∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors,
        Nat.card (abelianGaloisLevelSylow U p) =
          p.1 ^ (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).factorization p.1 := fun p ↦ by
      let q : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
      have : Fact (q : ℕ).Prime := ⟨q.prop⟩; rw [hS p, Sylow.card_eq_multiplicity]
    simp_rw [hcard_p, Finset.univ_eq_attach]
    rw [Finset.prod_attach (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors
      (fun p ↦ p ^ (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).factorization p)]
    exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm

private noncomputable def abelianGaloisLevelProj (U : OpenNormalSubgroup Gal(L/K)) :
    (∀ p : Nat.Primes, abelianGaloisUniqueSylow K L p) →*
      (∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors, abelianGaloisLevelSylow U p) where
  toFun f p := let q : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
    ⟨((f q : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup), ⟨(f q).1, (f q).2, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def abelianGaloisLevelHom (U : OpenNormalSubgroup Gal(L/K)) :
    (∀ p : Nat.Primes, abelianGaloisUniqueSylow K L p) →* (Gal(L/K) ⧸ U.toSubgroup) :=
  (abelianGaloisLevelCoprod U).comp (abelianGaloisLevelProj U)

private lemma abelianGaloisLevelHom_mulSingle (U : OpenNormalSubgroup Gal(L/K))
    (p : Nat.Primes) (x : abelianGaloisUniqueSylow K L p) :
    abelianGaloisLevelHom U (Pi.mulSingle p x) = ((x : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) := by
  classical
  by_cases hp : (p : ℕ) ∣ Nat.card (Gal(L/K) ⧸ U.toSubgroup)
  · let p' : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors :=
      ⟨p.1, Nat.mem_primeFactors.mpr ⟨p.prop, hp, Nat.card_pos.ne'⟩⟩
    let y : abelianGaloisLevelSylow U p' :=
      ⟨((x : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup), ⟨x.1, x.2, rfl⟩⟩
    have hproj : abelianGaloisLevelProj U (Pi.mulSingle p x) = Pi.mulSingle p' y := by
      funext q; by_cases hqp : q = p'
      · subst hqp; rw [Pi.mulSingle_eq_same]; apply Subtype.ext
        change ((Pi.mulSingle (M := fun r : Nat.Primes ↦ abelianGaloisUniqueSylow K L r)
            p x p : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) = (y : Gal(L/K) ⧸ U.toSubgroup)
        rw [Pi.mulSingle_eq_same]
      · let q' : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
        have hne : q' ≠ p := fun h ↦ hqp (Subtype.ext (congrArg Subtype.val h : q.1 = p.1))
        rw [Pi.mulSingle_eq_of_ne hqp]; apply Subtype.ext
        change ((Pi.mulSingle (M := fun r : Nat.Primes ↦ abelianGaloisUniqueSylow K L r)
            p x q' : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) = 1
        rw [Pi.mulSingle_eq_of_ne hne]; rfl
    rw [abelianGaloisLevelHom, MonoidHom.comp_apply, hproj, abelianGaloisLevelCoprod,
      Subgroup.noncommPiCoprod_mulSingle]
  · have hproj : abelianGaloisLevelProj U (Pi.mulSingle p x) = 1 := by
      funext q; let q' : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
      have hne : q' ≠ p := fun h ↦
        hp ((congrArg Subtype.val h : q.1 = p.1) ▸ Nat.dvd_of_mem_primeFactors q.2)
      apply Subtype.ext
      change ((Pi.mulSingle (M := fun r : Nat.Primes ↦ abelianGaloisUniqueSylow K L r)
          p x q' : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) = 1
      rw [Pi.mulSingle_eq_of_ne hne]; rfl
    rw [abelianGaloisLevelHom, MonoidHom.comp_apply, hproj, map_one]
    exact (sylow_image_eq_one_of_not_dvd U p x hp).symm

private lemma abelianGaloisLevelHom_compat ⦃U V : OpenNormalSubgroup Gal(L/K)⦄ (hUV : U ≤ V) :
    (TauCeti.QuotientGroup.mapOfLE hUV).comp (abelianGaloisLevelHom U) =
      abelianGaloisLevelHom V := by
  classical
  ext f
  let psU := (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors
  let psV := (Nat.card (Gal(L/K) ⧸ V.toSubgroup)).primeFactors
  let gW (W : OpenNormalSubgroup Gal(L/K)) : ℕ → Gal(L/K) ⧸ W.toSubgroup := fun p ↦
    if hp : p.Prime then ((f ⟨p, hp⟩ : Gal(L/K)) : Gal(L/K) ⧸ W.toSubgroup) else 1
  have hpi (W : OpenNormalSubgroup Gal(L/K)) :
      abelianGaloisLevelHom W f =
        Finset.noncommProd (Nat.card (Gal(L/K) ⧸ W.toSubgroup)).primeFactors (gW W)
          (fun _ _ _ _ _ ↦ quotient_commute_of_isMulCommutative W.toSubgroup _ _) := by
    rw [abelianGaloisLevelHom, MonoidHom.comp_apply, abelianGaloisLevelCoprod,
      Subgroup.noncommPiCoprod_apply, Finset.univ_eq_attach]
    have hmap := Finset.noncommProd_map (Nat.card (Gal(L/K) ⧸ W.toSubgroup)).primeFactors.attach
      (Function.Embedding.subtype _) (gW W)
      (fun _ _ _ _ _ ↦ quotient_commute_of_isMulCommutative W.toSubgroup _ _)
    rw [Finset.attach_map_val] at hmap
    exact (Finset.noncommProd_congr rfl (fun p _ ↦ by
      simp [gW, Nat.prime_of_mem_primeFactors p.2, abelianGaloisLevelProj]; rfl) _).trans hmap.symm
  rw [MonoidHom.comp_apply, hpi U, hpi V]
  have hdvd : Nat.card (Gal(L/K) ⧸ V.toSubgroup) ∣ Nat.card (Gal(L/K) ⧸ U.toSubgroup) := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (TauCeti.QuotientGroup.mapOfLE hUV) (TauCeti.QuotientGroup.mapOfLE_surjective hUV)).toEquiv]
    exact ⟨Nat.card (TauCeti.QuotientGroup.mapOfLE hUV).ker,
      by rw [mul_comm]; exact (Subgroup.card_mul_index _).symm⟩
  have hcongr : Finset.noncommProd psU (fun p ↦ TauCeti.QuotientGroup.mapOfLE hUV (gW U p))
      (fun _ _ _ _ _ ↦ quotient_commute_of_isMulCommutative V.toSubgroup _ _) =
      Finset.noncommProd psU (gW V)
      (fun _ _ _ _ _ ↦ quotient_commute_of_isMulCommutative V.toSubgroup _ _) :=
    Finset.noncommProd_congr rfl (fun p _ ↦ by
      by_cases hp : p.Prime <;> simp [gW, hp, TauCeti.QuotientGroup.mapOfLE_mk]) _
  have hsub_eq : Finset.noncommProd psV (gW V)
      (fun _ _ _ _ _ ↦ quotient_commute_of_isMulCommutative V.toSubgroup _ _) =
      Finset.noncommProd psU (gW V)
      (fun _ _ _ _ _ ↦ quotient_commute_of_isMulCommutative V.toSubgroup _ _) := by
    refine Finset.noncommProd_subset (Nat.primeFactors_mono hdvd Nat.card_pos.ne') (gW V) _
      fun p hpU hpV ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpU
    simp only [gW, hp, ↓reduceDIte]
    exact sylow_image_eq_one_of_not_dvd V ⟨p, hp⟩ (f ⟨p, hp⟩)
      fun hd ↦ hpV (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩)
  exact (Finset.map_noncommProd psU (gW U) _ (TauCeti.QuotientGroup.mapOfLE hUV)).trans
    (hcongr.trans hsub_eq.symm)

end AbelianSylowHelpers

/-- Canonical topological group isomorphism decomposing an abelian Galois group `Gal(L/K)` as the
direct product of its unique Sylow pro-`p` subgroups over all primes `p`. -/
noncomputable def abelianGaloisSylowProdEquiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] :
    (∀ p : Nat.Primes, abelianGaloisUniqueSylow K L p) ≃ₜ* Gal(L/K) := by
  classical
  let P : Nat.Primes → Subgroup Gal(L/K) := abelianGaloisUniqueSylow K L
  have : ∀ p : Nat.Primes, CompactSpace (P p) := fun p ↦
    isCompact_iff_compactSpace.mp (abelianGaloisUniqueSylow_isProPSylow K L p).isClosed.isCompact
  let huniq := TauCeti.existsUnique_monoidHom_mk'_comp_eq
    (abelianGaloisLevelHom (K := K) (L := L)) (abelianGaloisLevelHom_compat (K := K) (L := L))
  let φ : (∀ p : Nat.Primes, P p) →* Gal(L/K) := huniq.choose
  have hφ_mk : ∀ U : OpenNormalSubgroup Gal(L/K),
      (QuotientGroup.mk' U.toSubgroup).comp φ = abelianGaloisLevelHom U := huniq.choose_spec.1
  have hφ_cont : Continuous φ := TauCeti.continuous_iff_forall_continuous_mk.mpr fun U ↦ by
    rw [show (fun f ↦ (φ f : Gal(L/K) ⧸ U.toSubgroup)) = abelianGaloisLevelHom U from
      funext fun f ↦ DFunLike.congr_fun (hφ_mk U) f]
    have hproj_cont : Continuous (abelianGaloisLevelProj (K := K) (L := L) U) :=
      continuous_pi fun _ ↦ Continuous.subtype_mk
        (QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp (continuous_apply _))) _
    have : DiscreteTopology
        (∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors, abelianGaloisLevelSylow U p) :=
      Finite.instDiscreteTopology
    exact (continuous_of_discreteTopology
      (f := abelianGaloisLevelCoprod (K := K) (L := L) U)).comp hproj_cont
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun f hf ↦ by
    funext q; apply Subtype.ext; apply TauCeti.eq_of_forall_mk_eq; intro U
    change ((f q : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) = ((1 : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup)
    rw [QuotientGroup.mk_one]
    by_cases hqU : (q : ℕ) ∣ Nat.card (Gal(L/K) ⧸ U.toSubgroup)
    · have hproj1 : abelianGaloisLevelProj U f = 1 :=
        (abelianGaloisLevelCoprod_bijective U).1
          (by simpa [abelianGaloisLevelHom, hf] using (DFunLike.congr_fun (hφ_mk U) f).symm)
      exact congrArg Subtype.val
        (congrFun hproj1 ⟨q.1, Nat.mem_primeFactors.mpr ⟨q.prop, hqU, Nat.card_pos.ne'⟩⟩)
    · exact sylow_image_eq_one_of_not_dvd U q (f q) hqU
  have hφ_surj : Function.Surjective φ := by
    have hdense : DenseRange φ := TauCeti.denseRange_iff_forall_surjective_mk.mpr fun U x ↦ by
      rw [show (fun f ↦ (φ f : Gal(L/K) ⧸ U.toSubgroup)) = abelianGaloisLevelHom U from
        funext fun f ↦ DFunLike.congr_fun (hφ_mk U) f]
      obtain ⟨y, hy⟩ := (abelianGaloisLevelCoprod_bijective (K := K) (L := L) U).2 x
      have hlift : ∀ p : (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors,
          ∃ g : P ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
            ((g : Gal(L/K)) : Gal(L/K) ⧸ U.toSubgroup) = (y p : Gal(L/K) ⧸ U.toSubgroup) :=
        fun p ↦ let ⟨g, hgP, hg⟩ := (y p).2; ⟨⟨g, hgP⟩, hg⟩
      let f : ∀ p : Nat.Primes, P p := fun p ↦
        if hp : (p : ℕ) ∈ (Nat.card (Gal(L/K) ⧸ U.toSubgroup)).primeFactors then
          (hlift ⟨p.1, hp⟩).choose else 1
      refine ⟨f, ?_⟩
      have hproj_f : abelianGaloisLevelProj U f = y := by
        funext p; apply Subtype.ext
        change ((f ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Gal(L/K)) :
          Gal(L/K) ⧸ U.toSubgroup) = (y p : Gal(L/K) ⧸ U.toSubgroup)
        simp only [f, p.2, ↓reduceDIte]; exact (hlift p).choose_spec
      rw [abelianGaloisLevelHom, MonoidHom.comp_apply, hproj_f, hy]
    have htop : Set.range φ = Set.univ := by
      rw [← (isCompact_range hφ_cont).isClosed.closure_eq, hdense.closure_eq]
    exact Set.range_eq_univ.mp htop
  let e : (∀ p : Nat.Primes, P p) ≃* Gal(L/K) := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let hhomeo := hφ_cont.homeoOfEquivCompactToT2 (f := e.toEquiv)
  exact ⟨e, hhomeo.continuous, hhomeo.symm.continuous⟩

/-- Coordinate inclusion formula for `abelianGaloisSylowProdEquiv` on `Pi.mulSingle`. -/
@[simp]
theorem abelianGaloisSylowProdEquiv_mulSingle {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] (p : Nat.Primes) (x : abelianGaloisUniqueSylow K L p) :
    abelianGaloisSylowProdEquiv K L (Pi.mulSingle p x) = (x : Gal(L/K)) := by
  classical
  apply TauCeti.eq_of_forall_mk_eq; intro U
  have hmk := (TauCeti.existsUnique_monoidHom_mk'_comp_eq
    (abelianGaloisLevelHom (K := K) (L := L))
    (abelianGaloisLevelHom_compat (K := K) (L := L))).choose_spec.1 U
  change (QuotientGroup.mk' U.toSubgroup)
    ((TauCeti.existsUnique_monoidHom_mk'_comp_eq
      (abelianGaloisLevelHom (K := K) (L := L))
      (abelianGaloisLevelHom_compat (K := K) (L := L))).choose (Pi.mulSingle p x)) = _
  rw [← MonoidHom.comp_apply, hmk]; exact abelianGaloisLevelHom_mulSingle U p x

/-- **Sylow pro-`p` product decomposition for abelian Galois extensions.** For any abelian Galois
extension `L/K`, `Gal(L/K)` is topologically isomorphic to the direct product of its unique Sylow
pro-`p` subgroups over all primes `p`. -/
theorem abelianGalois_sylowProd_equiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] :
    ∃ e : (∀ p : Nat.Primes, abelianGaloisUniqueSylow K L p) ≃ₜ* Gal(L/K),
      ∀ (p : Nat.Primes) (x : abelianGaloisUniqueSylow K L p),
        e (Pi.mulSingle p x) = (x : Gal(L/K)) :=
  ⟨abelianGaloisSylowProdEquiv K L, abelianGaloisSylowProdEquiv_mulSingle⟩

end SteinitzDegreeAndSylow

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete characteristic-zero witness (`ℝ ↪ ℂ`): `ℂ` is a separable closure of `ℝ` of degree
`2`, `ℝ` is real closed, and both `steinitzDegree ℝ ℂ` and `profiniteOrder Gal(ℂ/ℝ)` equal
`TauCeti.Supernatural.ofNat 2`. -/
theorem witness_real_complex_artinSchreier_steinitzDegree :
    IsSepClosure ℝ ℂ ∧ Module.finrank ℝ ℂ = 2 ∧ IsRealClosed ℝ ∧
      steinitzDegree ℝ ℂ = TauCeti.Supernatural.ofNat 2 ∧
      TauCeti.profiniteOrder Gal(ℂ/ℝ) = TauCeti.Supernatural.ofNat 2 := by
  have : IsAlgClosure ℝ ℂ :=
    { isAlgClosed := inferInstance, isAlgebraic := Algebra.IsAlgebraic.of_finite ℝ ℂ }
  have : PerfectField ℝ := PerfectField.ofCharZero
  have hsep : IsSepClosure ℝ ℂ := IsSepClosure.of_isAlgClosure_of_perfectField ℝ ℂ
  have : IsGalois ℝ ℂ := IsSepClosure.isGalois
  have hsteinitz : steinitzDegree ℝ ℂ = TauCeti.Supernatural.ofNat 2 := by
    rw [steinitzDegree_eq_ofNat_of_finiteDimensional ℝ ℂ]
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext Complex.finrank_real_complex)
  exact ⟨hsep, Complex.finrank_real_complex, inferInstance, hsteinitz,
    by rw [← steinitzDegree_eq_profiniteOrder ℝ ℂ, hsteinitz]⟩

/-- Concrete absolute-Galois involution witness over `ℚ`: `Gal(SeparableClosure ℚ / ℚ)` admits an
order-`2` involution whose fixed field is real closed. -/
theorem witness_rat_absGalois_involution :
    ∃ σ : Gal(SeparableClosure ℚ / ℚ), σ ≠ 1 ∧ σ ^ 2 = 1 ∧ orderOf σ = 2 ∧
      IsRealClosed (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
  exists_involution_of_isSemireal ℚ

/-- Concrete positive-characteristic witness over `ZMod p`: `Gal(SeparableClosure (ZMod p)/ZMod p)`
is torsion-free and has maximal Steinitz supernatural degree `⊤`. -/
theorem witness_zmod_absGalois_torsionFree_and_steinitzDegree_top (p : ℕ) [hp : Fact p.Prime] :
    (∀ σ : Gal(SeparableClosure (ZMod p) / ZMod p), IsOfFinOrder σ → σ = 1) ∧
      steinitzDegree (ZMod p) (SeparableClosure (ZMod p)) = ⊤ := by
  refine ⟨absGalois_torsionFree_of_charP (p := p) hp.out.ne_zero, ?_⟩
  apply TauCeti.Supernatural.ext; intro q; rw [TauCeti.Supernatural.top_apply]; by_contra hne
  lift steinitzDegree (ZMod p) (SeparableClosure (ZMod p)) q to ℕ using hne with m hm
  let F := GaloisField p ((q : ℕ) ^ (m + 1))
  have : Algebra.IsSeparable (ZMod p) F := IsGalois.to_isSeparable
  let f : F →ₐ[ZMod p] SeparableClosure (ZMod p) := IsSepClosed.lift
  let E : IntermediateField (ZMod p) (SeparableClosure (ZMod p)) := f.fieldRange
  let eE : F ≃ₐ[ZMod p] E := AlgEquiv.ofInjective f f.injective
  have : FiniteDimensional (ZMod p) E := Module.Finite.equiv eE.toLinearEquiv
  have hdimE : Module.finrank (ZMod p) E = (q : ℕ) ^ (m + 1) := by
    rw [eE.symm.toLinearEquiv.finrank_eq, GaloisField.finrank p (pow_ne_zero _ q.prop.ne_zero)]
  let d : ℕ+ := ⟨Module.finrank (ZMod p) E, Module.finrank_pos⟩
  have hle : TauCeti.Supernatural.ofNat d q ≤ (m : ℕ∞) := hm ▸ TauCeti.Supernatural.le_iff.mp
    (ofNat_finrank_le_steinitzDegree (K := ZMod p) (L := SeparableClosure (ZMod p)) E) q
  rw [TauCeti.Supernatural.ofNat_apply_eq_factorization d q] at hle
  have hfac : (d : ℕ).factorization q = m + 1 := by
    change (Module.finrank (ZMod p) E).factorization q = m + 1
    rw [hdimE, q.prop.factorization_pow]; simp
  rw [hfac] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

end Witnesses

end FieldTheory.StengleRamificationKrull
