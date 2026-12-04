/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.BrownPeterson.Basic
public import PaperLib.RingTheory.FormalGroup.Landweber

import TauCeti.Algebra.MvPolynomial.Rename

/-!
# Height Ideals, Polynomial Quotients, Primality, and Regularity of $BP_*$

Building on `PaperLib.AlgebraicTopology.HigherKTheoryChromatic.BrownPeterson.Basic`, this module
establishes the modulo-$I_{p, k}^{\mathrm{gen}}$ congruence
$[X^{p^k}]([p]_{F_{BP}}(X)) \equiv (1 - p^{p^k - 1}) v_k \pmod{I_{p, k}^{\mathrm{gen}}}$,
identifies the Landweber height ideals $I_n(F_{BP}, p) = I_{p, n}^{\mathrm{gen}}$ for all
$n \in \mathbb{N}$, constructs the polynomial quotient isomorphisms
$BP_* / I_n(F_{BP}, p) \cong \mathbb{F}_p[v_j : j \ge n]$, and deduces primality, strict
monotonicity, and regularity of both the chromatic generator sequence and the Landweber sequence on
$BP_*$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.BrownPeterson.mvPolyIntLocalQuotSpanEquiv`: polynomial quotient isomorphism
  $\mathbb{Z}_{(p)}[X_j : j \in \sigma] / (p, \{X_j : \neg P(j)\}) \cong \mathbb{F}_p[X_j : P(j)]$.
- `PaperLib.BrownPeterson.brownPetersonQuotientHeightIdealEquiv`: quotient isomorphism
  $BP_* / I_n(F_{BP}, p) \cong \mathbb{F}_p[v_j : j \ge n]$ for $n \ge 1$.
- `PaperLib.BrownPeterson.brownPetersonGenSequence`: chromatic generator sequence
  $[p, v_1, \dots, v_{n-1}]$ in $BP_*$.

## Main results

- `PaperLib.BrownPeterson.coeff_pow_nsmulSeries_brownPetersonFormalGroup_sub_mem_genIdeal`,
  `PaperLib.BrownPeterson.isUnit_one_sub_prime_pow_brownPeterson`,
  `PaperLib.BrownPeterson.heightIdeal_brownPetersonFormalGroup_eq_genIdeal`: Landweber height-ideal
  congruence and identification $I_n(F_{BP}, p) = I_{p, n}^{\mathrm{gen}}$.
- `PaperLib.BrownPeterson.isPrime_heightIdeal_brownPetersonFormalGroup`,
  `PaperLib.BrownPeterson.heightIdeal_brownPetersonFormalGroup_ne_top`,
  `PaperLib.BrownPeterson.X_notMem_heightIdeal_brownPetersonFormalGroup`,
  `PaperLib.BrownPeterson.coeff_pow_nsmulSeries_notMem_heightIdeal_brownPetersonFormalGroup`,
  `PaperLib.BrownPeterson.heightIdeal_brownPetersonFormalGroup_strictMono`: primality,
  non-membership, and strict monotonicity of $BP_*$ height ideals.
- `PaperLib.BrownPeterson.isRegular_brownPetersonGenSequence`,
  `PaperLib.BrownPeterson.isRegular_landweberSequence_brownPetersonFormalGroup`: regularity of the
  chromatic generator sequence and Landweber sequence on $BP_*$.

## References

- E. H. Brown and F. P. Peterson, *A spectrum whose $\mathbb{Z}_p$ cohomology is the algebra of
  reduced $p$th powers*, Topology **5** (1966), 149–154, doi:10.1016/0040-9383(66)90015-2.
- P. S. Landweber, *Invariant regular ideals in Brown-Peterson homology*, Duke Math. J. **42**
  (1975), 499–505, doi:10.1215/s0012-7094-75-04247-7.
- D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*, Bull. Amer.
  Math. Soc. **75** (1969), 1293–1298, doi:10.1090/s0002-9904-1969-12401-8.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea
  Publishing, 2003, doi:10.1090/chel/347.
-/

public section

open BrownPeterson

namespace PaperLib.BrownPeterson

private lemma X_mem_brownPetersonGenIdeal (p : ℕ) [Fact p.Prime] {n : ℕ} (j : ℕ+)
    (hj : (j : ℕ) < n) : MvPolynomial.X j ∈ brownPetersonGenIdeal p n := by
  rw [brownPetersonGenIdeal_def, ite_eq_right (by omega)]
  exact Ideal.subset_span (Or.inr ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩)

private lemma vars_le_of_isWeightedHomogeneous {q : MvPolynomial ℕ+ ℤ} {p k : ℕ} [Fact p.Prime]
    (hq : q.IsWeightedHomogeneous (TauCeti.hazewinkelGenWeight p) (p ^ k - 1)) {j : ℕ+}
    (hj : j ∈ q.vars) : (j : ℕ) ≤ k := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, hd, hjd⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
  have hwt := hq (MvPolynomial.mem_support_iff.mp hd)
  have hdj : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hjd)
  have hle : TauCeti.hazewinkelGenWeight p j ≤ Finsupp.weight (TauCeti.hazewinkelGenWeight p) d :=
    (Nat.le_mul_of_pos_left _ hdj).trans <| by
      rw [Finsupp.weight_apply, Finsupp.sum]
      simpa [smul_eq_mul] using
        Finset.single_le_sum (fun m _ ↦ Nat.zero_le (d m * TauCeti.hazewinkelGenWeight p m)) hjd
  have hwle : p ^ (j : ℕ) - 1 ≤ p ^ k - 1 := by simpa [hwt] using hle
  by_contra! hgt
  have hpow : p ^ k < p ^ (j : ℕ) := Nat.pow_lt_pow_right hp.one_lt hgt
  have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  omega

/-- **Modulo-$I_{p, k}^{\mathrm{gen}}$ congruence for $F_{BP}$**: for every $k \in \mathbb{N}_+$,
$[X^{p^k}]([p]_{F_{BP}}(X)) - (1 - p^{p^k - 1}) v_k \in I_{p, k}^{\mathrm{gen}}$. -/
theorem coeff_pow_nsmulSeries_brownPetersonFormalGroup_sub_mem_genIdeal
    (p : ℕ) [Fact p.Prime] (k : ℕ+) :
    PowerSeries.coeff (p ^ (k : ℕ)) ((brownPetersonFormalGroup p).nsmulSeries p) -
      (1 - (p : BrownPetersonRing p) ^ (p ^ (k : ℕ) - 1)) * MvPolynomial.X k ∈
      brownPetersonGenIdeal p k := by
  -- Step 1: Pull back from the universal integral Hazewinkel FGL and evaluate at `X k` only.
  set q : MvPolynomial ℕ+ ℤ :=
    PowerSeries.coeff (p ^ (k : ℕ))
      ((TauCeti.universalHazewinkelIntegralFormalGroup p).nsmulSeries p)
  have hqw : q.IsWeightedHomogeneous (TauCeti.hazewinkelGenWeight p) (p ^ (k : ℕ) - 1) :=
    TauCeti.isWeightedHomogeneous_coeff_nsmulSeries_universalHazewinkel p p (p ^ (k : ℕ))
  set π : BrownPetersonRing p →ₐ[IntLocalAtPrime p] BrownPetersonRing p :=
    MvPolynomial.aeval fun j : ℕ+ ↦ if j = k then MvPolynomial.X k else 0
  have hπ_eval : PowerSeries.coeff (p ^ (k : ℕ)) ((brownPetersonFormalGroup p).nsmulSeries p) =
      MvPolynomial.eval₂Hom (Int.castRingHom (BrownPetersonRing p)) MvPolynomial.X q := by
    have hmap := (TauCeti.universalHazewinkelIntegralFormalGroup p).coeff_nsmulSeries_map
      (MvPolynomial.eval₂Hom (Int.castRingHom (BrownPetersonRing p)) MvPolynomial.X) p (p ^ (k : ℕ))
    rwa [← TauCeti.hazewinkelIntegralFormalGroup_def, ← brownPetersonFormalGroup_def] at hmap
  have hπ_single :
      π (PowerSeries.coeff (p ^ (k : ℕ)) ((brownPetersonFormalGroup p).nsmulSeries p)) =
      (1 - (p : BrownPetersonRing p) ^ (p ^ (k : ℕ) - 1)) * MvPolynomial.X k := by
    have hmap := (brownPetersonFormalGroup p).coeff_nsmulSeries_map π.toRingHom p (p ^ (k : ℕ))
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
    rw [← hmap, map_brownPetersonFormalGroup]
    have hfun : ((π : BrownPetersonRing p →+* BrownPetersonRing p) ∘
        (MvPolynomial.X : ℕ+ → BrownPetersonRing p)) =
        fun j : ℕ+ ↦ if j = k then (MvPolynomial.X k : BrownPetersonRing p) else 0 := by
      funext j; simp [π]
    rw [hfun, coeff_pow_nsmulSeries_single_hazewinkel]
  -- Step 2: Expand `q` into monomials and reduce termwise modulo `brownPetersonGenIdeal p k`.
  rw [← hπ_single, hπ_eval]
  classical
  have hq_sum :
      MvPolynomial.eval₂Hom (Int.castRingHom (BrownPetersonRing p)) MvPolynomial.X q =
        ∑ d ∈ q.support,
          MvPolynomial.eval₂Hom (Int.castRingHom (BrownPetersonRing p)) MvPolynomial.X
            (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [← q.support_sum_monomial_coeff]
    exact map_sum _ _ _
  rw [hq_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  -- Step 3: Monomials with a variable `< k` lie in the ideal; others depend only on `X k`.
  by_cases hex : ∃ j ∈ d.support, (j : ℕ) < k
  · obtain ⟨j, hj, hjlt⟩ := hex
    have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hjne : j ≠ k := fun hc ↦ hjlt.ne (congrArg PNat.val hc)
    have hπ0 : π (d.prod fun i e ↦ (MvPolynomial.X i : BrownPetersonRing p) ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero hj
        (by rw [map_pow, MvPolynomial.aeval_X, ite_eq_right hjne, zero_pow hdj])
    have hmem_prod : (d.prod fun i e ↦ (MvPolynomial.X i : BrownPetersonRing p) ^ e) ∈
        brownPetersonGenIdeal p k := by
      rw [Finsupp.prod]
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem
        (fun i ↦ (MvPolynomial.X i : BrownPetersonRing p) ^ d i) hj
      rw [hr, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdj), pow_succ]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (X_mem_brownPetersonGenIdeal p j hjlt))
    rw [map_mul, hπ0, mul_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ hmem_prod
  · push Not at hex
    have hπ_id : π (Int.castRingHom (BrownPetersonRing p) (q.coeff d) *
        d.prod fun i e ↦ (MvPolynomial.X i : BrownPetersonRing p) ^ e) =
        Int.castRingHom (BrownPetersonRing p) (q.coeff d) *
          d.prod fun i e ↦ (MvPolynomial.X i : BrownPetersonRing p) ^ e := by
      rw [map_mul, eq_intCast, map_intCast, Finsupp.prod, map_prod]
      congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik_le : (i : ℕ) ≤ k := vars_le_of_isWeightedHomogeneous hqw
        ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)
      have hik : i = k := PNat.eq (le_antisymm hik_le (hex i hi))
      subst hik; simp [π]
    rw [hπ_id, sub_self]; exact Ideal.zero_mem _

/-- For every $k \in \mathbb{N}_+$, $1 - p^{p^k - 1}$ is a unit in `BrownPetersonRing p`. -/
theorem isUnit_one_sub_prime_pow_brownPeterson (p : ℕ) [Fact p.Prime] (k : ℕ+) :
    IsUnit ((1 : BrownPetersonRing p) - (p : BrownPetersonRing p) ^ (p ^ (k : ℕ) - 1)) := by
  have hp : p.Prime := Fact.out
  have h1 : 1 ≤ p ^ (k : ℕ) - 1 :=
    TauCeti.hazewinkelGenWeight_apply p k ▸ TauCeti.hazewinkelGenWeight_pos hp.two_le k
  simpa using (isUnit_sub_pow_in_intLocalAtPrime p h1).map
    (MvPolynomial.C : IntLocalAtPrime p →+* BrownPetersonRing p)

/-- **Identification of Landweber height ideals in $BP_*$**: for every $n \in \mathbb{N}$,
$I_n(F_{BP}, p) = I_{p, n}^{\mathrm{gen}}$. -/
@[simp, grind =]
theorem heightIdeal_brownPetersonFormalGroup_eq_genIdeal (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (brownPetersonFormalGroup p).heightIdeal p n = brownPetersonGenIdeal p n := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => rw [(brownPetersonFormalGroup p).heightIdeal_zero, brownPetersonGenIdeal_zero]
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [(brownPetersonFormalGroup p).heightIdeal_one hp, brownPetersonGenIdeal_one]
    · let kP : ℕ+ := ⟨k, hk⟩
      have hsub := coeff_pow_nsmulSeries_brownPetersonFormalGroup_sub_mem_genIdeal p kP
      change PowerSeries.coeff (p ^ k) ((brownPetersonFormalGroup p).nsmulSeries p) -
          (1 - (p : BrownPetersonRing p) ^ (p ^ k - 1)) * MvPolynomial.X kP ∈
        brownPetersonGenIdeal p k at hsub
      rw [← ih] at hsub
      have hneg : (1 - (p : BrownPetersonRing p) ^ (p ^ k - 1)) * MvPolynomial.X kP -
          PowerSeries.coeff (p ^ k) ((brownPetersonFormalGroup p).nsmulSeries p) ∈
          (brownPetersonFormalGroup p).heightIdeal p k := by simpa using Submodule.neg_mem _ hsub
      rw [(brownPetersonFormalGroup p).heightIdeal_succ_eq_sup_of_sub_mem hp hneg, ih,
        brownPetersonGenIdeal_succ p hk]
      congr 1
      exact Ideal.span_singleton_mul_left_unit (isUnit_one_sub_prime_pow_brownPeterson p kP)
        (MvPolynomial.X kP)

/-- Quotienting `MvPolynomial σ (IntLocalAtPrime p)` by `p` and the variables outside `P` yields
`MvPolynomial {j : σ // P j} (ZMod p)`. -/
noncomputable def mvPolyIntLocalQuotSpanEquiv (p : ℕ) [Fact p.Prime] {σ : Type*}
    (P : σ → Prop) :
    (MvPolynomial σ (IntLocalAtPrime p) ⧸
      Ideal.span ({(p : MvPolynomial σ (IntLocalAtPrime p))} ∪
        (fun i : {j : σ // ¬ P j} ↦ MvPolynomial.X i.1) '' Set.univ)) ≃+*
      MvPolynomial {j : σ // P j} (ZMod p) := by
  -- Step 1: Forward map reducing coefficients mod `p` and killing variables outside `P`.
  set I : Ideal (MvPolynomial σ (IntLocalAtPrime p)) :=
    Ideal.span ({(p : MvPolynomial σ (IntLocalAtPrime p))} ∪
      (fun i : {j : σ // ¬ P j} ↦ MvPolynomial.X i.1) '' Set.univ)
  let toRemaining : MvPolynomial σ (IntLocalAtPrime p) →+* MvPolynomial {j : σ // P j} (ZMod p) :=
    (MvPolynomial.killCompl (R := ZMod p)
      (f := (Subtype.val : {j : σ // P j} → σ)) Subtype.val_injective).toRingHom.comp
      (MvPolynomial.map (intLocalAtPrimeToZMod p))
  have hker : ∀ f ∈ I, toRemaining f = 0 := by
    suffices I ≤ RingHom.ker toRemaining from fun _ hf ↦ this hf
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨⟨j, hj⟩, -, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change MvPolynomial.killCompl Subtype.val_injective
        (MvPolynomial.map (intLocalAtPrimeToZMod p) (MvPolynomial.C (p : IntLocalAtPrime p))) = 0
      rw [MvPolynomial.map_C, intLocalAtPrimeToZMod_prime, map_zero, map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.map_X]
      exact MvPolynomial.killCompl_X_of_notMem_range Subtype.val_injective fun ⟨s, hs⟩ ↦
        hj (by simpa [hs] using s.2)
  -- Step 2: Inverse map lifting `ZMod p` and surviving variables into the quotient.
  let zmodToQuot : ZMod p →+* MvPolynomial σ (IntLocalAtPrime p) ⧸ I :=
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ)})
      ((Ideal.Quotient.mk I).comp (Int.castRingHom _)) <| by
      intro a ha; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [RingHom.comp_apply, map_mul, eq_intCast, Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))).comp
      (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let fromRemaining :
      MvPolynomial {j : σ // P j} (ZMod p) →+* MvPolynomial σ (IntLocalAtPrime p) ⧸ I :=
    MvPolynomial.eval₂Hom zmodToQuot fun s ↦ Ideal.Quotient.mk I (MvPolynomial.X s.1)
  have hfC : ∀ a : ℤ, fromRemaining (MvPolynomial.C (a : ZMod p)) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap ℤ (IntLocalAtPrime p) a)) := fun a ↦ by
    have hsymm : (Int.quotientSpanNatEquivZMod p).symm (a : ZMod p) =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) a :=
      RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_castRingHom p) a
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hsymm, Ideal.Quotient.lift_mk, RingHom.comp_apply, eq_intCast]
    congr 1
    have hc1 : algebraMap ℤ (IntLocalAtPrime p) a = (a : IntLocalAtPrime p) :=
      map_intCast (algebraMap ℤ (IntLocalAtPrime p)) a
    rw [hc1, map_intCast]
  have hconst : ((fromRemaining.comp (Ideal.Quotient.lift I toRemaining hker)).comp
      (Ideal.Quotient.mk I)).comp (MvPolynomial.C (R := IntLocalAtPrime p) (σ := σ)) =
      (Ideal.Quotient.mk I).comp (MvPolynomial.C (R := IntLocalAtPrime p) (σ := σ)) := by
    refine IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, toRemaining, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.map_C, intLocalAtPrimeToZMod_algebraMap]
    exact (congrArg fromRemaining (MvPolynomial.killCompl_C Subtype.val_injective (a : ZMod p))
      ).trans (hfC a)
  -- Step 3: Verify two-sided inverses on constants and polynomial generators.
  refine RingEquiv.ofRingHom (Ideal.Quotient.lift I toRemaining hker) fromRemaining
    (MvPolynomial.ringHom_ext
      (fun c ↦ by
        obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
        rw [RingHom.comp_apply, RingHom.id_apply]
        change (Ideal.Quotient.lift I toRemaining hker)
            (fromRemaining (MvPolynomial.C (a : ZMod p))) = MvPolynomial.C (a : ZMod p)
        rw [hfC a, Ideal.Quotient.lift_mk]
        change MvPolynomial.killCompl Subtype.val_injective
          (MvPolynomial.map (intLocalAtPrimeToZMod p)
            (MvPolynomial.C (algebraMap ℤ (IntLocalAtPrime p) a))) = MvPolynomial.C (a : ZMod p)
        rw [MvPolynomial.map_C, intLocalAtPrimeToZMod_algebraMap, MvPolynomial.killCompl_C])
      (fun s ↦ by
        simp only [RingHom.comp_apply, fromRemaining, MvPolynomial.eval₂Hom_X',
          Ideal.Quotient.lift_mk, toRemaining, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, RingHom.id_apply]
        simpa using MvPolynomial.killCompl_rename_app (R := ZMod p)
          (f := (Subtype.val : {j : σ // P j} → σ)) Subtype.val_injective (MvPolynomial.X s)))
    (Ideal.Quotient.ringHom_ext <| MvPolynomial.ringHom_ext (fun r ↦ RingHom.congr_fun hconst r)
      (fun j ↦ by
        classical
        by_cases hj : P j
        · let s : {i : σ // P i} := ⟨j, hj⟩
          have hkill : MvPolynomial.killCompl (R := ZMod p)
              (f := (Subtype.val : {i : σ // P i} → σ)) Subtype.val_injective
              (MvPolynomial.X j) = MvPolynomial.X s := by
            simpa [s] using MvPolynomial.killCompl_rename_app (R := ZMod p)
              (f := (Subtype.val : {i : σ // P i} → σ)) Subtype.val_injective (MvPolynomial.X s)
          simp [toRemaining, fromRemaining, hkill, s]
        · have hnot : j ∉ Set.range (Subtype.val : {i : σ // P i} → σ) := by
            rintro ⟨s, rfl⟩; exact hj s.2
          have hkill := MvPolynomial.killCompl_X_of_notMem_range (R := ZMod p)
            Subtype.val_injective hnot
          have hmem : MvPolynomial.X j ∈ I :=
            Ideal.subset_span (Or.inr ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩)
          simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.id_apply]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
          change fromRemaining (MvPolynomial.killCompl Subtype.val_injective
            (MvPolynomial.map (intLocalAtPrimeToZMod p) (MvPolynomial.X j))) = 0
          rw [MvPolynomial.map_X, hkill, map_zero]))

/-- Evaluation of `mvPolyIntLocalQuotSpanEquiv p P` on a surviving variable `X s`. -/
theorem mvPolyIntLocalQuotSpanEquiv_mk_X_of_pos (p : ℕ) [Fact p.Prime] {σ : Type*}
    (P : σ → Prop) (s : {j : σ // P j}) :
    mvPolyIntLocalQuotSpanEquiv p P
        (Ideal.Quotient.mk
          (Ideal.span ({(p : MvPolynomial σ (IntLocalAtPrime p))} ∪
            (fun i : {j : σ // ¬ P j} ↦ MvPolynomial.X i.1) '' Set.univ))
          (MvPolynomial.X s.1)) = MvPolynomial.X s := by
  rw [mvPolyIntLocalQuotSpanEquiv]
  change (MvPolynomial.killCompl (R := ZMod p)
    (f := (Subtype.val : {j : σ // P j} → σ)) Subtype.val_injective)
      (MvPolynomial.map (intLocalAtPrimeToZMod p) (MvPolynomial.X s.1)) = MvPolynomial.X s
  rw [MvPolynomial.map_X]
  simpa using MvPolynomial.killCompl_rename_app (R := ZMod p)
    (f := (Subtype.val : {j : σ // P j} → σ)) Subtype.val_injective (MvPolynomial.X s)

/-- **Polynomial quotient isomorphism for $BP_*$**: for every $n \ge 1$,
$BP_* / I_n(F_{BP}, p) \cong \mathbb{F}_p[v_j : j \ge n]$. -/
noncomputable def brownPetersonQuotientHeightIdealEquiv (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    (BrownPetersonRing p ⧸ (brownPetersonFormalGroup p).heightIdeal p n) ≃+*
      MvPolynomial {j : ℕ+ // n ≤ (j : ℕ)} (ZMod p) := by
  have heq : (brownPetersonFormalGroup p).heightIdeal p n =
      Ideal.span ({(p : BrownPetersonRing p)} ∪
        (fun i : {j : ℕ+ // ¬ n ≤ (j : ℕ)} ↦ MvPolynomial.X i.1) '' Set.univ) := by
    rw [heightIdeal_brownPetersonFormalGroup_eq_genIdeal, brownPetersonGenIdeal_def,
      ite_eq_right (by omega)]
    congr 2; ext f; simp only [Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨⟨j, hj⟩, hf⟩ ↦ ⟨⟨j, not_le.mpr hj⟩, hf⟩,
      fun ⟨⟨j, hj⟩, hf⟩ ↦ ⟨⟨j, not_le.mp hj⟩, hf⟩⟩
  exact (Ideal.quotEquivOfEq heq).trans (mvPolyIntLocalQuotSpanEquiv p fun j : ℕ+ ↦ n ≤ (j : ℕ))

/-- Evaluation of `brownPetersonQuotientHeightIdealEquiv p hn` on the quotient class of a
surviving generator `MvPolynomial.X s.1` ($n \le s$). -/
@[simp, grind =]
theorem brownPetersonQuotientHeightIdealEquiv_mk_X_of_ge (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (s : {j : ℕ+ // n ≤ (j : ℕ)}) :
    brownPetersonQuotientHeightIdealEquiv p hn
        (Ideal.Quotient.mk ((brownPetersonFormalGroup p).heightIdeal p n) (MvPolynomial.X s.1)) =
      MvPolynomial.X s := by
  rw [brownPetersonQuotientHeightIdealEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    mvPolyIntLocalQuotSpanEquiv_mk_X_of_pos]

/-- Evaluation of `(brownPetersonQuotientHeightIdealEquiv p hn).symm` on a polynomial generator
`MvPolynomial.X s` ($n \le s$). -/
@[simp, grind =]
theorem brownPetersonQuotientHeightIdealEquiv_symm_X (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (s : {j : ℕ+ // n ≤ (j : ℕ)}) :
    (brownPetersonQuotientHeightIdealEquiv p hn).symm (MvPolynomial.X s) =
      Ideal.Quotient.mk ((brownPetersonFormalGroup p).heightIdeal p n) (MvPolynomial.X s.1) := by
  apply (brownPetersonQuotientHeightIdealEquiv p hn).injective
  rw [RingEquiv.apply_symm_apply, brownPetersonQuotientHeightIdealEquiv_mk_X_of_ge]

/-- **Primality of $BP_*$ height ideals**: $I_n(F_{BP}, p)$ is prime in $BP_*$ for all
$n \in \mathbb{N}$. -/
theorem isPrime_heightIdeal_brownPetersonFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((brownPetersonFormalGroup p).heightIdeal p n).IsPrime := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [(brownPetersonFormalGroup p).heightIdeal_zero]
    exact ⟨bot_ne_top, fun {a b} hab ↦ by simpa [Ideal.mem_bot] using hab⟩
  · have : IsDomain (BrownPetersonRing p ⧸ (brownPetersonFormalGroup p).heightIdeal p n) :=
      (brownPetersonQuotientHeightIdealEquiv p hn).toMulEquiv.isDomain _
    exact (Ideal.Quotient.isDomain_iff_prime
      ((brownPetersonFormalGroup p).heightIdeal p n)).mp inferInstance

/-- Every height ideal $I_n(F_{BP}, p)$ is a proper ideal of $BP_*$. -/
theorem heightIdeal_brownPetersonFormalGroup_ne_top (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (brownPetersonFormalGroup p).heightIdeal p n ≠ ⊤ :=
  (isPrime_heightIdeal_brownPetersonFormalGroup p n).ne_top

/-- For every $k \in \mathbb{N}_+$, $v_k = X_k \notin I_k(F_{BP}, p)$. -/
theorem X_notMem_heightIdeal_brownPetersonFormalGroup (p : ℕ) [Fact p.Prime] (k : ℕ+) :
    MvPolynomial.X k ∉ (brownPetersonFormalGroup p).heightIdeal p k := by
  intro hmem
  let s : {j : ℕ+ // (k : ℕ) ≤ (j : ℕ)} := ⟨k, le_rfl⟩
  have hX := brownPetersonQuotientHeightIdealEquiv_mk_X_of_ge p k.pos s
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero] at hX
  exact MvPolynomial.X_ne_zero s hX.symm

/-- For every $n \in \mathbb{N}$, $[X^{p^n}]([p]_{F_{BP}}(X)) \notin I_n(F_{BP}, p)$. -/
theorem coeff_pow_nsmulSeries_notMem_heightIdeal_brownPetersonFormalGroup
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.coeff (p ^ n) ((brownPetersonFormalGroup p).nsmulSeries p) ∉
      (brownPetersonFormalGroup p).heightIdeal p n := by
  have hp : p.Prime := Fact.out
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero, (brownPetersonFormalGroup p).coeff_one_nsmulSeries,
      (brownPetersonFormalGroup p).heightIdeal_zero, Ideal.mem_bot, Nat.cast_eq_zero]
    exact hp.ne_zero
  · let nP : ℕ+ := ⟨n, hn⟩
    intro hmem
    have hcong := coeff_pow_nsmulSeries_brownPetersonFormalGroup_sub_mem_genIdeal p nP
    change PowerSeries.coeff (p ^ n) ((brownPetersonFormalGroup p).nsmulSeries p) -
        (1 - (p : BrownPetersonRing p) ^ (p ^ n - 1)) * MvPolynomial.X nP ∈
      brownPetersonGenIdeal p n at hcong
    rw [← heightIdeal_brownPetersonFormalGroup_eq_genIdeal] at hcong
    have hprod_mem : (1 - (p : BrownPetersonRing p) ^ (p ^ n - 1)) * MvPolynomial.X nP ∈
        (brownPetersonFormalGroup p).heightIdeal p n := by
      have hsub := Ideal.sub_mem _ hmem hcong; rwa [sub_sub_cancel] at hsub
    obtain ⟨u, hu⟩ := isUnit_one_sub_prime_pow_brownPeterson p nP
    change (u : BrownPetersonRing p) = 1 - (p : BrownPetersonRing p) ^ (p ^ n - 1) at hu
    have hX_mem : MvPolynomial.X nP ∈ (brownPetersonFormalGroup p).heightIdeal p n := by
      have hmul := Ideal.mul_mem_left _ (↑u⁻¹ : BrownPetersonRing p) hprod_mem
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact X_notMem_heightIdeal_brownPetersonFormalGroup p nP hX_mem

/-- **Strict monotonicity of chromatic height ideals**:
$I_0(F_{BP}, p) \subsetneq I_1(F_{BP}, p) \subsetneq I_2(F_{BP}, p) \subsetneq \cdots$. -/
theorem heightIdeal_brownPetersonFormalGroup_strictMono (p : ℕ) [Fact p.Prime] :
    StrictMono ((brownPetersonFormalGroup p).heightIdeal p) := by
  have hp : p.Prime := Fact.out
  refine strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_ne ((brownPetersonFormalGroup p).heightIdeal_mono n.le_succ) fun heq ↦ ?_
  exact coeff_pow_nsmulSeries_notMem_heightIdeal_brownPetersonFormalGroup p n
    (heq ▸ FormalGroup.coeff_nsmulSeries_mem_heightIdeal
      (Nat.pow_lt_pow_right hp.one_lt n.lt_succ_self))

/-- The **chromatic generator sequence** `[p, v₁, …, v_{n - 1}]` of length $n$ in $BP_*$. -/
noncomputable def brownPetersonGenSequence (p : ℕ) [Fact p.Prime] (n : ℕ) :
    List (BrownPetersonRing p) :=
  List.ofFn fun k : Fin n ↦
    if hk : (k : ℕ) = 0 then (p : BrownPetersonRing p)
    else MvPolynomial.X ⟨k, Nat.pos_of_ne_zero hk⟩

/-- Unfold `PaperLib.BrownPeterson.brownPetersonGenSequence`. -/
theorem brownPetersonGenSequence_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    brownPetersonGenSequence p n =
      List.ofFn fun k : Fin n ↦
        if hk : (k : ℕ) = 0 then (p : BrownPetersonRing p)
        else MvPolynomial.X ⟨k, Nat.pos_of_ne_zero hk⟩ := by rw [brownPetersonGenSequence]

/-- The chromatic generator sequence `brownPetersonGenSequence p n` has length `n`. -/
@[simp, grind =]
theorem length_brownPetersonGenSequence (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (brownPetersonGenSequence p n).length = n := by simp [brownPetersonGenSequence_def]

/-- Taking the first `k` terms of `brownPetersonGenSequence p n` yields
`brownPetersonGenSequence p (min k n)`. -/
@[simp, grind =]
theorem take_brownPetersonGenSequence (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (brownPetersonGenSequence p n).take k = brownPetersonGenSequence p (min k n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [brownPetersonGenSequence_def]

private lemma span_brownPetersonGenSequence_eq_genIdeal (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Ideal.ofList (brownPetersonGenSequence p n) = brownPetersonGenIdeal p n := by
  induction n with
  | zero => simp [brownPetersonGenSequence_def]
  | succ k ih =>
    have hsucc : brownPetersonGenSequence p (k + 1) =
        brownPetersonGenSequence p k ++
          [if hk : k = 0 then (p : BrownPetersonRing p)
            else MvPolynomial.X ⟨k, Nat.pos_of_ne_zero hk⟩] := by
      rw [brownPetersonGenSequence_def, brownPetersonGenSequence_def, List.ofFn_succ',
        List.concat_eq_append]; rfl
    rw [hsucc, Ideal.ofList_append, ih]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [brownPetersonGenIdeal_succ p hk, dite_eq_right hk.ne']; simp

/-- **Regularity of the chromatic generator sequence**: `[p, v₁, …, v_{n - 1}]` is a regular
sequence on $BP_*$ for all $n \in \mathbb{N}$. -/
theorem isRegular_brownPetersonGenSequence (p : ℕ) [Fact p.Prime] (n : ℕ) :
    RingTheory.Sequence.IsRegular (BrownPetersonRing p) (brownPetersonGenSequence p n) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨fun k hk ↦ ?_⟩, ?_⟩
  · rw [length_brownPetersonGenSequence] at hk
    rw [take_brownPetersonGenSequence, Nat.min_eq_left hk.le,
      span_brownPetersonGenSequence_eq_genIdeal,
      ← heightIdeal_brownPetersonFormalGroup_eq_genIdeal, Ideal.smul_eq_mul, Ideal.mul_top]
    set I := (brownPetersonFormalGroup p).heightIdeal p k
    have : I.IsPrime := isPrime_heightIdeal_brownPetersonFormalGroup p k
    have hget : (brownPetersonGenSequence p n)[k] =
        if hk0 : k = 0 then (p : BrownPetersonRing p)
        else MvPolynomial.X ⟨k, Nat.pos_of_ne_zero hk0⟩ := by simp [brownPetersonGenSequence_def]
    rw [hget]
    have hne : Ideal.Quotient.mk I
        (if hk0 : k = 0 then (p : BrownPetersonRing p)
          else MvPolynomial.X ⟨k, Nat.pos_of_ne_zero hk0⟩) ≠ 0 := by
      split_ifs with hk0
      · subst hk0; intro h0
        have hp_mem : (p : BrownPetersonRing p) ∈ (brownPetersonFormalGroup p).heightIdeal p 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mp h0
        rw [FormalGroup.heightIdeal_zero, Ideal.mem_bot, Nat.cast_eq_zero] at hp_mem
        exact hp.ne_zero hp_mem
      · exact fun h0 ↦ X_notMem_heightIdeal_brownPetersonFormalGroup p
          ⟨k, Nat.pos_of_ne_zero hk0⟩ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact fun _ _ hxy ↦ mul_right_injective₀ hne
      (by simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy)
  · rw [span_brownPetersonGenSequence_eq_genIdeal,
      ← heightIdeal_brownPetersonFormalGroup_eq_genIdeal, Ideal.smul_eq_mul, Ideal.mul_top]
    exact (heightIdeal_brownPetersonFormalGroup_ne_top p n).symm

/-- **Regularity of the Landweber sequence on $BP_*$** for all $n \in \mathbb{N}$. -/
theorem isRegular_landweberSequence_brownPetersonFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ) :
    RingTheory.Sequence.IsRegular (BrownPetersonRing p)
      ((brownPetersonFormalGroup p).landweberSequence p n) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨fun k hk ↦ ?_⟩, ?_⟩
  · rw [FormalGroup.length_landweberSequence] at hk
    rw [FormalGroup.getElem_landweberSequence, FormalGroup.take_landweberSequence,
      Nat.min_eq_left hk.le,
      FormalGroup.span_landweberSequence_eq_heightIdeal (brownPetersonFormalGroup p) hp k,
      Ideal.smul_eq_mul, Ideal.mul_top]
    set I := (brownPetersonFormalGroup p).heightIdeal p k
    have : I.IsPrime := isPrime_heightIdeal_brownPetersonFormalGroup p k
    have hne : Ideal.Quotient.mk I
        (PowerSeries.coeff (p ^ k) ((brownPetersonFormalGroup p).nsmulSeries p)) ≠ 0 :=
      fun h0 ↦ coeff_pow_nsmulSeries_notMem_heightIdeal_brownPetersonFormalGroup p k
        (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact fun _ _ hxy ↦ mul_right_injective₀ hne
      (by simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy)
  · rw [FormalGroup.span_landweberSequence_eq_heightIdeal (brownPetersonFormalGroup p) hp n,
      Ideal.smul_eq_mul, Ideal.mul_top]
    exact (heightIdeal_brownPetersonFormalGroup_ne_top p n).symm

end PaperLib.BrownPeterson
