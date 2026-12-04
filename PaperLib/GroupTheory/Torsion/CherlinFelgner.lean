/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Torsion.CoHopfian
public import PaperLib.GroupTheory.Torsion.DisjointFamily
public import PaperLib.GroupTheory.Torsion.DivisibleStructure

import PaperLib.GroupTheory.Torsion.Homocyclic
import Mathlib.Data.DFinsupp.Encodable

/-!
# Cherlin–Felgner Model Groups and Beaumont's Co-Hopfian Criterion

This module (`namespace PaperLib.GroupTheory.Torsion`) develops co-Hopficity characterizations and
$p$-socle disjoint-family rank bounds on homocyclic, Prüfer, and rational direct sums, defines the
periodic and general Cherlin–Felgner model groups together with component-wise non-co-Hopfian
multiplicity profiles, and proves Beaumont's co-Hopfian criterion as well as the existence of
countably infinite disjoint families of every nontrivial extended element order. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.Torsion.CherlinFelgnerPrimary`,
  `PaperLib.GroupTheory.Torsion.CherlinFelgnerPeriodic`,
  `PaperLib.GroupTheory.Torsion.CherlinFelgnerGroup`: Cherlin–Felgner primary summands
  $C_p(e, \iota_p)$, periodic model groups $C_{\mathrm{per}}(\mu, \iota)$, and general model
  groups $C(\mu, \iota, \iota_0)$.
* `PaperLib.GroupTheory.Torsion.cherlinFelgnerPrimaryCongr`,
  `PaperLib.GroupTheory.Torsion.cherlinFelgnerPeriodicCongr`,
  `PaperLib.GroupTheory.Torsion.cherlinFelgnerGroupCongr`,
  `PaperLib.GroupTheory.Torsion.cherlinFelgnerPeriodicEquivGroupEmpty`,
  `PaperLib.GroupTheory.Torsion.divisibleEquivCherlinFelgner`: coordinatewise reindexing
  isomorphisms, empty rational-index identification, and canonical specialization for divisible
  abelian groups.
* `PaperLib.GroupTheory.Torsion.IsCompNonCoHopfianPeriodic`,
  `PaperLib.GroupTheory.Torsion.IsCompNonCoHopfian`: component-wise non-co-Hopfian multiplicity
  profiles.
* `PaperLib.GroupTheory.Torsion.cherlinFelgnerPrimaryToPrimaryComponent`,
  `PaperLib.GroupTheory.Torsion.cherlinFelgnerPrimaryEquivPrimaryComponent`: canonical primary
  component inclusion and isomorphism
  $C_p(\mu_p, \iota_p) \simeq^+ C(\mu, \iota, \iota_0)[p^\infty]$.

## Main results

* `PaperLib.GroupTheory.Torsion.not_isCoHopfian_directSum_of_infinite`,
  `PaperLib.GroupTheory.Torsion.isCoHopfian_directSum_zmod_prime_pow_iff`,
  `PaperLib.GroupTheory.Torsion.isCoHopfian_directSum_pruferGroup_iff`,
  `PaperLib.GroupTheory.Torsion.isCoHopfian_directSum_rat_iff`,
  `PaperLib.GroupTheory.Torsion.addOrderSet_univ_directSum_pruferGroup`: co-Hopficity
  characterizations for direct sums and order sets of Prüfer direct sums.
* `PaperLib.GroupTheory.Torsion.IsDisjointFamily.exists_linearIndependent_pSocle`,
  `PaperLib.GroupTheory.Torsion.IsDisjointFamily.natCard_le_finrank_pSocle`,
  `PaperLib.GroupTheory.Torsion.finrank_pSocle_directSum_zmod_prime_pow`,
  `PaperLib.GroupTheory.Torsion.finrank_pSocle_directSum_pruferGroup`,
  `PaperLib.GroupTheory.Torsion.IsDisjointFamily.natCard_le_directSum_zmod_prime_pow`,
  `PaperLib.GroupTheory.Torsion.IsDisjointFamily.natCard_le_directSum_pruferGroup`,
  `PaperLib.GroupTheory.Torsion.exists_disjointFamily_directSum_zmod_prime_pow`,
  `PaperLib.GroupTheory.Torsion.exists_disjointFamily_directSum_pruferGroup`,
  `PaperLib.GroupTheory.Torsion.exists_disjointFamily_directSum_rat`: $p$-socle disjoint-family
  rank bounds and infinite disjoint families of prescribed order.
* `PaperLib.GroupTheory.Torsion.isCoHopfian_cherlinFelgnerPeriodic_iff`,
  `PaperLib.GroupTheory.Torsion.isCoHopfian_cherlinFelgnerGroup_iff`,
  `PaperLib.GroupTheory.Torsion.isCompNonCoHopfian_iff_primaryComponent`,
  `PaperLib.GroupTheory.Torsion.exists_disjointFamily_cherlinFelgnerPeriodic`,
  `PaperLib.GroupTheory.Torsion.exists_disjointFamily_cherlinFelgnerGroup`: Beaumont's co-Hopfian
  criterion and countably infinite disjoint families of arbitrary nontrivial extended order.

## References

* L. Fuchs, *Infinite Abelian Groups, Vol. I*, Pure and Applied Mathematics 36, Academic Press,
  New York–London, 1970, Chs. III–V.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. I, Sections 8–10, and Ch. III, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Ch. 3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

Cherlin-Felgner group, Beaumont criterion, co-Hopfian group, Prufer group, homocyclic group,
p-socle, disjoint family
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open scoped DirectSum

namespace PaperLib.GroupTheory.Torsion

universe u v w

/-! ### Co-Hopficity, Order Sets, and $p$-Socle Rank Bounds on Primary and Rational Direct Sums -/

section PrimaryAndRatDirectSums

private lemma mem_pSocle_directSum_apply {ι A : Type*} [AddCommGroup A] {p : ℕ}
    {x : ⨁ _ : ι, A} (hx : x ∈ AddCommGroup.pSocle (⨁ _ : ι, A) p) (i : ι) :
    x i ∈ AddCommGroup.pSocle A p := by
  rw [AddCommGroup.mem_pSocle_iff]
  have hi := DFunLike.congr_fun (AddCommGroup.mem_pSocle_iff.mp hx) i
  rwa [DFinsupp.nsmul_apply, DFinsupp.zero_apply] at hi

private lemma ne_zero_of_addOrderOf_eq_prime_pow {G : Type*} [AddMonoid G] {a : G} {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hord : addOrderOf a = p ^ k) : a ≠ 0 := by
  intro h0
  rw [h0, addOrderOf_zero] at hord
  have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  omega

private theorem nontrivial_directSum_iff {ι A : Type*} [AddCommMonoid A] [Nontrivial A] :
    Nontrivial (⨁ _ : ι, A) ↔ Nonempty ι := by
  classical
  refine ⟨fun hnt ↦ ?_, fun ⟨i⟩ ↦ ?_⟩
  · by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact @not_subsingleton (⨁ _ : ι, A) hnt inferInstance
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    exact ⟨0, DirectSum.of (fun _ : ι ↦ A) i a,
      fun h ↦ ha (DirectSum.of_injective i (h.symm.trans (map_zero _).symm))⟩

/-- A direct sum $\bigoplus_{i \in \iota} M_i$ of torsion-free additive commutative monoids is
torsion-free (`IsAddTorsionFree`; scoped in `PaperLib.GroupTheory.Torsion`). -/
scoped instance instIsAddTorsionFreeDirectSum {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, IsAddTorsionFree (M i)] :
    IsAddTorsionFree (⨁ i, M i) where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn x y _ hxy :=
    DFinsupp.ext fun i ↦ eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all (x i) (y i)) <| by
      have hi := DFunLike.congr_fun hxy i
      rwa [DFinsupp.nsmul_apply, DFinsupp.nsmul_apply] at hi

/-- For any infinite index type $\iota$ and nontrivial additive commutative group $A$,
$\bigoplus_{i \in \iota} A$ is not co-Hopfian. -/
theorem not_isCoHopfian_directSum_of_infinite {ι A : Type*} [Infinite ι]
    [AddCommGroup A] [Nontrivial A] : ¬ AddGroup.IsCoHopfian (⨁ _ : ι, A) := by
  classical
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let p : ι → Prop := fun i ↦ i ∈ Set.range emb
  let eIdx : (ℕ ⊕ Subtype (fun i ↦ ¬ p i)) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (.refl _)).trans (Equiv.sumCompl p)
  let eSplit : (⨁ _ : ι, A) ≃+ (⨁ _ : ℕ, A) × (Subtype (fun i ↦ ¬ p i) →₀ A) :=
    (finsuppLEquivDirectSum ℤ A ι).symm.toAddEquiv.trans
      (((Finsupp.domLCongr (R := ℤ) (M := A) eIdx.symm).toAddEquiv.trans
        Finsupp.sumFinsuppAddEquivProdFinsupp).trans
        (AddEquiv.prodCongr (finsuppLEquivDirectSum ℤ A ℕ).toAddEquiv (.refl _)))
  exact fun hG ↦ AddGroup.not_isCoHopfian_directSum_nat A
    (((AddGroup.isCoHopfian_congr eSplit).mp hG).of_prod_left)

/-- For prime $p$, $\bigoplus_{i \in \iota} \mathbb{Z}(p^\infty)$ is an additive $p$-group. -/
theorem isAddPGroup_directSum_pruferGroup (ι : Type*) {p : ℕ} (hp : p.Prime) :
    IsAddPGroup p (⨁ _ : ι, Rat.PruferGroup p) := by
  classical
  intro c
  choose k hk using fun i ↦ Rat.PruferGroup.exists_pow_smul_eq_zero hp (c i)
  refine ⟨c.support.sup k, DFinsupp.ext fun i ↦ ?_⟩
  rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ c.support
  · obtain ⟨d, hd⟩ := pow_dvd_pow p (Finset.le_sup hi)
    rw [hd, mul_comm, mul_nsmul', hk i, smul_zero]
  · rw [not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hi), smul_zero]

/-- $\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ ($p$ prime, $m \ge 1$) is co-Hopfian iff
$\iota$ is finite. -/
theorem isCoHopfian_directSum_zmod_prime_pow_iff {ι : Type*} {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) :
    AddGroup.IsCoHopfian (⨁ _ : ι, ZMod (p ^ m)) ↔ Finite ι := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    have : Fact (1 < p ^ m) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    exact not_isCoHopfian_directSum_of_infinite h
  · classical
    cases nonempty_fintype ι
    have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
    have : Finite (⨁ _ : ι, ZMod (p ^ m)) := Finite.of_equiv _
      (DirectSum.linearEquivFunOnFintype (ZMod (p ^ m)) ι (fun _ ↦ ZMod (p ^ m))).symm.toEquiv
    infer_instance

private lemma finite_pSocle_pruferGroup {p : ℕ} (hp : p.Prime) :
    Finite (AddCommGroup.pSocle (Rat.PruferGroup p) p) := by
  rw [Rat.PruferGroup.pSocle_eq_zmultiples hp]
  refine Finite.of_surjective
    (fun r : Fin p ↦ (⟨r.val • Rat.pruferGen p 1,
      (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) r.val⟩ :
        AddSubgroup.zmultiples (Rat.pruferGen p 1))) fun ⟨_, m, hm⟩ ↦ ?_
  subst hm
  have hr0 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨⟨(m % (p : ℤ)).toNat,
    (Int.toNat_lt hr0).mpr (Int.emod_lt_of_pos m (Nat.cast_pos.mpr hp.pos))⟩, Subtype.ext ?_⟩
  have hp1 : p • Rat.pruferGen p 1 = 0 := by simpa using Rat.pow_nsmul_pruferGen p 1
  calc (m % (p : ℤ)).toNat • Rat.pruferGen p 1
      = (m % (p : ℤ) + (p : ℤ) * (m / (p : ℤ))) • Rat.pruferGen p 1 := by
        rw [add_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul, hp1, zsmul_zero, add_zero,
          ← natCast_zsmul, Int.toNat_of_nonneg hr0]
    _ = m • Rat.pruferGen p 1 := by rw [Int.emod_add_mul_ediv]

/-- $\bigoplus_i \mathbb{Z}(p^\infty)$ ($p$ prime) is co-Hopfian iff $\iota$ is finite. -/
theorem isCoHopfian_directSum_pruferGroup_iff {ι : Type*} {p : ℕ} (hp : p.Prime) :
    AddGroup.IsCoHopfian (⨁ _ : ι, Rat.PruferGroup p) ↔ Finite ι := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    have : Nontrivial (Rat.PruferGroup p) := Rat.PruferGroup.nontrivial hp
    exact not_isCoHopfian_directSum_of_infinite h
  · -- Step 1: Split `P = im(f) ⊕ K` using divisibility of `im(f)`.
    let _ : Fact p.Prime := ⟨hp⟩
    let P := ⨁ _ : ι, Rat.PruferGroup p
    refine ⟨fun f hf ↦ ?_⟩
    have : PaperLib.AddCommGroup.IsDivisible f.range := (PaperLib.AddCommGroup.isDivisible_congr
      (AddEquiv.ofBijective f.rangeRestrict ⟨fun _ _ hxy ↦ hf (congrArg Subtype.val hxy),
        f.rangeRestrict_surjective⟩)).mp inferInstance
    let K : AddSubgroup P := (AddSubgroup.divisibleRetraction f.range).ker
    have hcompl : IsCompl f.range K := AddSubgroup.isCompl_ker_divisibleRetraction f.range
    -- Step 2: `f` restricts to a bijection on the finite `p`-socle `P[p]`.
    let fSoc : AddCommGroup.pSocle P p → AddCommGroup.pSocle P p := fun x ↦
      ⟨f x.val, by rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
        AddCommGroup.mem_pSocle_iff.mp x.prop, map_zero]⟩
    have : Finite (AddCommGroup.pSocle P p) := by
      have : Finite (AddCommGroup.pSocle (Rat.PruferGroup p) p) := finite_pSocle_pruferGroup hp
      exact Finite.of_injective
        (fun (x : AddCommGroup.pSocle P p) (i : ι) ↦
          (⟨x.val i, mem_pSocle_directSum_apply x.prop i⟩ :
            AddCommGroup.pSocle (Rat.PruferGroup p) p))
        fun _ _ hxy ↦ Subtype.ext (DFinsupp.ext fun i ↦ congrArg Subtype.val (congrFun hxy i))
    have hfSoc_surj : Function.Surjective fSoc :=
      Finite.injective_iff_surjective.mp fun _ _ hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))
    -- Step 3: Any nonzero `x ∈ K` produces a nonzero socle element in `K ∩ im(f) = ⊥`.
    have hK_bot : K = ⊥ := by
      by_contra hK_ne
      obtain ⟨x, hxK, hx0⟩ := K.bot_or_exists_ne_zero.resolve_left hK_ne
      obtain ⟨r, hr⟩ := IsAddPGroup.iff_addOrderOf.mp (isAddPGroup_directSum_pruferGroup ι hp) x
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦
        hx0 (AddMonoid.addOrderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
      let s : P := (p ^ (r - 1)) • x
      have hsSoc : s ∈ AddCommGroup.pSocle P p := by
        rw [AddCommGroup.mem_pSocle_iff, ← mul_nsmul', ← pow_succ',
          Nat.sub_add_cancel hr_pos, ← hr, addOrderOf_nsmul_eq_zero]
      have hs0 : s ≠ 0 := fun h0 ↦
        not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hr_pos Nat.one_pos))
          (Nat.le_of_dvd (pow_pos hp.pos (r - 1)) (hr ▸ addOrderOf_dvd_of_nsmul_eq_zero h0))
      obtain ⟨u, hu⟩ := hfSoc_surj ⟨s, hsSoc⟩
      exact hs0 (AddSubgroup.mem_bot.mp
        (hcompl.inf_eq_bot ▸ ⟨⟨u.val, congrArg Subtype.val hu⟩, K.nsmul_mem hxK _⟩))
    have hsup := hcompl.sup_eq_top
    rw [hK_bot, sup_bot_eq] at hsup
    exact AddMonoidHom.range_eq_top.mp hsup

/-- $\bigoplus_{i \in \iota_0} \mathbb{Q}$ is co-Hopfian if and only if $\iota_0$ is finite. -/
theorem isCoHopfian_directSum_rat_iff {ι₀ : Type*} :
    AddGroup.IsCoHopfian (⨁ _ : ι₀, ℚ) ↔ Finite ι₀ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf
    have : Infinite ι₀ := not_finite_iff_infinite.mp hinf
    exact not_isCoHopfian_directSum_of_infinite h
  · classical
    cases nonempty_fintype ι₀
    have : Module.Finite ℚ (⨁ _ : ι₀, ℚ) :=
      Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℚ ι₀ (fun _ ↦ ℚ)).symm
    exact AddGroup.isCoHopfian_of_module_finite_rat (⨁ _ : ι₀, ℚ)

/-- When $\iota \ne \emptyset$ and $p$ is prime, the extended additive order set of
$\bigoplus_{i \in \iota} \mathbb{Z}(p^\infty)$ equals $\{p^k : k \in \mathbb{N}\}$. -/
theorem addOrderSet_univ_directSum_pruferGroup {ι : Type*} [Nonempty ι] {p : ℕ} (hp : p.Prime) :
    addOrderSet (Set.univ : Set (⨁ _ : ι, Rat.PruferGroup p)) =
      {((p ^ k : ℕ) : ℕ∞) | k : ℕ} := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  refine Set.ext fun n ↦ ⟨?_, ?_⟩
  · rintro ⟨x, -, rfl⟩
    obtain ⟨k, hk⟩ := IsAddPGroup.iff_addOrderOf.mp (isAddPGroup_directSum_pruferGroup ι hp) x
    exact ⟨k, (congrArg Nat.cast hk).symm.trans
      (extAddOrderOf_of_isOfFinAddOrder (addOrderOf_pos_iff.mp (hk ▸ pow_pos hp.pos k))).symm⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨DirectSum.of (fun _ : ι ↦ Rat.PruferGroup p) i (Rat.pruferGen p k), Set.mem_univ _, ?_⟩
    rw [extAddOrderOf_eq_coe_iff (pow_pos hp.pos k),
      addOrderOf_injective _ (DirectSum.of_injective i) _, Rat.addOrderOf_pruferGen hp k]

section PSocleRankBounds

attribute [local instance] AddCommGroup.instModuleZModPSocle

namespace IsDisjointFamily

/-- Every disjoint family in a $p$-group $A$ ($p$ prime) scales into a
$(\mathbb{Z}/p\mathbb{Z})$-linearly independent family in `AddCommGroup.pSocle A p`. -/
theorem exists_linearIndependent_pSocle {A J : Type*} [AddCommGroup A]
    {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A) {f : J → A} (hf : AddGroup.IsDisjointFamily f) :
    ∃ s : J → AddCommGroup.pSocle A p,
      LinearIndependent (ZMod p) s ∧ ∀ j, (s j : A) ∈ AddSubgroup.zmultiples (f j) := by
  -- Step 1: Scale each `f j` of order `p ^ r_j` by `p ^ (r_j - 1)` into `pSocle A p`.
  let _ : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  choose r hr using fun j ↦ IsAddPGroup.iff_addOrderOf.mp hA (f j)
  have hr_pos : ∀ j, 0 < r j := fun j ↦ Nat.pos_of_ne_zero fun h0 ↦
    hf.ne_zero j (AddMonoid.addOrderOf_eq_one_iff.mp (by rw [hr j, h0, pow_zero]))
  let s : J → AddCommGroup.pSocle A p := fun j ↦
    ⟨(p ^ (r j - 1)) • f j, by
      rw [AddCommGroup.mem_pSocle_iff, ← mul_nsmul', ← pow_succ', Nat.sub_add_cancel (hr_pos j),
        ← hr j, addOrderOf_nsmul_eq_zero]⟩
  refine ⟨s, linearIndependent_iff'.mpr fun S c hsum j hj ↦ ?_, fun j ↦
    (AddSubgroup.zmultiples (f j)).nsmul_mem (AddSubgroup.mem_zmultiples (f j)) _⟩
  -- Step 2: Isolate coordinate `j` of a linear dependence and apply disjointness.
  classical
  have hsum_A : ∑ i ∈ S, (c i).val • (s i : A) = 0 := by
    have hcoe := congrArg (AddCommGroup.pSocle A p).subtype hsum
    rw [map_zero, map_sum] at hcoe
    exact (Finset.sum_congr rfl fun i _ ↦ (AddCommGroup.coe_zmod_smul_pSocle _ _).symm).trans hcoe
  have hsplit : (c j).val • (s j : A) + ∑ i ∈ S.erase j, (c i).val • (s i : A) = 0 := by
    rw [Finset.add_sum_erase S (fun i ↦ (c i).val • (s i : A)) hj, hsum_A]
  have hmem1 : (c j).val • (s j : A) ∈ AddSubgroup.zmultiples (f j) :=
    (AddSubgroup.zmultiples (f j)).nsmul_mem
      ((AddSubgroup.zmultiples (f j)).nsmul_mem (AddSubgroup.mem_zmultiples (f j)) _) _
  have hmem2 : (c j).val • (s j : A) ∈ ⨆ (i : J) (_ : i ≠ j), AddSubgroup.zmultiples (f i) := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact neg_mem (sum_mem fun i hi ↦
      (le_iSup₂ (f := fun i _ ↦ AddSubgroup.zmultiples (f i)) i (Finset.mem_erase.mp hi).1)
        ((AddSubgroup.zmultiples (f i)).nsmul_mem
          ((AddSubgroup.zmultiples (f i)).nsmul_mem (AddSubgroup.mem_zmultiples (f i)) _) _))
  have h0 : ((c j).val * p ^ (r j - 1)) • f j = 0 := by
    simpa [s, mul_nsmul'] using AddSubgroup.disjoint_def.mp (hf.2 j) hmem1 hmem2
  have hpow : p * p ^ (r j - 1) = p ^ r j := by rw [← pow_succ', Nat.sub_add_cancel (hr_pos j)]
  have hp_dvd : p ∣ (c j).val := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp
    (hpow.symm ▸ hr j ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
  exact (ZMod.val_eq_zero (c j)).mp (Nat.eq_zero_of_dvd_of_lt hp_dvd (ZMod.val_lt (c j)))

/-- Finite disjoint families in a $p$-group $A$ ($p$ prime) have `Fintype.card` bounded by
`Module.finrank (ZMod p) (AddCommGroup.pSocle A p)`. -/
theorem fintype_card_le_finrank_pSocle {A J : Type*} [AddCommGroup A]
    [Fintype J] {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A)
    [Module.Finite (ZMod p) (AddCommGroup.pSocle A p)] {f : J → A}
    (hf : AddGroup.IsDisjointFamily f) :
    Fintype.card J ≤ Module.finrank (ZMod p) (AddCommGroup.pSocle A p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hs, -⟩ := IsDisjointFamily.exists_linearIndependent_pSocle hp hA hf
  exact hs.fintype_card_le_finrank

/-- `Nat.card` form of the $p$-socle dimension bound on finite disjoint families in $p$-groups. -/
theorem natCard_le_finrank_pSocle {A J : Type*} [AddCommGroup A]
    [Finite J] {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A)
    [Module.Finite (ZMod p) (AddCommGroup.pSocle A p)] {f : J → A}
    (hf : AddGroup.IsDisjointFamily f) :
    Nat.card J ≤ Module.finrank (ZMod p) (AddCommGroup.pSocle A p) := by
  cases nonempty_fintype J
  simpa only [Nat.card_eq_fintype_card] using
    IsDisjointFamily.fintype_card_le_finrank_pSocle hp hA hf

end IsDisjointFamily

private noncomputable def pSocleDirectSumCyclicLinearEquivFun {ι A : Type*} [Fintype ι]
    [AddCommGroup A] {p : ℕ} (hp : p.Prime) {g : A} (hg_ord : addOrderOf g = p)
    (hsoc : AddCommGroup.pSocle A p = AddSubgroup.zmultiples g) :
    AddCommGroup.pSocle (⨁ _ : ι, A) p ≃ₗ[ZMod p] (ι → ZMod p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let g1 : AddCommGroup.pSocle A p :=
    ⟨g, AddCommGroup.mem_pSocle_iff.mpr (by rw [← hg_ord, addOrderOf_nsmul_eq_zero])⟩
  have hbound : ∀ x : AddCommGroup.pSocle A p, p • x = 0 := fun x ↦ Subtype.ext x.prop
  let eSingle : ZMod p ≃ₗ[ZMod p] AddCommGroup.pSocle A p :=
    LinearEquiv.ofBijective (AddCommGroup.zmodEvalLinearMap hbound g1) ⟨by
      rw [injective_iff_map_eq_zero]
      intro c hc
      rw [AddCommGroup.coe_zmodEvalLinearMap, AddCommGroup.zmodEvalHom_eq_val_nsmul] at hc
      have hdvd_ord : addOrderOf g ∣ c.val :=
        addOrderOf_dvd_of_nsmul_eq_zero (by simpa [g1] using congrArg Subtype.val hc)
      have hdvd : p ∣ c.val := by rwa [hg_ord] at hdvd_ord
      exact (ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt c)), by
      rintro ⟨x, hx⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hsoc ▸ hx)
      exact ⟨(k : ZMod p), Subtype.ext (by
        rw [AddCommGroup.coe_zmodEvalLinearMap, AddCommGroup.zmodEvalHom_intCast]
        rfl)⟩⟩
  let toFun : AddCommGroup.pSocle (⨁ _ : ι, A) p →+ (ι → ZMod p) :=
    { toFun := fun x i ↦ eSingle.symm ⟨x.val i, mem_pSocle_directSum_apply x.prop i⟩
      map_zero' := funext fun _ ↦ map_zero eSingle.symm
      map_add' := fun x y ↦ funext fun i ↦
        (congrArg eSingle.symm (Subtype.ext (DFinsupp.add_apply x.val y.val i))).trans
          (map_add eSingle.symm _ _) }
  refine LinearEquiv.ofBijective (toFun.toZModLinearMap p) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (DFinsupp.ext fun i ↦ congrArg Subtype.val
      (eSingle.symm.injective ((congrFun hx i).trans (map_zero eSingle.symm).symm)))
  · intro c
    let w : ⨁ _ : ι, A := DFinsupp.equivFunOnFintype.symm fun i ↦ (eSingle (c i)).val
    have hw_apply : ∀ i, w i = (eSingle (c i)).val := fun i ↦
      congrFun (DFinsupp.equivFunOnFintype.apply_symm_apply fun j ↦ (eSingle (c j)).val) i
    refine ⟨⟨w, AddCommGroup.mem_pSocle_iff.mpr <| DFinsupp.ext fun i ↦ by
      rw [DFinsupp.nsmul_apply, hw_apply i, DFinsupp.zero_apply]
      exact AddCommGroup.mem_pSocle_iff.mp (eSingle (c i)).prop⟩, funext fun i ↦ ?_⟩
    change eSingle.symm ⟨w i, _⟩ = c i
    rw [show (⟨w i, _⟩ : AddCommGroup.pSocle A p) = eSingle (c i) from Subtype.ext (hw_apply i),
      eSingle.symm_apply_apply]

private noncomputable def pSocleDirectSumZModEquiv {ι : Type*} [Fintype ι] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    AddCommGroup.pSocle (⨁ _ : ι, ZMod (p ^ m)) p ≃ₗ[ZMod p] (ι → ZMod p) :=
  let _ : Fact p.Prime := ⟨hp⟩
  have hg_ord : addOrderOf ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = p := by
    simpa using ZMod.addOrderOf_prime_pow_sub (k := 1) hp hm
  pSocleDirectSumCyclicLinearEquivFun hp hg_ord (ZMod.pSocle_prime_pow_eq_zmultiples hp hm)

private noncomputable def pSocleDirectSumPruferEquiv {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p.Prime) :
    AddCommGroup.pSocle (⨁ _ : ι, Rat.PruferGroup p) p ≃ₗ[ZMod p] (ι → ZMod p) :=
  let _ : Fact p.Prime := ⟨hp⟩
  have hg_ord : addOrderOf (Rat.pruferGen p 1) = p := by simpa using Rat.addOrderOf_pruferGen hp 1
  pSocleDirectSumCyclicLinearEquivFun hp hg_ord (Rat.PruferGroup.pSocle_eq_zmultiples hp)

/-- For finite $\iota$, prime $p$, and $m \ge 1$,
`Module.finrank (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, ZMod (p ^ m)) p) = Nat.card ι`. -/
theorem finrank_pSocle_directSum_zmod_prime_pow {ι : Type*} [Finite ι] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    Module.finrank (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, ZMod (p ^ m)) p) = Nat.card ι := by
  cases nonempty_fintype ι
  let _ : Fact p.Prime := ⟨hp⟩
  rw [(pSocleDirectSumZModEquiv hp hm).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- Upper-bound form: for finite $\iota$, prime $p$, and $m \ge 1$,
`Module.finrank (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, ZMod (p ^ m)) p) ≤ Nat.card ι`. -/
theorem finrank_pSocle_directSum_zmod_prime_pow_le {ι : Type*} [Finite ι] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    Module.finrank (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, ZMod (p ^ m)) p) ≤ Nat.card ι :=
  (finrank_pSocle_directSum_zmod_prime_pow hp hm).le

/-- For finite $\iota$ and prime $p$,
`Module.finrank (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, Rat.PruferGroup p) p) = Nat.card ι`. -/
theorem finrank_pSocle_directSum_pruferGroup {ι : Type*} [Finite ι] {p : ℕ} (hp : p.Prime) :
    Module.finrank (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, Rat.PruferGroup p) p) = Nat.card ι := by
  cases nonempty_fintype ι
  let _ : Fact p.Prime := ⟨hp⟩
  rw [(pSocleDirectSumPruferEquiv hp).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

namespace IsDisjointFamily

/-- Disjoint families in $\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ ($p$ prime, $m \ge 1$)
over finite $\iota$ have `Nat.card` at most `Nat.card ι`. -/
theorem natCard_le_directSum_zmod_prime_pow {J ι : Type*} [Finite J]
    [Finite ι] {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {f : J → ⨁ _ : ι, ZMod (p ^ m)}
    (hf : AddGroup.IsDisjointFamily f) : Nat.card J ≤ Nat.card ι := by
  cases nonempty_fintype ι
  let _ : Fact p.Prime := ⟨hp⟩
  have : Module.Finite (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, ZMod (p ^ m)) p) :=
    Module.Finite.equiv (pSocleDirectSumZModEquiv hp hm).symm
  exact (IsDisjointFamily.natCard_le_finrank_pSocle hp
    (DirectSum.isAddPGroup_zmod_pow ι p m) hf).trans
    (finrank_pSocle_directSum_zmod_prime_pow_le hp hm)

/-- `Fintype.card` bound on disjoint families in $\bigoplus_i (\mathbb{Z}/p^m\mathbb{Z})$. -/
theorem fintype_card_le_directSum_zmod_prime_pow {J ι : Type*} [Fintype J]
    [Fintype ι] {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {f : J → ⨁ _ : ι, ZMod (p ^ m)}
    (hf : AddGroup.IsDisjointFamily f) : Fintype.card J ≤ Fintype.card ι := by
  simpa only [Nat.card_eq_fintype_card] using
    IsDisjointFamily.natCard_le_directSum_zmod_prime_pow hp hm hf

/-- Disjoint families in $\bigoplus_{i \in \iota} \mathbb{Z}(p^\infty)$ ($p$ prime) over finite
$\iota$ have `Nat.card` at most `Nat.card ι`. -/
theorem natCard_le_directSum_pruferGroup {J ι : Type*} [Finite J]
    [Finite ι] {p : ℕ} (hp : p.Prime) {f : J → ⨁ _ : ι, Rat.PruferGroup p}
    (hf : AddGroup.IsDisjointFamily f) : Nat.card J ≤ Nat.card ι := by
  cases nonempty_fintype ι
  let _ : Fact p.Prime := ⟨hp⟩
  have : Module.Finite (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, Rat.PruferGroup p) p) :=
    Module.Finite.equiv (pSocleDirectSumPruferEquiv hp).symm
  exact (IsDisjointFamily.natCard_le_finrank_pSocle hp
    (isAddPGroup_directSum_pruferGroup ι hp) hf).trans
    (finrank_pSocle_directSum_pruferGroup hp).le

/-- `Fintype.card` bound on disjoint families in $\bigoplus_{i \in \iota} \mathbb{Z}(p^\infty)$. -/
theorem fintype_card_le_directSum_pruferGroup {J ι : Type*} [Fintype J]
    [Fintype ι] {p : ℕ} (hp : p.Prime) {f : J → ⨁ _ : ι, Rat.PruferGroup p}
    (hf : AddGroup.IsDisjointFamily f) : Fintype.card J ≤ Fintype.card ι := by
  simpa only [Nat.card_eq_fintype_card] using
    IsDisjointFamily.natCard_le_directSum_pruferGroup hp hf

end IsDisjointFamily

end PSocleRankBounds

/-- Standard basis $(e_i(1))_{i \in \iota_0}$ in $\bigoplus_i \mathbb{Q}$ is disjoint. -/
theorem isDisjointFamily_directSum_of_one_rat {ι₀ : Type*} [DecidableEq ι₀] :
    AddGroup.IsDisjointFamily (fun i : ι₀ ↦ DirectSum.of (fun _ : ι₀ ↦ ℚ) i 1) :=
  AddGroup.isDisjointFamily_directSum_of Function.injective_id fun _ ↦ one_ne_zero

/-- Each standard basis vector $e_i(1)$ in $\bigoplus_i \mathbb{Q}$ has extended order $\top$. -/
@[simp, grind =] theorem extAddOrderOf_directSum_of_one_rat {ι₀ : Type*} [DecidableEq ι₀]
    (i : ι₀) :
    extAddOrderOf (DirectSum.of (fun _ : ι₀ ↦ ℚ) i 1) = ⊤ := by
  rw [(DirectSum.of (fun _ : ι₀ ↦ ℚ) i).extAddOrderOf_apply_of_injective (DirectSum.of_injective i),
    extAddOrderOf_eq_top_iff, isOfFinAddOrder_iff_eq_zero]
  exact one_ne_zero

/-- Over infinite $\iota$ ($p$ prime, $1 \le k \le m$), $\bigoplus_i (\mathbb{Z}/p^m\mathbb{Z})$
contains a countably infinite disjoint family of additive and extended order $p^k$. -/
theorem exists_disjointFamily_directSum_zmod_prime_pow {ι : Type*} [Infinite ι] {p m k : ℕ}
    (hp : p.Prime) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ g : ℕ → ⨁ _ : ι, ZMod (p ^ m),
      AddGroup.IsDisjointFamily g ∧ (∀ n, addOrderOf (g n) = p ^ k) ∧
        ∀ n, extAddOrderOf (g n) = ((p ^ k : ℕ) : ℕ∞) := by
  classical
  let emb := Infinite.natEmbedding ι
  let a : ZMod (p ^ m) := ((p ^ (m - k) : ℕ) : ZMod (p ^ m))
  have ha_ne : a ≠ 0 := ne_zero_of_addOrderOf_eq_prime_pow hp hk1
    (ZMod.addOrderOf_prime_pow_sub hp hkm)
  exact ⟨fun n ↦ DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) (emb n) a,
    AddGroup.isDisjointFamily_directSum_of emb.injective (fun _ ↦ ha_ne),
    fun n ↦ DirectSum.addOrderOf_of_zmod_prime_pow_sub (emb n) hp hkm,
    fun n ↦ DirectSum.extAddOrderOf_of_zmod_prime_pow_sub (emb n) hp hkm⟩

/-- Over infinite $\iota$ ($p$ prime, $k \ge 1$), $\bigoplus_{i \in \iota} \mathbb{Z}(p^\infty)$
contains a countably infinite disjoint family of additive and extended order $p^k$. -/
theorem exists_disjointFamily_directSum_pruferGroup {ι : Type*} [Infinite ι] {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ g : ℕ → ⨁ _ : ι, Rat.PruferGroup p,
      AddGroup.IsDisjointFamily g ∧ (∀ n, addOrderOf (g n) = p ^ k) ∧
        ∀ n, extAddOrderOf (g n) = ((p ^ k : ℕ) : ℕ∞) := by
  classical
  let emb := Infinite.natEmbedding ι
  have hg_ord : addOrderOf (Rat.pruferGen p k) = p ^ k := Rat.addOrderOf_pruferGen hp k
  have hg_ne : Rat.pruferGen p k ≠ 0 := ne_zero_of_addOrderOf_eq_prime_pow hp hk hg_ord
  have hord : ∀ n : ℕ, addOrderOf
      (DirectSum.of (fun _ : ι ↦ Rat.PruferGroup p) (emb n) (Rat.pruferGen p k)) = p ^ k :=
    fun n ↦ (addOrderOf_injective _ (DirectSum.of_injective (emb n)) _).trans hg_ord
  exact ⟨fun n ↦ DirectSum.of (fun _ : ι ↦ Rat.PruferGroup p) (emb n) (Rat.pruferGen p k),
    AddGroup.isDisjointFamily_directSum_of emb.injective (fun _ ↦ hg_ne),
    hord, fun n ↦ (extAddOrderOf_eq_coe_iff (pow_pos hp.pos k)).mpr (hord n)⟩

/-- Over infinite $\iota_0$, $\bigoplus_{i \in \iota_0} \mathbb{Q}$ contains a countably infinite
disjoint family of extended additive order $\top$. -/
theorem exists_disjointFamily_directSum_rat {ι₀ : Type*} [Infinite ι₀] :
    ∃ g : ℕ → ⨁ _ : ι₀, ℚ, AddGroup.IsDisjointFamily g ∧ ∀ n, extAddOrderOf (g n) = ⊤ := by
  classical
  let emb := Infinite.natEmbedding ι₀
  exact ⟨fun n ↦ DirectSum.of (fun _ : ι₀ ↦ ℚ) (emb n) 1,
    isDisjointFamily_directSum_of_one_rat.comp_injective emb.injective,
    fun n ↦ extAddOrderOf_directSum_of_one_rat (emb n)⟩

end PrimaryAndRatDirectSums

/-! ### Cherlin–Felgner Model Groups and Component-Wise Non-Co-Hopfian Profiles -/

section CherlinFelgnerModelGroups

/-- The **Cherlin–Felgner primary summand** $C_p(e, \iota_p)$ at $p \in \mathbb{P}$ with
prime-exponent specification $e \in \mathbb{N}_+ \cup \{\infty\}$ (`WithTop ℕ+`). -/
@[expose]
def CherlinFelgnerPrimary (p : Nat.Primes) (e : WithTop ℕ+) (ι_p : Type u) : Type u :=
  match e with
  | ⊤ => ⨁ _ : ι_p, Rat.PruferGroup p.val
  | (m : ℕ+) => ⨁ _ : ι_p, ZMod (p.val ^ (m : ℕ))

/-- Definitional unfolding of `CherlinFelgnerPrimary` at exponent `⊤`. -/
lemma cherlinFelgnerPrimary_top_def (p : Nat.Primes) (ι_p : Type u) :
    CherlinFelgnerPrimary p ⊤ ι_p = (⨁ _ : ι_p, Rat.PruferGroup p.val) := rfl

/-- Definitional unfolding of `CherlinFelgnerPrimary` at finite exponent $m \in \mathbb{N}_+$. -/
lemma cherlinFelgnerPrimary_coe_def (p : Nat.Primes) (m : ℕ+) (ι_p : Type u) :
    CherlinFelgnerPrimary p (m : WithTop ℕ+) ι_p = (⨁ _ : ι_p, ZMod (p.val ^ (m : ℕ))) := rfl

/-- Additive commutative group structure on `CherlinFelgnerPrimary`. -/
instance instAddCommGroupCherlinFelgnerPrimary (p : Nat.Primes) (e : WithTop ℕ+) (ι_p : Type u) :
    AddCommGroup (CherlinFelgnerPrimary p e ι_p) :=
  match e with
  | ⊤ => inferInstanceAs (AddCommGroup (⨁ _ : ι_p, Rat.PruferGroup p.val))
  | (m : ℕ+) => inferInstanceAs (AddCommGroup (⨁ _ : ι_p, ZMod (p.val ^ (m : ℕ))))

/-- The **periodic Cherlin–Felgner model group**
$C_{\mathrm{per}}(\mu, \iota) = \bigoplus_{p \in \mathbb{P}} C_p(\mu_p, \iota_p)$. -/
@[expose]
def CherlinFelgnerPeriodic (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type u) : Type u :=
  ⨁ p : Nat.Primes, CherlinFelgnerPrimary p (μ p) (ι p)

/-- Definitional unfolding of `CherlinFelgnerPeriodic`. -/
lemma cherlinFelgnerPeriodic_def (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type u) :
    CherlinFelgnerPeriodic μ ι = (⨁ p : Nat.Primes, CherlinFelgnerPrimary p (μ p) (ι p)) := rfl

/-- Additive commutative group structure on `CherlinFelgnerPeriodic`. -/
instance instAddCommGroupCherlinFelgnerPeriodic (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) : AddCommGroup (CherlinFelgnerPeriodic μ ι) :=
  inferInstanceAs (AddCommGroup (⨁ p : Nat.Primes, CherlinFelgnerPrimary p (μ p) (ι p)))

/-- `DFunLike` instance on `CherlinFelgnerPeriodic` evaluating at primes. -/
instance instDFunLikeCherlinFelgnerPeriodic (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) :
    DFunLike (CherlinFelgnerPeriodic μ ι) Nat.Primes
      (fun p ↦ CherlinFelgnerPrimary p (μ p) (ι p)) :=
  inferInstanceAs (DFunLike (⨁ p : Nat.Primes, CherlinFelgnerPrimary p (μ p) (ι p)) Nat.Primes _)

/-- Extensionality for `CherlinFelgnerPeriodic` by equality at every prime $p$. -/
@[ext] theorem CherlinFelgnerPeriodic.ext {μ : Nat.Primes → WithTop ℕ+} {ι : Nat.Primes → Type u}
    {x y : CherlinFelgnerPeriodic μ ι} (h : ∀ p : Nat.Primes, x p = y p) : x = y := DFinsupp.ext h

/-- **General Cherlin–Felgner model group**
$C(\mu, \iota, \iota_0) = C_{\mathrm{per}}(\mu, \iota) \times \bigoplus_j \mathbb{Q}$. -/
@[expose]
def CherlinFelgnerGroup (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type u)
    (ι₀ : Type v) : Type (max u v) :=
  CherlinFelgnerPeriodic μ ι × (⨁ _ : ι₀, ℚ)

/-- Definitional unfolding of `CherlinFelgnerGroup`. -/
lemma cherlinFelgnerGroup_def (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type u)
    (ι₀ : Type v) :
    CherlinFelgnerGroup μ ι ι₀ = (CherlinFelgnerPeriodic μ ι × (⨁ _ : ι₀, ℚ)) := rfl

/-- Additive commutative group structure on `CherlinFelgnerGroup`. -/
instance instAddCommGroupCherlinFelgnerGroup (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) : AddCommGroup (CherlinFelgnerGroup μ ι ι₀) :=
  inferInstanceAs (AddCommGroup (CherlinFelgnerPeriodic μ ι × (⨁ _ : ι₀, ℚ)))

/-- Coordinatewise reindexing isomorphism $C_p(e, \iota_p) \simeq^+ C_p(e, \kappa_p)$ induced by an
equivalence $\sigma : \iota_p \simeq \kappa_p$. -/
@[expose]
def cherlinFelgnerPrimaryCongr (p : Nat.Primes) (e : WithTop ℕ+) {ι_p : Type u} {κ_p : Type v}
    (σ : ι_p ≃ κ_p) : CherlinFelgnerPrimary p e ι_p ≃+ CherlinFelgnerPrimary p e κ_p :=
  match e with
  | ⊤ => DirectSum.equivCongrLeft (β := fun _ : ι_p ↦ Rat.PruferGroup p.val) σ
  | (m : ℕ+) => DirectSum.equivCongrLeft (β := fun _ : ι_p ↦ ZMod (p.val ^ (m : ℕ))) σ

/-- Definitional unfolding of `cherlinFelgnerPrimaryCongr` at exponent `⊤`. -/
lemma cherlinFelgnerPrimaryCongr_top_def (p : Nat.Primes) {ι_p : Type u} {κ_p : Type v}
    (σ : ι_p ≃ κ_p) : cherlinFelgnerPrimaryCongr p ⊤ σ =
      DirectSum.equivCongrLeft (β := fun _ : ι_p ↦ Rat.PruferGroup p.val) σ := rfl

/-- Definitional unfolding of `cherlinFelgnerPrimaryCongr` at finite exponent
$m \in \mathbb{N}_+$. -/
lemma cherlinFelgnerPrimaryCongr_coe_def (p : Nat.Primes) (m : ℕ+) {ι_p : Type u} {κ_p : Type v}
    (σ : ι_p ≃ κ_p) : cherlinFelgnerPrimaryCongr p (m : WithTop ℕ+) σ =
      DirectSum.equivCongrLeft (β := fun _ : ι_p ↦ ZMod (p.val ^ (m : ℕ))) σ := rfl

/-- Coordinate evaluation of `cherlinFelgnerPrimaryCongr` at exponent `⊤`. -/
@[simp, grind =] theorem cherlinFelgnerPrimaryCongr_top_apply (p : Nat.Primes) {ι_p : Type u}
    {κ_p : Type v} (σ : ι_p ≃ κ_p) (x : ⨁ _ : ι_p, Rat.PruferGroup p.val) (k : κ_p) :
    DFinsupp.evalAddMonoidHom (β := fun _ : κ_p ↦ Rat.PruferGroup p.val) k
        (cherlinFelgnerPrimaryCongr p ⊤ σ x) = x (σ.symm k) := rfl

/-- Coordinate evaluation of `cherlinFelgnerPrimaryCongr` at finite exponent
$m \in \mathbb{N}_+$. -/
@[simp, grind =] theorem cherlinFelgnerPrimaryCongr_coe_apply (p : Nat.Primes) (m : ℕ+)
    {ι_p : Type u} {κ_p : Type v} (σ : ι_p ≃ κ_p) (x : ⨁ _ : ι_p, ZMod (p.val ^ (m : ℕ)))
    (k : κ_p) :
    DFinsupp.evalAddMonoidHom (β := fun _ : κ_p ↦ ZMod (p.val ^ (m : ℕ))) k
        (cherlinFelgnerPrimaryCongr p m σ x) = x (σ.symm k) := rfl

/-- The inverse of `cherlinFelgnerPrimaryCongr p e σ` is given by `σ.symm`. -/
@[simp, grind =] theorem cherlinFelgnerPrimaryCongr_symm (p : Nat.Primes) (e : WithTop ℕ+)
    {ι_p : Type u} {κ_p : Type v} (σ : ι_p ≃ κ_p) :
    (cherlinFelgnerPrimaryCongr p e σ).symm = cherlinFelgnerPrimaryCongr p e σ.symm := by
  cases e <;> exact AddEquiv.ext fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- Reindexing `CherlinFelgnerPrimary` along `Equiv.refl` is the identity. -/
@[simp, grind =] theorem cherlinFelgnerPrimaryCongr_refl (p : Nat.Primes) (e : WithTop ℕ+)
    (ι_p : Type u) : cherlinFelgnerPrimaryCongr p e (Equiv.refl ι_p) = AddEquiv.refl _ := by
  cases e <;> exact AddEquiv.ext fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- Coordinatewise reindexing isomorphism
$C_{\mathrm{per}}(\mu, \iota) \simeq^+ C_{\mathrm{per}}(\mu, \kappa)$. -/
@[expose]
def cherlinFelgnerPeriodicCongr (μ : Nat.Primes → WithTop ℕ+) {ι : Nat.Primes → Type u}
    {κ : Nat.Primes → Type v} (σ : ∀ p, ι p ≃ κ p) :
    CherlinFelgnerPeriodic μ ι ≃+ CherlinFelgnerPeriodic μ κ :=
  DFinsupp.mapRange.addEquiv fun p ↦ cherlinFelgnerPrimaryCongr p (μ p) (σ p)

/-- Definitional unfolding of `cherlinFelgnerPeriodicCongr`. -/
lemma cherlinFelgnerPeriodicCongr_def (μ : Nat.Primes → WithTop ℕ+) {ι : Nat.Primes → Type u}
    {κ : Nat.Primes → Type v} (σ : ∀ p, ι p ≃ κ p) : cherlinFelgnerPeriodicCongr μ σ =
      DFinsupp.mapRange.addEquiv (fun p ↦ cherlinFelgnerPrimaryCongr p (μ p) (σ p)) := rfl

/-- Prime-component evaluation of `cherlinFelgnerPeriodicCongr`. -/
@[simp, grind =] theorem cherlinFelgnerPeriodicCongr_apply (μ : Nat.Primes → WithTop ℕ+)
    {ι : Nat.Primes → Type u} {κ : Nat.Primes → Type v} (σ : ∀ p, ι p ≃ κ p)
    (x : CherlinFelgnerPeriodic μ ι) (p : Nat.Primes) :
    cherlinFelgnerPeriodicCongr μ σ x p = cherlinFelgnerPrimaryCongr p (μ p) (σ p) (x p) := rfl

/-- Prime-component evaluation of the inverse of `cherlinFelgnerPeriodicCongr`. -/
@[simp, grind =] theorem cherlinFelgnerPeriodicCongr_symm_apply (μ : Nat.Primes → WithTop ℕ+)
    {ι : Nat.Primes → Type u} {κ : Nat.Primes → Type v} (σ : ∀ p, ι p ≃ κ p)
    (y : CherlinFelgnerPeriodic μ κ) (p : Nat.Primes) :
    (cherlinFelgnerPeriodicCongr μ σ).symm y p =
      (cherlinFelgnerPrimaryCongr p (μ p) (σ p)).symm (y p) := rfl

/-- Coordinatewise reindexing isomorphism
$C(\mu, \iota, \iota_0) \simeq^+ C(\mu, \kappa, \kappa_0)$. -/
@[expose]
def cherlinFelgnerGroupCongr (μ : Nat.Primes → WithTop ℕ+) {ι : Nat.Primes → Type u}
    {κ : Nat.Primes → Type v} {ι₀ : Type w} {κ₀ : Type*} (σ : ∀ p, ι p ≃ κ p) (σ₀ : ι₀ ≃ κ₀) :
    CherlinFelgnerGroup μ ι ι₀ ≃+ CherlinFelgnerGroup μ κ κ₀ :=
  AddEquiv.prodCongr (cherlinFelgnerPeriodicCongr μ σ)
    (DirectSum.equivCongrLeft (β := fun _ : ι₀ ↦ ℚ) σ₀)

/-- Definitional unfolding of `cherlinFelgnerGroupCongr`. -/
lemma cherlinFelgnerGroupCongr_def (μ : Nat.Primes → WithTop ℕ+) {ι : Nat.Primes → Type u}
    {κ : Nat.Primes → Type v} {ι₀ : Type w} {κ₀ : Type*} (σ : ∀ p, ι p ≃ κ p) (σ₀ : ι₀ ≃ κ₀) :
    cherlinFelgnerGroupCongr μ σ σ₀ = AddEquiv.prodCongr (cherlinFelgnerPeriodicCongr μ σ)
      (DirectSum.equivCongrLeft (β := fun _ : ι₀ ↦ ℚ) σ₀) := rfl

/-- Evaluation of `cherlinFelgnerGroupCongr` on a pair in `CherlinFelgnerGroup`. -/
@[simp, grind =] theorem cherlinFelgnerGroupCongr_apply (μ : Nat.Primes → WithTop ℕ+)
    {ι : Nat.Primes → Type u} {κ : Nat.Primes → Type v} {ι₀ : Type w} {κ₀ : Type*}
    (σ : ∀ p, ι p ≃ κ p) (σ₀ : ι₀ ≃ κ₀) (x : CherlinFelgnerGroup μ ι ι₀) :
    cherlinFelgnerGroupCongr μ σ σ₀ x = (cherlinFelgnerPeriodicCongr μ σ x.1,
      DirectSum.equivCongrLeft (β := fun _ : ι₀ ↦ ℚ) σ₀ x.2) := rfl

/-- Evaluation of the inverse of `cherlinFelgnerGroupCongr`. -/
@[simp, grind =] theorem cherlinFelgnerGroupCongr_symm_apply (μ : Nat.Primes → WithTop ℕ+)
    {ι : Nat.Primes → Type u} {κ : Nat.Primes → Type v} {ι₀ : Type w} {κ₀ : Type*}
    (σ : ∀ p, ι p ≃ κ p) (σ₀ : ι₀ ≃ κ₀) (y : CherlinFelgnerGroup μ κ κ₀) :
    (cherlinFelgnerGroupCongr μ σ σ₀).symm y = ((cherlinFelgnerPeriodicCongr μ σ).symm y.1,
      (DirectSum.equivCongrLeft (β := fun _ : ι₀ ↦ ℚ) σ₀).symm y.2) := rfl

/-- Canonical additive isomorphism $C_{\mathrm{per}}(\mu, \iota) \simeq^+ C(\mu, \iota, \iota_0)$
when the rational multiplicity index type $\iota_0$ is empty. -/
@[expose]
def cherlinFelgnerPeriodicEquivGroupEmpty (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type u)
    (ι₀ : Type v) [IsEmpty ι₀] :
    CherlinFelgnerPeriodic μ ι ≃+ CherlinFelgnerGroup μ ι ι₀ where
  toFun t := (t, 0)
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Subsingleton.elim 0 x.2)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm

/-- The underlying additive homomorphism of `cherlinFelgnerPeriodicEquivGroupEmpty` is
the left product inclusion `AddMonoidHom.inl`. -/
lemma cherlinFelgnerPeriodicEquivGroupEmpty_def (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) [IsEmpty ι₀] :
    (cherlinFelgnerPeriodicEquivGroupEmpty μ ι ι₀).toAddMonoidHom =
      AddMonoidHom.inl (CherlinFelgnerPeriodic μ ι) (⨁ _ : ι₀, ℚ) := rfl

/-- Evaluation of `cherlinFelgnerPeriodicEquivGroupEmpty` sends $t$ to $(t, 0)$. -/
@[simp, grind =] theorem cherlinFelgnerPeriodicEquivGroupEmpty_apply (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) [IsEmpty ι₀] (t : CherlinFelgnerPeriodic μ ι) :
    cherlinFelgnerPeriodicEquivGroupEmpty μ ι ι₀ t = (t, 0) := rfl

/-- The inverse of `cherlinFelgnerPeriodicEquivGroupEmpty` projects onto the first coordinate. -/
@[simp, grind =] theorem cherlinFelgnerPeriodicEquivGroupEmpty_symm_apply
    (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type u) (ι₀ : Type v) [IsEmpty ι₀]
    (x : CherlinFelgnerGroup μ ι ι₀) :
    (cherlinFelgnerPeriodicEquivGroupEmpty μ ι ι₀).symm x = x.1 := rfl

/-- Canonical specialization realizing every divisible additive commutative group $D$
(`[PaperLib.AddCommGroup.IsDivisible D]`) as a Cherlin–Felgner model group $C(\infty, \kappa,
  \kappa_0)$. -/
@[expose]
noncomputable def divisibleEquivCherlinFelgner (D : Type u) [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] :
    D ≃+ CherlinFelgnerGroup (fun _ ↦ ⊤)
      (fun p ↦ AddCommGroup.HomocyclicSocleIndex (AddCommGroup.primaryComponent D p.val) p.val)
      (AddCommGroup.DivisibleTorsionFreeRatIndex (D ⧸ AddCommGroup.torsion D)) :=
  AddCommGroup.divisibleStructureEquiv D

/-- Definitional unfolding of `divisibleEquivCherlinFelgner` as
`AddCommGroup.divisibleStructureEquiv`. -/
lemma divisibleEquivCherlinFelgner_def (D : Type u) [AddCommGroup D]
  [PaperLib.AddCommGroup.IsDivisible D] :
    divisibleEquivCherlinFelgner D = AddCommGroup.divisibleStructureEquiv D := rfl

/-- The first (periodic) component of `divisibleEquivCherlinFelgner D x`. -/
@[simp, grind =] theorem divisibleEquivCherlinFelgner_fst_apply (D : Type u) [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] (x : D) : (divisibleEquivCherlinFelgner D x).1 =
      AddCommGroup.divisibleTorsionEquiv D ((AddCommGroup.torsion D).divisibleRetraction x) := rfl

/-- The second (torsion-free) component of `divisibleEquivCherlinFelgner D x`. -/
@[simp, grind =] theorem divisibleEquivCherlinFelgner_snd_apply (D : Type u) [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] (x : D) : (divisibleEquivCherlinFelgner D x).2 =
      AddCommGroup.divisibleTorsionFreeEquivRatDirectSum (D ⧸ AddCommGroup.torsion D)
        (QuotientAddGroup.mk x) := rfl

/-- A periodic multiplicity profile $\iota = (\iota_p)_{p \in \mathbb{P}}$ is **component-wise
non-co-Hopfian** if $\iota_p$ is infinite whenever $\iota_p$ is nonempty. -/
def IsCompNonCoHopfianPeriodic (ι : Nat.Primes → Type u) : Prop :=
  ∀ p : Nat.Primes, Nonempty (ι p) → Infinite (ι p)

/-- A periodic multiplicity profile $\iota$ is component-wise non-co-Hopfian if and only if every
nonempty $\iota_p$ is infinite. -/
@[grind =] lemma isCompNonCoHopfianPeriodic_iff {ι : Nat.Primes → Type u} :
    IsCompNonCoHopfianPeriodic ι ↔ ∀ p : Nat.Primes, Nonempty (ι p) → Infinite (ι p) := Iff.rfl

/-- A profile $(\iota, \iota_0)$ is **component-wise non-co-Hopfian** if $\iota$ is component-wise
non-co-Hopfian and $\iota_0$ is infinite whenever nonempty. -/
def IsCompNonCoHopfian (ι : Nat.Primes → Type u) (ι₀ : Type v) : Prop :=
  IsCompNonCoHopfianPeriodic ι ∧ (Nonempty ι₀ → Infinite ι₀)

/-- A profile $(\iota, \iota_0)$ is component-wise non-co-Hopfian if and only if $\iota$ is
component-wise non-co-Hopfian and $\iota_0$ is infinite whenever nonempty. -/
@[grind =] lemma isCompNonCoHopfian_iff {ι : Nat.Primes → Type u} {ι₀ : Type v} :
    IsCompNonCoHopfian ι ι₀ ↔
      IsCompNonCoHopfianPeriodic ι ∧ (Nonempty ι₀ → Infinite ι₀) := Iff.rfl

end CherlinFelgnerModelGroups

/-! ### Beaumont's Co-Hopfian Criterion and Infinite Disjoint Families in Cherlin–Felgner Groups -/

section BeaumontAndInfiniteDisjointFamilies

/-- Every Cherlin–Felgner primary summand $C_p(e, \iota_p)$ is an additive $p$-group. -/
theorem isAddPGroup_cherlinFelgnerPrimary (p : Nat.Primes) (e : WithTop ℕ+) (ι_p : Type u) :
    IsAddPGroup p.val (CherlinFelgnerPrimary p e ι_p) := by
  cases e with
  | top => exact isAddPGroup_directSum_pruferGroup ι_p p.prop
  | coe m => exact DirectSum.isAddPGroup_zmod_pow ι_p p.val m

/-- Whenever $\iota_p$ is countable, $C_p(e, \iota_p)$ is countable. -/
instance instCountableCherlinFelgnerPrimary (p : Nat.Primes) (e : WithTop ℕ+) (ι_p : Type u)
    [Countable ι_p] : Countable (CherlinFelgnerPrimary p e ι_p) := by
  cases e with
  | top => exact inferInstanceAs (Countable (Π₀ _ : ι_p, Rat.PruferGroup p.val))
  | coe m =>
    have : NeZero (p.val ^ (m : ℕ)) := ⟨(pow_pos p.prop.pos (m : ℕ)).ne'⟩
    exact inferInstanceAs (Countable (Π₀ _ : ι_p, ZMod (p.val ^ (m : ℕ))))

/-- $C_p(e, \iota_p)$ is nontrivial if and only if $\iota_p$ is nonempty. -/
theorem nontrivial_cherlinFelgnerPrimary_iff {p : Nat.Primes} {e : WithTop ℕ+} {ι_p : Type u} :
    Nontrivial (CherlinFelgnerPrimary p e ι_p) ↔ Nonempty ι_p := by
  cases e with
  | top =>
    have : Nontrivial (Rat.PruferGroup p.val) := Rat.PruferGroup.nontrivial p.prop
    exact nontrivial_directSum_iff
  | coe m =>
    have : Fact (1 < p.val ^ (m : ℕ)) := ⟨one_lt_pow₀ p.prop.one_lt m.pos.ne'⟩
    exact nontrivial_directSum_iff

/-- $C_p(e, \iota_p)$ is co-Hopfian if and only if $\iota_p$ is finite. -/
theorem isCoHopfian_cherlinFelgnerPrimary_iff {p : Nat.Primes} {e : WithTop ℕ+} {ι_p : Type u} :
    AddGroup.IsCoHopfian (CherlinFelgnerPrimary p e ι_p) ↔ Finite ι_p := by
  cases e with
  | top => exact isCoHopfian_directSum_pruferGroup_iff p.prop
  | coe m => exact isCoHopfian_directSum_zmod_prime_pow_iff p.prop m.pos

/-- Finite disjoint families in $C_p(e, \iota_p)$ have `Nat.card` at most `Nat.card ι_p`. -/
theorem natCard_le_cherlinFelgnerPrimary {J : Type*} [Finite J] {p : Nat.Primes} {e : WithTop ℕ+}
    {ι_p : Type u} [Finite ι_p] {f : J → CherlinFelgnerPrimary p e ι_p}
    (hf : AddGroup.IsDisjointFamily f) : Nat.card J ≤ Nat.card ι_p := by
  cases e with
  | top => exact IsDisjointFamily.natCard_le_directSum_pruferGroup p.prop hf
  | coe m => exact IsDisjointFamily.natCard_le_directSum_zmod_prime_pow p.prop m.pos hf

/-- `Fintype.card` version of the disjoint-family rank bound in `CherlinFelgnerPrimary`. -/
theorem fintype_card_le_cherlinFelgnerPrimary {J : Type*} [Fintype J] {p : Nat.Primes}
    {e : WithTop ℕ+} {ι_p : Type u} [Fintype ι_p] {f : J → CherlinFelgnerPrimary p e ι_p}
    (hf : AddGroup.IsDisjointFamily f) : Fintype.card J ≤ Fintype.card ι_p := by
  simpa only [Nat.card_eq_fintype_card] using natCard_le_cherlinFelgnerPrimary hf

/-- Canonical additive homomorphism $C_p(\mu_p, \iota_p) \to^+ C(\mu, \iota, \iota_0)[p^\infty]$
sending $x \mapsto (\iota_p^\oplus(x), 0)$. -/
@[expose]
noncomputable def cherlinFelgnerPrimaryToPrimaryComponent (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) (p : Nat.Primes) :
    CherlinFelgnerPrimary p (μ p) (ι p) →+
      AddCommGroup.primaryComponent (CherlinFelgnerGroup μ ι ι₀) p.val :=
  ((AddMonoidHom.inl (CherlinFelgnerPeriodic μ ι) (⨁ _ : ι₀, ℚ)).comp
    (DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) p)).codRestrict
    (AddCommGroup.primaryComponent (CherlinFelgnerGroup μ ι ι₀) p.val) fun x ↦ by
      obtain ⟨k, hk⟩ := isAddPGroup_cherlinFelgnerPrimary p (μ p) (ι p) x
      refine ⟨k, Prod.ext ?_ (nsmul_zero (p.val ^ k))⟩
      change (p.val ^ k) • DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) p x = 0
      rw [← map_nsmul, hk, map_zero]

/-- Coercing `cherlinFelgnerPrimaryToPrimaryComponent` to `CherlinFelgnerGroup`
yields the single-prime direct-sum element paired with $0$. -/
lemma cherlinFelgnerPrimaryToPrimaryComponent_def (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) (p : Nat.Primes)
    (x : CherlinFelgnerPrimary p (μ p) (ι p)) :
    (cherlinFelgnerPrimaryToPrimaryComponent μ ι ι₀ p x : CherlinFelgnerGroup μ ι ι₀) =
      (DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) p x, 0) := rfl

private lemma periodic_eq_of_pow_nsmul_eq_zero {μ : Nat.Primes → WithTop ℕ+}
    {ι : Nat.Primes → Type u} {p : Nat.Primes} {k : ℕ} {t : CherlinFelgnerPeriodic μ ι}
    (ht : (p.val ^ k) • t = 0) :
    t = DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) p (t p) := by
  let β : Nat.Primes → Type u := fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)
  let t' : ⨁ q : Nat.Primes, β q := t
  change t' = DirectSum.of β p (t' p)
  refine DFinsupp.ext fun q ↦ ?_
  by_cases hq : q = p
  · subst hq
    exact (DirectSum.of_eq_same (β := β) q (t' q)).symm
  · rw [DirectSum.of_eq_of_ne (β := β) p q (t' p) hq]
    obtain ⟨s, hs⟩ := isAddPGroup_cherlinFelgnerPrimary q (μ q) (ι q) (t' q)
    let ev := DFinsupp.evalAddMonoidHom (β := β) q
    have hpk_tq : (p.val ^ k) • t' q = 0 :=
      (map_nsmul ev (p.val ^ k) t').symm.trans ((congrArg ev ht).trans (map_zero ev))
    have hcop : Nat.Coprime (p.val ^ k) (q.val ^ s) :=
      (((Nat.coprime_primes p.prop q.prop).mpr (Subtype.ext_iff.not.mp (Ne.symm hq))).pow_left k
        ).pow_right s
    exact AddSubgroup.mem_bot.mp
      (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hpk_tq hs hcop)

/-- Canonical additive isomorphism $C_p(\mu_p, \iota_p) \simeq^+ C(\mu, \iota, \iota_0)[p^\infty]$
sending $x \mapsto (\iota_p^\oplus(x), 0)$. -/
@[expose]
noncomputable def cherlinFelgnerPrimaryEquivPrimaryComponent (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) (p : Nat.Primes) :
    CherlinFelgnerPrimary p (μ p) (ι p) ≃+
      AddCommGroup.primaryComponent (CherlinFelgnerGroup μ ι ι₀) p.val :=
  AddEquiv.ofBijective (cherlinFelgnerPrimaryToPrimaryComponent μ ι ι₀ p) ⟨fun _ _ hxy ↦
    DirectSum.of_injective p (congrArg Prod.fst (congrArg Subtype.val hxy)), by
    rintro ⟨⟨t, v⟩, k, hk⟩
    have hv0 : v = 0 :=
      eq_of_nsmul_eq_nsmul_of_addCommute (pow_pos p.prop.pos k).ne' (AddCommute.all v 0)
        ((congrArg Prod.snd hk).trans (nsmul_zero _).symm)
    exact ⟨t p, Subtype.ext
      (Prod.ext (periodic_eq_of_pow_nsmul_eq_zero (congrArg Prod.fst hk)).symm hv0.symm)⟩⟩

/-- The underlying additive homomorphism of `cherlinFelgnerPrimaryEquivPrimaryComponent` is
`cherlinFelgnerPrimaryToPrimaryComponent`. -/
lemma cherlinFelgnerPrimaryEquivPrimaryComponent_def (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) (p : Nat.Primes) :
    (cherlinFelgnerPrimaryEquivPrimaryComponent μ ι ι₀ p).toAddMonoidHom =
      cherlinFelgnerPrimaryToPrimaryComponent μ ι ι₀ p := rfl

/-- Coercing `cherlinFelgnerPrimaryEquivPrimaryComponent` to `CherlinFelgnerGroup`
yields the single-prime direct-sum element paired with $0$. -/
@[simp, grind =] theorem cherlinFelgnerPrimaryEquivPrimaryComponent_apply_coe
    (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) (ι₀ : Type v) (p : Nat.Primes)
    (x : CherlinFelgnerPrimary p (μ p) (ι p)) :
    (cherlinFelgnerPrimaryEquivPrimaryComponent μ ι ι₀ p x : CherlinFelgnerGroup μ ι ι₀) =
      (DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) p x, 0) := rfl

/-- $(C_p(\mu_p, \iota_p))_{p \in \mathbb{P}}$ satisfies `IsPairwiseCoprimeAddTorsion`. -/
theorem isPairwiseCoprimeAddTorsion_cherlinFelgnerPrimary (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) :
    IsPairwiseCoprimeAddTorsion (fun p : Nat.Primes ↦ CherlinFelgnerPrimary p (μ p) (ι p)) := by
  refine ⟨fun p x ↦ ?_, fun p q hpq x y ↦ ?_⟩
  · obtain ⟨k, hk⟩ := isAddPGroup_cherlinFelgnerPrimary p (μ p) (ι p) x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p.val ^ k, pow_pos p.prop.pos k, hk⟩
  · obtain ⟨kx, hkx⟩ := isAddPGroup_cherlinFelgnerPrimary p (μ p) (ι p) x
    obtain ⟨ky, hky⟩ := isAddPGroup_cherlinFelgnerPrimary q (μ q) (ι q) y
    have hcop := (((Nat.coprime_primes p.prop q.prop).mpr
      (Subtype.ext_iff.not.mp hpq)).pow_left kx).pow_right ky
    exact (hcop.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hkx)).coprime_dvd_right
      (addOrderOf_dvd_of_nsmul_eq_zero hky)

/-- Every periodic Cherlin–Felgner model group $C_{\mathrm{per}}(\mu, \iota)$ is periodic. -/
theorem isAddTorsion_cherlinFelgnerPeriodic (μ : Nat.Primes → WithTop ℕ+)
    (ι : Nat.Primes → Type u) : IsAddTorsion (CherlinFelgnerPeriodic μ ι) := by
  classical
  intro x
  let x' : ⨁ p : Nat.Primes, CherlinFelgnerPrimary p (μ p) (ι p) := x
  change IsOfFinAddOrder x'
  rw [← DFinsupp.sum_single (f := x')]
  refine Finset.sum_induction _ (fun y ↦ IsOfFinAddOrder y)
    (fun a b ha hb ↦ (AddCommute.all a b).isOfFinAddOrder_add ha hb) IsOfFinAddOrder.zero
    fun p _ ↦ ?_
  obtain ⟨k, hk⟩ := isAddPGroup_cherlinFelgnerPrimary p (μ p) (ι p) (x' p)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p.val ^ k, pow_pos p.prop.pos k, ?_⟩
  change (p.val ^ k) • DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) p (x' p) = 0
  rw [← map_nsmul, hk, map_zero]

/-- **Beaumont's co-Hopfian criterion (periodic case)**: $C_{\mathrm{per}}(\mu, \iota)$ is
co-Hopfian iff every $\iota_p$ is finite. -/
theorem isCoHopfian_cherlinFelgnerPeriodic_iff {μ : Nat.Primes → WithTop ℕ+}
    {ι : Nat.Primes → Type u} :
    AddGroup.IsCoHopfian (CherlinFelgnerPeriodic μ ι) ↔ ∀ p : Nat.Primes, Finite (ι p) :=
  (AddGroup.isCoHopfian_directSum_iff_of_isPairwiseCoprimeAddTorsion
    (isPairwiseCoprimeAddTorsion_cherlinFelgnerPrimary μ ι)).trans
    (forall_congr' fun _ ↦ isCoHopfian_cherlinFelgnerPrimary_iff)

/-- **Beaumont's co-Hopfian criterion (general case)**: $C(\mu, \iota, \iota_0)$ is co-Hopfian iff
every $\iota_p$ and $\iota_0$ are finite. -/
theorem isCoHopfian_cherlinFelgnerGroup_iff {μ : Nat.Primes → WithTop ℕ+}
    {ι : Nat.Primes → Type u} {ι₀ : Type v} :
    AddGroup.IsCoHopfian (CherlinFelgnerGroup μ ι ι₀) ↔
      (∀ p : Nat.Primes, Finite (ι p)) ∧ Finite ι₀ :=
  (AddGroup.isCoHopfian_prod_iff_of_isAddTorsion_of_isAddTorsionFree
    (isAddTorsion_cherlinFelgnerPeriodic μ ι)).trans
    (and_congr isCoHopfian_cherlinFelgnerPeriodic_iff isCoHopfian_directSum_rat_iff)

/-- $(\iota, \iota_0)$ satisfies `IsCompNonCoHopfian` iff every nontrivial primary component
$C(\mu, \iota, \iota_0)[p^\infty]$ and nontrivial $\bigoplus_j \mathbb{Q}$ are non-co-Hopfian. -/
theorem isCompNonCoHopfian_iff_primaryComponent (μ : Nat.Primes → WithTop ℕ+)
    {ι : Nat.Primes → Type u} {ι₀ : Type v} :
    IsCompNonCoHopfian ι ι₀ ↔
      (∀ p : Nat.Primes,
        Nontrivial (AddCommGroup.primaryComponent (CherlinFelgnerGroup μ ι ι₀) p.val) →
          ¬ AddGroup.IsCoHopfian
            (AddCommGroup.primaryComponent (CherlinFelgnerGroup μ ι ι₀) p.val)) ∧
        (Nontrivial (⨁ _ : ι₀, ℚ) → ¬ AddGroup.IsCoHopfian (⨁ _ : ι₀, ℚ)) := by
  rw [isCompNonCoHopfian_iff, isCompNonCoHopfianPeriodic_iff]
  refine and_congr (forall_congr' fun p ↦ ?_) ?_
  · let e := cherlinFelgnerPrimaryEquivPrimaryComponent μ ι ι₀ p
    rw [← e.toEquiv.nontrivial_congr, nontrivial_cherlinFelgnerPrimary_iff,
      ← AddGroup.isCoHopfian_congr e, isCoHopfian_cherlinFelgnerPrimary_iff,
      not_finite_iff_infinite]
  · rw [nontrivial_directSum_iff, isCoHopfian_directSum_rat_iff, not_finite_iff_infinite]

/-- Positive witness: $\iota_p = \iota_0 = \mathbb{N}$ satisfies `IsCompNonCoHopfian`. -/
theorem isCompNonCoHopfian_const_nat : IsCompNonCoHopfian (fun _ : Nat.Primes ↦ ℕ) ℕ :=
  ⟨fun _ _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- Negative witness: $\iota_p = \iota_0 = \mathrm{Fin}\,2$ fails `IsCompNonCoHopfian`. -/
theorem not_isCompNonCoHopfian_const_fin_two :
    ¬ IsCompNonCoHopfian (fun _ : Nat.Primes ↦ Fin 2) (Fin 2) :=
  fun h ↦ @not_finite (Fin 2) (h.2 ⟨0⟩) inferInstance

/-- Non-vacuity witness: a nontrivial Cherlin–Felgner group satisfying `IsCompNonCoHopfian`. -/
theorem exists_nontrivial_isCompNonCoHopfian :
    ∃ (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type) (ι₀ : Type),
      Nontrivial (CherlinFelgnerGroup μ ι ι₀) ∧ IsCompNonCoHopfian ι ι₀ :=
  ⟨fun _ ↦ ⊤, fun _ ↦ ℕ, ℕ,
    ⟨(0, 0), (0, DirectSum.of (fun _ : ℕ ↦ ℚ) 0 1), fun h ↦
      one_ne_zero (DirectSum.of_injective 0 ((congrArg Prod.snd h).symm.trans (map_zero _).symm))⟩,
    isCompNonCoHopfian_const_nat⟩

/-- Non-tautology witness: a nontrivial Cherlin–Felgner group failing `IsCompNonCoHopfian`. -/
theorem exists_nontrivial_not_isCompNonCoHopfian :
    ∃ (μ : Nat.Primes → WithTop ℕ+) (ι : Nat.Primes → Type) (ι₀ : Type),
      Nontrivial (CherlinFelgnerGroup μ ι ι₀) ∧ ¬ IsCompNonCoHopfian ι ι₀ :=
  ⟨fun _ ↦ ⊤, fun _ ↦ Fin 2, Fin 2,
    ⟨(0, 0), (0, DirectSum.of (fun _ : Fin 2 ↦ ℚ) 0 1), fun h ↦
      one_ne_zero (DirectSum.of_injective 0 ((congrArg Prod.snd h).symm.trans (map_zero _).symm))⟩,
    not_isCompNonCoHopfian_const_fin_two⟩

private lemma zsmul_eq_zero_of_coprime_add {A J : Type*} [AddCommGroup A]
    {g₁ g₂ : J → A} (hg₁ : AddGroup.IsDisjointFamily g₁) {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : ∀ j, addOrderOf (g₁ j) = a) (hb : ∀ j, addOrderOf (g₂ j) = b) {k : J} {c : ℤ}
    (hw2 : c • (g₁ k + g₂ k) ∈ ⨆ (j : J) (_ : j ≠ k), AddSubgroup.zmultiples (g₁ j + g₂ j)) :
    c • g₁ k = 0 := by
  have hbg2 : ∀ j, b • g₂ j = 0 := fun j ↦ hb j ▸ addOrderOf_nsmul_eq_zero (g₂ j)
  have hle : (⨆ (j : J) (_ : j ≠ k), AddSubgroup.zmultiples (g₁ j + g₂ j)) ≤
      (⨆ (j : J) (_ : j ≠ k), AddSubgroup.zmultiples (g₁ j)).comap
        (nsmulAddMonoidHom b : A →+ A) := iSup₂_le fun j hj ↦ by
    rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_comap]
    change b • (g₁ j + g₂ j) ∈ _
    rw [nsmul_add, hbg2 j, add_zero]
    exact (le_iSup₂ (f := fun j _ ↦ AddSubgroup.zmultiples (g₁ j)) j hj)
      ((AddSubgroup.zmultiples (g₁ j)).nsmul_mem (AddSubgroup.mem_zmultiples (g₁ j)) b)
  have hbg2z : (b : ℤ) • g₂ k = 0 := by rw [natCast_zsmul, hbg2 k]
  have hbw1 : (b : ℤ) • (c • (g₁ k + g₂ k)) ∈ AddSubgroup.zmultiples (g₁ k) := by
    rw [smul_add, smul_add, smul_comm (b : ℤ) c (g₂ k), hbg2z, smul_zero, add_zero, ← mul_zsmul]
    exact AddSubgroup.zsmul_mem_zmultiples (g₁ k) _
  have hbw2 : (b : ℤ) • (c • (g₁ k + g₂ k)) ∈
      ⨆ (j : J) (_ : j ≠ k), AddSubgroup.zmultiples (g₁ j) := by
    rw [natCast_zsmul]
    exact hle hw2
  have hbc_g1 : (b * c : ℤ) • g₁ k = 0 := by
    have h0 := AddSubgroup.disjoint_def.mp (hg₁.2 k) hbw1 hbw2
    rwa [smul_add, smul_add, smul_comm (b : ℤ) c (g₂ k), hbg2z, smul_zero, add_zero,
      ← mul_zsmul] at h0
  have ha_bc : a ∣ (b * c).natAbs :=
    Int.natCast_dvd.mp (ha k ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hbc_g1)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at ha_bc
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mp
    (ha k ▸ Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left ha_bc))

private lemma disjointFamily_add_coprime {A J : Type*} [AddCommGroup A] {g₁ g₂ : J → A}
    (hg₁ : AddGroup.IsDisjointFamily g₁) (hg₂ : AddGroup.IsDisjointFamily g₂) {a b : ℕ}
    (hcop : Nat.Coprime a b) (ha : ∀ j, addOrderOf (g₁ j) = a) (hb : ∀ j, addOrderOf (g₂ j) = b) :
    AddGroup.IsDisjointFamily (fun j ↦ g₁ j + g₂ j) := by
  refine ⟨fun j hc ↦ ?_, fun k ↦ AddSubgroup.disjoint_def.mpr fun {w} hw1 hw2 ↦ ?_⟩
  · dsimp at hc
    have hbg2 : b • g₂ j = 0 := hb j ▸ addOrderOf_nsmul_eq_zero (g₂ j)
    have hag1 : a • g₁ j = 0 := ha j ▸ addOrderOf_nsmul_eq_zero (g₁ j)
    have hbg : b • (g₁ j + g₂ j) = 0 := by rw [hc, nsmul_zero]
    rw [nsmul_add, hbg2, add_zero] at hbg
    exact hg₁.ne_zero j (AddSubgroup.mem_bot.mp
      (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hag1 hbg hcop))
  · obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw1
    dsimp at hw2 ⊢
    have hc1 : c • g₁ k = 0 := zsmul_eq_zero_of_coprime_add hg₁ hcop ha hb hw2
    have hw2' : c • (g₂ k + g₁ k) ∈
        ⨆ (j : J) (_ : j ≠ k), AddSubgroup.zmultiples (g₂ j + g₁ j) := by
      simpa only [add_comm] using hw2
    have hc2 : c • g₂ k = 0 := zsmul_eq_zero_of_coprime_add hg₂ hcop.symm hb ha hw2'
    rw [smul_add, hc1, hc2, add_zero]

private lemma exists_disjointFamily_primary_of_elem {p : Nat.Primes} (e : WithTop ℕ+) {ι_p : Type u}
    [Infinite ι_p] {r : ℕ} (hr1 : 1 ≤ r) (xP : CherlinFelgnerPrimary p e ι_p)
    (hxP_ord : addOrderOf xP = p.val ^ r) : ∃ g₀ : ℕ → CherlinFelgnerPrimary p e ι_p,
      AddGroup.IsDisjointFamily g₀ ∧ ∀ k, addOrderOf (g₀ k) = p.val ^ r := by
  cases e with
  | top =>
    obtain ⟨g₀, hg₀_disj, hg₀_ord, -⟩ :=
      exists_disjointFamily_directSum_pruferGroup (ι := ι_p) p.prop hr1
    exact ⟨g₀, hg₀_disj, hg₀_ord⟩
  | coe m_p =>
    have hkill : (p.val ^ (m_p : ℕ)) • xP = 0 :=
      DirectSum.nsmul_zmod_eq_zero (p.val ^ (m_p : ℕ)) xP
    have hr_le : r ≤ (m_p : ℕ) := (Nat.pow_dvd_pow_iff_le_right p.prop.one_lt).mp
      (hxP_ord ▸ addOrderOf_dvd_of_nsmul_eq_zero hkill)
    obtain ⟨g₀, hg₀_disj, hg₀_ord, -⟩ :=
      exists_disjointFamily_directSum_zmod_prime_pow (ι := ι_p) p.prop hr1 hr_le
    exact ⟨g₀, hg₀_disj, hg₀_ord⟩

/-- Under `IsCompNonCoHopfianPeriodic ι`, every $n \in o(C_{\mathrm{per}}(\mu, \iota)) \setminus
\{1\}$ is realized by a countably infinite disjoint family of extended additive order $n$. -/
theorem exists_disjointFamily_cherlinFelgnerPeriodic {μ : Nat.Primes → WithTop ℕ+}
    {ι : Nat.Primes → Type u} (hι : IsCompNonCoHopfianPeriodic ι)
    {n : ℕ∞} (hn : n ∈ addOrderSet (Set.univ : Set (CherlinFelgnerPeriodic μ ι)) \ {1}) :
    ∃ g : ℕ → CherlinFelgnerPeriodic μ ι,
      AddGroup.IsDisjointFamily g ∧ ∀ k, extAddOrderOf (g k) = n := by
  -- Step 1: Reduce `n ∈ o(C_per) \ {1}` to a finite order `m ≥ 2` and induct by prime coprimes.
  have hT := isAddTorsion_cherlinFelgnerPeriodic μ ι
  obtain ⟨⟨w₀, -, rfl⟩, hn1⟩ := hn
  have hm_eq : extAddOrderOf w₀ = (addOrderOf w₀ : ℕ∞) := extAddOrderOf_of_isOfFinAddOrder (hT w₀)
  have hm₀_pos : 0 < addOrderOf w₀ := (hT w₀).addOrderOf_pos
  have hm₀_ne1 : addOrderOf w₀ ≠ 1 :=
    fun h1 ↦ hn1 (by rw [Set.mem_singleton_iff, hm_eq, h1, Nat.cast_one])
  let topSet : Set (CherlinFelgnerPeriodic μ ι) := (⊤ : AddSubgroup (CherlinFelgnerPeriodic μ ι))
  have hm₀_mem : ((addOrderOf w₀ : ℕ) : ℕ∞) ∈ addOrderSet topSet := ⟨w₀, trivial, hm_eq⟩
  suffices hind : ∀ m : ℕ, 2 ≤ m → (m : ℕ∞) ∈ addOrderSet topSet →
      ∃ g : ℕ → CherlinFelgnerPeriodic μ ι,
        AddGroup.IsDisjointFamily g ∧ ∀ k, addOrderOf (g k) = m by
    obtain ⟨g, hg_disj, hg_ord⟩ := hind (addOrderOf w₀) (by omega) hm₀_mem
    exact ⟨g, hg_disj, fun k ↦ by rw [hm_eq, (extAddOrderOf_eq_coe_iff hm₀_pos).mpr (hg_ord k)]⟩
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro h2; omega
  | prime_pow p r hp =>
    -- Step 2: Prime power `p ^ r` concentrates at prime `P = ⟨p, hp⟩`, forcing `Infinite (ι P)`.
    intro h2 hmem
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      rw [hr0', pow_zero] at h2
      omega
    obtain ⟨x, -, hx_ext⟩ := hmem
    have hx_ord : addOrderOf x = p ^ r :=
      (extAddOrderOf_eq_coe_iff (pow_pos hp.pos r)).mp hx_ext
    let P : Nat.Primes := ⟨p, hp⟩
    let incl : CherlinFelgnerPrimary P (μ P) (ι P) →+ CherlinFelgnerPeriodic μ ι :=
      DirectSum.of (fun q ↦ CherlinFelgnerPrimary q (μ q) (ι q)) P
    have hx_eq : x = incl (x P) :=
      periodic_eq_of_pow_nsmul_eq_zero (hx_ord ▸ addOrderOf_nsmul_eq_zero x)
    have hxP_ord : addOrderOf (x P) = P.val ^ r :=
      (addOrderOf_injective incl (DirectSum.of_injective P) (x P)).symm.trans
        ((congrArg addOrderOf hx_eq.symm).trans hx_ord)
    have hxP_ne : x P ≠ 0 := ne_zero_of_addOrderOf_eq_prime_pow hp hr1 hxP_ord
    have : Infinite (ι P) :=
      hι P (nontrivial_cherlinFelgnerPrimary_iff.mp ⟨0, x P, hxP_ne.symm⟩)
    obtain ⟨g₀, hg₀_disj, hg₀_ord⟩ :=
      exists_disjointFamily_primary_of_elem (μ P) hr1 (x P) hxP_ord
    exact ⟨fun k ↦ incl (g₀ k), hg₀_disj.map_of_injective (DirectSum.of_injective P),
      fun k ↦ (addOrderOf_injective incl (DirectSum.of_injective P) (g₀ k)).trans (hg₀_ord k)⟩
  | coprime a b ha1 hb1 hcop iha ihb =>
    -- Step 3: Coprime factors `a, b` yield summable disjoint families via
    -- `disjointFamily_add_coprime`.
    intro _ hmem
    obtain ⟨g₁, hg₁_disj, hg₁_ord⟩ :=
      iha (by omega) (AddSubgroup.coe_mem_addOrderSet_of_dvd hmem (by omega) (dvd_mul_right a b))
    obtain ⟨g₂, hg₂_disj, hg₂_ord⟩ :=
      ihb (by omega) (AddSubgroup.coe_mem_addOrderSet_of_dvd hmem (by omega) (dvd_mul_left b a))
    refine ⟨fun k ↦ g₁ k + g₂ k,
      disjointFamily_add_coprime hg₁_disj hg₂_disj hcop hg₁_ord hg₂_ord, fun k ↦ ?_⟩
    have hco : (addOrderOf (g₁ k)).Coprime (addOrderOf (g₂ k)) := by
      rw [hg₁_ord k, hg₂_ord k]
      exact hcop
    rw [(AddCommute.all (g₁ k) (g₂ k)).addOrderOf_add_eq_mul_addOrderOf_of_coprime hco,
      hg₁_ord k, hg₂_ord k]

/-- Under `IsCompNonCoHopfian ι ι₀`, every $n \in o(C(\mu, \iota, \iota_0)) \setminus \{1\}$ is
realized by a countably infinite disjoint family of extended additive order $n$. -/
theorem exists_disjointFamily_cherlinFelgnerGroup {μ : Nat.Primes → WithTop ℕ+}
    {ι : Nat.Primes → Type u} {ι₀ : Type v} (h : IsCompNonCoHopfian ι ι₀)
    {n : ℕ∞} (hn : n ∈ addOrderSet (Set.univ : Set (CherlinFelgnerGroup μ ι ι₀)) \ {1}) :
    ∃ g : ℕ → CherlinFelgnerGroup μ ι ι₀,
      AddGroup.IsDisjointFamily g ∧ ∀ k, extAddOrderOf (g k) = n := by
  obtain ⟨⟨⟨t₀, v₀⟩, -, rfl⟩, hn1⟩ := hn
  by_cases hfin : IsOfFinAddOrder (t₀, v₀)
  · have hv₀_zero : v₀ = 0 :=
      (isOfFinAddOrder_iff_eq_zero v₀).mp (IsOfFinAddOrder.prod_iff.mp hfin).2
    let inlHom := AddMonoidHom.inl (CherlinFelgnerPeriodic μ ι) (⨁ _ : ι₀, ℚ)
    have hinl_inj : Function.Injective inlHom := fun _ _ hxy ↦ congrArg Prod.fst hxy
    have hord_eq : extAddOrderOf (t₀, v₀) = extAddOrderOf t₀ := by
      rw [hv₀_zero]
      exact inlHom.extAddOrderOf_apply_of_injective hinl_inj t₀
    obtain ⟨g₀, hg₀_disj, hg₀_ord⟩ := exists_disjointFamily_cherlinFelgnerPeriodic h.1
      ⟨⟨t₀, Set.mem_univ t₀, rfl⟩, hord_eq ▸ hn1⟩
    exact ⟨fun k ↦ inlHom (g₀ k), hg₀_disj.map_of_injective hinl_inj, fun k ↦
      (inlHom.extAddOrderOf_apply_of_injective hinl_inj (g₀ k)).trans
        ((hg₀_ord k).trans hord_eq.symm)⟩
  · have hord_top : extAddOrderOf (t₀, v₀) = ⊤ := extAddOrderOf_eq_top_iff.mpr hfin
    have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ hfin <|
      IsOfFinAddOrder.prod_iff.mpr ⟨isAddTorsion_cherlinFelgnerPeriodic μ ι t₀,
        hv0 ▸ IsOfFinAddOrder.zero⟩
    have hne_ι₀ : Nonempty ι₀ := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hv₀_ne (Subsingleton.elim v₀ 0)
    have : Infinite ι₀ := h.2 hne_ι₀
    obtain ⟨g₀, hg₀_disj, hg₀_ord⟩ := exists_disjointFamily_directSum_rat (ι₀ := ι₀)
    let inrHom := AddMonoidHom.inr (CherlinFelgnerPeriodic μ ι) (⨁ _ : ι₀, ℚ)
    have hinr_inj : Function.Injective inrHom := fun _ _ hxy ↦ congrArg Prod.snd hxy
    exact ⟨fun k ↦ inrHom (g₀ k), hg₀_disj.map_of_injective hinr_inj, fun k ↦
      (inrHom.extAddOrderOf_apply_of_injective hinr_inj (g₀ k)).trans
        ((hg₀_ord k).trans hord_top.symm)⟩

end BeaumontAndInfiniteDisjointFamilies

end PaperLib.GroupTheory.Torsion

end
