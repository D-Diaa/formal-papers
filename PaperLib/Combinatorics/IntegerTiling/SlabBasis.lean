module

public import PaperLib.Combinatorics.IntegerTiling.SubgroupReduction
public import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-!
# Periodic Integer Tilings: Slab Restrictions, Projections, and Sliding-Window Reduction

This module develops the top-digit slab calculus for subsets $A \subseteq \mathbb{Z}/M\mathbb{Z}$
and primes $p \mid M$: the slab restriction $R_p(A)$ (elements with vanishing top base-$p$ array
digit), slab projection $\Pi_p(A) \subseteq \mathbb{Z}/(M/p)\mathbb{Z}$, slab slices
$S_{p, k}(A)$, cardinality preservation under $\Phi_{p^{v_p(M)}}(X) \mid A(X)$, cyclotomic divisor
lifting at level $M / p$, and the forward/converse sliding-window criteria relating
$\Phi_{p^{v_p(M)} r}(X) \mid A(X)$ to $\Phi_{p^\beta r}(X) \mid \Pi_p(t + A)(X)$.

## Main declarations

* `ZMod.slabRestrict`, `ZMod.slabRestrict_eq_filter_arrayDigit`,
  `ZMod.injOn_castHom_slabRestrict`: top-digit-$0$ $p$-slab restriction $R_p(A)$.
* `ZMod.slabProj`, `ZMod.slabProj_eq_image_castHom`, `ZMod.card_slabProj`,
  `ZMod.card_slabRestrict_of_cyclotomic_dvd`, `ZMod.card_slabProj_of_cyclotomic_dvd`:
  slab projection $\Pi_p(A)$ and $|R_p(A)| = |\Pi_p(A)| = |A| / p$.
* `ZMod.slabSlice`, `ZMod.slabSlice_zero`, `ZMod.slabSlice_eq_vadd_slabRestrict`,
  `ZMod.setMaskPoly_eq_sum_slabSlice`: top-digit-$k$ slab slices and slice partition of $A(X)$.
* `ZMod.X_pow_sub_one_dvd_setMaskPoly_slabRestrict_sub_slabProj`,
  `ZMod.cyclotomic_dvd_setMaskPoly_slabProj_iff`,
  `ZMod.cyclotomic_dvd_setMaskPoly_of_forall_slabProj`: $X^{M/p}-1$ congruence and divisor
  lifting for $d \mid M / p$.
* `ZMod.aeval_setMaskPoly_slabProj_of_cyclotomic_dvd`,
  `ZMod.cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd`,
  `ZMod.cyclotomic_mul_pow_factorization_dvd_of_forall_slabProj`: sliding-window evaluation
  identity and converse theorem for $\Phi_{p^{v_p(M)} r}(X) \mid A(X)$.
* `ZMod.exists_slabProj_cyclotomic_witness_zmod_twelve`,
  `ZMod.exists_slabProj_not_cyclotomic_witness_zmod_twelve`: `[Nontrivial]` witnesses on
  $\mathbb{Z}/12\mathbb{Z}$.
-/

@[expose] public section

namespace ZMod

open Polynomial
open scoped Pointwise

private lemma neZero_div_of_dvd {M p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M) :
    NeZero (M / p) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩

private lemma factorization_div_prime_self {M p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M) :
    (M / p).factorization p = M.factorization p - 1 := by
  have h : M.factorization p = p.factorization p + (M / p).factorization p := by
    conv_lhs => rw [← Nat.mul_div_cancel' hpM]
    rw [Nat.factorization_mul hp.ne_zero (neZero_div_of_dvd hp hpM).ne, Finsupp.add_apply]
  rw [hp.factorization_self] at h; lia

private lemma factorization_div_prime_of_ne {M p q : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M)
    (hqp : q ≠ p) : (M / p).factorization q = M.factorization q := by
  have h : M.factorization q = p.factorization q + (M / p).factorization q := by
    conv_lhs => rw [← Nat.mul_div_cancel' hpM]
    rw [Nat.factorization_mul hp.ne_zero (neZero_div_of_dvd hp hpM).ne, Finsupp.add_apply]
  rw [hp.factorization, Finsupp.single_apply, ite_eq_right_iff.mpr fun e ↦ absurd e.symm hqp,
    zero_add] at h
  exact h.symm

private lemma div_prime_eq_pow_sub_one_mul_primeCofactor {M p : ℕ} [NeZero M] (hp : p.Prime)
    (hpM : p ∣ M) : M / p = p ^ (M.factorization p - 1) * primeCofactor M p := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  have hmul : p * (p ^ (M.factorization p - 1) * primeCofactor M p) = p * (M / p) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, pow_factorization_mul_primeCofactor,
      Nat.mul_div_cancel' hpM]
  exact (Nat.eq_of_mul_eq_mul_left hp.pos hmul).symm

section SlabRestrict

variable {M : ℕ}

/-- The top-digit-$0$ $p$-slab restriction $R_p(A)$ of $A \subseteq \mathbb{Z}/M\mathbb{Z}$,
retaining elements $a \in A$ with $\pi_p(a) < p^{v_p(M) - 1}$. -/
def slabRestrict (p : ℕ) (A : Finset (ZMod M)) : Finset (ZMod M) :=
  A.filter fun a ↦ arrayCoord a p < p ^ (M.factorization p - 1)

theorem slabRestrict_def (p : ℕ) (A : Finset (ZMod M)) :
    slabRestrict p A = A.filter fun a ↦ arrayCoord a p < p ^ (M.factorization p - 1) := rfl

@[simp, grind =]
theorem mem_slabRestrict_iff {p : ℕ} {A : Finset (ZMod M)} {a : ZMod M} :
    a ∈ slabRestrict p A ↔ a ∈ A ∧ arrayCoord a p < p ^ (M.factorization p - 1) := by
  rw [slabRestrict_def, Finset.mem_filter]

/-- The $p$-slab restriction $R_p(A)$ is a subset of $A$. -/
theorem slabRestrict_subset (p : ℕ) (A : Finset (ZMod M)) : slabRestrict p A ⊆ A :=
  fun _ ha ↦ (mem_slabRestrict_iff.mp ha).1

@[simp, grind =]
theorem slabRestrict_empty (p : ℕ) : slabRestrict p (∅ : Finset (ZMod M)) = ∅ := by
  simp [slabRestrict_def]

private lemma arrayCoord_lt_pow_pred_iff_arrayDigit_eq_zero [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (a : ZMod M) :
    arrayCoord a p < p ^ (M.factorization p - 1) ↔
      arrayDigit a p (M.factorization p - 1) = 0 := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  have ha_lt : arrayCoord a p < p ^ (M.factorization p - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hn]; exact arrayCoord_lt a p
  rw [arrayDigit_def, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ha_lt), Nat.div_eq_zero_iff]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (pow_pos hp.pos _).ne'⟩

/-- Membership in `slabRestrict p A` in terms of the top base-$p$ array digit. -/
theorem mem_slabRestrict_iff_arrayDigit [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A : Finset (ZMod M)} {a : ZMod M} :
    a ∈ slabRestrict p A ↔ a ∈ A ∧ arrayDigit a p (M.factorization p - 1) = 0 := by
  rw [mem_slabRestrict_iff, arrayCoord_lt_pow_pred_iff_arrayDigit_eq_zero hp hpM a]

/-- For $M \ne 0$ and prime $p \mid M$, `slabRestrict p A` consists of the elements of $A$ whose
top base-$p$ array digit $\pi_{p, v_p(M) - 1}(a)$ vanishes. -/
theorem slabRestrict_eq_filter_arrayDigit [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (A : Finset (ZMod M)) :
    slabRestrict p A = A.filter fun a ↦ arrayDigit a p (M.factorization p - 1) = 0 := by
  ext a; rw [mem_slabRestrict_iff_arrayDigit hp hpM, Finset.mem_filter]

/-- For $M \ne 0$ and prime $p \mid M$, `ZMod.castHom` to $\mathbb{Z}/(M/p)\mathbb{Z}$ is
injective on `slabRestrict p A`. -/
theorem injOn_castHom_slabRestrict [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hNM : M / p ∣ M) (A : Finset (ZMod M)) :
    Set.InjOn (ZMod.castHom hNM (ZMod (M / p))) (slabRestrict p A) := by
  intro a ha b hb hab
  have hcoord := (mem_grid_iff_forall_arrayCoord_modEq hNM).mp
    (by rw [grid_eq_filter_castHom b hNM, Finset.mem_filter]; exact ⟨Finset.mem_univ a, hab⟩)
  rw [eq_iff_forall_arrayCoord_eq]; intro q hq; have hmod := hcoord q hq
  by_cases hqp : q = p
  · subst hqp; rwa [factorization_div_prime_self hp hpM, Nat.ModEq,
      Nat.mod_eq_of_lt (mem_slabRestrict_iff.mp ha).2,
      Nat.mod_eq_of_lt (mem_slabRestrict_iff.mp hb).2] at hmod
  · rwa [factorization_div_prime_of_ne hp hpM hqp, Nat.ModEq,
      Nat.mod_eq_of_lt (arrayCoord_lt a q), Nat.mod_eq_of_lt (arrayCoord_lt b q)] at hmod

end SlabRestrict

section SlabProj

variable {M : ℕ}

/-- The slab projection $\Pi_p(A) \subseteq \mathbb{Z}/(M/p)\mathbb{Z}$ obtained by reducing
the top-digit-$0$ $p$-slab restriction $R_p(A)$ modulo $M / p$. -/
def slabProj (p : ℕ) (A : Finset (ZMod M)) : Finset (ZMod (M / p)) :=
  (slabRestrict p A).image fun a ↦ (a.val : ZMod (M / p))

theorem slabProj_def (p : ℕ) (A : Finset (ZMod M)) :
    slabProj p A = (slabRestrict p A).image fun a ↦ (a.val : ZMod (M / p)) := rfl

@[simp, grind =]
theorem mem_slabProj_iff {p : ℕ} {A : Finset (ZMod M)} {y : ZMod (M / p)} :
    y ∈ slabProj p A ↔ ∃ a ∈ slabRestrict p A, (a.val : ZMod (M / p)) = y := by
  rw [slabProj_def, Finset.mem_image]

@[simp, grind =]
theorem slabProj_empty (p : ℕ) : slabProj p (∅ : Finset (ZMod M)) = ∅ := by simp [slabProj_def]

/-- For $M \ne 0$ and $M / p \mid M$, `slabProj p A` is the image of `slabRestrict p A` under
`ZMod.castHom`. -/
theorem slabProj_eq_image_castHom [NeZero M] {p : ℕ} (hNM : M / p ∣ M) (A : Finset (ZMod M)) :
    slabProj p A = (slabRestrict p A).image (ZMod.castHom hNM (ZMod (M / p))) := by
  rw [slabProj_def]; exact Finset.image_congr fun a _ ↦ natCast_val_eq_castHom hNM a

/-- For $M \ne 0$ and prime $p \mid M$, $|\Pi_p(A)| = |R_p(A)|$. -/
theorem card_slabProj [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) (A : Finset (ZMod M)) :
    (slabProj p A).card = (slabRestrict p A).card := by
  have hNM : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  rw [slabProj_eq_image_castHom hNM]
  exact Finset.card_image_of_injOn (injOn_castHom_slabRestrict hp hpM hNM A)

private lemma arrayCoord_natCast_mul_primeCofactor {p r : ℕ} (hp : p.Prime)
    (hr : r < p ^ M.factorization p) :
    arrayCoord ((r : ZMod M) * (primeCofactor M p : ZMod M)) p = r := by
  have : NeZero (p ^ M.factorization p) := ⟨(pow_pos hp.pos _).ne'⟩
  rw [arrayCoord_def, arrayCoordMod_natCast_mul_primeCofactor_self, ZMod.val_natCast_of_lt hr]

private lemma pairwiseDisjoint_inter_plane [NeZero M] {p k : ℕ} (hp : p.Prime)
    (hk : k ≤ M.factorization p) (A : Finset (ZMod M)) {m : ℕ} (hm : m ≤ k) :
    Set.PairwiseDisjoint (Finset.range (p ^ m) : Set ℕ)
      fun r ↦ A ∩ plane p k ((r : ZMod M) * (primeCofactor M p : ZMod M)) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂; rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  have hle := Nat.pow_le_pow_right hp.pos (hm.trans hk)
  have hle_k := Nat.pow_le_pow_right hp.pos hm
  have h1 := (mem_plane_iff_arrayCoord_modEq hp hk).mp (Finset.mem_inter.mp ha₁).2
  have h2 := (mem_plane_iff_arrayCoord_modEq hp hk).mp (Finset.mem_inter.mp ha₂).2
  rw [arrayCoord_natCast_mul_primeCofactor hp (hr₁.trans_le hle), Nat.ModEq,
    Nat.mod_eq_of_lt (hr₁.trans_le hle_k)] at h1
  rw [arrayCoord_natCast_mul_primeCofactor hp (hr₂.trans_le hle), Nat.ModEq,
    Nat.mod_eq_of_lt (hr₂.trans_le hle_k)] at h2
  exact hne (h1.symm.trans h2)

/-- If $M \ne 0$, $p \mid M$ is prime, and $\Phi_{p^{v_p(M)}}(X) \mid A(X)$, then
$p \cdot |R_p(A)| = |A|$. -/
theorem mul_card_slabRestrict_of_cyclotomic_dvd [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A : Finset (ZMod M)}
    (hcyc : Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A) :
    p * (slabRestrict p A).card = A.card := by
  classical
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  set m := M.factorization p - 1; have hm_lt : m < M.factorization p := by lia
  have hpow_le : p ^ m ≤ p ^ M.factorization p := Nat.pow_le_pow_right hp.pos hm_lt.le
  let pt : ℕ → ZMod M := fun r ↦ (r : ZMod M) * (primeCofactor M p : ZMod M)
  have hpt : ∀ r < p ^ m, arrayCoord (pt r) p = r := fun r hr ↦
    arrayCoord_natCast_mul_primeCofactor hp (hr.trans_le hpow_le)
  have hunif := (cyclotomic_prime_pow_dvd_setMaskPoly_iff hp hn (Nat.ordProj_dvd M p) A).mp hcyc
  have hres : slabRestrict p A =
      (Finset.range (p ^ m)).biUnion fun r ↦ A ∩ plane p (M.factorization p) (pt r) := by
    ext a; simp only [mem_slabRestrict_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    refine ⟨fun ⟨haA, ha_lt⟩ ↦ ⟨arrayCoord a p, ha_lt, haA,
      (mem_plane_iff_arrayCoord_modEq hp le_rfl).mpr (by rw [hpt _ ha_lt])⟩,
      fun ⟨r, hr, haA, hap⟩ ↦ ?_⟩
    rw [mem_plane_iff_arrayCoord_modEq hp le_rfl, hpt r hr, Nat.ModEq,
      Nat.mod_eq_of_lt (arrayCoord_lt a p), Nat.mod_eq_of_lt (hr.trans_le hpow_le)] at hap
    exact ⟨haA, hap ▸ hr⟩
  have hA : A = (Finset.range (p ^ m)).biUnion fun r ↦ A ∩ plane p m (pt r) := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    refine ⟨fun haA ↦ ⟨arrayCoord a p % p ^ m, Nat.mod_lt _ (pow_pos hp.pos m), haA, ?_⟩,
      fun ⟨_, _, haA, _⟩ ↦ haA⟩
    rw [mem_plane_iff_arrayCoord_modEq hp hm_lt.le, hpt _ (Nat.mod_lt _ (pow_pos hp.pos m)),
      Nat.ModEq, Nat.mod_mod]
  calc p * (slabRestrict p A).card
      = ∑ r ∈ Finset.range (p ^ m), p * (A ∩ plane p (M.factorization p) (pt r)).card := by
          rw [hres, Finset.card_biUnion (pairwiseDisjoint_inter_plane hp le_rfl A hm_lt.le),
            Finset.mul_sum]
    _ = ∑ r ∈ Finset.range (p ^ m), (A ∩ plane p m (pt r)).card :=
          Finset.sum_congr rfl fun r _ ↦ by simpa [m] using hunif (pt r)
    _ = A.card := by
          rw [← Finset.card_biUnion (pairwiseDisjoint_inter_plane hp hm_lt.le A le_rfl), ← hA]

/-- If $M \ne 0$, $p \mid M$ is prime, and $\Phi_{p^{v_p(M)}}(X) \mid A(X)$, then $p \mid |A|$ and
$|R_p(A)| = |A| / p$. -/
theorem card_slabRestrict_of_cyclotomic_dvd [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A : Finset (ZMod M)}
    (hcyc : Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A) :
    p ∣ A.card ∧ (slabRestrict p A).card = A.card / p := by
  have hmul := mul_card_slabRestrict_of_cyclotomic_dvd hp hpM hcyc
  exact ⟨⟨(slabRestrict p A).card, hmul.symm⟩, by rw [← hmul, Nat.mul_div_cancel_left _ hp.pos]⟩

/-- If $M \ne 0$, $p \mid M$ is prime, and $\Phi_{p^{v_p(M)}}(X) \mid A(X)$, then $p \mid |A|$ and
$|\Pi_p(A)| = |A| / p$. -/
theorem card_slabProj_of_cyclotomic_dvd [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A : Finset (ZMod M)}
    (hcyc : Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A) :
    p ∣ A.card ∧ (slabProj p A).card = A.card / p := by
  have hres := card_slabRestrict_of_cyclotomic_dvd hp hpM hcyc
  exact ⟨hres.1, (card_slabProj hp hpM A).trans hres.2⟩

end SlabProj

section SlabSlice

variable {M : ℕ}

/-- The top-digit-$k$ $p$-slab slice $S_{p, k}(A)$ of $A \subseteq \mathbb{Z}/M\mathbb{Z}$,
retaining elements $a \in A$ with $\pi_{p, v_p(M) - 1}(a) = k$. -/
def slabSlice (p k : ℕ) (A : Finset (ZMod M)) : Finset (ZMod M) :=
  A.filter fun a ↦ arrayDigit a p (M.factorization p - 1) = k

theorem slabSlice_def (p k : ℕ) (A : Finset (ZMod M)) :
    slabSlice p k A = A.filter fun a ↦ arrayDigit a p (M.factorization p - 1) = k := rfl

@[simp, grind =]
theorem mem_slabSlice_iff {p k : ℕ} {A : Finset (ZMod M)} {a : ZMod M} :
    a ∈ slabSlice p k A ↔ a ∈ A ∧ arrayDigit a p (M.factorization p - 1) = k := by
  rw [slabSlice_def, Finset.mem_filter]

@[simp, grind =]
theorem slabSlice_empty (p k : ℕ) : slabSlice p k (∅ : Finset (ZMod M)) = ∅ := by
  simp [slabSlice_def]

/-- For $M \ne 0$ and prime $p \mid M$, the $0$-th $p$-slab slice equals `slabRestrict p A`. -/
theorem slabSlice_zero [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) (A : Finset (ZMod M)) :
    slabSlice p 0 A = slabRestrict p A := by
  rw [slabSlice_def, ← slabRestrict_eq_filter_arrayDigit hp hpM A]

private lemma arrayCoord_sub_mul_div_lt_iff_arrayDigit_eq [NeZero M] {p k : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hk : k < p) (a : ZMod M) :
    arrayCoord (a - ((k * (M / p) : ℕ) : ZMod M)) p < p ^ (M.factorization p - 1) ↔
      arrayDigit a p (M.factorization p - 1) = k := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  set m := M.factorization p - 1
  have hm_succ : m + 1 = M.factorization p := Nat.sub_add_cancel hn
  have hm_pos : 0 < p ^ m := pow_pos hp.pos m
  have : NeZero (p ^ M.factorization p) := ⟨(pow_pos hp.pos _).ne'⟩
  set y : ZMod M := ((k * (M / p) : ℕ) : ZMod M)
  have hkm : k * p ^ m < p ^ M.factorization p := by
    calc k * p ^ m < p * p ^ m := (Nat.mul_lt_mul_right hm_pos).mpr hk
      _ = p ^ M.factorization p := by rw [← pow_succ', hm_succ]
  have hy_coord : arrayCoord y p = k * p ^ m := by
    rw [arrayCoord_def, show y = ((k * p ^ m : ℕ) : ZMod M) * (primeCofactor M p : ZMod M) by
        rw [← Nat.cast_mul, mul_assoc, ← div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM],
      arrayCoordMod_natCast_mul_primeCofactor_self, ZMod.val_natCast_of_lt hkm]
  refine ⟨fun hlt ↦ ?_, fun hdk ↦ ?_⟩
  · have hsum_lt : arrayCoord (a - y) p + k * p ^ m < p ^ M.factorization p := by
      calc arrayCoord (a - y) p + k * p ^ m < (k + 1) * p ^ m := by rw [add_one_mul]; lia
        _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
        _ = p ^ M.factorization p := by rw [← pow_succ', hm_succ]
    have hac : arrayCoord a p = arrayCoord (a - y) p + k * p ^ m := by
      conv_lhs => rw [(sub_add_cancel a y).symm, arrayCoord_add_eq_mod, hy_coord,
        Nat.mod_eq_of_lt hsum_lt]
    rw [arrayDigit_def, hac, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.mod_eq_of_lt hk]
  · have hd_eq : arrayDigit a p m = arrayCoord a p / p ^ m := by
      rw [arrayDigit_def]; refine Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)
      rw [← pow_succ, hm_succ]; exact arrayCoord_lt a p
    have hr : arrayCoord a p % p ^ m < p ^ m := Nat.mod_lt _ hm_pos
    have ha_decomp : arrayCoord a p % p ^ m + k * p ^ m = arrayCoord a p := by
      rw [← hdk, hd_eq, mul_comm, add_comm]; exact Nat.div_add_mod (arrayCoord a p) (p ^ m)
    have hm := arrayCoord_sub_mod a y p
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, hy_coord, ← ha_decomp, Nat.cast_add] at hm
    have hval := congrArg ZMod.val (add_right_cancel hm)
    rw [ZMod.val_natCast_of_lt (arrayCoord_lt (a - y) p),
      ZMod.val_natCast_of_lt (hr.trans_le (Nat.pow_le_pow_right hp.pos (by lia)))] at hval
    exact hval ▸ hr

/-- Relating `slabSlice` and `slabRestrict` under coset shifts: for $M \ne 0$, prime $p \mid M$,
and $k < p$, $S_{p, k}(A) = (k(M/p)) + R_p((-k(M/p)) + A)$. -/
theorem slabSlice_eq_vadd_slabRestrict [NeZero M] {p k : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hk : k < p) (A : Finset (ZMod M)) :
    slabSlice p k A =
      ((k * (M / p) : ℕ) : ZMod M) +ᵥ slabRestrict p (-((k * (M / p) : ℕ) : ZMod M) +ᵥ A) := by
  ext a; rw [mem_slabSlice_iff, Finset.mem_vadd_finset]
  simp only [vadd_eq_add, mem_slabRestrict_iff, Finset.mem_vadd_finset]
  refine ⟨fun ⟨haA, had⟩ ↦ ⟨a - ((k * (M / p) : ℕ) : ZMod M),
    ⟨⟨a, haA, by ring⟩, (arrayCoord_sub_mul_div_lt_iff_arrayDigit_eq hp hpM hk a).mpr had⟩,
    by ring⟩, ?_⟩
  rintro ⟨b, ⟨⟨a', ha'A, ha'b⟩, hb_lt⟩, hba⟩
  obtain rfl : a' = a := by linear_combination ha'b + hba
  have hb_eq : b = a' - ((k * (M / p) : ℕ) : ZMod M) := by linear_combination -ha'b
  exact ⟨ha'A, (arrayCoord_sub_mul_div_lt_iff_arrayDigit_eq hp hpM hk a').mp (hb_eq ▸ hb_lt)⟩

/-- Partition of $A \subseteq \mathbb{Z}/M\mathbb{Z}$ into its $p$ top-digit slab slices
$S_{p, k}(A)$ ($0 \le k < p$), yielding $A(X) = \sum_{k = 0}^{p - 1} S_{p, k}(A)(X)$. -/
theorem setMaskPoly_eq_sum_slabSlice {p : ℕ} (hp : p.Prime) (A : Finset (ZMod M)) :
    setMaskPoly A = ∑ k ∈ Finset.range p, setMaskPoly (slabSlice p k A) := by
  have hbi : (Finset.range p).biUnion (fun k ↦ slabSlice p k A) = A := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_range, mem_slabSlice_iff]
    exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha,
      fun ha ↦ ⟨arrayDigit a p (M.factorization p - 1), arrayDigit_lt a hp _, ha, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) fun k ↦ slabSlice p k A := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
    exact hne ((mem_slabSlice_iff.mp ha₁).2.symm.trans (mem_slabSlice_iff.mp ha₂).2)
  conv_lhs => rw [← hbi, setMaskPoly_def, Finset.sum_biUnion hdisj]
  simp_rw [setMaskPoly_def]

end SlabSlice

section PolynomialSlidingWindow

variable {M : ℕ}

/-- Pushing the indicator weight of `slabRestrict p A` forward modulo $M / p$ yields the indicator
weight of `slabProj p A`. -/
theorem inducedWeight_setWeight_slabRestrict [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (A : Finset (ZMod M)) :
    inducedWeight (M / p) (setWeight (slabRestrict p A)) = setWeight (slabProj p A) := by
  have hNM : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  have hinj := injOn_castHom_slabRestrict hp hpM hNM A
  ext y; rw [inducedWeight_eq_sum_castHom hNM, setWeight_apply]
  by_cases hy : y ∈ slabProj p A
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    rw [slabProj_eq_image_castHom hNM, Finset.mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp [setWeight_apply, ha]
    · intro b hb_mem hba
      by_cases hb : b ∈ slabRestrict p A
      · rw [Finset.mem_filter] at hb_mem; exact absurd (hinj hb ha hb_mem.2) hba
      · simp [setWeight_apply, hb]
    · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha_not : a ∉ slabRestrict p A := fun h ↦ hy <| by
      rw [slabProj_eq_image_castHom hNM, Finset.mem_image]
      exact ⟨a, h, (Finset.mem_filter.mp ha).2⟩
    simp [setWeight_apply, ha_not]

/-- For $M \ne 0$ and prime $p \mid M$, the mask polynomials of `slabRestrict p A` and
`slabProj p A` are congruent modulo $X^{M / p} - 1$. -/
theorem X_pow_sub_one_dvd_setMaskPoly_slabRestrict_sub_slabProj [NeZero M] {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (A : Finset (ZMod M)) :
    (X ^ (M / p) - 1 : Polynomial ℤ) ∣
      setMaskPoly (slabRestrict p A) - setMaskPoly (slabProj p A) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  rw [setMaskPoly_eq_maskPoly, setMaskPoly_eq_maskPoly,
    ← inducedWeight_setWeight_slabRestrict hp hpM A]
  exact X_pow_sub_one_dvd_maskPoly_sub_inducedWeight (Nat.div_dvd_of_dvd hpM) _

/-- For $M \ne 0$, prime $p \mid M$, and $d \mid M / p$ with $1 \le d$, $\Phi_d(X)$ divides
the mask polynomial of `slabProj p A` if and only if it divides that of `slabRestrict p A`. -/
theorem cyclotomic_dvd_setMaskPoly_slabProj_iff [NeZero M] {p d : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hd : d ∣ M / p) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly (slabProj p A) ↔
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly (slabRestrict p A) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  rw [setMaskPoly_eq_maskPoly, setMaskPoly_eq_maskPoly,
    ← inducedWeight_setWeight_slabRestrict hp hpM A]
  exact cyclotomic_dvd_maskPoly_inducedWeight_iff (Nat.div_dvd_of_dvd hpM) hd _

private lemma cyclotomic_dvd_setMaskPoly_vadd_iff_of_one_le [NeZero M] (t : ZMod M)
    (A : Finset (ZMod M)) {s : ℕ} (hsM : s ∣ M) (hs1 : 1 ≤ s) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly (t +ᵥ A) ↔
      Polynomial.cyclotomic s ℤ ∣ setMaskPoly A := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_gt
  · have h1 : ∀ S : Finset (ZMod M), Polynomial.cyclotomic 1 ℤ ∣ setMaskPoly S ↔ S = ∅ :=
      fun S ↦ ⟨fun ⟨Q, hQ⟩ ↦ by
        have hev := congrArg (eval 1) hQ
        rw [eval_one_setMaskPoly, eval_mul, cyclotomic_one] at hev; norm_num at hev; exact hev,
        fun h ↦ by simp [h]⟩
    rw [h1, h1, ← Finset.card_eq_zero, ← Finset.card_eq_zero, Finset.card_vadd_finset]
  · exact cyclotomic_dvd_setMaskPoly_vadd_iff t A hsM hs_gt

/-- Lifting cyclotomic divisors $d \mid M / p$ ($1 \le d$) from all $p$ coset-shifted slab
projections $\Pi_p((k(M/p)) + A)$ ($0 \le k < p$) to $A$. -/
theorem cyclotomic_dvd_setMaskPoly_of_forall_slabProj [NeZero M] {p d : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hd : d ∣ M / p) (hd1 : 1 ≤ d) (A : Finset (ZMod M))
    (hproj : ∀ k < p,
      Polynomial.cyclotomic d ℤ ∣
        setMaskPoly (slabProj p (((k * (M / p) : ℕ) : ZMod M) +ᵥ A))) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly A := by
  rw [setMaskPoly_eq_sum_slabSlice hp A]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [slabSlice_eq_vadd_slabRestrict hp hpM hk A,
    cyclotomic_dvd_setMaskPoly_vadd_iff_of_one_le _ _ (hd.trans (Nat.div_dvd_of_dvd hpM)) hd1,
    ← cyclotomic_dvd_setMaskPoly_slabProj_iff hp hpM hd]
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hproj 0 hp.pos
  · have hneg : -((k * (M / p) : ℕ) : ZMod M) = (((p - k) * (M / p) : ℕ) : ZMod M) := by
      symm; rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← Nat.add_mul,
        Nat.sub_add_cancel hk.le, Nat.mul_div_cancel' hpM, ZMod.natCast_self]
    rw [hneg]; exact hproj (p - k) (Nat.sub_lt hp.pos (Nat.pos_of_ne_zero hk0))

private lemma aeval_setMaskPoly_slabProj_eq_slabRestrict [NeZero M] {p d : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hd : d ∣ M / p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (B : Finset (ZMod M)) :
    Polynomial.aeval ζ (setMaskPoly (slabProj p B)) =
      Polynomial.aeval ζ (setMaskPoly (slabRestrict p B)) := by
  rcases X_pow_sub_one_dvd_setMaskPoly_slabRestrict_sub_slabProj hp hpM B with ⟨Q, hQ⟩
  have hev := congrArg (Polynomial.aeval ζ) hQ
  rw [map_sub, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X,
    (hζ.pow_eq_one_iff_dvd (M / p)).mpr hd, sub_self, zero_mul, sub_eq_zero] at hev
  exact hev.symm

private def crtPair (M p : ℕ) (u : ℕ) (y : ZMod (primeCofactor M p)) : ZMod M :=
  ((u : ZMod M) * (primeCofactor M p : ZMod M)) +
    ((y.val : ZMod M) * ((p ^ M.factorization p : ℕ) : ZMod M))

private noncomputable def crtSliceSum (M p : ℕ) [NeZero (primeCofactor M p)] (ω : ℂ)
    (B : Finset (ZMod M)) (u : ℕ) : ℂ :=
  ∑ y : ZMod (primeCofactor M p),
    if crtPair M p u y ∈ B then ω ^ (y.val * p ^ M.factorization p) else 0

private lemma arrayCoord_crtPair {p : ℕ} {u : ℕ} (hu : u < p ^ M.factorization p)
    (y : ZMod (primeCofactor M p)) : arrayCoord (crtPair M p u y) p = u := by
  have : NeZero (p ^ M.factorization p) := ⟨(Nat.ordProj_pos M p).ne'⟩
  have h0 : arrayCoordMod M p
      ((y.val : ZMod M) * ((p ^ M.factorization p : ℕ) : ZMod M)) = 0 := by
    rw [arrayCoordMod_eq_iff, zero_mul, map_mul, map_natCast, map_natCast,
      ZMod.natCast_self, mul_zero]
  rw [arrayCoord_def, crtPair, map_add, arrayCoordMod_natCast_mul_primeCofactor_self, h0,
    add_zero, ZMod.val_natCast_of_lt hu]

private lemma injOn_crtPair (p : ℕ) [NeZero (primeCofactor M p)] :
    Set.InjOn (fun q : ℕ × ZMod (primeCofactor M p) ↦ crtPair M p q.1 q.2)
      ((Finset.range (p ^ M.factorization p) ×ˢ
        (Finset.univ : Finset (ZMod (primeCofactor M p))) : Finset _) : Set _) := by
  rintro ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂ heq
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
  have hu : u₁ = u₂ := by
    have h := congrArg (fun x ↦ arrayCoord x p) heq
    rwa [arrayCoord_crtPair h₁.1 y₁, arrayCoord_crtPair h₂.1 y₂] at h
  have hcast : ∀ u y, ZMod.castHom (primeCofactor_dvd M p) (ZMod (primeCofactor M p))
      (crtPair M p u y) = y * ((p ^ M.factorization p : ℕ) : ZMod (primeCofactor M p)) := by
    intro u y
    rw [crtPair, map_add, map_mul, map_mul]
    simp_rw [map_natCast]
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  have hy : y₁ = y₂ := by
    have h := congrArg (ZMod.castHom (primeCofactor_dvd M p) (ZMod (primeCofactor M p))) heq
    rw [hcast, hcast] at h
    exact (ZMod.coe_unitOfCoprime (p ^ M.factorization p)
      (coprime_primeCofactor_pow_factorization M p).symm ▸ Units.isUnit _).mul_right_cancel h
  exact Prod.ext hu hy

private lemma image_crtPair_eq_univ [NeZero M] (p : ℕ) [NeZero (primeCofactor M p)] :
    (Finset.range (p ^ M.factorization p) ×ˢ
      (Finset.univ : Finset (ZMod (primeCofactor M p)))).image
      (fun q ↦ crtPair M p q.1 q.2) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (injOn_crtPair (M := M) p), Finset.card_product,
    Finset.card_range, Finset.card_univ, ZMod.card, ZMod.card,
    pow_factorization_mul_primeCofactor]

private lemma crtSliceSum_vadd_neg (p : ℕ) [NeZero (primeCofactor M p)] (ω : ℂ)
    (A : Finset (ZMod M)) (s v : ℕ) :
    crtSliceSum M p ω (-((s : ZMod M) * (primeCofactor M p : ZMod M)) +ᵥ A) v =
      crtSliceSum M p ω A ((s + v) % p ^ M.factorization p) := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmod : ((v + s : ℕ) : ZMod M) * (primeCofactor M p : ZMod M) =
      (((s + v) % p ^ M.factorization p : ℕ) : ZMod M) * (primeCofactor M p : ZMod M) := by
    conv_lhs => rw [add_comm v s, (Nat.mod_add_div (s + v) (p ^ M.factorization p)).symm,
      Nat.cast_add, Nat.cast_mul, add_mul]
    have hm : ((p ^ M.factorization p : ℕ) : ZMod M) * (primeCofactor M p : ZMod M) = 0 := by
      rw [← Nat.cast_mul, pow_factorization_mul_primeCofactor, ZMod.natCast_self]
    have hz : ((p ^ M.factorization p : ℕ) : ZMod M) *
        (((s + v) / p ^ M.factorization p : ℕ) : ZMod M) * (primeCofactor M p : ZMod M) = 0 := by
      linear_combination ((((s + v) / p ^ M.factorization p : ℕ) : ZMod M)) * hm
    rw [hz, add_zero]
  have hshift : crtPair M p v y - (-((s : ZMod M) * (primeCofactor M p : ZMod M))) =
      crtPair M p ((s + v) % p ^ M.factorization p) y := by
    rw [sub_neg_eq_add, crtPair, crtPair, ← hmod, Nat.cast_add]; ring
  have hiff : crtPair M p v y ∈ -((s : ZMod M) * (primeCofactor M p : ZMod M)) +ᵥ A ↔
      crtPair M p ((s + v) % p ^ M.factorization p) y ∈ A := by
    rw [Finset.mem_vadd_finset]
    refine ⟨fun ⟨a, ha, hta⟩ ↦ ?_, fun hA ↦ ⟨_, hA, by rw [vadd_eq_add, ← hshift]; ring⟩⟩
    rw [vadd_eq_add] at hta
    obtain rfl : a = crtPair M p ((s + v) % p ^ M.factorization p) y := by
      linear_combination hta + hshift
    exact ha
  simp only [hiff]

private lemma aeval_setMaskPoly_eq_crtSliceSum [NeZero M] (p : ℕ) [NeZero (primeCofactor M p)]
    {ζ : ℂ} (hζM : ζ ^ M = 1) (B : Finset (ZMod M)) :
    Polynomial.aeval ζ (setMaskPoly B) =
      ∑ u ∈ Finset.range (p ^ M.factorization p),
        crtSliceSum M p ζ B u * (ζ ^ primeCofactor M p) ^ u := by
  have hsum : Polynomial.aeval ζ (setMaskPoly B) =
      ∑ x : ZMod M, if x ∈ B then ζ ^ x.val else 0 := by
    rw [setMaskPoly_def, map_sum]
    simp_rw [map_pow, Polynomial.aeval_X, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, ← image_crtPair_eq_univ p, Finset.sum_image (injOn_crtPair (M := M) p),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [crtSliceSum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hB
  · set nv := u * primeCofactor M p + y.val * p ^ M.factorization p
    have hcast : crtPair M p u y = (nv : ZMod M) := by rw [crtPair]; push_cast [nv]; rfl
    have hpow : ζ ^ nv = ζ ^ (crtPair M p u y).val := by
      calc ζ ^ nv = ζ ^ (M * (nv / M) + nv % M) := by rw [Nat.div_add_mod]
        _ = ζ ^ (crtPair M p u y).val := by
              rw [pow_add, pow_mul, hζM, one_pow, one_mul, hcast, ZMod.val_natCast]
    rw [← hpow, pow_add, ← pow_mul, mul_comm (primeCofactor M p) u, mul_comm]
  · rw [zero_mul]

private lemma aeval_setMaskPoly_mul_eq_crtSliceSum [NeZero M] (p : ℕ) [NeZero (primeCofactor M p)]
    {r : ℕ} (hrMp : r ∣ primeCofactor M p) {η ω : ℂ} (hη : η ^ p ^ M.factorization p = 1)
    (hω : ω ^ r = 1) (B : Finset (ZMod M)) :
    Polynomial.aeval (η * ω) (setMaskPoly B) =
      ∑ u ∈ Finset.range (p ^ M.factorization p),
        crtSliceSum M p ω B u * (η ^ primeCofactor M p) ^ u := by
  have hωMp : ω ^ primeCofactor M p = 1 := by
    rcases hrMp with ⟨k, hk⟩; rw [hk, pow_mul, hω, one_pow]
  have hηωM : (η * ω) ^ M = 1 := by
    rw [← pow_factorization_mul_primeCofactor M p, mul_pow, pow_mul, hη, one_pow, one_mul,
      mul_comm, pow_mul, hωMp, one_pow]
  rw [aeval_setMaskPoly_eq_crtSliceSum p hηωM B]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mul_pow, hωMp, mul_one]; refine congrArg (· * _) (Finset.sum_congr rfl fun y _ ↦ ?_)
  split_ifs
  · rw [mul_pow, mul_comm y.val (p ^ M.factorization p), pow_mul, pow_mul, hη, one_pow, one_mul]
  · rfl

private lemma aeval_setMaskPoly_slabRestrict_eq_crtSliceSum [NeZero M] {p : ℕ} (hp : p.Prime)
    [NeZero (primeCofactor M p)] {ζ : ℂ} (hζM : ζ ^ M = 1) (B : Finset (ZMod M)) :
    Polynomial.aeval ζ (setMaskPoly (slabRestrict p B)) =
      ∑ u ∈ Finset.range (p ^ (M.factorization p - 1)),
        crtSliceSum M p ζ B u * (ζ ^ primeCofactor M p) ^ u := by
  have hm_le : p ^ (M.factorization p - 1) ≤ p ^ M.factorization p :=
    Nat.pow_le_pow_right hp.pos (Nat.sub_le _ 1)
  rw [aeval_setMaskPoly_eq_crtSliceSum p hζM (slabRestrict p B),
    ← Finset.sum_range_add_sum_Ico _ hm_le]
  have htail : ∑ u ∈ Finset.Ico (p ^ (M.factorization p - 1)) (p ^ M.factorization p),
      crtSliceSum M p ζ (slabRestrict p B) u * (ζ ^ primeCofactor M p) ^ u = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ ↦ ?_) _
    rw [Finset.mem_Ico] at hu
    have hnot : crtPair M p u y ∉ slabRestrict p B := fun h ↦ by
      have := (mem_slabRestrict_iff.mp h).2; rw [arrayCoord_crtPair hu.2 y] at this; lia
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ congrArg (· * _) (Finset.sum_congr rfl fun y _ ↦ ?_)
  have hmem : crtPair M p u y ∈ slabRestrict p B ↔ crtPair M p u y ∈ B := by
    rw [mem_slabRestrict_iff, arrayCoord_crtPair ((Finset.mem_range.mp hu).trans_le hm_le) y]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_range.mp hu⟩⟩
  simp only [hmem]

private lemma isPrimitiveRoot_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) {α β : ℂ}
    (hα : IsPrimitiveRoot α a) (hβ : IsPrimitiveRoot β b) :
    IsPrimitiveRoot (α * β) (a * b) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [mul_pow, pow_mul, hα.pow_eq_one, one_pow, one_mul, mul_comm a b, pow_mul,
    hβ.pow_eq_one, one_pow], fun l hl ↦ ?_⟩
  have h1 : α ^ (b * l) = 1 := by
    have h : α ^ (b * l) * (β ^ b) ^ l = 1 := calc
      α ^ (b * l) * (β ^ b) ^ l = (α * β) ^ (l * b) := by
          rw [← pow_mul, mul_comm b l, mul_pow]
      _ = 1 := by rw [pow_mul, hl, one_pow]
    rwa [hβ.pow_eq_one, one_pow, mul_one] at h
  have h2 : β ^ (a * l) = 1 := by
    have h : (α ^ a) ^ l * β ^ (a * l) = 1 := calc
      (α ^ a) ^ l * β ^ (a * l) = (α * β) ^ (l * a) := by
          rw [← pow_mul, mul_comm a l, mul_pow]
      _ = 1 := by rw [pow_mul, hl, one_pow]
    rwa [hα.pow_eq_one, one_pow, one_mul] at h
  exact hcop.mul_dvd_of_dvd_of_dvd
    (hcop.dvd_of_dvd_mul_left ((hα.pow_eq_one_iff_dvd (b * l)).mp h1))
    (hcop.symm.dvd_of_dvd_mul_left ((hβ.pow_eq_one_iff_dvd (a * l)).mp h2))

private lemma exists_pow_eq_of_coprime {a n : ℕ} (ha : a.Coprime n) (hn : 0 < n) {μ : ℂ}
    (hμ : IsPrimitiveRoot μ n) :
    ∃ η : ℂ, IsPrimitiveRoot η n ∧ η ^ a = μ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · exact ⟨1, IsPrimitiveRoot.one, by simpa using hμ.pow_eq_one.symm⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let k : ℕ := (((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod n)ˣ) : ZMod n).val
    have h1 : (k : ZMod n) * (a : ZMod n) = 1 := by rw [← ZMod.coe_unitOfCoprime a ha]; simp [k]
    have hmod : k * a ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simpa [Nat.cast_mul, Nat.cast_one] using h1
    refine ⟨μ ^ k, hμ.pow_of_coprime k (Nat.coprime_of_mul_modEq_one a hmod), ?_⟩
    rw [← pow_mul, ← Nat.div_add_mod (k * a) n, pow_add, pow_mul, hμ.pow_eq_one, one_pow,
      one_mul, hmod, Nat.mod_eq_of_lt hn1, pow_one]

private lemma prod_X_sub_C_dvd_of_forall_eval_zero (s : Finset ℂ) :
    ∀ P : Polynomial ℂ, (∀ μ ∈ s, P.eval μ = 0) → (∏ μ ∈ s, (X - C μ)) ∣ P := by
  classical
  induction s using Finset.induction with
  | empty => intro P _; simp
  | insert a s ha ih =>
    intro P hP; rw [Finset.prod_insert ha]
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr (hP a (Finset.mem_insert_self a s))
    have hQ : ∀ μ ∈ s, Q.eval μ = 0 := fun μ hμ ↦ by
      have hev := hP μ (Finset.mem_insert_of_mem hμ)
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C] at hev
      exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr fun h ↦ ha (h ▸ hμ))
    rw [hPQ]; exact mul_dvd_mul_left _ (ih Q hQ)

private lemma complex_coeff_periodic_of_forall_primitiveRoot_eval_zero {p m : ℕ} (hp : p.Prime)
    (g : ℕ → ℂ)
    (hvan : ∀ μ : ℂ, IsPrimitiveRoot μ (p ^ (m + 1)) →
      (∑ u ∈ Finset.range (p ^ (m + 1)), C (g u) * X ^ u).eval μ = 0) :
    ∀ r < p ^ m, ∀ k < p, g (r + k * p ^ m) = g r := by
  set P : Polynomial ℂ := ∑ u ∈ Finset.range (p ^ (m + 1)), C (g u) * X ^ u
  have hprim := Complex.isPrimitiveRoot_exp (p ^ (m + 1)) (pow_ne_zero _ hp.ne_zero)
  obtain ⟨Q, hQ⟩ : Polynomial.cyclotomic (p ^ (m + 1)) ℂ ∣ P := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim]
    exact prod_X_sub_C_dvd_of_forall_eval_zero _ P fun μ hμ ↦
      hvan μ ((_root_.mem_primitiveRoots (pow_pos hp.pos (m + 1))).mp hμ)
  have hP_coeff : ∀ u < p ^ (m + 1), P.coeff u = g u := fun u hu ↦ by
    rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single u (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦ absurd e.symm h)
      (fun h ↦ absurd (Finset.mem_range.mpr hu) h)]; simp
  have hdeg_Q : Q.natDegree < p ^ m := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp [pow_pos hp.pos m]
    · have hP_deg : P.natDegree < p ^ (m + 1) :=
        (Polynomial.natDegree_lt_iff_degree_lt
          (hQ ▸ mul_ne_zero (Polynomial.cyclotomic_ne_zero _ ℂ) hQ0)).mpr
          ((Polynomial.degree_lt_iff_coeff_zero P _).mpr fun n hn ↦ by
            rw [finsetSum_coeff]; refine Finset.sum_eq_zero fun u hu ↦ ?_
            rw [Finset.mem_range] at hu; rw [coeff_C_mul_X_pow, ite_eq_right_iff]; intro; lia)
      have hdeg_mul : P.natDegree = (p - 1) * p ^ m + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero _ ℂ) hQ0,
          Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp (Nat.succ_pos m)]
        simp [mul_comm]
      have : (p - 1) * p ^ m + p ^ m = p ^ (m + 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le, pow_succ']
      lia
  have hcoeff_prod : ∀ r < p ^ m, ∀ j < p,
      (Polynomial.cyclotomic (p ^ (m + 1)) ℂ * Q).coeff (r + j * p ^ m) = Q.coeff r := by
    intro r hr j hj
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp, Finset.sum_mul, finsetSum_coeff]
    simp_rw [← pow_mul]
    rw [Finset.sum_eq_single j]
    · rw [mul_comm (p ^ m) j, Polynomial.coeff_X_pow_mul' Q (j * p ^ m) (r + j * p ^ m),
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left _ _) h, Nat.add_sub_cancel]
    · intro i _ hij
      rw [mul_comm (p ^ m) i, Polynomial.coeff_X_pow_mul' Q (i * p ^ m) (r + j * p ^ m)]
      split_ifs with hle
      · have hij_lt : i < j := Nat.lt_of_le_of_ne (by nlinarith) hij
        have hsub : p ^ m ≤ r + j * p ^ m - i * p ^ m := by
          have : 1 ≤ j - i := by lia
          have hmul := Nat.mul_le_mul_right (p ^ m) this
          rw [one_mul, Nat.sub_mul] at hmul; lia
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_Q.trans_le hsub)
      · rfl
    · exact fun h ↦ absurd (Finset.mem_range.mpr hj) h
  intro r hr k hk
  have hlt : ∀ j < p, r + j * p ^ m < p ^ (m + 1) := fun j hj ↦ by
    calc r + j * p ^ m < (j + 1) * p ^ m := by rw [add_one_mul]; lia
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
      _ = p ^ (m + 1) := (pow_succ' p m).symm
  have hc_k := hcoeff_prod r hr k hk; have hc_0 := hcoeff_prod r hr 0 hp.pos
  simp only [zero_mul, add_zero] at hc_0
  rw [← hQ, hP_coeff _ (hlt k hk)] at hc_k
  rw [← hQ, hP_coeff _ (by simpa using hlt 0 hp.pos)] at hc_0
  exact hc_k.trans hc_0.symm

private lemma sum_range_mul_eq {R : Type*} [AddCommMonoid R] (m p : ℕ) (f : ℕ → R) :
    ∑ u ∈ Finset.range (m * p), f u =
      ∑ k ∈ Finset.range p, ∑ u₀ ∈ Finset.range m, f (u₀ + k * m) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1; exact Finset.sum_congr rfl fun u₀ _ ↦ by rw [add_comm (m * p) u₀, mul_comm m p]

/-- Forward evaluation identity for slab projections: if $M \ne 0$, $p \mid M$ is prime,
$r \mid M / p^{v_p(M)}$ ($r \ge 1$), $\beta < v_p(M)$, $\zeta \in \mathbb{C}$ is a primitive
$(p^\beta r)$-th root of unity, and $\Phi_{p^{v_p(M)} r}(X) \mid A(X)$, then for every
$t \in \mathbb{Z}/M\mathbb{Z}$, $p \cdot \Pi_p(t + A)(\zeta) = (t + A)(\zeta)$. -/
theorem aeval_setMaskPoly_slabProj_of_cyclotomic_dvd [NeZero M] {p r β : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hrM : r ∣ M / p ^ M.factorization p) (hr : 1 ≤ r)
    (hβ : β < M.factorization p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ β * r))
    {A : Finset (ZMod M)}
    (hA : Polynomial.cyclotomic (p ^ M.factorization p * r) ℤ ∣ setMaskPoly A) (t : ZMod M) :
    (p : ℂ) * Polynomial.aeval ζ (setMaskPoly (slabProj p (t +ᵥ A))) =
      Polynomial.aeval ζ (setMaskPoly (t +ᵥ A)) := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  set m := M.factorization p - 1; have hm_succ : m + 1 = M.factorization p := Nat.sub_add_cancel hn
  have hd_dvd_div : p ^ β * r ∣ M / p := by
    rw [div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM, primeCofactor_def]
    exact mul_dvd_mul (pow_dvd_pow p (by lia)) hrM
  have hζ_M : ζ ^ M = 1 :=
    (hζ.pow_eq_one_iff_dvd M).mpr (hd_dvd_div.trans (Nat.div_dvd_of_dvd hpM))
  have : NeZero (primeCofactor M p) := ⟨(primeCofactor_pos M p).ne'⟩
  have hrMp : r ∣ primeCofactor M p := by simpa [primeCofactor_def] using hrM
  have hcop_pn_r : (p ^ M.factorization p).Coprime r :=
    (coprime_primeCofactor_pow_factorization M p).symm.coprime_dvd_right hrMp
  have hpnr_dvd_M : p ^ M.factorization p * r ∣ M := by
    conv_rhs => rw [← pow_factorization_mul_primeCofactor M p]
    exact mul_dvd_mul_left _ hrMp
  have hB : Polynomial.cyclotomic (p ^ M.factorization p * r) ℤ ∣ setMaskPoly (t +ᵥ A) :=
    (cyclotomic_dvd_setMaskPoly_vadd_iff t A hpnr_dvd_M
      (lt_of_lt_of_le (Nat.one_lt_pow (by lia) hp.one_lt) (Nat.le_mul_of_pos_right _ hr))).mpr hA
  have hζ_pn : IsPrimitiveRoot (ζ ^ p ^ M.factorization p) r := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← pow_mul]
      exact (hζ.pow_eq_one_iff_dvd _).mpr (mul_dvd_mul_right (pow_dvd_pow p hβ.le) r)
    · rw [← pow_mul, hζ.pow_eq_one_iff_dvd] at hl
      exact hcop_pn_r.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left r (p ^ β)) hl)
  obtain ⟨ω, hω, hω_pn⟩ := exists_pow_eq_of_coprime hcop_pn_r hr hζ_pn
  have hg_van : ∀ μ : ℂ, IsPrimitiveRoot μ (p ^ (m + 1)) →
      (∑ u ∈ Finset.range (p ^ (m + 1)),
        C (crtSliceSum M p ζ (t +ᵥ A) u) * X ^ u).eval μ = 0 := fun μ hμ ↦ by
    obtain ⟨η, hη, hη_Mp⟩ := exists_pow_eq_of_coprime
      (coprime_primeCofactor_pow_factorization M p) (pow_pos hp.pos _)
      (by rwa [← hm_succ] : IsPrimitiveRoot μ (p ^ M.factorization p))
    have hηω := isPrimitiveRoot_mul_of_coprime hcop_pn_r hη hω
    have hev0 := (hηω.aeval_eq_zero_iff_cyclotomic_int_dvd
      (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by lia)) _).mpr hB
    rw [aeval_setMaskPoly_mul_eq_crtSliceSum p hrMp hη.pow_eq_one hω.pow_eq_one (t +ᵥ A),
      hη_Mp, ← hm_succ] at hev0
    rw [eval_finsetSum, ← hev0]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]; congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · rw [mul_comm y.val (p ^ M.factorization p), pow_mul, pow_mul, hω_pn]
    · rfl
  have hg_per := complex_coeff_periodic_of_forall_primitiveRoot_eval_zero hp
    (crtSliceSum M p ζ (t +ᵥ A)) hg_van
  have hζ_Mp_per : (ζ ^ primeCofactor M p) ^ p ^ m = 1 := by
    rw [← pow_mul, mul_comm (primeCofactor M p) (p ^ m),
      ← div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM]
    exact (hζ.pow_eq_one_iff_dvd (M / p)).mpr hd_dvd_div
  rw [aeval_setMaskPoly_slabProj_eq_slabRestrict hp hpM hd_dvd_div hζ,
    aeval_setMaskPoly_slabRestrict_eq_crtSliceSum hp hζ_M (t +ᵥ A),
    aeval_setMaskPoly_eq_crtSliceSum p hζ_M (t +ᵥ A)]
  conv_rhs => rw [← hm_succ, pow_succ, sum_range_mul_eq (p ^ m) p]
  have hinner : ∀ k ∈ Finset.range p,
      ∑ u₀ ∈ Finset.range (p ^ m),
        crtSliceSum M p ζ (t +ᵥ A) (u₀ + k * p ^ m) *
          (ζ ^ primeCofactor M p) ^ (u₀ + k * p ^ m) =
      ∑ u₀ ∈ Finset.range (p ^ m),
        crtSliceSum M p ζ (t +ᵥ A) u₀ * (ζ ^ primeCofactor M p) ^ u₀ := fun k hk ↦ by
    refine Finset.sum_congr rfl fun u₀ hu₀ ↦ ?_
    rw [hg_per u₀ (Finset.mem_range.mp hu₀) k (Finset.mem_range.mp hk), pow_add,
      mul_comm k (p ^ m), pow_mul, hζ_Mp_per, one_pow, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If $M \ne 0$, $p \mid M$ is prime, $r \mid M / p^{v_p(M)}$ ($r \ge 1$), $\beta < v_p(M)$, and
both $\Phi_{p^{v_p(M)} r}(X)$ and $\Phi_{p^\beta r}(X)$ divide $A(X)$, then
$\Phi_{p^\beta r}(X)$ divides $\Pi_p(t + A)(X)$ for every $t \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd [NeZero M] {p r β : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (hrM : r ∣ M / p ^ M.factorization p) (hr : 1 ≤ r)
    (hβ : β < M.factorization p) {A : Finset (ZMod M)}
    (hpnr : Polynomial.cyclotomic (p ^ M.factorization p * r) ℤ ∣ setMaskPoly A)
    (hd : Polynomial.cyclotomic (p ^ β * r) ℤ ∣ setMaskPoly A) (t : ZMod M) :
    Polynomial.cyclotomic (p ^ β * r) ℤ ∣ setMaskPoly (slabProj p (t +ᵥ A)) := by
  have hd_pos : 0 < p ^ β * r := Nat.mul_pos (pow_pos hp.pos β) hr
  have hd_dvd_M : p ^ β * r ∣ M := by
    have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
    have hdvd : p ^ β * r ∣ M / p := by
      rw [div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM, primeCofactor_def]
      exact mul_dvd_mul (pow_dvd_pow p (by lia)) hrM
    exact hdvd.trans (Nat.div_dvd_of_dvd hpM)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(p ^ β * r))
  have hζ : IsPrimitiveRoot ζ (p ^ β * r) := Complex.isPrimitiveRoot_exp (p ^ β * r) hd_pos.ne'
  rw [← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hd_pos.ne']
  have hev_t : Polynomial.aeval ζ (setMaskPoly (t +ᵥ A)) = 0 :=
    (hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hd_pos.ne' _).mpr
      ((cyclotomic_dvd_setMaskPoly_vadd_iff_of_one_le t A hd_dvd_M hd_pos).mpr hd)
  have hmul := aeval_setMaskPoly_slabProj_of_cyclotomic_dvd hp hpM hrM hr hβ hζ hpnr t
  rw [hev_t] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

private lemma sliding_window_periodic_of_forall_slabProj [NeZero M] {p r β : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hrM : r ∣ primeCofactor M p) (hr : 1 ≤ r) (hβ : β < M.factorization p)
    [NeZero (primeCofactor M p)] (A : Finset (ZMod M))
    (hproj : ∀ t : ZMod M,
      Polynomial.cyclotomic (p ^ β * r) ℤ ∣ setMaskPoly (slabProj p (t +ᵥ A)))
    {η ω : ℂ} (hη : IsPrimitiveRoot η (p ^ M.factorization p)) (hω : IsPrimitiveRoot ω r)
    (u₀ k : ℕ) :
    crtSliceSum M p ω A ((u₀ + k * p ^ (M.factorization p - 1) : ℕ) :
        ZMod (p ^ M.factorization p)).val =
      crtSliceSum M p ω A (u₀ : ZMod (p ^ M.factorization p)).val := by
  set m := M.factorization p - 1
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  have hpβr_ne : p ^ β * r ≠ 0 := mul_ne_zero (pow_ne_zero β hp.ne_zero) (by lia)
  have hcop_pβ_r : (p ^ β).Coprime r :=
    ((coprime_primeCofactor_pow_factorization M p).symm.coprime_dvd_right hrM).coprime_dvd_left
      (pow_dvd_pow p hβ.le)
  have hpβr_dvd_div : p ^ β * r ∣ M / p := by
    rw [div_prime_eq_pow_sub_one_mul_primeCofactor hp hpM]
    exact mul_dvd_mul (pow_dvd_pow p (by lia)) hrM
  set η_p : ℂ := η ^ (p ^ (M.factorization p - β))
  have hη_p : IsPrimitiveRoot η_p (p ^ β) :=
    hη.pow (pow_pos hp.pos _) (by rw [← pow_add, Nat.sub_add_cancel hβ.le])
  set ζ : ℂ := η_p * ω
  have hζ : IsPrimitiveRoot ζ (p ^ β * r) := isPrimitiveRoot_mul_of_coprime hcop_pβ_r hη_p hω
  have hζ_M : ζ ^ M = 1 :=
    (hζ.pow_eq_one_iff_dvd M).mpr (hpβr_dvd_div.trans (Nat.div_dvd_of_dvd hpM))
  set g : ZMod (p ^ M.factorization p) → ℂ := fun u ↦ crtSliceSum M p ω A u.val
  set α : ℂ := η_p ^ primeCofactor M p
  have hα_ne : α ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (hη.ne_zero (pow_ne_zero _ hp.ne_zero)))
  have hα_pm : α ^ p ^ m = 1 := by
    have hdvd : p ^ M.factorization p ∣ p ^ (M.factorization p - β) * p ^ m := by
      rw [← pow_add]; exact pow_dvd_pow p (by lia)
    have h1 : η_p ^ p ^ m = 1 := by
      rw [show η_p = η ^ p ^ (M.factorization p - β) from rfl, ← pow_mul]
      exact (hη.pow_eq_one_iff_dvd _).mpr hdvd
    rw [show α = η_p ^ primeCofactor M p from rfl, ← pow_mul,
      mul_comm (primeCofactor M p) (p ^ m), pow_mul, h1, one_pow]
  set S : ℕ → ℂ := fun s ↦
    ∑ v ∈ Finset.range (p ^ m), g ((s + v : ℕ) : ZMod (p ^ M.factorization p)) * α ^ (s + v)
  have hS_zero : ∀ s : ℕ, S s = 0 := fun s ↦ by
    let t : ZMod M := -((s : ZMod M) * (primeCofactor M p : ZMod M))
    have hres_t := (hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hpβr_ne _).mpr (hproj t)
    rw [aeval_setMaskPoly_slabProj_eq_slabRestrict hp hpM hpβr_dvd_div hζ,
      aeval_setMaskPoly_slabRestrict_eq_crtSliceSum hp hζ_M (t +ᵥ A)] at hres_t
    have hζ_pn : ∀ y : ZMod (primeCofactor M p),
        ζ ^ (y.val * p ^ M.factorization p) = ω ^ (y.val * p ^ M.factorization p) := fun y ↦ by
      rw [show ζ = η_p * ω from rfl, mul_pow, show η_p = η ^ p ^ (M.factorization p - β) from rfl,
        ← pow_mul, show p ^ (M.factorization p - β) * (y.val * p ^ M.factorization p) =
          p ^ M.factorization p * (p ^ (M.factorization p - β) * y.val) by ring,
        pow_mul, hη.pow_eq_one, one_pow, one_mul]
    have hζ_Mp : ζ ^ primeCofactor M p = α := by
      rw [show ζ = η_p * ω from rfl, mul_pow, (hω.pow_eq_one_iff_dvd (primeCofactor M p)).mpr hrM,
        mul_one]
    have hsum_eq : ∑ v ∈ Finset.range (p ^ m),
          crtSliceSum M p ζ (t +ᵥ A) v * (ζ ^ primeCofactor M p) ^ v =
          ∑ v ∈ Finset.range (p ^ m),
            g ((s + v : ℕ) : ZMod (p ^ M.factorization p)) * α ^ v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hζ_Mp]; congr 1; dsimp only [g]; rw [ZMod.val_natCast, ← crtSliceSum_vadd_neg]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp [hζ_pn y]
    change _ = (0 : ℂ) at hres_t; rw [hsum_eq] at hres_t
    have hmul_s := congrArg (· * α ^ s) hres_t
    rw [zero_mul, Finset.sum_mul] at hmul_s; rw [← hmul_s]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_assoc, ← pow_add, add_comm v s]
  have hg_step : ∀ s : ℕ, g ((s + p ^ m : ℕ) : ZMod (p ^ M.factorization p)) =
      g (s : ZMod (p ^ M.factorization p)) := fun s ↦ by
    have hm_split : p ^ m = (p ^ m - 1) + 1 := (Nat.sub_add_cancel (pow_pos hp.pos m)).symm
    have hS0 : S s = ∑ v ∈ Finset.range (p ^ m - 1),
        g ((s + (v + 1) : ℕ) : ZMod (p ^ M.factorization p)) * α ^ (s + (v + 1)) +
        g (s : ZMod (p ^ M.factorization p)) * α ^ s := by
      dsimp only [S]; conv_lhs => rw [hm_split, Finset.sum_range_succ']
      rw [add_zero, add_comm]
    have hS1 : S (s + 1) = ∑ v ∈ Finset.range (p ^ m - 1),
        g ((s + (v + 1) : ℕ) : ZMod (p ^ M.factorization p)) * α ^ (s + (v + 1)) +
        g ((s + p ^ m : ℕ) : ZMod (p ^ M.factorization p)) * α ^ (s + p ^ m) := by
      dsimp only [S]; conv_lhs => rw [hm_split, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun v _ ↦ by rw [show s + 1 + v = s + (v + 1) by ring]
      · rw [show s + 1 + (p ^ m - 1) = s + p ^ m by lia]
    have hdiff : g ((s + p ^ m : ℕ) : ZMod (p ^ M.factorization p)) * α ^ (s + p ^ m) -
        g (s : ZMod (p ^ M.factorization p)) * α ^ s = 0 := by
      rw [← sub_eq_zero.mpr (hS_zero (s + 1) ▸ (hS_zero s).symm), hS1, hS0]; ring
    rw [pow_add, hα_pm, mul_one, ← sub_mul] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero s hα_ne))
  induction k with
  | zero => simp
  | succ k ih =>
    change g ((u₀ + (k + 1) * p ^ m : ℕ) : ZMod (p ^ M.factorization p)) =
      g (u₀ : ZMod (p ^ M.factorization p))
    rw [show u₀ + (k + 1) * p ^ m = u₀ + k * p ^ m + p ^ m by ring, hg_step]; exact ih

/-- Converse sliding-window theorem: if $M \ne 0$, $p \mid M$ is prime, $r \mid M / p^{v_p(M)}$
($r \ge 1$), $\beta < v_p(M)$, and $\Phi_{p^\beta r}(X) \mid \Pi_p(t + A)(X)$ for every
$t \in \mathbb{Z}/M\mathbb{Z}$, then $\Phi_{p^{v_p(M)} r}(X) \mid A(X)$. -/
theorem cyclotomic_mul_pow_factorization_dvd_of_forall_slabProj [NeZero M] {p r β : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) (hrM : r ∣ M / p ^ M.factorization p) (hr : 1 ≤ r)
    (hβ : β < M.factorization p) {A : Finset (ZMod M)}
    (hproj : ∀ t : ZMod M,
      Polynomial.cyclotomic (p ^ β * r) ℤ ∣ setMaskPoly (slabProj p (t +ᵥ A))) :
    Polynomial.cyclotomic (p ^ M.factorization p * r) ℤ ∣ setMaskPoly A := by
  have hn : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization (NeZero.ne M)).mp hpM
  set m := M.factorization p - 1; have hm_succ : m + 1 = M.factorization p := Nat.sub_add_cancel hn
  have hrMp : r ∣ primeCofactor M p := by simpa [primeCofactor_def] using hrM
  have hcop_pn_r : (p ^ M.factorization p).Coprime r :=
    (coprime_primeCofactor_pow_factorization M p).symm.coprime_dvd_right hrMp
  have hpn_ne : p ^ M.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hr_ne : r ≠ 0 := by lia
  set η : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(p ^ M.factorization p))
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑r)
  have hη : IsPrimitiveRoot η (p ^ M.factorization p) :=
    Complex.isPrimitiveRoot_exp (p ^ M.factorization p) hpn_ne
  have hω : IsPrimitiveRoot ω r := Complex.isPrimitiveRoot_exp r hr_ne
  have hξ := isPrimitiveRoot_mul_of_coprime hcop_pn_r hη hω
  have : NeZero (p ^ M.factorization p) := ⟨hpn_ne⟩
  have : NeZero (primeCofactor M p) := ⟨(primeCofactor_pos M p).ne'⟩
  have hg_per := sliding_window_periodic_of_forall_slabProj hp hpM hrMp hr hβ A hproj hη hω
  rw [← hξ.aeval_eq_zero_iff_cyclotomic_int_dvd (mul_ne_zero hpn_ne hr_ne),
    aeval_setMaskPoly_mul_eq_crtSliceSum p hrMp hη.pow_eq_one hω.pow_eq_one A]
  have hsum_g : ∑ u ∈ Finset.range (p ^ M.factorization p),
        crtSliceSum M p ω A u * (η ^ primeCofactor M p) ^ u =
      ∑ u ∈ Finset.range (p ^ M.factorization p),
        crtSliceSum M p ω A (u : ZMod (p ^ M.factorization p)).val *
          (η ^ primeCofactor M p) ^ u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)]
  rw [hsum_g]; conv_lhs => arg 1; rw [← hm_succ, pow_succ]
  rw [sum_range_mul_eq (p ^ m) p]
  have hrew : ∀ k ∈ Finset.range p,
      ∑ u₀ ∈ Finset.range (p ^ m),
        crtSliceSum M p ω A ((u₀ + k * p ^ m : ℕ) : ZMod (p ^ M.factorization p)).val *
          (η ^ primeCofactor M p) ^ (u₀ + k * p ^ m) =
      (∑ u₀ ∈ Finset.range (p ^ m),
        crtSliceSum M p ω A (u₀ : ZMod (p ^ M.factorization p)).val *
          (η ^ primeCofactor M p) ^ u₀) *
        ((η ^ primeCofactor M p) ^ p ^ m) ^ k := fun k _ ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [hg_per u₀ k, pow_add, pow_mul, mul_assoc, pow_right_comm _ k (p ^ m)]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  set ρ : ℂ := (η ^ primeCofactor M p) ^ p ^ m
  have hρ_pow : ρ ^ p = 1 := by
    rw [show ρ = (η ^ primeCofactor M p) ^ p ^ m from rfl, ← pow_mul, ← pow_mul,
      mul_comm (p ^ m) p, ← pow_succ', hm_succ, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ by
    rw [show ρ = (η ^ primeCofactor M p) ^ p ^ m from rfl, ← pow_mul,
      hη.pow_eq_one_iff_dvd] at h1
    have hle := Nat.le_of_dvd (pow_pos hp.pos m)
      ((coprime_primeCofactor_pow_factorization M p).symm.dvd_of_dvd_mul_left h1)
    have hlt : p ^ m < p ^ M.factorization p := Nat.pow_lt_pow_right hp.one_lt (by lia)
    lia
  have hgeom : ∑ k ∈ Finset.range p, ρ ^ k = 0 := by
    have hg := geom_sum_mul ρ p; rw [hρ_pow, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hρ_ne)
  rw [hgeom, mul_zero]

end PolynomialSlidingWindow

section SlabWitnesses

private lemma factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  change (2 ^ 2 * 3 : ℕ).factorization 2 = 2
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization]; simp

private lemma arrayCoord_zmod_twelve_two (a : ZMod 12) : arrayCoord a 2 = (3 * a.val) % 4 := by
  have hpow : (12 : ℕ).factorization 2 = 2 := factorization_twelve_two
  have hMp : primeCofactor 12 2 = 3 := by rw [primeCofactor_def, hpow]; rfl
  have hmod := (arrayCoord_mul_primeCofactor_modEq a 2).mul_right 3
  rw [hMp, hpow, Nat.ModEq, show (2 ^ 2 : ℕ) = 4 by decide] at hmod
  have ha4 : arrayCoord a 2 < 4 := by simpa [hpow] using arrayCoord_lt a 2
  have h9 : (arrayCoord a 2 * 3 * 3) % 4 = arrayCoord a 2 := by
    rw [show arrayCoord a 2 * 3 * 3 = arrayCoord a 2 + 4 * (2 * arrayCoord a 2) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha4]
  rw [← h9, hmod, mul_comm]

private lemma cyclotomic_four_eq : Polynomial.cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; rw [h]; ring

private lemma cyclotomic_six_eq : Polynomial.cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
  symm; rw [Polynomial.eq_cyclotomic_iff (by decide : 0 < 6)]
  rw [show Nat.properDivisors 6 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, Polynomial.cyclotomic_one,
    Polynomial.cyclotomic_two, Polynomial.cyclotomic_three]; ring

private lemma cyclotomic_twelve_eq : Polynomial.cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_comp_X_pow_of_dvd Nat.prime_two (by decide : 2 ∣ 6) ℤ
  rw [show (2 * 6 : ℕ) = 12 by decide, cyclotomic_six_eq] at h
  rw [← h, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp]; ring

private lemma setMaskPoly_insert_of_notMem {M : ℕ} {a : ZMod M} {s : Finset (ZMod M)}
    (h : a ∉ s) : setMaskPoly (insert a s) = X ^ a.val + setMaskPoly s := by
  rw [setMaskPoly_def, Finset.sum_insert h, setMaskPoly_def]

/-- Concrete `[Nontrivial]` positive and non-uniformity witness on $\mathbb{Z}/12\mathbb{Z}$. -/
theorem exists_slabProj_cyclotomic_witness_zmod_twelve :
    ∃ A₁ A₂ : Finset (ZMod 12),
      IsTiling A₁ ({0, 2, 4} : Finset (ZMod 12)) ∧
      Polynomial.cyclotomic 4 ℤ ∣ setMaskPoly A₁ ∧
      slabRestrict 2 A₁ = {0, 7} ∧
      slabProj 2 A₁ = {0, 1} ∧
      (slabProj 2 A₁).card = A₁.card / 2 ∧
      IsTiling A₂ ({0, 2} : Finset (ZMod 12)) ∧
      (∀ t : ZMod 12, Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly (slabProj 2 (t +ᵥ A₂))) ∧
      (slabProj 2 ((1 : ZMod 12) +ᵥ A₂)).card = 0 := by
  let A₁ : Finset (ZMod 12) := {0, 1, 6, 7}
  let A₂ : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have htil₁ : IsTiling A₁ ({0, 2, 4} : Finset (ZMod 12)) := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have htil₂ : IsTiling A₂ ({0, 2} : Finset (ZMod 12)) := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hpoly₁ : setMaskPoly A₁ = 1 + X + X ^ 6 + X ^ 7 := by
    dsimp only [A₁]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 12).val = 0 by decide,
      show (1 : ZMod 12).val = 1 by decide, show (6 : ZMod 12).val = 6 by decide,
      show (7 : ZMod 12).val = 7 by decide]; ring
  have hcyc4_₁ : Polynomial.cyclotomic 4 ℤ ∣ setMaskPoly A₁ := by
    refine ⟨(1 + X) * (1 - X ^ 2 + X ^ 4), ?_⟩; rw [hpoly₁, cyclotomic_four_eq]; ring
  have hres₁ : slabRestrict 2 A₁ = {0, 7} := by
    ext a; rw [mem_slabRestrict_iff, arrayCoord_zmod_twelve_two, factorization_twelve_two]
    revert a; decide
  have hproj₁ : slabProj 2 A₁ = {0, 1} := by rw [slabProj_def, hres₁]; decide
  have hcard₁ : (slabProj 2 A₁).card = A₁.card / 2 :=
    (card_slabProj_of_cyclotomic_dvd Nat.prime_two ⟨6, rfl⟩ (by rwa [factorization_twelve_two])).2
  have hpoly₂ : setMaskPoly A₂ = 1 + X + X ^ 4 + X ^ 5 + X ^ 8 + X ^ 9 := by
    dsimp only [A₂]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 12).val = 0 by decide,
      show (1 : ZMod 12).val = 1 by decide, show (4 : ZMod 12).val = 4 by decide,
      show (5 : ZMod 12).val = 5 by decide, show (8 : ZMod 12).val = 8 by decide,
      show (9 : ZMod 12).val = 9 by decide]; ring
  have hcyc12_₂ :
      Polynomial.cyclotomic (2 ^ (12 : ℕ).factorization 2 * 3) ℤ ∣ setMaskPoly A₂ := by
    rw [factorization_twelve_two]; refine ⟨(1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2), ?_⟩
    rw [show (2 ^ 2 * 3 : ℕ) = 12 by decide, cyclotomic_twelve_eq, hpoly₂]; ring
  have hcyc6_₂ : Polynomial.cyclotomic (2 ^ 1 * 3) ℤ ∣ setMaskPoly A₂ := by
    refine ⟨(1 + X) * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4), ?_⟩
    rw [show (2 ^ 1 * 3 : ℕ) = 6 by decide, cyclotomic_six_eq, hpoly₂]; ring
  have hproj₂ : ∀ t : ZMod 12,
      Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly (slabProj 2 (t +ᵥ A₂)) := fun t ↦ by
    simpa using cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd Nat.prime_two ⟨6, rfl⟩
      (by rw [factorization_twelve_two]; exact dvd_rfl) (by decide : 1 ≤ 3)
      (by rw [factorization_twelve_two]; decide) hcyc12_₂ hcyc6_₂ t
  have hres_shift : slabRestrict 2 ((1 : ZMod 12) +ᵥ A₂) = ∅ := by
    rw [show (1 : ZMod 12) +ᵥ A₂ = {1, 2, 5, 6, 9, 10} by decide]
    ext a; rw [mem_slabRestrict_iff, arrayCoord_zmod_twelve_two, factorization_twelve_two]
    revert a; decide
  have hcard_shift : (slabProj 2 ((1 : ZMod 12) +ᵥ A₂)).card = 0 := by
    rw [slabProj_def, hres_shift]; simp
  exact ⟨A₁, A₂, htil₁, hcyc4_₁, hres₁, hproj₁, hcard₁, htil₂, hproj₂, hcard_shift⟩

/-- Concrete `[Nontrivial]` sharpness witness on $\mathbb{Z}/12\mathbb{Z}$ showing that
$\Phi_{p^{v_p(M)} r}(X) \mid A(X)$ cannot be dropped in
`cyclotomic_dvd_setMaskPoly_slabProj_of_cyclotomic_dvd`. -/
theorem exists_slabProj_not_cyclotomic_witness_zmod_twelve :
    ∃ A : Finset (ZMod 12),
      IsTiling A ({0, 6} : Finset (ZMod 12)) ∧
      Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly A ∧
      ¬ Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A ∧
      slabProj 2 A = {0, 3, 4} ∧
      ¬ Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly (slabProj 2 A) := by
  let A : Finset (ZMod 12) := {0, 1, 2, 3, 4, 5}
  have htil : IsTiling A ({0, 6} : Finset (ZMod 12)) := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hpolyA : setMaskPoly A = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 := by
    dsimp only [A]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 12).val = 0 by decide,
      show (1 : ZMod 12).val = 1 by decide, show (2 : ZMod 12).val = 2 by decide,
      show (3 : ZMod 12).val = 3 by decide, show (4 : ZMod 12).val = 4 by decide,
      show (5 : ZMod 12).val = 5 by decide]; ring
  have hcyc6 : Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly A := by
    refine ⟨(1 + X) * (1 + X + X ^ 2), ?_⟩; rw [hpolyA, cyclotomic_six_eq]; ring
  have hnot12 : ¬ Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A := fun ⟨Q, hQ⟩ ↦ by
    have hev := congrArg (eval 2) hQ
    rw [hpolyA, eval_mul, cyclotomic_twelve_eq] at hev; norm_num at hev
    exact absurd (dvd_of_mul_right_eq _ hev.symm) (by decide)
  have hres : slabRestrict 2 A = {0, 3, 4} := by
    ext a; rw [mem_slabRestrict_iff, arrayCoord_zmod_twelve_two, factorization_twelve_two]
    revert a; decide
  have hproj : slabProj 2 A = {0, 3, 4} := by rw [slabProj_def, hres]; decide
  have hpoly_proj : setMaskPoly (slabProj 2 A) = 1 + X ^ 3 + X ^ 4 := by
    rw [hproj]; repeat rw [setMaskPoly_insert_of_notMem (by decide)]
    rw [setMaskPoly_singleton, show (0 : ZMod 6).val = 0 by decide,
      show (3 : ZMod 6).val = 3 by decide, show (4 : ZMod 6).val = 4 by decide]; ring
  have hnot6_proj : ¬ Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly (slabProj 2 A) := fun ⟨Q, hQ⟩ ↦ by
    have hev := congrArg (eval 2) hQ
    rw [hpoly_proj, eval_mul, cyclotomic_six_eq] at hev; norm_num at hev
    exact absurd (dvd_of_mul_right_eq _ hev.symm) (by decide)
  exact ⟨A, htil, hcyc6, hnot12, hproj, hnot6_proj⟩

end SlabWitnesses

end ZMod
