module

public import PaperLib.LinearAlgebra.Projectivization.ProjectiveBlocking.PlaneBlocking
public import Mathlib.Algebra.Group.Even

import PaperLib.LinearAlgebra.Projectivization.ProjectiveBlocking.Blokhuis
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Minimal Nontrivial Blocking Sets and Upper Bounds in Finite Projective Planes

This module extends `PaperLib.LinearAlgebra.Projectivization.ProjectiveBlocking.PlaneBlocking` and
`PaperLib.LinearAlgebra.Projectivization.ProjectiveBlocking.Blokhuis` with complement symmetry,
upper bounds, and minimality for nontrivial blocking sets in projective planes $\mathbb{P}_K(V)$
($\dim_K V = 3$):

1. **Complement symmetry and Blokhuis upper bound**
   (`PaperLib.Projectivization.isNontrivialBlockingSet_compl_iff`,
   `PaperLib.Projectivization.blokhuis_two_mul_ncard_le_of_finrank_three`,
   `PaperLib.Projectivization.blokhuis_ncard_le_of_finrank_three`): in $\mathrm{PG}(2, q)$ over a
   field, $B$ is a nontrivial blocking set if and only if $B^c$ is; over a prime field of order
   $p$, every nontrivial blocking set satisfies $2|B| \le 2p^2 - p - 1$.
2. **Minimal nontrivial blocking sets**
   (`PaperLib.Projectivization.IsMinimalNontrivialBlockingSet`): tangent-line characterization
   (`PaperLib.Projectivization.isMinimalNontrivialBlockingSet_iff_forall_exists_tangentLineAt`)
   and existence of minimal nontrivial blocking subsets in finite spaces
   (`PaperLib.Projectivization.exists_minimal_isNontrivialBlockingSet`).
3. **Bruen's upper bound (1971)**
   (`PaperLib.Projectivization.bruen_minimalNontrivialBlockingSet_ncard_bound`,
   `PaperLib.Projectivization.minimalNontrivialBlockingSet_ncard_lt_prime`): every minimal
   nontrivial blocking set $B \subseteq \mathrm{PG}(2, q)$ satisfies $(|B| - 1)^2 \le q^3$, hence
   $|B| \le q\sqrt{q} + 1$, with strict inequality $|B| < p\sqrt{p} + 1$ when $q = p$ is prime.

## Main declarations

* `PaperLib.Projectivization.isNontrivialBlockingSet_compl_iff`
* `PaperLib.Projectivization.blokhuis_two_mul_ncard_le_of_finrank_three`
* `PaperLib.Projectivization.blokhuis_ncard_le_of_finrank_three`
* `PaperLib.Projectivization.IsMinimalNontrivialBlockingSet`
* `PaperLib.Projectivization.isMinimalNontrivialBlockingSet_iff_forall_exists_tangentLineAt`
* `PaperLib.Projectivization.exists_minimal_isNontrivialBlockingSet`
* `PaperLib.Projectivization.bruen_minimalNontrivialBlockingSet_ncard_bound`
* `PaperLib.Projectivization.minimalNontrivialBlockingSet_ncard_lt_prime`
-/

public section

open scoped LinearAlgebra.Projectivization
open _root_.Projectivization hiding Subspace

namespace PaperLib.Projectivization

/-! ### Complement Symmetry and Blokhuis Upper Bound -/

section ComplementAndUpper

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In a projective space over a field, a point set `B` is a nontrivial blocking set if and only
if its complement `Bᶜ` is a nontrivial blocking set. -/
theorem isNontrivialBlockingSet_compl_iff {B : Set (ℙ K V)} :
    IsNontrivialBlockingSet Bᶜ ↔ IsNontrivialBlockingSet B := by
  simp only [isNontrivialBlockingSet_iff, isBlockingSet_iff, Set.mem_compl_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun L hL ↦ ?_, fun L hL hsub ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun L hL ↦ ?_, fun L hL hsub ↦ ?_⟩⟩
  · by_contra hall
    push Not at hall
    exact h2 L hL hall
  · obtain ⟨p, hpL, hpBc⟩ := h1 L hL
    exact hpBc (hsub hpL)
  · by_contra hall
    push Not at hall
    exact h2 L hL hall
  · obtain ⟨p, hpL, hpB⟩ := h1 L hL
    exact hsub hpL hpB

/-- **Blokhuis's Upper Bound (1994, integer form)**: over a finite field `K` of prime order
`p = Nat.card K`, every nontrivial blocking set `B ⊆ ℙ K V` (`Module.finrank K V = 3`) satisfies
`2 * B.ncard ≤ 2 * (Nat.card K) ^ 2 - Nat.card K - 1`. -/
theorem blokhuis_two_mul_ncard_le_of_finrank_three [Finite K]
    (hp : Nat.Prime (Nat.card K)) (hV : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hB : IsNontrivialBlockingSet B) :
    2 * B.ncard ≤ 2 * (Nat.card K) ^ 2 - Nat.card K - 1 := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite K
  have : Finite (ℙ K V) := inferInstance
  set p := Nat.card K
  have : 2 ≤ p := hp.two_le
  have htot : (Set.univ : Set (ℙ K V)).ncard = p ^ 2 + p + 1 :=
    ncard_univ_plane_eq hV
  have hlow_c :=
    blokhuis_two_mul_ncard_ge_of_finrank_three hp hV
      (isNontrivialBlockingSet_compl_iff.mpr hB)
  have hcard_univ : Nat.card (ℙ K V) = p ^ 2 + p + 1 :=
    (Set.ncard_univ (ℙ K V)).symm.trans htot
  rw [Set.ncard_compl, hcard_univ] at hlow_c
  have hB_le : B.ncard ≤ p ^ 2 + p + 1 := by
    rw [← htot]
    exact Set.ncard_le_ncard (Set.subset_univ B) (Set.toFinite _)
  omega

/-- **Blokhuis's Upper Bound (1994, real form)**: over a finite field `K` of prime order
`p = Nat.card K`, every nontrivial blocking set `B ⊆ ℙ K V` (`Module.finrank K V = 3`) satisfies
`(B.ncard : ℝ) ≤ (Nat.card K : ℝ) ^ 2 - (1 : ℝ) / 2 * (Nat.card K : ℝ) - 1 / 2`. -/
theorem blokhuis_ncard_le_of_finrank_three [Finite K]
    (hp : Nat.Prime (Nat.card K)) (hV : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hB : IsNontrivialBlockingSet B) :
    (B.ncard : ℝ) ≤ (Nat.card K : ℝ) ^ 2 - (1 : ℝ) / 2 * (Nat.card K : ℝ) - 1 / 2 := by
  set p := Nat.card K
  have hp2 : 2 ≤ p := hp.two_le
  have hnat := blokhuis_two_mul_ncard_le_of_finrank_three hp hV hB
  have h1 : p ≤ 2 * p ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 * p ^ 2 - p := Nat.le_sub_of_add_le (by nlinarith)
  have hz : ((2 * B.ncard : ℕ) : ℤ) ≤ ((2 * p ^ 2 - p - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
  rw [Int.ofNat_sub h2, Int.ofNat_sub h1] at hz
  have hr : (2 * (B.ncard : ℝ)) ≤ 2 * (p : ℝ) ^ 2 - (p : ℝ) - 1 := by
    have hr' := (Int.cast_le (R := ℝ)).mpr hz
    push_cast at hr'
    exact hr'
  linarith

end ComplementAndUpper

/-! ### Minimal Nontrivial Blocking Sets -/

section MinimalBlocking

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A nontrivial blocking set `B ⊆ ℙ K V` is *minimal* if removing any single point `p ∈ B`
destroys the nontrivial blocking-set property. -/
def IsMinimalNontrivialBlockingSet (B : Set (ℙ K V)) : Prop :=
  IsNontrivialBlockingSet B ∧ ∀ p ∈ B, ¬ IsNontrivialBlockingSet (B \ {p})

/-- Definitional unfolding of `PaperLib.Projectivization.IsMinimalNontrivialBlockingSet`. -/
theorem isMinimalNontrivialBlockingSet_def (B : Set (ℙ K V)) :
    IsMinimalNontrivialBlockingSet B ↔
      IsNontrivialBlockingSet B ∧ ∀ p ∈ B, ¬ IsNontrivialBlockingSet (B \ {p}) := by
  rfl

/-- Characterization of `PaperLib.Projectivization.IsMinimalNontrivialBlockingSet`. -/
@[grind =]
theorem isMinimalNontrivialBlockingSet_iff {B : Set (ℙ K V)} :
    IsMinimalNontrivialBlockingSet B ↔
      IsNontrivialBlockingSet B ∧ ∀ p ∈ B, ¬ IsNontrivialBlockingSet (B \ {p}) := by
  rfl

/-- Every minimal nontrivial blocking set is a nontrivial blocking set. -/
theorem IsMinimalNontrivialBlockingSet.isNontrivialBlockingSet {B : Set (ℙ K V)}
    (hB : IsMinimalNontrivialBlockingSet B) : IsNontrivialBlockingSet B := by
  exact hB.1

/-- Removing any element from a minimal nontrivial blocking set destroys the nontrivial
blocking-set property. -/
theorem IsMinimalNontrivialBlockingSet.not_isNontrivialBlockingSet_sdiff_singleton
    {B : Set (ℙ K V)} (hB : IsMinimalNontrivialBlockingSet B) {p : ℙ K V} (hp : p ∈ B) :
    ¬ IsNontrivialBlockingSet (B \ {p}) := by
  exact hB.2 p hp

/-- A nontrivial blocking set `B` is minimal if and only if every point `p ∈ B` admits at least
one tangent line `L ∈ linePencil p` meeting `B` solely at `{p}`. -/
theorem isMinimalNontrivialBlockingSet_iff_forall_exists_tangentLineAt {B : Set (ℙ K V)} :
    IsMinimalNontrivialBlockingSet B ↔
      IsNontrivialBlockingSet B ∧ ∀ p ∈ B, ∃ L ∈ linePencil p, IsTangentLineAt L B p := by
  rw [isMinimalNontrivialBlockingSet_iff]
  refine and_congr_right fun hB ↦ forall₂_congr fun p hp ↦ ?_
  constructor
  · intro hnot
    have hnot2 : ¬ IsBlockingSet 2 (B \ {p}) := fun h2 ↦
      hnot (isNontrivialBlockingSet_iff.mpr
        ⟨h2, fun L hL hsub ↦ hB.not_subset_line hL (hsub.trans Set.sdiff_subset)⟩)
    rw [isBlockingSet_iff] at hnot2
    push Not at hnot2
    obtain ⟨L, hLdim, hLdisj⟩ := hnot2
    obtain ⟨q, hqL, hqB⟩ := hB.isBlockingSet L hLdim
    have hqp : q = p := by
      by_contra hne
      exact hLdisj q hqL ⟨hqB, hne⟩
    have hpL : p ∈ L := hqp ▸ hqL
    refine ⟨L, ⟨hpL, hLdim⟩, ?_⟩
    rw [isTangentLineAt_iff_inter_diff_eq_empty ⟨hpL, hLdim⟩ hp]
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hxp ↦ hLdisj x hx.1 ⟨hx.2, hxp⟩
  · rintro ⟨L, hLp, hLtang⟩ hsub
    obtain ⟨q, hqL, hqB, hqp⟩ := hsub.isBlockingSet L hLp.2
    have hqmem : q ∈ (L : Set (ℙ K V)) ∩ B := ⟨hqL, hqB⟩
    rw [hLtang.2, Set.mem_singleton_iff] at hqmem
    exact hqp hqmem

/-- Every finite nontrivial blocking set contains a minimal nontrivial blocking subset. -/
theorem exists_minimal_isNontrivialBlockingSet {B : Set (ℙ K V)} (hfin : B.Finite)
    (hB : IsNontrivialBlockingSet B) :
    ∃ B' ⊆ B, IsMinimalNontrivialBlockingSet B' := by
  suffices ∀ n : ℕ, ∀ S : Set (ℙ K V), S.Finite → S.ncard = n →
      IsNontrivialBlockingSet S → ∃ B' ⊆ S, IsMinimalNontrivialBlockingSet B' from
    this B.ncard B hfin rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSfin hScard hS
    by_cases hmin : IsMinimalNontrivialBlockingSet S
    · exact ⟨S, Set.Subset.rfl, hmin⟩
    · rw [isMinimalNontrivialBlockingSet_iff] at hmin
      push Not at hmin
      obtain ⟨p, hpS, hSp⟩ := hmin hS
      have hlt : (S \ {p}).ncard < n := by
        rw [← hScard]
        exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hpS) hSfin
      obtain ⟨B', hB'sub, hB'min⟩ := ih (S \ {p}).ncard hlt (S \ {p}) hSfin.sdiff rfl hSp
      exact ⟨B', hB'sub.trans Set.sdiff_subset, hB'min⟩

end MinimalBlocking

/-! ### Bruen's Upper Bound for Minimal Nontrivial Blocking Sets in `PG(2, q)` -/

section BruenMinimalBound

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma finite_proj [Finite K] [FiniteDimensional K V] : Finite (ℙ K V) := by
  have : Finite V := Module.finite_of_finite K
  infer_instance

private lemma finite_subspace [Finite K] [FiniteDimensional K V] :
    Finite (Projectivization.Subspace K V) := by
  have : Finite (ℙ K V) := finite_proj
  exact Finite.of_injective
    (fun L : Projectivization.Subspace K V ↦ (L : Set (ℙ K V))) SetLike.coe_injective

private lemma unique_inter_of_ne_lines (hV : Module.finrank K V = 3)
    {L₁ L₂ : Projectivization.Subspace K V} (hL₁ : Module.finrank K L₁.submodule = 2)
    (hL₂ : Module.finrank K L₂.submodule = 2) (hne : L₁ ≠ L₂) :
    ∃! q : ℙ K V, q ∈ L₁ ∧ q ∈ L₂ := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have hsup_ge : 2 ≤ Module.finrank K (L₁ ⊔ L₂).submodule := by
    rw [← hL₁]
    exact Submodule.finrank_mono
      (Projectivization.Subspace.submodule.monotone (le_sup_left : L₁ ≤ L₁ ⊔ L₂))
  have hsup_gt : 2 < Module.finrank K (L₁ ⊔ L₂).submodule := by
    by_contra hle
    have hsup_eq : Module.finrank K (L₁ ⊔ L₂).submodule = 2 := by omega
    have heq1 : L₁.submodule = (L₁ ⊔ L₂).submodule :=
      Submodule.eq_of_le_of_finrank_eq
        (Projectivization.Subspace.submodule.monotone (le_sup_left : L₁ ≤ L₁ ⊔ L₂))
        (hL₁.trans hsup_eq.symm)
    have heq2 : L₂.submodule = (L₁ ⊔ L₂).submodule :=
      Submodule.eq_of_le_of_finrank_eq
        (Projectivization.Subspace.submodule.monotone (le_sup_right : L₂ ≤ L₁ ⊔ L₂))
        (hL₂.trans hsup_eq.symm)
    exact hne (Projectivization.Subspace.submodule.injective (heq1.trans heq2.symm))
  have hsup_le : Module.finrank K (L₁ ⊔ L₂).submodule ≤ 3 :=
    hV ▸ Submodule.finrank_le (L₁ ⊔ L₂).submodule
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hinf_dim : Module.finrank K (L₁ ⊓ L₂).submodule = 1 := by omega
  let q : ℙ K V := mk'' (L₁ ⊓ L₂).submodule hinf_dim
  have hq_span : Projectivization.Subspace.span {q} = L₁ ⊓ L₂ :=
    Projectivization.Subspace.submodule.injective
      (by rw [Projectivization.Subspace.submodule_span_singleton, submodule_mk''])
  have hq_mem : q ∈ L₁ ⊓ L₂ :=
    hq_span ▸ Projectivization.Subspace.subset_span {q} (Set.mem_singleton q)
  refine ⟨q, ⟨hq_mem.1, hq_mem.2⟩, fun r ⟨hr₁, hr₂⟩ ↦ ?_⟩
  have hr_inf : r ∈ L₁ ⊓ L₂ := ⟨hr₁, hr₂⟩
  rw [← hq_span] at hr_inf
  have hq_sub : Projectivization.Subspace.span {q} = q.submodule.projectivization :=
    Projectivization.Subspace.submodule.injective
      (by simp [Projectivization.Subspace.submodule_span_singleton])
  have hle : r.submodule ≤ q.submodule :=
    (Submodule.mem_projectivization_iff_submodule_le q.submodule r).mp (hq_sub ▸ hr_inf)
  exact submodule_injective
    (Submodule.eq_of_le_of_finrank_eq hle (r.finrank_submodule.trans q.finrank_submodule.symm))

private lemma sum_mul_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  zify
  have hnonneg :
      (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- **Bruen's Theorem (1971)**: in a finite projective plane `ℙ K V` (`Module.finrank K V = 3`)
over a finite field `K` of order `q = Nat.card K`, every minimal nontrivial blocking set `B`
satisfies `(B.ncard - 1) ^ 2 ≤ q ^ 3`. -/
theorem bruen_minimalNontrivialBlockingSet_ncard_bound [Finite K]
    (hV : Module.finrank K V = 3) {B : Set (ℙ K V)} (hB : IsMinimalNontrivialBlockingSet B) :
    (B.ncard - 1) ^ 2 ≤ (Nat.card K) ^ 3 := by
  classical
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Finite (ℙ K V) := finite_proj
  have : Finite (Projectivization.Subspace K V) := finite_subspace
  set q : ℕ := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  have hlow : q + 1 ≤ B.ncard :=
    natCard_add_one_le_ncard_of_isNontrivialBlockingSet hV hB.isNontrivialBlockingSet
  by_cases hsmall : B.ncard ≤ q + 1
  · have h1 : B.ncard - 1 ≤ q := by omega
    calc (B.ncard - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  · have : q + 2 ≤ B.ncard := by omega
    have htot : (Set.univ : Set (ℙ K V)).ncard = q ^ 2 + q + 1 := ncard_univ_plane_eq hV
    have hne_univ : B ≠ Set.univ := by
      intro huniv
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨L, hLmem, _⟩ := exists_line_notMem_point hV (mk K v hv)
      exact hB.isNontrivialBlockingSet.not_subset_line
        (mem_planeLines_iff.mp hLmem) (huniv ▸ Set.subset_univ _)
    have hB_lt_tot : B.ncard < q ^ 2 + q + 1 := by
      rw [← htot]
      exact Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨Set.subset_univ B, hne_univ⟩)
        (Set.toFinite _)
    have htang_ex :=
      (isMinimalNontrivialBlockingSet_iff_forall_exists_tangentLineAt.mp hB).2
    let L : ℙ K V → Projectivization.Subspace K V := fun p ↦
      if hp : p ∈ B then Classical.choose (htang_ex p hp) else ⊥
    have hL_spec : ∀ p ∈ B, L p ∈ linePencil p ∧ IsTangentLineAt (L p) B p := by
      intro p hp
      have hL_eq : L p = Classical.choose (htang_ex p hp) := by simp [L, hp]
      rw [hL_eq]
      exact Classical.choose_spec (htang_ex p hp)
    have hL_inj : Set.InjOn L B := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (hL_spec p₁ hp₁).2.2
      have h2 := (hL_spec p₂ hp₂).2.2
      rw [heq] at h1
      exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans h2)
    let Bf : Finset (ℙ K V) := (Set.toFinite B).toFinset
    let Cf : Finset (ℙ K V) := (Set.toFinite Bᶜ).toFinset
    have hBf_card : Bf.card = B.ncard := (Set.ncard_eq_toFinset_card B (Set.toFinite B)).symm
    have hCf_card : Cf.card = q ^ 2 + q + 1 - B.ncard := by
      rw [← Set.ncard_eq_toFinset_card Bᶜ (Set.toFinite Bᶜ), Set.ncard_compl, ← Set.ncard_univ,
        htot]
    let t : ℙ K V → ℕ := fun Q ↦ (Bf.filter (fun p ↦ Q ∈ L p)).card
    have hsum1 : ∑ Q ∈ Cf, t Q = Bf.card * q := by
      have hswap : ∑ Q ∈ Cf, t Q = ∑ p ∈ Bf, (Cf.filter (fun Q ↦ Q ∈ L p)).card := by
        simp_rw [t, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have heach : ∀ p ∈ Bf, (Cf.filter (fun Q ↦ Q ∈ L p)).card = q := by
        intro p hp
        have hpB : p ∈ B := (Set.Finite.mem_toFinset _).mp hp
        have hLp := (hL_spec p hpB).2
        have hset : (Cf.filter (fun Q ↦ Q ∈ L p) : Set (ℙ K V)) =
            (L p : Set (ℙ K V)) \ {p} := by
          ext Q
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_compl_iff,
            Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Cf]
          refine ⟨fun ⟨hQB, hQL⟩ ↦ ⟨hQL, fun hQp ↦ hQB (hQp ▸ hpB)⟩, fun ⟨hQL, hQp⟩ ↦ ⟨?_, hQL⟩⟩
          intro hQB
          have hmem : Q ∈ (L p : Set (ℙ K V)) ∩ B := ⟨hQL, hQB⟩
          rw [hLp.2, Set.mem_singleton_iff] at hmem
          exact hQp hmem
        have hLcard : (L p : Set (ℙ K V)).ncard = q + 1 :=
          ncard_line_eq_add_one hV (mem_planeLines_iff.mpr hLp.1)
        rw [← Set.ncard_coe_finset, hset,
          Set.ncard_sdiff (Set.singleton_subset_iff.mpr (hL_spec p hpB).1.1),
          Set.ncard_singleton, hLcard]
        omega
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ Q ∈ Cf, t Q * (t Q - 1) = Bf.card * (Bf.card - 1) := by
      have hpair_card : ∀ Q ∈ Cf, t Q * (t Q - 1) =
          ((Bf ×ˢ Bf).filter (fun pq ↦ pq.1 ≠ pq.2 ∧ Q ∈ L pq.1 ∧ Q ∈ L pq.2)).card := by
        intro Q _
        let F : Finset (ℙ K V) := Bf.filter (fun p ↦ Q ∈ L p)
        have hF : (Bf ×ˢ Bf).filter (fun pq ↦ pq.1 ≠ pq.2 ∧ Q ∈ L pq.1 ∧ Q ∈ L pq.2) =
            (F ×ˢ F).filter (fun pq ↦ pq.1 ≠ pq.2) := by
          ext ⟨p₁, p₂⟩
          simp only [Finset.mem_filter, Finset.mem_product, F]
          tauto
        rw [hF, Finset.card_filter]
        have hdiag : ∑ pq ∈ F ×ˢ F, (if pq.1 ≠ pq.2 then 1 else 0) +
            ∑ pq ∈ F ×ˢ F, (if pq.1 = pq.2 then 1 else 0) = F.card * F.card := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ pq ∈ F ×ˢ F,
              (if pq.1 ≠ pq.2 then 1 else 0) + (if pq.1 = pq.2 then 1 else 0) = 1 := by
            intro pq _
            by_cases h : pq.1 = pq.2 <;> simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one]
        have heq_diag : ∑ pq ∈ F ×ˢ F, (if pq.1 = pq.2 then 1 else 0) = F.card := by
          rw [Finset.sum_product]
          have hrow : ∀ x ∈ F, ∑ y ∈ F, (if x = y then 1 else 0) = 1 := by
            intro x hx; simp [hx]
          rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one]
        have hmul : F.card * (F.card - 1) + F.card = F.card * F.card := by
          have : 1 ≤ F.card ∨ F.card = 0 := by omega
          rcases this with h1 | h0
          · rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
          · simp [h0]
        change F.card * (F.card - 1) = ∑ pq ∈ F ×ˢ F, (if pq.1 ≠ pq.2 then 1 else 0)
        omega
      rw [Finset.sum_congr rfl hpair_card]
      let P : Finset (ℙ K V × ℙ K V) := (Bf ×ˢ Bf).filter (fun pq ↦ pq.1 ≠ pq.2)
      have hP_card : P.card = Bf.card * (Bf.card - 1) := by
        have hdiag : P.card + ∑ pq ∈ Bf ×ˢ Bf, (if pq.1 = pq.2 then 1 else 0) =
            Bf.card * Bf.card := by
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ pq ∈ Bf ×ˢ Bf,
              (if pq.1 ≠ pq.2 then 1 else 0) + (if pq.1 = pq.2 then 1 else 0) = 1 := by
            intro pq _
            by_cases h : pq.1 = pq.2 <;> simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one]
        have heq_diag : ∑ pq ∈ Bf ×ˢ Bf, (if pq.1 = pq.2 then 1 else 0) = Bf.card := by
          rw [Finset.sum_product]
          have hrow : ∀ x ∈ Bf, ∑ y ∈ Bf, (if x = y then 1 else 0) = 1 := by
            intro x hx; simp [hx]
          rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one]
        have hmul : Bf.card * (Bf.card - 1) + Bf.card = Bf.card * Bf.card := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      rw [← hP_card]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have huniq : ∀ pq ∈ Bf ×ˢ Bf,
          ∑ Q ∈ Cf, (if pq.1 ≠ pq.2 ∧ Q ∈ L pq.1 ∧ Q ∈ L pq.2 then 1 else 0) =
            if pq.1 ≠ pq.2 then 1 else 0 := by
        rintro ⟨p₁, p₂⟩ hpq
        rw [Finset.mem_product] at hpq
        by_cases hne : p₁ = p₂
        · simp [hne]
        · have hp₁ : p₁ ∈ B := (Set.Finite.mem_toFinset _).mp hpq.1
          have hp₂ : p₂ ∈ B := (Set.Finite.mem_toFinset _).mp hpq.2
          have hLne : L p₁ ≠ L p₂ := fun h ↦ hne (hL_inj hp₁ hp₂ h)
          obtain ⟨Q₀, ⟨hQ₀₁, hQ₀₂⟩, hQ₀u⟩ :=
            unique_inter_of_ne_lines hV (hL_spec p₁ hp₁).2.1 (hL_spec p₂ hp₂).2.1 hLne
          have hQ₀Cf : Q₀ ∈ Cf := by
            rw [Set.Finite.mem_toFinset, Set.mem_compl_iff]
            intro hQ₀B
            have hm₁ : Q₀ ∈ (L p₁ : Set (ℙ K V)) ∩ B := ⟨hQ₀₁, hQ₀B⟩
            have hm₂ : Q₀ ∈ (L p₂ : Set (ℙ K V)) ∩ B := ⟨hQ₀₂, hQ₀B⟩
            rw [(hL_spec p₁ hp₁).2.2, Set.mem_singleton_iff] at hm₁
            rw [(hL_spec p₂ hp₂).2.2, Set.mem_singleton_iff] at hm₂
            exact hne (hm₁.symm.trans hm₂)
          simp only [hne, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          rw [Finset.sum_eq_single Q₀]
          · simp [hQ₀₁, hQ₀₂]
          · intro Q _ hQne
            simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
            exact fun h1 h2 ↦ hQne (hQ₀u Q ⟨h1, h2⟩)
          · intro hnot
            exact (hnot hQ₀Cf).elim
      exact (Finset.sum_congr rfl huniq).trans (Finset.card_filter _ _).symm
    have hsum_sq : ∑ Q ∈ Cf, (t Q) ^ 2 = Bf.card * (Bf.card + q - 1) := by
      have hterm : ∀ Q ∈ Cf, (t Q) ^ 2 = t Q * (t Q - 1) + t Q := by
        intro Q _
        have : 1 ≤ t Q ∨ t Q = 0 := by omega
        rcases this with h1 | h0
        · zify [h1]; ring
        · simp [h0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum2, hsum1]
      zify [show 1 ≤ Bf.card by omega, show 1 ≤ Bf.card + q by omega]
      ring
    have hcs := sum_mul_sq_le_card_mul_sum_sq Cf t
    rw [hsum1, hCf_card, hsum_sq, hBf_card] at hcs
    have hcs_z : ((B.ncard : ℤ) * (q : ℤ)) ^ 2 ≤
        ((q : ℤ) ^ 2 + (q : ℤ) + 1 - (B.ncard : ℤ)) *
          ((B.ncard : ℤ) * ((B.ncard : ℤ) + (q : ℤ) - 1)) := by
      have := Int.ofNat_le.mpr hcs
      push_cast [show B.ncard ≤ q ^ 2 + q + 1 by omega, show 1 ≤ B.ncard + q by omega] at this
      exact this
    have hB_pos : (0 : ℤ) < (B.ncard : ℤ) := by omega
    have hcancel : (B.ncard : ℤ) * ((q : ℤ) ^ 2) ≤
        ((q : ℤ) ^ 2 + (q : ℤ) + 1 - (B.ncard : ℤ)) * ((B.ncard : ℤ) + (q : ℤ) - 1) := by
      nlinarith
    have hfinal_z : ((B.ncard : ℤ) - 1) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith
    zify [show 1 ≤ B.ncard by omega]
    exact hfinal_z

/-- Over a prime field `K` (`Nat.card K = p` with `p.Prime`), every minimal nontrivial blocking
set `B ⊆ ℙ K V` (`Module.finrank K V = 3`) satisfies the strict inequality
`(B.ncard : ℝ) < (p : ℝ) * Real.sqrt p + 1`. -/
theorem minimalNontrivialBlockingSet_ncard_lt_prime [Finite K]
    (hV : Module.finrank K V = 3) {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p)
    {B : Set (ℙ K V)} (hB : IsMinimalNontrivialBlockingSet B) :
    (B.ncard : ℝ) < (p : ℝ) * Real.sqrt p + 1 := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have hsq : (B.ncard - 1) ^ 2 ≤ p ^ 3 := by
    simpa [hK] using bruen_minimalNontrivialBlockingSet_ncard_bound hV hB
  have hne : (B.ncard - 1) ^ 2 ≠ p ^ 3 := by
    intro heq
    have hfac := congrArg (fun n ↦ n.factorization p) heq
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self,
      mul_one] at hfac
    omega
  have hlt : (B.ncard - 1) ^ 2 < p ^ 3 := lt_of_le_of_ne hsq hne
  have h1 : 1 ≤ B.ncard := by
    have hlow := natCard_add_one_le_ncard_of_isNontrivialBlockingSet hV hB.isNontrivialBlockingSet
    rw [hK] at hlow
    omega
  have hlt_r : ((B.ncard : ℝ) - 1) ^ 2 < ((p : ℝ) * Real.sqrt p) ^ 2 := by
    have hcast : (((B.ncard - 1) ^ 2 : ℕ) : ℝ) < ((p ^ 3 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast [h1] at hcast
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    calc ((B.ncard : ℝ) - 1) ^ 2 < (p : ℝ) ^ 3 := hcast
      _ = (p : ℝ) ^ 2 * (p : ℝ) := by ring
      _ = (p : ℝ) ^ 2 * (Real.sqrt p) ^ 2 := by rw [Real.sq_sqrt hp0]
      _ = ((p : ℝ) * Real.sqrt p) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ (p : ℝ) * Real.sqrt p :=
    mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg p)
  have hsub : (B.ncard : ℝ) - 1 < (p : ℝ) * Real.sqrt p := by nlinarith
  linarith

end BruenMinimalBound

end PaperLib.Projectivization
