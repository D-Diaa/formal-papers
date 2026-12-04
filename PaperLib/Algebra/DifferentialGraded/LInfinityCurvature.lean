/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.LInfinityTwisting

import Mathlib.Tactic.FieldSimp

/-!
# Twisted Weak Filtrations, Curvature Additivity, and Maurer–Cartan Twisting

This module proves finite-sum reductions and weak-filtration preservation for Getzler's twisted
$L_\infty[1]$-algebra $A^\theta$, establishes the Maurer–Cartan curvature additivity identity
$\mathcal{MC}_A(\theta + \theta') = \mathcal{MC}_A(\theta) + \mathcal{MC}_{A^\theta}(\theta')$,
and provides constructive positive and negative Maurer–Cartan twisting witnesses over every
nontrivial commutative $\mathbb{Q}$-algebra, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Algebra.DifferentialGraded.twistWeakFiltration`: induced weak filtration on Getzler's
  twisted $L_\infty[1]$-algebra $A^\theta$, preserving the filtration subspaces and threshold index.

## Main results

* `PaperLib.Algebra.DifferentialGraded.twist_op_of_eq_sum`: finite-sum formula for $l_k^\theta$ on
  homogeneous inputs when higher $\theta$-prefixed terms vanish.
* `PaperLib.Algebra.DifferentialGraded.twistWeakFiltration_fil`,
  `PaperLib.Algebra.DifferentialGraded.twistWeakFiltration_index`: preservation of filtration
  subspaces and threshold index under `twistWeakFiltration`.
* `PaperLib.Algebra.DifferentialGraded.maurerCartanCurvature_add`,
  `PaperLib.Algebra.DifferentialGraded.isMaurerCartan_add_iff`: Maurer–Cartan curvature additivity
  and the resulting equivalence characterizing Maurer–Cartan elements of $A^\theta$.
* `PaperLib.Algebra.DifferentialGraded.exists_nontrivial_maurerCartan_twist`: constructive positive
  and negative Maurer–Cartan twisting witnesses over every nontrivial $\mathbb{Q}$-algebra.

## References

* E. Getzler, *Lie theory for nilpotent $L_\infty$-algebras*, Ann. of Math. (2) **170** (2009),
  no. 1, 271–301.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*][bourbaki1975] (1998), Springer-Verlag,
  Berlin, Ch. I–II, ISBN 3-540-64242-0, MR1728312.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, Ch. 5, doi:10.1017/CBO9781139644136,
  ISBN 0-521-43500-5, MR1269324.

## Tags

L-infinity algebra, weak filtration, Maurer-Cartan curvature, twisting
-/

public section

open scoped BigOperators DirectSum
open LInfinity

namespace PaperLib.Algebra.DifferentialGraded

universe u v

section Curvature

variable {R : Type u} [CommRing R] {L : ℤ → Type v}
  [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

private lemma choose_mul_invFact [_root_.Algebra ℚ R] (a b : ℕ) :
    ((a + b).choose a : R) * algebraMap ℚ R ((a + b).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (a.factorial : ℚ)⁻¹ * algebraMap ℚ R (b.factorial : ℚ)⁻¹ := by
  have hn : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    rw [Nat.choose_symm_add]
    exact Nat.add_choose_mul_factorial_mul_factorial a b
  have hq : (((a + b).choose a : ℕ) : ℚ) * ((a + b).factorial : ℚ)⁻¹ =
      (a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹ := by
    have : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    have : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
    have : ((a + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).factorial_ne_zero
    field_simp
    exact_mod_cast hn
  simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ R) hq

private lemma op_piecewise_theta {A : Algebra R L} (m : ℕ) (S : Finset (Fin m))
    (θ θ' : L 0) :
    A.op m (S.piecewise (fun _ ↦ DirectSum.of L 0 θ) (fun _ ↦ DirectSum.of L 0 θ')) =
      A.op m (fun u ↦ DirectSum.of L 0 (if u.val < S.card then θ else θ')) := by
  let hS : S.card + (m - S.card) = m :=
    Nat.add_sub_of_le (by simpa using Finset.card_le_card (Finset.subset_univ S))
  let S' := S.map (finCongr hS.symm).toEmbedding
  have hS' : S'.card = S.card := Finset.card_map _
  have hS'c : S'ᶜ.card = m - S.card := by
    have h := Finset.card_compl S'
    simp at h
    omega
  let σ : Equiv.Perm (Fin m) :=
    (finCongr hS.symm).trans ((shuffleOfFinset S' hS').trans (finCongr hS))
  have hmem : ∀ u : Fin m, σ u ∈ S ↔ u.val < S.card := fun u ↦ by
    by_cases hu : u.val < S.card
    · have hu' : finCongr hS.symm u = Fin.castAdd (m - S.card) ⟨u.val, hu⟩ := Fin.ext rfl
      have hcast : ∀ a : Fin S.card,
          finCongr hS (shuffleOfFinset S' hS' (Fin.castAdd (m - S.card) a)) ∈ S := fun a ↦ by
        rw [shuffleOfFinset_castAdd_apply]
        obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem S' hS' a)
        rwa [show finCongr hS (S'.orderEmbOfFin hS' a) = y from Fin.ext (by rw [← heq]; rfl)]
      change finCongr hS (shuffleOfFinset S' hS' (finCongr hS.symm u)) ∈ S ↔ u.val < S.card
      rw [hu']
      exact iff_of_true (hcast ⟨u.val, hu⟩) hu
    · have hu' : finCongr hS.symm u = Fin.natAdd S.card ⟨u.val - S.card, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hnat : ∀ b : Fin (m - S.card),
          finCongr hS (shuffleOfFinset S' hS' (Fin.natAdd S.card b)) ∉ S := fun b hmemS ↦
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem S'ᶜ hS'c b)
          (by rw [← shuffleOfFinset_natAdd_apply S' hS' hS'c b]
              exact Finset.mem_map.mpr ⟨_, hmemS, Fin.ext rfl⟩)
      change finCongr hS (shuffleOfFinset S' hS' (finCongr hS.symm u)) ∈ S ↔ u.val < S.card
      rw [hu']
      exact iff_of_false (hnat ⟨u.val - S.card, by omega⟩) hu
  have h1 : S.piecewise (fun _ ↦ DirectSum.of L 0 θ) (fun _ ↦ DirectSum.of L 0 θ') =
      fun r ↦ DirectSum.of L 0 (if r ∈ S then θ else θ') := by
    funext r
    by_cases hr : r ∈ S <;> simp [Finset.piecewise, hr]
  have h2 : (fun u : Fin m ↦ DirectSum.of L 0 (if σ u ∈ S then θ else θ')) =
      fun u ↦ DirectSum.of L 0 (if u.val < S.card then θ else θ') := by
    funext u
    simp only [hmem u]
  have hsym := A.op_symm m (fun _ ↦ 0) (fun r ↦ if r ∈ S then θ else θ') σ
  rw [koszulPermSign_zero, one_smul] at hsym
  rw [h1, ← h2, hsym]

private lemma sum_triangle_sub_rect_mem {M : Type*} [AddCommGroup M] [Module R M]
    (P : Submodule R M) (f : ℕ → ℕ → M) (K : ℕ) (hmem : ∀ a b : ℕ, K ≤ a + b → f a b ∈ P) :
    (∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, f ab.1 ab.2) -
      (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, f a b) ∈ P := by
  let R2 := ((Finset.range (2 * K) ×ˢ Finset.range (2 * K)).filter
    fun ab : ℕ × ℕ ↦ ab.1 + ab.2 < 2 * K ∧ ¬ (ab.1 < K ∧ ab.2 < K))
  have hdisj : Disjoint (Finset.range K ×ˢ Finset.range K) R2 :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [R2, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h1 h2
      exact h2.2.2 h1
  have hunion : (Finset.range (2 * K)).biUnion Finset.antidiagonal =
      (Finset.range K ×ˢ Finset.range K) ∪ R2 := by
    ext ⟨a, b⟩
    simp only [R2, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_union,
      Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨c, hc, h⟩
      subst h
      exact if hab : a < K ∧ b < K then Or.inl hab else Or.inr ⟨⟨by omega, by omega⟩, hc, hab⟩
    · rintro (⟨_, _⟩ | ⟨_, hc, _⟩)
      · exact ⟨a + b, by omega, rfl⟩
      · exact ⟨a + b, hc, rfl⟩
  have h1 : (∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, f ab.1 ab.2) =
      ∑ ab ∈ (Finset.range (2 * K)).biUnion Finset.antidiagonal, f ab.1 ab.2 :=
    (Finset.sum_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun ab h₁ h₂ ↦
      hne ((Finset.mem_antidiagonal.mp h₁).symm.trans (Finset.mem_antidiagonal.mp h₂))).symm
  rw [h1, hunion, Finset.sum_union hdisj, Finset.sum_product, add_sub_cancel_left]
  refine Submodule.sum_mem P fun ⟨a, b⟩ hab ↦ hmem a b ?_
  simp only [R2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  omega

private lemma op_add_theta_eq_sum {A : Algebra R L} (m : ℕ) (θ θ' : L 0) :
    A.op m (fun _ ↦ DirectSum.of L 0 (θ + θ')) =
      ∑ a ∈ Finset.range (m + 1), (m.choose a : R) •
        A.op m (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ')) := by
  have harg : (fun _ : Fin m ↦ DirectSum.of L 0 (θ + θ')) =
      (fun _ ↦ DirectSum.of L 0 θ) + (fun _ ↦ DirectSum.of L 0 θ') :=
    funext fun _ ↦ map_add _ _ _
  rw [harg, (A.op m).map_add_univ (fun _ ↦ DirectSum.of L 0 θ) (fun _ ↦ DirectSum.of L 0 θ')]
  have hpart : (∑ S : Finset (Fin m),
      A.op m (S.piecewise (fun _ ↦ DirectSum.of L 0 θ) (fun _ ↦ DirectSum.of L 0 θ'))) =
      ∑ a ∈ Finset.range (m + 1), ∑ _S ∈ Finset.powersetCard a (Finset.univ : Finset (Fin m)),
        A.op m (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ')) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) ↦ S.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hf : (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card = a) =
        Finset.powersetCard a Finset.univ := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hf]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [op_piecewise_theta, (Finset.mem_powersetCard.mp hS).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finset.sum_const, Finset.card_powersetCard, Nat.cast_smul_eq_nsmul]

private lemma directSum_of_cast {L : ℤ → Type v} [∀ i, AddCommGroup (L i)]
    {i j : ℤ} (h : i = j) (v : L i) :
    DirectSum.of L j (cast (congrArg L h) v) = DirectSum.of L i v := by
  subst h; rfl

private lemma mem_fil_cast {A : Algebra R L} (F : WeakFiltration A)
    {n : ℕ} {i j : ℤ} (h : i = j) {v : L i} (hv : v ∈ F.fil n i) :
    cast (congrArg L h) v ∈ F.fil n j := by
  subst h; exact hv

private lemma op_congr {A : Algebra R L} {m n : ℕ} (h : m = n)
    (z : Fin n → ⨁ i : ℤ, L i) :
    A.op m (z ∘ finCongr h) = A.op n z := by
  subst h; rfl

private lemma update_directSum_of {k : ℕ} (d : Fin k → ℤ) (x : ∀ r, L (d r)) (r : Fin k)
    (v : L (d r)) :
    Function.update (fun s ↦ DirectSum.of L (d s) (x s)) r (DirectSum.of L (d r) v) =
      fun s ↦ DirectSum.of L (d s) (Function.update x r v s) := by
  funext s
  by_cases h : s = r
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Finite-sum formula for $l_k^\theta$ on homogeneous inputs when higher terms vanish
for $a > K$. -/
theorem twist_op_of_eq_sum [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) {k : ℕ} (hk : 1 ≤ k)
    (d : Fin k → ℤ) (x : ∀ r, L (d r)) (K : ℕ)
    (hz : ∀ a > K, A.op (a + k)
      (Fin.addCases (fun _ ↦ DirectSum.of L 0 θ) (fun r ↦ DirectSum.of L (d r) (x r))) = 0) :
    (F.twist θ hθ).op k (fun r ↦ DirectSum.of L (d r) (x r)) =
      ∑ a ∈ Finset.range (K + 1), algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
        A.op (a + k)
          (Fin.addCases (fun _ ↦ DirectSum.of L 0 θ)
            (fun r ↦ DirectSum.of L (d r) (x r))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [WeakFiltration.twist_op, twistOp_of, twistHomOp_succ_apply]
  have hzero_term : ∀ a ≥ K + 1, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
      (A.op (a + (k' + 1))
        (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) ((∑ r, d r) + 1) = 0 := by
    intro a ha
    have h := hz a (by omega)
    rw [thetaPrefix_def, h]
    simp
  rw [F.evalSeries_eq_sum_of_eventually_zero _ _ _ (K + 1) hzero_term]
  rw [map_sum]
  simp_rw [← DirectSum.lof_eq_of R ℤ L, map_smul, DirectSum.lof_eq_of]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [← thetaPrefix_def θ a (fun r ↦ DirectSum.of L (d r) (x r))]
  ext m
  by_cases hm : m = (∑ r, d r) + 1
  · subst hm; rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ hm]
    exact (op_thetaPrefix_homogeneous (A := A) (a := a) θ d x m hm).symm

/-- The weak filtration $F$ of $A$ remains a weak filtration on the twisted algebra
$A^\theta$, with the same filtration subspaces and threshold index. -/
noncomputable def twistWeakFiltration [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) :
    WeakFiltration (F.twist θ hθ) where
  fil := F.fil
  fil_one := F.fil_one
  antitone_succ := F.antitone_succ
  index := F.index
  complete := F.complete
  op_mem_fil k hk d x m := by
    cases k with
    | zero => simp [(F.twist θ hθ).op_zero]
    | succ k' =>
      rw [WeakFiltration.twist_op, twistOp_of]
      by_cases hm : m = (∑ r, d r) + 1
      · subst hm
        simp only [DirectSum.of_eq_same]
        rw [twistHomOp_succ_apply]
        exact evalSeries_mem_fil F _ _ _ k' fun a ↦
          thetaPrefix_mem_fil F θ a d x ((∑ r, d r) + 1) (by omega)
      · rw [DirectSum.of_eq_of_ne _ _ _ hm]
        exact zero_mem _
  op_continuous k d x r m n := by
    cases k with
    | zero => exact r.elim0
    | succ k' =>
      by_cases hm : m = (∑ s, d s) + 1
      · subst hm
        -- Step 1: Bound each prefix length `a < max F.index (n + 1)` by slotwise continuity of `A`.
        let K := max F.index (n + 1)
        have hcont : ∀ a : ℕ, ∃ Ma : ℕ, ∀ v ∈ F.fil (Ma + 1) (d r),
            (A.op (a + (k' + 1)) (thetaPrefix θ a (Function.update
              (fun s ↦ DirectSum.of L (d s) (x s)) r (DirectSum.of L (d r) v))))
              ((∑ s, d s) + 1) ∈ F.fil (n + 1) ((∑ s, d s) + 1) := fun a ↦ by
          let dz : Fin (a + (k' + 1)) → ℤ := Fin.addCases (fun _ ↦ 0) d
          have hdzL : ∀ i : Fin a, dz (Fin.castAdd (k' + 1) i) = 0 := Fin.addCases_left
          have hdzR : ∀ s : Fin (k' + 1), dz (Fin.natAdd a s) = d s := Fin.addCases_right
          let xz : ∀ u, L (dz u) := Fin.addCases (motive := fun u ↦ L (dz u))
            (fun i ↦ cast (congrArg L (hdzL i).symm) θ)
            (fun s ↦ cast (congrArg L (hdzR s).symm) (x s))
          obtain ⟨Ma, hMa⟩ := F.op_continuous (a + (k' + 1)) dz xz (Fin.natAdd a r) _ n
          refine ⟨Ma, fun v hv ↦ ?_⟩
          have heq : thetaPrefix θ a (Function.update (fun s ↦ DirectSum.of L (d s) (x s)) r
                (DirectSum.of L (d r) v)) =
              Function.update (fun u ↦ DirectSum.of L (dz u) (xz u)) (Fin.natAdd a r)
                (DirectSum.of L (d r) v) := by
            rw [thetaPrefix_update]
            congr 1
            funext u
            refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) u
            · have hxz : xz (Fin.castAdd (k' + 1) i) =
                  cast (congrArg L (hdzL i).symm) θ := Fin.addCases_left i
              rw [thetaPrefix_castAdd, hxz, directSum_of_cast (hdzL i).symm]
            · have hxz : xz (Fin.natAdd a s) =
                  cast (congrArg L (hdzR s).symm) (x s) := Fin.addCases_right s
              rw [thetaPrefix_natAdd, hxz, directSum_of_cast (hdzR s).symm]
          have hz : dz (Fin.natAdd a r) = d r := hdzR r
          rw [heq, ← directSum_of_cast hz.symm v]
          exact hMa _ (mem_fil_cast F hz.symm hv)
        -- Step 2: Take the uniform maximum modulus over `a < K`; tail terms lie in `F_{n+1}`.
        choose Ma hMa using hcont
        refine ⟨(Finset.range K).sup Ma, fun v hv ↦ ?_⟩
        rw [update_directSum_of, WeakFiltration.twist_op, twistOp_of, DirectSum.of_eq_same,
          twistHomOp_succ_apply]
        refine evalSeries_mem_fil F _ _ _ n fun a ↦ ?_
        by_cases ha : a < K
        · rw [← update_directSum_of]
          refine Submodule.smul_mem _ _ (hMa a v ?_)
          exact F.antitone_succ (d r) (Finset.le_sup (Finset.mem_range.mpr ha)) hv
        · exact thetaPrefix_mem_fil F θ a d (Function.update x r v) _ (by omega)
      · refine ⟨0, fun v _ ↦ ?_⟩
        rw [update_directSum_of, WeakFiltration.twist_op, twistOp_of,
          DirectSum.of_eq_of_ne _ _ _ hm]
        exact zero_mem _

/-- The underlying filtration subspaces of `twistWeakFiltration` coincide with `F.fil`. -/
@[simp]
theorem twistWeakFiltration_fil [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) :
    (twistWeakFiltration F θ hθ).fil = F.fil := by rfl

/-- The threshold index of `twistWeakFiltration` coincides with `F.index`. -/
@[simp]
theorem twistWeakFiltration_index [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) :
    (twistWeakFiltration F θ hθ).index = F.index := by rfl

private lemma maurerCartanCurvature_sub_sum_mem [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (φ : L 0) {M K : ℕ} (hK : max F.index (M + 1) ≤ K) :
    F.maurerCartanCurvature φ -
        ∑ k ∈ Finset.range K,
          algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.op k (fun _ ↦ DirectSum.of L 0 φ)) 1 ∈
      F.fil (M + 1) 1 := by
  have h1 := F.evalSeries_sub_sum_mem 1
    (fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.op k (fun _ ↦ DirectSum.of L 0 φ)) 1)
    (fun m' ↦ ⟨max F.index (m' + 1), fun k hk ↦ Submodule.smul_mem _ _ <|
      F.fil_le_of_le (Nat.succ_pos m') (le_of_max_le_right hk) 1 <|
        F.op_mem_fil (le_of_max_le_left hk) (fun _ ↦ 0) (fun _ ↦ φ) 1⟩)
    M K fun k hk ↦ Submodule.smul_mem _ _ <|
      F.fil_le_of_le (Nat.succ_pos M) (le_of_max_le_right (hK.trans hk)) 1 <|
        F.op_mem_fil (le_of_max_le_left (hK.trans hk)) (fun _ ↦ 0) (fun _ ↦ φ) 1
  simpa [WeakFiltration.maurerCartanCurvature_def] using h1

private lemma twist_op_diag_sub_sum_mem [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) (θ' : L 0)
    {M K : ℕ} (hK : max F.index (M + 1) ≤ K) (b' : ℕ) :
    ((F.twist θ hθ).op (b' + 1) (fun _ ↦ DirectSum.of L 0 θ')) 1 -
        ∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          (A.op (a + (b' + 1)) (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ'))) 1 ∈
      F.fil (M + 1) 1 := by
  have hmem_deg : ∀ (m₀ : ℤ) (hm₀ : (∑ _ : Fin (b' + 1), (0 : ℤ)) + 1 = m₀),
      ((F.twist θ hθ).op (b' + 1) (fun _ ↦ DirectSum.of L 0 θ')) m₀ -
        ∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          (A.op (a + (b' + 1)) (thetaPrefix θ a (fun _ ↦ DirectSum.of L 0 θ'))) m₀ ∈
        F.fil (M + 1) m₀ := by
    intro m₀ hm₀
    subst hm₀
    have htw : ((F.twist θ hθ).op (b' + 1) (fun _ ↦ DirectSum.of L 0 θ'))
          ((∑ _ : Fin (b' + 1), (0 : ℤ)) + 1) =
        twistHomOp F θ (b' + 1) (fun _ ↦ 0) (fun _ ↦ θ') := by
      rw [WeakFiltration.twist_op, twistOp_of, DirectSum.of_eq_same]
    rw [htw, twistHomOp_succ_apply]
    exact F.evalSeries_sub_sum_mem ((∑ _ : Fin (b' + 1), (0 : ℤ)) + 1)
      (fun a ↦ algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + (b' + 1))
        (thetaPrefix θ a (fun _ ↦ DirectSum.of L 0 θ'))) _)
      (fun m' ↦ ⟨max F.index (m' + 1), fun a ha ↦
        thetaPrefix_mem_fil F θ a (fun _ ↦ 0) (fun _ ↦ θ') _ (by omega)⟩)
      M K fun a ha ↦
        thetaPrefix_mem_fil F θ a (fun _ ↦ 0) (fun _ ↦ θ') _
          (le_trans hK (Nat.le_trans ha (Nat.le_add_right a (b' + 1))))
  have hev := hmem_deg 1 (by simp)
  have hsum_a' : (∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
        (A.op (a + (b' + 1)) (thetaPrefix θ a (fun _ ↦ DirectSum.of L 0 θ'))) 1) =
      ∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
        (A.op (a + (b' + 1))
          (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ'))) 1 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have harg : thetaPrefix θ a (fun _ : Fin (b' + 1) ↦ DirectSum.of L 0 θ') =
        fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ') := by
      funext u
      refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) u
      · simp [Fin.is_lt]
      · simp
    rw [harg]
  rwa [← hsum_a']

/-- Additivity formula for Maurer–Cartan curvature:
$\mathcal{MC}_A(\theta + \theta') = \mathcal{MC}_A(\theta) + \mathcal{MC}_{A^\theta}(\theta')$. -/
theorem maurerCartanCurvature_add [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) (θ' : L 0) :
    F.maurerCartanCurvature (θ + θ') =
      F.maurerCartanCurvature θ + (twistWeakFiltration F θ hθ).maurerCartanCurvature θ' := by
  refine F.ext_mod_fil fun M ↦ ?_
  let K := max F.index (M + 1)
  let t : ℕ → ℕ → L 1 := fun a b ↦
    (algebraMap ℚ R (a.factorial : ℚ)⁻¹ * algebraMap ℚ R (b.factorial : ℚ)⁻¹) •
      (A.op (a + b) (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ'))) 1
  have ht_mem : ∀ a b : ℕ, K ≤ a + b → t a b ∈ F.fil (M + 1) 1 := fun a b hab ↦ by
    refine Submodule.smul_mem _ _ <| F.fil_le_of_le (Nat.succ_pos M) (b := a + b) (by omega) 1 ?_
    exact F.op_mem_fil (by omega) (fun _ ↦ 0) (fun u ↦ if u.val < a then θ else θ') 1
  -- Step 1: Approximate `MC_A(θ + θ')` modulo `F_{M+1}` by the antidiagonal sum `c < 2 * K`.
  have hmc_add : F.maurerCartanCurvature (θ + θ') -
      ∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, t ab.1 ab.2 ∈ F.fil (M + 1) 1 := by
    have h1 := maurerCartanCurvature_sub_sum_mem F (θ + θ') (by omega : max F.index (M + 1) ≤ 2 * K)
    have hsum : (∑ c ∈ Finset.range (2 * K), algebraMap ℚ R (c.factorial : ℚ)⁻¹ •
          (A.op c (fun _ ↦ DirectSum.of L 0 (θ + θ'))) 1) =
        ∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, t ab.1 ab.2 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [op_add_theta_eq_sum c θ θ', DirectSum.sum_apply, Finset.smul_sum]
      rw [Finset.Nat.antidiagonal_eq_image c,
        Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hac : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have habc : a + (c - a) = c := Nat.add_sub_of_le hac
      dsimp only [t]
      have hcoeff : algebraMap ℚ R (c.factorial : ℚ)⁻¹ * (c.choose a : R) =
          algebraMap ℚ R (a.factorial : ℚ)⁻¹ * algebraMap ℚ R ((c - a).factorial : ℚ)⁻¹ := by
        rw [mul_comm, ← habc, choose_mul_invFact a (c - a), Nat.add_sub_cancel_left]
      rw [DirectSum.smul_apply, smul_smul, hcoeff, habc]
    rwa [← hsum]
  -- Step 2: Approximate `MC_A(θ)` modulo `F_{M+1}` by the `b = 0`, `a < K` edge terms.
  have hmc_th : F.maurerCartanCurvature θ - ∑ a ∈ Finset.range K, t a 0 ∈ F.fil (M + 1) 1 := by
    have h1 := maurerCartanCurvature_sub_sum_mem F θ (le_refl K)
    have hsum : (∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1) = ∑ a ∈ Finset.range K, t a 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [t]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, mul_one]
      have ha0 : A.op a (fun _ ↦ DirectSum.of L 0 θ) =
          A.op (a + 0) (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ')) := by
        rw [← op_congr (Nat.add_zero a)]
        congr 1
        funext u
        simp [Fin.is_lt]
      rw [ha0]
    rwa [← hsum]
  -- Step 3: Approximate `MC_{A^θ}(θ')` modulo `F_{M+1}` by the `1 ≤ b < K`, `a < K` terms.
  have hmc_tw : (twistWeakFiltration F θ hθ).maurerCartanCurvature θ' -
      ∑ b ∈ Finset.range K, ∑ a ∈ Finset.range K, (if b = 0 then 0 else t a b) ∈
      F.fil (M + 1) 1 := by
    have h1' : (twistWeakFiltration F θ hθ).maurerCartanCurvature θ' -
        ∑ b ∈ Finset.range K, algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
          ((F.twist θ hθ).op b (fun _ ↦ DirectSum.of L 0 θ')) 1 ∈ F.fil (M + 1) 1 :=
      maurerCartanCurvature_sub_sum_mem (twistWeakFiltration F θ hθ) θ' (le_refl K)
    have hsub_sum : (∑ b ∈ Finset.range K, algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
          ((F.twist θ hθ).op b (fun _ ↦ DirectSum.of L 0 θ')) 1) -
        (∑ b ∈ Finset.range K, ∑ a ∈ Finset.range K, (if b = 0 then 0 else t a b)) ∈
        F.fil (M + 1) 1 := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      cases b with
      | zero => simp [(F.twist θ hθ).op_zero]
      | succ b' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hsum_t : (∑ a ∈ Finset.range K, t a (b' + 1)) =
            algebraMap ℚ R ((b' + 1).factorial : ℚ)⁻¹ • ∑ a ∈ Finset.range K,
              algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
                (A.op (a + (b' + 1))
                  (fun u ↦ DirectSum.of L 0 (if u.val < a then θ else θ'))) 1 := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [t]
          rw [smul_smul, mul_comm]
        rw [hsum_t, ← smul_sub]
        exact Submodule.smul_mem _ _ (twist_op_diag_sub_sum_mem F θ hθ θ' (le_refl K) b')
    have hsum1 := add_mem h1' hsub_sum
    rwa [sub_add_sub_cancel] at hsum1
  -- Step 4: Recombine the square sum and discard the `a + b ≥ K` triangle difference.
  have hrect_split : (∑ a ∈ Finset.range K, t a 0) +
      (∑ b ∈ Finset.range K, ∑ a ∈ Finset.range K, (if b = 0 then 0 else t a b)) =
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, t a b := by
    have hKpos : 0 < K := by omega
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase (Finset.range K) (fun b ↦ ∑ a ∈ Finset.range K, t a b)
      (Finset.mem_range.mpr hKpos)]
    congr 1
    rw [← Finset.add_sum_erase (Finset.range K)
      (fun b ↦ ∑ a ∈ Finset.range K, if b = 0 then 0 else t a b) (Finset.mem_range.mpr hKpos)]
    simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp [(Finset.mem_erase.mp hb).1]
  have htri := sum_triangle_sub_rect_mem (F.fil (M + 1) 1) t K ht_mem
  have hcomb := sub_mem (sub_mem (add_mem hmc_add htri) hmc_th) hmc_tw
  have heq : F.maurerCartanCurvature (θ + θ') -
      (F.maurerCartanCurvature θ + (twistWeakFiltration F θ hθ).maurerCartanCurvature θ') =
      (F.maurerCartanCurvature (θ + θ') -
        ∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, t ab.1 ab.2) +
      ((∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, t ab.1 ab.2) -
        ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, t a b) -
      (F.maurerCartanCurvature θ - ∑ a ∈ Finset.range K, t a 0) -
      ((twistWeakFiltration F θ hθ).maurerCartanCurvature θ' -
        ∑ b ∈ Finset.range K, ∑ a ∈ Finset.range K, (if b = 0 then 0 else t a b)) := by
    rw [← hrect_split]
    abel
  rwa [heq]

/-- Equivalence characterizing Maurer–Cartan elements of the twisted $L_\infty[1]$-algebra
$A^\theta$: $\theta + \theta'$ is Maurer–Cartan in $A$ iff $\theta'$ is Maurer–Cartan in
$A^\theta$. -/
theorem isMaurerCartan_add_iff [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) (θ' : L 0) :
    F.IsMaurerCartan (θ + θ') ↔ (twistWeakFiltration F θ hθ).IsMaurerCartan θ' := by
  rw [WeakFiltration.isMaurerCartan_iff, WeakFiltration.isMaurerCartan_iff,
    maurerCartanCurvature_add F θ hθ θ', (F.isMaurerCartan_iff θ).mp hθ, zero_add]

end Curvature

section Witness

private def twWitnessL (R : Type u) : ℤ → Type u
  | 0 => R
  | 1 => R
  | _ => PUnit

private instance instAddCommGroupTwWitnessL (R : Type u) [CommRing R] :
    ∀ i : ℤ, AddCommGroup (twWitnessL R i)
  | 0 => inferInstanceAs (AddCommGroup R)
  | 1 => inferInstanceAs (AddCommGroup R)
  | Int.ofNat (_ + 2) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

private instance instModuleTwWitnessL (R : Type u) [CommRing R] :
    ∀ i : ℤ, Module R (twWitnessL R i)
  | 0 => inferInstanceAs (Module R R)
  | 1 => inferInstanceAs (Module R R)
  | Int.ofNat (_ + 2) => inferInstanceAs (Module R PUnit)
  | Int.negSucc _ => inferInstanceAs (Module R PUnit)

private def twZero {R : Type u} (c : R) : twWitnessL R 0 := c

private def twOne {R : Type u} (c : R) : twWitnessL R 1 := c

private def twZeroLin (R : Type u) [CommRing R] : twWitnessL R 0 →ₗ[R] R where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def twOneLin (R : Type u) [CommRing R] : R →ₗ[R] twWitnessL R 1 where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def twProj0 (R : Type u) [CommRing R] :
    (⨁ i : ℤ, twWitnessL R i) →ₗ[R] R :=
  (twZeroLin R).comp (DirectSum.component R ℤ (twWitnessL R) 0)

private noncomputable def twIn1 (R : Type u) [CommRing R] :
    R →ₗ[R] ⨁ i : ℤ, twWitnessL R i :=
  (DirectSum.lof R ℤ (twWitnessL R) 1).comp (twOneLin R)

private lemma twProj0_of_eq (R : Type u) [CommRing R] (c : R) :
    twProj0 R (DirectSum.of (twWitnessL R) 0 (twZero c)) = c := by
  change (DirectSum.of (twWitnessL R) 0 (twZero c)) 0 = c
  rw [DirectSum.of_eq_same]
  rfl

private lemma twProj0_of_ne (R : Type u) [CommRing R] {i : ℤ} (hi : i ≠ 0) (v : twWitnessL R i) :
    twProj0 R (DirectSum.of (twWitnessL R) i v) = 0 := by
  change (DirectSum.of (twWitnessL R) i v) 0 = 0
  rw [DirectSum.of_eq_of_ne _ _ _ hi.symm]

private lemma twProj0_twIn1 (R : Type u) [CommRing R] (c : R) :
    twProj0 R (twIn1 R c) = 0 := by
  rw [twProj0, twIn1]
  change (DirectSum.lof R ℤ (twWitnessL R) 1 (twOneLin R c)) 0 = 0
  simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]

private lemma twIn1_apply1 (R : Type u) [CommRing R] (c : R) :
    (twIn1 R c) 1 = twOne c := by
  simp [twIn1, DirectSum.lof_eq_of]
  rfl

private lemma twIn1_apply_ne (R : Type u) [CommRing R] {m : ℤ} (hm : m ≠ 1) (c : R) :
    (twIn1 R c) m = 0 := by
  simp [twIn1, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm]

private noncomputable def twWitnessOpFun (R : Type u) [CommRing R] :
    ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, twWitnessL R i)
      (⨁ i : ℤ, twWitnessL R i)
  | 1 =>
    { toFun := fun z ↦ -(twIn1 R (twProj0 R (z 0)))
      map_update_add' := fun z r x y ↦ by
        fin_cases r; simp [Function.update_self, map_add, neg_add_rev, add_comm]
      map_update_smul' := fun z r c x ↦ by
        fin_cases r
        simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_smul, smul_eq_mul,
          smul_neg, neg_inj, RingHom.id_apply]
        rw [← smul_eq_mul, map_smul] }
  | 2 =>
    { toFun := fun z ↦ (2 : R) • twIn1 R (twProj0 R (z 0) * twProj0 R (z 1))
      map_update_add' := fun z r x y ↦ by
        fin_cases r <;> simp [Function.update_self, Function.update_of_ne, add_mul, mul_add,
          map_add, smul_add]
      map_update_smul' := fun z r c x ↦ by
        fin_cases r
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_smul, smul_eq_mul,
            ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, RingHom.id_apply]
          rw [mul_assoc, ← smul_eq_mul c, map_smul, smul_comm]
        · simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
            Function.update_of_ne, Function.update_self, map_smul, smul_eq_mul, RingHom.id_apply]
          rw [mul_left_comm, ← smul_eq_mul c, map_smul, smul_comm] }
  | _ => 0

private lemma twWitnessOpFun_comp0 (R : Type u) [CommRing R] (k : ℕ)
    (z : Fin k → ⨁ i : ℤ, twWitnessL R i) :
    twProj0 R (twWitnessOpFun R k z) = 0 := by
  rcases k with _ | _ | _ | k
  · simp [twWitnessOpFun]
  · simp [twWitnessOpFun, twProj0_twIn1]
  · simp [twWitnessOpFun, twProj0_twIn1]
  · simp [twWitnessOpFun]

private noncomputable def twWitnessAlgebra (R : Type u) [CommRing R] :
    Algebra R (twWitnessL R) where
  op := twWitnessOpFun R
  op_zero := rfl
  op_homogeneous k d x m hm := by
    rcases k with _ | _ | _ | k
    · simp [twWitnessOpFun]
    · by_cases hd : d 0 = 0
      · have hm1 : m ≠ 1 := by simpa [hd] using hm
        change -((twIn1 R (twProj0 R (DirectSum.of (twWitnessL R) (d 0) (x 0)))) m) = 0
        rw [twIn1_apply_ne R hm1, neg_zero]
      · have h0 : twProj0 R (DirectSum.of (twWitnessL R) (d 0) (x 0)) = 0 := twProj0_of_ne R hd _
        simp [twWitnessOpFun, h0]
    · by_cases hd : d 0 = 0 ∧ d 1 = 0
      · have hm1 : m ≠ 1 := by
          intro h; apply hm; rw [h, Fin.sum_univ_two, hd.1, hd.2]; norm_num
        change ((2 : R) • twIn1 R (twProj0 R (DirectSum.of (twWitnessL R) (d 0) (x 0)) *
          twProj0 R (DirectSum.of (twWitnessL R) (d 1) (x 1)))) m = 0
        rw [DirectSum.smul_apply, twIn1_apply_ne R hm1, smul_zero]
      · have h0 : twProj0 R (DirectSum.of (twWitnessL R) (d 0) (x 0)) *
            twProj0 R (DirectSum.of (twWitnessL R) (d 1) (x 1)) = 0 := by
          by_cases h0' : d 0 = 0
          · have h1' : d 1 ≠ 0 := fun h1 ↦ hd ⟨h0', h1⟩
            rw [twProj0_of_ne R h1', mul_zero]
          · rw [twProj0_of_ne R h0', zero_mul]
        simp [twWitnessOpFun, h0]
    · simp [twWitnessOpFun]
  op_symm k d x σ := by
    rcases k with _ | _ | _ | k
    · have hσ : σ = 1 := Equiv.Perm.ext fun i ↦ i.elim0
      rw [hσ, koszulPermSign_one, one_smul]
      rfl
    · have hσ : σ = 1 := Equiv.Perm.ext fun i ↦ Fin.ext (by omega)
      rw [hσ, koszulPermSign_one, one_smul]
      rfl
    · by_cases hd : d 0 = 0 ∧ d 1 = 0
      · have hsign : koszulPermSign d σ = 1 := by
          rw [koszulPermSign_def]
          refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b _ ↦ ?_
          split_ifs
          · have hy : d (σ a) = 0 := by
              have h' : σ a = 0 ∨ σ a = 1 := by
                rcases (by omega : (σ a).val = 0 ∨ (σ a).val = 1) with h0 | h1
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext h1)
              rcases h' with h0 | h1
              · rw [h0, hd.1]
              · rw [h1, hd.2]
            rw [hy, zero_mul, Int.negOnePow_zero]
          · rfl
        rw [hsign, one_smul]
        change (2 : R) • twIn1 R (twProj0 R (DirectSum.of _ (d (σ 0)) (x (σ 0))) *
            twProj0 R (DirectSum.of _ (d (σ 1)) (x (σ 1)))) =
          (2 : R) • twIn1 R (twProj0 R (DirectSum.of _ (d 0) (x 0)) *
            twProj0 R (DirectSum.of _ (d 1) (x 1)))
        have hσ01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
          have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
          rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0 <;>
            rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1) with h1 | h1
          · exact absurd (Fin.ext (h0.trans h1.symm)) hne
          · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
          · exact Or.inr ⟨Fin.ext h0, Fin.ext h1⟩
          · exact absurd (Fin.ext (h0.trans h1.symm)) hne
        have hof_eq : ∀ {a b : Fin 2}, a = b →
            DirectSum.of (twWitnessL R) (d a) (x a) = DirectSum.of (twWitnessL R) (d b) (x b) := by
          rintro a _ rfl; rfl
        rcases hσ01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [hof_eq h0, hof_eq h1]
        · rw [hof_eq h0, hof_eq h1, mul_comm]
      · have h0L : twProj0 R (DirectSum.of (twWitnessL R) (d (σ 0)) (x (σ 0))) *
            twProj0 R (DirectSum.of (twWitnessL R) (d (σ 1)) (x (σ 1))) = 0 := by
          have hne : ¬ (d (σ 0) = 0 ∧ d (σ 1) = 0) := by
            intro ⟨hs0, hs1⟩
            apply hd
            rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0 <;>
              rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1) with h1 | h1
            · exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
            · rw [show σ 0 = 0 from Fin.ext h0] at hs0
              rw [show σ 1 = 1 from Fin.ext h1] at hs1
              exact ⟨hs0, hs1⟩
            · rw [show σ 0 = 1 from Fin.ext h0] at hs0
              rw [show σ 1 = 0 from Fin.ext h1] at hs1
              exact ⟨hs1, hs0⟩
            · exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
          by_cases h0' : d (σ 0) = 0
          · have h1' : d (σ 1) ≠ 0 := fun h1 ↦ hne ⟨h0', h1⟩
            rw [twProj0_of_ne R h1', mul_zero]
          · rw [twProj0_of_ne R h0', zero_mul]
        have h0R : twProj0 R (DirectSum.of (twWitnessL R) (d 0) (x 0)) *
            twProj0 R (DirectSum.of (twWitnessL R) (d 1) (x 1)) = 0 := by
          by_cases h0' : d 0 = 0
          · have h1' : d 1 ≠ 0 := fun h1 ↦ hd ⟨h0', h1⟩
            rw [twProj0_of_ne R h1', mul_zero]
          · rw [twProj0_of_ne R h0', zero_mul]
        change (2 : R) • twIn1 R (twProj0 R (DirectSum.of _ (d (σ 0)) (x (σ 0))) *
            twProj0 R (DirectSum.of _ (d (σ 1)) (x (σ 1)))) =
          koszulPermSign d σ • ((2 : R) • twIn1 R (twProj0 R (DirectSum.of _ (d 0) (x 0)) *
            twProj0 R (DirectSum.of _ (d 1) (x 1))))
        rw [h0L, h0R]
        simp
    · simp [twWitnessOpFun]
  jacobi _ _ d x := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [jacobiSummand_def]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hz : ∀ (q : ℕ) (w : ⨁ j : ℤ, twWitnessL R j)
        (tail : Fin q → ⨁ j : ℤ, twWitnessL R j),
        twProj0 R w = 0 → twWitnessOpFun R (q + 1) (Fin.cons w tail) = 0 := fun q w tail hw ↦ by
      rcases q with _ | _ | q
      · simp [twWitnessOpFun, hw]
      · simp [twWitnessOpFun, hw]
      · simp [twWitnessOpFun]
    rw [hz _ _ _ (twWitnessOpFun_comp0 R _ _), smul_zero]

private lemma natCast_ne_zero_of_algebraRat (R : Type u) [CommRing R] [_root_.Algebra ℚ R]
    [Nontrivial R] (n : ℕ) (hn : n ≠ 0) : (n : R) ≠ 0 := by
  have hinv : (n : R) * algebraMap ℚ R (n : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]
  exact left_ne_zero_of_mul_eq_one hinv

/-- Positive and negative witnesses for `WeakFiltration.IsMaurerCartan` and Getzler's twist
over every nontrivial $\mathbb{Q}$-algebra `R`, concentrated in degrees `0` and `1`: nonzero
Maurer–Cartan elements exist, non-MC elements exist, and twisting at $\theta = 1$ shifts the
curvature linearly by $l_2(1, \theta')$. -/
theorem exists_nontrivial_maurerCartan_twist (R : Type u) [CommRing R] [_root_.Algebra ℚ R]
    [Nontrivial R] :
    ∃ (L : ℤ → Type u) (_ : ∀ i, AddCommGroup (L i)) (_ : ∀ i, Module R (L i))
      (A : Algebra R L) (F : WeakFiltration A) (θ θ_bad : L 0)
      (hθ : F.IsMaurerCartan θ),
      (∀ i : ℤ, i ≠ 0 → i ≠ 1 → Subsingleton (L i)) ∧
        θ ≠ 0 ∧ ¬ F.IsMaurerCartan θ_bad ∧
          (twistWeakFiltration F θ hθ).maurerCartanCurvature θ_bad ≠ 0 := by
  let A := twWitnessAlgebra R
  let F : WeakFiltration A := WeakFiltration.ofEventuallyBot
    (fun n _ ↦ if n ≤ 1 then ⊤ else ⊥)
    (fun _ ↦ by simp)
    (fun _ a b hab ↦ by dsimp only; split_ifs <;> simp_all)
    (fun _ ↦ ⟨1, fun n hn ↦ by simp [show ¬ n + 1 ≤ 1 by omega]⟩)
    3
    (fun k hk d x m ↦ by
      have hz : A.op k (fun r ↦ DirectSum.of (twWitnessL R) (d r) (x r)) = 0 := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        change twWitnessOpFun R (k' + 3) _ = 0
        simp [twWitnessOpFun]
      simp [hz])
  have hmc_formula : ∀ c : R,
      F.maurerCartanCurvature (twZero c) = twOne (-c + c * c) := fun c ↦ by
    rw [F.maurerCartanCurvature_eq_sum_of_eventually_zero (twZero c) 2 fun k hk ↦ by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      change twWitnessOpFun R (k' + 3) _ = 0
      simp [twWitnessOpFun]]
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h1 : (A.op 1 (fun _ ↦ DirectSum.of (twWitnessL R) 0 (twZero c))) 1 = twOne (-c) := by
      change (-(twIn1 R (twProj0 R (DirectSum.of (twWitnessL R) 0 (twZero c))))) 1 = twOne (-c)
      rw [twProj0_of_eq]
      exact congrArg Neg.neg (twIn1_apply1 R c)
    have h2 : (A.op 2 (fun _ ↦ DirectSum.of (twWitnessL R) 0 (twZero c))) 1 =
        (2 : R) • twOne (c * c) := by
      change ((2 : R) • twIn1 R (twProj0 R (DirectSum.of (twWitnessL R) 0 (twZero c)) *
          twProj0 R (DirectSum.of (twWitnessL R) 0 (twZero c)))) 1 = _
      rw [twProj0_of_eq, DirectSum.smul_apply, twIn1_apply1]
    rw [h1, h2]
    have hhalf : algebraMap ℚ R ((2 : ℕ).factorial : ℚ)⁻¹ * (2 : R) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    change algebraMap ℚ R (1 : ℚ)⁻¹ • (-c : R) +
        algebraMap ℚ R ((2 : ℕ).factorial : ℚ)⁻¹ • ((2 : R) • (c * c : R)) = -c + c * c
    rw [inv_one, map_one, one_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hhalf, one_mul]
  have hθ : F.IsMaurerCartan (twZero (1 : R)) := by
    rw [WeakFiltration.isMaurerCartan_iff, hmc_formula]
    change -(1 : R) + 1 * 1 = 0
    ring
  have h2ne : (2 : R) ≠ 0 := by
    simpa using natCast_ne_zero_of_algebraRat R 2 (by decide)
  have h6ne : (6 : R) ≠ 0 := by
    simpa using natCast_ne_zero_of_algebraRat R 6 (by decide)
  have hconc : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → Subsingleton (twWitnessL R i) := by
    intro i hi0 hi1
    cases i with
    | ofNat n =>
      rcases n with _ | _ | n
      · exact absurd rfl hi0
      · exact absurd rfl hi1
      · exact inferInstanceAs (Subsingleton PUnit)
    | negSucc _ => exact inferInstanceAs (Subsingleton PUnit)
  refine ⟨twWitnessL R, inferInstance, inferInstance, A, F,
      twZero (1 : R), twZero (2 : R), hθ, hconc, (one_ne_zero : (1 : R) ≠ 0), ?_, ?_⟩
  · rw [WeakFiltration.isMaurerCartan_iff, hmc_formula]
    change -(2 : R) + 2 * 2 ≠ 0
    rwa [show -(2 : R) + 2 * 2 = (2 : R) by ring]
  · have hadd := maurerCartanCurvature_add F (twZero (1 : R)) hθ (twZero (2 : R))
    rw [(WeakFiltration.isMaurerCartan_iff F _).mp hθ, zero_add] at hadd
    rw [← hadd]
    change F.maurerCartanCurvature (twZero (1 + 2 : R)) ≠ 0
    rw [hmc_formula]
    change -(1 + 2 : R) + (1 + 2) * (1 + 2) ≠ 0
    rwa [show -(1 + 2 : R) + (1 + 2) * (1 + 2) = (6 : R) by ring]

end Witness

end PaperLib.Algebra.DifferentialGraded
