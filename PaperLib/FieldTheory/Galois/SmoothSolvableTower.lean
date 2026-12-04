/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IntermediateField.DegBoundedTower

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Prime-Smooth Solvable Galois Groups and Degree-Bounded Radical Towers

Over a field `K` of characteristic zero, any nonzero polynomial `g : K[X]` whose Galois group
`g.Gal` is solvable and `k`-prime-smooth (every prime `p` dividing `Nat.card g.Gal` satisfies
`p ≤ k`) splits in an intermediate field `N` of `AlgebraicClosure K / K` containing the embedded
splitting field of `g` and reachable from `⊥` by a finite radical tower chain whose step
exponents all satisfy `0 < n ≤ k`. In particular, `N` is a degree-`k`-bounded tower over `⊥`, the
embedded splitting field is degree-`k`-bounded solvable over `⊥`, and `N / K` is a standalone
degree-`k`-bounded extension. All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.FieldTheory.Galois.isRadicalTowerChain_of_isSolvable_gal_prime_le`: constructs a
  finite radical tower chain from `⊥` to `N ≤ AlgebraicClosure K` with step exponents `0 < n ≤ k`
  containing the embedded splitting field of `g` and splitting `g`.
* `PaperLib.FieldTheory.Galois.isDegBoundedTower_of_isSolvable_gal_prime_le`: deduces the
  corresponding `IsRadicalTower`, `IsDegBoundedTower k`, `IsDegBoundedSolvable k`, and
  `Algebra.IsDegBoundedExtension k` conclusions.

## References

* S. Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics **211**, Springer New York
  (2002), Ch. VI, §7, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* D. A. Cox, *Galois Theory*, 2nd ed., John Wiley & Sons (2012), Ch. 8,
  doi:10.1002/9781118218457.

## Tags

Galois theory, solvable Galois group, Kummer extension, radical tower, degree-bounded tower
-/

public section

open Polynomial IntermediateField

namespace PaperLib.FieldTheory.Galois

private lemma isPrimitiveRoot_algebraicClosure_of_prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) :
    ∃ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ p := by
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : HasEnoughRootsOfUnity (AlgebraicClosure K) p :=
    AlgebraicClosure.hasEnoughRootsOfUnity K p
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) p

private lemma radicalTowerChain_trans {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ} :
    ∀ {t₂ : ℕ} {A B C : IntermediateField F E}
      {M₁ : Fin (t₂ + 1) → IntermediateField F E} {t₁ : ℕ}
      {M₀ : Fin (t₁ + 1) → IntermediateField F E},
      IsRadicalTowerChain A B M₀ →
      (∀ i : Fin t₁, ∃ x : E, ∃ n : ℕ,
        0 < n ∧ n ≤ k ∧ IsRadicalStep (M₀ i.castSucc) (M₀ i.succ) x n) →
      IsRadicalTowerChain B C M₁ →
      (∀ i : Fin t₂, ∃ x : E, ∃ n : ℕ,
        0 < n ∧ n ≤ k ∧ IsRadicalStep (M₁ i.castSucc) (M₁ i.succ) x n) →
      ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E),
        IsRadicalTowerChain A C M ∧
        (∀ i : Fin t, ∃ x : E, ∃ n : ℕ,
          0 < n ∧ n ≤ k ∧ IsRadicalStep (M i.castSucc) (M i.succ) x n)
  | 0, _, B, C, M₁, t₁, M₀, h0, hs0, h1, _ => by
    have hBC : B = C := by rw [← h1.2.1]; exact h1.1.symm
    exact ⟨t₁, M₀, hBC ▸ h0, hs0⟩
  | t₂ + 1, _, B, C, M₁, t₁, M₀, h0, hs0, h1, hs1 => by
    let M₁' : Fin (t₂ + 1) → IntermediateField F E := fun j ↦ M₁ j.castSucc
    have h1' : IsRadicalTowerChain B (M₁ (Fin.last t₂).castSucc) M₁' :=
      ⟨h1.1, rfl, fun j ↦ h1.2.2 j.castSucc⟩
    obtain ⟨t, M, hM, hsM⟩ := radicalTowerChain_trans h0 hs0 h1' fun j ↦ hs1 j.castSucc
    have hlast_eq : C = M₁ (Fin.last t₂).succ := by rw [← h1.2.1]; rfl
    obtain ⟨x, n, hn0, hnk, hstep⟩ := hs1 (Fin.last t₂)
    rw [← hlast_eq] at hstep
    refine ⟨t + 1, Fin.snoc (α := fun _ ↦ IntermediateField F E) M C, ?_, ?_⟩
    · refine ⟨by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hM.1,
        Fin.snoc_last _ _, fun i ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hM.2.2 j
      · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hM.2.1] using ⟨x, n, hstep⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hsM j
      · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hM.2.1]
          using ⟨x, n, hn0, hnk, hstep⟩

private lemma adjoin_rootsOfUnity_list_chain {K : Type*} [Field K] [CharZero K] {k : ℕ} :
    ∀ (ps : List ℕ) (B₀ : IntermediateField K (AlgebraicClosure K)),
      (∀ p ∈ ps, p.Prime ∧ p ≤ k) →
      ∃ (B : IntermediateField K (AlgebraicClosure K)) (t : ℕ)
        (M : Fin (t + 1) → IntermediateField K (AlgebraicClosure K)),
        IsRadicalTowerChain B₀ B M ∧
        (∀ i : Fin t, ∃ x : AlgebraicClosure K, ∃ n : ℕ,
          0 < n ∧ n ≤ k ∧ IsRadicalStep (M i.castSucc) (M i.succ) x n) ∧
        (∀ p ∈ ps, ∃ ζ : B, IsPrimitiveRoot (ζ : AlgebraicClosure K) p)
  | [], B₀, _ =>
    ⟨B₀, 0, fun _ ↦ B₀, ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, fun _ h ↦ by cases h⟩
  | p :: ps, B₀, hps => by
    have ⟨hp, hpk⟩ := hps p (by simp)
    obtain ⟨ζ, hζ⟩ := isPrimitiveRoot_algebraicClosure_of_prime (K := K) hp
    let B₁ : IntermediateField K (AlgebraicClosure K) := B₀ ⊔ K⟮ζ⟯
    have hstep₀ : IsRadicalStep B₀ B₁ ζ p := ⟨hp.pos, hζ.pow_eq_one ▸ B₀.one_mem, rfl⟩
    obtain ⟨B, t, M, hchain, hsteps, hprim⟩ :=
      adjoin_rootsOfUnity_list_chain ps B₁ fun q hq ↦ hps q (by simp [hq])
    let M' : Fin (t + 2) → IntermediateField K (AlgebraicClosure K) := Fin.cons B₀ M
    have hM'last : M' (Fin.last (t + 1)) = B := by
      have hlast' : Fin.last (t + 1) = (Fin.last t).succ := rfl
      dsimp only [M']; rw [hlast', Fin.cons_succ]; exact hchain.2.1
    refine ⟨B, t + 1, M', ⟨rfl, hM'last, fun i ↦ ?_⟩, fun i ↦ ?_, fun q hq ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨ζ, p, by simpa only [M', Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
          Fin.cons_one, hchain.1] using hstep₀⟩
      · simpa only [M', Fin.castSucc_succ, Fin.cons_succ] using hchain.2.2 j
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨ζ, p, hp.pos, hpk, by simpa only [M', Fin.castSucc_zero, Fin.cons_zero,
          Fin.succ_zero_eq_one, Fin.cons_one, hchain.1] using hstep₀⟩
      · simpa only [M', Fin.castSucc_succ, Fin.cons_succ] using hsteps j
    · rcases List.mem_cons.mp hq with rfl | hq'
      · have hB₁B : B₁ ≤ B :=
          (isRadicalTower_iff_exists_isRadicalTowerChain.mpr ⟨t, M, hchain⟩).le
        exact ⟨⟨ζ, hB₁B (le_sup_right (a := B₀) (mem_adjoin_simple_self K ζ))⟩, hζ⟩
      · exact hprim q hq'

private lemma exists_surj_multiplicative_zmod_of_prime_dvd_factor
    {G : Type*} [Group G] {ι : Type*} (i₀ : ι) (n : ι → ℕ)
    (Q : Type*) [Group Q] (qhom : G →* Q) (hq : Function.Surjective qhom)
    (e : Q ≃* ((i : ι) → Multiplicative (ZMod (n i))))
    (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ n i₀) :
    ∃ (π : G →* Multiplicative (ZMod p)), p ∣ Nat.card G ∧ Function.Surjective π := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let proj : ((i : ι) → Multiplicative (ZMod (n i))) →* Multiplicative (ZMod (n i₀)) :=
    Pi.evalMonoidHom (fun i ↦ Multiplicative (ZMod (n i))) i₀
  have hproj_surj : Function.Surjective proj := fun y ↦ ⟨Function.update 1 i₀ y, by simp [proj]⟩
  let castM : Multiplicative (ZMod (n i₀)) →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hpdvd (ZMod p)).toAddMonoidHom
  have hcast_surj : Function.Surjective castM := fun z ↦ by
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective hpdvd (Multiplicative.toAdd z)
    exact ⟨Multiplicative.ofAdd a, Multiplicative.toAdd.injective (by simpa [castM] using ha)⟩
  let π : G →* Multiplicative (ZMod p) := castM.comp (proj.comp (e.toMonoidHom.comp qhom))
  have hπ_surj : Function.Surjective π := hcast_surj.comp (hproj_surj.comp (e.surjective.comp hq))
  have hcard_dvd : p ∣ Nat.card G := by
    have hq_card : Nat.card (G ⧸ π.ker) = p := by
      have heq := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
      rw [Nat.card_congr (heq.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [hq_card] at hlag; exact ⟨Nat.card π.ker, hlag⟩
  exact ⟨π, hcard_dvd, hπ_surj⟩

private lemma exists_surj_multiplicative_zmod_prime_of_isSolvable
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (π : G →* Multiplicative (ZMod p)),
      p ∣ Nat.card G ∧ Function.Surjective π := by
  have hne_top : commutator G ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hnt : Nontrivial (Group.Abelianization G) := by
    rw [nontrivial_iff]; by_contra! hsub; apply hne_top; rw [eq_top_iff]; intro g _
    rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker]
    exact hsub (Group.Abelianization.of g) 1
  have : Finite (Group.Abelianization G) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of G)
  obtain ⟨ι, hι, n, hn_gt, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Group.Abelianization G)
  have : Nonempty ι := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    have : Subsingleton ((i : ι) → Multiplicative (ZMod (n i))) := inferInstance
    have : Subsingleton (Group.Abelianization G) := e.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton (Group.Abelianization G)
  let i₀ : ι := Classical.arbitrary ι
  set p : ℕ := (n i₀).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by have := hn_gt i₀; omega)
  obtain ⟨π, hcard_dvd, hπ_surj⟩ := exists_surj_multiplicative_zmod_of_prime_dvd_factor i₀ n
    (Group.Abelianization G) Group.Abelianization.of (Group.Abelianization.surjective_of G) e p
    hp_prime (Nat.minFac_dvd (n i₀))
  exact ⟨p, ⟨hp_prime⟩, π, hcard_dvd, hπ_surj⟩

private lemma kummer_step_card_lt {B₀ E : Type*} [Field B₀] [Field E] [Algebra B₀ E]
    [FiniteDimensional B₀ E] [IsGalois B₀ E] {M : IntermediateField B₀ E}
    {p : ℕ} (hp : p.Prime) {π : Gal(E/M) →* Multiplicative (ZMod p)}
    (hπ : Function.Surjective π) :
    let L : IntermediateField M E := IntermediateField.fixedField π.ker
    let L' : IntermediateField B₀ E := L.restrictScalars B₀
    Nat.card Gal(E/L') < Nat.card Gal(E/M) := by
  intro L L'
  have : π.ker.Normal := MonoidHom.normal_ker π
  have : IsGalois M E := IsGalois.tower_top_intermediateField M
  have : FiniteDimensional M E := FiniteDimensional.right B₀ M E
  let eL : Gal(E/L') ≃* Gal(E/L) :=
    { toFun := fun σ ↦ { σ with commutes' := fun x ↦ σ.commutes ⟨x.1, x.2⟩ },
      invFun := fun σ ↦ { σ with commutes' := fun x ↦ σ.commutes ⟨x.1, x.2⟩ },
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl,
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have hcard_L : Nat.card Gal(E/L') = Nat.card π.ker := by
    rw [Nat.card_congr eL.toEquiv, ← Nat.card_congr L.fixingSubgroupEquiv.toEquiv,
      IntermediateField.fixingSubgroup_fixedField]
  have hcard_quot : Nat.card (Gal(E/M) ⧸ π.ker) = p := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective π hπ
    rw [Nat.card_congr (heq.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [hcard_quot, ← hcard_L] at hlag
  have hpos : 0 < Nat.card Gal(E/L') := Nat.card_pos; have hp2 : 2 ≤ p := hp.two_le; nlinarith

private lemma kummer_step_of_adjoin_eq_top
    {K : Type*} [Field K] {E : IntermediateField K (AlgebraicClosure K)}
    {B₀' : IntermediateField K E} {M : IntermediateField B₀' E} {L : IntermediateField M E}
    {p : ℕ} (hp : 0 < p) {αL : L} {aM : M} (haM : αL ^ p = algebraMap M L aM)
    (hαL_top : M⟮αL⟯ = ⊤) :
    IsRadicalStep ((M.restrictScalars K).map E.val)
      (((L.restrictScalars B₀').restrictScalars K).map E.val)
        ((αL : E) : AlgebraicClosure K) p := by
  let αE : E := (αL : E)
  let αAlg : AlgebraicClosure K := (αE : AlgebraicClosure K)
  have hαp_M : αE ^ p ∈ M := by
    have h2 := congr_arg (fun z : L ↦ (z : E)) haM
    change αE ^ p = (aM : E) at h2; exact h2 ▸ aM.2
  let L' : IntermediateField B₀' E := L.restrictScalars B₀'
  have hL_eq_M_adjoin : L' = (M⟮αE⟯).restrictScalars B₀' := by
    have hmap : M⟮αL⟯.map L.val = M⟮αE⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    ext y; simp only [L', mem_restrictScalars]; constructor
    · intro hy; rw [← hmap]; exact ⟨⟨y, hy⟩, hαL_top.symm ▸ trivial, rfl⟩
    · intro hy; exact (adjoin_simple_le_iff.mpr αL.2) hy
  have h1 : L'.restrictScalars K = (M.restrictScalars K) ⊔ K⟮αE⟯ := by
    let T : IntermediateField M E :=
      { ((M.restrictScalars K) ⊔ K⟮αE⟯).toSubfield with
        algebraMap_mem' := fun m ↦ le_sup_left (a := M.restrictScalars K) m.2 }
    have hMα_le_T : M⟮αE⟯ ≤ T :=
      adjoin_simple_le_iff.mpr
        (le_sup_right (a := M.restrictScalars K) (mem_adjoin_simple_self K αE))
    refine le_antisymm ?_ ?_
    · intro y hy; exact hMα_le_T (by rwa [← mem_restrictScalars B₀', ← hL_eq_M_adjoin])
    · refine sup_le ?_ (adjoin_simple_le_iff.mpr αL.2)
      intro y hy; rw [mem_restrictScalars, mem_restrictScalars]; exact L.algebraMap_mem ⟨y, hy⟩
  have hL_K_eq : (L'.restrictScalars K).map E.val =
    ((M.restrictScalars K).map E.val) ⊔ K⟮αAlg⟯ := by
    rw [h1, IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]; rfl
  exact ⟨hp, ⟨αE ^ p, hαp_M, rfl⟩, hL_K_eq⟩

private lemma kummer_chain_of_isGalois_aux
    {K : Type*} [Field K] {k : ℕ}
    {B₀ E : IntermediateField K (AlgebraicClosure K)}
    (B₀' : IntermediateField K E) (hB₀' : B₀'.map E.val = B₀)
    [IsGalois B₀' E] [FiniteDimensional B₀' E]
    [Group.IsSolvable Gal(E/B₀')]
    (hp_le : ∀ p : ℕ, p.Prime → p ∣ Nat.card Gal(E/B₀') → p ≤ k)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ Nat.card Gal(E/B₀') →
      ∃ ζ : B₀, IsPrimitiveRoot (ζ : AlgebraicClosure K) p) :
    ∀ (n : ℕ) (M : IntermediateField B₀' E),
      Nat.card Gal(E/M) ≤ n →
      ∃ (t : ℕ) (C : Fin (t + 1) → IntermediateField K (AlgebraicClosure K)),
        IsRadicalTowerChain ((M.restrictScalars K).map E.val) E C ∧
        (∀ i : Fin t, ∃ x : AlgebraicClosure K, ∃ m : ℕ,
          0 < m ∧ m ≤ k ∧ IsRadicalStep (C i.castSucc) (C i.succ) x m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hcard_le
    by_cases hMtop : M = ⊤
    · subst hMtop
      have htop : ((⊤ : IntermediateField B₀' E).restrictScalars K).map E.val = E := by
        rw [restrictScalars_top, ← AlgHom.fieldRange_eq_map, fieldRange_val]
      refine ⟨0, fun _ ↦ E, ⟨htop.symm, rfl, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
    · have hfix_ne : M.fixingSubgroup ≠ ⊥ := by
        intro hbot; apply hMtop; rw [← IsGalois.fixedField_fixingSubgroup M, hbot, fixedField_bot]
      let eGal : M.fixingSubgroup ≃* Gal(E/M) := M.fixingSubgroupEquiv
      have : Finite M.fixingSubgroup := inferInstance
      have hne : ∃ σ ∈ M.fixingSubgroup, σ ≠ 1 := by
        by_contra! h; apply hfix_ne; ext σ; exact ⟨fun hσ ↦ h σ hσ, fun hσ ↦ hσ ▸ one_mem _⟩
      obtain ⟨σ₀, hσ₀_mem, hσ₀_ne⟩ := hne
      have : Nontrivial Gal(E/M) :=
        ⟨⟨eGal ⟨σ₀, hσ₀_mem⟩, 1, fun h ↦
          hσ₀_ne (congr_arg Subtype.val (eGal.injective (h.trans (map_one eGal).symm)))⟩⟩
      have hsurj : Function.Surjective eGal.toMonoidHom := eGal.surjective
      have : Group.IsSolvable Gal(E/M) := Group.isSolvable_of_surjective hsurj
      obtain ⟨p, hp_fact, π, hpdvd_M, hπ_surj⟩ :=
        exists_surj_multiplicative_zmod_prime_of_isSolvable (G := Gal(E/M))
      have hp_prime : p.Prime := hp_fact.out
      have hM_dvd_B₀ : Nat.card Gal(E/M) ∣ Nat.card Gal(E/B₀') := by
        rw [← Nat.card_congr eGal.toEquiv]
        exact Subgroup.card_subgroup_dvd_card M.fixingSubgroup
      have hpdvd_B₀ : p ∣ Nat.card Gal(E/B₀') := hpdvd_M.trans hM_dvd_B₀
      have hpk : p ≤ k := hp_le p hp_prime hpdvd_B₀
      obtain ⟨ζB₀, hζB₀⟩ := hprim p hp_prime hpdvd_B₀
      let N : Subgroup Gal(E/M) := π.ker
      have : N.Normal := MonoidHom.normal_ker π
      let L : IntermediateField M E := IntermediateField.fixedField N
      have : IsGalois M E := IsGalois.tower_top_intermediateField M
      have : FiniteDimensional M E := FiniteDimensional.right B₀' M E
      have : IsGalois M L := IsGalois.of_fixedField_normal_subgroup N
      let eQuot : Gal(L/M) ≃* Multiplicative (ZMod p) :=
        (IsGalois.normalAutEquivQuotient N).symm.trans
          (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)
      have : IsCyclic Gal(L/M) := isCyclic_of_surjective eQuot.symm eQuot.symm.surjective
      have : FiniteDimensional M L := Module.Finite.of_injective L.val.toLinearMap L.val.injective
      have hfinrank_LM : Module.finrank M L = p := by
        rw [← IsGalois.card_aut_eq_finrank,
          Nat.card_congr (eQuot.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
      have hζM_prim : ∃ ζM : M, IsPrimitiveRoot ζM (Module.finrank M L) := by
        rw [hfinrank_LM]
        have hζB₀' : (ζB₀ : AlgebraicClosure K) ∈ B₀'.map E.val := hB₀'.symm ▸ ζB₀.2
        rw [IntermediateField.mem_map] at hζB₀'
        obtain ⟨ζ₁, hζ₁B₀', hζ₁_eq⟩ := hζB₀'
        have hζ₁_E : (ζ₁ : E) ∈ M.restrictScalars B₀' :=
          (M.restrictScalars B₀').algebraMap_mem ⟨ζ₁, hζ₁B₀'⟩
        refine ⟨⟨(ζ₁ : E), hζ₁_E⟩, ?_⟩
        have hinj : Function.Injective (algebraMap M (AlgebraicClosure K)) :=
          (algebraMap M (AlgebraicClosure K)).injective
        rw [← IsPrimitiveRoot.map_iff_of_injective hinj]
        change IsPrimitiveRoot (E.val ζ₁) p; rwa [hζ₁_eq]
      have hμM : (primitiveRoots (Module.finrank M L) M).Nonempty := by
        obtain ⟨ζM, hζM⟩ := hζM_prim
        exact ⟨ζM, (mem_primitiveRoots (hfinrank_LM ▸ hp_prime.pos)).mpr hζM⟩
      obtain ⟨αL, ⟨aM, haM⟩, hαL_top⟩ := exists_root_adjoin_eq_top_of_isCyclic M L hμM
      let αAlg : AlgebraicClosure K := ((αL : E) : AlgebraicClosure K)
      let L' : IntermediateField B₀' E := L.restrictScalars B₀'
      have hstep : IsRadicalStep ((M.restrictScalars K).map E.val)
          ((L'.restrictScalars K).map E.val) αAlg p :=
        kummer_step_of_adjoin_eq_top hp_prime.pos (by rw [← hfinrank_LM]; exact haM.symm) hαL_top
      have hlt : Nat.card Gal(E/L') < n :=
        (kummer_step_card_lt hp_prime hπ_surj).trans_le hcard_le
      obtain ⟨t, C, hC, hsC⟩ := ih (Nat.card Gal(E/L')) hlt L' le_rfl
      let C' : Fin (t + 2) → IntermediateField K (AlgebraicClosure K) :=
        Fin.cons ((M.restrictScalars K).map E.val) C
      have hC'last : C' (Fin.last (t + 1)) = E := by
        dsimp only [C']; rw [show Fin.last (t + 1) = (Fin.last t).succ from rfl, Fin.cons_succ]
        exact hC.2.1
      refine ⟨t + 1, C', ⟨rfl, hC'last, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · refine ⟨αAlg, p, ?_⟩
          simpa only [C', Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
            Fin.cons_one, hC.1] using hstep
        · simpa only [C', Fin.castSucc_succ, Fin.cons_succ] using hC.2.2 j
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · refine ⟨αAlg, p, hp_prime.pos, hpk, ?_⟩
          simpa only [C', Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
            Fin.cons_one, hC.1] using hstep
        · simpa only [C', Fin.castSucc_succ, Fin.cons_succ] using hsC j

/-- If a nonzero polynomial `g : K[X]` over a characteristic-zero field `K` has solvable Galois
group whose prime divisors are at most `k`, then there exists an intermediate field `N` of
`AlgebraicClosure K / K` containing the embedded splitting field, splitting `g`, and reachable from
`⊥` by a finite radical tower chain whose every step exponent satisfies `0 < n ≤ k`. -/
theorem isRadicalTowerChain_of_isSolvable_gal_prime_le
    {K : Type*} [Field K] [CharZero K] {k : ℕ} {g : K[X]} (hg : g ≠ 0)
    (hsol : Group.IsSolvable g.Gal)
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card g.Gal → p ≤ k) :
    ∃ (N : IntermediateField K (AlgebraicClosure K)) (t : ℕ)
      (M : Fin (t + 1) → IntermediateField K (AlgebraicClosure K)),
      IsRadicalTowerChain (⊥ : IntermediateField K (AlgebraicClosure K)) N M ∧
      (∀ i : Fin t, ∃ x : AlgebraicClosure K, ∃ n : ℕ,
        0 < n ∧ n ≤ k ∧ IsRadicalStep (M i.castSucc) (M i.succ) x n) ∧
      (IsAlgClosed.lift : g.SplittingField →ₐ[K] AlgebraicClosure K).fieldRange ≤ N ∧
      (g.map (algebraMap K N)).Splits := by
  let ι : g.SplittingField →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let S : IntermediateField K (AlgebraicClosure K) := ι.fieldRange
  let eS : g.SplittingField ≃ₐ[K] S := ι.equivFieldRange
  have : IsSplittingField K S g := IsSplittingField.of_algEquiv S g eS
  have : FiniteDimensional K S := IsSplittingField.finiteDimensional S g
  have : Normal K S := Normal.of_isSplittingField g
  have : IsGalois K (AlgebraicClosure K) := IsAlgClosure.isGalois K (AlgebraicClosure K)
  have : Algebra.IsSeparable K S :=
    Algebra.isSeparable_tower_bot_of_isSeparable K S (AlgebraicClosure K)
  have : IsGalois K S := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let eGalS : g.Gal ≃* Gal(S/K) := AlgEquiv.autCongr eS
  have hsurjS : Function.Surjective eGalS.toMonoidHom := eGalS.surjective
  have hsol_S : Group.IsSolvable Gal(S/K) := Group.isSolvable_of_surjective hsurjS
  have hp_S : ∀ p : ℕ, p.Prime → p ∣ Nat.card Gal(S/K) → p ≤ k := fun p hp' hdvd ↦
    hp p hp' (by rwa [Nat.card_congr eGalS.toEquiv])
  have hcardS_ne : Nat.card Gal(S/K) ≠ 0 := Nat.card_pos.ne'
  let ps : List ℕ := (Nat.card Gal(S/K)).primeFactorsList
  have hps : ∀ p ∈ ps, p.Prime ∧ p ≤ k := fun p hp_mem ↦
    ⟨Nat.prime_of_mem_primeFactorsList hp_mem,
      hp_S p (Nat.prime_of_mem_primeFactorsList hp_mem) (Nat.dvd_of_mem_primeFactorsList hp_mem)⟩
  obtain ⟨B₀, t₁, M₁, hchain₁, hsteps₁, hprim₁⟩ :=
    adjoin_rootsOfUnity_list_chain ps (⊥ : IntermediateField K (AlgebraicClosure K)) hps
  have : FiniteDimensional K B₀ :=
    (isRadicalTower_iff_exists_isRadicalTowerChain.mpr ⟨t₁, M₁, hchain₁⟩).finiteDimensional_of_bot
  let E : IntermediateField K (AlgebraicClosure K) := B₀ ⊔ S
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_sup B₀ S
  let B₀' : IntermediateField K E := B₀.comap E.val
  let S' : IntermediateField K E := S.comap E.val
  have hB₀' : B₀'.map E.val = B₀ := map_val_comap_val_eq_of_le le_sup_left
  have hS' : S'.map E.val = S := map_val_comap_val_eq_of_le le_sup_right
  have hsup_top : S' ⊔ B₀' = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.map_sup, hS', hB₀', sup_comm, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  let eS' : S' ≃ₐ[K] S := (S'.equivMap E.val).trans (IntermediateField.equivOfEq hS')
  have : FiniteDimensional K B₀' := Module.Finite.of_injective B₀'.val.toLinearMap B₀'.val.injective
  have : FiniteDimensional K S' := Module.Finite.of_injective S'.val.toLinearMap S'.val.injective
  have : IsGalois K S' := IsGalois.of_algEquiv eS'.symm
  have : IsGalois B₀' E := IsGalois.sup_right S' B₀' hsup_top
  have : FiniteDimensional B₀' E := FiniteDimensional.right K B₀' E
  let φ : Gal(E/B₀') →* Gal(S/K) :=
    (AlgEquiv.autCongr eS').toMonoidHom.comp (restrictRestrictAlgEquivMapHom K S' B₀' E)
  have hφ_inj : Function.Injective φ :=
    (AlgEquiv.autCongr eS').injective.comp
      (restrictRestrictAlgEquivMapHom_injective S' B₀' hsup_top)
  have hsol_E : Group.IsSolvable Gal(E/B₀') := Group.isSolvable_of_isSolvable_injective hφ_inj
  have hcard_dvd_S : Nat.card Gal(E/B₀') ∣ Nat.card Gal(S/K) := by
    rw [Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hp_E : ∀ p : ℕ, p.Prime → p ∣ Nat.card Gal(E/B₀') → p ≤ k := fun p hp' hdvd ↦
    hp_S p hp' (hdvd.trans hcard_dvd_S)
  have hprim_E : ∀ p : ℕ, p.Prime → p ∣ Nat.card Gal(E/B₀') →
      ∃ ζ : B₀, IsPrimitiveRoot (ζ : AlgebraicClosure K) p := fun p hp' hdvd ↦
    hprim₁ p ((Nat.mem_primeFactorsList hcardS_ne).mpr ⟨hp', hdvd.trans hcard_dvd_S⟩)
  have hbot_eq : ((⊥ : IntermediateField B₀' E).restrictScalars K).map E.val = B₀ := by
    simpa only [restrictScalars_bot_eq_self] using hB₀'
  obtain ⟨t₂, M₂, hchain₂, hsteps₂⟩ :=
    kummer_chain_of_isGalois_aux B₀' hB₀' hp_E hprim_E
      (Nat.card Gal(E/(⊥ : IntermediateField B₀' E))) ⊥ le_rfl
  rw [hbot_eq] at hchain₂
  obtain ⟨t, M, hchain, hsteps⟩ := radicalTowerChain_trans hchain₁ hsteps₁ hchain₂ hsteps₂
  have hsplits_S : (g.map (algebraMap K S)).Splits := IsSplittingField.splits S g
  have hmap_eq : (g.map (algebraMap K S)).map (IntermediateField.inclusion le_sup_right).toRingHom =
      g.map (algebraMap K E) := by
    rw [Polynomial.map_map]; rfl
  have hgE_ne : (g.map (algebraMap K S)).map
      (IntermediateField.inclusion le_sup_right).toRingHom ≠ 0 :=
    hmap_eq ▸ Polynomial.map_ne_zero hg
  have hsplits_E : (g.map (algebraMap K E)).Splits := by
    refine Polynomial.splits_iff_card_roots.mpr ?_
    rw [← hmap_eq, hsplits_S.roots_map_of_ne_zero hgE_ne, Multiset.card_map,
      ← hsplits_S.natDegree_eq_card_roots, Polynomial.natDegree_map, hmap_eq,
      Polynomial.natDegree_map]
  exact ⟨E, t, M, hchain, hsteps, le_sup_right, hsplits_E⟩

/-- Prime-smooth solvable Galois groups produce a radical and degree-`k`-bounded tower `N` in
`AlgebraicClosure K` splitting `g` and containing the embedded splitting field of `g`. -/
theorem isDegBoundedTower_of_isSolvable_gal_prime_le
    {K : Type*} [Field K] [CharZero K] {k : ℕ} {g : K[X]} (hg : g ≠ 0)
    (hsol : Group.IsSolvable g.Gal)
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card g.Gal → p ≤ k) :
    ∃ N : IntermediateField K (AlgebraicClosure K),
      IsRadicalTower (⊥ : IntermediateField K (AlgebraicClosure K)) N ∧
      IsDegBoundedTower k (⊥ : IntermediateField K (AlgebraicClosure K)) N ∧
      IsDegBoundedSolvable k (⊥ : IntermediateField K (AlgebraicClosure K))
        (IsAlgClosed.lift : g.SplittingField →ₐ[K] AlgebraicClosure K).fieldRange ∧
      Algebra.IsDegBoundedExtension k K N ∧
      (g.map (algebraMap K N)).Splits := by
  obtain ⟨N, t, M, hchain, hsteps, hle, hsplits⟩ :=
    isRadicalTowerChain_of_isSolvable_gal_prime_le hg hsol hp
  have hdeg : IsDegBoundedTower k (⊥ : IntermediateField K (AlgebraicClosure K)) N :=
    isDegBoundedTower_of_forall_isRadicalStep_le hchain.1 hchain.2.1
      fun i ↦ let ⟨x, n, _, hnk, hx⟩ := hsteps i; ⟨x, n, hnk, hx⟩
  exact ⟨N, isRadicalTower_iff_exists_isRadicalTowerChain.mpr ⟨t, M, hchain⟩, hdeg,
    ⟨N, hle, hdeg⟩, (algebra_isDegBoundedExtension_iff_isDegBoundedTower_bot N).mpr hdeg, hsplits⟩

/- Non-vacuity witness: `g = X ^ 2 + 1 : ℚ[X]` with `k = 2` satisfies all hypotheses of both
main theorems. -/
example :
    (∃ (N : IntermediateField ℚ (AlgebraicClosure ℚ)) (t : ℕ)
      (M : Fin (t + 1) → IntermediateField ℚ (AlgebraicClosure ℚ)),
      IsRadicalTowerChain (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N M ∧
      (∀ i : Fin t, ∃ x : AlgebraicClosure ℚ, ∃ n : ℕ,
        0 < n ∧ n ≤ 2 ∧ IsRadicalStep (M i.castSucc) (M i.succ) x n) ∧
      (IsAlgClosed.lift : (X ^ 2 + 1 : ℚ[X]).SplittingField →ₐ[ℚ]
        AlgebraicClosure ℚ).fieldRange ≤ N ∧
      ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ N)).Splits) ∧
    (∃ N : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsRadicalTower (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N ∧
      IsDegBoundedTower 2 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N ∧
      IsDegBoundedSolvable 2 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        (IsAlgClosed.lift : (X ^ 2 + 1 : ℚ[X]).SplittingField →ₐ[ℚ]
          AlgebraicClosure ℚ).fieldRange ∧
      Algebra.IsDegBoundedExtension 2 ℚ N ∧
      ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ N)).Splits) := by
  let g : ℚ[X] := X ^ 2 + 1
  have hg : g ≠ 0 := by
    intro h
    have hev := congr_arg (Polynomial.eval 0) h
    simp [g] at hev
  have hdeg : g.natDegree ≤ 2 := by
    have h1 : (X ^ 2 + C (1 : ℚ)).natDegree = 2 := Polynomial.natDegree_X_pow_add_C
    have h2 : g = X ^ 2 + C (1 : ℚ) := by simp [g]
    rw [h2, h1]
  have hgal_dvd : Nat.card g.Gal ∣ 2 := by
    have : Fact (g.map (algebraMap ℚ g.SplittingField)).Splits :=
      ⟨Polynomial.SplittingField.splits g⟩
    have hinj := Polynomial.Gal.galActionHom_injective g g.SplittingField
    have hdvd1 : Nat.card g.Gal ∣ Nat.card (Equiv.Perm (g.rootSet g.SplittingField)) := by
      rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
      exact Subgroup.card_subgroup_dvd_card (Polynomial.Gal.galActionHom g g.SplittingField).range
    have hcard_roots : Nat.card (g.rootSet g.SplittingField) ≤ 2 := by
      classical
      rw [Polynomial.rootSet_def, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      calc (g.aroots g.SplittingField).toFinset.card
          ≤ (g.aroots g.SplittingField).card := Multiset.toFinset_card_le _
        _ ≤ (g.map (algebraMap ℚ g.SplittingField)).natDegree := Polynomial.card_roots' _
        _ = g.natDegree := Polynomial.natDegree_map (algebraMap ℚ g.SplittingField)
        _ ≤ 2 := hdeg
    have hdvd2 : Nat.card (Equiv.Perm (g.rootSet g.SplittingField)) ∣ 2 := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
      exact (Nat.factorial_dvd_factorial hcard_roots).trans (by decide)
    exact hdvd1.trans hdvd2
  have hcard_le : Nat.card g.Gal ≤ 2 := Nat.le_of_dvd (by decide) hgal_dvd
  have hcard_pos : 0 < Nat.card g.Gal := Nat.card_pos
  have hsol : Group.IsSolvable g.Gal := by
    rcases (by omega : Nat.card g.Gal = 1 ∨ Nat.card g.Gal = 2) with h1 | h2
    · have : Subsingleton g.Gal := Finite.card_le_one_iff_subsingleton.mp h1.le
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic g.Gal := isCyclic_of_prime_card h2
      infer_instance
  have hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card g.Gal → p ≤ 2 := fun p _ hdvd ↦
    Nat.le_of_dvd (by decide) (hdvd.trans hgal_dvd)
  exact ⟨isRadicalTowerChain_of_isSolvable_gal_prime_le hg hsol hp,
    isDegBoundedTower_of_isSolvable_gal_prime_le hg hsol hp⟩

end PaperLib.FieldTheory.Galois
