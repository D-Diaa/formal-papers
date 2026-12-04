module

public import PaperLib.Algebra.Hyperstructure.FuzzyKrasnerIdeal
public import PaperLib.Algebra.Hyperstructure.Hyperideal

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Quotient Krasner $F^{(m,n)}$-Hyperrings, Join Calculus, and Normality

This module develops additive coset evaluation, $F$-hyperideal pushforwards, quotient Krasner
$F^{(m,n)}$-hyperrings, and normal $F$-hyperideals on top of
`PaperLib.Algebra.Hyperstructure.FuzzyKrasnerIdeal`:

1. **Additive set-evaluation calculus & Farshi–Davvaz Lemmas 3.12 and 3.14**: constant-level and
   crisp evaluation laws (`eval_fuzzySetOfSet_eq`, `eval_crisp_eq_crisp_supp`), join support
   identities (`supp_eval_hadd_pair_eq_hopSet`, `FHyperideal.supp_eval_hadd_pair_eq_sup`), and
   coset absorption (`FHyperideal.supp_eval_pair_eq_self_of_subset`,
   `FHyperideal.mem_iff_supp_eval_singleton_eq_self`).
2. **Pushforward $F$-hyperideals (`FHyperideal.map`)**: Galois connection `(map h, comap h)`,
   exact image characterization under surjective homomorphisms (`coe_map_of_surjective`,
   `mem_map_of_surjective`), and correspondence (`comap_map_of_comap_bot_le`).
3. **Quotient Krasner $F^{(m,n)}$-hyperrings (`FHyperideal.FQuotient`)**: coset congruence
   `quotientRel`, quotient carrier `FQuotient I` equipped with canonical `KrasnerFHyperring` and
   `CommKrasnerFHyperring` instances, canonical epimorphism `FHyperideal.mkQ I`, kernel pullback
   `comap_mkQ_bot`, nontriviality criterion, and quotient scalar $F$-identity transfer.
4. **Normal $F$-hyperideals (`FHyperideal.IsNormalFHyperideal`)**: characterization of normality
   by single-valued quotient addition (Farshi–Davvaz Theorem 5.10).

## Main declarations

- `FuzzyHyperstructure.eval_fuzzySetOfSet_eq`, `FuzzyHyperstructure.eval_crisp_eq_crisp_supp`,
  `FuzzyHyperstructure.supp_eval_hadd_pair_eq_hopSet`: constant-level and crisp evaluation laws.
- `FuzzyHyperstructure.FHyperideal.supp_eval_hadd_pair_eq_sup`,
  `FuzzyHyperstructure.FHyperideal.supp_eval_pair_eq_self_of_subset`,
  `FuzzyHyperstructure.FHyperideal.mem_iff_supp_eval_singleton_eq_self`: join and absorption laws.
- `FuzzyHyperstructure.FHyperideal.map`, `FuzzyHyperstructure.FHyperideal.gc_map_comap`,
  `FuzzyHyperstructure.FHyperideal.coe_map_of_surjective`,
  `FuzzyHyperstructure.FHyperideal.comap_map_of_comap_bot_le`: pushforward and correspondence.
- `FuzzyHyperstructure.FHyperideal.quotientRel`, `FuzzyHyperstructure.FHyperideal.FQuotient`,
  `FuzzyHyperstructure.FHyperideal.instKrasnerFHyperringQuotient`,
  `FuzzyHyperstructure.FHyperideal.instCommKrasnerFHyperringQuotient`,
  `FuzzyHyperstructure.FHyperideal.mkQ`,
  `FuzzyHyperstructure.FHyperideal.isScalarFId_quotient`: quotient Krasner
  $F^{(m,n)}$-hyperrings.
- `FuzzyHyperstructure.FHyperideal.IsNormalFHyperideal`,
  `FuzzyHyperstructure.FHyperideal.isNormalFHyperideal_iff_isSingleValued_quotient`: normal
  $F$-hyperideals and single-valued quotient addition.
-/

public section

namespace FuzzyHyperstructure

open FuzzySet FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet

section EvaluationHelpers

variable {G : Type*}

/-- Every evaluation of a constant-level $n$-ary operation `b ↦ fuzzySetOfSet (op b) t` equals
`fuzzySetOfSet (supp (eval ...)) t`. -/
theorem eval_fuzzySetOfSet_eq {n : ℕ} (op : (Fin n → G) → Set G) (t : unitInterval)
    (ht : 0 < t) (μ : Fin n → LFuzzySet unitInterval G) :
    eval (fun a ↦ fuzzySetOfSet (op a) t) μ =
      fuzzySetOfSet (supp (eval (fun a ↦ fuzzySetOfSet (op a) t) μ)) t := by
  classical
  refine LFuzzySet.ext (funext fun z ↦ ?_)
  rw [fuzzySetOfSet_apply]
  split_ifs with hz
  · rw [mem_supp_eval_iff] at hz
    rcases hz with ⟨a, ha, hza⟩
    rw [supp_fuzzySetOfSet ht] at hza
    rw [eval_def]
    simp_rw [LFuzzySet.iSup_apply]
    refine le_antisymm (iSup_le fun b ↦ iSup_le fun _ ↦ ?_)
      (le_trans ?_ (le_iSup (fun b ↦ ⨆ (_ : ∀ i, b i ∈ supp (μ i)),
        (fuzzySetOfSet (op b) t).memGrade z) a))
    · simp only [fuzzySetOfSet_apply]; split_ifs <;> [exact le_rfl; exact bot_le]
    · exact le_trans (by simp [fuzzySetOfSet_apply, hza])
        (le_iSup (fun (_ : ∀ i, a i ∈ supp (μ i)) ↦
          (fuzzySetOfSet (op a) t).memGrade z) ha)
  · rw [eval_def]
    simp_rw [LFuzzySet.iSup_apply]
    refine le_antisymm (iSup_le fun b ↦ iSup_le fun hb ↦ ?_) bot_le
    by_cases hzb : z ∈ op b
    · exact absurd ((mem_supp_eval_iff _ _ _).mpr
        ⟨b, hb, by rwa [supp_fuzzySetOfSet ht]⟩) hz
    · simp [fuzzySetOfSet_apply, hzb]

/-- Every evaluation of a `crisp`-valued $n$-ary operation yields a `crisp` fuzzy set. -/
theorem eval_crisp_eq_crisp_supp {n : ℕ} (op : (Fin n → G) → Set G)
    (μ : Fin n → LFuzzySet unitInterval G) :
    eval (fun a ↦ crisp (op a)) μ = crisp (supp (eval (fun a ↦ crisp (op a)) μ)) := by
  simp_rw [← fuzzySetOfSet_one]
  exact eval_fuzzySetOfSet_eq op 1 zero_lt_one μ

/-- Support of `eval hadd (pairFuzzyVec (crisp A) (crisp B) (zero m))` equals
`hopSet (badd m) A B`. -/
theorem supp_eval_hadd_pair_eq_hopSet {m : ℕ} {R : Type*} [CanonicalFHypergroup m R]
    (A B : Set R) :
    supp (eval (CanonicalFHypergroup.hadd (m := m))
      (pairFuzzyVec (crisp A) (crisp B) (CanonicalFHypergroup.zero m))) =
      Hyperop.hopSet (CanonicalFHypergroup.badd m) A B := by
  have hm := CanonicalFHypergroup.two_le_add (m := m) R
  ext z
  rw [mem_supp_eval_pairFuzzyVec hm, Hyperop.mem_hopSet_iff]
  simp only [supp_crisp, CanonicalFHypergroup.badd_def]

end EvaluationHelpers

namespace FHyperideal

section JoinAndAbsorption

variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]

/-- Support of `f(I, J, e^{(m-2)})` equals the join `I ⊔ J` of two $F$-hyperideals
(Farshi–Davvaz Lemma 3.12). -/
theorem supp_eval_hadd_pair_eq_sup (I J : FHyperideal m n R) :
    supp (eval (CanonicalFHypergroup.hadd (m := m))
      (pairFuzzyVec (crisp (I : Set R)) (crisp (J : Set R)) (CanonicalFHypergroup.zero m))) =
      ((I ⊔ J : FHyperideal m n R) : Set R) := by
  rw [supp_eval_hadd_pair_eq_hopSet]
  ext z
  rw [Hyperop.mem_hopSet_iff, SetLike.mem_coe, mem_sup_iff]
  simp only [SetLike.mem_coe]

/-- If `A ⊆ I` is nonempty for an $F$-hyperideal `I`, then `supp(f(A, I, e^{(m-2)})) = I`
(Farshi–Davvaz Lemma 3.14 (1)). -/
theorem supp_eval_pair_eq_self_of_subset (I : FHyperideal m n R) {A : Set R}
    (hAne : A.Nonempty) (hAI : A ⊆ (I : Set R)) :
    supp (eval (CanonicalFHypergroup.hadd (m := m))
      (pairFuzzyVec (crisp A) (crisp (I : Set R)) (CanonicalFHypergroup.zero m))) =
      (I : Set R) := by
  rw [supp_eval_hadd_pair_eq_hopSet]
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rcases Hyperop.mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
    exact I.badd_subset (hAI ha) hb hzab
  · rcases hAne with ⟨a, ha⟩
    intro z hz
    have hne : (CanonicalFHypergroup.badd m (CanonicalFHypergroup.inv m a) z).Nonempty := by
      rw [CanonicalFHypergroup.badd_def]
      exact supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _)
    rcases hne with ⟨w, hw⟩
    have hwI : w ∈ I := I.badd_subset (I.inv_mem (hAI ha)) hz hw
    have hzrev := (CanonicalFHypergroup.mem_badd_rev hw).2
    rw [CanonicalFHypergroup.inv_inv] at hzrev
    exact Hyperop.mem_hopSet_iff.mpr ⟨a, ha, w, hwI, hzrev⟩

/-- Membership criterion via coset addition: `a ∈ I` iff `supp (f(a, I, e^{(m-2)})) = I`. -/
theorem mem_iff_supp_eval_singleton_eq_self (I : FHyperideal m n R) (a : R) :
    a ∈ I ↔ supp (eval (CanonicalFHypergroup.hadd (m := m))
      (pairFuzzyVec (crisp {a}) (crisp (I : Set R)) (CanonicalFHypergroup.zero m))) =
      (I : Set R) := by
  constructor
  · intro ha
    exact I.supp_eval_pair_eq_self_of_subset (Set.singleton_nonempty a)
      (Set.singleton_subset_iff.mpr ha)
  · intro heq
    have hmem : a ∈ supp (eval (CanonicalFHypergroup.hadd (m := m))
        (pairFuzzyVec (crisp {a}) (crisp (I : Set R)) (CanonicalFHypergroup.zero m))) := by
      have hm := CanonicalFHypergroup.two_le_add (m := m) R
      rw [mem_supp_eval_pairFuzzyVec hm]
      refine ⟨a, by simp, CanonicalFHypergroup.zero m, by simp [I.zero_mem], ?_⟩
      rw [← CanonicalFHypergroup.badd_def, CanonicalFHypergroup.badd_zero_eq]
      rfl
    rwa [heq] at hmem

end JoinAndAbsorption

section Pushforward

variable {m n : ℕ} {R₁ R₂ : Type*} [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]

/-- Pushforward $F$-hyperideal `map h I = span (h '' I)` along a homomorphism `h : R₁ → R₂`. -/
@[expose] def map (h : FHyperringHom m n R₁ R₂) (I : FHyperideal m n R₁) :
    FHyperideal m n R₂ :=
  span (h '' (I : Set R₁))

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.map`. -/
lemma map_def (h : FHyperringHom m n R₁ R₂) (I : FHyperideal m n R₁) :
    map h I = span (h '' (I : Set R₁)) := rfl

/-- `(map h, comap h)` forms a Galois connection between `FHyperideal` lattices. -/
theorem gc_map_comap (h : FHyperringHom m n R₁ R₂) :
    GaloisConnection (map h) (comap h) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

/-- When `h` is surjective, the carrier of `map h I` is literally `h '' I`. -/
theorem coe_map_of_surjective {h : FHyperringHom m n R₁ R₂}
    (hsurj : Function.Surjective h) (I : FHyperideal m n R₁) :
    (map h I : Set R₂) = h '' (I : Set R₁) := by
  let J : FHyperideal m n R₂ :=
    { carrier := h '' (I : Set R₁)
      zero_mem' := ⟨CanonicalFHypergroup.zero m, I.zero_mem, h.map_zero⟩
      hadd_subset' := fun y hy z hz ↦ by
        have hx : ∀ k : Fin m, ∃ x ∈ I, h x = y k := fun k ↦ hy k
        choose x hxI hxy using hx
        have hvec : y = h ∘ x := funext fun k ↦ (hxy k).symm
        rw [hvec, ← h.map_hadd] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, I.hadd_subset hxI hw, rfl⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨CanonicalFHypergroup.inv m a, I.inv_mem ha, h.map_inv a⟩
      fhop_mem_subset' := fun y i ⟨a, ha, hai⟩ z hz ↦ by
        rw [FSemigroup.mem_supp_fhop_iff] at hz
        subst hz
        choose x hx using fun j ↦ hsurj (y j)
        let x' : Fin n → R₁ := Function.update x i a
        have hcomp : h ∘ x' = y := by
          ext j
          by_cases hj : j = i
          · subst hj; simpa [x'] using hai
          · simp [x', Function.update_of_ne hj, hx j]
        refine ⟨FSemigroup.mulVal x', I.mulVal_mem i ?_, ?_⟩
        · dsimp only [x']; rw [Function.update_self]; exact ha
        · rw [h.map_mulVal, hcomp] }
  exact Set.Subset.antisymm (span_le.mpr (Set.Subset.refl (J : Set R₂))) subset_span

/-- Membership characterization for `FHyperideal.map h I` when `h` is surjective. -/
theorem mem_map_of_surjective {h : FHyperringHom m n R₁ R₂}
    (hsurj : Function.Surjective h) {I : FHyperideal m n R₁} {y : R₂} :
    y ∈ map h I ↔ ∃ x ∈ I, h x = y := by
  rw [← SetLike.mem_coe, coe_map_of_surjective hsurj]; rfl

/-- Correspondence theorem: for surjective `h` with `comap h ⊥ ≤ I`, `comap h (map h I) = I`. -/
theorem comap_map_of_comap_bot_le {h : FHyperringHom m n R₁ R₂}
    (hsurj : Function.Surjective h) {I : FHyperideal m n R₁} (hker : comap h ⊥ ≤ I) :
    comap h (map h I) = I := by
  refine le_antisymm (fun x hx ↦ ?_) ((gc_map_comap h).le_u_l I)
  have hx' : h x ∈ (map h I : Set R₂) := hx
  rw [coe_map_of_surjective hsurj] at hx'
  rcases hx' with ⟨a, ha, hax⟩
  have hmem0 : CanonicalFHypergroup.zero m ∈
      h '' supp (CanonicalFHypergroup.hadd
        (pairVec (m := m) x (CanonicalFHypergroup.inv m a) (CanonicalFHypergroup.zero m))) := by
    rw [h.map_hadd]
    have hvec : h ∘ pairVec (m := m) x (CanonicalFHypergroup.inv m a)
        (CanonicalFHypergroup.zero m) =
        pairVec (m := m) (h a) (CanonicalFHypergroup.inv m (h a))
          (CanonicalFHypergroup.zero m) := by
      ext k
      simp only [Function.comp_apply, pairVec_def]
      split_ifs <;> simp [hax, h.map_inv, h.map_zero]
    rw [hvec]
    exact CanonicalFHypergroup.zero_mem_hadd_inv (h a)
  rcases hmem0 with ⟨k, hk, hkz⟩
  have hkI : k ∈ I := hker (by simpa [mem_comap] using hkz)
  have hxrev := (CanonicalFHypergroup.mem_badd_rev hk).1
  rw [CanonicalFHypergroup.inv_inv] at hxrev
  exact I.badd_subset hkI ha hxrev

end Pushforward

section QuotientConstruction

variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]

/-- Coset congruence `Setoid R` induced by an $F$-hyperideal `I`:
`x ~_I y` iff `(badd m x (inv m y) ∩ I).Nonempty`. -/
@[expose] def quotientRel (I : FHyperideal m n R) : Setoid R where
  r x y := (CanonicalFHypergroup.badd m x (CanonicalFHypergroup.inv m y) ∩ (I : Set R)).Nonempty
  iseqv :=
    { refl x := ⟨CanonicalFHypergroup.zero m,
        CanonicalFHypergroup.zero_mem_hadd_inv x, I.zero_mem⟩
      symm {x y} hxy := by
        rcases hxy with ⟨a, ha, haI⟩
        have h1 := (CanonicalFHypergroup.mem_badd_rev ha).1
        have h2 := (CanonicalFHypergroup.mem_badd_rev h1).2
        have h3 := (CanonicalFHypergroup.mem_badd_rev h2).1
        rw [CanonicalFHypergroup.inv_inv] at h3
        exact ⟨CanonicalFHypergroup.inv m a, h3, I.inv_mem haI⟩
      trans {x y z} hxy hyz := by
        rcases hxy with ⟨a, ha, haI⟩
        rcases hyz with ⟨b, hb, hbI⟩
        have hx : x ∈ CanonicalFHypergroup.badd m a y := by
          have h := (CanonicalFHypergroup.mem_badd_rev ha).1
          rwa [CanonicalFHypergroup.inv_inv] at h
        have hy : y ∈ CanonicalFHypergroup.badd m b z := by
          have h := (CanonicalFHypergroup.mem_badd_rev hb).1
          rwa [CanonicalFHypergroup.inv_inv] at h
        have hmem : x ∈ Hyperop.hopLeft (CanonicalFHypergroup.badd m) a
            (CanonicalFHypergroup.badd m b z) :=
          Hyperop.mem_hopLeft_iff.mpr ⟨y, hy, hx⟩
        rw [← CanonicalFHypergroup.badd_assoc_eval, Hyperop.mem_hopRight_iff] at hmem
        rcases hmem with ⟨c, hc, hxc⟩
        exact ⟨c, (CanonicalFHypergroup.mem_badd_rev hxc).1, I.badd_subset haI hbI hc⟩ }

/-- Characterization of `quotientRel I x y` as `∃ a ∈ I, x ∈ badd m a y`. -/
theorem quotientRel_iff_exists_badd {I : FHyperideal m n R} {x y : R} :
    I.quotientRel x y ↔ ∃ a ∈ I, x ∈ CanonicalFHypergroup.badd m a y := by
  constructor
  · rintro ⟨a, ha, haI⟩
    have hx := (CanonicalFHypergroup.mem_badd_rev ha).1
    rw [CanonicalFHypergroup.inv_inv] at hx
    exact ⟨a, haI, hx⟩
  · rintro ⟨a, haI, hx⟩
    exact ⟨a, (CanonicalFHypergroup.mem_badd_rev hx).1, haI⟩

/-- Quotient carrier `FQuotient I` of `R` by an $F$-hyperideal `I`. -/
abbrev FQuotient (I : FHyperideal m n R) : Type _ := _root_.Quotient I.quotientRel

private lemma hadd_congr_step (I : FHyperideal m n R) (x : Fin m → R) (k : Fin m)
    (b : R) (hkb : I.quotientRel (x k) b) :
    _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd x) ⊆
      _root_.Quotient.mk I.quotientRel ''
        supp (CanonicalFHypergroup.hadd (Function.update x k b)) := by
  rcases (quotientRel_iff_exists_badd.mp hkb) with ⟨a, haI, hxab⟩
  have hm := CanonicalFHypergroup.two_le_add (m := m) R
  let i₀ : Fin m := ⟨0, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ k
  let x' : Fin m → R := x ∘ σ
  have hx'0 : x' i₀ ∈ CanonicalFHypergroup.badd m a b := by simpa [x', σ, i₀] using hxab
  let vec : Fin (2 * m - 1) → R := fun p ↦
    if hp : p.val = 0 then a
    else if hp1 : p.val < m - 1 then CanonicalFHypergroup.zero m
    else if hp2 : p.val = m - 1 then b
    else x' ⟨p.val - (m - 1), by have := p.isLt; omega⟩
  have hinner0 : supp (CanonicalFHypergroup.hadd (innerSlice i₀ vec)) =
      CanonicalFHypergroup.badd m a b := by
    let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨1, hm⟩ im
    have hvec : pairVec (m := m) a b (CanonicalFHypergroup.zero m) ∘ τ =
        innerSlice i₀ vec := by
      ext r
      rw [innerSlice_def]
      by_cases hr0 : r.val = 0
      · have hr1 : r ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp [hr0])
        have hrm : r ≠ im := Fin.ne_of_val_ne (by simp [im]; omega)
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr1 hrm]
        simp [i₀, vec, hr0, pairVec_def]
      · by_cases hrm : r = im
        · subst hrm
          rw [Function.comp_apply, Equiv.swap_apply_right, pairVec_one hm]
          have hm0 : m - 1 ≠ 0 := by omega
          simp [i₀, vec, im, hm0]
        · by_cases hr1 : r = ⟨1, hm⟩
          · subst hr1
            rw [Function.comp_apply, Equiv.swap_apply_left]
            by_cases hm2 : m = 2
            · exact absurd (Fin.ext (by simp [im, hm2])) hrm
            · have h2m : 2 ≤ im.val := by simp [im]; omega
              rw [pairVec_of_two_le h2m]
              have hlt1 : i₀.val + 1 < m - 1 := by simp [i₀]; omega
              change _ = vec ⟨i₀.val + 1, by simp [i₀]; omega⟩
              simp [vec, hlt1]
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr1 hrm]
            have hrlt : r.val < m - 1 := by
              have := r.isLt; have hne : r.val ≠ m - 1 := fun h ↦ hrm (Fin.ext h); omega
            have hr1' : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
            simp [i₀, vec, hr0, hrlt, pairVec_def, hr1']
    rw [← hvec, CanonicalFHypergroup.hadd_comm, CanonicalFHypergroup.badd_def]
  have hinnerm : innerSlice im vec = Function.update x' i₀ b := by
    ext r
    rw [innerSlice_def]
    by_cases hr0 : r.val = 0
    · have hr : r = i₀ := Fin.ext hr0
      subst hr
      have hm0 : im.val ≠ 0 := by dsimp [im]; omega
      simp [vec, im, hm0, i₀]
    · have hrne : r ≠ i₀ := fun h ↦ hr0 (congrArg Fin.val h)
      have hp0 : im.val + r.val ≠ 0 := by dsimp [im]; omega
      have hplt : ¬ (im.val + r.val < m - 1) := by dsimp [im]; omega
      have hpeq : im.val + r.val ≠ m - 1 := by dsimp [im]; omega
      have hsub : im.val + r.val - (m - 1) = r.val := by dsimp [im]; omega
      simp only [vec, hp0, hplt, hpeq, ↓reduceDIte, Function.update_of_ne hrne]
      exact congrArg x' (Fin.ext hsub)
  intro u ⟨z, hz, huz⟩
  subst huz
  have hz' : z ∈ supp (CanonicalFHypergroup.hadd x') := by
    rwa [CanonicalFHypergroup.hadd_comm x σ]
  have hL : z ∈ supp (assocTerm (CanonicalFHypergroup.hadd (m := m)) i₀ vec) := by
    rw [assocTerm_def, mem_supp_eval_iff]
    refine ⟨x', fun r ↦ ?_, hz'⟩
    by_cases hr0 : r = i₀
    · subst hr0
      have hnot : ¬ i₀ < i₀ := lt_irrefl _
      simpa [hnot, hinner0] using hx'0
    · have hnot : ¬ r < i₀ := by change ¬ r.val < 0; omega
      have hr0' : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hp0 : m - 1 + r.val ≠ 0 := by omega
      have hplt : ¬ (m - 1 + r.val < m - 1) := by omega
      have hpeq : m - 1 + r.val ≠ m - 1 := by omega
      have hsub : m - 1 + r.val - (m - 1) = r.val := by omega
      simp only [hnot, hr0, ↓reduceIte, supp_crisp, Set.mem_singleton_iff,
        vec, hp0, hplt, hpeq, ↓reduceDIte]
      exact congrArg x' (Fin.ext hsub.symm)
  rw [CanonicalFHypergroup.hadd_assoc i₀ im vec, assocTerm_def, mem_supp_eval_iff] at hL
  rcases hL with ⟨w, hw, hzw⟩
  have hwm : w im ∈ supp (CanonicalFHypergroup.hadd (Function.update x' i₀ b)) := by
    have := hw im; have hnot : ¬ im < im := lt_irrefl _; simpa [hnot, hinnerm] using this
  have hwvec : w = pairVec (m := m) a (w im) (CanonicalFHypergroup.zero m) ∘
      Equiv.swap ⟨1, hm⟩ im := by
    ext r
    by_cases hr0 : r.val = 0
    · have hr1 : r ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp [hr0])
      have hrm : r ≠ im := Fin.ne_of_val_ne (by simp [im]; omega)
      have hlt : i₀ < im := by change (0 : ℕ) < m - 1; omega
      have hreq : r = i₀ := Fin.ext hr0
      subst hreq
      have hw0 := hw i₀
      simp only [hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec, i₀] at hw0
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr1 hrm]
      simp [pairVec_def, hw0, i₀]
    · by_cases hrm : r = im
      · subst hrm; rw [Function.comp_apply, Equiv.swap_apply_right, pairVec_one hm]
      · by_cases hr1 : r = ⟨1, hm⟩
        · subst hr1
          rw [Function.comp_apply, Equiv.swap_apply_left]
          by_cases hm2 : m = 2
          · exact absurd (Fin.ext (by simp [im, hm2])) hrm
          · have h2m : 2 ≤ im.val := by simp [im]; omega
            have hlt : (⟨1, hm⟩ : Fin m) < im := by change 1 < m - 1; omega
            have hw1 := hw ⟨1, hm⟩
            simp only [hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec] at hw1
            rw [pairVec_of_two_le h2m, hw1]
            simp [show 1 < m - 1 from hlt]
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr1 hrm]
          have hlt : r < im := by
            change r.val < m - 1; have := r.isLt
            have hne : r.val ≠ m - 1 := fun h ↦ hrm (Fin.ext h); omega
          have hwr := hw r
          simp only [hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec, hr0,
            show r.val < m - 1 from hlt, ↓reduceDIte] at hwr
          have hr1' : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
          simp [pairVec_def, hr0, hr1', hwr]
  rw [hwvec, CanonicalFHypergroup.hadd_comm] at hzw
  have hrel : I.quotientRel z (w im) := quotientRel_iff_exists_badd.mpr ⟨a, haI, hzw⟩
  have hwm' : w im ∈ supp (CanonicalFHypergroup.hadd (Function.update x k b)) := by
    have hupd : Function.update x k b ∘ σ = Function.update x' i₀ b := by
      ext r
      by_cases hr : r = i₀
      · subst hr; simp [σ, i₀]
      · have hne : σ r ≠ k := fun h ↦ hr (σ.injective (by simpa [σ] using h))
        simp [x', Function.update_of_ne hr, Function.update_of_ne hne]
    rwa [← hupd, CanonicalFHypergroup.hadd_comm] at hwm
  exact ⟨w im, hwm', _root_.Quotient.sound (I.quotientRel.symm hrel)⟩

private lemma hadd_congr (I : FHyperideal m n R) {x y : Fin m → R}
    (hxy : ∀ k, I.quotientRel (x k) (y k)) :
    _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd x) =
      _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd y) := by
  have hsub : ∀ {u v : Fin m → R}, (∀ k, I.quotientRel (u k) (v k)) →
      _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd u) ⊆
        _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd v) := by
    intro u v huv
    have hind : ∀ (d : ℕ) (w : Fin m → R),
        (∀ k : Fin m, k.val < d → w k = v k) → (∀ k : Fin m, d ≤ k.val → w k = u k) →
        _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd u) ⊆
          _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd w) := by
      intro d
      induction d with
      | zero =>
        intro w _ hge
        have hwu : w = u := funext fun k ↦ hge k (Nat.zero_le _)
        rw [hwu]
      | succ d ih =>
        intro w hlt hge
        by_cases hdm : d < m
        · let k₀ : Fin m := ⟨d, hdm⟩
          let w' : Fin m → R := Function.update w k₀ (u k₀)
          have hlt' : ∀ k : Fin m, k.val < d → w' k = v k := fun k hk ↦ by
            have hne : k ≠ k₀ := Fin.ne_of_val_ne (by simp [k₀]; omega)
            dsimp only [w']; rw [Function.update_of_ne hne]; exact hlt k (by omega)
          have hge' : ∀ k : Fin m, d ≤ k.val → w' k = u k := fun k hk ↦ by
            by_cases heq : k = k₀
            · subst heq; simp [w']
            · have hgt : d + 1 ≤ k.val := Nat.lt_of_le_of_ne hk (fun h ↦ heq (Fin.ext h.symm))
              dsimp only [w']; rw [Function.update_of_ne heq]; exact hge k hgt
          have hw'k : w' k₀ = u k₀ := Function.update_self k₀ (u k₀) w
          have hstep := hadd_congr_step I w' k₀ (v k₀) (hw'k ▸ huv k₀)
          have hwupd : Function.update w' k₀ (v k₀) = w := by
            ext k
            by_cases heq : k = k₀
            · subst heq; simp [hlt k₀ (by simp [k₀])]
            · simp [w', Function.update_of_ne heq]
          rw [hwupd] at hstep
          exact (ih w' hlt' hge').trans hstep
        · exact ih w (fun k hk ↦ hlt k (by omega)) (fun k hk ↦ absurd hk (not_le_of_gt (by omega)))
    exact hind m v (fun _ _ ↦ rfl) (fun k hk ↦ absurd hk (not_le_of_gt k.isLt))
  exact Set.Subset.antisymm (hsub hxy) (hsub fun k ↦ (I.quotientRel.symm (hxy k)))

private lemma mulVal_congr (I : FHyperideal m n R) {x y : Fin n → R}
    (hxy : ∀ k, I.quotientRel (x k) (y k)) :
    I.quotientRel (FSemigroup.mulVal x) (FSemigroup.mulVal y) := by
  have hind : ∀ (d : ℕ) (w : Fin n → R),
      (∀ k : Fin n, k.val < d → w k = y k) → (∀ k : Fin n, d ≤ k.val → w k = x k) →
      I.quotientRel (FSemigroup.mulVal x) (FSemigroup.mulVal w) := by
    intro d
    induction d with
    | zero =>
      intro w _ hge
      have hwu : w = x := funext fun k ↦ hge k (Nat.zero_le _)
      rw [hwu]
    | succ d ih =>
      intro w hlt hge
      by_cases hdn : d < n
      · let k₀ : Fin n := ⟨d, hdn⟩
        let w' : Fin n → R := Function.update w k₀ (x k₀)
        have hlt' : ∀ k : Fin n, k.val < d → w' k = y k := fun k hk ↦ by
          have hne : k ≠ k₀ := Fin.ne_of_val_ne (by simp [k₀]; omega)
          dsimp only [w']; rw [Function.update_of_ne hne]; exact hlt k (by omega)
        have hge' : ∀ k : Fin n, d ≤ k.val → w' k = x k := fun k hk ↦ by
          by_cases heq : k = k₀
          · subst heq; simp [w']
          · have hgt : d + 1 ≤ k.val := Nat.lt_of_le_of_ne hk (fun h ↦ heq (Fin.ext h.symm))
            dsimp only [w']; rw [Function.update_of_ne heq]; exact hge k hgt
        rcases hxy k₀ with ⟨a, ha, haI⟩
        have hstep : I.quotientRel (FSemigroup.mulVal w')
            (FSemigroup.mulVal (Function.update w' k₀ (y k₀))) := by
          have hmem : FSemigroup.mulVal (Function.update w' k₀ a) ∈
              supp (eval (FSemihypergroup.fhop (n := n))
                (Function.update (fun j ↦ crisp {w' j}) k₀
                  (CanonicalFHypergroup.hadd (pairVec (m := m) (x k₀)
                    (CanonicalFHypergroup.inv m (y k₀)) (CanonicalFHypergroup.zero m))))) := by
            rw [mem_supp_eval_iff]
            refine ⟨Function.update w' k₀ a, fun j ↦ ?_, FSemigroup.mulVal_mem_supp _⟩
            by_cases hj : j = k₀
            · subst hj
              rw [Function.update_self, Function.update_self, ← CanonicalFHypergroup.badd_def]
              exact ha
            · simp [Function.update_of_ne hj]
          rw [KrasnerFHyperring.supp_hmul_hadd_singleton] at hmem
          have hm := CanonicalFHypergroup.two_le_add (m := m) R
          have hvec : (fun r : Fin m ↦ FSemigroup.mulVal (Function.update w' k₀
              (pairVec (m := m) (x k₀) (CanonicalFHypergroup.inv m (y k₀))
                (CanonicalFHypergroup.zero m) r))) =
              pairVec (m := m) (FSemigroup.mulVal w')
                (CanonicalFHypergroup.inv m (FSemigroup.mulVal (Function.update w' k₀ (y k₀))))
                (CanonicalFHypergroup.zero m) := by
            ext r
            by_cases hr0 : r.val = 0
            · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0
              have hw'k : Function.update w' k₀ (x k₀) = w' := by
                ext j; by_cases hj : j = k₀ <;> simp [w', hj]
              simp [hr, pairVec_def, hw'k]
            · by_cases hr1 : r.val = 1
              · have hr : r = ⟨1, hm⟩ := Fin.ext hr1
                simp [hr, KrasnerFHyperring.mulVal_update_inv]
              · have hge2 : 2 ≤ r.val := by omega
                rw [pairVec_of_two_le hge2, KrasnerFHyperring.mulVal_update_zero,
                  pairVec_of_two_le hge2]
          rw [hvec, ← CanonicalFHypergroup.badd_def] at hmem
          refine ⟨FSemigroup.mulVal (Function.update w' k₀ a), hmem, I.mulVal_mem k₀ ?_⟩
          rw [Function.update_self]; exact haI
        have hwupd : Function.update w' k₀ (y k₀) = w := by
          ext k
          by_cases heq : k = k₀
          · subst heq; simp [hlt k₀ (by simp [k₀])]
          · simp [w', Function.update_of_ne heq]
        rw [hwupd] at hstep
        exact I.quotientRel.trans (ih w' hlt' hge') hstep
      · exact ih w (fun k hk ↦ hlt k (by omega)) (fun k hk ↦ absurd hk (not_le_of_gt (by omega)))
  exact hind n y (fun _ _ ↦ rfl) (fun k hk ↦ absurd hk (not_le_of_gt k.isLt))

theorem quotientRel_inv {I : FHyperideal m n R} {x y : R} (hxy : I.quotientRel x y) :
    I.quotientRel (CanonicalFHypergroup.inv m x) (CanonicalFHypergroup.inv m y) := by
  rcases hxy with ⟨a, ha, haI⟩
  have h1 := (CanonicalFHypergroup.mem_badd_rev ha).1
  have h2 := (CanonicalFHypergroup.mem_badd_rev h1).2
  have h3 := (CanonicalFHypergroup.mem_badd_rev h2).1
  rw [CanonicalFHypergroup.badd_comm_set] at h3
  exact ⟨CanonicalFHypergroup.inv m a, h3, I.inv_mem haI⟩

private lemma mk_supp_hadd_out (I : FHyperideal m n R) (x : Fin m → R) :
    _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
      (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel (x k)))) =
      _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd x) :=
  hadd_congr I fun k ↦
    _root_.Quotient.eq.mp (Quotient.out_eq (_root_.Quotient.mk I.quotientRel (x k)))

private lemma mk_mulVal_out (I : FHyperideal m n R) (x : Fin n → R) :
    _root_.Quotient.mk I.quotientRel (FSemigroup.mulVal
      (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel (x k)))) =
      _root_.Quotient.mk I.quotientRel (FSemigroup.mulVal x) :=
  _root_.Quotient.sound
    (mulVal_congr I fun k ↦ _root_.Quotient.eq.mp
      (Quotient.out_eq (_root_.Quotient.mk I.quotientRel (x k))))

/-- Canonical `KrasnerFHyperring m n` structure on the quotient `FQuotient I` (`R / I`). -/
@[instance_reducible] noncomputable instance instKrasnerFHyperringQuotient
    (I : FHyperideal m n R) : KrasnerFHyperring m n (FQuotient I) where
  hadd q := crisp (_root_.Quotient.mk I.quotientRel ''
    supp (CanonicalFHypergroup.hadd (fun k ↦ Quotient.out (q k))))
  hadd_ne_bot q := by
    rw [crisp_ne_bot_iff]
    exact (supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _)).image _
  two_le_add := CanonicalFHypergroup.two_le_add (m := m) R
  hadd_assoc i j q := by
    rw [assocTerm_def, assocTerm_def]
    conv_lhs => rw [eval_crisp_eq_crisp_supp]
    conv_rhs => rw [eval_crisp_eq_crisp_supp]
    congr 1
    let r : Fin (2 * m - 1) → R := fun p ↦ Quotient.out (q p)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ r :=
      funext fun p ↦ (Quotient.out_eq (q p)).symm
    have hterm : ∀ s : Fin m,
        supp (eval (fun x : Fin m → FQuotient I ↦ crisp
          (_root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
            (fun k ↦ Quotient.out (x k)))))
          (fun k : Fin m ↦ if k < s then
              crisp {q ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩}
            else if k = s then
              crisp (_root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
                (fun p ↦ Quotient.out (innerSlice s q p))))
            else crisp {q ⟨m - 1 + k.val, by have := k.isLt; omega⟩})) =
        _root_.Quotient.mk I.quotientRel ''
          supp (assocTerm (CanonicalFHypergroup.hadd (m := m)) s r) := by
      intro s
      ext u
      rw [assocTerm_def, mem_supp_eval_iff, Set.mem_image]
      simp only [supp_crisp]
      constructor
      · rintro ⟨b, hb, w, hw, hwu⟩
        have hb' : ∀ k : Fin m,
            b k ∈ _root_.Quotient.mk I.quotientRel ''
              supp (if k < s then crisp {r ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩}
                else if k = s then CanonicalFHypergroup.hadd (innerSlice s r)
                else crisp {r ⟨m - 1 + k.val, by have := k.isLt; omega⟩}) := by
          intro k
          have hbk := hb k
          by_cases hk1 : k < s
          · simp only [hk1, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
            simp only [hk1, ↓reduceIte, supp_crisp, Set.mem_image, Set.mem_singleton_iff]
            exact ⟨r ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩, rfl, by
              simpa [hq] using hbk.symm⟩
          · by_cases hk2 : k = s
            · subst hk2
              have hlt : ¬ k < k := lt_irrefl _
              simp only [hlt, ↓reduceIte] at hbk ⊢
              have hin : innerSlice k q = _root_.Quotient.mk I.quotientRel ∘ innerSlice k r :=
                funext fun p ↦ by simp [innerSlice_def, hq]
              rw [hin] at hbk
              simp only [Function.comp_apply, supp_crisp] at hbk
              simpa [mk_supp_hadd_out] using hbk
            · simp only [hk1, hk2, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
              simp only [hk1, hk2, ↓reduceIte, supp_crisp, Set.mem_image, Set.mem_singleton_iff]
              exact ⟨r ⟨m - 1 + k.val, by have := k.isLt; omega⟩, rfl, by
                simpa [hq] using hbk.symm⟩
        choose y hy hby using hb'
        have hw' : w ∈ supp (CanonicalFHypergroup.hadd (fun k ↦ Quotient.out (b k))) := hw
        have hmk : _root_.Quotient.mk I.quotientRel w ∈
            _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd y) := by
          rw [← hadd_congr I (fun k ↦ _root_.Quotient.eq.mp
            ((Quotient.out_eq (b k)).trans (hby k).symm))]
          exact ⟨w, hw', rfl⟩
        rcases hmk with ⟨z, hz, hzw⟩
        refine ⟨z, (mem_supp_eval_iff _ _ _).mpr ⟨y, hy, hz⟩, hzw.trans hwu⟩
      · rintro ⟨z, hz, rfl⟩
        rw [mem_supp_eval_iff] at hz
        rcases hz with ⟨y, hy, hz⟩
        refine ⟨_root_.Quotient.mk I.quotientRel ∘ y, fun k ↦ ?_, ?_⟩
        · have hyk := hy k
          by_cases hk1 : k < s
          · simp only [hk1, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hyk ⊢
            simp [hyk, hq]
          · by_cases hk2 : k = s
            · subst hk2
              have hlt : ¬ k < k := lt_irrefl _
              simp only [hlt, ↓reduceIte] at hyk ⊢
              have hin : innerSlice k q = _root_.Quotient.mk I.quotientRel ∘ innerSlice k r :=
                funext fun p ↦ by simp [innerSlice_def, hq]
              rw [hin]
              simp only [Function.comp_apply, supp_crisp]
              rw [mk_supp_hadd_out]
              exact ⟨y k, hyk, rfl⟩
            · simp only [hk1, hk2, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hyk ⊢
              simp [hyk, hq]
        · simp only [Function.comp_apply]
          rw [mk_supp_hadd_out]
          exact ⟨z, hz, rfl⟩
    rw [hterm i, hterm j, CanonicalFHypergroup.hadd_assoc i j r]
  hadd_comm q σ := by
    refine congrArg crisp ?_
    let r : Fin m → R := fun k ↦ Quotient.out (q k)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ r :=
      funext fun k ↦ (Quotient.out_eq (q k)).symm
    rw [hq]
    change _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
        (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel ((r ∘ σ) k)))) =
      _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
        (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel (r k))))
    rw [mk_supp_hadd_out I (r ∘ σ), mk_supp_hadd_out I r, CanonicalFHypergroup.hadd_comm]
  zero := _root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.zero m)
  inv := _root_.Quotient.map (CanonicalFHypergroup.inv m) fun _ _ hxy ↦ quotientRel_inv hxy
  supp_hadd_zero := _root_.Quotient.ind fun a ↦ by
    rw [supp_crisp]
    have hm := CanonicalFHypergroup.two_le_add (m := m) R
    let i₀ : Fin m := ⟨0, by omega⟩
    have hvec : singleVec (m := m) i₀ (_root_.Quotient.mk I.quotientRel a)
        (_root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.zero m)) =
        _root_.Quotient.mk I.quotientRel ∘
          singleVec (m := m) i₀ a (CanonicalFHypergroup.zero m) := by
      ext k; by_cases hk : k = i₀ <;> simp [singleVec_def, hk]
    rw [hvec]
    simp only [Function.comp_apply]
    rw [mk_supp_hadd_out, CanonicalFHypergroup.supp_hadd_zero, Set.image_singleton]
  zero_mem_hadd_inv := _root_.Quotient.ind fun a ↦ by
    rw [supp_crisp]
    have hm := CanonicalFHypergroup.two_le_add (m := m) R
    have hvec : pairVec (m := m) (_root_.Quotient.mk I.quotientRel a)
        (_root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.inv m a))
        (_root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.zero m)) =
        _root_.Quotient.mk I.quotientRel ∘
          pairVec (m := m) a (CanonicalFHypergroup.inv m a) (CanonicalFHypergroup.zero m) := by
      ext k; simp [pairVec_def]; split_ifs <;> rfl
    change _ ∈ _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
      (fun k ↦ Quotient.out (pairVec (m := m) (_root_.Quotient.mk I.quotientRel a)
        (_root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.inv m a))
        (_root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.zero m)) k)))
    rw [hvec]
    simp only [Function.comp_apply]
    rw [mk_supp_hadd_out]
    exact ⟨CanonicalFHypergroup.zero m, CanonicalFHypergroup.zero_mem_hadd_inv a, rfl⟩
  hadd_rev q y i hy := by
    rw [supp_crisp] at hy
    let r : Fin m → R := fun k ↦ Quotient.out (q k)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ r :=
      funext fun k ↦ (Quotient.out_eq (q k)).symm
    rw [hq] at hy
    simp only [Function.comp_apply] at hy
    rw [mk_supp_hadd_out] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hrev := CanonicalFHypergroup.hadd_rev r z i hz
    rw [supp_crisp]
    have hvec : Function.update (fun j ↦ _root_.Quotient.map (CanonicalFHypergroup.inv m)
        (fun _ _ hxy ↦ quotientRel_inv hxy) (q j)) i
        (_root_.Quotient.mk I.quotientRel z) =
        _root_.Quotient.mk I.quotientRel ∘
          Function.update (fun j ↦ CanonicalFHypergroup.inv m (r j)) i z := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hq]
    rw [hvec]
    simp only [Function.comp_apply]
    rw [mk_supp_hadd_out]
    exact ⟨r i, hrev, Quotient.out_eq (q i)⟩
  fhop q := crisp {(_root_.Quotient.mk I.quotientRel
    (FSemigroup.mulVal (fun k ↦ Quotient.out (q k))))}
  fhop_ne_bot q := by rw [crisp_ne_bot_iff]; exact Set.singleton_nonempty _
  one_le := FSemihypergroup.one_le (n := n) (G := R)
  fhop_assoc i j q := by
    rw [assocTerm_def, assocTerm_def]
    conv_lhs => rw [eval_crisp_eq_crisp_supp]
    conv_rhs => rw [eval_crisp_eq_crisp_supp]
    congr 1
    let r : Fin (2 * n - 1) → R := fun p ↦ Quotient.out (q p)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ r :=
      funext fun p ↦ (Quotient.out_eq (q p)).symm
    have hterm : ∀ s : Fin n,
        supp (eval (fun x : Fin n → FQuotient I ↦ crisp
          {(_root_.Quotient.mk I.quotientRel
            (FSemigroup.mulVal (fun k ↦ Quotient.out (x k))))})
          (fun k : Fin n ↦ if k < s then
              crisp {q ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩}
            else if k = s then
              crisp {(_root_.Quotient.mk I.quotientRel
                (FSemigroup.mulVal (fun p ↦ Quotient.out (innerSlice s q p))))}
            else crisp {q ⟨n - 1 + k.val, by have := k.isLt; omega⟩})) =
        {_root_.Quotient.mk I.quotientRel (FSemigroup.mulVal (fun k : Fin n ↦
          if k < s then r ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩
          else if k = s then FSemigroup.mulVal (innerSlice s r)
          else r ⟨n - 1 + k.val, by have := k.isLt; omega⟩))} := by
      intro s
      ext u
      rw [mem_supp_eval_iff, Set.mem_singleton_iff]
      simp only [supp_crisp]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hb' : b = _root_.Quotient.mk I.quotientRel ∘ (fun k : Fin n ↦
            if k < s then r ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩
            else if k = s then FSemigroup.mulVal (innerSlice s r)
            else r ⟨n - 1 + k.val, by have := k.isLt; omega⟩) := by
          ext k
          dsimp only [Function.comp_apply]
          have hbk := hb k
          by_cases hk1 : k < s
          · simp only [hk1, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
            simp [hk1, hbk, hq]
          · by_cases hk2 : k = s
            · subst hk2
              have hlt : ¬ k < k := lt_irrefl _
              simp only [hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
              simp only [hlt, ↓reduceIte]
              have hin : innerSlice k q = _root_.Quotient.mk I.quotientRel ∘ innerSlice k r :=
                funext fun p ↦ by simp [innerSlice_def, hq]
              rw [hin] at hbk
              simp only [Function.comp_apply] at hbk
              rw [mk_mulVal_out] at hbk
              exact hbk
            · simp only [hk1, hk2, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
              simp [hk1, hk2, hbk, hq]
        rw [hb']
        simp only [Function.comp_apply]
        rw [mk_mulVal_out]
      · intro hu
        subst hu
        refine ⟨_root_.Quotient.mk I.quotientRel ∘ (fun k : Fin n ↦
            if k < s then r ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩
            else if k = s then FSemigroup.mulVal (innerSlice s r)
            else r ⟨n - 1 + k.val, by have := k.isLt; omega⟩), fun k ↦ ?_, ?_⟩
        · by_cases hk1 : k < s
          · simp [hk1, hq]
          · by_cases hk2 : k = s
            · subst hk2
              have hlt : ¬ k < k := lt_irrefl _
              simp only [Function.comp_apply, hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff]
              have hin : innerSlice k q = _root_.Quotient.mk I.quotientRel ∘ innerSlice k r :=
                funext fun p ↦ by simp [innerSlice_def, hq]
              rw [hin]
              simp only [Function.comp_apply]
              rw [mk_mulVal_out]
            · simp [hk1, hk2, hq]
        · simp only [Function.comp_apply]
          rw [mk_mulVal_out]
          rfl
    rw [hterm i, hterm j, FSemigroup.mulVal_assoc i j r]
  fhop_singleValued q := by rw [supp_crisp]; exact Set.subsingleton_singleton
  two_le_mul := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  hmul_hadd i q a := by
    conv_lhs => rw [eval_crisp_eq_crisp_supp]
    conv_rhs => rw [eval_crisp_eq_crisp_supp]
    congr 1
    let x : Fin n → R := fun j ↦ Quotient.out (q j)
    let b : Fin m → R := fun k ↦ Quotient.out (a k)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ x :=
      funext fun j ↦ (Quotient.out_eq (q j)).symm
    have ha : a = _root_.Quotient.mk I.quotientRel ∘ b :=
      funext fun k ↦ (Quotient.out_eq (a k)).symm
    ext u
    simp only [mem_supp_eval_iff, supp_crisp, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwi := hw i
      rw [Function.update_self, ha] at hwi
      simp only [Function.comp_apply, supp_crisp] at hwi
      rw [mk_supp_hadd_out] at hwi
      rcases hwi with ⟨c, hc, hcw⟩
      have hrep : w = _root_.Quotient.mk I.quotientRel ∘ Function.update x i c := by
        ext j
        by_cases hj : j = i
        · subst hj; simpa using hcw.symm
        · have hwj := hw j
          rw [Function.update_of_ne hj, supp_crisp, Set.mem_singleton_iff] at hwj
          simp only [Function.comp_apply]
          rw [Function.update_of_ne hj, hwj, hq]; rfl
      rw [hrep]
      simp only [Function.comp_apply]
      rw [mk_mulVal_out]
      have hmem : FSemigroup.mulVal (Function.update x i c) ∈
          supp (CanonicalFHypergroup.hadd
            (fun k ↦ FSemigroup.mulVal (Function.update x i (b k)))) := by
        rw [← KrasnerFHyperring.supp_hmul_hadd_singleton, mem_supp_eval_iff]
        refine ⟨Function.update x i c, fun j ↦ ?_, FSemigroup.mulVal_mem_supp _⟩
        by_cases hj : j = i
        · subst hj; simpa using hc
        · simp [Function.update_of_ne hj]
      refine ⟨fun k ↦ _root_.Quotient.mk I.quotientRel
          (FSemigroup.mulVal (Function.update x i (b k))), fun k ↦ ?_, ?_⟩
      · have hupd : Function.update q i (a k) =
            _root_.Quotient.mk I.quotientRel ∘ Function.update x i (b k) := by
          ext j; by_cases hj : j = i <;> simp [hj, hq, ha]
        rw [hupd]
        simp only [Function.comp_apply]
        rw [mk_mulVal_out]
      · rw [mk_supp_hadd_out]
        exact ⟨_, hmem, rfl⟩
    · rintro ⟨w, hw, hu⟩
      have hw_eq : w = fun k : Fin m ↦
          _root_.Quotient.mk I.quotientRel (FSemigroup.mulVal (Function.update x i (b k))) := by
        ext k
        have hwk := hw k
        have hupd : Function.update q i (a k) =
            _root_.Quotient.mk I.quotientRel ∘ Function.update x i (b k) := by
          ext j; by_cases hj : j = i <;> simp [hj, hq, ha]
        rw [hupd] at hwk
        simp only [Function.comp_apply] at hwk
        rw [mk_mulVal_out] at hwk
        exact hwk
      rw [hw_eq] at hu
      rw [mk_supp_hadd_out] at hu
      rcases hu with ⟨z, hz, rfl⟩
      rw [← KrasnerFHyperring.supp_hmul_hadd_singleton, mem_supp_eval_iff] at hz
      rcases hz with ⟨c, hc, hzc⟩
      rw [FSemigroup.mem_supp_fhop_iff] at hzc
      have hcx : c = Function.update x i (c i) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · have hcj := hc j
          rw [Function.update_of_ne hj, supp_crisp, Set.mem_singleton_iff] at hcj
          rw [Function.update_of_ne hj, hcj]
      rw [hzc, hcx]
      refine ⟨_root_.Quotient.mk I.quotientRel ∘ Function.update x i (c i), fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i
        · subst j
          have hci := hc i
          rw [Function.update_self] at hci
          rw [Function.update_self, ha]
          simp only [Function.comp_apply, supp_crisp]
          rw [mk_supp_hadd_out]
          exact ⟨c i, hci, by rw [Function.update_self]⟩
        · simp [Function.update_of_ne hj, hq]
      · simp only [Function.comp_apply]
        rw [mk_mulVal_out]
  zero_hmul q i hi := by
    rw [supp_crisp, Set.singleton_eq_singleton_iff]
    let x : Fin n → R := fun k ↦ Quotient.out (q k)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ x :=
      funext fun k ↦ (Quotient.out_eq (q k)).symm
    have hi' : I.quotientRel (x i) (CanonicalFHypergroup.zero m) := by
      have hmk : _root_.Quotient.mk I.quotientRel (x i) =
          _root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.zero m) := by
        calc _root_.Quotient.mk I.quotientRel (x i) = q i := Quotient.out_eq (q i)
          _ = _ := hi
      exact _root_.Quotient.eq.mp hmk
    have hxi : x i ∈ I := by
      rcases quotientRel_iff_exists_badd.mp hi' with ⟨a, haI, hxa⟩
      rw [CanonicalFHypergroup.badd_zero_eq, Set.mem_singleton_iff] at hxa
      exact hxa ▸ haI
    rw [hq]
    simp only [Function.comp_apply]
    rw [mk_mulVal_out]
    change _root_.Quotient.mk I.quotientRel (FSemigroup.mulVal x) =
      _root_.Quotient.mk I.quotientRel (CanonicalFHypergroup.zero m)
    exact _root_.Quotient.sound (quotientRel_iff_exists_badd.mpr
      ⟨FSemigroup.mulVal x, I.mulVal_mem i hxi, by
        rw [CanonicalFHypergroup.badd_zero_eq]; rfl⟩)

end QuotientConstruction

section CommQuotient

/-- Canonical `CommKrasnerFHyperring m n` structure on `FQuotient I` when `R` is commutative. -/
@[instance_reducible] noncomputable instance instCommKrasnerFHyperringQuotient
    {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R] (I : FHyperideal m n R) :
    CommKrasnerFHyperring m n (FQuotient I) where
  __ := instKrasnerFHyperringQuotient I
  hmul_comm q σ := by
    refine congrArg crisp (congrArg (fun z : FQuotient I ↦ ({z} : Set (FQuotient I))) ?_)
    let r : Fin n → R := fun k ↦ Quotient.out (q k)
    have hq : q = _root_.Quotient.mk I.quotientRel ∘ r :=
      funext fun k ↦ (Quotient.out_eq (q k)).symm
    rw [hq]
    change _root_.Quotient.mk I.quotientRel (FSemigroup.mulVal
        (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel ((r ∘ σ) k)))) =
      _root_.Quotient.mk I.quotientRel (FSemigroup.mulVal
        (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel (r k))))
    rw [mk_mulVal_out I (r ∘ σ), mk_mulVal_out I r, CommKrasnerFHyperring.mulVal_perm]

end CommQuotient

section QuotientHomAndNormality

variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]

/-- Canonical quotient epimorphism `mkQ I : FHyperringHom m n R (FQuotient I)`. -/
@[expose] noncomputable def mkQ (I : FHyperideal m n R) : FHyperringHom m n R (FQuotient I) where
  toFun := _root_.Quotient.mk I.quotientRel
  map_zero' := rfl
  map_hadd' x := by
    change _root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd x) =
      supp (crisp (_root_.Quotient.mk I.quotientRel '' supp (CanonicalFHypergroup.hadd
        (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel (x k))))))
    rw [supp_crisp, mk_supp_hadd_out]
  map_fhop' x := by
    change _root_.Quotient.mk I.quotientRel '' supp (FSemihypergroup.fhop x) =
      supp (crisp {(_root_.Quotient.mk I.quotientRel (FSemigroup.mulVal
        (fun k ↦ Quotient.out (_root_.Quotient.mk I.quotientRel (x k)))))})
    rw [supp_crisp, FSemigroup.supp_fhop_eq_singleton, Set.image_singleton, mk_mulVal_out]

theorem mkQ_apply (I : FHyperideal m n R) (x : R) :
    mkQ I x = _root_.Quotient.mk I.quotientRel x := rfl

@[simp] theorem mkQ_surjective (I : FHyperideal m n R) : Function.Surjective (mkQ I) :=
  _root_.Quotient.mk_surjective

theorem mkQ_mulVal (I : FHyperideal m n R) (x : Fin n → R) :
    FSemigroup.mulVal (mkQ I ∘ x) = mkQ I (FSemigroup.mulVal x) :=
  ((mkQ I).map_mulVal x).symm

/-- Equality of quotient classes in `FQuotient I` characterizes `I.quotientRel`. -/
theorem mkQ_eq_iff {I : FHyperideal m n R} {x y : R} :
    mkQ I x = mkQ I y ↔ I.quotientRel x y :=
  _root_.Quotient.eq

@[simp, grind =] theorem mkQ_eq_zero_iff {I : FHyperideal m n R} {x : R} :
    mkQ I x = CanonicalFHypergroup.zero m ↔ x ∈ I := by
  rw [← (mkQ I).map_zero, mkQ_eq_iff, quotientRel_iff_exists_badd]
  constructor
  · rintro ⟨a, haI, hxa⟩
    rw [CanonicalFHypergroup.badd_zero_eq, Set.mem_singleton_iff] at hxa
    exact hxa ▸ haI
  · intro hxI
    exact ⟨x, hxI, by rw [CanonicalFHypergroup.badd_zero_eq]; rfl⟩

/-- `comap (mkQ I) ⊥ = I`. -/
@[simp] theorem comap_mkQ_bot (I : FHyperideal m n R) : comap (mkQ I) ⊥ = I :=
  SetLike.ext fun _ ↦ by simp only [mem_comap, mem_bot, mkQ_eq_zero_iff]

/-- `FQuotient I` is nontrivial if and only if `I ≠ ⊤`. -/
theorem nontrivial_quotient_iff (I : FHyperideal m n R) :
    Nontrivial (FQuotient I) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨q₁, q₂, hne⟩ htop
    obtain ⟨x₁, rfl⟩ := mkQ_surjective I q₁
    obtain ⟨x₂, rfl⟩ := mkQ_surjective I q₂
    apply hne
    have h1 : x₁ ∈ I := htop ▸ mem_top x₁
    have h2 : x₂ ∈ I := htop ▸ mem_top x₂
    rw [← mkQ_eq_zero_iff] at h1 h2
    exact h1.trans h2.symm
  · intro hne
    have hex : ∃ x : R, x ∉ I := by
      by_contra h
      push Not at h
      exact hne (SetLike.ext fun y ↦ ⟨fun _ ↦ mem_top y, fun _ ↦ h y⟩)
    rcases hex with ⟨x, hx⟩
    refine ⟨mkQ I x, CanonicalFHypergroup.zero m, fun heq ↦ hx (mkQ_eq_zero_iff.mp heq)⟩

/-- Scalar $F$-identity passes to the quotient `FQuotient I`. -/
theorem isScalarFId_quotient {I : FHyperideal m n R} {e' : R}
    (he' : IsScalarFId m n R e') : IsScalarFId m n (FQuotient I) (mkQ I e') := by
  intro q
  obtain ⟨a, rfl⟩ := mkQ_surjective I q
  have h2n := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hvec : singleVec (m := n) i₀ (mkQ I a) (mkQ I e') =
      mkQ I ∘ singleVec (m := n) i₀ a e' := by
    ext k; by_cases hk : k = i₀ <;> simp [singleVec_def, hk]
  rw [hvec, ← (mkQ I).map_fhop, he' a, Set.image_singleton]

/-- An $F$-hyperideal `I` is normal if `badd m a (inv m a) ⊆ I` for every `a : R`. -/
@[expose] def IsNormalFHyperideal (I : FHyperideal m n R) : Prop :=
  ∀ a : R, CanonicalFHypergroup.badd m a (CanonicalFHypergroup.inv m a) ⊆ (I : Set R)

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.IsNormalFHyperideal`. -/
lemma isNormalFHyperideal_def (I : FHyperideal m n R) :
    I.IsNormalFHyperideal =
      (∀ a : R, CanonicalFHypergroup.badd m a (CanonicalFHypergroup.inv m a) ⊆ (I : Set R)) :=
  rfl

private lemma badd_subsingleton_quotient {I : FHyperideal m n R} (hI : I.IsNormalFHyperideal)
    (u v : R) {a b : R}
    (ha : a ∈ CanonicalFHypergroup.badd m u v) (hb : b ∈ CanonicalFHypergroup.badd m u v) :
    I.quotientRel a b := by
  have hinv_b : CanonicalFHypergroup.inv m b ∈
      CanonicalFHypergroup.badd m (CanonicalFHypergroup.inv m u)
        (CanonicalFHypergroup.inv m v) := by
    have h1 := (CanonicalFHypergroup.mem_badd_rev hb).1
    have h2 := (CanonicalFHypergroup.mem_badd_rev h1).2
    have h3 := (CanonicalFHypergroup.mem_badd_rev h2).1
    rwa [CanonicalFHypergroup.badd_comm_set] at h3
  have hne : (CanonicalFHypergroup.badd m a (CanonicalFHypergroup.inv m b)).Nonempty := by
    rw [CanonicalFHypergroup.badd_def]
    exact supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _)
  rcases hne with ⟨c, hc⟩
  let inst := CanonicalFHypergroup.toAddCanonicalHypergroup m R
  have hcset : c ∈ @haddSet R inst.toHyperAdd
      (@HyperAdd.hadd R inst.toHyperAdd u v)
      (@HyperAdd.hadd R inst.toHyperAdd (-u) (-v)) :=
    (@mem_haddSet_iff R inst.toHyperAdd _ _ c).mpr
      ⟨a, ha, CanonicalFHypergroup.inv m b, hinv_b, hc⟩
  rw [← @haddSet_singleton_singleton R inst.toHyperAdd u v,
    ← @haddSet_singleton_singleton R inst.toHyperAdd (-u) (-v),
    @AddCanonicalHypergroup.haddSet_haddSet_comm R inst,
    @haddSet_singleton_singleton R inst.toHyperAdd,
    @haddSet_singleton_singleton R inst.toHyperAdd] at hcset
  rcases (@mem_haddSet_iff R inst.toHyperAdd _ _ c).mp hcset with ⟨x, hx, y, hy, hxy⟩
  exact ⟨c, hc, I.badd_subset (hI u hx) (hI v hy) hxy⟩

private def cyclePerm (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun r := if hr : r.val + 1 < n then ⟨r.val + 1, hr⟩ else ⟨0, by omega⟩
  invFun r := if hr : r.val = 0 then ⟨n - 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  left_inv r := by
    ext; dsimp
    by_cases h1 : r.val + 1 < n
    · simp [h1]
    · simp [h1]; omega
  right_inv r := by
    ext; dsimp
    by_cases h1 : r.val = 0
    · have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [h1, hnot]
    · have hlt : r.val - 1 + 1 < n := by have := r.isLt; omega
      simp [h1, hlt]; omega

private lemma cyclePerm_apply_lt {n : ℕ} (hn : 2 ≤ n) {r : Fin n} (hr : r.val < n - 1) :
    (cyclePerm n hn r).val = r.val + 1 := by
  have hlt : r.val + 1 < n := by omega
  simp [cyclePerm, hlt]

private lemma cyclePerm_apply_last {n : ℕ} (hn : 2 ≤ n) {r : Fin n} (hr : r.val = n - 1) :
    cyclePerm n hn r = ⟨0, by omega⟩ := by
  have hnot : ¬ (r.val + 1 < n) := by omega
  simp [cyclePerm, hnot]

private lemma supp_hadd_update_eq_iUnion_badd_pub (a : Fin m → R) (k : Fin m) :
    supp (CanonicalFHypergroup.hadd a) =
      ⋃ w ∈ supp (CanonicalFHypergroup.hadd (Function.update a k (CanonicalFHypergroup.zero m))),
        CanonicalFHypergroup.badd m w (a k) := by
  have hm := CanonicalFHypergroup.two_le_add (m := m) R
  let i₀ : Fin m := ⟨0, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ k
  let a' : Fin m → R := a ∘ σ
  let τ : Equiv.Perm (Fin m) := cyclePerm m hm
  let vec : Fin (2 * m - 1) → R := fun p ↦
    if hp : p.val < m - 1 then a' ⟨p.val + 1, by omega⟩
    else if hp2 : p.val = m then a k
    else CanonicalFHypergroup.zero m
  have hinner0 : innerSlice i₀ vec = Function.update a' i₀ (CanonicalFHypergroup.zero m) ∘ τ := by
    ext r
    rw [innerSlice_def]
    by_cases hr : r.val < m - 1
    · have hp : i₀.val + r.val < m - 1 := by simpa [i₀] using hr
      have hτval : (τ r).val = r.val + 1 := cyclePerm_apply_lt hm hr
      have hτne : τ r ≠ i₀ := Fin.ne_of_val_ne (by simp [hτval, i₀])
      simp only [Function.comp_apply, Function.update_of_ne hτne, vec, hp, ↓reduceDIte]
      have hsub : i₀.val + r.val + 1 = (τ r).val := by simp [i₀, hτval]
      simpa [a'] using congrArg a' (Fin.ext hsub)
    · have hreq : r.val = m - 1 := by have := r.isLt; omega
      have hτ0 : τ r = i₀ := cyclePerm_apply_last hm hreq
      have hmm : m - 1 ≠ m := by omega
      simp [vec, i₀, hreq, hmm, hτ0]
  have hinnerm : innerSlice im vec = singleVec ⟨1, hm⟩ (a k) (CanonicalFHypergroup.zero m) := by
    ext r
    rw [innerSlice_def]
    by_cases hr1 : r.val = 1
    · have hr : r = ⟨1, hm⟩ := Fin.ext hr1
      subst hr
      have hp2 : im.val + 1 = m := by dsimp [im]; omega
      simp [vec, hp2]
    · have hr : r ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp [hr1])
      have hp1 : ¬ (im.val + r.val < m - 1) := by dsimp [im]; omega
      have hp2 : im.val + r.val ≠ m := by dsimp [im]; omega
      simp [singleVec_of_ne hr, vec, hp1, hp2]
  have ha'_upd : Function.update a' i₀ (CanonicalFHypergroup.zero m) =
      Function.update a k (CanonicalFHypergroup.zero m) ∘ σ := by
    ext r
    by_cases hr : r = i₀
    · subst hr; simp [σ]
    · have hne : σ r ≠ k := fun h ↦ hr (σ.injective (by simpa [σ] using h))
      simp [a', Function.update_of_ne hr, Function.update_of_ne hne]
  have hL : supp (assocTerm (CanonicalFHypergroup.hadd (m := m)) i₀ vec) =
      ⋃ w ∈ supp (CanonicalFHypergroup.hadd (Function.update a k (CanonicalFHypergroup.zero m))),
        CanonicalFHypergroup.badd m w (a k) := by
    ext z
    rw [assocTerm_def, mem_supp_eval_iff, Set.mem_iUnion₂]
    constructor
    · rintro ⟨b, hb, hzb⟩
      have hb0 : b i₀ ∈ supp (CanonicalFHypergroup.hadd
          (Function.update a k (CanonicalFHypergroup.zero m))) := by
        have hbi := hb i₀
        have hnot : ¬ i₀ < i₀ := lt_irrefl _
        simp only [hnot, ↓reduceIte, hinner0, ha'_upd] at hbi
        rwa [CanonicalFHypergroup.hadd_comm, CanonicalFHypergroup.hadd_comm] at hbi
      have hbvec : b = pairVec (m := m) (b i₀) (a k) (CanonicalFHypergroup.zero m) := by
        ext r
        by_cases hr0 : r.val = 0
        · have hr : r = i₀ := Fin.ext hr0; subst hr; simp [pairVec_def, i₀]
        · have hnot : ¬ r < i₀ := by change ¬ r.val < 0; omega
          have hrne : r ≠ i₀ := fun h ↦ hr0 (congrArg Fin.val h)
          have hbr := hb r
          simp only [hnot, hrne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbr
          by_cases hr1 : r.val = 1
          · have hr : r = ⟨1, hm⟩ := Fin.ext hr1
            subst hr
            have hval : m - 1 + 1 = m := by omega
            have hlt' : ¬ (m < m - 1) := by omega
            simp only [vec, hval, hlt', ↓reduceDIte] at hbr
            rw [pairVec_one hm, hbr]
          · have hge2 : 2 ≤ r.val := by omega
            have hp1 : ¬ (m - 1 + r.val < m - 1) := by omega
            have hp2 : m - 1 + r.val ≠ m := by omega
            simp only [vec, hp1, hp2, ↓reduceDIte] at hbr
            rw [pairVec_of_two_le hge2, hbr]
      rw [hbvec, ← CanonicalFHypergroup.badd_def] at hzb
      exact ⟨b i₀, hb0, hzb⟩
    · rintro ⟨w, hw, hzw⟩
      refine ⟨pairVec (m := m) w (a k) (CanonicalFHypergroup.zero m), fun r ↦ ?_, by
        rwa [← CanonicalFHypergroup.badd_def]⟩
      by_cases hr0 : r.val = 0
      · have hr : r = i₀ := Fin.ext hr0; subst hr
        have hnot : ¬ i₀ < i₀ := lt_irrefl _
        simp only [hnot, ↓reduceIte, hinner0, ha'_upd, pairVec_def, i₀]
        rwa [CanonicalFHypergroup.hadd_comm, CanonicalFHypergroup.hadd_comm]
      · have hnot : ¬ r < i₀ := by change ¬ r.val < 0; omega
        have hrne : r ≠ i₀ := fun h ↦ hr0 (congrArg Fin.val h)
        by_cases hr1 : r.val = 1
        · have hr : r = ⟨1, hm⟩ := Fin.ext hr1
          subst hr
          have hp2 : m - 1 + 1 = m := by omega
          simp [hnot, hrne, vec, hp2]
        · have hge2 : 2 ≤ r.val := by omega
          have hp1 : ¬ (m - 1 + r.val < m - 1) := by omega
          have hp2 : m - 1 + r.val ≠ m := by omega
          simp [hnot, hrne, pairVec_of_two_le hge2, vec, hp1, hp2]
  have hR : supp (assocTerm (CanonicalFHypergroup.hadd (m := m)) im vec) =
      supp (CanonicalFHypergroup.hadd a) := by
    ext z
    rw [assocTerm_def, mem_supp_eval_iff]
    constructor
    · rintro ⟨b, hb, hzb⟩
      have hbeq : b = a' ∘ τ := by
        ext r
        have hbr := hb r
        by_cases hrm : r < im
        · have hrv : r.val < m - 1 := hrm
          have hτval : (τ r).val = r.val + 1 := cyclePerm_apply_lt hm hrv
          simp only [hrm, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec, hrv,
            ↓reduceDIte] at hbr
          rw [hbr, Function.comp_apply]
          exact congrArg a' (Fin.ext hτval.symm)
        · have hreq : r = im :=
            Fin.ext (by change ¬ r.val < m - 1 at hrm; have := r.isLt; dsimp [im]; omega)
          subst hreq
          have hnot : ¬ im < im := lt_irrefl _
          have hτ0 : τ im = i₀ := cyclePerm_apply_last hm rfl
          simp only [hnot, ↓reduceIte, hinnerm, CanonicalFHypergroup.supp_hadd_singleVec_zero,
            Set.mem_singleton_iff] at hbr
          simp [hbr, hτ0, a', σ, i₀]
      rw [hbeq, CanonicalFHypergroup.hadd_comm, CanonicalFHypergroup.hadd_comm] at hzb
      exact hzb
    · intro hz
      refine ⟨a' ∘ τ, fun r ↦ ?_, by
        rwa [CanonicalFHypergroup.hadd_comm, CanonicalFHypergroup.hadd_comm]⟩
      by_cases hrm : r < im
      · have hrv : r.val < m - 1 := hrm
        have hτval : (τ r).val = r.val + 1 := cyclePerm_apply_lt hm hrv
        simp only [hrm, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec, hrv,
          ↓reduceDIte, Function.comp_apply]
        exact congrArg a' (Fin.ext hτval)
      · have hreq : r = im :=
          Fin.ext (by change ¬ r.val < m - 1 at hrm; have := r.isLt; dsimp [im]; omega)
        subst hreq
        have hτ0 : τ im = i₀ := cyclePerm_apply_last hm rfl
        simp [hinnerm, hτ0, a', σ, i₀]
  have ha_eq := congrArg supp (CanonicalFHypergroup.hadd_assoc i₀ im vec)
  rw [hL, hR] at ha_eq
  exact ha_eq.symm

/-- Normal $F$-hyperideals characterize single-valuedness of quotient addition on `FQuotient I`
(Farshi–Davvaz Theorem 5.10). -/
theorem isNormalFHyperideal_iff_isSingleValued_quotient (I : FHyperideal m n R) :
    I.IsNormalFHyperideal ↔
      IsSingleValued (CanonicalFHypergroup.hadd (m := m) (G := FQuotient I)) := by
  constructor
  · intro hI
    have hind : ∀ (d : ℕ) (x : Fin m → R),
        (∀ k : Fin m, d ≤ k.val → x k = CanonicalFHypergroup.zero m) →
        ∀ a b : R, a ∈ supp (CanonicalFHypergroup.hadd x) →
          b ∈ supp (CanonicalFHypergroup.hadd x) → I.quotientRel a b := by
      intro d
      induction d with
      | zero =>
        intro x hx a b ha hb
        have hm := CanonicalFHypergroup.two_le_add (m := m) R
        let i₀ : Fin m := ⟨0, by omega⟩
        have hx0 : x = singleVec (m := m) i₀ (CanonicalFHypergroup.zero m)
            (CanonicalFHypergroup.zero m) := by
          ext k
          rw [hx k (Nat.zero_le _)]
          by_cases hk : k = i₀
          · subst hk; simp
          · simp [singleVec_of_ne hk]
        rw [hx0, CanonicalFHypergroup.supp_hadd_singleVec_zero, Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        exact I.quotientRel.refl _
      | succ d ih =>
        intro x hx a b ha hb
        by_cases hdm : d < m
        · let k₀ : Fin m := ⟨d, hdm⟩
          let x' : Fin m → R := Function.update x k₀ (CanonicalFHypergroup.zero m)
          have hx' : ∀ k : Fin m, d ≤ k.val → x' k = CanonicalFHypergroup.zero m := by
            intro k hk
            by_cases heq : k = k₀
            · subst heq; simp [x']
            · have hgt : d + 1 ≤ k.val := Nat.lt_of_le_of_ne hk (fun h ↦ heq (Fin.ext h.symm))
              dsimp only [x']; rw [Function.update_of_ne heq]; exact hx k hgt
          rw [supp_hadd_update_eq_iUnion_badd_pub x k₀, Set.mem_iUnion₂] at ha hb
          rcases ha with ⟨w₁, hw₁, haw₁⟩
          rcases hb with ⟨w₂, hw₂, hbw₂⟩
          have hwrel : I.quotientRel w₁ w₂ := ih x' hx' w₁ w₂ hw₁ hw₂
          have hsub : _root_.Quotient.mk I.quotientRel '' CanonicalFHypergroup.badd m w₁ (x k₀) =
              _root_.Quotient.mk I.quotientRel '' CanonicalFHypergroup.badd m w₂ (x k₀) := by
            have heq := hadd_congr I (x := pairVec (m := m) w₁ (x k₀) (CanonicalFHypergroup.zero m))
              (y := pairVec (m := m) w₂ (x k₀) (CanonicalFHypergroup.zero m)) fun r ↦ by
                dsimp only [pairVec_def]
                split_ifs
                · exact hwrel
                · exact I.quotientRel.refl _
                · exact I.quotientRel.refl _
            simpa only [← CanonicalFHypergroup.badd_def] using heq
          have hmem : _root_.Quotient.mk I.quotientRel a ∈
              _root_.Quotient.mk I.quotientRel '' CanonicalFHypergroup.badd m w₂ (x k₀) := by
            rw [← hsub]
            exact ⟨a, haw₁, rfl⟩
          rcases hmem with ⟨b₁, hb₁, hmk⟩
          have hrel1 : I.quotientRel a b₁ := _root_.Quotient.eq.mp hmk.symm
          have hrel2 : I.quotientRel b₁ b := badd_subsingleton_quotient hI w₂ (x k₀) hb₁ hbw₂
          exact I.quotientRel.trans hrel1 hrel2
        · exact ih x (fun k hk ↦ hx k (by omega)) a b ha hb
    intro q u hu v hv
    let x : Fin m → R := fun k ↦ Quotient.out (q k)
    have hq : q = (mkQ I : R → FQuotient I) ∘ x := funext fun k ↦ by
      change q k = _root_.Quotient.mk I.quotientRel (Quotient.out (q k))
      exact (Quotient.out_eq (q k)).symm
    rw [hq, ← (mkQ I).map_hadd] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    have hqeq : _root_.Quotient.mk I.quotientRel a = _root_.Quotient.mk I.quotientRel b :=
      _root_.Quotient.sound (hind m x (fun k hk ↦ absurd hk (not_le_of_gt k.isLt)) a b ha hb)
    exact hqeq
  · intro hsv a z hz
    have hmem1 : mkQ I z ∈ supp (CanonicalFHypergroup.hadd (pairVec (m := m)
        (mkQ I a) (mkQ I (CanonicalFHypergroup.inv m a)) (CanonicalFHypergroup.zero m))) := by
      have hvec : pairVec (m := m) (mkQ I a) (mkQ I (CanonicalFHypergroup.inv m a))
          (CanonicalFHypergroup.zero m) =
          mkQ I ∘ pairVec (m := m) a (CanonicalFHypergroup.inv m a)
            (CanonicalFHypergroup.zero m) := by
        ext k; simp only [Function.comp_apply, pairVec_def]; split_ifs <;> simp
      rw [hvec, ← (mkQ I).map_hadd]
      exact ⟨z, hz, rfl⟩
    have hmem0 : (CanonicalFHypergroup.zero m : FQuotient I) ∈
        supp (CanonicalFHypergroup.hadd (pairVec (m := m)
          (mkQ I a) (mkQ I (CanonicalFHypergroup.inv m a)) (CanonicalFHypergroup.zero m))) := by
      have hvec : pairVec (m := m) (mkQ I a) (mkQ I (CanonicalFHypergroup.inv m a))
          (CanonicalFHypergroup.zero m) =
          mkQ I ∘ pairVec (m := m) a (CanonicalFHypergroup.inv m a)
            (CanonicalFHypergroup.zero m) := by
        ext k; simp only [Function.comp_apply, pairVec_def]; split_ifs <;> simp
      rw [hvec, ← (mkQ I).map_hadd]
      exact ⟨CanonicalFHypergroup.zero m, CanonicalFHypergroup.zero_mem_hadd_inv a,
        (mkQ I).map_zero⟩
    exact mkQ_eq_zero_iff.mp (hsv _ hmem1 hmem0)

end QuotientHomAndNormality

end FHyperideal

end FuzzyHyperstructure
