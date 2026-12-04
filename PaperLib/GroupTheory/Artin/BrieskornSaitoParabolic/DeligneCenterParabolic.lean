module

public import PaperLib.GroupTheory.Braid.ArtinMonoid.Basic
public import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs
public import PaperLib.GroupTheory.Coxeter.DihedralArtin
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.GroupTheory.Coxeter.Artin

import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.OreLocalization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.BraidEquivalence
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.Coxeter.StrongExchange
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Deligne's Center, Garside Torsion-Freeness, and Van der Lek Parabolic Embeddings

This module establishes three structural theorems for spherical Artin–Tits groups and positive
Artin–Tits monoids over standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Deligne–Brieskorn–Saito center** (`sphericalArtin_deligneDelta_centralPower`): LCM properties
   of `deligneDeltaMonoid`, Garside conjugation, center iff, and infinite-order central square.
2. **Garside torsion-freeness** (`sphericalArtin_torsionFree_garside`): `LeftGroupDvd M` admits
   finite nonempty infima `leftGroupFinsetInf`, yielding `IsMulTorsionFree (ArtinGroup M)`.
3. **Van der Lek & LCM-closed parabolic embeddings** (`artinParabolic_retraction_injective`):
   injectivity, divisor/GCD/LCM closure, left retraction, even-label and spherical injectivity.
Witnesses and sharpness examples are provided for $A_1$, $A_2$, $A_3$, $I_2(\infty)$, and rank 0.
-/

public section

namespace GroupTheory.BrieskornSanovSpecker

open TauCeti

/-! ### Coxeter longest element and restricted parabolic matrices -/

section CoxeterAux
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
private lemma restrict_eq_comap (M : CoxeterMatrix B) (T : Set B) :
    M.restrict T = M.comap (f := (Subtype.val : T → B)) Subtype.val_injective := by
  have hM : (M.restrict T).M =
      (M.comap (f := (Subtype.val : T → B)) Subtype.val_injective).M := by
    rw [CoxeterMatrix.restrict_def, CoxeterMatrix.comap_def]
  match M.restrict T, M.comap (f := (Subtype.val : T → B)) Subtype.val_injective, hM with
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => cases h; rfl
private lemma conjSelf (cs : CoxeterSystem M W) (i : B) (t : W) :
    cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
  simp only [← mul_assoc]; rw [← sq, cs.simple_sq, one_mul, mul_assoc, ← sq, cs.simple_sq, mul_one]
private lemma leftInvMulNot (cs : CoxeterSystem M W) {i : B} {x t : W}
    (hx : ¬ cs.IsLeftDescent x i) (ht : t ≠ cs.simple i) : cs.IsLeftInversion (cs.simple i * x) t ↔
      cs.IsLeftInversion x (cs.simple i * t * cs.simple i) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced x
  have hω' := cs.isReduced_cons_of_not_isLeftDescent hx hω rfl
  rw [← cs.wordProd_cons, ← cs.mem_leftInvSeq_iff_isLeftInversion hω',
    ← cs.mem_leftInvSeq_iff_isLeftInversion hω, CoxeterSystem.leftInvSeq, List.mem_cons]
  simp only [ht, false_or, List.mem_map, MulAut.conj_apply, cs.inv_simple]
  exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ by rwa [conjSelf], fun hm ↦ ⟨_, hm, conjSelf cs i t⟩⟩
private lemma leftInvMulIff (cs : CoxeterSystem M W) (i : B) (x t : W) :
    cs.IsLeftInversion (cs.simple i * x) t ↔ (t = cs.simple i ∧ ¬ cs.IsLeftInversion x t) ∨
      (t ≠ cs.simple i ∧ cs.IsLeftInversion x (cs.simple i * t * cs.simple i)) := by
  by_cases ht : t = cs.simple i
  · subst ht; simpa only [true_and, ne_eq, not_true_eq_false, false_and, or_false] using
      (cs.isReflection_simple i).isLeftInversion_mul_right_iff
  simp only [false_and, false_or, ne_eq, ht, not_false_eq_true, true_and]
  by_cases hx : cs.IsLeftDescent x i
  · have ht' : cs.simple i * t * cs.simple i ≠ cs.simple i := fun h ↦ ht <|
      (conjSelf cs i t).symm.trans (by rw [h, ← sq, cs.simple_sq, one_mul])
    simpa only [show cs.simple i * (cs.simple i * x) = x by
      rw [← mul_assoc, ← sq, cs.simple_sq, one_mul], conjSelf] using
      (leftInvMulNot cs (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hx) ht').symm
  · exact leftInvMulNot cs hx ht
private theorem existsUniqueW0 [Finite W] (cs : CoxeterSystem M W) :
    ∃! w₀ : W, cs.IsLongest w₀ := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨w₀, -, hw₀_max⟩ := Finset.exists_max_image Finset.univ cs.length Finset.univ_nonempty
  let invF (w : W) := Finset.univ.filter (cs.IsLeftInversion w)
  let reflF := Finset.univ.filter cs.IsReflection
  have hcard (w : W) : (invF w).card = cs.length w := by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hs : (cs.leftInvSeq ω).toFinset = invF (cs.wordProd ω) :=
      Finset.ext fun t ↦ by simpa [invF] using cs.mem_leftInvSeq_iff_isLeftInversion hω
    rw [← hs, List.toFinset_card_of_nodup hω.nodup_leftInvSeq, cs.length_leftInvSeq, hω.eq]
  have hw₀_inv : invF w₀ = reflF := Finset.ext fun t ↦ by
    simp only [invF, reflF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ ht.1, fun ht ↦
      ⟨ht, lt_of_le_of_ne (hw₀_max (t * w₀) (Finset.mem_univ _)) (ht.length_mul_right_ne w₀)⟩⟩
  have hsdiff (u : W) : invF (u * w₀) = reflF \ invF u := by
    obtain ⟨ω, rfl⟩ := cs.wordProd_surjective u; induction ω with
    | nil => ext t; simp [invF, reflF, CoxeterSystem.IsLeftInversion, cs.length_one, hw₀_inv]
    | cons i ω ih =>
      rw [cs.wordProd_cons]; ext t; simp only [Finset.ext_iff, invF, reflF, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_sdiff] at ih ⊢
      rw [mul_assoc, leftInvMulIff, leftInvMulIff]
      by_cases hti : t = cs.simple i
      · subst hti; simp only [ne_eq, not_true_eq_false, false_and, or_false, true_and,
          cs.isReflection_simple, ih (cs.simple i)]
      · have hcr : cs.IsReflection (cs.simple i * t * cs.simple i) ↔ cs.IsReflection t := by
          simpa only [cs.inv_simple] using cs.isReflection_conj_iff (cs.simple i) t
        simp only [hti, false_and, false_or, ih _, hcr, ne_eq, not_false_eq_true, true_and]
  have hw₀ : cs.IsLongest w₀ := cs.isLongest_iff.mpr fun u ↦ by
    rw [← hcard, ← hcard, ← hcard, hsdiff u, hw₀_inv]
    exact Finset.card_sdiff_add_card_eq_card fun _ ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
  exact ⟨w₀, hw₀, fun _ hw₁ ↦ (hw₀.unique hw₁).symm⟩
/-- The unique longest element of a finite Coxeter system `cs : CoxeterSystem M W`. -/
noncomputable def longestElement [Finite W] (cs : CoxeterSystem M W) : W :=
  (existsUniqueW0 cs).choose
private theorem isLongest_longestElement [Finite W] (cs : CoxeterSystem M W) :
    cs.IsLongest (longestElement cs) := (existsUniqueW0 cs).choose_spec.1
/-- Characterization of `longestElement cs` by right-multiplication length complementation. -/
theorem length_mul_longestElement_add_length [Finite W] (cs : CoxeterSystem M W) (u : W) :
    cs.length (u * longestElement cs) + cs.length u = cs.length (longestElement cs) :=
  (isLongest_longestElement cs).length_mul_add_length u
/-- Left multiplication by `longestElement cs` also complements lengths. -/
theorem length_longestElement_mul_add_length [Finite W] (cs : CoxeterSystem M W) (u : W) :
    cs.length (longestElement cs * u) + cs.length u = cs.length (longestElement cs) :=
  (isLongest_longestElement cs).length_mul_left_add_length u
/-- Any element satisfying the longest-element length identity equals `longestElement cs`. -/
theorem longestElement_eq_of_forall_length_add [Finite W] (cs : CoxeterSystem M W) {w : W}
    (hw : ∀ u : W, cs.length (u * w) + cs.length u = cs.length w) : w = longestElement cs :=
  (existsUniqueW0 cs).choose_spec.2 w (cs.isLongest_iff.mpr hw)
/-- `longestElement cs` is an involution. -/
@[simp, grind =] theorem longestElement_mul_self [Finite W] (cs : CoxeterSystem M W) :
    longestElement cs * longestElement cs = 1 := (isLongest_longestElement cs).mul_self
/-- `longestElement cs` is self-inverse. -/
@[simp, grind =] theorem inv_longestElement [Finite W] (cs : CoxeterSystem M W) :
    (longestElement cs)⁻¹ = longestElement cs := (isLongest_longestElement cs).inv_eq
end CoxeterAux

/-! ### Private Brieskorn–Saito monoid machinery -/

section PrivateBrieskornSaito
open ArtinMonoid Monoid
local notation "SE" => SimpleElements
local notation "AM" => ArtinMonoid
local notation "LD" => LeftDvd
variable {B W : Type*} [Group W]
private def dComp (M : CoxeterMatrix B) (i j : B) : AM M :=
  alternatingProd (gen M i) (gen M j) (M i j - 1)
private lemma ofWordMAlt (M : CoxeterMatrix B) (a b : B) (d : ℕ) :
    ofWord M (alternatingWord a b d) = alternatingProd (gen M a) (gen M b) d := by
  rw [← prod_map_gen, map_alternatingWord, prod_alternatingWord]
private lemma ofWordCAlt (M : CoxeterMatrix B) (i j : B) (d : ℕ) :
    ofWord M (CoxeterSystem.alternatingWord i j d) = if Even d then
      alternatingProd (gen M i) (gen M j) d else alternatingProd (gen M j) (gen M i) d := by
  rw [← prod_map_gen, prod_map_alternatingWord_eq_alternatingProd]
private lemma genDComp {M : CoxeterMatrix B} {i j : B} (hm : M i j ≠ 0) :
    gen M i * dComp M j i = alternatingProd (gen M i) (gen M j) (M i j) := by
  rw [dComp, M.symmetric j i, ← alternatingProd_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
private lemma altGenDComp {M : CoxeterMatrix B} {i j : B} (hm : M i j ≠ 0) :
    alternatingProd (gen M i) (gen M j) (M i j) = gen M j * dComp M i j := by
  rw [alternatingProd_gen_eq M i j, M.symmetric i j]; exact (genDComp (M.symmetric i j ▸ hm)).symm
private lemma altMemSimple {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {i j : B} {d : ℕ}
    (hd : d ≤ M i j ∨ M i j = 0) : alternatingProd (gen M i) (gen M j) d ∈ SE cs := by
  by_cases hn : Even d <;> [have h := ofWordCAlt M i j d; have h := ofWordCAlt M j i d] <;>
    [skip; rw [M.symmetric] at hd] <;>
    (simp only [hn, ↓reduceIte] at h; rw [← h, ofWord_mem_simpleElements_iff_isReduced]
     exact cs.isReduced_alternatingWord hd)
private lemma dCompMemSimple {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i j : B) :
    dComp M i j ∈ SE cs := altMemSimple cs (Or.inl (Nat.sub_le _ _))
private lemma altDvdSimple {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {z : AM M}
    (hz : z ∈ SE cs) {i j : B} (hi : LD (gen M i) z) (hj : LD (gen M j) z) :
    LD (alternatingProd (gen M i) (gen M j) (M i j)) z := by
  obtain ⟨v, _, hw, _, hlen⟩ := cs.exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair
    ((gen_leftDvd_iff_isLeftDescent hz i).mp hi) ((gen_leftDvd_iff_isLeftDescent hz j).mp hj)
  rw [cs.orderOf_simple_mul_simple] at hw hlen
  have hred := cs.isReduced_alternatingWord (i := i) (i' := j) (Or.inl le_rfl)
  have hl := simpleLift_mul_of_length_add (cs := cs)
    (by rw [← hw, hlen, hred.eq, CoxeterSystem.length_alternatingWord])
  rw [← hw, simpleLift_toCoxeterGroup_of_mem hz, simpleLift_wordProd_of_isReduced hred,
    ofWordCAlt] at hl
  split_ifs at hl <;> [exact ⟨_, hl⟩; exact ⟨_, (alternatingProd_gen_eq M i j).symm ▸ hl⟩]
private lemma memPairAlt {a b k : B} {d : ℕ} (hk : k ∈ alternatingWord a b d) :
    k ∈ ({a, b} : Set B) := by
  induction d generalizing a b with
  | zero => simp at hk
  | succ d ih => rcases List.mem_cons.mp hk with rfl | hk' <;> simp [*, Set.pair_comm]
private lemma mulAltMemSimple {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {p : AM M}
    {a b : B} (hpa : p * gen M a ∈ SE cs) (hpb : p * gen M b ∈ SE cs) :
    p * alternatingProd (gen M a) (gen M b) (M a b) ∈ SE cs := by
  have hp := mem_simpleElements_left_of_mul_mem hpa; have he := simpleLift_toCoxeterGroup_of_mem hp
  have hmin : cs.IsMinimalCosetRep ({a, b} : Set B) (toCoxeterGroup cs p) := by
    rw [cs.isMinimalCosetRep_iff]; rintro i (rfl | hib) <;>
      [skip; rw [Set.mem_singleton_iff.mp hib]] <;>
      rwa [← simpleLift_mul_gen_mem_simpleElements_iff, he]
  set r := alternatingProd (gen M a) (gen M b) (M a b)
  have hr : toCoxeterGroup cs r ∈ cs.parabolic ({a, b} : Set B) := by
    dsimp only [r]; rw [← ofWordMAlt M a b, toCoxeterGroup_ofWord]
    exact cs.wordProd_mem_parabolic fun _ hk ↦ memPairAlt hk
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_mul, map_mul,
    cs.length_mul_of_isMinimalCosetRep hmin hr, (mem_simpleElements_iff_wordLen_eq cs p).mp hp,
    (mem_simpleElements_iff_wordLen_eq cs r).mp (altMemSimple cs (Or.inl le_rfl))]
private def BSProp (M : CoxeterMatrix B) (l : ℕ) : Prop :=
  ∀ (i j : B) (u v : AM M), wordLen M (gen M i * u) ≤ l → gen M i * u = gen M j * v →
    (i = j ∧ u = v) ∨ (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w, u = dComp M j i * w ∧ v = dComp M i j * w)
private lemma genDvdNeOne {M : CoxeterMatrix B} {x : AM M} (hx : x ≠ 1) :
    ∃ a : B, LD (gen M a) x := by
  obtain ⟨ω, rfl⟩ := ofWord_surjective M x
  cases ω with | nil => exact absurd (ofWord_nil M) hx | cons a ω => exact ⟨a, _, ofWord_cons M a ω⟩
private lemma bsCancel {M : CoxeterMatrix B} {l : ℕ} (ih : ∀ l' < l, BSProp M l')
    {x u v : AM M} (hlen : wordLen M (x * u) < l) (heq : x * u = x * v) : u = v := by
  obtain ⟨ω, rfl⟩ := ofWord_surjective M x; induction ω generalizing u v with
  | nil => simpa using heq
  | cons i ω ihω =>
    rw [ofWord_cons, mul_assoc] at hlen; rw [ofWord_cons, mul_assoc, mul_assoc] at heq
    rcases ih _ hlen i i _ _ le_rfl heq with ⟨_, huv⟩ | ⟨h, _⟩ <;>
      [exact ihω (by rw [wordLen_mul, wordLen_gen] at hlen; omega) huv; exact absurd rfl h]
private lemma bsSimpleJoin {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {l : ℕ}
    (ih : ∀ l' < l, BSProp M l') {y u₁ u₂ p : AM M} (hy_l : wordLen M y < l) (hu₁ : u₁ ∈ SE cs)
    (hu₂ : u₂ ∈ SE cs) (hd₁ : LD u₁ y) (hd₂ : LD u₂ y) (hpu₁ : p * u₁ ∈ SE cs)
    (hpu₂ : p * u₂ ∈ SE cs) :
    ∃ z' ∈ SE cs, LD u₁ z' ∧ LD u₂ z' ∧ LD z' y ∧ p * z' ∈ SE cs := by
  generalize hy_n : wordLen M y = n
  induction n using Nat.strong_induction_on generalizing y u₁ u₂ p with | ind n ihn =>
    have step {u₁ u₂ p : AM M} {a : B} (hu₁ : u₁ ∈ SE cs) (hu₂ : u₂ ∈ SE cs) (hd₁ : LD u₁ y)
        (hd₂ : LD u₂ y) (hpu₁ : p * u₁ ∈ SE cs) (hpu₂ : p * u₂ ∈ SE cs) (ha₁ : LD (gen M a) u₁)
        (ha₂ : LD (gen M a) u₂) : ∃ z' ∈ SE cs, LD u₁ z' ∧ LD u₂ z' ∧ LD z' y ∧ p * z' ∈ SE cs := by
      rcases ha₁ with ⟨u₁', rfl⟩; rcases ha₂ with ⟨u₂', rfl⟩; rcases hd₁ with ⟨q₁, hq₁⟩
      rcases hd₂ with ⟨q₂, hq₂⟩; have hy_eq : y = gen M a * (u₁' * q₁) := by rw [hq₁, mul_assoc]
      have hq_eq : u₁' * q₁ = u₂' * q₂ :=
        bsCancel ih (x := gen M a) (by rwa [← hy_eq]) (by rw [← mul_assoc, ← hq₁, hq₂, mul_assoc])
      have hlen : wordLen M (u₁' * q₁) < n := by
        have h1 := congrArg (wordLen M) hy_eq; rw [wordLen_mul, wordLen_gen, hy_n] at h1; omega
      obtain ⟨z'', _, hd₁', hd₂', hdy', hpaz''⟩ := ihn _ hlen (by omega)
        (mem_simpleElements_right_of_mul_mem hu₁) (mem_simpleElements_right_of_mul_mem hu₂)
        ⟨q₁, rfl⟩ ⟨q₂, hq_eq⟩ (by rwa [mul_assoc]) (by rwa [mul_assoc]) rfl
      rw [mul_assoc] at hpaz''; exact ⟨gen M a * z'', mem_simpleElements_right_of_mul_mem hpaz'',
        hd₁'.mul_left _, hd₂'.mul_left _, hy_eq ▸ hdy'.mul_left _, hpaz''⟩
    by_cases hu₁1 : u₁ = 1; · subst hu₁1; exact ⟨u₂, hu₂, one_leftDvd _, leftDvd_refl _, hd₂, hpu₂⟩
    by_cases hu₂1 : u₂ = 1; · subst hu₂1; exact ⟨u₁, hu₁, leftDvd_refl _, one_leftDvd _, hd₁, hpu₁⟩
    obtain ⟨a, ha₁⟩ := genDvdNeOne hu₁1
    by_cases ha₂ : LD (gen M a) u₂; · exact step hu₁ hu₂ hd₁ hd₂ hpu₁ hpu₂ ha₁ ha₂
    obtain ⟨b, hb₂⟩ := genDvdNeOne hu₂1
    rcases leftDvd_trans ha₁ hd₁ with ⟨qa, hqa⟩; rcases leftDvd_trans hb₂ hd₂ with ⟨qb, hqb⟩
    rcases ih (wordLen M y) hy_l a b qa qb (by rw [← hqa]) (hqa.symm.trans hqb) with
      ⟨rfl, _⟩ | ⟨_, hm, w, hwa, _⟩; · exact absurd hb₂ ha₂
    have hra := (genDComp hm).symm
    have lmem {x : AM M} {c : B} (hc : LD (gen M c) x) (hx : p * x ∈ SE cs) : p * gen M c ∈ SE cs :=
      by rcases hc with ⟨_, rfl⟩; exact mem_simpleElements_left_of_mul_mem (mul_assoc p _ _ ▸ hx)
    obtain ⟨v₁, hv₁s, hu₁v, hrv, hv₁y, hpv₁⟩ := step hu₁ (altMemSimple cs (Or.inl le_rfl)) hd₁
      ⟨w, by rw [hqa, hwa, hra, mul_assoc]⟩ hpu₁
      (mulAltMemSimple cs (lmem ha₁ hpu₁) (lmem hb₂ hpu₂)) ha₁ ⟨_, hra⟩
    obtain ⟨z', hzs, hvz, hu₂z, hzy, hpz⟩ := step hv₁s hu₂ hv₁y hd₂ hpv₁ hpu₂
      (leftDvd_trans ⟨_, altGenDComp hm⟩ hrv) hb₂
    exact ⟨z', hzs, leftDvd_trans hu₁v hvz, hu₂z, hzy, hpz⟩
private lemma cancelGenSimple {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {z x y : AM M} {i : B}
    (hz : z ∈ SE cs) (hx : z = gen M i * x) (hy : z = gen M i * y) : x = y :=
  mul_left_cancel_of_mem_simpleElements (gen M i) (mem_simpleElements_right_of_mul_mem (hx ▸ hz))
    (mem_simpleElements_right_of_mul_mem (hy ▸ hz)) (hx.symm.trans hy)
private lemma bsDihedral {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {l : ℕ}
    (ih : ∀ l' < l, BSProp M l') {i j k : B} {u y v w₁ w₂ : AM M} (hy_l : wordLen M y < l)
    (hm_ik : M i k ≠ 0) (hm_kj : M k j ≠ 0) (hu_eq : u = dComp M k i * w₁)
    (hy_eq₁ : y = dComp M i k * w₁) (hy_eq₂ : y = dComp M j k * w₂) (hv_eq : v = dComp M k j * w₂) :
    (i = j ∧ u = v) ∨ (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : AM M,
      u = dComp M j i * w ∧ v = dComp M i j * w) := by
  by_cases hij : i = j
  · subst hij; exact Or.inl ⟨rfl, by rw [hu_eq, hv_eq, bsCancel ih (x := dComp M i k)
      (by rwa [← hy_eq₁]) (hy_eq₁.symm.trans hy_eq₂)]⟩
  right; have hku₁ := genDComp (M.symmetric i k ▸ hm_ik); have hku₂ := genDComp hm_kj
  obtain ⟨z', _, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨d, hd⟩, hkz'_s⟩ := bsSimpleJoin cs ih hy_l
    (dCompMemSimple cs i k) (dCompMemSimple cs j k) ⟨w₁, hy_eq₁⟩ ⟨w₂, hy_eq₂⟩
    (hku₁ ▸ altMemSimple cs (Or.inl le_rfl)) (hku₂ ▸ altMemSimple cs (Or.inl le_rfl))
  have hw₁ : w₁ = q₁ * d := bsCancel ih (x := dComp M i k)
    (by rwa [← hy_eq₁]) (by rw [← hy_eq₁, hd, hq₁, mul_assoc])
  have hw₂ : w₂ = q₂ * d := bsCancel ih (x := dComp M j k)
    (by rwa [← hy_eq₂]) (by rw [← hy_eq₂, hd, hq₂, mul_assoc])
  have hi_z : gen M k * z' = gen M i * (dComp M k i * q₁) := by
    rw [hq₁, ← mul_assoc, hku₁, altGenDComp (M.symmetric i k ▸ hm_ik), mul_assoc]
  have hj_z : gen M k * z' = gen M j * (dComp M k j * q₂) := by
    rw [hq₂, ← mul_assoc, hku₂, altGenDComp hm_kj, mul_assoc]
  have hm_ij : M i j ≠ 0 := by
    obtain ⟨_, hpos, _⟩ := cs.exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair
      ((gen_leftDvd_iff_isLeftDescent hkz'_s i).mp ⟨_, hi_z⟩)
      ((gen_leftDvd_iff_isLeftDescent hkz'_s j).mp ⟨_, hj_z⟩)
    rw [cs.orderOf_simple_mul_simple] at hpos; exact Nat.ne_of_gt hpos
  obtain ⟨q, hq⟩ := altDvdSimple cs hkz'_s ⟨_, hi_z⟩ ⟨_, hj_z⟩
  have hq₁_eq := cancelGenSimple cs hkz'_s hi_z (by rw [hq, ← genDComp hm_ij, mul_assoc])
  have hq₂_eq := cancelGenSimple cs hkz'_s hj_z (by rw [hq, altGenDComp hm_ij, mul_assoc])
  exact ⟨hij, hm_ij, q * d, by rw [hu_eq, hw₁, ← mul_assoc, hq₁_eq, mul_assoc],
    by rw [hv_eq, hw₂, ← mul_assoc, hq₂_eq, mul_assoc]⟩
private lemma braidMoveCons {M : CoxeterMatrix B} {k j : B} {η₀ v₀ : List B}
    (hs : CoxeterSystem.IsBraidMove M (k :: η₀) (j :: v₀)) :
    (k = j ∧ ofWord M η₀ = ofWord M v₀) ∨ (k ≠ j ∧ M k j ≠ 0 ∧ ∃ w₂ : AM M,
      ofWord M η₀ = dComp M j k * w₂ ∧ ofWord M v₀ = dComp M k j * w₂) := by
  generalize h₁ : (k :: η₀ : List B) = ω₁ at hs; generalize h₂ : (j :: v₀ : List B) = ω₂ at hs
  cases hs with | mk pre suf a b => cases pre with
    | cons c pre' =>
      simp only [List.cons_append, List.cons.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, ofWord_eq_iff.mpr (.of_isBraidMove (.mk pre' suf a b))⟩
    | nil =>
      simp only [List.nil_append, CoxeterSystem.braidWord, M.symmetric b a] at h₁ h₂
      by_cases hab : a = b
      · subst hab; rcases List.cons.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      by_cases hm : M a b = 0
      · rw [hm] at h₁ h₂; rcases List.cons.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl⟩
      have h_alt (c d : B) : alternatingWord c d (M a b) = c :: alternatingWord d c (M a b - 1) :=
        by rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]; rfl
      rw [coxeter_alternatingWord_eq_monoid_alternatingWord] at h₁ h₂
      by_cases he : Even (M a b) <;>
      · simp only [he, ↓reduceIte, h_alt, List.cons_append, List.cons.injEq] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
        first
        | exact Or.inr ⟨hab, hm, ofWord M suf, by rw [ofWord_append, ofWordMAlt, dComp,
            M.symmetric], by rw [ofWord_append, ofWordMAlt, ← dComp]⟩
        | exact Or.inr ⟨Ne.symm hab, M.symmetric k j ▸ hm, ofWord M suf, by rw [ofWord_append,
            ofWordMAlt, ← dComp], by rw [ofWord_append, ofWordMAlt, M.symmetric j k, ← dComp]⟩
private lemma bsBraidEq {M : CoxeterMatrix B} {l : ℕ} (ih : ∀ l' < l, BSProp M l')
    {ω₁ ω₂ : List B} (hbr : CoxeterSystem.BraidEquivalent M ω₁ ω₂) :
    ∀ {i j : B} {u₀ v₀ : List B}, ω₁ = i :: u₀ → ω₂ = j :: v₀ → (i :: u₀).length ≤ l →
      (i = j ∧ ofWord M u₀ = ofWord M v₀) ∨ (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : AM M,
        ofWord M u₀ = dComp M j i * w ∧ ofWord M v₀ = dComp M i j * w) := by
  have hrt : Relation.ReflTransGen (CoxeterSystem.IsBraidMove M) ω₁ ω₂ := hbr.induction_on
    (P := Relation.ReflTransGen (CoxeterSystem.IsBraidMove M)) (fun hm ↦ .single hm)
    (fun _ ↦ .refl) (fun h ↦ by induction h with
      | refl => exact .refl | tail _ hs ihs => exact ihs.head hs.symm) fun h₁ h₂ ↦ h₁.trans h₂
  clear hbr; induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ _ h₁ h₂ _; rcases List.cons.inj (h₁.symm.trans h₂) with ⟨rfl, rfl⟩
            exact Or.inl ⟨rfl, rfl⟩
  | @head a c hs _ ih_rt =>
    intro i j u₀ v₀ h₁ h₂ hlen₁; cases c with
    | nil => have heq := hs.length_eq; rw [h₁] at heq; simp at heq
    | cons k η₀ =>
      have hlen₂ : (k :: η₀).length ≤ l := by rw [← hs.length_eq, h₁]; exact hlen₁
      have hstep₂₃ := ih_rt rfl h₂ hlen₂; have hy_l : wordLen M (ofWord M η₀) < l := by
        rw [wordLen_ofWord]; simp only [List.length_cons] at hlen₂; omega
      rcases braidMoveCons (h₁ ▸ hs) with ⟨rfl, huη⟩ | ⟨hik, hm_ik, w₁, hu_eq, hη_eq⟩ <;>
        rcases hstep₂₃ with ⟨rfl, hηv⟩ | ⟨hkj, hm_kj, w₂, hη_eq₂, hv_eq⟩ <;>
        [exact Or.inl ⟨rfl, huη.trans hηv⟩; exact Or.inr ⟨hkj, hm_kj, w₂, huη.trans hη_eq₂, hv_eq⟩;
         exact Or.inr ⟨hik, hm_ik, w₁, hu_eq, hηv.symm.trans hη_eq⟩;
         exact bsDihedral M.toCoxeterSystem ih hy_l hm_ik hm_kj hu_eq hη_eq hη_eq₂ hv_eq]
private theorem bsProp (M : CoxeterMatrix B) (l : ℕ) : BSProp M l := by
  induction l using Nat.strong_induction_on with | ind l ih =>
    intro i j u v hlen heq; obtain ⟨u₀, rfl⟩ := ofWord_surjective M u
    obtain ⟨v₀, rfl⟩ := ofWord_surjective M v
    exact bsBraidEq ih (by rwa [← ofWord_eq_iff, ofWord_cons, ofWord_cons]) rfl rfl
      (by simpa only [← ofWord_cons, wordLen_ofWord] using hlen)
private theorem bs {M : CoxeterMatrix B} {i j : B} {u v : AM M} (h : gen M i * u = gen M j * v) :
    (i = j ∧ u = v) ∨ (i ≠ j ∧ M i j ≠ 0 ∧ ∃ w : AM M, u = dComp M j i * w ∧ v = dComp M i j * w) :=
  bsProp M (wordLen M (gen M i * u)) i j u v le_rfl h
private theorem amMulLeftCancel {M : CoxeterMatrix B} {x u v : AM M} (heq : x * u = x * v) :
    u = v := bsCancel (l := wordLen M (x * u) + 1) (fun l' _ ↦ bsProp M l') (Nat.lt_succ_self _) heq
private lemma dvdMulLeftIff {M : CoxeterMatrix B} (z y x : AM M) : LD (z * y) (z * x) ↔ LD y x :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨q, amMulLeftCancel (by rw [← mul_assoc, ← hq])⟩, fun h ↦ h.mul_left z⟩
private lemma neZeroGenDvd {M : CoxeterMatrix B} {i j : B} {x : AM M} (hij : i ≠ j)
    (hi : LD (gen M i) x) (hj : LD (gen M j) x) : M i j ≠ 0 := by
  rcases hi with ⟨u, rfl⟩; rcases hj with ⟨v, hv⟩
  rcases bs hv with ⟨heq, _⟩ | ⟨_, hm, _⟩ <;> [exact absurd heq hij; exact hm]
private lemma dvdAltProdGen {M : CoxeterMatrix B} {i j : B} {x : AM M} (hij : i ≠ j)
    (hi : LD (gen M i) x) (hj : LD (gen M j) x) :
    LD (alternatingProd (gen M i) (gen M j) (M i j)) x := by
  rcases hi with ⟨u, rfl⟩; rcases hj with ⟨v, hv⟩
  rcases bs hv with ⟨heq, _⟩ | ⟨_, hm, w, rfl, _⟩ <;>
    [exact absurd heq hij; exact ⟨w, by rw [← mul_assoc, genDComp hm]⟩]
private theorem hasRLcmPred {M : CoxeterMatrix B} (P : AM M → Prop)
    (hmul : ∀ a b, P (a * b) ↔ P a ∧ P b)
    (hdih : ∀ i j, P (gen M i) → P (gen M j) → M i j ≠ 0 → P (dComp M j i))
    {x y z : AM M} (hxz : LD x z) (hyz : LD y z) (hx : P x) (hy : P y) :
    ∃ m : AM M, IsRightLcm x y m ∧ P m := by
  generalize hz : wordLen M z = n
  induction n using Nat.strong_induction_on generalizing z x y with | ind n ihn =>
    have step {x y : AM M} {i : B} (hxz : LD x z) (hyz : LD y z) (hx : P x) (hy : P y)
        (hix : LD (gen M i) x) (hiy : LD (gen M i) y) : ∃ m : AM M, IsRightLcm x y m ∧ P m := by
      rcases hix with ⟨x', rfl⟩; rcases hiy with ⟨y', rfl⟩
      rcases leftDvd_trans (leftDvd_mul_right (gen M i) x') hxz with ⟨z', rfl⟩
      have hlen : wordLen M z' < n := by rw [← hz, wordLen_mul, wordLen_gen]; omega
      obtain ⟨hi, hx'⟩ := (hmul _ _).mp hx; have hy' := ((hmul _ _).mp hy).2
      obtain ⟨m', hm', hpm'⟩ := ihn _ hlen ((dvdMulLeftIff _ x' z').mp hxz)
        ((dvdMulLeftIff _ y' z').mp hyz) hx' hy' rfl
      refine ⟨gen M i * m', ⟨hm'.1.mul_left _, hm'.2.1.mul_left _, fun w hwx hwy ↦ ?_⟩,
        (hmul _ _).mpr ⟨hi, hpm'⟩⟩
      rcases leftDvd_trans (leftDvd_mul_right (gen M i) x') hwx with ⟨w', rfl⟩
      exact (hm'.2.2 w' ((dvdMulLeftIff _ x' w').mp hwx)
        ((dvdMulLeftIff _ y' w').mp hwy)).mul_left _
    by_cases hx1 : x = 1; · subst hx1; exact ⟨y, ⟨one_leftDvd y, leftDvd_refl y, fun _ _ h ↦ h⟩, hy⟩
    by_cases hy1 : y = 1; · subst hy1; exact ⟨x, ⟨leftDvd_refl x, one_leftDvd x, fun _ h _ ↦ h⟩, hx⟩
    obtain ⟨i, hix⟩ := genDvdNeOne hx1
    by_cases hiy : LD (gen M i) y; · exact step hxz hyz hx hy hix hiy
    obtain ⟨j, hjy⟩ := genDvdNeOne hy1; have hij : i ≠ j := fun h ↦ hiy (h ▸ hjy)
    have hm_ij := neZeroGenDvd hij (leftDvd_trans hix hxz) (leftDvd_trans hjy hyz)
    set rij := alternatingProd (gen M i) (gen M j) (M i j)
    have hri := (genDComp hm_ij).symm; have hrj := altGenDComp hm_ij
    have hi : P (gen M i) := by rcases hix with ⟨_, rfl⟩; exact ((hmul _ _).mp hx).1
    have hj : P (gen M j) := by rcases hjy with ⟨_, rfl⟩; exact ((hmul _ _).mp hy).1
    have hrij : P rij := by
      dsimp only [rij]; rw [hri]; exact (hmul _ _).mpr ⟨hi, hdih i j hi hj hm_ij⟩
    have hrz := dvdAltProdGen hij (leftDvd_trans hix hxz) (leftDvd_trans hjy hyz)
    obtain ⟨v₁, hv₁, hpv₁⟩ := step hxz hrz hx hrij hix ⟨dComp M j i, hri⟩
    obtain ⟨m, hm, hpm⟩ := step (hv₁.2.2 z hxz hrz) hyz hpv₁ hy
      (leftDvd_trans ⟨dComp M i j, hrj⟩ hv₁.2.1) hjy
    exact ⟨m, ⟨leftDvd_trans hv₁.1 hm.1, hm.2.1, fun z₀ hxz₀ hyz₀ ↦ hm.2.2 z₀
      (hv₁.2.2 z₀ hxz₀ (dvdAltProdGen hij (leftDvd_trans hix hxz₀) (leftDvd_trans hjy hyz₀)))
      hyz₀⟩, hpm⟩
private theorem hasRLcmDvd {M : CoxeterMatrix B} {x y z : AM M}
    (hxz : LD x z) (hyz : LD y z) : HasRightLcm x y :=
  let ⟨m, hm, _⟩ := hasRLcmPred (fun _ ↦ True) (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ trivial)
    hxz hyz trivial trivial; ⟨m, hm⟩
private theorem isLeftGcdMul {M : CoxeterMatrix B} (c u v d : AM M)
    (hd : IsLeftGcd u v d) : IsLeftGcd (c * u) (c * v) (c * d) := by
  refine ⟨hd.1.mul_left c, hd.2.1.mul_left c, fun z hzu hzv ↦ ?_⟩
  obtain ⟨m, hm⟩ := hasRLcmDvd (leftDvd_mul_right c u) hzu
  have hmu := hm.2.2 _ (leftDvd_mul_right c u) hzu
  have hmv := hm.2.2 _ (leftDvd_mul_right c v) hzv
  rcases hm.1 with ⟨m', rfl⟩; exact leftDvd_trans hm.2.1
    ((hd.2.2 m' ((dvdMulLeftIff c m' u).mp hmu) ((dvdMulLeftIff c m' v).mp hmv)).mul_left c)
private theorem hasLeftGcdAm {M : CoxeterMatrix B} (x y : AM M) : HasLeftGcd x y := by
  generalize hx : wordLen M x = n; induction n using Nat.strong_induction_on generalizing x y with
  | ind n ihn =>
    by_cases hcom : ∃ i : B, LD (gen M i) x ∧ LD (gen M i) y
    · rcases hcom with ⟨i, ⟨x', rfl⟩, ⟨y', rfl⟩⟩
      have hlen : wordLen M x' < n := by rw [← hx, wordLen_mul, wordLen_gen]; omega
      obtain ⟨d', hd'⟩ := ihn _ hlen x' y' rfl; exact ⟨gen M i * d', isLeftGcdMul _ x' y' d' hd'⟩
    refine ⟨1, one_leftDvd x, one_leftDvd y, fun z hzx hzy ↦ ?_⟩
    by_cases hz1 : z = 1; · subst hz1; exact leftDvd_refl 1
    obtain ⟨i, hiz⟩ := genDvdNeOne hz1; exact False.elim (hcom ⟨i, leftDvd_trans hiz hzx,
      leftDvd_trans hiz hzy⟩)
private theorem existsMaxSimple {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (y : AM M) :
    ∃ u ∈ SE cs, LD u y ∧ ∀ v ∈ SE cs, LD v y → LD v u := by
  classical
  let P (k : ℕ) := ∃ u ∈ SE cs, LD u y ∧ wordLen M y - wordLen M u = k
  have hex : ∃ k, P k := ⟨wordLen M y, 1, one_mem_simpleElements cs, one_leftDvd y, by simp⟩
  obtain ⟨u, hu, huy, _⟩ := Nat.find_spec hex
  refine ⟨u, hu, huy, fun v hv hvy ↦ by_contra fun h ↦ ?_⟩
  obtain ⟨z', hz', ⟨q, hq⟩, hvz', ⟨r, hr⟩, _⟩ := bsSimpleJoin cs (l := wordLen M y + 1)
    (fun l' _ ↦ bsProp M l') (Nat.lt_succ_self _) hu hv huy hvy
    ((one_mul u).symm ▸ hu) ((one_mul v).symm ▸ hv)
  have hq_pos : 0 < wordLen M q := Nat.pos_of_ne_zero fun h0 ↦
    h (by rw [wordLen_eq_zero_iff.mp h0, mul_one] at hq; exact hq ▸ hvz')
  have hlt : wordLen M y - wordLen M z' < Nat.find hex := by
    have h1 := congrArg (wordLen M) hq; have h2 := congrArg (wordLen M) hr
    rw [wordLen_mul] at h1 h2; omega
  exact Nat.find_min hex hlt ⟨z', hz', ⟨r, hr⟩, rfl⟩
end PrivateBrieskornSaito

/-! ### Private Garside longest-element & Ore-embedding machinery -/

section PrivateGroupGarside
open ArtinMonoid OreLocalization
open Monoid (LeftDvd)
local notation "AM" => ArtinMonoid
local notation "AG" => ArtinGroup
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w₀ : W}
private lemma lenW0Conj (hw₀ : cs.IsLongest w₀) (w : W) :
    cs.length (w₀ * w * w₀) = cs.length w := by
  have h1 := hw₀.length_mul_add_length (w₀ * w); have h2 := hw₀.length_mul_left_add_length w; omega
private lemma slMulInv (hw₀ : cs.IsLongest w₀) (w : W) :
    simpleLift cs w * simpleLift cs (w⁻¹ * w₀) = simpleLift cs w₀ := by
  simpa only [mul_inv_cancel_left] using (simpleLift_mul_of_length_add (cs := cs) (u := w)
    (v := w⁻¹ * w₀) (by rw [mul_inv_cancel_left, ← hw₀.length_mul_add_length w⁻¹,
      cs.length_inv, add_comm])).symm
private lemma slInvMul (hw₀ : cs.IsLongest w₀) (w : W) :
    simpleLift cs (w₀ * w⁻¹) * simpleLift cs w = simpleLift cs w₀ := by
  simpa only [inv_mul_cancel_right] using (simpleLift_mul_of_length_add (cs := cs)
    (u := w₀ * w⁻¹) (v := w) (by rw [inv_mul_cancel_right,
      ← hw₀.length_mul_left_add_length w⁻¹, cs.length_inv])).symm
private lemma dvdSlW0 (hw₀ : cs.IsLongest w₀) {u : AM M} (hu : u ∈ SimpleElements cs) :
    LeftDvd u (simpleLift cs w₀) :=
  let ⟨w, hw⟩ := hu; hw ▸ ⟨simpleLift cs (w⁻¹ * w₀), (slMulInv hw₀ w).symm⟩
private theorem slW0Mul (hw₀ : cs.IsLongest w₀) (w : W) :
    simpleLift cs w₀ * simpleLift cs w = simpleLift cs (w₀ * w * w₀) * simpleLift cs w₀ := by
  have hex (i : B) : ∃ j : B, w₀ * cs.simple i * w₀ = cs.simple j :=
    cs.length_eq_one_iff.mp ((lenW0Conj hw₀ _).trans (cs.length_simple i))
  let τ (i : B) := (hex i).choose; have hτ (i : B) := (hex i).choose_spec
  have hgen (i : B) : simpleLift cs w₀ * gen M i = gen M (τ i) * simpleLift cs w₀ := by
    have h1 := slMulInv hw₀ (cs.simple (τ i)); have h2 := slInvMul hw₀ (cs.simple i)
    simp only [simpleLift_simple, cs.inv_simple] at h1 h2; nth_rw 1 [← h1]
    rw [mul_assoc, show cs.simple (τ i) * w₀ = w₀ * cs.simple i by
      rw [← hτ i, hw₀.mul_mul_cancel_right], h2]
  have hboth (ω : List B) : simpleLift cs w₀ * ofWord M ω =
      ofWord M (ω.map τ) * simpleLift cs w₀ ∧ cs.wordProd (ω.map τ) = w₀ * cs.wordProd ω * w₀ := by
    induction ω with
    | nil => exact ⟨by simp, by simp [hw₀.mul_self]⟩
    | cons i ω ih => refine ⟨by rw [ofWord_cons, ← mul_assoc, hgen i, mul_assoc, ih.1, ← mul_assoc,
        List.map_cons, ← ofWord_cons], by rw [List.map_cons, cs.wordProd_cons,
          cs.wordProd_cons, ih.2, ← hτ i]; simp only [mul_assoc, hw₀.mul_mul_cancel_left]⟩
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w; have hred : cs.IsReduced (ω.map τ) := by
    change cs.length _ = _; rw [(hboth ω).2, lenW0Conj hw₀, List.length_map, hω.eq]
  rw [simpleLift_wordProd_of_isReduced hω, (hboth ω).1, ← simpleLift_wordProd_of_isReduced hred,
    (hboth ω).2]
private lemma commSlSq (hw₀ : cs.IsLongest w₀) (x : AM M) :
    Commute (simpleLift cs w₀ ^ 2) x := by
  induction x using gen_induction_on with
  | one => exact Commute.one_right _ | mul _ _ hx hy => exact hx.mul_right hy
  | gen i =>
    rw [commute_iff_eq, sq, ← simpleLift_simple cs i, mul_assoc, slW0Mul hw₀, ← mul_assoc,
      slW0Mul hw₀, ← mul_assoc w₀, hw₀.mul_mul_cancel_left, hw₀.mul_mul_cancel_right, mul_assoc]
private theorem toAGInj (hw₀ : cs.IsLongest w₀) : Function.Injective (toArtinGroup M) := by
  let c := simpleLift cs w₀ ^ 2; let S := Submonoid.powers c
  let _ : OreSet S :=
    { ore_right_cancel := fun _ _ s h ↦ ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]
        exact reverseSymm_injective M (amMulLeftCancel (x := reverseSymm M s.1)
          (by rw [← reverseSymm_mul, ← reverseSymm_mul]; exact congrArg (reverseSymm M) h))⟩,
      oreNum := fun r _ ↦ r, oreDenom := fun _ s ↦ s,
      ore_eq := fun r s ↦ by
        rcases s.2 with ⟨n, hn⟩; change (s : AM M) * r = r * _
        rw [← hn]; exact ((commSlSq hw₀ r).pow_left n).eq }
  let ν : AM M →* OreLocalization S (AM M) := numeratorHom
  have hν_inj : Function.Injective ν := fun x y hxy ↦ by
    rcases oreDiv_eq_iff.mp hxy with ⟨u, v, huv, hu1⟩
    simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one, mul_one] at huv hu1
    exact (amMulLeftCancel (hu1 ▸ huv)).symm
  let sc : S := ⟨c, Submonoid.mem_powers c⟩; have hunit (i : B) : IsUnit (ν (gen M i)) := by
    rcases dvdSlW0 hw₀ (gen_mem_simpleElements cs i) with ⟨q, hq⟩
    obtain ⟨p, hp⟩ : Monoid.RightDvd (simpleLift cs w₀) (gen M i) := ⟨simpleLift cs
      (w₀ * (cs.simple i)⁻¹), by rw [← simpleLift_simple cs i]; exact (slInvMul hw₀ _).symm⟩
    let b := ν (q * simpleLift cs w₀) * oreDiv (1 : AM M) sc
    let d := oreDiv (1 : AM M) sc * ν (simpleLift cs w₀ * p)
    have hab : ν (gen M i) * b = 1 := by
      rw [← mul_assoc, ← map_mul, show gen M i * (q * simpleLift cs w₀) = c by
        rw [← mul_assoc, ← hq, ← sq], numeratorHom_apply]; exact OreLocalization.mul_inv sc 1
    have hda : d * ν (gen M i) = 1 := by
      rw [mul_assoc, ← map_mul, show (simpleLift cs w₀ * p) * gen M i = c by
        rw [mul_assoc, ← hp, ← sq], numeratorHom_apply]; exact OreLocalization.mul_inv 1 sc
    exact ⟨⟨ν (gen M i), b, hab,
      (by rw [← mul_one d, ← hab, ← mul_assoc, hda, one_mul] : d = b) ▸ hda⟩, rfl⟩
  let f : B → (OreLocalization S (AM M))ˣ := fun i ↦ (hunit i).unit
  have hbraid (i j : B) : ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod := Units.ext <| by
    have hmap (w : List B) : (((w.map f).prod : (OreLocalization S (AM M))ˣ) :
        OreLocalization S (AM M)) = ν ((w.map (gen M)).prod) := by
      rw [← Units.coeHom_apply, map_list_prod, List.map_map, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun k _ ↦ (hunit k).unit_spec)
    rw [hmap, hmap, prod_map_gen_braidWord]
  let ψ := (Units.coeHom _).comp (ArtinGroup.lift M f hbraid)
  exact Function.Injective.of_comp (f := ψ) (by
    rwa [← MonoidHom.coe_comp, show ψ.comp (toArtinGroup M) = ν from hom_ext fun i ↦ by
      simp only [ψ, MonoidHom.coe_comp, Function.comp_apply, toArtinGroup_gen, Units.coeHom_apply,
        ArtinGroup.lift_gen]; exact (hunit i).unit_spec])
private lemma eqW0OfDesc {a : W} (hw₀ : cs.IsLongest w₀)
    (h : ∀ i : B, cs.IsLeftDescent w₀ i → cs.IsRightDescent a i) : a = w₀ := by
  suffices hinv : a⁻¹ * w₀ = 1 from (mul_left_cancel (hinv.trans (inv_mul_cancel a).symm)).symm
  by_contra hne; obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
  have hlt := cs.isLeftDescent_iff.mp hi; have h1 := hw₀.length_mul_add_length a⁻¹
  rw [cs.length_inv] at h1; have h2 := hw₀.length_mul_add_length (cs.simple i * a⁻¹)
  rw [mul_assoc, ← cs.length_inv (cs.simple i * a⁻¹), mul_inv_rev, inv_inv, cs.inv_simple] at h2
  have hrd := cs.isRightDescent_iff.mp (h i (hw₀.isLeftDescent i)); omega
private lemma agCommSlSq (hw₀ : cs.IsLongest w₀) (g : AG M) :
    Commute (toArtinGroup M (simpleLift cs w₀) ^ 2) g := by
  induction g using ArtinGroup.gen_induction_on with
  | one => exact Commute.one_right _ | mul _ _ hx hy => exact hx.mul_right hy
  | inv _ hx => exact hx.inv_right | gen i =>
    rw [commute_iff_eq, ← toArtinGroup_gen M i, ← map_pow, ← map_mul, ← map_mul,
      (commSlSq hw₀ _).eq]
private theorem existsSlPowMul (hw₀ : cs.IsLongest w₀) (g : AG M) :
    ∃ (m : ℕ) (x : AM M), (toArtinGroup M (simpleLift cs w₀ ^ 2)) ^ m * g = toArtinGroup M x := by
  let Δ := simpleLift cs w₀
  let P (h : AG M) := ∃ (m : ℕ) (x : AM M), (toArtinGroup M (Δ ^ 2)) ^ m * h = toArtinGroup M x
  have hcomm (h : AG M) : Commute (toArtinGroup M (Δ ^ 2)) h := by
    simpa only [map_pow] using agCommSlSq hw₀ h
  have hmul {a b : AG M} (ha : P a) (hb : P b) : P (a * b) := by
    rcases ha with ⟨m₁, x₁, hx₁⟩; rcases hb with ⟨m₂, x₂, hx₂⟩
    exact ⟨m₁ + m₂, x₁ * x₂, by rw [pow_add, mul_assoc _ _ (a * b), ← mul_assoc _ a,
      ((hcomm a).pow_left m₂).eq, mul_assoc a, ← mul_assoc, hx₁, hx₂, map_mul]⟩
  suffices H : P g ∧ P g⁻¹ from H.1; induction g using ArtinGroup.gen_induction_on with
  | one => exact ⟨⟨0, 1, by simp⟩, ⟨0, 1, by simp⟩⟩
  | mul g₁ g₂ ha hb => exact ⟨hmul ha.1 hb.1, mul_inv_rev g₁ g₂ ▸ hmul hb.2 ha.2⟩
  | inv g₁ ha => exact ⟨ha.2, (inv_inv g₁).symm ▸ ha.1⟩
  | gen i =>
    rcases dvdSlW0 hw₀ (gen_mem_simpleElements cs i) with ⟨q, hq⟩
    have h2 : toArtinGroup M (Δ ^ 2) = ArtinGroup.gen M i * toArtinGroup M (q * Δ) := by
      dsimp only [Δ]; rw [sq]; nth_rw 1 [hq]
      rw [map_mul, map_mul, toArtinGroup_gen, mul_assoc, ← map_mul]
    exact ⟨⟨0, gen M i, by simp⟩, ⟨1, q * Δ,
      by rw [pow_one, (hcomm (ArtinGroup.gen M i)⁻¹).eq, h2, inv_mul_cancel_left]⟩⟩
end PrivateGroupGarside

/-! ### Part 1: Fundamental element $\Delta_S$ and the Deligne–Brieskorn–Saito center -/

section DeligneCenter
open ArtinMonoid (simpleLift wordLen reverseSymm toArtinGroup gen_mem_simpleElements
  gen_leftDvd_iff_isLeftDescent simpleLift_toCoxeterGroup_of_mem leftDvd_reverseSymm_iff
  reverseSymm_gen exponentSum_toArtinGroup wordLen_pow simpleLift_one simpleLift_simple
  toCoxeterGroup_simpleLift reverseSymm_simpleLift toCoxeterGroup_toArtinGroup)
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
/-- Group-level Matsumoto lift $W \to A(M)$. -/
noncomputable def matsumotoLift (cs : CoxeterSystem M W) (w : W) : ArtinGroup M :=
  toArtinGroup M (simpleLift cs w)
/-- Definitional formula for `matsumotoLift cs w`. -/
theorem matsumotoLift_def (cs : CoxeterSystem M W) (w : W) :
    matsumotoLift cs w = ArtinMonoid.toArtinGroup M (ArtinMonoid.simpleLift cs w) := by rfl
/-- `matsumotoLift` sends `cs.simple i` to `ArtinGroup.gen M i`. -/
@[simp, grind =] theorem matsumotoLift_simple (cs : CoxeterSystem M W) (i : B) :
    matsumotoLift cs (cs.simple i) = ArtinGroup.gen M i := by
  rw [matsumotoLift_def, simpleLift_simple, ArtinMonoid.toArtinGroup_gen]
/-- Projecting `matsumotoLift cs w` to `W` recovers `w`. -/
@[simp, grind =] theorem toCoxeterGroup_matsumotoLift (cs : CoxeterSystem M W) (w : W) :
    ArtinGroup.toCoxeterGroup cs (matsumotoLift cs w) = w := by
  rw [matsumotoLift_def, toCoxeterGroup_toArtinGroup, toCoxeterGroup_simpleLift]
/-- Deligne's fundamental element $\Delta_S \in B^+(M)$ of a finite Coxeter system. -/
noncomputable def deligneDeltaMonoid [Finite W] (cs : CoxeterSystem M W) :
    ArtinMonoid M := simpleLift cs (longestElement cs)
/-- Definitional formula for `deligneDeltaMonoid cs`. -/
theorem deligneDeltaMonoid_def [Finite W] (cs : CoxeterSystem M W) :
    deligneDeltaMonoid cs = ArtinMonoid.simpleLift cs (longestElement cs) := by rfl
/-- Deligne's fundamental element $\Delta_S \in A(M)$ in the spherical Artin–Tits group. -/
noncomputable def deligneDelta [Finite W] (cs : CoxeterSystem M W) : ArtinGroup M :=
  toArtinGroup M (deligneDeltaMonoid cs)
/-- Definitional formula for `deligneDelta cs`. -/
theorem deligneDelta_def [Finite W] (cs : CoxeterSystem M W) :
    deligneDelta cs = ArtinMonoid.toArtinGroup M (deligneDeltaMonoid cs) := by rfl
/-- Projecting `deligneDelta cs` to `W` recovers `longestElement cs`. -/
@[simp, grind =] theorem toCoxeterGroup_deligneDelta [Finite W] (cs : CoxeterSystem M W) :
    ArtinGroup.toCoxeterGroup cs (deligneDelta cs) = longestElement cs :=
  toCoxeterGroup_matsumotoLift cs (longestElement cs)
private lemma revDeltaM [Finite W] (cs : CoxeterSystem M W) :
    reverseSymm M (deligneDeltaMonoid cs) = deligneDeltaMonoid cs := by
  rw [deligneDeltaMonoid_def, reverseSymm_simpleLift, inv_longestElement]
/-- Positive word length of `deligneDeltaMonoid cs` equals `cs.length (longestElement cs)`. -/
@[simp, grind =] theorem wordLen_deligneDeltaMonoid [Finite W] (cs : CoxeterSystem M W) :
    ArtinMonoid.wordLen M (deligneDeltaMonoid cs) = cs.length (longestElement cs) :=
  ArtinMonoid.wordLen_simpleLift cs (longestElement cs)
/-- `deligneDeltaMonoid cs` is the right LCM of `Set.range (ArtinMonoid.gen M)`. -/
theorem deligneDeltaMonoid_isRightLcmSet_range_gen [Finite W] (cs : CoxeterSystem M W) :
    Monoid.IsRightLcmSet (Set.range (ArtinMonoid.gen M)) (deligneDeltaMonoid cs) := by
  rw [Monoid.isRightLcmSet_iff]; have hw₀ := isLongest_longestElement cs
  refine ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ dvdSlW0 hw₀ (gen_mem_simpleElements cs i), fun z hz ↦ ?_⟩
  obtain ⟨u, hu_s, huy, hmax⟩ := existsMaxSimple cs z
  have hinv := eqW0OfDesc hw₀ fun i _ ↦ cs.isRightDescent_inv_iff.mpr
    ((gen_leftDvd_iff_isLeftDescent hu_s i).mp
      (hmax _ (gen_mem_simpleElements cs i) (hz _ ⟨i, rfl⟩)))
  exact (by rw [← simpleLift_toCoxeterGroup_of_mem hu_s,
    ← inv_inv (ArtinMonoid.toCoxeterGroup cs u), hinv, inv_longestElement,
    deligneDeltaMonoid_def] : u = deligneDeltaMonoid cs) ▸ huy
/-- `deligneDeltaMonoid cs` is the left LCM of `Set.range (ArtinMonoid.gen M)`. -/
theorem deligneDeltaMonoid_isLeftLcmSet_range_gen [Finite W] (cs : CoxeterSystem M W) :
    Monoid.IsLeftLcmSet (Set.range (ArtinMonoid.gen M)) (deligneDeltaMonoid cs) := by
  have hr := (Monoid.isRightLcmSet_iff _ _).mp (deligneDeltaMonoid_isRightLcmSet_range_gen cs)
  rw [Monoid.isLeftLcmSet_iff]; refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; rw [← leftDvd_reverseSymm_iff, revDeltaM, reverseSymm_gen]
    exact hr.1 _ ⟨i, rfl⟩
  · rw [← leftDvd_reverseSymm_iff, revDeltaM]; refine hr.2 _ fun _ ⟨i, hi⟩ ↦ ?_; subst hi
    rw [← reverseSymm_gen M i, leftDvd_reverseSymm_iff]; exact hz _ ⟨i, rfl⟩
/-- Monoid-level Garside conjugation involution by `deligneDeltaMonoid cs`. -/
theorem deligneDeltaMonoid_mul_simpleLift [Finite W] (cs : CoxeterSystem M W) (w : W) :
    deligneDeltaMonoid cs * ArtinMonoid.simpleLift cs w =
      ArtinMonoid.simpleLift cs (longestElement cs * w * longestElement cs) *
        deligneDeltaMonoid cs := slW0Mul (isLongest_longestElement cs) w
/-- Group-level Garside conjugation involution by `deligneDelta cs`. -/
theorem deligneDelta_mul_matsumotoLift [Finite W] (cs : CoxeterSystem M W) (w : W) :
    deligneDelta cs * matsumotoLift cs w =
      matsumotoLift cs (longestElement cs * w * longestElement cs) * deligneDelta cs := by
  simp only [deligneDelta_def, matsumotoLift_def, ← map_mul]
  exact congrArg (toArtinGroup M) (deligneDeltaMonoid_mul_simpleLift cs w)
/-- `deligneDelta cs` is central in `ArtinGroup M` iff `longestElement cs` is central in `W`. -/
theorem deligneDelta_mem_center_iff [Finite W] (cs : CoxeterSystem M W) :
    deligneDelta cs ∈ Subgroup.center (ArtinGroup M) ↔ longestElement cs ∈ Subgroup.center W := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]; refine ⟨fun h u ↦ ?_, fun hw g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := ArtinGroup.toCoxeterGroup_surjective cs u
    have hmap := congrArg (ArtinGroup.toCoxeterGroup cs) (h g)
    rwa [map_mul, map_mul, toCoxeterGroup_deligneDelta cs] at hmap
  · induction g using ArtinGroup.gen_induction_on with
    | one => simp | mul _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | inv a ha => rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_assoc, mul_inv_cancel, mul_one]
    | gen i =>
      have hinter := deligneDelta_mul_matsumotoLift cs (cs.simple i)
      rwa [matsumotoLift_simple, show longestElement cs * cs.simple i * longestElement cs =
        cs.simple i by rw [← hw (cs.simple i), mul_assoc, longestElement_mul_self, mul_one],
        matsumotoLift_simple, eq_comm] at hinter
/-- The square `deligneDelta cs ^ 2` always lies in `Subgroup.center (ArtinGroup M)`. -/
theorem deligneDelta_sq_mem_center [Finite W] (cs : CoxeterSystem M W) :
    deligneDelta cs ^ 2 ∈ Subgroup.center (ArtinGroup M) :=
  Subgroup.mem_center_iff.mpr fun g ↦ ((agCommSlSq (isLongest_longestElement cs) g).symm).eq
/-- When `B` is nonempty, `deligneDelta cs ^ 2` has infinite order (`orderOf = 0`). -/
theorem orderOf_deligneDelta_sq [Finite W] [Nonempty B] (cs : CoxeterSystem M W) :
    orderOf (deligneDelta cs ^ 2) = 0 := by
  refine orderOf_eq_zero_iff'.mpr fun k hk hpow ↦ ?_; obtain ⟨i₀⟩ := ‹Nonempty B›
  have hlen_pos : 0 < wordLen M (deligneDeltaMonoid cs) := by
    have hle := (isLongest_longestElement cs).length_le (cs.simple i₀)
    rw [cs.length_simple] at hle; rw [wordLen_deligneDeltaMonoid]; omega
  rw [deligneDelta_def, ← pow_mul, ← map_pow] at hpow
  have hexp := congrArg (fun x ↦ Multiplicative.toAdd (ArtinGroup.exponentSum M x)) hpow
  rw [exponentSum_toArtinGroup, map_one, toAdd_one, toAdd_ofAdd, wordLen_pow, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_ofNat] at hexp
  simp only [mul_eq_zero, Nat.cast_eq_zero, OfNat.ofNat_ne_zero, false_or] at hexp; omega
/-- When `B` is nonempty, `Subgroup.zpowers (deligneDelta cs ^ 2)` is infinite. -/
theorem infinite_zpowers_deligneDelta_sq [Finite W] [Nonempty B] (cs : CoxeterSystem M W) :
    Infinite (Subgroup.zpowers (deligneDelta cs ^ 2)) :=
  have hnotfin : ¬ IsOfFinOrder (deligneDelta cs ^ 2) :=
    fun h ↦ h.orderOf_pos.ne' (orderOf_deligneDelta_sq cs)
  Infinite.of_injective (fun n : ℤ ↦ ⟨(deligneDelta cs ^ 2) ^ n, n, rfl⟩)
    fun _ _ h ↦ injective_zpow_iff_not_isOfFinOrder.mpr hnotfin (congrArg Subtype.val h)

/-- **Deligne–Brieskorn–Saito center theorem for spherical Artin–Tits groups**. -/
theorem sphericalArtin_deligneDelta_centralPower [Finite W] (cs : CoxeterSystem M W) :
    Monoid.IsRightLcmSet (Set.range (ArtinMonoid.gen M)) (deligneDeltaMonoid cs) ∧
      Monoid.IsLeftLcmSet (Set.range (ArtinMonoid.gen M)) (deligneDeltaMonoid cs) ∧
      (∀ w : W, deligneDeltaMonoid cs * ArtinMonoid.simpleLift cs w =
        ArtinMonoid.simpleLift cs (longestElement cs * w * longestElement cs) *
          deligneDeltaMonoid cs) ∧
      (deligneDelta cs ∈ Subgroup.center (ArtinGroup M) ↔ longestElement cs ∈ Subgroup.center W) ∧
      deligneDelta cs ^ 2 ∈ Subgroup.center (ArtinGroup M) ∧
      (Nonempty B → orderOf (deligneDelta cs ^ 2) = 0 ∧
        Infinite (Subgroup.zpowers (deligneDelta cs ^ 2))) :=
  ⟨deligneDeltaMonoid_isRightLcmSet_range_gen cs, deligneDeltaMonoid_isLeftLcmSet_range_gen cs,
   deligneDeltaMonoid_mul_simpleLift cs, deligneDelta_mem_center_iff cs,
   deligneDelta_sq_mem_center cs,
   fun _ ↦ ⟨orderOf_deligneDelta_sq cs, infinite_zpowers_deligneDelta_sq cs⟩⟩
/-- Witness in type $A_1$: `deligneDelta` is central in `ArtinGroup (CoxeterMatrix.A 1)`. -/
theorem deligneDelta_mem_center_A1 :
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A 1) W),
      deligneDelta cs ∈ Subgroup.center (ArtinGroup (CoxeterMatrix.A 1)) := by
  refine ⟨Equiv.Perm (Fin 2), inferInstance, inferInstance, permCoxeterSystem 2, ?_⟩
  rw [deligneDelta_mem_center_iff, Subgroup.mem_center_iff]
  exact fun g ↦ (by decide : ∀ x y : Equiv.Perm (Fin 2), x * y = y * x) g _
/-- Witness in type $A_2$: `deligneDelta` is not central, whereas `deligneDelta ^ 2` is central
and has infinite order (`orderOf = 0`). -/
theorem deligneDelta_A2_witness :
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A 2) W),
      deligneDelta cs ∉ Subgroup.center (ArtinGroup (CoxeterMatrix.A 2)) ∧
      deligneDelta cs ^ 2 ∈ Subgroup.center (ArtinGroup (CoxeterMatrix.A 2)) ∧
      orderOf (deligneDelta cs ^ 2) = 0 := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, permCoxeterSystem 3, ?_,
    deligneDelta_sq_mem_center (permCoxeterSystem 3),
    orderOf_deligneDelta_sq (permCoxeterSystem 3)⟩
  rw [deligneDelta_mem_center_iff]; intro hc
  have hw1 : longestElement (permCoxeterSystem 3) = 1 :=
    (by decide : ∀ z : Equiv.Perm (Fin 3), z ∈ Subgroup.center (Equiv.Perm (Fin 3)) → z = 1) _ hc
  have hlen := (isLongest_longestElement (permCoxeterSystem 3)).length_le
    ((permCoxeterSystem 3).simple (0 : Fin 2))
  rw [hw1, (permCoxeterSystem 3).length_one, (permCoxeterSystem 3).length_simple] at hlen; omega
/-- Rank-zero sharpness witness: when `B` is empty, `deligneDelta cs = 1` and
`orderOf (deligneDelta cs ^ 2) = 1`. -/
theorem deligneDelta_isEmpty_sharpness [Finite W] [IsEmpty B] (cs : CoxeterSystem M W) :
    deligneDelta cs = 1 ∧ orderOf (deligneDelta cs ^ 2) = 1 := by
  have : Subsingleton W := cs.subsingleton_of_isEmpty
  have hΔ : deligneDelta cs = 1 := by
    rw [deligneDelta_def, deligneDeltaMonoid_def, Subsingleton.elim (longestElement cs) 1,
      simpleLift_one, map_one]
  exact ⟨hΔ, by rw [hΔ, one_pow, orderOf_one]⟩
end DeligneCenter

/-! ### Part 2: Torsion-freeness via Garside lattice infimum -/

section TorsionFreeGarside
open ArtinMonoid (simpleLift toArtinGroup hasNoNontrivialUnit exponentSum_toArtinGroup
  wordLen_eq_zero_iff)
open ArtinGroup (exponentSum_gen toCoxeterGroup_gen)
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
/-- Left divisibility relation in `ArtinGroup M` induced by `ArtinMonoid M`. -/
@[expose] def LeftGroupDvd (M : CoxeterMatrix B) (g h : ArtinGroup M) : Prop :=
  ∃ m : ArtinMonoid M, h = g * ArtinMonoid.toArtinGroup M m
/-- Definitional formula for `LeftGroupDvd M g h`. -/
theorem leftGroupDvd_def (M : CoxeterMatrix B) (g h : ArtinGroup M) :
    LeftGroupDvd M g h = (∃ m : ArtinMonoid M, h = g * ArtinMonoid.toArtinGroup M m) := rfl
/-- Characterization of `LeftGroupDvd M g h`. -/
theorem leftGroupDvd_iff (M : CoxeterMatrix B) (g h : ArtinGroup M) :
    LeftGroupDvd M g h ↔ ∃ m : ArtinMonoid M, h = g * ArtinMonoid.toArtinGroup M m := Iff.rfl
/-- `LeftGroupDvd M` is reflexive. -/
theorem leftGroupDvd_refl (M : CoxeterMatrix B) (g : ArtinGroup M) :
    LeftGroupDvd M g g := ⟨1, by simp⟩
/-- `LeftGroupDvd M` is transitive. -/
theorem leftGroupDvd_trans {M : CoxeterMatrix B} {g h k : ArtinGroup M}
    (hgh : LeftGroupDvd M g h) (hhk : LeftGroupDvd M h k) : LeftGroupDvd M g k := by
  rcases hgh with ⟨m₁, rfl⟩; rcases hhk with ⟨m₂, rfl⟩; exact ⟨m₁ * m₂, by rw [map_mul, mul_assoc]⟩
/-- Left multiplication in `ArtinGroup M` preserves and reflects `LeftGroupDvd M`. -/
@[simp, grind =] theorem leftGroupDvd_mul_left_iff (M : CoxeterMatrix B) (a g h : ArtinGroup M) :
    LeftGroupDvd M (a * g) (a * h) ↔ LeftGroupDvd M g h :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, mul_left_cancel (a := a) (by rw [← mul_assoc, ← hm])⟩,
   fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm, mul_assoc]⟩⟩
/-- Whenever `ArtinMonoid.toArtinGroup M` is injective, `LeftGroupDvd M` is antisymmetric. -/
theorem leftGroupDvd_antisymm_of_injective {M : CoxeterMatrix B}
    (hinj : Function.Injective (ArtinMonoid.toArtinGroup M))
    {g h : ArtinGroup M} (hgh : LeftGroupDvd M g h) (hhg : LeftGroupDvd M h g) : g = h := by
  rcases hgh with ⟨m₁, rfl⟩; rcases hhg with ⟨m₂, hm₂⟩
  have h1 : toArtinGroup M (m₁ * m₂) = toArtinGroup M 1 :=
    mul_left_cancel (a := g) (by rw [map_mul, ← mul_assoc, ← hm₂, map_one, mul_one])
  rw [(hasNoNontrivialUnit M).eq_one_left (hinj h1), map_one, mul_one]
/-- Partial order on `ArtinGroup M` defined by `LeftGroupDvd M` for a finite Coxeter system. -/
@[instance_reducible]
noncomputable def leftGroupPartialOrder [Finite W] (cs : CoxeterSystem M W) :
    PartialOrder (ArtinGroup M) :=
  { le := LeftGroupDvd M, le_refl := leftGroupDvd_refl M, le_trans _ _ _ := leftGroupDvd_trans,
    le_antisymm _ _ := leftGroupDvd_antisymm_of_injective (toAGInj (isLongest_longestElement cs)) }
/-- Definitional unfolding of `(leftGroupPartialOrder cs).le`. -/
theorem leftGroupPartialOrder_le [Finite W] (cs : CoxeterSystem M W) :
    (leftGroupPartialOrder cs).le = LeftGroupDvd M := by rfl
/-- Comparison under `leftGroupPartialOrder cs` is `LeftGroupDvd M`. -/
theorem leftGroupPartialOrder_le_iff [Finite W] (cs : CoxeterSystem M W)
    (g h : ArtinGroup M) :
    (leftGroupPartialOrder cs).le g h ↔ LeftGroupDvd M g h := by rfl
/-- Left multiplication preserves binary left GCDs in `ArtinMonoid M`. -/
theorem isLeftGcd_mul_left {M : CoxeterMatrix B} (c u v d : ArtinMonoid M)
    (hd : Monoid.IsLeftGcd u v d) : Monoid.IsLeftGcd (c * u) (c * v) (c * d) :=
  isLeftGcdMul c u v d hd
private lemma leftGroupDvd_toArtinGroup_iff [Finite W] (cs : CoxeterSystem M W)
    (a b : ArtinMonoid M) :
    LeftGroupDvd M (toArtinGroup M a) (toArtinGroup M b) ↔ Monoid.LeftDvd a b :=
  let hinj := toAGInj (isLongest_longestElement cs)
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, hinj (by rw [hm, map_mul])⟩, fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm, map_mul]⟩⟩
private theorem exists_leftGroupInf [Finite W] (cs : CoxeterSystem M W) (x y : ArtinGroup M) :
    ∃ d : ArtinGroup M, LeftGroupDvd M d x ∧ LeftGroupDvd M d y ∧
      ∀ z : ArtinGroup M, LeftGroupDvd M z x → LeftGroupDvd M z y → LeftGroupDvd M z d := by
  have hw₀ := isLongest_longestElement cs; let c := simpleLift cs (longestElement cs) ^ 2
  obtain ⟨m₁, x', hx'⟩ := existsSlPowMul hw₀ x; obtain ⟨m₂, y', hy'⟩ := existsSlPowMul hw₀ y
  have hcomm : Commute (toArtinGroup M c) x := by simpa only [c, map_pow] using agCommSlSq hw₀ x
  let cm := toArtinGroup M (c ^ (m₁ + m₂))
  have hcx : cm * x = toArtinGroup M (c ^ m₂ * x') := by
    dsimp only [cm]; rw [map_pow, pow_add, mul_assoc, (hcomm.pow_left m₂).eq, ← mul_assoc, hx',
      ← map_pow, ← map_mul, ((commSlSq hw₀ x').pow_left m₂).eq]
  have hcy : cm * y = toArtinGroup M (c ^ m₁ * y') := by
    dsimp only [cm]; rw [map_pow, pow_add, mul_assoc, hy', ← map_pow, ← map_mul]
  obtain ⟨d₀, hd₀⟩ := hasLeftGcdAm (c ^ m₂ * x') (c ^ m₁ * y')
  refine ⟨cm⁻¹ * toArtinGroup M d₀,
    by rw [← leftGroupDvd_mul_left_iff M cm, mul_inv_cancel_left, hcx]
       exact (leftGroupDvd_toArtinGroup_iff cs d₀ _).mpr hd₀.1,
    by rw [← leftGroupDvd_mul_left_iff M cm, mul_inv_cancel_left, hcy]
       exact (leftGroupDvd_toArtinGroup_iff cs d₀ _).mpr hd₀.2.1, fun z hzx hzy ↦ ?_⟩
  rw [← leftGroupDvd_mul_left_iff M cm, mul_inv_cancel_left]
  obtain ⟨m, z', hzm⟩ := existsSlPowMul hw₀ (cm * z)
  have hsub {a : ArtinGroup M} {u : ArtinMonoid M} (ha : cm * a = toArtinGroup M u)
      (hza : LeftGroupDvd M z a) : Monoid.LeftDvd z' (c ^ m * u) := by
    rwa [← leftGroupDvd_toArtinGroup_iff cs, map_mul, map_pow, ← hzm, ← ha,
      leftGroupDvd_mul_left_iff, leftGroupDvd_mul_left_iff]
  have hzd' := (isLeftGcd_mul_left (c ^ m) _ _ d₀ hd₀).2.2 z' (hsub hcx hzx) (hsub hcy hzy)
  rw [← leftGroupDvd_toArtinGroup_iff cs, map_mul, map_pow, ← hzm] at hzd'
  exact (leftGroupDvd_mul_left_iff M (toArtinGroup M c ^ m) _ _).mp hzd'
/-- Binary greatest lower bound under `LeftGroupDvd M` in a spherical Artin–Tits group. -/
noncomputable def leftGroupInf [Finite W] (cs : CoxeterSystem M W) (x y : ArtinGroup M) :
    ArtinGroup M := (exists_leftGroupInf cs x y).choose
/-- `leftGroupInf cs x y` left-divides `x`. -/
theorem leftGroupInf_le_left [Finite W] (cs : CoxeterSystem M W) (x y : ArtinGroup M) :
    LeftGroupDvd M (leftGroupInf cs x y) x := (exists_leftGroupInf cs x y).choose_spec.1
/-- `leftGroupInf cs x y` left-divides `y`. -/
theorem leftGroupInf_le_right [Finite W] (cs : CoxeterSystem M W) (x y : ArtinGroup M) :
    LeftGroupDvd M (leftGroupInf cs x y) y := (exists_leftGroupInf cs x y).choose_spec.2.1
/-- `leftGroupInf cs x y` is the greatest lower bound under `LeftGroupDvd M`. -/
theorem le_leftGroupInf [Finite W] (cs : CoxeterSystem M W) {x y z : ArtinGroup M}
    (hzx : LeftGroupDvd M z x) (hzy : LeftGroupDvd M z y) :
    LeftGroupDvd M z (leftGroupInf cs x y) := (exists_leftGroupInf cs x y).choose_spec.2.2 z hzx hzy
/-- Universal characterization of `leftGroupInf cs x y = d`. -/
theorem leftGroupInf_eq_iff [Finite W] (cs : CoxeterSystem M W) (x y d : ArtinGroup M) :
    leftGroupInf cs x y = d ↔ LeftGroupDvd M d x ∧ LeftGroupDvd M d y ∧
      ∀ z : ArtinGroup M, LeftGroupDvd M z x → LeftGroupDvd M z y → LeftGroupDvd M z d := by
  refine ⟨fun h ↦ h ▸ ⟨leftGroupInf_le_left cs x y, leftGroupInf_le_right cs x y,
      fun _ hzx hzy ↦ le_leftGroupInf cs hzx hzy⟩, fun ⟨hdx, hdy, hglb⟩ ↦ ?_⟩
  exact leftGroupDvd_antisymm_of_injective (toAGInj (isLongest_longestElement cs))
    (hglb _ (leftGroupInf_le_left cs x y) (leftGroupInf_le_right cs x y))
    (le_leftGroupInf cs hdx hdy)
private theorem exists_leftGroupFinsetInf [Finite W] (cs : CoxeterSystem M W)
    (S : Finset (ArtinGroup M)) (hS : S.Nonempty) : ∃ m : ArtinGroup M,
      (∀ x ∈ S, LeftGroupDvd M m x) ∧ ∀ z : ArtinGroup M, (∀ x ∈ S, LeftGroupDvd M z x) →
        LeftGroupDvd M z m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd rfl hS.ne_empty
  | @insert a S _ ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨m', hm'_le, hm'_glb⟩ := ih hs
      refine ⟨leftGroupInf cs a m', fun x hx ↦ ?_, fun z hz ↦ le_leftGroupInf cs
        (hz a (Finset.mem_insert_self a S)) (hm'_glb z fun x h ↦ hz x (Finset.mem_insert_of_mem h))⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS <;> [exact leftGroupInf_le_left cs x m';
        exact leftGroupDvd_trans (leftGroupInf_le_right cs a m') (hm'_le x hxS)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ leftGroupDvd_refl M a,
        fun _ hz ↦ hz a (Finset.mem_singleton_self a)⟩
/-- Infimum of a nonempty finite subset of `ArtinGroup M` under `LeftGroupDvd M`. -/
noncomputable def leftGroupFinsetInf [Finite W] (cs : CoxeterSystem M W)
    (S : Finset (ArtinGroup M)) (hS : S.Nonempty) : ArtinGroup M :=
  (exists_leftGroupFinsetInf cs S hS).choose
/-- `leftGroupFinsetInf cs S hS` is a lower bound of `S` under `LeftGroupDvd M`. -/
theorem leftGroupFinsetInf_le [Finite W] (cs : CoxeterSystem M W)
    {S : Finset (ArtinGroup M)} (hS : S.Nonempty) {x : ArtinGroup M} (hx : x ∈ S) :
    LeftGroupDvd M (leftGroupFinsetInf cs S hS) x :=
  (exists_leftGroupFinsetInf cs S hS).choose_spec.1 x hx
/-- `leftGroupFinsetInf cs S hS` is the greatest lower bound of `S` under `LeftGroupDvd M`. -/
theorem le_leftGroupFinsetInf [Finite W] (cs : CoxeterSystem M W)
    {S : Finset (ArtinGroup M)} (hS : S.Nonempty) {z : ArtinGroup M}
    (hz : ∀ x ∈ S, LeftGroupDvd M z x) : LeftGroupDvd M z (leftGroupFinsetInf cs S hS) :=
  (exists_leftGroupFinsetInf cs S hS).choose_spec.2 z hz
/-- Universal characterization of `leftGroupFinsetInf cs S hS = d`. -/
theorem leftGroupFinsetInf_eq_iff [Finite W] (cs : CoxeterSystem M W)
    (S : Finset (ArtinGroup M)) (hS : S.Nonempty) (d : ArtinGroup M) :
    leftGroupFinsetInf cs S hS = d ↔ (∀ x ∈ S, LeftGroupDvd M d x) ∧
      ∀ z : ArtinGroup M, (∀ x ∈ S, LeftGroupDvd M z x) → LeftGroupDvd M z d := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ leftGroupFinsetInf_le cs hS hx,
      fun _ hz ↦ le_leftGroupFinsetInf cs hS hz⟩, fun ⟨hd, hglb⟩ ↦ ?_⟩
  exact leftGroupDvd_antisymm_of_injective (toAGInj (isLongest_longestElement cs))
    (hglb _ fun _ hx ↦ leftGroupFinsetInf_le cs hS hx)
    (le_leftGroupFinsetInf cs hS hd)

/-- **Brieskorn–Saito / Garside torsion-freeness**: every spherical Artin–Tits group (`[Finite W]`)
is multiplicatively torsion-free (`IsMulTorsionFree (ArtinGroup M)`). -/
theorem sphericalArtin_torsionFree_garside [Finite W] (cs : CoxeterSystem M W) :
    IsMulTorsionFree (ArtinGroup M) := by
  classical
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg_ne hfin ↦ ?_
  obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let S : Finset (ArtinGroup M) := (Finset.range n).image (fun k ↦ g ^ k)
  have hin {j : ℕ} (hj : j < n) : g ^ j ∈ S :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hS : S.Nonempty := ⟨1, pow_zero g ▸ hin hn_pos⟩; let m := leftGroupFinsetInf cs S hS
  have hgm_le : LeftGroupDvd M (g * m) m := le_leftGroupFinsetInf cs hS fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
    obtain ⟨j, hj, hgj⟩ : ∃ j < n, g ^ k = g * g ^ j := by
      rcases k with _ | k'
      · exact ⟨n - 1, by omega, by rw [← pow_succ', Nat.sub_add_cancel hn_pos, hgn, pow_zero]⟩
      · exact ⟨k', by omega, pow_succ' g k'⟩
    rw [hgj, leftGroupDvd_mul_left_iff]; exact leftGroupFinsetInf_le cs hS (hin hj)
  have hm_le_gm : LeftGroupDvd M m (g * m) := by
    nth_rw 1 [← mul_inv_cancel_left g m]; rw [leftGroupDvd_mul_left_iff]
    refine le_leftGroupFinsetInf cs hS fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
    rw [← leftGroupDvd_mul_left_iff M g, mul_inv_cancel_left]
    by_cases hkn : k + 1 < n
    · exact leftGroupFinsetInf_le cs hS (pow_succ' g k ▸ hin hkn)
    · exact leftGroupFinsetInf_le cs hS (by
        rw [← pow_succ', show k + 1 = n by omega, hgn]; exact pow_zero g ▸ hin hn_pos)
  exact hg_ne (mul_right_cancel ((leftGroupDvd_antisymm_of_injective
    (toAGInj (isLongest_longestElement cs)) hgm_le hm_le_gm).trans (one_mul m).symm))
/-- Witness in type $A_2$: `ArtinGroup (CoxeterMatrix.A 2)` is torsion-free. -/
theorem artinGroup_A2_isMulTorsionFree : IsMulTorsionFree (ArtinGroup (CoxeterMatrix.A 2)) :=
  sphericalArtin_torsionFree_garside (permCoxeterSystem 3)
/-- Sharpness witness: the Coxeter quotient of type $A_2$ has 2-torsion. -/
theorem coxeter_A2_not_isMulTorsionFree :
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (_ : CoxeterSystem (CoxeterMatrix.A 2) W),
      ¬ IsMulTorsionFree W := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, permCoxeterSystem 3, ?_⟩
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  exact ⟨(permCoxeterSystem 3).simple (0 : Fin 2), (permCoxeterSystem 3).simple_ne_one 0,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, (permCoxeterSystem 3).simple_sq 0⟩⟩
/-- Sharpness witness for `LeftGroupDvd`: generators `0` and `1` of `ArtinGroup (A 2)` are
incomparable under `LeftGroupDvd`. -/
theorem leftGroupDvd_A2_incomparable :
    ¬ LeftGroupDvd (CoxeterMatrix.A 2)
        (ArtinGroup.gen (CoxeterMatrix.A 2) 0) (ArtinGroup.gen (CoxeterMatrix.A 2) 1) ∧
      ¬ LeftGroupDvd (CoxeterMatrix.A 2)
        (ArtinGroup.gen (CoxeterMatrix.A 2) 1) (ArtinGroup.gen (CoxeterMatrix.A 2) 0) := by
  have hne (a b : Fin 2) (hab : a ≠ b) : ¬ LeftGroupDvd (CoxeterMatrix.A 2)
      (ArtinGroup.gen (CoxeterMatrix.A 2) a) (ArtinGroup.gen (CoxeterMatrix.A 2) b) := by
    rintro ⟨m, hm⟩
    have hexp := congrArg (fun x ↦ Multiplicative.toAdd (ArtinGroup.exponentSum _ x)) hm
    rw [map_mul, exponentSum_gen, exponentSum_gen, exponentSum_toArtinGroup, toAdd_mul,
      toAdd_ofAdd, toAdd_ofAdd] at hexp
    rw [wordLen_eq_zero_iff.mp (by omega : ArtinMonoid.wordLen (CoxeterMatrix.A 2) m = 0),
      map_one, mul_one] at hm
    have hsimp := congrArg (ArtinGroup.toCoxeterGroup (permCoxeterSystem 3)) hm
    rw [toCoxeterGroup_gen, toCoxeterGroup_gen] at hsimp
    exact hab ((permCoxeterSystem 3).simple_injective hsimp.symm)
  exact ⟨hne 0 1 (by decide), hne 1 0 (by decide)⟩
end TorsionFreeGarside

/-! ### Part 3: Van der Lek and LCM-closed parabolic embeddings -/

section ParabolicEmbedding
open CoxeterSystem (BraidEquivalent IsBraidMove braidWord alternatingWord)
open Monoid (LeftDvd IsLeftGcd IsRightGcd IsRightLcm IsLeftLcm HasRightLcm)
open ArtinMonoid (ofWord wordLen reverseSymm toArtinGroup ofWord_surjective ofWord_eq_iff
  leftDvd_reverseSymm_iff reverseSymm_reverseSymm wordLen_eq_zero_iff wordLen_le_of_leftDvd
  wordLen_mul hasNoNontrivialUnit gen_def ofWord_append simpleLift)
open ArtinGroup (gen_braid gen_ne_one)
variable {B W : Type*} [Group W]
/-- Canonical monoid homomorphism $A_T^+ \to A_S^+$. -/
@[expose] def parabolicMonoidHom (M : CoxeterMatrix B) (T : Set B) :
    ArtinMonoid (M.restrict T) →* ArtinMonoid M :=
  ArtinMonoid.lift (M.restrict T) (fun i ↦ ArtinMonoid.gen M i.1) fun i j ↦ by
    rw [prod_map_braidWord_eq_iff_alternatingProd, CoxeterMatrix.restrict_apply]
    exact ArtinMonoid.alternatingProd_gen_eq M i.1 j.1
/-- Definitional expansion of `parabolicMonoidHom M T`. -/
theorem parabolicMonoidHom_def (M : CoxeterMatrix B) (T : Set B) :
    parabolicMonoidHom M T = ArtinMonoid.lift (M.restrict T)
      (fun i ↦ ArtinMonoid.gen M i.1) (fun i j ↦ by
        rw [prod_map_braidWord_eq_iff_alternatingProd, CoxeterMatrix.restrict_apply]
        exact ArtinMonoid.alternatingProd_gen_eq M i.1 j.1) := rfl
/-- Evaluating `parabolicMonoidHom M T` on a standard generator `gen _ i`. -/
@[simp, grind =] theorem parabolicMonoidHom_gen (M : CoxeterMatrix B) (T : Set B) (i : T) :
    parabolicMonoidHom M T (ArtinMonoid.gen (M.restrict T) i) = ArtinMonoid.gen M i.1 :=
  ArtinMonoid.lift_gen _ _ _ i
/-- Evaluating `parabolicMonoidHom M T` on a positive word `ofWord _ w`. -/
@[simp, grind =] theorem parabolicMonoidHom_ofWord (M : CoxeterMatrix B) (T : Set B)
    (w : List T) : parabolicMonoidHom M T (ArtinMonoid.ofWord (M.restrict T) w) =
      ArtinMonoid.ofWord M (w.map Subtype.val) := by
  simp only [parabolicMonoidHom, ArtinMonoid.lift_ofWord]
  rw [← ArtinMonoid.prod_map_gen, List.map_map]; rfl
/-- `parabolicMonoidHom M T` preserves positive word length. -/
@[simp, grind =] theorem wordLen_parabolicMonoidHom (M : CoxeterMatrix B) (T : Set B)
    (u : ArtinMonoid (M.restrict T)) : ArtinMonoid.wordLen M (parabolicMonoidHom M T u) =
      ArtinMonoid.wordLen (M.restrict T) u := by
  obtain ⟨w, rfl⟩ := ofWord_surjective _ u
  simp only [parabolicMonoidHom_ofWord, ArtinMonoid.wordLen_ofWord, List.length_map]
/-- Canonical group homomorphism $A_T \to A_S$. -/
@[expose] def parabolicGroupHom (M : CoxeterMatrix B) (T : Set B) :
    ArtinGroup (M.restrict T) →* ArtinGroup M :=
  ArtinGroup.lift (M.restrict T) (fun i ↦ ArtinGroup.gen M i.1) fun i j ↦ by
    rw [prod_map_braidWord_eq_iff_alternatingProd, CoxeterMatrix.restrict_apply,
      ← prod_map_braidWord_eq_iff_alternatingProd]
    exact ArtinGroup.prod_map_gen_braidWord M i.1 j.1
/-- Definitional expansion of `parabolicGroupHom M T`. -/
theorem parabolicGroupHom_def (M : CoxeterMatrix B) (T : Set B) :
    parabolicGroupHom M T = ArtinGroup.lift (M.restrict T)
      (fun i ↦ ArtinGroup.gen M i.1) (fun i j ↦ by
        rw [prod_map_braidWord_eq_iff_alternatingProd, CoxeterMatrix.restrict_apply,
          ← prod_map_braidWord_eq_iff_alternatingProd]
        exact ArtinGroup.prod_map_gen_braidWord M i.1 j.1) := rfl
/-- Evaluating `parabolicGroupHom M T` on a standard generator `ArtinGroup.gen _ i`. -/
@[simp, grind =] theorem parabolicGroupHom_gen (M : CoxeterMatrix B) (T : Set B) (i : T) :
    parabolicGroupHom M T (ArtinGroup.gen (M.restrict T) i) = ArtinGroup.gen M i.1 :=
  ArtinGroup.lift_gen _ _ _ i
/-- Compatibility of `parabolicMonoidHom` and `parabolicGroupHom` with `toArtinGroup`. -/
theorem parabolicGroupHom_comp_toArtinGroup (M : CoxeterMatrix B) (T : Set B) :
    (parabolicGroupHom M T).comp (ArtinMonoid.toArtinGroup (M.restrict T)) =
      (ArtinMonoid.toArtinGroup M).comp (parabolicMonoidHom M T) :=
  ArtinMonoid.hom_ext fun _ ↦ by simp
local notation "AM" => ArtinMonoid
private abbrev pmRng (M : CoxeterMatrix B) (T : Set B) := Set.range (parabolicMonoidHom M T)
private lemma pmapSubEq {T : Set B} {a b : List B} (ha : ∀ x ∈ a, x ∈ T)
    (hb : ∀ x ∈ b, x ∈ T) (hab : a = b) : a.pmap Subtype.mk ha = b.pmap Subtype.mk hb :=
  List.map_injective_iff.mpr Subtype.val_injective (by simpa [List.map_pmap, List.pmap_eq_map])
private lemma mapSubBw {M : CoxeterMatrix B} {T : Set B} (i j : T) :
    (braidWord (M.restrict T) i j).map Subtype.val = braidWord M i.1 j.1 := by
  rw [braidWord, CoxeterMatrix.restrict_apply]
  change (alternatingWord i j (M i.1 j.1)).map Subtype.val = alternatingWord i.1 j.1 (M i.1 j.1)
  generalize M i.1 j.1 = m; induction m generalizing i j with
  | zero => rfl
  | succ m ih => rw [CoxeterSystem.alternatingWord_succ', List.map_cons,
      apply_ite Subtype.val, ih i j, ← CoxeterSystem.alternatingWord_succ']
private lemma bmLift (M : CoxeterMatrix B) (T : Set B) {u v : List B} (h : IsBraidMove M u v)
    (hu : ∀ x ∈ u, x ∈ T) : (∀ x ∈ v, x ∈ T) ∧ ∀ hv : ∀ x ∈ v, x ∈ T,
      BraidEquivalent (M.restrict T) (u.pmap Subtype.mk hu) (v.pmap Subtype.mk hv) := by
  cases h with | mk pre suf i j =>
    have hpreT : ∀ x ∈ pre, x ∈ T := fun x h ↦ hu x (by simp [h])
    have hsufT : ∀ x ∈ suf, x ∈ T := fun x h ↦ hu x (by simp [h])
    by_cases hm : M i j = 0
    · have hb : braidWord M i j = braidWord M j i := by
        rw [braidWord, braidWord, hm, M.symmetric j i, hm]; rfl
      have heq := congrArg (fun x ↦ pre ++ x ++ suf) hb
      exact ⟨fun x hx ↦ hu x (heq ▸ hx), fun hv ↦ by rw [pmapSubEq hu hv heq]⟩
    by_cases hij : i = j; · subst hij; exact ⟨hu, fun hv ↦ by rw [pmapSubEq hu hv rfl]⟩
    obtain ⟨k, hk⟩ : ∃ k, M i j = k + 2 := ⟨M i j - 2, by have := M.off_diagonal i j hij; omega⟩
    have hlr : i ∈ braidWord M i j ∧ j ∈ braidWord M i j := by
      dsimp only [braidWord]; rw [hk, CoxeterSystem.alternatingWord_succ',
        CoxeterSystem.alternatingWord_succ']; by_cases hke : Even k <;> simp [hke, Nat.even_add_one]
    have hiT : i ∈ T := hu i (by simp [hlr.1]); have hjT : j ∈ T := hu j (by simp [hlr.2])
    have hsub {a b x : B} {m : ℕ} (hx : x ∈ alternatingWord a b m) : x = a ∨ x = b := by
      induction m generalizing a b with
      | zero => cases hx
      | succ m ih => rw [CoxeterSystem.alternatingWord_succ', List.mem_cons] at hx
                     rcases hx with rfl | hx' <;> [split_ifs <;> simp; exact ih hx']
    refine ⟨fun x hx ↦ ?_, fun hv ↦ ?_⟩
    · simp only [List.mem_append] at hx; rcases hx with (hx | hx) | hx <;>
        [exact hpreT x hx; (rcases hsub hx with rfl | rfl <;> assumption); exact hsufT x hx]
    · let pre' := pre.pmap Subtype.mk hpreT; let suf' := suf.pmap Subtype.mk hsufT
      have hpm {a b : B} (ha : a ∈ T) (hb : b ∈ T) (hw : ∀ x ∈ pre ++ braidWord M a b ++ suf,
          x ∈ T) : (pre ++ braidWord M a b ++ suf).pmap Subtype.mk hw =
            pre' ++ braidWord (M.restrict T) ⟨a, ha⟩ ⟨b, hb⟩ ++ suf' :=
        List.map_injective_iff.mpr Subtype.val_injective <| by simp only [pre', suf',
          List.map_pmap, List.pmap_eq_map, List.map_id', List.map_append, mapSubBw]
      rw [hpm hiT hjT hu, hpm hjT hiT hv]
      exact BraidEquivalent.of_isBraidMove (.mk pre' suf' ⟨i, hiT⟩ ⟨j, hjT⟩)
private theorem beLift (M : CoxeterMatrix B) (T : Set B) {u v : List B}
    (h : BraidEquivalent M u v) : ((∀ x ∈ u, x ∈ T) ↔ (∀ x ∈ v, x ∈ T)) ∧
      ∀ (hu : ∀ x ∈ u, x ∈ T) (hv : ∀ x ∈ v, x ∈ T),
        BraidEquivalent (M.restrict T) (u.pmap Subtype.mk hu) (v.pmap Subtype.mk hv) := by
  refine h.induction_on (P := fun a b ↦ ((∀ x ∈ a, x ∈ T) ↔ (∀ x ∈ b, x ∈ T)) ∧
      ∀ (ha : ∀ x ∈ a, x ∈ T) (hb : ∀ x ∈ b, x ∈ T),
        BraidEquivalent (M.restrict T) (a.pmap Subtype.mk ha) (b.pmap Subtype.mk hb)) ?_
    (fun a ↦ ⟨Iff.rfl, fun ha₁ ha₂ ↦ by rw [pmapSubEq ha₁ ha₂ rfl]⟩)
    (fun ⟨hiff, hl⟩ ↦ ⟨hiff.symm, fun hb ha ↦ (hl ha hb).symm⟩)
    (fun ⟨h₁, l₁⟩ ⟨h₂, l₂⟩ ↦ ⟨h₁.trans h₂, fun ha hc ↦ (l₁ ha (h₁.mp ha)).trans (l₂ (h₁.mp ha) hc)⟩)
  intro a b hm; have h1 := bmLift M T hm; have h2 := bmLift M T hm.symm
  exact ⟨⟨fun ha ↦ (h1 ha).1, fun hb ↦ (h2 hb).1⟩, fun ha hb ↦ (h1 ha).2 hb⟩
/-- Braid equivalence of words over `T` in `M` agrees with braid equivalence in
`M.restrict T`. -/
@[grind =] theorem braidEquivalent_map_subtypeVal_iff (M : CoxeterMatrix B) (T : Set B)
    (u v : List T) : BraidEquivalent M (u.map Subtype.val) (v.map Subtype.val) ↔
      BraidEquivalent (M.restrict T) u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm (w : List T) : ∀ x ∈ w.map Subtype.val, x ∈ T :=
      fun _ hx ↦ let ⟨y, _, hy⟩ := List.mem_map.mp hx; hy ▸ y.2
    have heq (w : List T) (hw : ∀ x ∈ w.map Subtype.val, x ∈ T) :
        (w.map Subtype.val).pmap Subtype.mk hw = w :=
      List.map_injective_iff.mpr Subtype.val_injective (by simp [List.map_pmap, List.pmap_eq_map])
    simpa only [heq u (hm u), heq v (hm v)] using (beLift M T h).2 (hm u) (hm v)
  · refine h.induction_on (P := fun a b ↦ BraidEquivalent M (a.map Subtype.val)
        (b.map Subtype.val)) ?_ (fun _ ↦ .refl _) (fun h ↦ h.symm) (fun h₁ h₂ ↦ h₁.trans h₂)
    rintro a b ⟨pre, suf, i, j⟩; simp only [List.map_append, mapSubBw]
    exact BraidEquivalent.of_isBraidMove (.mk (pre.map Subtype.val) (suf.map Subtype.val) i.1 j.1)
/-- For an arbitrary Coxeter matrix `M` and `T : Set B`, `parabolicMonoidHom M T` is injective. -/
theorem parabolicMonoidHom_injective (M : CoxeterMatrix B) (T : Set B) :
    Function.Injective (parabolicMonoidHom M T) := by
  intro u v huv; obtain ⟨wu, rfl⟩ := ofWord_surjective _ u; obtain ⟨wv, rfl⟩ :=
    ofWord_surjective _ v
  rwa [parabolicMonoidHom_ofWord, parabolicMonoidHom_ofWord, ofWord_eq_iff,
    braidEquivalent_map_subtypeVal_iff, ← ofWord_eq_iff] at huv
private lemma memRngIff (M : CoxeterMatrix B) (T : Set B) (y : AM M) :
    y ∈ pmRng M T ↔ ∃ w : List B, (∀ i ∈ w, i ∈ T) ∧ ofWord M w = y := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨w, hwT, hwy⟩ ↦ ⟨ofWord _ (w.pmap Subtype.mk hwT),
    by rw [parabolicMonoidHom_ofWord, List.map_pmap, List.pmap_eq_map, List.map_id', hwy]⟩⟩
  subst hu; obtain ⟨wu, rfl⟩ := ofWord_surjective _ u
  exact ⟨wu.map Subtype.val, fun _ hi ↦ let ⟨x, _, hx⟩ := List.mem_map.mp hi; hx ▸ x.2,
    (parabolicMonoidHom_ofWord M T wu).symm⟩
/-- A product `x * y` lies in `Set.range (parabolicMonoidHom M T)` iff both `x` and `y` do. -/
@[grind =] theorem mul_mem_range_parabolicMonoidHom_iff (M : CoxeterMatrix B) (T : Set B)
    (x y : ArtinMonoid M) : x * y ∈ Set.range (parabolicMonoidHom M T) ↔
      x ∈ Set.range (parabolicMonoidHom M T) ∧ y ∈ Set.range (parabolicMonoidHom M T) := by
  refine ⟨fun hxy ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb]⟩⟩
  rcases (memRngIff M T _).mp hxy with ⟨wxy, hwxyT, hxy_eq⟩
  obtain ⟨wx, rfl⟩ := ofWord_surjective M x; obtain ⟨wy, rfl⟩ := ofWord_surjective M y
  rw [← ofWord_append, ofWord_eq_iff] at hxy_eq; have hm := (beLift M T hxy_eq).1.mp hwxyT
  exact ⟨(memRngIff M T _).mpr ⟨wx, fun i h ↦ hm i (by simp [h]), rfl⟩,
    (memRngIff M T _).mpr ⟨wy, fun i h ↦ hm i (by simp [h]), rfl⟩⟩
/-- Left-divisor closure of `Set.range (parabolicMonoidHom M T)`. -/
theorem mem_range_parabolicMonoidHom_of_leftDvd {M : CoxeterMatrix B} {T : Set B}
    {x y : ArtinMonoid M} (hy : y ∈ Set.range (parabolicMonoidHom M T)) (hxy : LeftDvd x y) :
    x ∈ Set.range (parabolicMonoidHom M T) := by
  rcases hxy with ⟨z, rfl⟩; exact ((mul_mem_range_parabolicMonoidHom_iff M T x z).mp hy).1
/-- Right-divisor closure of `Set.range (parabolicMonoidHom M T)`. -/
theorem mem_range_parabolicMonoidHom_of_rightDvd {M : CoxeterMatrix B} {T : Set B}
    {x y : ArtinMonoid M} (hy : y ∈ Set.range (parabolicMonoidHom M T))
    (hxy : Monoid.RightDvd y x) : x ∈ Set.range (parabolicMonoidHom M T) := by
  rcases hxy with ⟨z, rfl⟩; exact ((mul_mem_range_parabolicMonoidHom_iff M T z x).mp hy).2
/-- A generator `ArtinMonoid.gen M i` lies in `Set.range (parabolicMonoidHom M T)` iff `i ∈ T`. -/
@[grind =] theorem gen_mem_range_parabolicMonoidHom_iff (M : CoxeterMatrix B) (T : Set B)
    (i : B) : ArtinMonoid.gen M i ∈ Set.range (parabolicMonoidHom M T) ↔ i ∈ T := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ⟨ArtinMonoid.gen _ ⟨i, hi⟩, parabolicMonoidHom_gen M T ⟨i, hi⟩⟩⟩
  rcases (memRngIff M T _).mp hi with ⟨w, hwT, hweq⟩; rw [gen_def, ofWord_eq_iff] at hweq
  exact (beLift M T hweq).1.mp hwT i (List.mem_singleton_self i)
/-- Closure of `Set.range (parabolicMonoidHom M T)` under `Monoid.IsLeftGcd`. -/
theorem isLeftGcd_mem_range_parabolicMonoidHom {M : CoxeterMatrix B} {T : Set B}
    {x y d : ArtinMonoid M} (hx : x ∈ Set.range (parabolicMonoidHom M T))
    (hd : IsLeftGcd x y d) :
    d ∈ Set.range (parabolicMonoidHom M T) := mem_range_parabolicMonoidHom_of_leftDvd hx hd.1
/-- Closure of `Set.range (parabolicMonoidHom M T)` under `Monoid.IsRightGcd`. -/
theorem isRightGcd_mem_range_parabolicMonoidHom {M : CoxeterMatrix B} {T : Set B}
    {x y d : ArtinMonoid M} (hx : x ∈ Set.range (parabolicMonoidHom M T))
    (hd : IsRightGcd x y d) :
    d ∈ Set.range (parabolicMonoidHom M T) := mem_range_parabolicMonoidHom_of_rightDvd hx hd.1
/-- Closure of `Set.range (parabolicMonoidHom M T)` under `Monoid.IsRightLcm`. -/
theorem isRightLcm_mem_range_parabolicMonoidHom {M : CoxeterMatrix B} {T : Set B}
    {x y m : ArtinMonoid M} (hx : x ∈ Set.range (parabolicMonoidHom M T))
    (hy : y ∈ Set.range (parabolicMonoidHom M T)) (hm : IsRightLcm x y m) :
    m ∈ Set.range (parabolicMonoidHom M T) := by
  obtain ⟨m', hm', hm'_rng⟩ := hasRLcmPred (fun z ↦ z ∈ pmRng M T)
    (mul_mem_range_parabolicMonoidHom_iff M T) (fun i j hi hj _ ↦ by
      rw [gen_mem_range_parabolicMonoidHom_iff] at hi hj; rw [dComp, ← ofWordMAlt]
      exact (memRngIff M T _).mpr ⟨_, fun k hk ↦ by rcases memPairAlt hk with rfl | rfl <;>
        assumption, rfl⟩) hm.1 hm.2.1 hx hy
  rcases hm.2.2 m' hm'.1 hm'.2.1 with ⟨q₁, hq₁⟩; rcases hm'.2.2 m hm.1 hm.2.1 with ⟨q₂, hq₂⟩
  have hq : q₁ * q₂ = 1 := amMulLeftCancel (x := m) (by rw [← mul_assoc, ← hq₁, ← hq₂, mul_one])
  rwa [hq₁, (hasNoNontrivialUnit M).eq_one_left hq, mul_one] at hm'_rng
private lemma revMemRngIff (M : CoxeterMatrix B) (T : Set B) (y : AM M) :
    reverseSymm M y ∈ pmRng M T ↔ y ∈ pmRng M T := by
  have himp (z : AM M) (hz : z ∈ pmRng M T) : reverseSymm M z ∈ pmRng M T := by
    rcases (memRngIff M T _).mp hz with ⟨w, hwT, rfl⟩
    exact (memRngIff M T _).mpr ⟨w.reverse, fun i hi ↦ hwT i (List.mem_reverse.mp hi), rfl⟩
  exact ⟨fun h ↦ reverseSymm_reverseSymm (M := M) y ▸ himp _ h, himp y⟩
/-- Closure of `Set.range (parabolicMonoidHom M T)` under `Monoid.IsLeftLcm`. -/
theorem isLeftLcm_mem_range_parabolicMonoidHom {M : CoxeterMatrix B} {T : Set B}
    {x y m : ArtinMonoid M} (hx : x ∈ Set.range (parabolicMonoidHom M T))
    (hy : y ∈ Set.range (parabolicMonoidHom M T)) (hm : IsLeftLcm x y m) :
    m ∈ Set.range (parabolicMonoidHom M T) := by
  have hrev : IsRightLcm (reverseSymm M x) (reverseSymm M y) (reverseSymm M m) :=
    ⟨leftDvd_reverseSymm_iff.mpr hm.1, leftDvd_reverseSymm_iff.mpr hm.2.1, fun z hzx hzy ↦ by
      rw [← reverseSymm_reverseSymm z, leftDvd_reverseSymm_iff]
      exact hm.2.2 _ (by rwa [← leftDvd_reverseSymm_iff, reverseSymm_reverseSymm])
        (by rwa [← leftDvd_reverseSymm_iff, reverseSymm_reverseSymm])⟩
  rw [← revMemRngIff]; exact isRightLcm_mem_range_parabolicMonoidHom
    ((revMemRngIff M T x).mpr hx) ((revMemRngIff M T y).mpr hy) hrev
private lemma dvdPmIff (M : CoxeterMatrix B) (T : Set B) (u v : AM (M.restrict T)) :
    LeftDvd (parabolicMonoidHom M T u) (parabolicMonoidHom M T v) ↔ LeftDvd u v := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ MonoidHom.map_leftDvd (parabolicMonoidHom M T) h⟩
  have hr : parabolicMonoidHom M T v ∈ pmRng M T := ⟨v, rfl⟩
  rw [hq] at hr; rcases ((mul_mem_range_parabolicMonoidHom_iff M T _ _).mp hr).2 with ⟨q', hq'⟩
  exact ⟨q', parabolicMonoidHom_injective M T (by rw [map_mul, hq', hq])⟩
private theorem existsMaxPmDiv (M : CoxeterMatrix B) (T : Set B) (y : AM M) :
    ∃ u : AM (M.restrict T), LeftDvd (parabolicMonoidHom M T u) y ∧
      ∀ v : AM (M.restrict T), LeftDvd (parabolicMonoidHom M T v) y → LeftDvd v u := by
  classical
  let P (k : ℕ) := ∃ u : AM (M.restrict T),
    LeftDvd (parabolicMonoidHom M T u) y ∧ wordLen M y - wordLen _ u = k
  have hex : ∃ k, P k := ⟨wordLen M y, 1, Monoid.one_leftDvd y, by simp⟩
  obtain ⟨u, huy, _⟩ := Nat.find_spec hex; refine ⟨u, huy, fun v hvy ↦ ?_⟩
  obtain ⟨m, hm⟩ := hasRLcmDvd huy hvy
  rcases isRightLcm_mem_range_parabolicMonoidHom ⟨u, rfl⟩ ⟨v, rfl⟩ hm with ⟨w, rfl⟩
  have hvw := (dvdPmIff M T v w).mp hm.2.1; rcases (dvdPmIff M T u w).mp hm.1 with ⟨q, hq⟩
  by_cases hq1 : q = 1; · rwa [hq, hq1, mul_one] at hvw
  have hq_pos := Nat.pos_of_ne_zero (mt wordLen_eq_zero_iff.mp hq1); have hwy := hm.2.2 y huy hvy
  have hlen_w := (wordLen_parabolicMonoidHom M T w) ▸ wordLen_le_of_leftDvd hwy
  have hlen_lt : wordLen M y - wordLen (M.restrict T) w < Nat.find hex := by
    have hq' := congrArg (wordLen (M.restrict T)) hq; rw [wordLen_mul] at hq'; omega
  exact False.elim (Nat.find_min hex hlen_lt ⟨w, hwy, rfl⟩)
/-- Maximal-`wordLen` `A_T^+`-left-divisor retraction `ArtinMonoid M → ArtinMonoid (M|_T)`. -/
noncomputable def parabolicMonoidRetract (M : CoxeterMatrix B) (T : Set B) (y : ArtinMonoid M) :
    ArtinMonoid (M.restrict T) := (existsMaxPmDiv M T y).choose
/-- `parabolicMonoidHom M T (parabolicMonoidRetract M T y)` left-divides `y`. -/
theorem parabolicMonoidRetract_leftDvd (M : CoxeterMatrix B) (T : Set B) (y : ArtinMonoid M) :
    LeftDvd (parabolicMonoidHom M T (parabolicMonoidRetract M T y)) y :=
  (existsMaxPmDiv M T y).choose_spec.1
/-- Maximality of `parabolicMonoidRetract M T y`: every `A_T^+`-left-divisor of `y`
left-divides `parabolicMonoidRetract M T y`. -/
theorem le_parabolicMonoidRetract (M : CoxeterMatrix B) (T : Set B) {y : ArtinMonoid M}
    {v : ArtinMonoid (M.restrict T)} (hv : LeftDvd (parabolicMonoidHom M T v) y) :
    LeftDvd v (parabolicMonoidRetract M T y) :=
  (existsMaxPmDiv M T y).choose_spec.2 v hv
/-- `parabolicMonoidRetract M T` is a left inverse to `parabolicMonoidHom M T`. -/
@[simp, grind =] theorem parabolicMonoidRetract_parabolicMonoidHom (M : CoxeterMatrix B)
    (T : Set B) (u : ArtinMonoid (M.restrict T)) :
    parabolicMonoidRetract M T (parabolicMonoidHom M T u) = u := by
  obtain ⟨q₁, hq₁⟩ := (dvdPmIff M T _ u).mp
    (parabolicMonoidRetract_leftDvd M T (parabolicMonoidHom M T u))
  obtain ⟨q₂, hq₂⟩ := le_parabolicMonoidRetract M T (Monoid.leftDvd_refl (parabolicMonoidHom M T u))
  have hq : q₂ * q₁ = 1 := amMulLeftCancel (x := u) (by rw [← mul_assoc, ← hq₂, ← hq₁, mul_one])
  exact hq₂.trans (by rw [(hasNoNontrivialUnit (M.restrict T)).eq_one_left hq, mul_one])
/-- Universal characterization of `parabolicMonoidRetract M T y = u`. -/
theorem parabolicMonoidRetract_eq_iff (M : CoxeterMatrix B) (T : Set B) (y : ArtinMonoid M)
    (u : ArtinMonoid (M.restrict T)) :
    parabolicMonoidRetract M T y = u ↔ LeftDvd (parabolicMonoidHom M T u) y ∧
      ∀ v : ArtinMonoid (M.restrict T), LeftDvd (parabolicMonoidHom M T v) y → LeftDvd v u := by
  refine ⟨fun h ↦ h ▸ ⟨parabolicMonoidRetract_leftDvd M T y,
      fun _ hv ↦ le_parabolicMonoidRetract M T hv⟩, fun ⟨hu, hmax⟩ ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := hmax _ (parabolicMonoidRetract_leftDvd M T y)
  obtain ⟨q₂, hq₂⟩ := le_parabolicMonoidRetract M T hu
  have hq : q₁ * q₂ = 1 := amMulLeftCancel (x := parabolicMonoidRetract M T y)
    (by rw [← mul_assoc, ← hq₁, ← hq₂, mul_one])
  exact (hq₁.trans (by rw [(hasNoNontrivialUnit (M.restrict T)).eq_one_left hq, mul_one])).symm
private lemma altProdOneComm {G : Type*} [Monoid G] (x : G) {m : ℕ} (hm : Even m) :
    Monoid.alternatingProd x 1 m = Monoid.alternatingProd 1 x m := by
  rcases hm with ⟨k, rfl⟩; induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + (k + 1) = k + k + 2 by omega, Monoid.alternatingProd_succ,
      Monoid.alternatingProd_succ, Monoid.alternatingProd_succ, Monoid.alternatingProd_succ]
    simp only [one_mul, ih]
/-- Even-boundary group retraction `ArtinGroup M →* ArtinGroup (M.restrict T)`. -/
noncomputable def parabolicGroupRetraction (M : CoxeterMatrix B) (T : Set B)
    (heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j)) :
    ArtinGroup M →* ArtinGroup (M.restrict T) :=
  let _ := Classical.propDecidable
  ArtinGroup.lift M (fun i ↦ if h : i ∈ T then ArtinGroup.gen (M.restrict T) ⟨i, h⟩ else 1)
    fun i j ↦ by
      rw [prod_map_braidWord_eq_iff_alternatingProd]
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp only [hi, hj, ↓reduceDIte]
      · have hpar := ArtinGroup.prod_map_gen_braidWord (M.restrict T) ⟨i, hi⟩ ⟨j, hj⟩
        rwa [prod_map_braidWord_eq_iff_alternatingProd, CoxeterMatrix.restrict_apply] at hpar
      · exact altProdOneComm _ (heven i hi j hj)
      · exact (altProdOneComm _ (M.symmetric j i ▸ heven j hj i hi)).symm
/-- Definitional formula for `parabolicGroupRetraction M T heven`. -/
theorem parabolicGroupRetraction_def (M : CoxeterMatrix B) (T : Set B)
    (heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j)) :
    parabolicGroupRetraction M T heven =
      let _ := Classical.propDecidable
      ArtinGroup.lift M (fun i ↦ if h : i ∈ T then ArtinGroup.gen (M.restrict T) ⟨i, h⟩ else 1)
        (fun i j ↦ by
          rw [prod_map_braidWord_eq_iff_alternatingProd]
          have halt {m : ℕ} (x : ArtinGroup (M.restrict T)) (hm : Even m) :
              Monoid.alternatingProd x 1 m = Monoid.alternatingProd 1 x m := by
            rcases hm with ⟨k, rfl⟩; induction k with
            | zero => simp
            | succ k ih =>
              rw [Nat.add_add_add_comm k 1 k 1, Monoid.alternatingProd_succ,
                Monoid.alternatingProd_succ, Monoid.alternatingProd_succ,
                Monoid.alternatingProd_succ]
              simp only [one_mul, ih]
          by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp only [hi, hj, ↓reduceDIte]
          · have hpar := ArtinGroup.prod_map_gen_braidWord (M.restrict T) ⟨i, hi⟩ ⟨j, hj⟩
            rwa [prod_map_braidWord_eq_iff_alternatingProd, CoxeterMatrix.restrict_apply] at hpar
          · exact halt _ (heven i hi j hj)
          · exact (halt _ (M.symmetric j i ▸ heven j hj i hi)).symm) := by rfl
/-- Evaluating `parabolicGroupRetraction` on `ArtinGroup.gen M i` for `i ∈ T`. -/
@[simp, grind =] theorem parabolicGroupRetraction_gen_of_mem (M : CoxeterMatrix B) (T : Set B)
    (heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j)) (i : T) :
    parabolicGroupRetraction M T heven (ArtinGroup.gen M i.1) =
      ArtinGroup.gen (M.restrict T) i := by
  rw [parabolicGroupRetraction, ArtinGroup.lift_gen]; split_ifs with h <;> [rfl; exact absurd i.2 h]
/-- Evaluating `parabolicGroupRetraction` on `ArtinGroup.gen M j` for `j ∉ T`. -/
@[simp, grind =] theorem parabolicGroupRetraction_gen_of_notMem (M : CoxeterMatrix B) (T : Set B)
    (heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j)) {j : B} (hj : j ∉ T) :
    parabolicGroupRetraction M T heven (ArtinGroup.gen M j) = 1 := by
  rw [parabolicGroupRetraction, ArtinGroup.lift_gen]; split_ifs; rfl
/-- Under the even-boundary condition, `parabolicGroupRetraction` is a left inverse to
`parabolicGroupHom M T`. -/
theorem parabolicGroupRetraction_comp (M : CoxeterMatrix B) (T : Set B)
    (heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j)) :
    (parabolicGroupRetraction M T heven).comp (parabolicGroupHom M T) =
      MonoidHom.id (ArtinGroup (M.restrict T)) := ArtinGroup.hom_ext _ fun _ ↦ by simp
/-- Under the even-boundary condition, `parabolicGroupHom M T` is injective for arbitrary `M`. -/
theorem parabolicGroupHom_injective_of_even (M : CoxeterMatrix B) (T : Set B)
    (heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j)) : Function.Injective (parabolicGroupHom M T) :=
  Function.LeftInverse.injective (DFunLike.congr_fun (parabolicGroupRetraction_comp M T heven))
/-- **Van der Lek's theorem for spherical Artin–Tits groups**: whenever `M` admits a finite
Coxeter system `cs : CoxeterSystem M W`, `parabolicGroupHom M T` is injective for all `T`. -/
theorem sphericalArtin_parabolicGroupHom_injective {M : CoxeterMatrix B} [Finite W]
    (cs : CoxeterSystem M W) (T : Set B) : Function.Injective (parabolicGroupHom M T) := by
  rw [injective_iff_map_eq_one]; intro g hg
  let csT : CoxeterSystem (M.restrict T) (cs.parabolic T) :=
    restrict_eq_comap M T ▸ cs.parabolicSystem T
  obtain ⟨m, x, hx⟩ := existsSlPowMul (isLongest_longestElement csT) g
  let cT := (simpleLift csT (longestElement csT) ^ 2) ^ m
  have hx' : toArtinGroup (M.restrict T) cT * g = toArtinGroup (M.restrict T) x := by
    simpa only [cT, map_pow] using hx
  have hmap := congrArg (parabolicGroupHom M T) hx'; rw [map_mul, hg, mul_one] at hmap
  have hfun (y) := DFunLike.congr_fun (parabolicGroupHom_comp_toArtinGroup M T) y
  simp only [MonoidHom.coe_comp, Function.comp_apply] at hfun; rw [hfun cT, hfun x] at hmap
  rw [parabolicMonoidHom_injective M T (toAGInj (isLongest_longestElement cs) hmap)] at hx'
  exact mul_left_cancel (hx'.trans (mul_one _).symm)

/-- **Van der Lek and LCM-closed parabolic embedding theorem**. -/
theorem artinParabolic_retraction_injective (M : CoxeterMatrix B) (T : Set B) :
    (Function.Injective (parabolicMonoidHom M T) ∧
      ∀ u, parabolicMonoidRetract M T (parabolicMonoidHom M T u) = u) ∧
    (∀ heven : ∀ i ∈ T, ∀ j ∉ T, Even (M i j),
      (parabolicGroupRetraction M T heven).comp (parabolicGroupHom M T) = MonoidHom.id _ ∧
        Function.Injective (parabolicGroupHom M T)) ∧
    (∀ (W' : Type*) [Group W'] [Finite W'], CoxeterSystem M W' →
      Function.Injective (parabolicGroupHom M T)) :=
  ⟨⟨parabolicMonoidHom_injective M T, parabolicMonoidRetract_parabolicMonoidHom M T⟩,
   fun heven ↦ ⟨parabolicGroupRetraction_comp M T heven,
     parabolicGroupHom_injective_of_even M T heven⟩,
   fun _ _ _ cs' ↦ sphericalArtin_parabolicGroupHom_injective cs' T⟩
/-- The rank-two dihedral Coxeter matrix $I_2(\infty)$ on `Fin 2`. -/
@[expose] def i2InfMatrix : CoxeterMatrix (Fin 2) :=
  { M := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0,
    isSymm := Matrix.IsSymm.ext fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm],
    diagonal _ := by simp, off_diagonal _ _ hij := by simp [hij] }
/-- Entrywise evaluation of `i2InfMatrix`. -/
@[simp, grind =] theorem i2InfMatrix_apply (i j : Fin 2) :
    i2InfMatrix i j = if i = j then 1 else 0 := rfl
/-- Witness in type $I_2(\infty)$: `0` is an even boundary entry, giving injectivity of
`parabolicGroupHom` despite the absence of a right LCM of `gen 0` and `gen 1`. -/
theorem parabolic_i2Inf_even_retraction_witness :
    Function.Injective (parabolicGroupHom i2InfMatrix ({0} : Set (Fin 2))) ∧
      ¬ HasRightLcm (ArtinMonoid.gen i2InfMatrix 0) (ArtinMonoid.gen i2InfMatrix 1) := by
  refine ⟨parabolicGroupHom_injective_of_even i2InfMatrix {0} fun i hi j hj ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨m, hm⟩; have h0 := neZeroGenDvd (by decide : (0 : Fin 2) ≠ 1) hm.1 hm.2.1; simp at h0
/-- Witness in types $A_2$ and $A_3$: `parabolicGroupHom` is injective by van der Lek's theorem,
whereas odd boundary entries block the canonical retraction in $A_2$ and any retraction in $A_3$.
-/
theorem parabolic_spherical_and_odd_boundary_sharpness :
    Function.Injective (parabolicGroupHom (CoxeterMatrix.A 2) ({0} : Set (Fin 2))) ∧
      (¬ ∃ r : ArtinGroup (CoxeterMatrix.A 2) →*
          ArtinGroup ((CoxeterMatrix.A 2).restrict ({0} : Set (Fin 2))),
        r (ArtinGroup.gen (CoxeterMatrix.A 2) 0) =
          ArtinGroup.gen ((CoxeterMatrix.A 2).restrict ({0} : Set (Fin 2))) ⟨0, rfl⟩ ∧
        r (ArtinGroup.gen (CoxeterMatrix.A 2) 1) = 1) ∧
      Function.Injective (parabolicGroupHom (CoxeterMatrix.A 3) ({0, 2} : Set (Fin 3))) ∧
      (¬ ∃ r : ArtinGroup (CoxeterMatrix.A 3) →*
          ArtinGroup ((CoxeterMatrix.A 3).restrict ({0, 2} : Set (Fin 3))),
        r.comp (parabolicGroupHom (CoxeterMatrix.A 3) ({0, 2} : Set (Fin 3))) =
          MonoidHom.id _) := by
  refine ⟨sphericalArtin_parabolicGroupHom_injective (permCoxeterSystem 3) {0}, ?_,
    sphericalArtin_parabolicGroupHom_injective (permCoxeterSystem 4) {0, 2}, ?_⟩
  · rintro ⟨r, hr0, hr1⟩
    have hbr := congrArg r (gen_braid (CoxeterMatrix.A 2) (by decide : CoxeterMatrix.A 2 0 1 = 3))
    simp only [map_mul, hr0, hr1, mul_one, one_mul] at hbr
    exact gen_ne_one ((CoxeterMatrix.A 2).restrict {0}) ⟨0, rfl⟩
      (mul_right_cancel (hbr.trans (one_mul _).symm))
  · rintro ⟨r, hr⟩
    let φ : ArtinGroup ((CoxeterMatrix.A 3).restrict {0, 2}) →* Multiplicative ℤ :=
      ArtinGroup.lift _ (fun a ↦ Multiplicative.ofAdd (if a.1 = 0 then (1 : ℤ) else -1))
        fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          rw [prod_map_braidWord_eq_iff_alternatingProd]
          have hm : a = b ∨ CoxeterMatrix.A 3 a b = 2 := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr (by decide)
          rcases hm with rfl | h2
          · rfl
          · rw [CoxeterMatrix.restrict_apply, h2]; simp [mul_comm]
    let g (i : Fin 3) : ℤ := Multiplicative.toAdd (φ (r (ArtinGroup.gen _ i)))
    have hψ (i j : Fin 3) (hij : CoxeterMatrix.A 3 i j = 3) : g i = g j := by
      have h := congrArg (fun x ↦ Multiplicative.toAdd (φ (r x))) (gen_braid _ hij)
      simp only [map_mul, toAdd_mul] at h; change g i + g j + g i = g j + g i + g j at h; omega
    have hg (a : ({0, 2} : Set (Fin 3))) : g a.1 = if a.1 = 0 then 1 else -1 := by
      simpa only [g, MonoidHom.coe_comp, Function.comp_apply, parabolicGroupHom_gen,
        MonoidHom.id_apply, φ, ArtinGroup.lift_gen, toAdd_ofAdd] using congrArg
          (fun x ↦ Multiplicative.toAdd (φ x)) (DFunLike.congr_fun hr (ArtinGroup.gen _ a))
    have h0 := hg ⟨0, Or.inl rfl⟩; have h2 := hg ⟨2, Or.inr rfl⟩
    simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide] at h0 h2
    have := (hψ 0 1 (by decide)).trans (hψ 1 2 (by decide)); omega
end ParabolicEmbedding

end GroupTheory.BrieskornSanovSpecker
