module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import PaperLib.GroupTheory.Coxeter.TwoColorQuantum
public import PaperLib.GroupTheory.Coxeter.MonodromicSystem

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abe Realizations, Reflection Conjugations, and Realization Predicates

This module develops the theory of pre-realizations and Abe-type realizations of a Coxeter system
`(W, S)` over a commutative ring `k` (typically an integral domain), together with reflection
conjugations for reflection subgroups, endoscopic dihedral subgroups and order divisibility,
restriction to reflection subgroups, and balanced and reflection-balanced conditions.

All results are proved under standard Lean axioms.

## Main declarations

* `MonodromicSoergel.ReflectionConjugation`, `MonodromicSoergel.ReflectionConjugation.nonempty`:
  reflection conjugations `(w_{s'}, r_{s'})` for reflection subgroups of a Coxeter system.
* `MonodromicSoergel.isReflectionSubgroup_parabolic_inf`,
  `MonodromicSoergel.endoscopicDihedralSubgroup`, `MonodromicSoergel.endoscopicOrder`,
  `MonodromicSoergel.endoscopicOrder_dvd`: intersection of parabolic and reflection subgroups,
  rank-two endoscopic subgroups, and divisibility of the endoscopic order into `M.M s t`.
* `MonodromicSoergel.CoxeterPreRealization`,
  `MonodromicSoergel.CoxeterPreRealization.cartanMatrix`,
  `MonodromicSoergel.CoxeterPreRealization.dualEquiv`,
  `MonodromicSoergel.CoxeterPreRealization.restrictToReflectionSubgroup`,
  `MonodromicSoergel.CoxeterPreRealization.cartanMatrix_prod_wellDefined`: pre-realizations of
  `(W, S)` over `k`, dual Weyl action, restriction to reflection subgroups, and
  conjugation-independence of Cartan products.
* `MonodromicSoergel.IsAbeRealization`, `MonodromicSoergel.IsReflectionStableAbe`,
  `MonodromicSoergel.IsMonodromicAbe`, `MonodromicSoergel.IsEndoscopicAbe`,
  `MonodromicSoergel.IsBalancedRealization`, `MonodromicSoergel.IsReflectionBalanced`,
  `MonodromicSoergel.CoxeterPreRealization.IsFaithfulRealization`: realization predicates, with
  `d`-twisted vanishing/balancing relations, implications among them, and invariance of the
  restricted Abe condition under the choice of reflection conjugation.
-/

public section

noncomputable section

namespace MonodromicSoergel

open CoxeterSystem TwoColorQuantum

/-! ### Reflection conjugations and endoscopic dihedral order -/

section ReflectionConjugations

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A reflection conjugation for a subgroup `H` of `W`, choosing for each canonical generator
`s' ∈ cs.canonicalGenerators H` a conjugating element `w_{s'} ∈ W` and simple index `r_{s'} ∈ B`
with `s' = w_{s'} s_{r_{s'}} w_{s'}⁻¹` and `ℓ(w_{s'}) < ℓ(w_{s'} s_{r_{s'}})`. -/
structure ReflectionConjugation (H : Subgroup W) where
  /-- The conjugating Weyl group element `w_{s'}`. -/
  conjElem : cs.canonicalGenerators H → W
  /-- The underlying simple generator index `r_{s'}`. -/
  simpleIndex : cs.canonicalGenerators H → B
  /-- Conjugation formula `s' = w_{s'} s_{r_{s'}} w_{s'}⁻¹`. -/
  conj_eq : ∀ s', s'.1 = conjElem s' * cs.simple (simpleIndex s') * (conjElem s')⁻¹
  /-- Bruhat ascent condition `ℓ(w_{s'}) < ℓ(w_{s'} s_{r_{s'}})`. -/
  length_lt :
    ∀ s', cs.length (conjElem s') < cs.length (conjElem s' * cs.simple (simpleIndex s'))

/-- In a `ReflectionConjugation`, `r_{s'}` is never a right descent of `w_{s'}`. -/
theorem ReflectionConjugation.not_isRightDescent {H : Subgroup W}
    (d : ReflectionConjugation cs H) (s' : cs.canonicalGenerators H) :
    ¬ cs.IsRightDescent (d.conjElem s') (d.simpleIndex s') := by
  rw [cs.not_isRightDescent_iff]
  have hlt := d.length_lt s'
  rcases cs.length_mul_simple (d.conjElem s') (d.simpleIndex s') with h | h <;> omega

/-- In a `ReflectionConjugation`, `w_{s'} < w_{s'} s_{r_{s'}}` is a Bruhat cover step. -/
theorem ReflectionConjugation.bruhatStep {H : Subgroup W}
    (d : ReflectionConjugation cs H) (s' : cs.canonicalGenerators H) :
    cs.BruhatStep (d.conjElem s') (d.conjElem s' * cs.simple (d.simpleIndex s')) :=
  cs.bruhatStep_mul_simple (d.simpleIndex s') (d.length_lt s')

/-- Every subgroup `H` admits a reflection conjugation. -/
theorem ReflectionConjugation.nonempty (H : Subgroup W) :
    Nonempty (ReflectionConjugation cs H) := by
  have hmem : ∀ s' : cs.canonicalGenerators H,
      ∃ (u : W) (i : B),
        s'.1 = u * cs.simple i * u⁻¹ ∧ cs.length u < cs.length (u * cs.simple i) := by
    intro s'
    have hs : cs.IsReflection s'.1 := (cs.mem_canonicalGenerators.mp s'.2).1
    obtain ⟨u, i, hconj, hlen⟩ := hs.exists_eq_mul_simple_mul_inv_and_length
    refine ⟨u, i, hconj, ?_⟩
    rcases cs.length_mul_simple u i with h | h
    · omega
    · exfalso
      have hconj' : s'.1 = (u * cs.simple i) * cs.simple i * (u * cs.simple i)⁻¹ := by
        rw [hconj]
        simp only [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]
      have hle : cs.length s'.1 ≤ 2 * cs.length (u * cs.simple i) + 1 := by
        calc
          cs.length s'.1
              = cs.length ((u * cs.simple i) * cs.simple i * (u * cs.simple i)⁻¹) :=
                congrArg cs.length hconj'
          _ ≤ cs.length ((u * cs.simple i) * cs.simple i) +
                cs.length (u * cs.simple i)⁻¹ := cs.length_mul_le _ _
          _ ≤ cs.length (u * cs.simple i) + cs.length (cs.simple i) +
                cs.length (u * cs.simple i) := by
                rw [cs.length_inv]
                exact Nat.add_le_add_right (cs.length_mul_le _ _) _
          _ = 2 * cs.length (u * cs.simple i) + 1 := by rw [cs.length_simple]; omega
      omega
  exact ⟨⟨fun s' ↦ (hmem s').choose, fun s' ↦ (hmem s').choose_spec.choose,
    fun s' ↦ (hmem s').choose_spec.choose_spec.1,
    fun s' ↦ (hmem s').choose_spec.choose_spec.2⟩⟩

private lemma mem_parabolic_of_mem_leftInversions {J : Set B} {w r : W}
    (hw : w ∈ cs.parabolic J) (hr : r ∈ cs.leftInversions w) : r ∈ cs.parabolic J := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hw
  have hseq : r ∈ cs.leftInvSeq ω := by
    rw [cs.leftInversions_eq_setOf_mem_leftInvSeq hred] at hr
    exact hr
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hseq
  have hj : j < ω.length := by rwa [cs.length_leftInvSeq] at hj_len
  rw [← hj_eq, cs.getElem_leftInvSeq ω j hj]
  have htake : cs.wordProd (ω.take j) ∈ cs.parabolic J :=
    cs.wordProd_mem_parabolic fun a ha ↦ hωJ a (List.mem_of_mem_take ha)
  have hget : cs.simple ω[j] ∈ cs.parabolic J :=
    cs.simple_mem_parabolic (hωJ ω[j] (List.getElem_mem hj))
  exact mul_mem (mul_mem htake hget) (inv_mem htake)

/-- The intersection of a standard parabolic subgroup with a reflection subgroup is a reflection
subgroup. -/
theorem isReflectionSubgroup_parabolic_inf (J : Set B) {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) :
    cs.IsReflectionSubgroup (cs.parabolic J ⊓ H) := by
  rw [cs.isReflectionSubgroup_iff]
  refine le_antisymm ((Subgroup.closure_le _).mpr fun _ h ↦ h.1) ?_
  intro w hw
  suffices ∀ (n : ℕ) (x : W), x ∈ cs.parabolic J ⊓ H → cs.length x = n →
      x ∈ Subgroup.closure {t ∈ (cs.parabolic J ⊓ H : Set W) | cs.IsReflection t} from
    this (cs.length w) w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hxlen
    obtain ⟨hxJ, hxH⟩ := Subgroup.mem_inf.mp hx
    by_cases hx1 : x = 1
    · subst hx1; exact one_mem _
    · have hlen_pos : 0 < (cs.reflectionSubgroupSystem hH).length ⟨x, hxH⟩ := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [(cs.reflectionSubgroupSystem hH).length_eq_zero_iff] at h0
        exact hx1 (congrArg Subtype.val h0)
      rw [cs.reflectionSubgroupSystem_length] at hlen_pos
      have hne_sub : (cs.subLeftInversions H x).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at hlen_pos
        omega
      obtain ⟨r, hr⟩ := hne_sub
      obtain ⟨hrL, hrH⟩ := cs.mem_subLeftInversions.mp hr
      have hr_refl : cs.IsReflection r := cs.isReflection_of_mem_leftInversions hrL
      have hrJ : r ∈ cs.parabolic J := mem_parabolic_of_mem_leftInversions cs hxJ hrL
      have hr_mem : r ∈ Subgroup.closure
          {t ∈ (cs.parabolic J ⊓ H : Set W) | cs.IsReflection t} :=
        Subgroup.subset_closure ⟨⟨hrJ, hrH⟩, hr_refl⟩
      have hrx_len : cs.length (r * x) < cs.length x := (cs.mem_leftInversions.mp hrL).2
      have hrx_mem : r * x ∈ cs.parabolic J ⊓ H :=
        ⟨mul_mem hrJ hxJ, mul_mem hrH hxH⟩
      have hrx_cl := ih (cs.length (r * x)) (hxlen ▸ hrx_len) (r * x) hrx_mem rfl
      have hxeq : x = r * (r * x) := by
        rw [← mul_assoc, hr_refl.mul_self, one_mul]
      rw [hxeq]
      exact mul_mem hr_mem hrx_cl

section MonodromicDihedral

variable {O : Type*} [MulAction Wᵐᵒᵖ O]

/-- The intersection `W_{s,t}^{\mathscr{L}} = W_{\{s,t\}} ∩ W_{\mathscr{L}}^\circ` inside the
rank-two parabolic subgroup `W_{\{s,t\}}`. -/
def endoscopicDihedralSubgroup (L : O) (s t : B) : Subgroup W :=
  cs.parabolic {s, t} ⊓ cs.endoscopicSubgroup L

theorem endoscopicDihedralSubgroup_def (L : O) (s t : B) :
    endoscopicDihedralSubgroup cs L s t = cs.parabolic {s, t} ⊓ cs.endoscopicSubgroup L := by
  rfl

@[simp, grind =]
theorem mem_endoscopicDihedralSubgroup_iff (L : O) (s t : B) (w : W) :
    w ∈ endoscopicDihedralSubgroup cs L s t ↔
      w ∈ cs.parabolic {s, t} ∧ w ∈ cs.endoscopicSubgroup L := by
  exact Iff.rfl

/-- `endoscopicDihedralSubgroup cs L s t` is a reflection subgroup of `cs`. -/
theorem isReflectionSubgroup_endoscopicDihedralSubgroup (L : O) (s t : B) :
    cs.IsReflectionSubgroup (endoscopicDihedralSubgroup cs L s t) :=
  isReflectionSubgroup_parabolic_inf cs {s, t} (cs.isReflectionSubgroup_endoscopicSubgroup L)

private def dihedralPairMap (s t : B) (m : ℕ) : Bool × Fin m → cs.parabolic {s, t}
  | (false, k) =>
    ⟨(cs.simple s * cs.simple t) ^ k.val,
      pow_mem (mul_mem (cs.simple_mem_parabolic (by simp))
        (cs.simple_mem_parabolic (by simp))) _⟩
  | (true, k) =>
    ⟨cs.simple s * (cs.simple s * cs.simple t) ^ k.val,
      mul_mem (cs.simple_mem_parabolic (by simp))
        (pow_mem (mul_mem (cs.simple_mem_parabolic (by simp))
          (cs.simple_mem_parabolic (by simp))) _)⟩

private lemma dihedralPairMap_bijective {s t : B} (hm : 0 < M.M s t) :
    Function.Bijective (dihedralPairMap cs s t (M.M s t)) := by
  set ss := cs.simple s
  set st := cs.simple t
  set m := M.M s t
  have hord : orderOf (ss * st) = m := cs.orderOf_simple_mul_simple s t
  have hpowm : (ss * st) ^ m = 1 := cs.simple_mul_simple_pow s t
  have hpar_even : ∀ j : ℕ, cs.lengthParity ((ss * st) ^ j) = 1 := fun j ↦ by
    rw [map_pow, map_mul, cs.lengthParity_simple, cs.lengthParity_simple, ← ofAdd_add]
    have hz : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hz, ofAdd_zero, one_pow]
  have hpar_odd : ∀ k : ℕ,
      cs.lengthParity (ss * (ss * st) ^ k) = Multiplicative.ofAdd (1 : ZMod 2) := fun k ↦ by
    rw [map_mul, cs.lengthParity_simple, hpar_even, mul_one]
  constructor
  · rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
    have hv : (dihedralPairMap cs s t m (b₁, k₁) : W) =
        (dihedralPairMap cs s t m (b₂, k₂) : W) := congrArg Subtype.val h
    cases b₁ <;> cases b₂
    · simp only [dihedralPairMap] at hv
      have hk : k₁.val = k₂.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsub : (ss * st) ^ (k₂.val - k₁.val) = 1 := by
            have hpow : (ss * st) ^ k₁.val * (ss * st) ^ (k₂.val - k₁.val) =
                (ss * st) ^ k₁.val := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le, ← hv]
            exact mul_left_cancel (by rw [mul_one]; exact hpow)
          have hdvd := orderOf_dvd_of_pow_eq_one hsub
          rw [hord] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hsub : (ss * st) ^ (k₁.val - k₂.val) = 1 := by
            have hpow : (ss * st) ^ k₂.val * (ss * st) ^ (k₁.val - k₂.val) =
                (ss * st) ^ k₂.val := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le, hv]
            exact mul_left_cancel (by rw [mul_one]; exact hpow)
          have hdvd := orderOf_dvd_of_pow_eq_one hsub
          rw [hord] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
      exact Prod.ext rfl (Fin.ext hk)
    · simp only [dihedralPairMap] at hv
      have hp := congrArg cs.lengthParity hv
      rw [hpar_even, hpar_odd] at hp
      exact absurd hp (by decide)
    · simp only [dihedralPairMap] at hv
      have hp := congrArg cs.lengthParity hv
      rw [hpar_odd, hpar_even] at hp
      exact absurd hp (by decide)
    · simp only [dihedralPairMap] at hv
      have hv' : (ss * st) ^ k₁.val = (ss * st) ^ k₂.val := mul_left_cancel hv
      have hk : k₁.val = k₂.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsub : (ss * st) ^ (k₂.val - k₁.val) = 1 := by
            have hpow : (ss * st) ^ k₁.val * (ss * st) ^ (k₂.val - k₁.val) =
                (ss * st) ^ k₁.val := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le, ← hv']
            exact mul_left_cancel (by rw [mul_one]; exact hpow)
          have hdvd := orderOf_dvd_of_pow_eq_one hsub
          rw [hord] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hsub : (ss * st) ^ (k₁.val - k₂.val) = 1 := by
            have hpow : (ss * st) ^ k₂.val * (ss * st) ^ (k₁.val - k₂.val) =
                (ss * st) ^ k₂.val := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le, hv']
            exact mul_left_cancel (by rw [mul_one]; exact hpow)
          have hdvd := orderOf_dvd_of_pow_eq_one hsub
          rw [hord] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
      exact Prod.ext rfl (Fin.ext hk)
  · rintro ⟨w, hw⟩
    obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
    suffices h : ∀ (ω : List B), (∀ i ∈ ω, i ∈ ({s, t} : Set B)) →
        ∃ p : Bool × Fin m, (dihedralPairMap cs s t m p : W) = cs.wordProd ω by
      obtain ⟨p, hp⟩ := h ω hω
      exact ⟨p, Subtype.ext hp⟩
    intro ω hω
    induction ω with
    | nil => exact ⟨(false, ⟨0, hm⟩), by simp [dihedralPairMap]⟩
    | cons a ω ih =>
      have ha : a = s ∨ a = t := by simpa using hω a (by simp)
      have hω' : ∀ i ∈ ω, i ∈ ({s, t} : Set B) := fun i hi ↦
        hω i (List.mem_cons_of_mem a hi)
      obtain ⟨⟨b, k⟩, hk⟩ := ih hω'
      rw [cs.wordProd_cons, ← hk]
      rcases ha with ha | ha
      · rw [ha]
        cases b
        · exact ⟨(true, k), rfl⟩
        · refine ⟨(false, k), ?_⟩
          simp only [dihedralPairMap, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      · rw [ha]
        cases b
        · by_cases hk1 : k.val + 1 < m
          · refine ⟨(true, ⟨k.val + 1, hk1⟩), ?_⟩
            simp only [dihedralPairMap]
            symm
            calc
              st * (ss * st) ^ k.val
                  = (ss * ss) * st * (ss * st) ^ k.val := by
                    rw [cs.simple_mul_simple_self, one_mul]
              _ = ss * ((ss * st) * (ss * st) ^ k.val) := by simp only [mul_assoc]
              _ = ss * (ss * st) ^ (k.val + 1) := by rw [← pow_succ']
          · have hk_eq : k.val + 1 = m := by omega
            refine ⟨(true, ⟨0, hm⟩), ?_⟩
            simp only [dihedralPairMap, pow_zero, mul_one]
            symm
            calc
              st * (ss * st) ^ k.val
                  = (ss * ss) * st * (ss * st) ^ k.val := by
                    rw [cs.simple_mul_simple_self, one_mul]
              _ = ss * ((ss * st) * (ss * st) ^ k.val) := by simp only [mul_assoc]
              _ = ss * (ss * st) ^ (k.val + 1) := by rw [← pow_succ']
              _ = ss := by rw [hk_eq, hpowm, mul_one]
        · cases hk0 : k.val with
          | zero =>
            refine ⟨(false, ⟨m - 1, Nat.sub_lt hm one_pos⟩), ?_⟩
            simp only [dihedralPairMap, hk0, pow_zero, mul_one]
            have hmul : st * ss = (ss * st) ^ (m - 1) := by
              have hinv : (st * ss) * (ss * st) = 1 := by
                calc
                  (st * ss) * (ss * st) = st * (ss * ss) * st := by group
                  _ = st * st := by rw [cs.simple_mul_simple_self, mul_one]
                  _ = 1 := cs.simple_mul_simple_self t
              have hm1 : (ss * st) ^ (m - 1) * (ss * st) = 1 := by
                rw [← pow_succ, Nat.sub_add_cancel hm, hpowm]
              exact mul_right_cancel (hinv.trans hm1.symm)
            exact hmul.symm
          | succ r =>
            refine ⟨(false, ⟨r, by omega⟩), ?_⟩
            simp only [dihedralPairMap, hk0, pow_succ']
            symm
            calc
              st * (ss * ((ss * st) * (ss * st) ^ r))
                  = (st * (ss * ss) * st) * (ss * st) ^ r := by simp only [mul_assoc]
              _ = (ss * st) ^ r := by
                  rw [cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self, one_mul]

/-- If `M.M s t > 0`, the rank-two parabolic subgroup `cs.parabolic {s, t}` is finite. -/
theorem finite_parabolic_pair {s t : B} (hm : 0 < M.M s t) :
    Finite (cs.parabolic {s, t}) :=
  Finite.of_equiv (Bool × Fin (M.M s t))
    (Equiv.ofBijective (dihedralPairMap cs s t (M.M s t)) (dihedralPairMap_bijective cs hm))

/-- If `M.M s t > 0`, the cardinality of `cs.parabolic {s, t}` is `2 * M.M s t`. -/
theorem natCard_parabolic_pair {s t : B} (hm : 0 < M.M s t) :
    Nat.card (cs.parabolic {s, t}) = 2 * M.M s t := by
  have heq := Nat.card_eq_of_bijective _ (dihedralPairMap_bijective cs hm)
  rw [← heq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The endoscopic order `v_{s,t}^{\mathscr{L}}` of the dihedral pair `(s, t)` at `L`, defined as
half the cardinality of `W_{s,t}^{\mathscr{L}} = W_{\{s,t\}} ∩ W_{\mathscr{L}}^\circ`
(yielding `0` when `W_{s,t}^{\mathscr{L}}` is trivial or infinite). -/
noncomputable def endoscopicOrder (L : O) (s t : B) : ℕ :=
  Nat.card (endoscopicDihedralSubgroup cs L s t) / 2

theorem endoscopicOrder_def (L : O) (s t : B) :
    endoscopicOrder cs L s t = Nat.card (endoscopicDihedralSubgroup cs L s t) / 2 := by
  rfl

/-- When `M.M s t > 0` and `0 < endoscopicOrder cs L s t`, the endoscopic order divides
`M.M s t` (and `1 < Nat.card (endoscopicDihedralSubgroup cs L s t)`). -/
theorem endoscopicOrder_dvd {L : O} {s t : B} (hm : 0 < M.M s t)
    (hv : 0 < endoscopicOrder cs L s t) :
    endoscopicOrder cs L s t ∣ M.M s t := by
  have : Finite (cs.parabolic {s, t}) := finite_parabolic_pair cs hm
  set H := endoscopicDihedralSubgroup cs L s t
  have hH_le : H ≤ cs.parabolic {s, t} := inf_le_left
  have : Finite H := Finite.of_injective (Subgroup.inclusion hH_le)
    (Subgroup.inclusion_injective hH_le)
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    have hcard : Nat.card H = 1 := by rw [hbot]; simp
    rw [endoscopicOrder_def] at hv
    change Nat.card H / 2 > 0 at hv
    omega
  have hH_refl : cs.IsReflectionSubgroup H :=
    isReflectionSubgroup_endoscopicDihedralSubgroup cs L s t
  have hH_eq : Subgroup.closure {r ∈ (H : Set W) | cs.IsReflection r} = H :=
    cs.isReflectionSubgroup_iff.mp hH_refl
  have hex_refl : ∃ r : W, r ∈ H ∧ cs.IsReflection r := by
    by_contra hno
    push Not at hno
    have hemp : {r ∈ (H : Set W) | cs.IsReflection r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hrH, hr⟩; exact hno r hrH hr
    have hbot : H = ⊥ := by rw [← hH_eq, hemp, Subgroup.closure_empty]
    exact hH_ne hbot
  obtain ⟨r, hrH, hr_refl⟩ := hex_refl
  have hr_ord : orderOf (⟨r, hrH⟩ : H) = 2 := by
    have hne1 : (⟨r, hrH⟩ : H) ≠ 1 := by
      intro h
      have hre : r = 1 := congrArg Subtype.val h
      exact cs.not_isReflection_one (hre ▸ hr_refl)
    have hsq : (⟨r, hrH⟩ : H) ^ 2 = 1 := by
      ext; simp [sq, hr_refl.mul_self]
    exact orderOf_eq_prime hsq hne1
  have h2dvd : 2 ∣ Nat.card H := by
    rw [← hr_ord]
    exact orderOf_dvd_natCard (⟨r, hrH⟩ : H)
  have hdvd_par : Nat.card H ∣ Nat.card (cs.parabolic {s, t}) := by
    let H' : Subgroup (cs.parabolic {s, t}) := H.subgroupOf (cs.parabolic {s, t})
    have hbi : Function.Bijective (fun x : H' ↦ (⟨x.1.1, x.2⟩ : H)) := by
      refine ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : H ↦ (z : W)) h)),
        fun a ↦ ?_⟩
      exact ⟨⟨⟨a.1, hH_le a.2⟩, a.2⟩, rfl⟩
    rw [← Nat.card_eq_of_bijective _ hbi]
    exact Subgroup.card_subgroup_dvd_card H'
  rw [natCard_parabolic_pair cs hm] at hdvd_par
  obtain ⟨v, hv_eq⟩ := h2dvd
  have hv_ord : endoscopicOrder cs L s t = v := by
    rw [endoscopicOrder_def]
    change Nat.card H / 2 = v
    omega
  rw [hv_ord]
  rw [hv_eq] at hdvd_par
  exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd_par

end MonodromicDihedral

end ReflectionConjugations

/-! ### Coxeter pre-realizations and restriction to reflection subgroups -/

section PreRealizations

/-- A pre-realization of a Coxeter system `(W, S)` on a finite-rank free `k`-module `h`,
consisting of a linear `W`-representation `rep : W →* (h ≃ₗ[k] h)`, simple coroots `α_s^∨ ∈ h`,
and simple roots `α_s ∈ h*` satisfying `⟨α_s^∨, α_s⟩ = 2`, the reflection formula
`s • v = v - α_s(v) • α_s^∨`, and Demazure surjectivity of every `α_s : h → k`. -/
structure CoxeterPreRealization {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] where
  /-- `h` is a free `k`-module. -/
  free : Module.Free k h
  /-- `h` is finitely generated over `k`. -/
  finite : Module.Finite k h
  /-- The linear action of `W` on `h`. -/
  rep : W →* (h ≃ₗ[k] h)
  /-- Simple coroots `α_s^∨ ∈ h`. -/
  coroot : B → h
  /-- Simple roots `α_s ∈ Module.Dual k h`. -/
  root : B → Module.Dual k h
  /-- Diagonal Cartan pairing `⟨α_s^∨, α_s⟩ = 2`. -/
  pair_self : ∀ s : B, root s (coroot s) = 2
  /-- Simple reflection formula `s(v) = v - ⟨v, α_s⟩ α_s^∨`. -/
  simple_rep : ∀ (s : B) (v : h), rep (cs.simple s) v = v - root s v • coroot s
  /-- Demazure surjectivity: every simple root `α_s : h → k` is surjective. -/
  demazureSurj : ∀ s : B, Function.Surjective (root s)

namespace CoxeterPreRealization

section Basic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]

/-- Constructs a `CoxeterPreRealization` from an existing `[DistribMulAction W h]` and
`[SMulCommClass W k h]`. -/
def ofDistribMulAction [Module.Free k h] [Module.Finite k h]
    [DistribMulAction W h] [SMulCommClass W k h]
    (coroot : B → h) (root : B → Module.Dual k h)
    (pair_self : ∀ s : B, root s (coroot s) = 2)
    (simple_smul : ∀ (s : B) (v : h), cs.simple s • v = v - root s v • coroot s)
    (demazureSurj : ∀ s : B, Function.Surjective (root s)) :
    CoxeterPreRealization cs k h where
  free := inferInstance
  finite := inferInstance
  rep :=
    { toFun := fun w ↦ DistribMulAction.toLinearEquiv k h w
      map_one' := by ext v; simp
      map_mul' := fun x y ↦ by ext v; simp [mul_smul] }
  coroot := coroot
  root := root
  pair_self := pair_self
  simple_rep := fun s v ↦ simple_smul s v
  demazureSurj := demazureSurj

@[simp]
theorem ofDistribMulAction_rep_apply [Module.Free k h] [Module.Finite k h]
    [DistribMulAction W h] [SMulCommClass W k h]
    (coroot : B → h) (root : B → Module.Dual k h)
    (pair_self : ∀ s : B, root s (coroot s) = 2)
    (simple_smul : ∀ (s : B) (v : h), cs.simple s • v = v - root s v • coroot s)
    (demazureSurj : ∀ s : B, Function.Surjective (root s)) (w : W) (v : h) :
    (ofDistribMulAction (cs := cs) coroot root pair_self simple_smul demazureSurj).rep w v =
      w • v := by
  rfl

@[simp]
theorem ofDistribMulAction_coroot [Module.Free k h] [Module.Finite k h]
    [DistribMulAction W h] [SMulCommClass W k h]
    (coroot : B → h) (root : B → Module.Dual k h)
    (pair_self : ∀ s : B, root s (coroot s) = 2)
    (simple_smul : ∀ (s : B) (v : h), cs.simple s • v = v - root s v • coroot s)
    (demazureSurj : ∀ s : B, Function.Surjective (root s)) :
    (ofDistribMulAction (cs := cs) coroot root pair_self simple_smul demazureSurj).coroot =
      coroot := by
  rfl

@[simp]
theorem ofDistribMulAction_root [Module.Free k h] [Module.Finite k h]
    [DistribMulAction W h] [SMulCommClass W k h]
    (coroot : B → h) (root : B → Module.Dual k h)
    (pair_self : ∀ s : B, root s (coroot s) = 2)
    (simple_smul : ∀ (s : B) (v : h), cs.simple s • v = v - root s v • coroot s)
    (demazureSurj : ∀ s : B, Function.Surjective (root s)) :
    (ofDistribMulAction (cs := cs) coroot root pair_self simple_smul demazureSurj).root =
      root := by
  rfl

/-- The `DistribMulAction W h` induced by `P.rep` (explicit `def`, not a global instance). -/
@[instance_reducible]
def toDistribMulAction (P : CoxeterPreRealization cs k h) : DistribMulAction W h where
  smul w v := P.rep w v
  one_smul v := by change P.rep 1 v = v; simp
  mul_smul x y v := by change P.rep (x * y) v = P.rep x (P.rep y v); simp
  smul_zero w := map_zero (P.rep w)
  smul_add w u v := map_add (P.rep w) u v

@[simp]
theorem toDistribMulAction_smul (P : CoxeterPreRealization cs k h) (w : W) (v : h) :
    P.toDistribMulAction.smul w v = P.rep w v := by
  rfl

/-- Over a nontrivial ring, every simple root `P.root s` is nonzero by Demazure surjectivity. -/
theorem root_ne_zero [Nontrivial k] (P : CoxeterPreRealization cs k h) (s : B) :
    P.root s ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := P.demazureSurj s 1
  rw [h0, LinearMap.zero_apply] at hv
  exact zero_ne_one hv

/-- The Cartan matrix entry `a_{s,t} = ⟨α_s^∨, α_t⟩` of a pre-realization. -/
def cartanMatrix (P : CoxeterPreRealization cs k h) (s t : B) : k :=
  P.root t (P.coroot s)

theorem cartanMatrix_def (P : CoxeterPreRealization cs k h) :
    P.cartanMatrix = fun s t ↦ P.root t (P.coroot s) := by
  rfl

@[simp, grind =]
theorem cartanMatrix_apply (P : CoxeterPreRealization cs k h) (s t : B) :
    P.cartanMatrix s t = P.root t (P.coroot s) := by
  rfl

theorem cartanMatrix_self (P : CoxeterPreRealization cs k h) (s : B) :
    P.cartanMatrix s s = 2 := P.pair_self s

/-- Faithfulness of a pre-realization: the representation `W →* (h ≃ₗ[k] h)` is injective. -/
def IsFaithfulRealization (P : CoxeterPreRealization cs k h) : Prop :=
  Function.Injective P.rep

theorem isFaithfulRealization_def (P : CoxeterPreRealization cs k h) :
    P.IsFaithfulRealization = Function.Injective P.rep := by
  rfl

@[simp, grind =]
theorem isFaithfulRealization_iff (P : CoxeterPreRealization cs k h) :
    P.IsFaithfulRealization ↔ Function.Injective P.rep := by
  exact Iff.rfl

/-- The contragredient left action of `w : W` on the dual module `Module.Dual k h`,
sending `α ↦ (v ↦ α (w⁻¹ • v))`. -/
def dualEquiv (P : CoxeterPreRealization cs k h) (w : W) :
    Module.Dual k h ≃ₗ[k] Module.Dual k h :=
  (P.rep w⁻¹).dualMap

theorem dualEquiv_def (P : CoxeterPreRealization cs k h) (w : W) :
    P.dualEquiv w = (P.rep w⁻¹).dualMap := by
  rfl

@[simp, grind =]
theorem dualEquiv_apply (P : CoxeterPreRealization cs k h) (w : W) (α : Module.Dual k h)
    (v : h) :
    P.dualEquiv w α v = α (P.rep w⁻¹ v) := by
  rfl

/-- `P.dualEquiv` as a group homomorphism `W →* (Module.Dual k h ≃ₗ[k] Module.Dual k h)`. -/
def dualHom (P : CoxeterPreRealization cs k h) :
    W →* (Module.Dual k h ≃ₗ[k] Module.Dual k h) where
  toFun := P.dualEquiv
  map_one' := by ext α v; simp
  map_mul' x y := by ext α v; simp [mul_inv_rev]

@[simp]
theorem dualHom_apply (P : CoxeterPreRealization cs k h) (w : W) :
    P.dualHom w = P.dualEquiv w := by
  rfl

@[simp]
theorem dualEquiv_one (P : CoxeterPreRealization cs k h) (α : Module.Dual k h) :
    P.dualEquiv 1 α = α := by ext v; simp

@[simp]
theorem dualEquiv_mul (P : CoxeterPreRealization cs k h) (x y : W) (α : Module.Dual k h) :
    P.dualEquiv (x * y) α = P.dualEquiv x (P.dualEquiv y α) := by
  ext v; simp [mul_inv_rev]

@[simp]
theorem dualEquiv_inv (P : CoxeterPreRealization cs k h) (w : W) :
    (P.dualEquiv w).symm = P.dualEquiv w⁻¹ := by
  apply LinearEquiv.ext
  intro α
  rw [LinearEquiv.symm_apply_eq]
  simp [← dualEquiv_mul]

/-- `W`-invariance of the canonical pairing `⟨P.rep w v, P.dualEquiv w α⟩ = ⟨v, α⟩`. -/
theorem pair_dualEquiv (P : CoxeterPreRealization cs k h) (w : W) (α : Module.Dual k h)
    (v : h) :
    P.dualEquiv w α (P.rep w v) = α v := by
  rw [dualEquiv_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

/-- Simple reflection action on dual elements: `s(α) = α - ⟨α_s^∨, α⟩ α_s`. -/
@[simp]
theorem dualEquiv_simple (P : CoxeterPreRealization cs k h) (s : B)
    (α : Module.Dual k h) :
    P.dualEquiv (cs.simple s) α = α - α (P.coroot s) • P.root s := by
  ext v
  rw [dualEquiv_apply, cs.inv_simple, P.simple_rep, map_sub, map_smul, smul_eq_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- `s(α_s) = -α_s` for every simple root `α_s`. -/
theorem dualEquiv_simple_root (P : CoxeterPreRealization cs k h) (s : B) :
    P.dualEquiv (cs.simple s) (P.root s) = -P.root s := by
  rw [dualEquiv_simple, P.pair_self s]
  ext v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply]
  ring

/-- `s(α_s^∨) = -α_s^∨` for every simple coroot `α_s^∨`. -/
@[simp]
theorem rep_simple_coroot (P : CoxeterPreRealization cs k h) (s : B) :
    P.rep (cs.simple s) (P.coroot s) = -P.coroot s := by
  rw [P.simple_rep, P.pair_self s, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- Restricts a pre-realization of `W` to a reflection subgroup `H` via a chosen reflection
conjugation `d : ReflectionConjugation cs H`. -/
def restrictToReflectionSubgroup (P : CoxeterPreRealization cs k h) {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (d : ReflectionConjugation cs H) :
    CoxeterPreRealization (cs.reflectionSubgroupSystem hH) k h where
  free := P.free
  finite := P.finite
  rep := P.rep.comp H.subtype
  coroot s' := P.rep (d.conjElem s') (P.coroot (d.simpleIndex s'))
  root s' := P.dualEquiv (d.conjElem s') (P.root (d.simpleIndex s'))
  pair_self s' := by
    rw [P.pair_dualEquiv, P.pair_self]
  simple_rep s' v := by
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      cs.reflectionSubgroupSystem_simple, d.conj_eq s']
    calc
      P.rep (d.conjElem s' * cs.simple (d.simpleIndex s') * (d.conjElem s')⁻¹) v
          = P.rep (d.conjElem s')
              (P.rep (cs.simple (d.simpleIndex s')) (P.rep (d.conjElem s')⁻¹ v)) := by
            simp [map_mul]
      _ = P.rep (d.conjElem s') (P.rep (d.conjElem s')⁻¹ v -
            P.root (d.simpleIndex s') (P.rep (d.conjElem s')⁻¹ v) •
              P.coroot (d.simpleIndex s')) := by
            rw [P.simple_rep]
      _ = v - (P.dualEquiv (d.conjElem s') (P.root (d.simpleIndex s'))) v •
            P.rep (d.conjElem s') (P.coroot (d.simpleIndex s')) := by
            rw [map_sub, map_smul, dualEquiv_apply, ← mul_apply_eq_comp, ← map_mul,
              mul_inv_cancel, map_one]
            rfl
  demazureSurj s' c := by
    obtain ⟨v, hv⟩ := P.demazureSurj (d.simpleIndex s') c
    exact ⟨P.rep (d.conjElem s') v, by rw [P.pair_dualEquiv, hv]⟩

@[simp]
theorem restrictToReflectionSubgroup_rep (P : CoxeterPreRealization cs k h) {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (d : ReflectionConjugation cs H) (w : H) :
    (P.restrictToReflectionSubgroup hH d).rep w = P.rep w.1 := by
  rfl

@[simp]
theorem restrictToReflectionSubgroup_coroot (P : CoxeterPreRealization cs k h) {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (d : ReflectionConjugation cs H)
    (s' : cs.canonicalGenerators H) :
    (P.restrictToReflectionSubgroup hH d).coroot s' =
      P.rep (d.conjElem s') (P.coroot (d.simpleIndex s')) := by
  rfl

@[simp]
theorem restrictToReflectionSubgroup_root (P : CoxeterPreRealization cs k h) {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (d : ReflectionConjugation cs H)
    (s' : cs.canonicalGenerators H) :
    (P.restrictToReflectionSubgroup hH d).root s' =
      P.dualEquiv (d.conjElem s') (P.root (d.simpleIndex s')) := by
  rfl

end Basic

section ReflectionUniqueness

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {k h : Type*} [CommRing k] [IsDomain k] [AddCommGroup h] [Module k h]

private lemma smul_eq_zero_of_free (P : CoxeterPreRealization cs k h) {c : k} {v : h}
    (hv : v ≠ 0) (hcv : c • v = 0) : c = 0 := by
  have := P.free
  let b := Module.Free.chooseBasis k h
  have hne : b.repr v ≠ 0 := fun h0 ↦ hv (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  have hcoord : (b.repr (c • v)) i = 0 := by rw [hcv, map_zero, Finsupp.zero_apply]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoord
  exact (mul_eq_zero.mp hcoord).resolve_right hi

private lemma smul_left_inj_of_free (P : CoxeterPreRealization cs k h) {c d : k} {v : h}
    (hv : v ≠ 0) (hcd : c • v = d • v) : c = d := by
  rw [← sub_eq_zero]
  exact smul_eq_zero_of_free P hv (by rw [sub_smul, hcd, sub_self])

/-- Over a domain, if `P.coroot s ≠ 0` and `w s w⁻¹ = x t x⁻¹`, then `(w α_s, w α_s^∨)`
differs from `(x α_t, x α_t^∨)` by inverse units `(u, u⁻¹)` in `kˣ`. -/
theorem conj_root_coroot_eq_units_smul (P : CoxeterPreRealization cs k h) {w x : W} {s t : B}
    (hs : P.coroot s ≠ 0) (hconj : w * cs.simple s * w⁻¹ = x * cs.simple t * x⁻¹) :
    ∃ u : kˣ,
      P.dualEquiv w (P.root s) = (u : k) • P.dualEquiv x (P.root t) ∧
      P.rep w (P.coroot s) = ((u⁻¹ : kˣ) : k) • P.rep x (P.coroot t) := by
  set α₁ := P.dualEquiv w (P.root s)
  set c₁ := P.rep w (P.coroot s)
  set α₂ := P.dualEquiv x (P.root t)
  set c₂ := P.rep x (P.coroot t)
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hs ((P.rep w).injective (h0.trans (map_zero _).symm))
  have hact (v : h) : α₁ v • c₁ = α₂ v • c₂ := by
    have hrep := congrArg (fun g ↦ P.rep g v) hconj
    have heq1 : P.rep (w * cs.simple s * w⁻¹) v = v - α₁ v • c₁ := by
      calc
        P.rep (w * cs.simple s * w⁻¹) v
            = P.rep w (P.rep (cs.simple s) (P.rep w⁻¹ v)) := by simp [map_mul]
        _ = P.rep w (P.rep w⁻¹ v - P.root s (P.rep w⁻¹ v) • P.coroot s) := by rw [P.simple_rep]
        _ = v - α₁ v • c₁ := by
            rw [map_sub, map_smul, ← dualEquiv_apply, ← mul_apply_eq_comp, ← map_mul,
              mul_inv_cancel, map_one]
            rfl
    have heq2 : P.rep (x * cs.simple t * x⁻¹) v = v - α₂ v • c₂ := by
      calc
        P.rep (x * cs.simple t * x⁻¹) v
            = P.rep x (P.rep (cs.simple t) (P.rep x⁻¹ v)) := by simp [map_mul]
        _ = P.rep x (P.rep x⁻¹ v - P.root t (P.rep x⁻¹ v) • P.coroot t) := by rw [P.simple_rep]
        _ = v - α₂ v • c₂ := by
            rw [map_sub, map_smul, ← dualEquiv_apply, ← mul_apply_eq_comp, ← map_mul,
              mul_inv_cancel, map_one]
            rfl
    rw [heq1, heq2] at hrep
    exact sub_right_inj.mp hrep
  obtain ⟨u₁, hu₁⟩ := P.demazureSurj s 1
  obtain ⟨u₂, hu₂⟩ := P.demazureSurj t 1
  have h1 : α₁ (P.rep w u₁) = 1 := by simp [α₁, hu₁]
  have h2 : α₂ (P.rep x u₂) = 1 := by simp [α₂, hu₂]
  set l₁ : k := α₂ (P.rep w u₁)
  set l₂ : k := α₁ (P.rep x u₂)
  have hc12 : c₁ = l₁ • c₂ := by simpa [h1, l₁] using hact (P.rep w u₁)
  have hc21 : c₂ = l₂ • c₁ := by simpa [h2, l₂] using (hact (P.rep x u₂)).symm
  have hmul_id : (1 : k) • c₁ = (l₁ * l₂) • c₁ := by
    calc
      (1 : k) • c₁ = c₁ := one_smul k c₁
      _ = l₁ • c₂ := hc12
      _ = l₁ • (l₂ • c₁) := by rw [hc21]
      _ = (l₁ * l₂) • c₁ := (mul_smul l₁ l₂ c₁).symm
  have hlam : l₁ * l₂ = 1 := (smul_left_inj_of_free P hc₁_ne hmul_id).symm
  let u : kˣ := ⟨l₂, l₁, mul_comm l₁ l₂ ▸ hlam, hlam⟩
  refine ⟨u, ?_, ?_⟩
  · ext v
    have hv := hact v
    rw [hc21, ← mul_smul] at hv
    have hcoeff := smul_left_inj_of_free P hc₁_ne hv
    simpa [u, LinearMap.smul_apply, smul_eq_mul, mul_comm] using hcoeff
  · simpa [u] using hc12

/-- Over a domain with non-vanishing coroots, the product `⟨α_r^∨, α_{r'}⟩ ⟨α_{r'}^∨, α_r⟩` is
independent of the conjugating representatives of `r` and `r'`. -/
theorem cartanMatrix_prod_wellDefined (P : CoxeterPreRealization cs k h)
    {w₁ x₁ w₂ x₂ : W} {s₁ t₁ s₂ t₂ : B}
    (hs₁ : P.coroot s₁ ≠ 0) (hs₂ : P.coroot s₂ ≠ 0)
    (h₁ : w₁ * cs.simple s₁ * w₁⁻¹ = x₁ * cs.simple t₁ * x₁⁻¹)
    (h₂ : w₂ * cs.simple s₂ * w₂⁻¹ = x₂ * cs.simple t₂ * x₂⁻¹) :
    (P.dualEquiv w₂ (P.root s₂)) (P.rep w₁ (P.coroot s₁)) *
        (P.dualEquiv w₁ (P.root s₁)) (P.rep w₂ (P.coroot s₂)) =
      (P.dualEquiv x₂ (P.root t₂)) (P.rep x₁ (P.coroot t₁)) *
        (P.dualEquiv x₁ (P.root t₁)) (P.rep x₂ (P.coroot t₂)) := by
  obtain ⟨u, hu_r, hu_c⟩ := conj_root_coroot_eq_units_smul P hs₁ h₁
  obtain ⟨v, hv_r, hv_c⟩ := conj_root_coroot_eq_units_smul P hs₂ h₂
  rw [hu_r, hu_c, hv_r, hv_c]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  calc
    ((u⁻¹ : kˣ) : k) * ((v : k) * (P.dualEquiv x₂ (P.root t₂)) (P.rep x₁ (P.coroot t₁))) *
      (((v⁻¹ : kˣ) : k) * ((u : k) * (P.dualEquiv x₁ (P.root t₁)) (P.rep x₂ (P.coroot t₂))))
        = (((u : k) * (u⁻¹ : kˣ)) * ((v : k) * (v⁻¹ : kˣ))) *
          ((P.dualEquiv x₂ (P.root t₂)) (P.rep x₁ (P.coroot t₁)) *
            (P.dualEquiv x₁ (P.root t₁)) (P.rep x₂ (P.coroot t₂))) := by ring
    _ = (P.dualEquiv x₂ (P.root t₂)) (P.rep x₁ (P.coroot t₁)) *
          (P.dualEquiv x₁ (P.root t₁)) (P.rep x₂ (P.coroot t₂)) := by
        rw [Units.mul_inv, Units.mul_inv, one_mul, one_mul]

end ReflectionUniqueness

end CoxeterPreRealization

end PreRealizations

/-! ### Abe, reflection-stable, monodromic, endoscopic, and balanced realizations -/

section RealizationConditions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]

/-- A pre-realization `P` is an *Abe realization* if for all distinct `s ≠ t` with finite order
`0 < M.M s t`, the two-colored quantum binomials `binom(M.M s t, j)_x` and `binom(M.M s t, j)_y`
vanish at `(-a_{s,t}, -a_{t,s})` for all `1 ≤ j < M.M s t`. -/
def IsAbeRealization (P : CoxeterPreRealization cs k h) : Prop :=
  ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (j : ℕ), 1 ≤ j → j < M.M s t →
    evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s) (quantumBinomX (M.M s t) j) = 0 ∧
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s) (quantumBinomY (M.M s t) j) = 0

theorem isAbeRealization_def (P : CoxeterPreRealization cs k h) :
    IsAbeRealization P =
      (∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (j : ℕ), 1 ≤ j → j < M.M s t →
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
          (quantumBinomX (M.M s t) j) = 0 ∧
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
          (quantumBinomY (M.M s t) j) = 0) := by
  rfl

@[simp, grind =]
theorem isAbeRealization_iff (P : CoxeterPreRealization cs k h) :
    IsAbeRealization P ↔
      ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (j : ℕ), 1 ≤ j → j < M.M s t →
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
          (quantumBinomX (M.M s t) j) = 0 ∧
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
          (quantumBinomY (M.M s t) j) = 0 := by
  exact Iff.rfl

/-- A pre-realization `P` is a *reflection-stable Abe realization* if for all distinct `s ≠ t`
with `0 < M.M s t` and every divisor `v > 1` of `M.M s t`, the `(M.M s t / v)`-twisted quantum
binomials `binom(v, j)_{x(m/v)}` and `binom(v, j)_{y(m/v)}` vanish at `(-a_{s,t}, -a_{t,s})` for
all `1 ≤ j < v`. -/
def IsReflectionStableAbe (P : CoxeterPreRealization cs k h) : Prop :=
  ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (v : ℕ), 1 < v → v ∣ M.M s t →
    ∀ (j : ℕ), 1 ≤ j → j < v →
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (twistedQuantumBinomX ((M.M s t / v : ℕ) : ℤ) v j) = 0 ∧
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (twistedQuantumBinomY ((M.M s t / v : ℕ) : ℤ) v j) = 0

theorem isReflectionStableAbe_def (P : CoxeterPreRealization cs k h) :
    IsReflectionStableAbe P =
      (∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (v : ℕ), 1 < v → v ∣ M.M s t →
        ∀ (j : ℕ), 1 ≤ j → j < v →
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomX ((M.M s t / v : ℕ) : ℤ) v j) = 0 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomY ((M.M s t / v : ℕ) : ℤ) v j) = 0) := by
  rfl

@[simp, grind =]
theorem isReflectionStableAbe_iff (P : CoxeterPreRealization cs k h) :
    IsReflectionStableAbe P ↔
      ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (v : ℕ), 1 < v → v ∣ M.M s t →
        ∀ (j : ℕ), 1 ≤ j → j < v →
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomX ((M.M s t / v : ℕ) : ℤ) v j) = 0 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomY ((M.M s t / v : ℕ) : ℤ) v j) = 0 := by
  exact Iff.rfl

/-- Every reflection-stable Abe realization is an Abe realization (taking `v = M.M s t`). -/
theorem IsReflectionStableAbe.isAbeRealization {P : CoxeterPreRealization cs k h}
    (hP : IsReflectionStableAbe P) : IsAbeRealization P := by
  intro s t hm hne j hj1 hjm
  have h1lt : 1 < M.M s t := by
    have hne1 := M.off_diagonal s t hne
    omega
  have hres := hP s t hm hne (M.M s t) h1lt dvd_rfl j hj1 hjm
  rw [Nat.div_self hm] at hres
  simpa [twistedQuantumBinomX_def, twistedQuantumBinomY_def] using hres

/-- A pre-realization `P` is a *monodromic Abe realization* with respect to a right `W`-set `O`
if for all distinct `s ≠ t` with `0 < M.M s t` and all `L : O` with positive endoscopic order
`v = endoscopicOrder cs L s t > 0`, the `(M.M s t / v)`-twisted quantum binomials vanish at
`(-a_{s,t}, -a_{t,s})` for all `1 ≤ j < v`. -/
def IsMonodromicAbe (P : CoxeterPreRealization cs k h) (O : Type*) [MulAction Wᵐᵒᵖ O] : Prop :=
  ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (L : O), 0 < endoscopicOrder cs L s t →
    ∀ (j : ℕ), 1 ≤ j → j < endoscopicOrder cs L s t →
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (twistedQuantumBinomX ((M.M s t / endoscopicOrder cs L s t : ℕ) : ℤ)
          (endoscopicOrder cs L s t) j) = 0 ∧
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (twistedQuantumBinomY ((M.M s t / endoscopicOrder cs L s t : ℕ) : ℤ)
          (endoscopicOrder cs L s t) j) = 0

theorem isMonodromicAbe_def (P : CoxeterPreRealization cs k h) (O : Type*)
    [MulAction Wᵐᵒᵖ O] :
    IsMonodromicAbe P O =
      (∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (L : O), 0 < endoscopicOrder cs L s t →
        ∀ (j : ℕ), 1 ≤ j → j < endoscopicOrder cs L s t →
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomX ((M.M s t / endoscopicOrder cs L s t : ℕ) : ℤ)
              (endoscopicOrder cs L s t) j) = 0 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomY ((M.M s t / endoscopicOrder cs L s t : ℕ) : ℤ)
              (endoscopicOrder cs L s t) j) = 0) := by
  rfl

@[simp, grind =]
theorem isMonodromicAbe_iff (P : CoxeterPreRealization cs k h) (O : Type*)
    [MulAction Wᵐᵒᵖ O] :
    IsMonodromicAbe P O ↔
      ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (L : O), 0 < endoscopicOrder cs L s t →
        ∀ (j : ℕ), 1 ≤ j → j < endoscopicOrder cs L s t →
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomX ((M.M s t / endoscopicOrder cs L s t : ℕ) : ℤ)
              (endoscopicOrder cs L s t) j) = 0 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumBinomY ((M.M s t / endoscopicOrder cs L s t : ℕ) : ℤ)
              (endoscopicOrder cs L s t) j) = 0 := by
  exact Iff.rfl

/-- Every reflection-stable Abe realization is a monodromic Abe realization for any `W`-set `O`.
-/
theorem IsReflectionStableAbe.isMonodromicAbe {P : CoxeterPreRealization cs k h}
    (hP : IsReflectionStableAbe P) (O : Type*) [MulAction Wᵐᵒᵖ O] :
    IsMonodromicAbe P O := by
  intro s t hm hne L hvpos j hj1 hjv
  by_cases hv1 : endoscopicOrder cs L s t = 1
  · omega
  · have hvgt : 1 < endoscopicOrder cs L s t := by omega
    exact hP s t hm hne _ hvgt (endoscopicOrder_dvd cs hm hvpos) j hj1 hjv

/-- A pre-realization `P` is an *endoscopic Abe realization* with respect to `O` if its
restriction along every reflection conjugation for every endoscopic subgroup
`W_{\mathscr{L}}^\circ` is an Abe realization. -/
def IsEndoscopicAbe (P : CoxeterPreRealization cs k h) (O : Type*) [MulAction Wᵐᵒᵖ O] : Prop :=
  ∀ (L : O) (d : ReflectionConjugation cs (cs.endoscopicSubgroup L)),
    IsAbeRealization
      (P.restrictToReflectionSubgroup (cs.isReflectionSubgroup_endoscopicSubgroup L) d)

theorem isEndoscopicAbe_def (P : CoxeterPreRealization cs k h) (O : Type*)
    [MulAction Wᵐᵒᵖ O] :
    IsEndoscopicAbe P O =
      (∀ (L : O) (d : ReflectionConjugation cs (cs.endoscopicSubgroup L)),
        IsAbeRealization
          (P.restrictToReflectionSubgroup
            (cs.isReflectionSubgroup_endoscopicSubgroup L) d)) := by
  rfl

@[simp, grind =]
theorem isEndoscopicAbe_iff (P : CoxeterPreRealization cs k h) (O : Type*)
    [MulAction Wᵐᵒᵖ O] :
    IsEndoscopicAbe P O ↔
      ∀ (L : O) (d : ReflectionConjugation cs (cs.endoscopicSubgroup L)),
        IsAbeRealization
          (P.restrictToReflectionSubgroup
            (cs.isReflectionSubgroup_endoscopicSubgroup L) d) := by
  exact Iff.rfl

section ConjugationIndependence

private lemma evalTwoColor_units_scale_quantumPairNat (u : kˣ) (a b : k) (n : ℕ) :
    evalTwoColor ((u : k) * a) (((u⁻¹ : kˣ) : k) * b) (quantumXNat n) =
        (if Even n then (u : k) else 1) * evalTwoColor a b (quantumXNat n) ∧
      evalTwoColor ((u : k) * a) (((u⁻¹ : kˣ) : k) * b) (quantumYNat n) =
        (if Even n then ((u⁻¹ : kˣ) : k) else 1) * evalTwoColor a b (quantumYNat n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hpar2 : Even (m + 2) ↔ Even m :=
        ⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩
      have hpar1 : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
      rw [quantumXNat_succ_succ, quantumYNat_succ_succ]
      simp only [map_sub, map_mul, evalTwoColor_varX, evalTwoColor_varY, h1.1, h1.2, h0.1, h0.2,
        hpar2, hpar1]
      by_cases hm : Even m
      · simp only [hm, ↓reduceIte, not_true_eq_false]
        constructor <;> ring
      · simp only [hm, ↓reduceIte, not_false_eq_true]
        constructor
        · calc
            (u : k) * a * (((u⁻¹ : kˣ) : k) * evalTwoColor a b (quantumYNat (m + 1))) -
                1 * evalTwoColor a b (quantumXNat m)
                = ((u : k) * (u⁻¹ : kˣ)) * (a * evalTwoColor a b (quantumYNat (m + 1))) -
                  evalTwoColor a b (quantumXNat m) := by ring
            _ = 1 * (a * evalTwoColor a b (quantumYNat (m + 1)) -
                  evalTwoColor a b (quantumXNat m)) := by
                rw [Units.mul_inv]; ring
        · calc
            ((u⁻¹ : kˣ) : k) * b * ((u : k) * evalTwoColor a b (quantumXNat (m + 1))) -
                1 * evalTwoColor a b (quantumYNat m)
                = ((u : k) * (u⁻¹ : kˣ)) * (b * evalTwoColor a b (quantumXNat (m + 1))) -
                  evalTwoColor a b (quantumYNat m) := by ring
            _ = 1 * (b * evalTwoColor a b (quantumXNat (m + 1)) -
                  evalTwoColor a b (quantumYNat m)) := by
                rw [Units.mul_inv]; ring

private lemma evalTwoColor_units_scale_quantumX (u : kˣ) (a b : k) (n : ℤ) :
    evalTwoColor ((u : k) * a) (((u⁻¹ : kˣ) : k) * b) (quantumX n) =
      (if Even n then (u : k) else 1) * evalTwoColor a b (quantumX n) := by
  cases n with
  | ofNat m =>
    have h := (evalTwoColor_units_scale_quantumPairNat u a b m).1
    simpa [Int.even_natCast] using h
  | negSucc m =>
    have h := (evalTwoColor_units_scale_quantumPairNat u a b (m + 1)).1
    have hev : Even (Int.negSucc m) ↔ Even (m + 1) := by
      rw [Int.negSucc_eq, even_neg, ← Nat.cast_add_one, Int.even_natCast]
    rw [quantumX_negSucc, map_neg, h, map_neg]
    by_cases hm : Even (m + 1)
    · simp [hev.mpr hm, hm]
    · simp [mt hev.mp hm, hm]

private lemma evalTwoColor_units_scale_quantumY (u : kˣ) (a b : k) (n : ℤ) :
    evalTwoColor ((u : k) * a) (((u⁻¹ : kˣ) : k) * b) (quantumY n) =
      (if Even n then ((u⁻¹ : kˣ) : k) else 1) * evalTwoColor a b (quantumY n) := by
  cases n with
  | ofNat m =>
    have h := (evalTwoColor_units_scale_quantumPairNat u a b m).2
    simpa [Int.even_natCast] using h
  | negSucc m =>
    have h := (evalTwoColor_units_scale_quantumPairNat u a b (m + 1)).2
    have hev : Even (Int.negSucc m) ↔ Even (m + 1) := by
      rw [Int.negSucc_eq, even_neg, ← Nat.cast_add_one, Int.even_natCast]
    rw [quantumY_negSucc, map_neg, h, map_neg]
    by_cases hm : Even (m + 1)
    · simp [hev.mpr hm, hm]
    · simp [mt hev.mp hm, hm]

private lemma evalTwoColor_units_scale_quantumBinomX (u : kˣ) (a b : k) (n j : ℕ) :
    evalTwoColor ((u : k) * a) (((u⁻¹ : kˣ) : k) * b) (quantumBinomX n j) =
      (if Even n ∧ Odd j then (u : k) else 1) * evalTwoColor a b (quantumBinomX n j) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [quantumBinomX_succ_succ]
      by_cases hgt : j > n
      · simp [hgt]
      · by_cases he : Even (n + 1)
        · have hno : ¬ Even n := by rwa [Nat.even_add_one] at he
          have ih1 := ih (j + 1)
          have ih0 := ih j
          simp only [hno, false_and, ↓reduceIte, one_mul] at ih1 ih0
          simp only [hgt, he, true_and, ↓reduceIte, map_sub, map_mul,
            evalTwoColor_units_scale_quantumX, ih1, ih0]
          have he1 : Even ((j : ℤ) + 2) ↔ Odd (j + 1) := by
            have : Odd (j + 1) ↔ ¬ Even (j + 1) := (Nat.not_even_iff_odd).symm
            rw [this, Nat.even_add_one, not_not]
            refine ⟨fun ⟨r, hr⟩ ↦ ⟨Int.toNat (r - 1), by omega⟩,
              fun ⟨r, hr⟩ ↦ ⟨(r : ℤ) + 1, by omega⟩⟩
          have he2 : Even ((n : ℤ) - (j : ℤ) - 1) ↔ Odd (j + 1) := by
            have hn_odd : Odd n := Nat.not_even_iff_odd.mp hno
            rcases hn_odd with ⟨r, rfl⟩
            have : Odd (j + 1) ↔ Even j := by rw [Nat.odd_add_one, Nat.not_odd_iff_even]
            rw [this]
            refine ⟨fun ⟨s, hs⟩ ↦ ⟨Int.toNat (r - s), by omega⟩,
              fun ⟨s, hs⟩ ↦ ⟨(r : ℤ) - (s : ℤ), by omega⟩⟩
          by_cases ho : Odd (j + 1)
          · simp [he1.mpr ho, he2.mpr ho, ho]; ring
          · simp [mt he1.mp ho, mt he2.mp ho, ho]
        · have he_n : Even n := by simpa [Nat.even_add_one] using he
          have ih1 := ih (j + 1)
          have ih0 := ih j
          simp only [he_n, true_and] at ih1 ih0
          simp only [hgt, he, false_and, ↓reduceIte, one_mul, map_sub, map_mul,
            evalTwoColor_units_scale_quantumY, ih1, ih0]
          have he1 : Even ((j : ℤ) + 2) ↔ Odd (j + 1) := by
            have : Odd (j + 1) ↔ ¬ Even (j + 1) := (Nat.not_even_iff_odd).symm
            rw [this, Nat.even_add_one, not_not]
            refine ⟨fun ⟨r, hr⟩ ↦ ⟨Int.toNat (r - 1), by omega⟩,
              fun ⟨r, hr⟩ ↦ ⟨(r : ℤ) + 1, by omega⟩⟩
          have he2 : Even ((n : ℤ) - (j : ℤ) - 1) ↔ Odd j := by
            rcases he_n with ⟨r, rfl⟩
            refine ⟨fun ⟨s, hs⟩ ↦ ⟨Int.toNat (r - s - 1), by omega⟩,
              fun ⟨s, hs⟩ ↦ ⟨(r : ℤ) - (s : ℤ) - 1, by omega⟩⟩
          have ho_iff : Odd (j + 1) ↔ ¬ Odd j := by
            rw [Nat.odd_add_one, Nat.not_odd_iff_even]
          by_cases ho : Odd j
          · have ho1 : ¬ Odd (j + 1) := by rw [ho_iff]; exact not_not.mpr ho
            simp only [mt he1.mp ho1, he2.mpr ho, ho, ho1, ↓reduceIte, one_mul]
            have hinv : ((u⁻¹ : kˣ) : k) * (u : k) = 1 := Units.inv_mul u
            calc
              evalTwoColor a b (quantumY ((j : ℤ) + 2)) *
                  evalTwoColor a b (quantumBinomX n (j + 1)) -
                ((u⁻¹ : kˣ) : k) * evalTwoColor a b (quantumY ((n : ℤ) - (j : ℤ) - 1)) *
                  ((u : k) * evalTwoColor a b (quantumBinomX n j))
                  = evalTwoColor a b (quantumY ((j : ℤ) + 2)) *
                      evalTwoColor a b (quantumBinomX n (j + 1)) -
                    (((u⁻¹ : kˣ) : k) * (u : k)) *
                      (evalTwoColor a b (quantumY ((n : ℤ) - (j : ℤ) - 1)) *
                        evalTwoColor a b (quantumBinomX n j)) := by ring
              _ = evalTwoColor a b (quantumY ((j : ℤ) + 2)) *
                    evalTwoColor a b (quantumBinomX n (j + 1)) -
                  evalTwoColor a b (quantumY ((n : ℤ) - (j : ℤ) - 1)) *
                    evalTwoColor a b (quantumBinomX n j) := by rw [hinv, one_mul]
          · have ho1 : Odd (j + 1) := ho_iff.mpr ho
            simp only [he1.mpr ho1, mt he2.mp ho, ho, ho1, ↓reduceIte, one_mul]
            have hinv : ((u⁻¹ : kˣ) : k) * (u : k) = 1 := Units.inv_mul u
            calc
              ((u⁻¹ : kˣ) : k) * evalTwoColor a b (quantumY ((j : ℤ) + 2)) *
                  ((u : k) * evalTwoColor a b (quantumBinomX n (j + 1))) -
                evalTwoColor a b (quantumY ((n : ℤ) - (j : ℤ) - 1)) *
                  evalTwoColor a b (quantumBinomX n j)
                  = (((u⁻¹ : kˣ) : k) * (u : k)) *
                      (evalTwoColor a b (quantumY ((j : ℤ) + 2)) *
                        evalTwoColor a b (quantumBinomX n (j + 1))) -
                    evalTwoColor a b (quantumY ((n : ℤ) - (j : ℤ) - 1)) *
                      evalTwoColor a b (quantumBinomX n j) := by ring
              _ = evalTwoColor a b (quantumY ((j : ℤ) + 2)) *
                    evalTwoColor a b (quantumBinomX n (j + 1)) -
                  evalTwoColor a b (quantumY ((n : ℤ) - (j : ℤ) - 1)) *
                    evalTwoColor a b (quantumBinomX n j) := by rw [hinv, one_mul]

private lemma evalTwoColor_units_scale_quantumBinomY (u : kˣ) (a b : k) (n j : ℕ) :
    evalTwoColor ((u : k) * a) (((u⁻¹ : kˣ) : k) * b) (quantumBinomY n j) =
      (if Even n ∧ Odd j then ((u⁻¹ : kˣ) : k) else 1) *
        evalTwoColor a b (quantumBinomY n j) := by
  have h := evalTwoColor_units_scale_quantumBinomX u⁻¹ b a n j
  rw [← swapColor_quantumBinomX, evalTwoColor_swapColor, evalTwoColor_swapColor]
  simpa [inv_inv] using h

/-- Over an integral domain with non-vanishing coroots, whether `P` restricts to an Abe
realization on a reflection subgroup `H` is independent of the choice of
`ReflectionConjugation`. -/
theorem isAbeRealization_restrictToReflectionSubgroup_iff [IsDomain k]
    {P : CoxeterPreRealization cs k h} (hcor : ∀ s : B, P.coroot s ≠ 0)
    {H : Subgroup W} (hH : cs.IsReflectionSubgroup H) (d₁ d₂ : ReflectionConjugation cs H) :
    IsAbeRealization (P.restrictToReflectionSubgroup hH d₁) ↔
      IsAbeRealization (P.restrictToReflectionSubgroup hH d₂) := by
  have hiff : ∀ (d d' : ReflectionConjugation cs H),
      IsAbeRealization (P.restrictToReflectionSubgroup hH d') →
      IsAbeRealization (P.restrictToReflectionSubgroup hH d) := by
    intro d d' hd' s' t' hm hne j hj1 hjm
    obtain ⟨us, hus_r, hus_c⟩ := P.conj_root_coroot_eq_units_smul (hcor (d.simpleIndex s'))
      ((d.conj_eq s').symm.trans (d'.conj_eq s'))
    obtain ⟨ut, hut_r, hut_c⟩ := P.conj_root_coroot_eq_units_smul (hcor (d.simpleIndex t'))
      ((d.conj_eq t').symm.trans (d'.conj_eq t'))
    let u : kˣ := us⁻¹ * ut
    have ha : -(P.restrictToReflectionSubgroup hH d).cartanMatrix s' t' =
        (u : k) * -(P.restrictToReflectionSubgroup hH d').cartanMatrix s' t' := by
      simp only [CoxeterPreRealization.cartanMatrix_apply,
        CoxeterPreRealization.restrictToReflectionSubgroup_root,
        CoxeterPreRealization.restrictToReflectionSubgroup_coroot]
      rw [hus_c, hut_r, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      simp [u]; ring
    have hb : -(P.restrictToReflectionSubgroup hH d).cartanMatrix t' s' =
        ((u⁻¹ : kˣ) : k) * -(P.restrictToReflectionSubgroup hH d').cartanMatrix t' s' := by
      simp only [CoxeterPreRealization.cartanMatrix_apply,
        CoxeterPreRealization.restrictToReflectionSubgroup_root,
        CoxeterPreRealization.restrictToReflectionSubgroup_coroot]
      rw [hut_c, hus_r, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      simp [u]; ring
    have h0 := hd' s' t' hm hne j hj1 hjm
    rw [ha, hb, evalTwoColor_units_scale_quantumBinomX,
      evalTwoColor_units_scale_quantumBinomY, h0.1, h0.2, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  exact ⟨hiff d₂ d₁, hiff d₁ d₂⟩

end ConjugationIndependence

/-- A pre-realization `P` is *balanced* if `[m_{s,t} - 1]_x(-a_{s,t}, -a_{t,s}) = 1` and
`[m_{s,t} - 1]_y(-a_{s,t}, -a_{t,s}) = 1` for all distinct `s ≠ t` with `0 < M.M s t`. -/
def IsBalancedRealization (P : CoxeterPreRealization cs k h) : Prop :=
  ∀ (s t : B), 0 < M.M s t → s ≠ t →
    evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (quantumX ((M.M s t : ℤ) - 1)) = 1 ∧
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (quantumY ((M.M s t : ℤ) - 1)) = 1

theorem isBalancedRealization_def (P : CoxeterPreRealization cs k h) :
    IsBalancedRealization P =
      (∀ (s t : B), 0 < M.M s t → s ≠ t →
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (quantumX ((M.M s t : ℤ) - 1)) = 1 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (quantumY ((M.M s t : ℤ) - 1)) = 1) := by
  rfl

@[simp, grind =]
theorem isBalancedRealization_iff (P : CoxeterPreRealization cs k h) :
    IsBalancedRealization P ↔
      ∀ (s t : B), 0 < M.M s t → s ≠ t →
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (quantumX ((M.M s t : ℤ) - 1)) = 1 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (quantumY ((M.M s t : ℤ) - 1)) = 1 := by
  exact Iff.rfl

/-- A pre-realization `P` is *reflection-balanced* if for all distinct `s ≠ t` with `0 < M.M s t`
and all proper positive divisors `0 < d < M.M s t` dividing `M.M s t`, the `d`-twisted quantum
numbers satisfy `[m_{s,t}/d - 1]_{x(d)}(-a_{s,t}, -a_{t,s}) = 1` and
`[m_{s,t}/d - 1]_{y(d)}(-a_{s,t}, -a_{t,s}) = 1`. -/
def IsReflectionBalanced (P : CoxeterPreRealization cs k h) : Prop :=
  ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (d : ℕ), 0 < d → d < M.M s t → d ∣ M.M s t →
    evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (twistedQuantumX (d : ℤ) (((M.M s t / d : ℕ) : ℤ) - 1)) = 1 ∧
      evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
        (twistedQuantumY (d : ℤ) (((M.M s t / d : ℕ) : ℤ) - 1)) = 1

theorem isReflectionBalanced_def (P : CoxeterPreRealization cs k h) :
    IsReflectionBalanced P =
      (∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (d : ℕ), 0 < d → d < M.M s t → d ∣ M.M s t →
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumX (d : ℤ) (((M.M s t / d : ℕ) : ℤ) - 1)) = 1 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumY (d : ℤ) (((M.M s t / d : ℕ) : ℤ) - 1)) = 1) := by
  rfl

@[simp, grind =]
theorem isReflectionBalanced_iff (P : CoxeterPreRealization cs k h) :
    IsReflectionBalanced P ↔
      ∀ (s t : B), 0 < M.M s t → s ≠ t → ∀ (d : ℕ), 0 < d → d < M.M s t → d ∣ M.M s t →
        evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumX (d : ℤ) (((M.M s t / d : ℕ) : ℤ) - 1)) = 1 ∧
          evalTwoColor (-P.cartanMatrix s t) (-P.cartanMatrix t s)
            (twistedQuantumY (d : ℤ) (((M.M s t / d : ℕ) : ℤ) - 1)) = 1 := by
  exact Iff.rfl

/-- Every reflection-balanced pre-realization is balanced (taking `d = 1`). -/
theorem IsReflectionBalanced.isBalanced {P : CoxeterPreRealization cs k h}
    (hP : IsReflectionBalanced P) : IsBalancedRealization P := by
  intro s t hm hne
  have h1lt : 1 < M.M s t := by
    have hne1 := M.off_diagonal s t hne
    omega
  have hres := hP s t hm hne 1 one_pos h1lt (one_dvd _)
  simpa using hres

end RealizationConditions

end MonodromicSoergel

end
