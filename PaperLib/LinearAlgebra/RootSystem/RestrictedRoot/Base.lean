module

public import PaperLib.LinearAlgebra.RootSystem.NonReduced
public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Structure
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Restricted Simple Bases and Non-Reducedness

This module constructs canonical simple bases for the reduced extractions of the restricted root
system and characterizes non-reducedness (`thm:restricted-root-system-structure` (2c, 4b)):

* `RootPairing.baseOfRootClosure`: constructs a `Q.Base` from a linearly independent finite set of
  roots whose `ℕ`-cone contains every root or its negation.
* `RootPairing.Base.isIndivisibleRoot_of_mem_restrictedSimpleSet`: every `v ∈ Δ̄` is
  indivisible.
* `RootPairing.Base.restrictedSimpleBase`: canonical simple base of
  `(P.restrictedRootPairing hnorm).indivisiblePairing` supported on `Δ̄`.
* `RootPairing.Base.even_repr_of_isUnmultipliableRoot`: parity invariance of multipliable simple
  root coordinates for unmultipliable restricted roots.
* `RootPairing.Base.unmultipliableSimpleBase`,
  `RootPairing.Base.coe_coroot_unmultipliableSimpleMap`: canonical simple base of
  `(P.restrictedRootPairing hnorm).unmultipliablePairing` whose simple coroots agree with
  `P.unmultipliableRestrictedCoroot`.
* `RootPairing.Base.not_isReduced_restrictedRootPairing_iff`: TFAE characterization of
  non-reducedness of `P.restrictedRootPairing hnorm`.
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

lemma mem_restrictedRootSet_iff {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {σ : P.Aut} {x : M} :
    x ∈ P.restrictedRootSet σ ↔ ∃ i ∈ P.nonFixedRoots σ, P.restrictedRoot σ i = x := by
  rw [restrictedRootSet_def]; rfl

/-! ### 1. Generic Positive-Cone Base Constructor -/

section BaseOfRootClosure

variable {κ K U V : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  (Q : RootPairing κ K U V)

private lemma exists_nat_coords_of_mem_closure (s : Finset κ) {x : U}
    (hx : x ∈ AddSubmonoid.closure (Q.root '' (s : Set κ))) :
    ∃ c : s → ℕ, x = ∑ k : s, (c k : K) • Q.root k.1 := by
  classical
  refine AddSubmonoid.closure_induction (fun y hy ↦ ?_) ⟨0, by simp⟩ ?_ hx
  · rcases hy with ⟨k, hk, rfl⟩
    refine ⟨Pi.single ⟨k, hk⟩ 1, ?_⟩
    simp [Pi.single_apply]
  · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩
    refine ⟨cy + cz, ?_⟩
    simp only [Pi.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]

private lemma linearIndepOn_nat_coords_unique {s : Finset κ}
    (hlin : LinearIndepOn K Q.root (s : Set κ)) {c₁ c₂ : s → ℤ}
    (h : ∑ k : s, (c₁ k : K) • Q.root k.1 = ∑ k : s, (c₂ k : K) • Q.root k.1) :
    c₁ = c₂ := by
  have hsub : ∑ k : s, ((c₁ k - c₂ k : ℤ) : K) • Q.root k.1 = 0 := by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have h0 := Fintype.linearIndependent_iff.mp hlin.linearIndependent
    (fun k ↦ ((c₁ k - c₂ k : ℤ) : K)) hsub
  ext k
  have hk : ((c₁ k - c₂ k : ℤ) : K) = 0 := h0 k
  exact sub_eq_zero.mp (Int.cast_injective (α := K) (by simpa using hk))

/-- Construct a `Q.Base` for a finite reduced crystallographic root pairing `Q` over a field of
characteristic zero from a finite linearly independent subset `s` whose `ℕ`-cone contains every root
or its negation. -/
def baseOfRootClosure [Finite κ] [Q.IsCrystallographic] [Q.IsReduced] (s : Finset κ)
    (hlin : LinearIndepOn K Q.root (s : Set κ))
    (hclosure : ∀ i : κ, Q.root i ∈ AddSubmonoid.closure (Q.root '' (s : Set κ)) ∨
      -Q.root i ∈ AddSubmonoid.closure (Q.root '' (s : Set κ))) : Q.Base where
  support := s
  linearIndepOn_root := hlin
  linearIndepOn_coroot := by
    let : Fintype κ := Fintype.ofFinite κ
    exact Q.linearIndepOn_coroot_iff.mpr hlin
  root_mem_or_neg_mem := hclosure
  coroot_mem_or_neg_mem i := by
    classical
    let : Fintype κ := Fintype.ofFinite κ
    let B₀ := Q.posRootForm ℤ
    have pos_coroot : ∀ n : ℕ, ∀ j : κ, ∀ c : s → ℕ,
        Q.root j = ∑ k : s, (c k : K) • Q.root k.1 → ∑ k : s, c k = n →
        Q.coroot j ∈ AddSubmonoid.closure (Q.coroot '' (s : Set κ)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro j c hc hsum
        by_cases hjs : j ∈ s
        · exact AddSubmonoid.subset_closure ⟨j, hjs, rfl⟩
        · have hpos_k : ∃ k : s, 0 < c k ∧ 0 < Q.pairingIn ℤ j k.1 := by
            by_contra hno
            push Not at hno
            have h2len : 2 * B₀.rootLength j =
                ∑ k : s, (c k : ℤ) * (Q.pairingIn ℤ j k.1 * B₀.rootLength k.1) := by
              apply FaithfulSMul.algebraMap_injective ℤ K
              rw [map_mul, map_ofNat, B₀.algebraMap_rootLength, map_sum]
              have h1 : 2 * B₀.form (Q.root j) (Q.root j) =
                  ∑ k : s, (c k : K) * (2 * B₀.form (Q.root j) (Q.root k.1)) := by
                nth_rw 2 [hc]
                rw [map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [map_smul, smul_eq_mul]; ring
              rw [h1]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_mul, map_mul, B₀.algebraMap_rootLength,
                show algebraMap ℤ K (c k : ℤ) = (c k : K) by simp,
                Q.algebraMap_pairingIn, B₀.two_mul_apply_root_root]
            have hle : ∑ k : s, (c k : ℤ) * (Q.pairingIn ℤ j k.1 * B₀.rootLength k.1) ≤ 0 :=
              Finset.sum_nonpos fun k _ ↦ by
                by_cases hck : c k = 0
                · simp [hck]
                · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                    (mul_nonpos_of_nonpos_of_nonneg (hno k (Nat.pos_of_ne_zero hck))
                      (le_of_lt (B₀.rootLength_pos k.1)))
            have hlt := B₀.rootLength_pos j
            omega
          obtain ⟨k, hck, hjk_pos⟩ := hpos_k
          have hkj_pos : 0 < Q.pairingIn ℤ k.1 j := by
            have hsw := B₀.pairingIn_mul_eq_pairingIn_mul_swap j k.1
            have h1 := B₀.rootLength_pos j
            have h2 := B₀.rootLength_pos k.1
            nlinarith
          let j' := Q.reflectionPerm k.1 j
          have hj'_root : Q.root j' =
              ∑ m : s, (((c m : ℤ) - if m = k then Q.pairingIn ℤ j k.1 else 0 : ℤ) : K) •
                Q.root m.1 := by
            rw [root_reflectionPerm, reflection_apply, root_coroot'_eq_pairing,
              ← Q.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom, hc]
            have hsub : ∑ m : s, (((if m = k then Q.pairingIn ℤ j k.1 else 0 : ℤ) : K) •
                Q.root m.1) = (Q.pairingIn ℤ j k.1 : K) • Q.root k.1 := by
              simp
            rw [← hsub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Int.cast_sub, Int.cast_natCast, sub_smul]
          have hj'_pos : Q.root j' ∈ AddSubmonoid.closure (Q.root '' (s : Set κ)) := by
            rcases hclosure j' with h | hneg
            · exact h
            · exfalso
              obtain ⟨d, hd⟩ := Q.exists_nat_coords_of_mem_closure s hneg
              have hzero : ∑ m : s, (((c m : ℤ) + d m -
                  if m = k then Q.pairingIn ℤ j k.1 else 0 : ℤ) : K) • Q.root m.1 = 0 := by
                have hadd : Q.root j' + (-Q.root j') = 0 := add_neg_cancel _
                nth_rw 1 [hj'_root] at hadd
                rw [hd, ← Finset.sum_add_distrib] at hadd
                rw [← hadd]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                push_cast; module
              have hcoeff := Q.linearIndepOn_nat_coords_unique hlin
                (c₁ := fun m ↦ (c m : ℤ) + d m - if m = k then Q.pairingIn ℤ j k.1 else 0)
                (c₂ := 0) (by simpa using hzero)
              have hcm0 : ∀ m : s, m ≠ k → c m = 0 := fun m hmk ↦ by
                have hm := congrFun hcoeff m
                simp only [Pi.zero_apply, hmk, ↓reduceIte, sub_zero] at hm
                omega
              have hjk_eq : Q.root j = (c k : K) • Q.root k.1 := by
                rw [hc, Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hcm0 m hmk]) (by simp)]
              have hnotli : ¬ LinearIndependent K ![Q.root j, Q.root k.1] := fun hli ↦ by
                have h0 := Fintype.linearIndependent_iff.mp hli ![1, -(c k : K)] (by
                  simp [Fin.sum_univ_two, hjk_eq])
                exact one_ne_zero (h0 0)
              have hne_neg : Q.root j ≠ -Q.root k.1 := fun e ↦ by
                have hzero' : ((c k + 1 : ℕ) : K) • Q.root k.1 = 0 := by
                  rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← hjk_eq, e, neg_add_cancel]
                exact Q.ne_zero k.1
                  ((smul_eq_zero.mp hzero').resolve_left
                    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
              have hne_jk : j ≠ k.1 := fun e ↦ hjs (e ▸ k.2)
              exact hnotli (IsReduced.linearIndependent Q hne_jk hne_neg)
          obtain ⟨c', hc'⟩ := Q.exists_nat_coords_of_mem_closure s hj'_pos
          have hc'_eq : (fun m : s ↦ (c' m : ℤ)) =
              fun m : s ↦ (c m : ℤ) - if m = k then Q.pairingIn ℤ j k.1 else 0 :=
            Q.linearIndepOn_nat_coords_unique hlin (by
              rw [← hj'_root]
              simpa only [Int.cast_natCast] using hc'.symm)
          have hsum_lt : ∑ m : s, c' m < n := by
            rw [← hsum]
            refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
            · have hm := congrFun hc'_eq m
              by_cases hmk : m = k
              · subst hmk; simp only [↓reduceIte] at hm; omega
              · simp only [hmk, ↓reduceIte, sub_zero] at hm; omega
            · have hk' := congrFun hc'_eq k
              simp only [↓reduceIte] at hk'; omega
          have hcor_j' : Q.coroot j' ∈ AddSubmonoid.closure (Q.coroot '' (s : Set κ)) :=
            ih (∑ m : s, c' m) hsum_lt j' c' hc' rfl
          have hkj'_eq : Q.pairingIn ℤ k.1 j' = -Q.pairingIn ℤ k.1 j := by
            apply FaithfulSMul.algebraMap_injective ℤ K
            rw [map_neg, Q.algebraMap_pairingIn, Q.algebraMap_pairingIn,
              ← Q.root_coroot_eq_pairing, ← Q.root_coroot_eq_pairing, Q.coroot_reflectionPerm,
              Q.coreflection_apply_coroot, map_sub, map_smul, Q.root_coroot_eq_pairing,
              Q.root_coroot_eq_pairing, Q.pairing_same, smul_eq_mul]
            ring
          have hcor_j : Q.coroot j =
              Q.coroot j' + (Q.pairingIn ℤ k.1 j).toNat • Q.coroot k.1 := by
            have h1 : Q.coroot j = Q.coroot (Q.reflectionPerm k.1 j') := by
              simp [j']
            rw [h1, coroot_reflectionPerm, coreflection_apply_coroot,
              ← Q.algebraMap_pairingIn ℤ, hkj'_eq, map_neg, neg_smul, sub_neg_eq_add,
              algebraMap_int_eq, Int.coe_castRingHom]
            congr 1
            have hcast : ((Q.pairingIn ℤ k.1 j : ℤ) : K) = ((Q.pairingIn ℤ k.1 j).toNat : K) := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hkj_pos)]
            change ((Q.pairingIn ℤ k.1 j : ℤ) : K) • Q.coroot k.1 = _
            rw [hcast, Nat.cast_smul_eq_nsmul K]
          rw [hcor_j]
          have hk_cl : Q.coroot k.1 ∈ AddSubmonoid.closure (Q.coroot '' (s : Set κ)) :=
            AddSubmonoid.subset_closure ⟨k.1, k.2, rfl⟩
          exact add_mem hcor_j' (nsmul_mem hk_cl _)
    rcases hclosure i with hi | hi_neg
    · obtain ⟨c, hc⟩ := Q.exists_nat_coords_of_mem_closure s hi
      exact Or.inl (pos_coroot (∑ k : s, c k) i c hc rfl)
    · obtain ⟨c, hc⟩ := Q.exists_nat_coords_of_mem_closure s hi_neg
      have hneg_i : Q.root (Q.reflectionPerm i i) = ∑ k : s, (c k : K) • Q.root k.1 := by
        rw [root_reflectionPerm, reflection_apply_self]; exact hc
      have hcor := pos_coroot (∑ k : s, c k) (Q.reflectionPerm i i) c hneg_i rfl
      rw [coroot_reflectionPerm, coreflection_apply_self] at hcor
      exact Or.inr hcor

@[simp] lemma support_baseOfRootClosure [Finite κ] [Q.IsCrystallographic] [Q.IsReduced]
    (s : Finset κ) (hlin : LinearIndepOn K Q.root (s : Set κ))
    (hclosure : ∀ i : κ, Q.root i ∈ AddSubmonoid.closure (Q.root '' (s : Set κ)) ∨
      -Q.root i ∈ AddSubmonoid.closure (Q.root '' (s : Set κ))) :
    (Q.baseOfRootClosure s hlin hclosure).support = s := by
  simp [baseOfRootClosure]

end BaseOfRootClosure

/-! ### 2. Simple Bases and Non-Reducedness (2c, 4b) -/

namespace Base

section RestrictedBases

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Every restricted root of a positive (resp. negative) root lies in (resp. has negation in)
`AddSubmonoid.closure (b.restrictedSimpleSet σ)`. -/
lemma restrictedRoot_mem_or_neg_mem_closure (σ : P.Aut) (j : ι) :
    (b.IsPos j → P.restrictedRoot σ j ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ)) ∧
      (¬ b.IsPos j → -P.restrictedRoot σ j ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ)) := by
  classical
  have pos_case (m : ι) (hm : b.IsPos m) :
      P.restrictedRoot σ m ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
    obtain ⟨c, -, hc⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
      ((TauCeti.mem_posRoots P b m).mpr hm)
    rw [P.restrictedRoot_eq_restrictedWeightMap, hc, map_sum]
    refine sum_mem fun k hk ↦ ?_
    rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap]
    by_cases hfix : σ.indexEquiv k = k
    · rw [(P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix), smul_zero]
      exact zero_mem _
    · exact nsmul_mem (AddSubmonoid.subset_closure
        (by rw [restrictedSimpleSet_def]; exact ⟨k, b.mem_splitSimpleSet.mpr ⟨hk, hfix⟩, rfl⟩)) _
  refine ⟨pos_case j, fun hneg ↦ ?_⟩
  let := P.indexNeg
  have hpos : b.IsPos (-j) := (IsPos.neg_iff_not b j).mpr hneg
  have hmem := pos_case (-j) hpos
  have hneg_eq : P.restrictedRoot σ (-j) = -P.restrictedRoot σ j := by
    have hidx : (-j : ι) = P.negAut.indexEquiv j := by
      rw [P.negAut_indexEquiv_apply]; rfl
    rw [hidx, P.restrictedRoot_negAut_apply]
  rwa [hneg_eq] at hmem

/-- The `ℕ`-cone generated by `b.restrictedSimpleSet σ` is pointed: if both `x` and `-x` lie in
`AddSubmonoid.closure (b.restrictedSimpleSet σ)`, then `x = 0`. -/
lemma eq_zero_of_mem_closure_restrictedSimpleSet_and_neg {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ) {x : M}
    (hx : x ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ))
    (hneg : -x ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ)) : x = 0 := by
  classical
  have hli : LinearIndependent K (Subtype.val : b.restrictedSimpleSet σ → M) :=
    (b.restrictedRoot_eq_iff_and_linearIndepOn hsplit).2.linearIndependent
  have hexp : ∀ z ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ),
      ∃ f : b.restrictedSimpleSet σ →₀ ℕ,
        z = (Finsupp.linearCombination K (Subtype.val : b.restrictedSimpleSet σ → M))
          (f.mapRange (Nat.cast : ℕ → K) (by simp)) := fun z hz ↦ by
    refine AddSubmonoid.closure_induction
      (fun y hy ↦ ⟨Finsupp.single ⟨y, hy⟩ 1, by simp⟩)
      ⟨0, by simp⟩ (fun y w _ _ ⟨fy, hy⟩ ⟨fw, hw⟩ ↦ ?_) hz
    refine ⟨fy + fw, ?_⟩
    have hmap : (fy + fw).mapRange (Nat.cast : ℕ → K) (by simp) =
        fy.mapRange (Nat.cast : ℕ → K) (by simp) + fw.mapRange (Nat.cast : ℕ → K) (by simp) := by
      ext s; simp
    rw [hmap, map_add, ← hy, ← hw]
  obtain ⟨f₁, hf₁⟩ := hexp x hx
  obtain ⟨f₂, hf₂⟩ := hexp (-x) hneg
  have hcomb : (Finsupp.linearCombination K (Subtype.val : b.restrictedSimpleSet σ → M))
      ((f₁ + f₂).mapRange (Nat.cast : ℕ → K) (by simp)) = 0 := by
    have hmap : (f₁ + f₂).mapRange (Nat.cast : ℕ → K) (by simp) =
        f₁.mapRange (Nat.cast : ℕ → K) (by simp) + f₂.mapRange (Nat.cast : ℕ → K) (by simp) := by
      ext s; simp
    rw [hmap, map_add, ← hf₁, ← hf₂, add_neg_cancel]
  have hzero := (linearIndependent_iff.mp hli) _ hcomb
  have hf₁0 : f₁ = 0 := by
    ext s
    have hs := congrArg (fun g : b.restrictedSimpleSet σ →₀ K ↦ g s) hzero
    simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
      Pi.zero_apply] at hs
    have hnat : f₁ s + f₂ s = 0 := Nat.cast_injective (R := K) (by simpa using hs)
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  rw [hf₁, hf₁0]; simp

/-- Every element `v ∈ b.restrictedSimpleSet σ` is indivisible in `P.restrictedRootPairing hnorm`.
-/
theorem isIndivisibleRoot_of_mem_restrictedSimpleSet {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {v : P.restrictedRootSet σ}
    (hv : v.1 ∈ b.restrictedSimpleSet σ) :
    (P.restrictedRootPairing hnorm).IsIndivisibleRoot v := by
  classical
  rw [isIndivisibleRoot_iff]
  rintro u heq
  have hval : v.1 = (2 : K) • u.1 := by
    simpa [coe_restrictedRootPairing_root] using congrArg Subtype.val heq
  obtain ⟨j, -, hju⟩ := mem_restrictedRootSet_iff.mp u.2
  have hexp : ∀ w ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ),
      ∃ f : b.restrictedSimpleSet σ →₀ ℕ,
        w = (Finsupp.linearCombination K (Subtype.val : b.restrictedSimpleSet σ → M))
          (f.mapRange (Nat.cast : ℕ → K) (by simp)) := fun w hw ↦ by
    refine AddSubmonoid.closure_induction
      (fun x hx ↦ ⟨Finsupp.single ⟨x, hx⟩ 1, by simp⟩)
      ⟨0, by simp⟩ (fun x y _ _ ⟨fx, hx⟩ ⟨fy, hy⟩ ↦ ?_) hw
    refine ⟨fx + fy, ?_⟩
    have hmap : (fx + fy).mapRange (Nat.cast : ℕ → K) (by simp) =
        fx.mapRange (Nat.cast : ℕ → K) (by simp) + fy.mapRange (Nat.cast : ℕ → K) (by simp) := by
      ext s; simp
    rw [hmap, map_add, ← hx, ← hy]
  obtain ⟨hpos, hneg⟩ := b.restrictedRoot_mem_or_neg_mem_closure σ j
  have hli : LinearIndependent K (Subtype.val : b.restrictedSimpleSet σ → M) :=
    (b.restrictedRoot_eq_iff_and_linearIndepOn hsplit).2.linearIndependent
  let v_sub : b.restrictedSimpleSet σ := ⟨v.1, hv⟩
  by_cases hjpos : b.IsPos j
  · obtain ⟨f, hf⟩ := hexp u.1 (hju ▸ hpos hjpos)
    have hcomb : (Finsupp.linearCombination K (Subtype.val : b.restrictedSimpleSet σ → M))
        (Finsupp.single v_sub 1 - (2 : K) • f.mapRange (Nat.cast : ℕ → K) (by simp)) = 0 := by
      rw [map_sub, map_smul, Finsupp.linearCombination_single, one_smul, ← hf, ← hval, sub_self]
    have hzero := (linearIndependent_iff.mp hli) _ hcomb
    have hv_eval := congrArg (fun g : b.restrictedSimpleSet σ →₀ K ↦ g v_sub) hzero
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      Finsupp.single_eq_same, Finsupp.mapRange_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply, sub_eq_zero] at hv_eval
    have hmod : (1 : ℤ) = 2 * (f v_sub : ℤ) :=
      Int.cast_injective (α := K) (by push_cast; exact hv_eval)
    omega
  · obtain ⟨f, hf⟩ := hexp (-u.1) (by rw [← hju]; exact hneg hjpos)
    have hsum : v.1 + (2 : K) • (-u.1) = 0 := by rw [hval]; module
    have hcomb : (Finsupp.linearCombination K (Subtype.val : b.restrictedSimpleSet σ → M))
        (Finsupp.single v_sub 1 + (2 : K) • f.mapRange (Nat.cast : ℕ → K) (by simp)) = 0 := by
      rw [map_add, map_smul, Finsupp.linearCombination_single, one_smul, ← hf]; exact hsum
    have hzero := (linearIndependent_iff.mp hli) _ hcomb
    have hv_eval := congrArg (fun g : b.restrictedSimpleSet σ →₀ K ↦ g v_sub) hzero
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_eq_same, Finsupp.mapRange_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at hv_eval
    have hnat : (1 : ℕ) + 2 * f v_sub = 0 :=
      Nat.cast_injective (R := K) (by push_cast; exact hv_eval)
    omega

/-- The finite set of indivisible root indices representing `b.restrictedSimpleSet σ`. -/
def restrictedSimpleIndivisibleFinset {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) :
    Finset (P.restrictedRootPairing hnorm).indivisibleRoots :=
  let : Fintype (P.restrictedRootPairing hnorm).indivisibleRoots := Fintype.ofFinite _
  let : DecidablePred (fun u : (P.restrictedRootPairing hnorm).indivisibleRoots ↦
      u.1.1 ∈ b.restrictedSimpleSet σ) := Classical.decPred _
  Finset.univ.filter fun u ↦ u.1.1 ∈ b.restrictedSimpleSet σ

omit [P.IsReduced] in
@[simp] lemma mem_restrictedSimpleIndivisibleFinset {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (u : (P.restrictedRootPairing hnorm).indivisibleRoots) :
    u ∈ b.restrictedSimpleIndivisibleFinset hnorm ↔ u.1.1 ∈ b.restrictedSimpleSet σ := by
  simp [restrictedSimpleIndivisibleFinset]

/-- **Base of `(P_{\overline{Φ}})_{\mathrm{ind}}` (`thm:restricted-root-system-structure` (2c))**:
`b.restrictedSimpleSet σ` forms a canonical base `b.restrictedSimpleBase hnorm hsplit` of the
reduced indivisible restricted root pairing `(P.restrictedRootPairing hnorm).indivisiblePairing`. -/
def restrictedSimpleBase {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) :
    (P.restrictedRootPairing hnorm).indivisiblePairing.Base :=
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let s := b.restrictedSimpleIndivisibleFinset hnorm
  have himg_sub : (Subtype.val : P.antiFixedWeightSubmodule σ → M) '' (Qind.root '' (s : Set _)) =
      b.restrictedSimpleSet σ := by
    ext x
    simp only [mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
      exact (b.mem_restrictedSimpleIndivisibleFinset hnorm u).mp hu
    · intro hx
      have hx_mem : x ∈ P.restrictedRootSet σ := b.restrictedSimpleSet_subset_restrictedRootSet σ hx
      let v : P.restrictedRootSet σ := ⟨x, hx_mem⟩
      have hind : v ∈ PR.indivisibleRoots :=
        (PR.mem_indivisibleRoots).mpr
          (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit hx)
      refine ⟨Qind.root ⟨v, hind⟩, ⟨⟨v, hind⟩, ?_, rfl⟩, ?_⟩
      · exact (b.mem_restrictedSimpleIndivisibleFinset hnorm ⟨v, hind⟩).mpr hx
      · rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
  Qind.baseOfRootClosure s
    (by
      have hli := (b.restrictedRoot_eq_iff_and_linearIndepOn hsplit).2.linearIndependent
      let g : ↥(s : Set PR.indivisibleRoots) → b.restrictedSimpleSet σ :=
        fun u ↦ ⟨u.1.1.1,
          (b.mem_restrictedSimpleIndivisibleFinset hnorm u.1).mp (Finset.mem_coe.mp u.2)⟩
      have hg_inj : Injective g := fun u v huv ↦
        Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : b.restrictedSimpleSet σ → M) huv)))
      have hfun : (fun u : ↥(s : Set PR.indivisibleRoots) ↦
          (P.antiFixedWeightSubmodule σ).subtype (Qind.root u.1)) =
          (fun x : b.restrictedSimpleSet σ ↦ (x : M)) ∘ g := by
        ext u
        dsimp only [Submodule.coe_subtype, Function.comp_apply, g]
        rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
      have hli_comp : LinearIndependent K
          (fun u : ↥(s : Set PR.indivisibleRoots) ↦
            (P.antiFixedWeightSubmodule σ).subtype (Qind.root u.1)) := by
        rw [hfun]
        exact hli.comp g hg_inj
      change LinearIndepOn K Qind.root (s : Set _)
      exact hli_comp.of_comp (P.antiFixedWeightSubmodule σ).subtype)
    (fun u ↦ by
      obtain ⟨j, _, hju⟩ := mem_restrictedRootSet_iff.mp u.1.2
      obtain ⟨hpos, hneg⟩ := b.restrictedRoot_mem_or_neg_mem_closure σ j
      have hsub_eq : (P.antiFixedWeightSubmodule σ).subtype.toAddMonoidHom ''
          (Qind.root '' (s : Set _)) = b.restrictedSimpleSet σ := himg_sub
      have lift_cl {w : P.antiFixedWeightSubmodule σ}
          (hw : w.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ)) :
          w ∈ AddSubmonoid.closure (Qind.root '' (s : Set _)) := by
        rw [← hsub_eq, ← AddMonoidHom.map_mclosure] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        rwa [show z = w from Subtype.ext hzw] at hz
      by_cases hj : b.IsPos j
      · left
        refine lift_cl ?_
        rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm, ← hju]
        exact hpos hj
      · right
        refine lift_cl ?_
        rw [Submodule.coe_neg, PR.indivisiblePairing_root,
          P.coe_restrictedRootPairing_root hnorm, ← hju]
        exact hneg hj)

@[simp] lemma mem_support_restrictedSimpleBase {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) (u : (P.restrictedRootPairing hnorm).indivisibleRoots) :
    u ∈ (b.restrictedSimpleBase hnorm hsplit).support ↔ u.1.1 ∈ b.restrictedSimpleSet σ := by
  dsimp only [restrictedSimpleBase]
  rw [support_baseOfRootClosure, mem_restrictedSimpleIndivisibleFinset]

private lemma even_pairingIn_of_isMultipliableRoot {κ : Type*} [Finite κ]
    {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (Q : RootPairing κ K U V) [Q.IsCrystallographic] {s : κ} (hs : Q.IsMultipliableRoot s)
    (y : κ) : 2 ∣ Q.pairingIn ℤ y s := by
  obtain ⟨s₂, hs₂⟩ := (Q.isMultipliableRoot_iff).mp hs
  have : Module.IsReflexive K U := .of_isPerfPair Q.toLinearMap
  have : Module.IsReflexive K V := .of_isPerfPair Q.flip.toLinearMap
  have : HasUniqueDiv U := .of_isTorsionFree K U
  have : HasUniqueDiv V := .of_isTorsionFree K V
  have hcor : Q.coroot s = (2 : K) • Q.coroot s₂ := Q.coroot_eq_smul_coroot_iff.mpr hs₂
  refine ⟨Q.pairingIn ℤ y s₂, FaithfulSMul.algebraMap_injective ℤ K ?_⟩
  rw [map_mul, map_ofNat, Q.algebraMap_pairingIn, Q.algebraMap_pairingIn,
    ← Q.root_coroot_eq_pairing, ← Q.root_coroot_eq_pairing, hcor, map_smul, smul_eq_mul]

omit [P.IsReduced] in
/-- Every unmultipliable root of `PR` lies in `PR.indivisiblePairing.rootSpan ℤ`. -/
lemma unmultipliableRoot_mem_indivisible_rootSpan (P : RootPairing ι K M N) [P.IsCrystallographic]
    {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (u : (P.restrictedRootPairing hnorm).unmultipliableRoots) :
    (P.restrictedRootPairing hnorm).unmultipliablePairing.root u ∈
      (P.restrictedRootPairing hnorm).indivisiblePairing.rootSpan ℤ := by
  let PR := P.restrictedRootPairing hnorm
  rw [PR.unmultipliablePairing_root, RootPairing.rootSpan]
  have hrange : range PR.indivisiblePairing.root = PR.root '' PR.indivisibleRoots := by
    ext x
    simp [PR.indivisiblePairing_root]
  rw [hrange, PR.span_int_indivisibleRoots]
  exact subset_span ⟨u.1, rfl⟩

/-- Parity invariance for multipliable simple roots (`thm:restricted-root-system-structure` (2c)):
every unmultipliable restricted root has even coordinate at every multipliable simple root of
`b.restrictedSimpleBase hnorm hsplit`. -/
lemma even_repr_of_isUnmultipliableRoot {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ)
    (u : (P.restrictedRootPairing hnorm).unmultipliableRoots)
    (v : (b.restrictedSimpleBase hnorm hsplit).support)
    (hv : (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1.1) :
    2 ∣ (b.restrictedSimpleBase hnorm hsplit).toWeightBasisInt.repr
      ⟨(P.restrictedRootPairing hnorm).unmultipliablePairing.root u,
        unmultipliableRoot_mem_indivisible_rootSpan P hnorm u⟩ v := by
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  have hind_even : ∀ y : PR.indivisibleRoots, PR.IsUnmultipliableRoot y.1 →
      2 ∣ bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ y) v := by
    intro y
    refine bInd.induction_simple_reflect y
      (p := fun y ↦ PR.IsUnmultipliableRoot y.1 →
        2 ∣ bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ y) v)
      (fun s hs hunm ↦ ?_) (fun x s ih hs hunm ↦ ?_)
    · by_cases hsv : (⟨s, hs⟩ : bInd.support) = v
      · exact absurd hv ((PR.isUnmultipliableRoot_def _).mp (hsv ▸ hunm))
      · have hrepr : bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ s) =
            Finsupp.single ⟨s, hs⟩ 1 := by
          rw [show Qind.rootSpanMem ℤ s = bInd.toWeightBasisInt ⟨s, hs⟩ from
            Subtype.ext (bInd.coe_toWeightBasisInt_apply ⟨s, hs⟩).symm]
          exact bInd.toWeightBasisInt.repr_self _
        rw [hrepr, Finsupp.single_eq_of_ne (Ne.symm hsv)]
        exact dvd_zero 2
    · have hunm_x : PR.IsUnmultipliableRoot x.1 := by
        rw [PR.coe_indivisiblePairing_reflectionPerm] at hunm
        exact (PR.isUnmultipliableRoot_reflectionPerm_iff s.1 x.1).mp hunm
      have hrefl : Qind.rootSpanMem ℤ (Qind.reflectionPerm s x) =
          Qind.rootSpanMem ℤ x - Qind.pairingIn ℤ x s • bInd.toWeightBasisInt ⟨s, hs⟩ := by
        apply Subtype.ext
        change Qind.root (Qind.reflectionPerm s x) =
          Qind.root x - Qind.pairingIn ℤ x s •
            (bInd.toWeightBasisInt ⟨s, hs⟩ : P.antiFixedWeightSubmodule σ)
        rw [bInd.coe_toWeightBasisInt_apply, Qind.root_reflectionPerm,
          reflection_apply, root_coroot'_eq_pairing, ← Qind.algebraMap_pairingIn ℤ,
          algebraMap_int_eq, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
      rw [hrefl, map_sub, map_zsmul, bInd.toWeightBasisInt.repr_self, Finsupp.coe_sub,
        Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hsv : (⟨s, hs⟩ : bInd.support) = v
      · subst hsv
        rw [Finsupp.single_eq_same, mul_one, PR.indivisiblePairing_pairingIn]
        exact dvd_sub (ih hunm_x) (even_pairingIn_of_isMultipliableRoot PR hv x.1)
      · rw [Finsupp.single_eq_of_ne (Ne.symm hsv), mul_zero, sub_zero]
        exact ih hunm_x
  by_cases hu_ind : PR.IsIndivisibleRoot u.1
  · have hmem_eq : (⟨PR.unmultipliablePairing.root u,
        unmultipliableRoot_mem_indivisible_rootSpan P hnorm u⟩ : Qind.rootSpan ℤ) =
        Qind.rootSpanMem ℤ ⟨u.1, PR.mem_indivisibleRoots.mpr hu_ind⟩ :=
      Subtype.ext (by
        change PR.unmultipliablePairing.root u = Qind.root ⟨u.1, PR.mem_indivisibleRoots.mpr hu_ind⟩
        rw [PR.unmultipliablePairing_root, PR.indivisiblePairing_root])
    rw [hmem_eq]
    exact hind_even ⟨u.1, PR.mem_indivisibleRoots.mpr hu_ind⟩ (PR.mem_unmultipliableRoots.mp u.2)
  · obtain ⟨w, hw⟩ := (PR.isDivisibleRoot_iff).mp ((PR.not_isIndivisibleRoot_iff).mp hu_ind)
    have hw_ind : PR.IsIndivisibleRoot w := PR.isIndivisibleRoot_of_root_eq_two_smul hw
    have hmem_eq : (⟨PR.unmultipliablePairing.root u,
        unmultipliableRoot_mem_indivisible_rootSpan P hnorm u⟩ : Qind.rootSpan ℤ) =
        (2 : ℤ) • Qind.rootSpanMem ℤ ⟨w, PR.mem_indivisibleRoots.mpr hw_ind⟩ := by
      apply Subtype.ext
      change PR.unmultipliablePairing.root u =
        (2 : ℤ) • Qind.root ⟨w, PR.mem_indivisibleRoots.mpr hw_ind⟩
      rw [PR.unmultipliablePairing_root, PR.indivisiblePairing_root,
        ← Int.cast_smul_eq_zsmul K, Int.cast_ofNat]
      exact hw
    rw [hmem_eq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right 2 _

/-- Map each simple root `v` of `b.restrictedSimpleBase hnorm hsplit` to its unmultipliable
rescale `v` (if unmultipliable) or `2 • v` (if multipliable). -/
def unmultipliableSimpleMap {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ)
    (v : (b.restrictedSimpleBase hnorm hsplit).support) :
    (P.restrictedRootPairing hnorm).unmultipliableRoots :=
  let PR := P.restrictedRootPairing hnorm
  let := Classical.dec (PR.IsMultipliableRoot v.1.1)
  if h : PR.IsMultipliableRoot v.1.1 then
    ⟨((PR.isMultipliableRoot_iff).mp h).choose,
      PR.mem_unmultipliableRoots.mpr
        (PR.isUnmultipliableRoot_of_root_eq_two_smul
          ((PR.isMultipliableRoot_iff).mp h).choose_spec)⟩
  else
    ⟨v.1.1, PR.mem_unmultipliableRoots.mpr ((PR.isUnmultipliableRoot_def _).mpr h)⟩

lemma unmultipliableSimpleMap_root {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ)
    (v : (b.restrictedSimpleBase hnorm hsplit).support) :
    (P.restrictedRootPairing hnorm).unmultipliablePairing.root
        (b.unmultipliableSimpleMap hnorm hsplit v) =
      @ite _ ((P.restrictedRootPairing hnorm).IsMultipliableRoot v.1.1)
        (Classical.propDecidable _)
        ((2 : K) • (P.restrictedRootPairing hnorm).root v.1.1)
        ((P.restrictedRootPairing hnorm).root v.1.1) := by
  classical
  dsimp only [unmultipliableSimpleMap]
  split_ifs with h
  · rw [(P.restrictedRootPairing hnorm).unmultipliablePairing_root]
    exact ((P.restrictedRootPairing hnorm).isMultipliableRoot_iff.mp h).choose_spec
  · exact (P.restrictedRootPairing hnorm).unmultipliablePairing_root _

lemma unmultipliableSimpleMap_injective {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) :
    Injective (b.unmultipliableSimpleMap hnorm hsplit) := by
  classical
  intro v₁ v₂ h
  let PR := P.restrictedRootPairing hnorm
  let bInd := b.restrictedSimpleBase hnorm hsplit
  have hr := congrArg PR.unmultipliablePairing.root h
  rw [b.unmultipliableSimpleMap_root hnorm hsplit v₁,
    b.unmultipliableSimpleMap_root hnorm hsplit v₂] at hr
  have hli := bInd.linearIndepOn_root.linearIndependent
  set c₁ : K := if PR.IsMultipliableRoot v₁.1.1 then 2 else 1
  set c₂ : K := if PR.IsMultipliableRoot v₂.1.1 then 2 else 1
  have hc₁ : c₁ ≠ 0 := by dsimp [c₁]; split_ifs <;> norm_num
  have h1 : c₁ • PR.indivisiblePairing.root v₁.1 = c₂ • PR.indivisiblePairing.root v₂.1 := by
    dsimp [c₁, c₂]
    rw [PR.indivisiblePairing_root, PR.indivisiblePairing_root]
    split_ifs at hr ⊢ <;> simpa using hr
  by_contra hne
  have hcomb : (Finsupp.linearCombination K (fun v : bInd.support ↦ PR.indivisiblePairing.root v.1))
      (Finsupp.single v₁ c₁ - Finsupp.single v₂ c₂) = 0 := by
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, h1, sub_self]
  have hz := (linearIndependent_iff.mp hli) _ hcomb
  have hv₁ := congrArg (fun f : bInd.support →₀ K ↦ f v₁) hz
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, sub_zero, Finsupp.coe_zero, Pi.zero_apply] at hv₁
  exact hc₁ hv₁

/-- **Base of `(P_{\overline{Φ}})_{\mathrm{unm}}` (`thm:restricted-root-system-structure` (2c))**:
the rescaled simple roots `{α̂ᵢ | i ∈ Δ₁}` form a canonical base `b.unmultipliableSimpleBase` of
`(P.restrictedRootPairing hnorm).unmultipliablePairing`. -/
def unmultipliableSimpleBase {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) :
    (P.restrictedRootPairing hnorm).unmultipliablePairing.Base :=
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let Qunm := PR.unmultipliablePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let f := b.unmultipliableSimpleMap hnorm hsplit
  let := Classical.decEq PR.unmultipliableRoots
  let s : Finset PR.unmultipliableRoots := Finset.univ.image f
  Qunm.baseOfRootClosure s
    (by
      classical
      have hinj := b.unmultipliableSimpleMap_injective hnorm hsplit
      rw [linearIndepOn_iff]
      intro l hl hsum
      have hl' : ∀ v : bInd.support,
          (if PR.IsMultipliableRoot v.1.1 then (2 : K) else 1) * l (f v) = 0 := by
        have hcomb : ∑ v : bInd.support,
            ((if PR.IsMultipliableRoot v.1.1 then (2 : K) else 1) * l (f v)) •
              Qind.root v.1 = 0 := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
          have hsupp : l.support ⊆ s := fun x hx ↦ Finset.mem_coe.mp (hl hx)
          rw [Finset.sum_subset hsupp (fun x _ hx ↦ by
            simp [Finsupp.notMem_support_iff.mp hx])] at hsum
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)] at hsum
          rw [← hsum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [b.unmultipliableSimpleMap_root hnorm hsplit v, PR.indivisiblePairing_root]
          split_ifs <;> [rw [mul_comm, mul_smul]; rw [one_mul]]
        exact Fintype.linearIndependent_iff.mp bInd.linearIndepOn_root.linearIndependent _ hcomb
      ext u
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hu : u ∈ s
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        have h0 := hl' v
        have hc : (if PR.IsMultipliableRoot v.1.1 then (2 : K) else 1) ≠ 0 := by
          split_ifs <;> norm_num
        exact (mul_eq_zero.mp h0).resolve_left hc
      · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hu (Finset.mem_coe.mp (hl hmem)))
    (fun u ↦ by
      classical
      let u_mem : Qind.rootSpan ℤ :=
        ⟨Qunm.root u, unmultipliableRoot_mem_indivisible_rootSpan P hnorm u⟩
      let c : bInd.support → ℤ := fun v ↦ bInd.toWeightBasisInt.repr u_mem v
      have hu_eq : Qunm.root u = ∑ v : bInd.support, (c v : K) • Qind.root v.1 := by
        have h1 := bInd.toWeightBasisInt.sum_repr u_mem
        have h2 := congrArg (Subtype.val : Qind.rootSpan ℤ → P.antiFixedWeightSubmodule σ) h1
        rw [Submodule.coe_sum] at h2
        simpa only [AddSubgroupClass.coe_zsmul, bInd.coe_toWeightBasisInt_apply,
          Int.cast_smul_eq_zsmul K] using h2.symm
      have hsign : (∀ v : bInd.support, 0 ≤ c v) ∨ (∀ v : bInd.support, c v ≤ 0) := by
        by_cases hu_ind : PR.IsIndivisibleRoot u.1
        · rcases bInd.root_mem_or_neg_mem ⟨u.1, PR.mem_indivisibleRoots.mpr hu_ind⟩ with h | h
          · left; intro v
            obtain ⟨d, hd⟩ := Qind.exists_nat_coords_of_mem_closure bInd.support h
            have heq := Qind.linearIndepOn_nat_coords_unique bInd.linearIndepOn_root
              (c₁ := c) (c₂ := fun v ↦ (d v : ℤ)) (by
                rw [← hu_eq, PR.unmultipliablePairing_root, ← PR.indivisiblePairing_root
                  ⟨u.1, PR.mem_indivisibleRoots.mpr hu_ind⟩]
                simpa only [Int.cast_natCast] using hd)
            have hv := congrFun heq v; omega
          · right; intro v
            obtain ⟨d, hd⟩ := Qind.exists_nat_coords_of_mem_closure bInd.support h
            have heq := Qind.linearIndepOn_nat_coords_unique bInd.linearIndepOn_root
              (c₁ := c) (c₂ := fun v ↦ -(d v : ℤ))
              (by
                rw [← hu_eq,
                  show Qunm.root u = -(-Qind.root ⟨u.1, PR.mem_indivisibleRoots.mpr hu_ind⟩)
                    by rw [neg_neg, PR.unmultipliablePairing_root, PR.indivisiblePairing_root],
                  hd, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun v _ ↦ by simp)
            have hv := congrFun heq v; omega
        · obtain ⟨w, hw⟩ := (PR.isDivisibleRoot_iff).mp ((PR.not_isIndivisibleRoot_iff).mp hu_ind)
          have hw_ind : PR.IsIndivisibleRoot w := PR.isIndivisibleRoot_of_root_eq_two_smul hw
          rcases bInd.root_mem_or_neg_mem ⟨w, PR.mem_indivisibleRoots.mpr hw_ind⟩ with h | h
          · left; intro v
            obtain ⟨d, hd⟩ := Qind.exists_nat_coords_of_mem_closure bInd.support h
            have heq := Qind.linearIndepOn_nat_coords_unique bInd.linearIndepOn_root
              (c₁ := c) (c₂ := fun v ↦ 2 * (d v : ℤ))
              (by
                rw [← hu_eq,
                  show Qunm.root u = (2 : K) • Qind.root ⟨w, PR.mem_indivisibleRoots.mpr hw_ind⟩
                    by rw [PR.unmultipliablePairing_root, PR.indivisiblePairing_root]; exact hw,
                  hd, Finset.smul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ by push_cast; rw [smul_smul])
            have hv := congrFun heq v; omega
          · right; intro v
            obtain ⟨d, hd⟩ := Qind.exists_nat_coords_of_mem_closure bInd.support h
            have heq := Qind.linearIndepOn_nat_coords_unique bInd.linearIndepOn_root
              (c₁ := c) (c₂ := fun v ↦ -(2 * (d v : ℤ)))
              (by
                rw [← hu_eq,
                  show Qunm.root u =
                      -((2 : K) • (-Qind.root ⟨w, PR.mem_indivisibleRoots.mpr hw_ind⟩))
                    by rw [smul_neg, neg_neg, PR.unmultipliablePairing_root,
                      PR.indivisiblePairing_root]; exact hw,
                  hd, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun v _ ↦ by push_cast; rw [neg_smul, smul_smul])
            have hv := congrFun heq v; omega
      have hterm_pos : ∀ v : bInd.support, 0 ≤ c v →
          (c v : K) • Qind.root v.1 ∈ AddSubmonoid.closure (Qunm.root '' (s : Set _)) := by
        intro v hcv
        have hfmem : Qunm.root (f v) ∈ AddSubmonoid.closure (Qunm.root '' (s : Set _)) :=
          AddSubmonoid.subset_closure
            ⟨f v, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ v)), rfl⟩
        by_cases hmv : PR.IsMultipliableRoot v.1.1
        · obtain ⟨m, hm⟩ := b.even_repr_of_isUnmultipliableRoot hnorm hsplit u v hmv
          have hm' : c v = 2 * m := hm
          have hm_nonneg : 0 ≤ m := by omega
          have hm_cast : (m.toNat : K) = (m : K) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hm_nonneg]
          have heq : (c v : K) • Qind.root v.1 = m.toNat • Qunm.root (f v) := by
            rw [b.unmultipliableSimpleMap_root hnorm hsplit v, PR.indivisiblePairing_root]
            dsimp only [PR] at hmv
            simp only [hmv, ↓reduceIte]
            rw [← Nat.cast_smul_eq_nsmul K, smul_smul, hm_cast, hm', Int.cast_mul, Int.cast_ofNat,
              mul_comm]
          rw [heq]; exact nsmul_mem hfmem _
        · have hc_cast : ((c v).toNat : K) = (c v : K) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hcv]
          have heq : (c v : K) • Qind.root v.1 = (c v).toNat • Qunm.root (f v) := by
            rw [b.unmultipliableSimpleMap_root hnorm hsplit v, PR.indivisiblePairing_root]
            dsimp only [PR] at hmv
            simp only [hmv, ↓reduceIte]
            rw [← Nat.cast_smul_eq_nsmul K, hc_cast]
          rw [heq]; exact nsmul_mem hfmem _
      rcases hsign with hpos | hneg
      · left; rw [hu_eq]; exact sum_mem fun v _ ↦ hterm_pos v (hpos v)
      · right
        rw [hu_eq, ← Finset.sum_neg_distrib]
        refine sum_mem fun v _ ↦ ?_
        have hcv : 0 ≤ -c v := by linarith [hneg v]
        have hfmem : Qunm.root (f v) ∈ AddSubmonoid.closure (Qunm.root '' (s : Set _)) :=
          AddSubmonoid.subset_closure
            ⟨f v, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ v)), rfl⟩
        by_cases hmv : PR.IsMultipliableRoot v.1.1
        · obtain ⟨m, hm⟩ := b.even_repr_of_isUnmultipliableRoot hnorm hsplit u v hmv
          have hm' : c v = 2 * m := hm
          have hm_nonpos : 0 ≤ -m := by omega
          have hm_cast : ((-m).toNat : K) = (-m : ℤ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hm_nonpos]
          have heq : -((c v : K) • Qind.root v.1) = (-m).toNat • Qunm.root (f v) := by
            rw [b.unmultipliableSimpleMap_root hnorm hsplit v, PR.indivisiblePairing_root]
            dsimp only [PR] at hmv
            simp only [hmv, ↓reduceIte]
            rw [← neg_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul, hm_cast, hm', Int.cast_mul,
              Int.cast_ofNat, Int.cast_neg]
            congr 1; ring
          rw [heq]; exact nsmul_mem hfmem _
        · have hc_cast : ((-c v).toNat : K) = (-c v : ℤ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hcv]
          have heq : -((c v : K) • Qind.root v.1) = (-c v).toNat • Qunm.root (f v) := by
            rw [b.unmultipliableSimpleMap_root hnorm hsplit v, PR.indivisiblePairing_root]
            dsimp only [PR] at hmv
            simp only [hmv, ↓reduceIte]
            rw [← neg_smul, ← Nat.cast_smul_eq_nsmul K, hc_cast, Int.cast_neg]
          rw [heq]; exact nsmul_mem hfmem _)

@[simp] lemma mem_support_unmultipliableSimpleBase {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ)
    (u : (P.restrictedRootPairing hnorm).unmultipliableRoots) :
    u ∈ (b.unmultipliableSimpleBase hnorm hsplit).support ↔
      ∃ v : (b.restrictedSimpleBase hnorm hsplit).support,
        b.unmultipliableSimpleMap hnorm hsplit v = u := by
  classical
  simp [unmultipliableSimpleBase]

/-- The simple coroot of `b.unmultipliableSimpleBase hnorm hsplit` corresponding to `i ∈ Δ₁` equals
`P.unmultipliableRestrictedCoroot σ i` (`thm:restricted-root-system-structure` (2c)). -/
theorem coe_coroot_unmultipliableSimpleMap {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {i : ι} (hi : i ∈ b.splitSimpleSet σ)
    (v : (b.restrictedSimpleBase hnorm hsplit).support) (hv : v.1.1.1 = P.restrictedRoot σ i) :
    ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot
        (b.unmultipliableSimpleMap hnorm hsplit v) : N) =
      P.unmultipliableRestrictedCoroot σ i := by
  classical
  let PR := P.restrictedRootPairing hnorm
  have : Module.IsReflexive K (P.antiFixedWeightSubmodule σ) := .of_isPerfPair PR.toLinearMap
  have : Module.IsReflexive K (P.antiFixedCoweightSubmodule σ) := .of_isPerfPair PR.flip.toLinearMap
  have : HasUniqueDiv (P.antiFixedWeightSubmodule σ) := .of_isTorsionFree K _
  have : HasUniqueDiv (P.antiFixedCoweightSubmodule σ) := .of_isTorsionFree K _
  have hi_nf : i ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi).2
  have hcor_v : (PR.coroot v.1.1 : N) = P.restrictedCoroot σ i :=
    P.coe_restrictedRootPairing_coroot_of_eq hnorm v.1.1 hi_nf hv.symm
  have hmult_iff : PR.IsMultipliableRoot v.1.1 ↔ P.pairingIn ℤ i (σ.indexEquiv i) = 1 := by
    rw [PR.isMultipliableRoot_iff, ← P.two_smul_restrictedRoot_mem_iff hnorm hi_nf]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h2 ↦ ?_⟩
    · have hval := congrArg Subtype.val hw
      dsimp only [PR] at hval
      rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
        P.coe_restrictedRootPairing_root hnorm, hv] at hval
      exact hval ▸ w.2
    · refine ⟨⟨(2 : K) • P.restrictedRoot σ i, h2⟩, Subtype.ext ?_⟩
      dsimp only [PR]
      rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
        P.coe_restrictedRootPairing_root hnorm, hv]
  rw [unmultipliableRestrictedCoroot_def]
  have hroot := b.unmultipliableSimpleMap_root hnorm hsplit v
  by_cases hm : PR.IsMultipliableRoot v.1.1
  · have hm' : (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1.1 := hm
    simp only [hm', ↓reduceIte] at hroot
    simp only [hmult_iff.mp hm, ↓reduceIte]
    rw [PR.unmultipliablePairing_root] at hroot
    have hcor2 : PR.coroot v.1.1 =
        (2 : K) • PR.coroot (b.unmultipliableSimpleMap hnorm hsplit v).1 :=
      PR.coroot_eq_smul_coroot_iff.mpr hroot
    have hval := congrArg (Subtype.val : P.antiFixedCoweightSubmodule σ → N) hcor2
    rw [hcor_v, SetLike.val_smul] at hval
    have hinv := congrArg ((2 : K)⁻¹ • ·) hval
    rw [PR.unmultipliablePairing_coroot]
    simpa [inv_smul_smul₀ (two_ne_zero' K)] using hinv.symm
  · have hm' : ¬ (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1.1 := hm
    simp only [hm', ↓reduceIte] at hroot
    simp only [mt hmult_iff.mpr hm, ↓reduceIte]
    rw [PR.unmultipliablePairing_root] at hroot
    have hidx : (b.unmultipliableSimpleMap hnorm hsplit v).1 = v.1.1 := PR.root.injective hroot
    rw [PR.unmultipliablePairing_coroot, hidx, hcor_v]

/-- **Non-reducedness characterization (`thm:restricted-root-system-structure` (4b))**: under a
split normal root involution `σ` relative to `b`, the following are equivalent:
1. `¬ (P.restrictedRootPairing hnorm).IsReduced`,
2. `∃ i ∈ b.splitSimpleSet σ, P.pairingIn ℤ i (σ.indexEquiv i) = 1`,
3. `∃ i : ι, P.pairingIn ℤ i (σ.indexEquiv i) = 1`. -/
theorem not_isReduced_restrictedRootPairing_iff {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ) :
    List.TFAE
      [¬ (P.restrictedRootPairing hnorm).IsReduced,
       ∃ i ∈ b.splitSimpleSet σ, P.pairingIn ℤ i (σ.indexEquiv i) = 1,
       ∃ i : ι, P.pairingIn ℤ i (σ.indexEquiv i) = 1] := by
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  tfae_have 1 → 2 := fun hnot_red ↦ by
    rw [PR.isReduced_iff_indivisibleRoots_eq_univ] at hnot_red
    obtain ⟨x, hx_not⟩ := Set.nonempty_compl.mpr hnot_red
    have hx_not' : ¬ PR.IsIndivisibleRoot x := fun h ↦ hx_not (PR.mem_indivisibleRoots.mpr h)
    obtain ⟨y, hy⟩ := (PR.isDivisibleRoot_iff).mp ((PR.not_isIndivisibleRoot_iff).mp hx_not')
    have hy_ind : PR.IsIndivisibleRoot y := PR.isIndivisibleRoot_of_root_eq_two_smul hy
    have hy_mult : PR.IsMultipliableRoot y := (PR.isMultipliableRoot_iff).mpr ⟨x, hy⟩
    obtain ⟨s, hs, w, hw⟩ :=
      TauCeti.exists_mem_support_weylGroupToPerm_eq bInd ⟨y, PR.mem_indivisibleRoots.mpr hy_ind⟩
    have hs_mult : PR.IsMultipliableRoot s.1 := by
      have hw_smul : Qind.root (Qind.weylGroupToPerm w s) =
          PR.indivisibleWeylGroupEquiv w • PR.root s.1 := by
        rw [PR.indivisibleWeylGroupEquiv_smul, ← PR.indivisiblePairing_root s,
          ← Qind.weylGroup_apply_root]
      rw [hw, PR.indivisiblePairing_root] at hw_smul
      have hperm : PR.weylGroupToPerm (PR.indivisibleWeylGroupEquiv w) s.1 = y :=
        PR.root.injective (by rw [← PR.weylGroup_apply_root]; exact hw_smul.symm)
      have hpres : ∀ g : PR.weylGroup, ∀ z : P.restrictedRootSet σ,
          PR.IsMultipliableRoot (PR.weylGroupToPerm g z) ↔ PR.IsMultipliableRoot z := fun g ↦ by
        obtain ⟨g, hg⟩ := g
        induction hg using weylGroup.induction with
        | mem k => intro z; exact PR.isMultipliableRoot_reflectionPerm_iff k z
        | one => intro z; simp
        | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
          intro z
          change PR.IsMultipliableRoot
            (PR.weylGroupToPerm (⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩) z) ↔ _
          rw [map_mul, Equiv.Perm.mul_apply, ih₁, ih₂]
      exact (hpres (PR.indivisibleWeylGroupEquiv w) s.1).mp (hperm.symm ▸ hy_mult)
    have hs_mem : s.1.1 ∈ b.restrictedSimpleSet σ :=
      (b.mem_support_restrictedSimpleBase hnorm hsplit s).mp hs
    rw [restrictedSimpleSet_def] at hs_mem
    obtain ⟨i, hi_split, hi_eq⟩ := hs_mem
    have hi_nf : i ∈ P.nonFixedRoots σ :=
      P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi_split).2
    refine ⟨i, hi_split, (P.two_smul_restrictedRoot_mem_iff hnorm hi_nf).mp ?_⟩
    obtain ⟨z, hz⟩ := (PR.isMultipliableRoot_iff).mp hs_mult
    have hz_val := congrArg Subtype.val hz
    dsimp only [PR] at hz_val
    rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
      P.coe_restrictedRootPairing_root hnorm, ← hi_eq] at hz_val
    exact hz_val ▸ z.2
  tfae_have 2 → 3 := fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩
  tfae_have 3 → 1 := fun ⟨i, hi1⟩ hred ↦ by
    have hi_nf : i ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr fun hfix ↦ by
      rw [hfix, P.pairingIn_same] at hi1; omega
    have h2mem : (2 : K) • P.restrictedRoot σ i ∈ P.restrictedRootSet σ :=
      (P.two_smul_restrictedRoot_mem_iff hnorm hi_nf).mpr hi1
    have himem : P.restrictedRoot σ i ∈ P.restrictedRootSet σ :=
      mem_restrictedRootSet_iff.mpr ⟨i, hi_nf, rfl⟩
    have hnot : ¬ PR.IsIndivisibleRoot ⟨(2 : K) • P.restrictedRoot σ i, h2mem⟩ := by
      rw [PR.not_isIndivisibleRoot_iff, PR.isDivisibleRoot_iff]
      exact ⟨⟨P.restrictedRoot σ i, himem⟩, Subtype.ext (by
        dsimp only [PR]
        rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
          P.coe_restrictedRootPairing_root hnorm])⟩
    have hall : (⟨(2 : K) • P.restrictedRoot σ i, h2mem⟩ : P.restrictedRootSet σ) ∈
        PR.indivisibleRoots := by
      rw [PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred]; trivial
    exact hnot (PR.mem_indivisibleRoots.mp hall)
  tfae_finish

end RestrictedBases

end Base

end RootPairing
