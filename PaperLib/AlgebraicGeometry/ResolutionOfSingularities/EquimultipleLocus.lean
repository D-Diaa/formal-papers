/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceMultiplicity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProperCurveLocus
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

import Mathlib.RingTheory.Ideal.Operations
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Equimultiple Loci, Regular Symbolic Powers, and Infinite Closed-Point Chains

This module develops symbolic-power, topological, and local-algebraic infrastructure for
regular local rings, equimultiple loci `equimultipleLocus H m = {w : W | m ≤ multAt H w}`,
and Noetherian proper towers:

1. **Symbolic-power equality for regular ideals in arbitrary regular local rings**:
   - `isPrime_span_regularSystem_subset`, `mem_pow_of_mem_regularSystem_subset_pow`,
     `mem_maximalIdeal_pow_of_mem_regularSystem_subset_pow` (arbitrary subset of a regular
     system of parameters).
   - `mem_pow_of_isRegularLocalRing_quotient`,
     `mem_maximalIdeal_pow_of_isRegularLocalRing_quotient` (arbitrary ideal with regular quotient).
2. **Noetherian closedness criterion, coheight bounds, and generic curve upper bound**:
   - `isClosed_of_specializes_of_exists_open_disjoint`,
     `coheight_le_of_topologicalKrullDim_le`, `coheight_lt_of_specializes_ne`,
     `coheight_eq_succ_of_specializes_ne`, `topologicalKrullDim_vanishingIdeal_closure_le`,
     `notMem_maximalIdeal_pow_succ_of_regular_pair`,
     `exists_open_disjoint_equimultipleLocus_of_curve`.
3. **Closedness of `equimultipleLocus H m` and global multiplicity bound**:
   - `coheight_ge_two_of_mem_equimultipleLocus`, `isClosed_equimultipleLocus`,
     `isClosed_equimultipleLocus_of_isJ2Scheme`,
     `isClosed_equimultipleLocus_of_isProper_specComplete`, `exists_max_multAt`.
4. **Infinite closed-point chains in Noetherian proper towers**:
   - `exists_closedPoint_of_isClosed_nonempty`, `exists_infinite_closedPoint_chain`,
     `exists_infinite_closedPoint_chain_scheme`.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

/-! ### Section 1: Symbolic Powers of Regular Ideals in Regular Local Rings -/

section RegularSymbolicPow

private theorem maximalIdeal_le_ringJacobson (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal R ≤ Ring.jacobson R :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).ge

private theorem exists_mul_of_mem_span_singleton_mul {R : Type*} [CommRing R]
    {a : R} {J : Ideal R} {y : R} (hy : y ∈ Ideal.span ({a} : Set R) * J) :
    ∃ b ∈ J, y = a * b :=
  Submodule.mul_induction_on hy
    (fun _ hr s hs ↦ let ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr
      ⟨c * s, Ideal.mul_mem_left _ c hs, by rw [hc]; ring⟩)
    (fun _ _ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦ ⟨b₁ + b₂, add_mem hb₁ hb₂, by rw [h₁, h₂]; ring⟩)

private theorem sup_pow_succ_le {R : Type*} [CommRing R] (A B : Ideal R) :
    ∀ m : ℕ, (A ⊔ B) ^ (m + 1) ≤ A * (A ⊔ B) ^ m ⊔ B ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    refine (pow_succ' (A ⊔ B) (m + 1) ▸ Ideal.mul_mono_right (sup_pow_succ_le A B m)).trans ?_
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact (Ideal.mul_mono_right (pow_succ' (A ⊔ B) m ▸ Ideal.mul_mono_left le_sup_left)).trans
        le_sup_left
    · exact (Ideal.mul_mono_right (Ideal.pow_right_mono le_sup_right (m + 1))).trans le_sup_left
    · rw [← mul_assoc, mul_comm B A, mul_assoc]
      exact (Ideal.mul_mono_right (pow_succ' (A ⊔ B) m ▸ Ideal.mul_mono_left le_sup_right)).trans
        le_sup_left
    · rw [← pow_succ' B (m + 1)]; exact le_sup_right

private theorem spanFinrank_span_range_le {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    (Ideal.span (Set.range f)).spanFinrank ≤ n := by
  classical
  calc (Ideal.span (Set.range f)).spanFinrank
      ≤ (Set.range f).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)
    _ = (Finset.univ.image f).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    _ ≤ n := Finset.card_image_le.trans (by simp)

private theorem mem_span_regularSystem_prefix_not_mem_sq_and_tail {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {d' n : ℕ} (x : Fin (d' + 1) → R)
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d' + 1) :
    x 0 ∉ maximalIdeal R ^ 2 ∧
      x 0 ∉ Ideal.span ((x ∘ Fin.succ) '' {j : Fin d' | j.1 < n}) := by
  let x' : Fin d' → R := x ∘ Fin.succ
  have hcard_lt : ¬ (maximalIdeal R ≤ Ideal.span (Set.range x')) := fun hle ↦ by
    have hsub : Ideal.span (Set.range x') ≤ maximalIdeal R :=
      hx_span ▸ Ideal.span_mono (Set.range_comp_subset_range Fin.succ x)
    have hsf : (maximalIdeal R).spanFinrank ≤ d' :=
      le_antisymm hle hsub ▸ spanFinrank_span_range_le x'
    omega
  refine ⟨fun hx02 ↦ hcard_lt (Submodule.le_of_le_smul_of_le_jacobson
    (maximalIdeal R).fg_of_isNoetherianRing (maximalIdeal_le_ringJacobson R) ?_),
    fun hx0J ↦ hcard_lt ?_⟩
  · conv_lhs => rw [← hx_span]
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact Fin.cases (Submodule.mem_sup_right (by rwa [smul_eq_mul, ← sq]))
      (fun j ↦ Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)) i
  · rw [← hx_span, Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact Fin.cases (Ideal.span_mono (Set.image_subset_range x' _) hx0J)
      (fun j ↦ Ideal.subset_span ⟨j, rfl⟩) i

private theorem mem_pow_of_mul_mem_regularSystem_prefix (r : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ} (_ : r ≤ d)
      (x : Fin d → R), Ideal.span (Set.range x) = maximalIdeal R →
      (maximalIdeal R).spanFinrank = d →
      ∀ {s f : R}, s ∉ Ideal.span (x '' {j : Fin d | j.1 < r}) →
      ∀ (m : ℕ), s * f ∈ Ideal.span (x '' {j : Fin d | j.1 < r}) ^ m →
      f ∈ Ideal.span (x '' {j : Fin d | j.1 < r}) ^ m := by
  induction r with
  | zero =>
    intro R _ _ d _ x _ _ s f hs m hsf
    have hbot : Ideal.span (x '' {j : Fin d | j.1 < 0}) = ⊥ := by simp
    rw [hbot] at hs hsf ⊢
    cases m with
    | zero => simp
    | succ k =>
      rw [← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero k), Ideal.zero_eq_bot, Ideal.mem_bot]
        at hsf ⊢
      exact (mul_eq_zero.mp hsf).resolve_left (by simpa using hs)
  | succ n ih =>
    intro R _ _ d hr x hx_span hx_rank s f hs m hsf
    cases d with
    | zero => omega
    | succ d' =>
      let u₀ : R := x 0
      let x' : Fin d' → R := x ∘ Fin.succ
      let J : Ideal R := Ideal.span (x' '' {j : Fin d' | j.1 < n})
      let I : Ideal R := Ideal.span (x '' {j : Fin (d' + 1) | j.1 < n + 1})
      have hI_eq : I = Ideal.span {u₀} ⊔ J := by
        dsimp only [I, J, u₀, x']; rw [← Ideal.span_union]; congr 1; ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
          Function.comp_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact Fin.cases (fun _ ↦ Or.inl rfl) (fun j hj ↦ Or.inr ⟨j, by simpa using hj, rfl⟩) i hi
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨j.succ, by simpa using hj, rfl⟩
      obtain ⟨hu₀_not2, hu₀_notJ⟩ :=
        mem_span_regularSystem_prefix_not_mem_sq_and_tail (n := n) x hx_span hx_rank
      have hu₀_m : u₀ ∈ maximalIdeal R := hx_span ▸ Ideal.subset_span ⟨0, rfl⟩
      have hu₀_ne0 : u₀ ≠ 0 := fun h0 ↦
        hu₀_not2 (by change u₀ ∈ _; rw [h0]; exact zero_mem _)
      let Q := R ⧸ Ideal.span ({u₀} : Set R)
      let mkQ : R →+* Q := Ideal.Quotient.mk (Ideal.span ({u₀} : Set R))
      have _ : IsRegularLocalRing Q :=
        TauCeti.IsRegularLocalRing.quotient_span_singleton hu₀_m hu₀_not2
      let x'_Q : Fin d' → Q := mkQ ∘ x'
      have hx'Q_span : Ideal.span (Set.range x'_Q) = maximalIdeal Q := by
        have hmap : (maximalIdeal R).map mkQ = maximalIdeal Q :=
          IsLocalRing.map_maximalIdeal_of_surjective mkQ Ideal.Quotient.mk_surjective
        rw [← hmap, ← hx_span, Ideal.map_span]
        refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
        · rintro _ ⟨j, rfl⟩; exact ⟨x (j.succ), ⟨j.succ, rfl⟩, rfl⟩
        · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          refine Fin.cases ?_ (fun j ↦ Ideal.subset_span ⟨j, rfl⟩) i
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]; exact zero_mem _
      have hx'Q_rank : (maximalIdeal Q).spanFinrank = d' := by
        have hdim_succ := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
          (fun _ _ h ↦ mul_left_cancel₀ hu₀_ne0 h) hu₀_m
        rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := Q),
          ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hx_rank] at hdim_succ
        have hcast : (((maximalIdeal Q).spanFinrank + 1 : ℕ) : WithBot ℕ∞) =
            ((d' + 1 : ℕ) : WithBot ℕ∞) := by simpa using hdim_succ
        have hn : (maximalIdeal Q).spanFinrank + 1 = d' + 1 := by exact_mod_cast hcast
        omega
      let y : Fin (d' + 1) → R := Fin.snoc x' u₀
      have hy_span : Ideal.span (Set.range y) = maximalIdeal R := by
        rw [← hx_span]; congr 1; ext t; simp only [Set.mem_range]
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases ⟨0, by simp [y, u₀]⟩
            (fun j ↦ ⟨j.succ, by simp [y, x']⟩) i,
          fun ⟨i, hi⟩ ↦ hi ▸ Fin.cases ⟨Fin.last d', by simp [y, u₀]⟩
            (fun j ↦ ⟨j.castSucc, by simp [y, x']⟩) i⟩
      have hy_J : Ideal.span (y '' {j : Fin (d' + 1) | j.1 < n}) = J := by
        dsimp only [J]; congr 1; ext t; simp only [Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨fun ⟨i, hi, hit⟩ ↦ hit ▸ Fin.lastCases (fun h ↦ by simp at h; omega)
            (fun j hj ↦ ⟨j, by simpa using hj, by simp [y]⟩) i hi,
          fun ⟨j, hj, hjt⟩ ↦ ⟨j.castSucc, by simpa using hj, by simp [y, hjt]⟩⟩
      have hIQ : I.map mkQ = Ideal.span (x'_Q '' {j : Fin d' | j.1 < n}) := by
        rw [hI_eq, Ideal.map_sup]
        have h0 : (Ideal.span ({u₀} : Set R)).map mkQ = ⊥ := by
          rw [Ideal.map_span, Set.image_singleton,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), Ideal.span_singleton_zero]
        rw [h0, bot_sup_eq, Ideal.map_span, ← Set.image_comp]
      induction m generalizing f with
      | zero => simp
      | succ m ih_m =>
        have hmkQ_s : mkQ s ∉ I.map mkQ := fun hms ↦ hs <| by
          rcases (Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective).mp hms with
            ⟨t, htI, hts⟩
          have hsub : s - t ∈ Ideal.span ({u₀} : Set R) :=
            Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hts, sub_self])
          rw [show s = t + (s - t) by ring]
          exact add_mem htI ((hI_eq ▸ le_sup_left) hsub)
        have hmkQ_sf : mkQ s * mkQ f ∈ (I.map mkQ) ^ (m + 1) := by
          rw [← map_mul, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem mkQ hsf
        have hmkQ_f : mkQ f ∈ (I.map mkQ) ^ (m + 1) := by
          rw [hIQ] at hmkQ_s hmkQ_sf ⊢
          exact ih (Nat.le_of_lt_succ hr) x'_Q hx'Q_span hx'Q_rank hmkQ_s (m + 1) hmkQ_sf
        rw [← Ideal.map_pow] at hmkQ_f
        obtain ⟨g, hg, hgf⟩ :=
          (Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective).mp hmkQ_f
        have hdiff : f - g ∈ Ideal.span ({u₀} : Set R) :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hgf, sub_self])
        rcases Ideal.mem_span_singleton.mp hdiff with ⟨h, hh⟩
        have hf_eq : f = g + u₀ * h := by linear_combination hh
        have hush_mem : u₀ * (s * h) ∈ I ^ (m + 1) := by
          rw [show u₀ * (s * h) = s * f - s * g by rw [hf_eq]; ring]
          exact sub_mem hsf (Ideal.mul_mem_left _ s hg)
        have hsup := sup_pow_succ_le (Ideal.span ({u₀} : Set R)) J m
        rw [← hI_eq] at hsup
        rcases Submodule.mem_sup.mp (hsup hush_mem) with ⟨y₁, hy₁, v, hv, hy₁v⟩
        rcases exists_mul_of_mem_span_singleton_mul hy₁ with ⟨w, hw, rfl⟩
        have huv : u₀ * (s * h - w) = v := by linear_combination hy₁v.symm
        have hsh_sub_mem : s * h - w ∈ J ^ (m + 1) := by
          rw [← hy_J]
          exact ih (by omega : n ≤ d' + 1) y hy_span hx_rank
            (by rw [hy_J]; exact hu₀_notJ) (m + 1) (by rw [hy_J, huv]; exact hv)
        have hsh_mem : s * h ∈ I ^ m := by
          rw [show s * h = w + (s * h - w) by ring]
          exact add_mem hw (Ideal.pow_right_mono (hI_eq ▸ le_sup_right) m
            (Ideal.pow_le_pow_right (Nat.le_succ m) hsh_sub_mem))
        have hh_mem : h ∈ I ^ m := ih_m hsh_mem
        rw [hf_eq]
        exact add_mem hg (pow_succ' I m ▸ Ideal.mul_mem_mul
          (hI_eq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)) hh_mem)

private theorem exists_equiv_prefix_of_finset {d : ℕ} (S : Finset (Fin d)) :
    ∃ e : Fin d ≃ Fin d, e '' {j : Fin d | j.1 < S.card} = (S : Set (Fin d)) := by
  classical
  let e₁ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e₂ : Fin Sᶜ.card ≃ (Sᶜ : Finset (Fin d)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  have hsum : S.card + Sᶜ.card = d := by simp [Finset.card_add_card_compl]
  let eSum : Fin d ≃ Fin (S.card + Sᶜ.card) := finCongr hsum.symm
  let eSplit : Fin (S.card + Sᶜ.card) ≃ Fin S.card ⊕ Fin Sᶜ.card := finSumFinEquiv.symm
  let eParts : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin d :=
    { toFun := Sum.elim (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)
      invFun := fun k ↦ if hk : k ∈ S then Sum.inl (e₁.symm ⟨k, hk⟩)
        else Sum.inr (e₂.symm ⟨k, Finset.mem_compl.mpr hk⟩)
      left_inv := by rintro (i | j) <;> [simp [(e₁ i).2]; simp [Finset.mem_compl.mp (e₂ j).2]]
      right_inv := fun k ↦ by by_cases hk : k ∈ S <;> simp [hk] }
  refine ⟨(eSum.trans eSplit).trans eParts, ?_⟩
  ext k; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Equiv.trans_apply]
  refine ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ ?_, fun hk ↦ ?_⟩
  · have hj' : (eSum j).1 < S.card := by simpa [eSum] using hj
    rw [show eSplit (eSum j) = Sum.inl ⟨(eSum j).1, hj'⟩ from
      finSumFinEquiv.injective (by simp [eSplit])]
    exact (e₁ ⟨(eSum j).1, hj'⟩).2
  · let i := e₁.symm ⟨k, hk⟩
    refine ⟨eSum.symm (eSplit.symm (Sum.inl i)), ?_, by simp [eParts, i]⟩
    have hj : (eSum (eSum.symm (eSplit.symm (Sum.inl i)))).1 = i.1 := by simp [eSplit]
    simpa [eSum] using hj ▸ i.2

/-- Any subset of a regular system of parameters in a regular local ring generates a prime ideal. -/
theorem isPrime_span_regularSystem_subset {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (S : Set (Fin d)) :
    (Ideal.span (x '' S)).IsPrime := by
  classical
  let Sf : Finset (Fin d) := Set.Finite.toFinset (Set.toFinite S)
  obtain ⟨e, he⟩ := exists_equiv_prefix_of_finset Sf
  let y : Fin d → R := x ∘ e
  have hy_span : Ideal.span (Set.range y) = maximalIdeal R := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hx_span
  have hI : Ideal.span (x '' S) = Ideal.span (y '' {j : Fin d | j.1 < Sf.card}) := by
    rw [← Set.Finite.coe_toFinset (Set.toFinite S), ← he, Set.image_comp]
  rw [hI]
  have _ : IsRegularLocalRing (R ⧸ Ideal.span (y '' {j : Fin d | j.1 < Sf.card})) :=
    _root_.IsRegularLocalRing.isRegularLocalRing_quotient_of_regularSystem
      (by simpa using Finset.card_le_univ Sf) hy_span hx_rank rfl
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- **Regular symbolic power equality (regular system subset)**: in any regular local ring `R`,
if `p` is generated by an arbitrary subset of a regular system of parameters, then every element of
`(p · R_p)^m` lies in `p^m` (`p^(m) = p^m`). -/
theorem mem_pow_of_mem_regularSystem_subset_pow {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (S : Set (Fin d))
    (p : Ideal R) [p.IsPrime] (hp : p = Ideal.span (x '' S)) {f : R} {m : ℕ}
    (hf : algebraMap R (Localization.AtPrime p) f ∈
      (p.map (algebraMap R (Localization.AtPrime p))) ^ m) :
    f ∈ p ^ m := by
  classical
  let Sf : Finset (Fin d) := Set.Finite.toFinset (Set.toFinite S)
  obtain ⟨e, he⟩ := exists_equiv_prefix_of_finset Sf
  let y : Fin d → R := x ∘ e
  have hy_span : Ideal.span (Set.range y) = maximalIdeal R := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hx_span
  have hp_eq : p = Ideal.span (y '' {j : Fin d | j.1 < Sf.card}) := by
    rw [hp, ← Set.Finite.coe_toFinset (Set.toFinite S), ← he, Set.image_comp]
  rw [← Ideal.map_pow] at hf
  obtain ⟨s, hs, hsf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    p.primeCompl (Localization.AtPrime p) (p ^ m) f).mp hf
  change s ∉ p at hs
  rw [hp_eq] at hs hsf ⊢
  exact mem_pow_of_mul_mem_regularSystem_prefix Sf.card
    (by simpa using Finset.card_le_univ Sf) y hy_span hx_rank hs m hsf

/-- **Regular symbolic power equality (maximal-ideal containment)**: under the hypotheses of
`mem_pow_of_mem_regularSystem_subset_pow`, `f ∈ maximalIdeal R ^ m`. -/
theorem mem_maximalIdeal_pow_of_mem_regularSystem_subset_pow {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (S : Set (Fin d))
    (p : Ideal R) [p.IsPrime] (hp : p = Ideal.span (x '' S)) {f : R} {m : ℕ}
    (hf : algebraMap R (Localization.AtPrime p) f ∈
      (p.map (algebraMap R (Localization.AtPrime p))) ^ m) :
    f ∈ maximalIdeal R ^ m :=
  Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top) m
    (mem_pow_of_mem_regularSystem_subset_pow hx_span hx_rank S p hp hf)

/-- **Regular symbolic power equality (regular quotient)**: in any regular local ring `R`, if
`R ⧸ p` is a regular local ring, then `p^(m) = p^m` for every `m : ℕ`. -/
theorem mem_pow_of_isRegularLocalRing_quotient {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (p : Ideal R) [p.IsPrime] [IsRegularLocalRing (R ⧸ p)] {f : R} {m : ℕ}
    (hf : algebraMap R (Localization.AtPrime p) f ∈
      (p.map (algebraMap R (Localization.AtPrime p))) ^ m) :
    f ∈ p ^ m := by
  obtain ⟨d, r, x, _, hx_span, hx_rank, hJ⟩ := Ideal.exists_regularSystem_of_quotient p
  exact mem_pow_of_mem_regularSystem_subset_pow hx_span hx_rank {j : Fin d | j.1 < r} p hJ hf

/-- **Regular symbolic power equality (maximal-ideal containment, regular quotient)**: if `R` and
`R ⧸ p` are regular local rings and `f ∈ (p · R_p)^m`, then `f ∈ maximalIdeal R ^ m`. -/
theorem mem_maximalIdeal_pow_of_isRegularLocalRing_quotient {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] [IsRegularLocalRing (R ⧸ p)] {f : R} {m : ℕ}
    (hf : algebraMap R (Localization.AtPrime p) f ∈
      (p.map (algebraMap R (Localization.AtPrime p))) ^ m) :
    f ∈ maximalIdeal R ^ m :=
  Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top) m
    (mem_pow_of_isRegularLocalRing_quotient p hf)

end RegularSymbolicPow

/-! ### Section 2: Noetherian Closedness Criterion and Generic Curve Upper Bound -/

section NoetherianClosedness

/-- **Noetherian closedness criterion**: in a Noetherian quasi-sober space `W`, a
specialization-stable subset `E` is closed if every irreducible closed subset `Z` whose generic
points avoid `E` has a nonempty open subset `Z ∩ U` disjoint from `E`. -/
theorem isClosed_of_specializes_of_exists_open_disjoint {W : Type*} [TopologicalSpace W]
    [NoetherianSpace W] [QuasiSober W] (E : Set W)
    (hspec : ∀ ⦃x y : W⦄, x ∈ E → x ⤳ y → y ∈ E)
    (hopen : ∀ Z : Closeds W, IsIrreducible (Z : Set W) →
      (∀ z ∈ (Z : Set W), IsGenericPoint z (Z : Set W) → z ∉ E) →
      ∃ U : Set W, IsOpen U ∧ ((Z : Set W) ∩ U).Nonempty ∧ Disjoint ((Z : Set W) ∩ U) E) :
    IsClosed E := by
  suffices h : ∀ Z : Closeds W, IsClosed (E ∩ (Z : Set W)) by simpa using h ⊤
  intro Z; apply wellFounded_lt.induction Z; intro Z ih
  by_cases hne : (Z : Set W).Nonempty
  · by_cases hirr : IsIrreducible (Z : Set W)
    · let z : W := hirr.genericPoint
      have hz_gen : IsGenericPoint z (Z : Set W) :=
        hirr.isGenericPoint_genericPoint_closure.trans Z.isClosed.closure_eq
      by_cases hzE : z ∈ E
      · rw [Set.inter_eq_right.mpr fun y hy ↦
          hspec hzE (specializes_iff_mem_closure.mpr (hz_gen.def ▸ hy))]
        exact Z.isClosed
      · obtain ⟨U, hU, ⟨w₀, hw₀Z, hw₀U⟩, hdisj⟩ := hopen Z hirr fun z' _ hz' hz'E ↦
          hzE (hspec hz'E (specializes_iff_mem_closure.mpr (hz'.def ▸ hz_gen.mem)))
        let Z' : Closeds W := ⟨(Z : Set W) \ U, Z.isClosed.sdiff hU⟩
        have hlt : Z' < Z := lt_of_le_of_ne Set.sdiff_subset fun heq ↦
          ((congrArg SetLike.coe heq).ge hw₀Z : w₀ ∈ (Z : Set W) \ U).2 hw₀U
        have hEq : E ∩ (Z : Set W) = E ∩ (Z' : Set W) := Set.ext fun w ↦
          ⟨fun ⟨hwE, hwZ⟩ ↦ ⟨hwE, hwZ, fun hwU ↦ Set.disjoint_left.mp hdisj ⟨hwZ, hwU⟩ hwE⟩,
           fun ⟨hwE, hwZ, _⟩ ↦ ⟨hwE, hwZ⟩⟩
        rw [hEq]; exact ih Z' hlt
    · have hnotpre : ¬ IsPreirreducible (Z : Set W) := fun hp ↦ hirr ⟨hne, hp⟩
      rw [IsPreirreducible] at hnotpre; push Not at hnotpre
      obtain ⟨U₁, U₂, hU₁, hU₂, ⟨w₁, hw₁Z, hw₁U⟩, ⟨w₂, hw₂Z, hw₂U⟩, hEmpty⟩ := hnotpre
      let Z₁ : Closeds W := ⟨(Z : Set W) \ U₁, Z.isClosed.sdiff hU₁⟩
      let Z₂ : Closeds W := ⟨(Z : Set W) \ U₂, Z.isClosed.sdiff hU₂⟩
      have hlt₁ : Z₁ < Z := lt_of_le_of_ne Set.sdiff_subset fun heq ↦
        ((congrArg SetLike.coe heq).ge hw₁Z : w₁ ∈ (Z : Set W) \ U₁).2 hw₁U
      have hlt₂ : Z₂ < Z := lt_of_le_of_ne Set.sdiff_subset fun heq ↦
        ((congrArg SetLike.coe heq).ge hw₂Z : w₂ ∈ (Z : Set W) \ U₂).2 hw₂U
      have hcov : (Z : Set W) = (Z₁ : Set W) ∪ (Z₂ : Set W) := Set.ext fun w ↦
        ⟨fun hwZ ↦ by
          by_contra hnot; rw [Set.mem_union] at hnot; push Not at hnot
          exact Set.eq_empty_iff_forall_notMem.mp hEmpty w
            ⟨hwZ, by by_contra h; exact hnot.1 ⟨hwZ, h⟩, by by_contra h; exact hnot.2 ⟨hwZ, h⟩⟩,
         by rintro (⟨hwZ, _⟩ | ⟨hwZ, _⟩) <;> exact hwZ⟩
      rw [hcov, Set.inter_union_distrib_left]; exact (ih Z₁ hlt₁).union (ih Z₂ hlt₂)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.inter_empty]; exact isClosed_empty

/-- On a scheme of topological Krull dimension `≤ d`, every point has `Order.coheight w ≤ d`. -/
theorem coheight_le_of_topologicalKrullDim_le {W : Scheme.{u}} {d : ℕ∞}
    (hdimW : topologicalKrullDim W ≤ d) (w : W) : Order.coheight w ≤ d :=
  WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim w).trans hdimW)

/-- On a scheme, strict specialization strictly increases coheight whenever the source point has
finite coheight. -/
theorem coheight_lt_of_specializes_ne {W : Scheme.{u}} {x y : W}
    (hx : Order.coheight x < ⊤) (hxy : x ⤳ y) (hne : x ≠ y) :
    Order.coheight x < Order.coheight y := by
  have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun hyx ↦ hne (hxy.antisymm (Scheme.le_iff_specializes.mp hyx)).eq)
  exact Order.coheight_strictAnti hlt hx

/-- On a scheme of finite topological Krull dimension `≤ d`, strict specialization strictly
increases coheight. -/
theorem coheight_lt_of_specializes_ne_of_dim_le {W : Scheme.{u}} {d : ℕ}
    (hdimW : topologicalKrullDim W ≤ (d : ℕ∞)) {x y : W} (hxy : x ⤳ y) (hne : x ≠ y) :
    Order.coheight x < Order.coheight y :=
  coheight_lt_of_specializes_ne
    (lt_of_le_of_lt (coheight_le_of_topologicalKrullDim_le hdimW x) (WithTop.coe_lt_top d))
    hxy hne

/-- On a scheme of dimension `≤ d + 1`, strict specialization from a point of coheight `d` reaches a
point of coheight `d + 1`. -/
theorem coheight_eq_succ_of_specializes_ne {W : Scheme.{u}} {d : ℕ}
    (hdimW : topologicalKrullDim W ≤ ((d + 1 : ℕ) : ℕ∞)) {η w : W}
    (hη : Order.coheight η = (d : ℕ)) (hsp : η ⤳ w) (hne : η ≠ w) :
    Order.coheight w = ((d + 1 : ℕ) : ℕ∞) := by
  have hfin : Order.coheight η < ⊤ := hη ▸ WithTop.coe_lt_top (d : ℕ)
  have hlt : Order.coheight η < Order.coheight w := coheight_lt_of_specializes_ne hfin hsp hne
  rw [hη] at hlt
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ Order.coheight w := by
    cases hc : Order.coheight w with
    | top => exact le_top
    | coe n =>
      rw [hc] at hlt
      have hn : d < n := by exact_mod_cast hlt
      exact_mod_cast (show d + 1 ≤ n by omega)
  exact le_antisymm (coheight_le_of_topologicalKrullDim_le hdimW w) hle

/-- On a scheme of finite Krull dimension `≤ d`, the reduced closed subscheme `closure {η}` for a
point of coheight `≥ k` has topological Krull dimension `≤ d - k`. -/
theorem topologicalKrullDim_vanishingIdeal_closure_le {W : Scheme.{u}} {d k : ℕ}
    (hdimW : topologicalKrullDim W ≤ (d : ℕ∞)) {η : W} (hη : (k : ℕ∞) ≤ Order.coheight η) :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme ≤
        ((d - k : ℕ) : ℕ∞) := by
  let Z : Closeds W := ⟨closure ({η} : Set W), isClosed_closure⟩
  let I_Z := Scheme.IdealSheafData.vanishingIdeal Z
  let j := I_Z.subschemeι
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun c ↦ WithBot.coe_le_coe.mpr <| Order.coheight_le_iff.mpr fun l _ ↦ ?_
  have hstep : ∀ t : ℕ, t ≤ l.length →
      ((k + t : ℕ) : ℕ∞) ≤ Order.coheight (j (l ⟨l.length - t, by omega⟩)) := by
    intro t; induction t with
    | zero =>
      intro _; simp only [Nat.add_zero, Nat.sub_zero]
      have hmem : j (l ⟨l.length, Nat.lt_succ_self l.length⟩) ∈ closure ({η} : Set W) := by
        have : j (l ⟨l.length, Nat.lt_succ_self l.length⟩) ∈ Set.range j := ⟨_, rfl⟩
        rwa [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
      exact hη.trans (Order.coheight_anti (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr hmem)))
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let i₁ : Fin (l.length + 1) := ⟨l.length - (t + 1), by omega⟩
      let i₂ : Fin (l.length + 1) := ⟨l.length - t, by omega⟩
      have hlt_c : l i₁ < l i₂ :=
        l.strictMono (show i₁ < i₂ by change l.length - (t + 1) < l.length - t; omega)
      have hsp : j (l i₂) ⤳ j (l i₁) := (Scheme.le_iff_specializes.mp hlt_c.le).map j.continuous
      have hne : j (l i₂) ≠ j (l i₁) := fun h ↦ hlt_c.ne' (j.isClosedEmbedding.injective h)
      have hlt_kt : ((k + t : ℕ) : ℕ∞) < Order.coheight (j (l i₁)) :=
        hprev.trans_lt (coheight_lt_of_specializes_ne_of_dim_le hdimW hsp hne)
      cases hc : Order.coheight (j (l i₁)) with
      | top => exact le_top
      | coe m =>
        rw [hc] at hlt_kt
        have hm : k + t < m := by exact_mod_cast hlt_kt
        exact_mod_cast (show k + (t + 1) ≤ m by omega)
  have h0 := hstep l.length le_rfl; simp only [Nat.sub_self] at h0
  have hd := h0.trans (coheight_le_of_topologicalKrullDim_le hdimW (j (l ⟨0, Nat.zero_lt_succ _⟩)))
  have hnat : k + l.length ≤ d := by exact_mod_cast hd
  exact_mod_cast (show l.length ≤ d - k by omega)

private theorem exists_notMem_mul_ideal_le_of_loc_le {A S : Type u} [CommRing A] [CommRing S]
    [Algebra A S] {P : Ideal A} [P.IsPrime] [IsLocalization.AtPrime S P]
    {J K : Ideal A} (hJ_fg : J.FG)
    (hloc : J.map (algebraMap A S) ≤ K.map (algebraMap A S)) :
    ∃ h : A, h ∉ P ∧ ∀ g ∈ J, h * g ∈ K := by
  classical
  obtain ⟨s, hs⟩ := hJ_fg
  have hgen : ∀ g : s, ∃ t : A, t ∉ P ∧ t * g.1 ∈ K := fun g ↦
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S K g.1).mp
      (hloc (Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span g.2)))
  choose t htP htg using hgen
  refine ⟨∏ g : s, t g, P.primeCompl.prod_mem fun g _ ↦ htP g, fun g hg ↦ ?_⟩
  rw [← hs] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases Finset.dvd_prod_of_mem t (Finset.mem_univ ⟨x, hx⟩) with ⟨c, hc⟩
    rw [hc, mul_comm (t ⟨x, hx⟩) c, mul_assoc]; exact Ideal.mul_mem_left K c (htg ⟨x, hx⟩)
  | zero => rw [mul_zero]; exact K.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact K.add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left K a hx

private theorem stalk_gen_ne_zero {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w : W) {f : W.presheaf.stalk w}
    (hf : ι.ker.stalkIdeal w = Ideal.span {f}) : f ≠ 0 := fun h0 ↦
  H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])

private theorem monomial_mem_span_pair_pow {R : Type*} [CommRing R] (u z : R) (n : ℕ)
    (i : Fin (n + 1)) : u ^ i.1 * z ^ (n - i.1) ∈ Ideal.span ({u, z} : Set R) ^ n := by
  have hpow : u ^ i.1 * z ^ (n - i.1) ∈ Ideal.span ({u, z} : Set R) ^ (i.1 + (n - i.1)) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) i.1)
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
  rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)] at hpow

private theorem mem_span_pair_pow_iff {R : Type*} [CommRing R] (u z : R) (n : ℕ) (x : R) :
    x ∈ Ideal.span ({u, z} : Set R) ^ n ↔
      ∃ a : Fin (n + 1) → R, x = ∑ i : Fin (n + 1), a i * (u ^ i.1 * z ^ (n - i.1)) := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact ⟨fun _ ↦ x, by simp⟩
  | succ n ih =>
    constructor
    · intro hx
      rw [pow_succ'] at hx
      have hspan : Ideal.span ({u, z} : Set R) = Ideal.span {u} ⊔ Ideal.span {z} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [hspan, Submodule.sup_mul, Submodule.mem_sup] at hx
      rcases hx with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rcases exists_mul_of_mem_span_singleton_mul hy₁ with ⟨b₁, hb₁, rfl⟩
      rcases exists_mul_of_mem_span_singleton_mul hy₂ with ⟨b₂, hb₂, rfl⟩
      rw [← hspan] at hb₁ hb₂
      rcases (ih b₁).mp hb₁ with ⟨a₁, ha₁⟩
      rcases (ih b₂).mp hb₂ with ⟨a₂, ha₂⟩
      let a : Fin (n + 2) → R := fun i ↦
        (if h0 : i.1 = 0 then 0 else a₁ ⟨i.1 - 1, by omega⟩) +
        (if hn : i.1 = n + 1 then 0 else a₂ ⟨i.1, by omega⟩)
      refine ⟨a, ?_⟩
      have h1 : u * b₁ = ∑ i : Fin (n + 2),
          (if h0 : i.1 = 0 then (0 : R) else a₁ ⟨i.1 - 1, by omega⟩) *
            (u ^ i.1 * z ^ (n + 1 - i.1)) := by
        symm; rw [Fin.sum_univ_succ, ha₁, Finset.mul_sum]
        simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
          Fin.eta]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
      have h2 : z * b₂ = ∑ i : Fin (n + 2),
          (if hn : i.1 = n + 1 then (0 : R) else a₂ ⟨i.1, by omega⟩) *
            (u ^ i.1 * z ^ (n + 1 - i.1)) := by
        symm; rw [Fin.sum_univ_castSucc, ha₂, Finset.mul_sum]
        simp only [Fin.val_last, ↓reduceDIte, zero_mul, add_zero, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : j.1 ≠ n + 1 := by omega
        simp only [hne, ↓reduceDIte, Fin.eta]
        rw [show n + 1 - j.1 = (n - j.1) + 1 by omega, pow_succ']; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [a]; ring
    · rintro ⟨a, rfl⟩
      exact Ideal.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ (a i) (monomial_mem_span_pair_pow u z (n + 1) i)

private theorem forall_mem_span_pair_of_sum_mem_pow_succ {R : Type*} [CommRing R] [IsDomain R]
    {u z : R} (hu0 : u ≠ 0) (hu_prime : (Ideal.span ({u} : Set R)).IsPrime)
    (hz_not : z ∉ Ideal.span ({u} : Set R)) (n : ℕ) (a : Fin (n + 1) → R)
    (hsum : ∑ i : Fin (n + 1), a i * (u ^ i.1 * z ^ (n - i.1)) ∈
      Ideal.span ({u, z} : Set R) ^ (n + 1)) :
    ∀ i : Fin (n + 1), a i ∈ Ideal.span ({u, z} : Set R) := by
  induction n with
  | zero => intro i; fin_cases i; simpa [pow_one] using hsum
  | succ n ih =>
    let S : R := ∑ j : Fin (n + 1), a j.succ * (u ^ j.1 * z ^ (n - j.1))
    have hsplit : ∑ i : Fin (n + 2), a i * (u ^ i.1 * z ^ (n + 1 - i.1)) =
        a 0 * z ^ (n + 1) + u * S := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub, S, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    have hsup : Ideal.span ({u, z} : Set R) ^ (n + 2) ≤
        Ideal.span {u} * Ideal.span ({u, z} : Set R) ^ (n + 1) ⊔ Ideal.span {z ^ (n + 2)} := by
      have hsp : Ideal.span ({u, z} : Set R) = Ideal.span {u} ⊔ Ideal.span {z} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [hsp, ← Ideal.span_singleton_pow]; exact sup_pow_succ_le _ _ (n + 1)
    rcases Submodule.mem_sup.mp (hsup (hsplit ▸ hsum)) with ⟨y₁, hy₁, y₂, hy₂, hsum_eq⟩
    rcases exists_mul_of_mem_span_singleton_mul hy₁ with ⟨g, hg, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy₂ with ⟨e, rfl⟩
    have hdiff : (a 0 - z * e) * z ^ (n + 1) = u * (g - S) := by
      have : a 0 * z ^ (n + 1) + u * S = u * g + z ^ (n + 2) * e := hsum_eq.symm
      rw [pow_succ'] at this; linear_combination this
    have hsub_u : a 0 - z * e ∈ Ideal.span ({u} : Set R) := by
      rcases hu_prime.mem_or_mem (hdiff ▸ Ideal.mem_span_singleton.mpr ⟨g - S, rfl⟩) with h1 | h2
      · exact h1
      · exact absurd (hu_prime.mem_of_pow_mem _ h2) hz_not
    rcases Ideal.mem_span_singleton.mp hsub_u with ⟨b, hb⟩
    have ha0 : a 0 ∈ Ideal.span ({u, z} : Set R) := by
      rw [eq_add_of_sub_eq hb]
      exact add_mem (Ideal.mul_mem_right b _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right e _ (Ideal.subset_span (by simp)))
    have hS_eq : S = g - b * z ^ (n + 1) := by
      have hmul : u * (b * z ^ (n + 1)) = u * (g - S) := by
        calc u * (b * z ^ (n + 1)) = (u * b) * z ^ (n + 1) := by ring
          _ = (a 0 - z * e) * z ^ (n + 1) := by rw [← hb]
          _ = u * (g - S) := hdiff
      linear_combination mul_left_cancel₀ hu0 hmul
    have hS_mem : S ∈ Ideal.span ({u, z} : Set R) ^ (n + 1) :=
      hS_eq ▸ sub_mem hg (Ideal.mul_mem_left _ b
        (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) (n + 1)))
    exact fun i ↦ Fin.cases ha0 (ih (fun j ↦ a j.succ) hS_mem) i

/-- Local algebra step for regular pairs in arbitrary finite-dimensional regular local rings:
if `R` and `R ⧸ (u, z)` are regular local rings with `dim (R ⧸ (u, z)) + 2 ≤ dim R`, and
`h₃ * f₁ = ∑ c_i u^i z^(r - i)` with `c_{j₀}` a unit in `R`, then `f₁ ∉ maximalIdeal R ^ (r + 1)`.
-/
theorem notMem_maximalIdeal_pow_succ_of_regular_pair {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {u z f₁ h₃ : R} {r : ℕ}
    (hI_ne_top : Ideal.span ({u, z} : Set R) ≠ ⊤)
    (hquot_reg : IsRegularLocalRing (R ⧸ Ideal.span ({u, z} : Set R)))
    (hdim_quot : ringKrullDim (R ⧸ Ideal.span ({u, z} : Set R)) + 2 ≤ ringKrullDim R)
    {c : Fin (r + 1) → R} (hc_eq : h₃ * f₁ = ∑ i : Fin (r + 1), c i * (u ^ i.1 * z ^ (r - i.1)))
    {j₀ : Fin (r + 1)} (hcj₀ : IsUnit (c j₀)) :
    f₁ ∉ maximalIdeal R ^ (r + 1) := by
  classical
  let I : Ideal R := Ideal.span ({u, z} : Set R)
  let k : ℕ := (maximalIdeal (R ⧸ I)).spanFinrank
  obtain ⟨s_q, hs_q_card, hs_q_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (maximalIdeal (R ⧸ I)).fg_of_isNoetherianRing
  let e_q : Fin k ≃ s_q := (Fintype.equivFinOfCardEq (by simpa [k] using hs_q_card)).symm
  choose v hv using fun i : Fin k ↦ Ideal.Quotient.mk_surjective (I := I) (e_q i).1
  let x : Fin (k + 2) → R := Fin.append v ![u, z]
  have hx_span : Ideal.span (Set.range x) = maximalIdeal R := by
    have hmap : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have hq_span : Ideal.span (Set.range (fun i : Fin k ↦ Ideal.Quotient.mk I (v i))) =
        maximalIdeal (R ⧸ I) := by
      rw [← hs_q_span]; congr 1; ext t; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hv i ▸ (e_q i).2),
        fun ht ↦ ⟨e_q.symm ⟨t, ht⟩, by rw [hv]; simp⟩⟩
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · dsimp only [x]; rw [Fin.append_left]; by_contra hnv
        have hj_mem : Ideal.Quotient.mk I (v j) ∈ maximalIdeal (R ⧸ I) :=
          hq_span ▸ Ideal.subset_span ⟨j, rfl⟩
        exact IsLocalRing.notMem_maximalIdeal.mpr
          ((IsLocalRing.notMem_maximalIdeal.mp hnv).map _) hj_mem
      · dsimp only [x]; rw [Fin.append_right]
        fin_cases j <;> exact IsLocalRing.le_maximalIdeal hI_ne_top (Ideal.subset_span (by simp))
    · intro y hy
      have hy_q : Ideal.Quotient.mk I y ∈ (Ideal.span (Set.range v)).map (Ideal.Quotient.mk I) := by
        rw [Ideal.map_span, ← Set.range_comp]; exact hq_span ▸ hmap ▸ Ideal.mem_map_of_mem _ hy
      obtain ⟨w, hw, hwy⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy_q
      have hsub_span : Ideal.span (Set.range v) ≤ Ideal.span (Set.range x) :=
        Ideal.span_mono fun _ ⟨j, hj⟩ ↦
          ⟨Fin.castAdd 2 j, by dsimp only [x]; rw [Fin.append_left]; exact hj⟩
      have hI_le : I ≤ Ideal.span (Set.range x) := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨Ideal.subset_span ⟨Fin.natAdd k 0, by dsimp only [x]; simp [Fin.append_right]⟩,
          Ideal.subset_span ⟨Fin.natAdd k 1, by dsimp only [x]; simp [Fin.append_right]⟩⟩
      have hdiff : y - w ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hwy, sub_self])
      rw [show y = w + (y - w) by ring]; exact add_mem (hsub_span hw) (hI_le hdiff)
  have hsf_ge : k + 2 ≤ (maximalIdeal R).spanFinrank := by
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I),
      ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at hdim_quot
    have hcast : ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
      simpa [k] using hdim_quot
    exact_mod_cast hcast
  have hx_rank : (maximalIdeal R).spanFinrank = k + 2 :=
    le_antisymm (hx_span ▸ spanFinrank_span_range_le x) hsf_ge
  let K : Ideal R := Ideal.span (x '' {j : Fin (k + 2) | j.1 < k})
  let R' := R ⧸ K
  let mkR' : R →+* R' := Ideal.Quotient.mk K
  have _ : IsRegularLocalRing R' :=
    _root_.IsRegularLocalRing.isRegularLocalRing_quotient_of_regularSystem
      (Nat.le_add_right k 2) hx_span hx_rank rfl
  have hsfR' : (maximalIdeal R').spanFinrank = 2 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R')).trans
      (_root_.IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem
        (Nat.le_add_right k 2) hx_span hx_rank rfl)
    have hcast : ((maximalIdeal R').spanFinrank : WithBot ℕ∞) = (2 : ℕ) := by simpa using h
    exact_mod_cast hcast
  have hspanR' : Ideal.span ({mkR' u, mkR' z} : Set R') = maximalIdeal R' := by
    have hmap : (maximalIdeal R).map mkR' = maximalIdeal R' :=
      IsLocalRing.map_maximalIdeal_of_surjective mkR' Ideal.Quotient.mk_surjective
    rw [← hmap, ← hx_span, Ideal.map_span]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
    · rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨u, ⟨Fin.natAdd k 0, by dsimp only [x]; simp [Fin.append_right]⟩, rfl⟩,
        ⟨z, ⟨Fin.natAdd k 1, by dsimp only [x]; simp [Fin.append_right]⟩, rfl⟩⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · have h0 : mkR' (x (Fin.castAdd 2 j)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.castAdd 2 j, by simp, rfl⟩)
        rw [h0]; exact zero_mem _
      · dsimp only [x]; rw [Fin.append_right]; fin_cases j <;> exact Ideal.subset_span (by simp)
  have hpair_span : Ideal.span (Set.range ![mkR' u, mkR' z]) = maximalIdeal R' := by
    rw [← hspanR']; congr 1; ext t; simp; tauto
  have hpair_span' : Ideal.span (Set.range ![mkR' z, mkR' u]) = maximalIdeal R' := by
    rw [← hspanR']; congr 1; ext t; simp
  have hu'2 : mkR' u ∉ maximalIdeal R' ^ 2 :=
    (mem_span_regularSystem_prefix_not_mem_sq_and_tail (n := 1) ![mkR' u, mkR' z]
      hpair_span hsfR').1
  have hu'0 : mkR' u ≠ 0 := fun h0 ↦ hu'2 (h0 ▸ zero_mem _)
  have hu'_prime : (Ideal.span ({mkR' u} : Set R')).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq
      (hspanR' ▸ Ideal.subset_span (by simp)) hu'2
  have hz'_not : mkR' z ∉ Ideal.span ({mkR' u} : Set R') := by
    have h := (mem_span_regularSystem_prefix_not_mem_sq_and_tail (n := 1) ![mkR' z, mkR' u]
      hpair_span' hsfR').2
    have hset : (![mkR' z, mkR' u] ∘ Fin.succ) '' {j : Fin 1 | j.1 < 1} = ({mkR' u} : Set R') := by
      ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply,
        Set.mem_singleton_iff, Fin.exists_fin_one]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Nat.zero_lt_one, h.symm⟩⟩
    rwa [hset] at h
  intro hf₁_pow
  have hsum_R' : ∑ i : Fin (r + 1), mkR' (c i) * (mkR' u ^ i.1 * mkR' z ^ (r - i.1)) ∈
      Ideal.span ({mkR' u, mkR' z} : Set R') ^ (r + 1) := by
    rw [hspanR']
    have hmap : (maximalIdeal R).map mkR' = maximalIdeal R' :=
      IsLocalRing.map_maximalIdeal_of_surjective mkR' Ideal.Quotient.mk_surjective
    have h1 : mkR' (h₃ * f₁) ∈ maximalIdeal R' ^ (r + 1) := by
      rw [← hmap, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem mkR' (Ideal.mul_mem_left _ h₃ hf₁_pow)
    simpa [hc_eq, map_sum, map_mul, map_pow] using h1
  have hcj₀_mem' := forall_mem_span_pair_of_sum_mem_pow_succ hu'0 hu'_prime hz'_not r
    (fun i ↦ mkR' (c i)) hsum_R' j₀
  rw [hspanR'] at hcj₀_mem'
  exact IsLocalRing.notMem_maximalIdeal.mpr (hcj₀.map mkR') hcj₀_mem'

/-- **Generic curve upper bound**: if `η : W` has `Order.coheight η = 2`, the reduced curve
`C = (vanishingIdeal ⟨closure {η}, _⟩).subscheme` satisfies `HasNonemptyOpenRegular C`, and
`multAt H η < m`, then there is an open `U ⊆ W` such that `closure {η} ∩ U` is nonempty and
disjoint from `equimultipleLocus H m`. -/
theorem exists_open_disjoint_equimultipleLocus_of_curve {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {η : W} (hη : Order.coheight η = 2)
    (hregC : HasNonemptyOpenRegular
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme)
    {m : ℕ} (hlt : multAt H η < m) :
    ∃ U : Set W, IsOpen U ∧ (closure ({η} : Set W) ∩ U).Nonempty ∧
      Disjoint (closure ({η} : Set W) ∩ U) (equimultipleLocus H m) := by
  classical
  have _ := H.isNoetherianW; have _ := H.isRegularW; have _ := H.isClosedImmersion
  by_cases hr0 : multAt H η = 0
  · refine ⟨(Set.range ι)ᶜ, ι.isClosedEmbedding.isClosed_range.isOpen_compl,
      ⟨η, subset_closure rfl, (multAt_eq_zero_iff H η).mp hr0⟩, Set.disjoint_left.mpr fun w ⟨_, hw⟩
      hwE ↦ hw (equimultipleLocus_subset_range H (by omega) hwE)⟩
  · let r := multAt H η
    let Z : Closeds W := ⟨closure ({η} : Set W), isClosed_closure⟩
    let I_Z := Scheme.IdealSheafData.vanishingIdeal Z
    let C := I_Z.subscheme; let j := I_Z.subschemeι
    obtain ⟨U_C, hUC_ne, hUC_reg⟩ := hregC
    have hηC_mem : genericPoint C ∈ U_C :=
      hUC_ne.elim fun x hx ↦ (genericPoint_specializes x).mem_open U_C.isOpen hx
    have hj_gen : j (genericPoint C) = η :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton η
    let W₁ : Set W := (j '' (U_C : Set C)ᶜ)ᶜ
    have hW₁_open : IsOpen W₁ :=
      (j.isClosedEmbedding.isClosedMap _ U_C.isOpen.isClosed_compl).isOpen_compl
    have hηW₁ : η ∈ W₁ := fun ⟨c, hc_not, hcj⟩ ↦
      hc_not ((j.isClosedEmbedding.injective (hcj.trans hj_gen.symm)) ▸ hηC_mem)
    obtain ⟨U₀, hU₀, hηU₀, hU₀_sub⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⟨W₁, hW₁_open⟩) hηW₁
    let U₀a : W.affineOpens := ⟨U₀, hU₀⟩
    let A := Γ(W, U₀)
    have _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian U₀a
    let P := hU₀.primeIdealOf ⟨η, hηU₀⟩; have _ : P.asIdeal.IsPrime := P.2
    let _ := W.presheaf.algebra_section_stalk ⟨η, hηU₀⟩
    have _ : IsLocalization.AtPrime (W.presheaf.stalk η) P.asIdeal :=
      hU₀.isLocalization_stalk ⟨η, hηU₀⟩
    have hsf_η : (maximalIdeal (W.presheaf.stalk η)).spanFinrank = 2 := by
      have h : (((maximalIdeal (W.presheaf.stalk η)).spanFinrank : ℕ) : WithBot ℕ∞) = (2 : ℕ) :=
        (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := W.presheaf.stalk η)).trans
          (by rw [ringKrullDim_stalk_eq_coheight, hη]; rfl)
      exact_mod_cast h
    obtain ⟨s_gen, hs_gen_card, hs_gen_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank
        (maximalIdeal (W.presheaf.stalk η)).fg_of_isNoetherianRing
    obtain ⟨u_η, z_η, -, hs_eq⟩ := Finset.card_eq_two.mp (hs_gen_card.trans hsf_η)
    obtain ⟨⟨u, su⟩, hu_eq⟩ := IsLocalization.surj P.asIdeal.primeCompl u_η
    obtain ⟨⟨z, sz⟩, hz_eq⟩ := IsLocalization.surj P.asIdeal.primeCompl z_η
    let Sη := W.presheaf.stalk η
    have huP : u ∈ P.asIdeal :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Sη P.asIdeal u).mp (hu_eq ▸
        Ideal.mul_mem_right _ _ (hs_gen_span ▸ hs_eq ▸ Ideal.subset_span (by simp)))
    have hzP : z ∈ P.asIdeal :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Sη P.asIdeal z).mp (hz_eq ▸
        Ideal.mul_mem_right _ _ (hs_gen_span ▸ hs_eq ▸ Ideal.subset_span (by simp)))
    have hspan_loc : P.asIdeal.map (algebraMap A Sη) =
        (Ideal.span ({u, z} : Set A)).map (algebraMap A Sη) := by
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal Sη]
      refine le_antisymm ?_ (by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff,
          Set.singleton_subset_iff]
        exact ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff _ P.asIdeal u).mpr huP,
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P.asIdeal z).mpr hzP⟩)
      rw [← hs_gen_span, hs_eq, Finset.coe_insert, Finset.coe_singleton, Ideal.span_le,
        Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · have hsu := IsLocalization.map_units Sη su
        have hmem := Ideal.mul_mem_left _ ((hsu.unit⁻¹ : Sηˣ) : Sη)
          (Ideal.mem_map_of_mem (algebraMap A Sη) (Ideal.subset_span (Set.mem_insert u {z})))
        rwa [← hu_eq, mul_comm u_η, ← mul_assoc, hsu.val_inv_mul, one_mul] at hmem
      · have hsz := IsLocalization.map_units Sη sz
        have hmem := Ideal.mul_mem_left _ ((hsz.unit⁻¹ : Sηˣ) : Sη)
          (Ideal.mem_map_of_mem (algebraMap A Sη)
            (Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton z))))
        rwa [← hz_eq, mul_comm z_η, ← mul_assoc, hsz.val_inv_mul, one_mul] at hmem
    obtain ⟨h₁, hh₁P, hh₁_mul⟩ := exists_notMem_mul_ideal_le_of_loc_le
      (S := W.presheaf.stalk η) (P := P.asIdeal) (IsNoetherian.noetherian P.asIdeal) hspan_loc.le
    obtain ⟨f_η, hf_η_span⟩ := H.locallyPrincipal η
    obtain ⟨⟨f₀, sf₀⟩, hf₀_eq⟩ := IsLocalization.surj P.asIdeal.primeCompl f_η
    have hstalk_eq : ι.ker.stalkIdeal η =
        (ι.ker.ideal U₀a).map (algebraMap A (W.presheaf.stalk η)) :=
      ι.ker.stalkIdeal_eq_map_germ U₀a η hηU₀
    have hf₀_mem : algebraMap A (W.presheaf.stalk η) f₀ ∈
        (ι.ker.ideal U₀a).map (algebraMap A (W.presheaf.stalk η)) := by
      rw [← hstalk_eq, hf_η_span, ← hf₀_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    obtain ⟨t₀, ht₀P, ht₀f₀_mem⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.asIdeal.primeCompl
        (W.presheaf.stalk η) (ι.ker.ideal U₀a) f₀).mp hf₀_mem
    let f₁ : A := t₀ * f₀
    have hf₁_gen : ι.ker.stalkIdeal η = Ideal.span {algebraMap A (W.presheaf.stalk η) f₁} := by
      have hsf := IsLocalization.map_units (W.presheaf.stalk η) sf₀
      have ht₀u := IsLocalization.map_units (M := P.asIdeal.primeCompl) (W.presheaf.stalk η)
        ⟨t₀, ht₀P⟩
      rw [hf_η_span]; refine le_antisymm ?_ (by
        rw [Ideal.span_singleton_le_iff_mem, ← hf_η_span, hstalk_eq]
        exact Ideal.mem_map_of_mem _ ht₀f₀_mem)
      rw [Ideal.span_singleton_le_iff_mem]
      have hmem := Ideal.mul_mem_left (Ideal.span {algebraMap A (W.presheaf.stalk η) f₁})
        (((ht₀u.unit⁻¹ : (W.presheaf.stalk η)ˣ) : W.presheaf.stalk η) *
          ((hsf.unit⁻¹ : (W.presheaf.stalk η)ˣ) : W.presheaf.stalk η)) (Ideal.subset_span rfl)
      rwa [show ((ht₀u.unit⁻¹ : (W.presheaf.stalk η)ˣ) : W.presheaf.stalk η) *
          ((hsf.unit⁻¹ : (W.presheaf.stalk η)ˣ) : W.presheaf.stalk η) *
          algebraMap A (W.presheaf.stalk η) f₁ = f_η by
        dsimp only [f₁]; rw [map_mul, ← hf₀_eq]
        calc _ = ((ht₀u.unit⁻¹ : (W.presheaf.stalk η)ˣ).1 * algebraMap A (W.presheaf.stalk η) t₀) *
              (((hsf.unit⁻¹ : (W.presheaf.stalk η)ˣ).1 *
                algebraMap A (W.presheaf.stalk η) sf₀.1) * f_η) := by ring
          _ = f_η := by rw [ht₀u.val_inv_mul, hsf.val_inv_mul, one_mul, one_mul]] at hmem
    have hker_le_loc : (ι.ker.ideal U₀a).map (algebraMap A (W.presheaf.stalk η)) ≤
        (Ideal.span {f₁}).map (algebraMap A (W.presheaf.stalk η)) := by
      rw [← hstalk_eq, hf₁_gen, Ideal.map_span, Set.image_singleton]
    obtain ⟨h₂, hh₂P, hh₂_mul⟩ := exists_notMem_mul_ideal_le_of_loc_le
      (S := W.presheaf.stalk η) (P := P.asIdeal) (IsNoetherian.noetherian (ι.ker.ideal U₀a))
      hker_le_loc
    have hf₁_ne0_η : algebraMap A (W.presheaf.stalk η) f₁ ≠ 0 := stalk_gen_ne_zero H η hf₁_gen
    have hord_f₁ : ordMax (algebraMap A (W.presheaf.stalk η) f₁) = r :=
      (multAt_eq_ordMax H η hf₁_gen).symm
    have hf₁_pow_loc : algebraMap A (W.presheaf.stalk η) f₁ ∈
        (Ideal.span ({u, z} : Set A) ^ r).map (algebraMap A (W.presheaf.stalk η)) := by
      rw [Ideal.map_pow, ← hspan_loc,
        IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal (W.presheaf.stalk η), ← hord_f₁]
      exact mem_maximalIdeal_pow_ordMax hf₁_ne0_η
    obtain ⟨h₃, hh₃P, hh₃f₁⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.asIdeal.primeCompl
        (W.presheaf.stalk η) (Ideal.span ({u, z} : Set A) ^ r) f₁).mp hf₁_pow_loc
    obtain ⟨c, hc_eq⟩ := (mem_span_pair_pow_iff u z r (h₃ * f₁)).mp hh₃f₁
    have hex_j₀ : ∃ j₀ : Fin (r + 1), c j₀ ∉ P.asIdeal := by
      by_contra hall; push Not at hall
      have hle : Ideal.span ({u, z} : Set A) ≤ P.asIdeal := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨huP, hzP⟩
      have hmem_succ : h₃ * f₁ ∈ P.asIdeal ^ (r + 1) := by
        rw [hc_eq]; refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hall i)
          (Ideal.pow_right_mono hle r (monomial_mem_span_pair_pow u z r i))
      have hmem_η : algebraMap A (W.presheaf.stalk η) (h₃ * f₁) ∈
          maximalIdeal (W.presheaf.stalk η) ^ (r + 1) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal (W.presheaf.stalk η),
          ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hmem_succ
      rw [map_mul] at hmem_η
      have hh₃u := IsLocalization.map_units (W.presheaf.stalk η) ⟨h₃, hh₃P⟩
      have hf₁_succ := Ideal.mul_mem_left _
        ((hh₃u.unit⁻¹ : (W.presheaf.stalk η)ˣ) : W.presheaf.stalk η) hmem_η
      rw [← mul_assoc, hh₃u.val_inv_mul, one_mul] at hf₁_succ
      exact notMem_maximalIdeal_pow_ordMax_succ hf₁_ne0_η (hord_f₁.symm ▸ hf₁_succ)
    obtain ⟨j₀, hj₀P⟩ := hex_j₀
    let s : A := h₁ * h₂ * h₃ * c j₀
    have hsP : s ∉ P.asIdeal := P.asIdeal.primeCompl.mul_mem
      (P.asIdeal.primeCompl.mul_mem (P.asIdeal.primeCompl.mul_mem hh₁P hh₂P) hh₃P) hj₀P
    let U : W.Opens := W.basicOpen (U := U₀) s
    refine ⟨(U : Set W), U.isOpen, ⟨η, subset_closure rfl, ?_⟩, ?_⟩
    · change η ∈ W.basicOpen s; rw [Scheme.mem_basicOpen W s η hηU₀]
      exact IsLocalization.map_units (M := P.asIdeal.primeCompl) (W.presheaf.stalk η) ⟨s, hsP⟩
    · rw [Set.disjoint_left]; intro w ⟨hw_cl, hwU⟩ hwE
      have hwU₀ : w ∈ U₀ := W.basicOpen_le s hwU
      by_cases hwη : w = η
      · rw [hwη, mem_equimultipleLocus_iff] at hwE; exact not_le.mpr hlt hwE
      · have hηw : η ⤳ w := specializes_iff_mem_closure.mpr hw_cl
        have hco_w : Order.coheight w = 3 :=
          coheight_eq_succ_of_specializes_ne H.dimW hη hηw (Ne.symm hwη)
        let R := W.presheaf.stalk w
        have hdimR : ringKrullDim R = 3 := by rw [ringKrullDim_stalk_eq_coheight, hco_w]; rfl
        let _ := W.presheaf.algebra_section_stalk ⟨w, hwU₀⟩
        have hsu : IsUnit (algebraMap A R s) := (Scheme.mem_basicOpen W s w hwU₀).mp hwU
        have hmul_u : ∀ x y : A, x * y = s → IsUnit (algebraMap A R x) := fun x y hxy ↦
          isUnit_of_mul_isUnit_left (y := algebraMap A R y) (by rw [← map_mul, hxy]; exact hsu)
        have hh₁u : IsUnit (algebraMap A R h₁) := hmul_u h₁ (h₂ * h₃ * c j₀) (by dsimp [s]; ring)
        have hh₂u : IsUnit (algebraMap A R h₂) := hmul_u h₂ (h₁ * h₃ * c j₀) (by dsimp [s]; ring)
        have hcj₀u : IsUnit (algebraMap A R (c j₀)) :=
          hmul_u (c j₀) (h₁ * h₂ * h₃) (by dsimp [s]; ring)
        have hker_w : ι.ker.stalkIdeal w = Ideal.span {algebraMap A R f₁} := by
          rw [ι.ker.stalkIdeal_eq_map_germ U₀a w hwU₀]
          refine le_antisymm ?_
            ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ht₀f₀_mem))
          rw [Ideal.map_le_iff_le_comap]; intro g hg
          obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hh₂_mul g hg)
          change algebraMap A R g ∈ Ideal.span {algebraMap A R f₁}
          have h1 := congrArg (algebraMap A R) hd; rw [map_mul, map_mul] at h1
          have hmem := Ideal.mul_mem_left (Ideal.span {algebraMap A R f₁})
            (((hh₂u.unit⁻¹ : Rˣ) : R) * algebraMap A R d) (Ideal.subset_span rfl)
          rwa [show ((hh₂u.unit⁻¹ : Rˣ) : R) * algebraMap A R d * algebraMap A R f₁ =
              algebraMap A R g by
            calc _ = ((hh₂u.unit⁻¹ : Rˣ) : R) * (algebraMap A R f₁ * algebraMap A R d) := by ring
              _ = ((hh₂u.unit⁻¹ : Rˣ) : R) * (algebraMap A R h₂ * algebraMap A R g) := by rw [← h1]
              _ = algebraMap A R g := by rw [← mul_assoc, hh₂u.val_inv_mul, one_mul]] at hmem
        have hIZ_w : I_Z.stalkIdeal w =
            Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R) := by
          rw [I_Z.stalkIdeal_eq_map_germ U₀a w hwU₀,
            Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal η U₀a hηU₀]
          refine le_antisymm ?_ (by
            rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> exact Ideal.mem_map_of_mem _ ‹_›)
          rw [Ideal.map_le_iff_le_comap]; intro g hg
          change algebraMap A R g ∈ Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R)
          have h1 : algebraMap A R (h₁ * g) ∈
              Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R) := by
            have hm := Ideal.mem_map_of_mem (algebraMap A R) (hh₁_mul g hg)
            rwa [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at hm
          rw [map_mul] at h1
          have := Ideal.mul_mem_left _ ((hh₁u.unit⁻¹ : Rˣ) : R) h1
          rwa [← mul_assoc, hh₁u.val_inv_mul, one_mul] at this
        obtain ⟨cw, hcw⟩ : w ∈ Set.range j := by
          rwa [Scheme.IdealSheafData.range_subschemeι,
            Scheme.IdealSheafData.coe_support_vanishingIdeal]
        have hcw_mem : cw ∈ U_C := by by_contra hnot; exact hU₀_sub hwU₀ ⟨cw, hnot, hcw⟩
        have _ : IsRegularLocalRing (C.presheaf.stalk cw) :=
          Scheme.mem_regularLocus.mp (hUC_reg hcw_mem)
        let eC : (R ⧸ Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R)) ≃+*
            C.presheaf.stalk cw := by
          have h1 := stalkQuotEquiv j cw
          rw [hcw, Scheme.IdealSheafData.ker_subschemeι I_Z, hIZ_w] at h1; exact h1
        have hquot_reg : IsRegularLocalRing
            (R ⧸ Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R)) :=
          .of_ringEquiv eC.symm
        have hdim_quot : ringKrullDim
            (R ⧸ Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R)) + 2 ≤
              ringKrullDim R := by
          have hle1 : ringKrullDim
              (R ⧸ Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R)) ≤ 1 := by
            rw [ringKrullDim_eq_of_ringEquiv eC, ringKrullDim_stalk_eq_coheight]
            exact (TauCeti.coheight_le_topologicalKrullDim cw).trans
              (topologicalKrullDim_vanishingIdeal_closure_le (d := 3) (k := 2) H.dimW hη.ge)
          rw [hdimR]
          exact (add_le_add hle1 le_rfl).trans (by decide : (1 : WithBot ℕ∞) + 2 ≤ 3)
        have hIZ_ne_top : Ideal.span ({algebraMap A R u, algebraMap A R z} : Set R) ≠ ⊤ :=
          hIZ_w ▸ (mem_support_iff_stalkIdeal_ne_top I_Z w).mp
            (by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hw_cl)
        have hc_eq_R : algebraMap A R h₃ * algebraMap A R f₁ =
            ∑ i : Fin (r + 1), algebraMap A R (c i) *
              (algebraMap A R u ^ i.1 * algebraMap A R z ^ (r - i.1)) := by
          simpa [map_sum, map_mul, map_pow] using congrArg (algebraMap A R) hc_eq
        have hf₁_ne0_w : algebraMap A R f₁ ≠ 0 := stalk_gen_ne_zero H w hker_w
        have hr_lt_w : r + 1 ≤ ordMax (algebraMap A R f₁) := by
          rw [← multAt_eq_ordMax H w hker_w]; exact Nat.succ_le_of_lt (lt_of_lt_of_le hlt hwE)
        exact notMem_maximalIdeal_pow_succ_of_regular_pair hIZ_ne_top hquot_reg
          hdim_quot hc_eq_R hcj₀u
          (Ideal.pow_le_pow_right hr_lt_w (mem_maximalIdeal_pow_ordMax hf₁_ne0_w))

end NoetherianClosedness

/-! ### Section 3 & 4: Coheight Bound, Closedness of `equimultipleLocus`, and Max Multiplicity -/

section EquimultipleClosed

private theorem notMem_range_of_coheight_eq_zero {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {w : W} (h0 : Order.coheight w = 0) :
    w ∉ Set.range ι := by
  have _ := H.isNoetherianW; have _ := H.isRegularW; have _ := H.isClosedImmersion
  rintro ⟨x, hx⟩
  obtain ⟨f, hf_span⟩ := H.locallyPrincipal w
  have hf0 : f ≠ 0 := stalk_gen_ne_zero H w hf_span
  have hdim0 : ringKrullDim (W.presheaf.stalk w) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, h0]; rfl
  have hsf0 : (maximalIdeal (W.presheaf.stalk w)).spanFinrank = 0 := by
    exact_mod_cast (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal
      (R := W.presheaf.stalk w)).trans hdim0
  have hbot : maximalIdeal (W.presheaf.stalk w) = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot
      (maximalIdeal (W.presheaf.stalk w)).fg_of_isNoetherianRing).mp hsf0
  have hfu : IsUnit f := IsLocalRing.notMem_maximalIdeal.mp (by rwa [hbot, Ideal.mem_bot])
  have hw_supp : w ∈ (ι.ker.support : Set W) := by
    rw [Scheme.Hom.support_ker, ι.isClosedEmbedding.isClosed_range.closure_eq]; exact ⟨x, hx⟩
  exact (mem_support_iff_stalkIdeal_ne_top ι.ker w).mp hw_supp
    (hf_span ▸ Ideal.span_singleton_eq_top.mpr hfu)

/-- **Coheight lower bound**: for `2 ≤ m`, every point `w ∈ equimultipleLocus H m` has
`2 ≤ Order.coheight w`. -/
theorem coheight_ge_two_of_mem_equimultipleLocus {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 2 ≤ m) {w : W}
    (hw : w ∈ equimultipleLocus H m) :
    2 ≤ Order.coheight w := by
  have _ := H.isNoetherianW; have _ := H.isRegularW; have _ := H.isIntegralX
  have _ := H.isClosedImmersion
  obtain ⟨x, rfl⟩ : w ∈ Set.range ι := equimultipleLocus_subset_range H (by omega) hw
  obtain ⟨f, hf_span⟩ := H.locallyPrincipal (ι x)
  have hf0 : f ≠ 0 := stalk_gen_ne_zero H (ι x) hf_span
  have hord : m ≤ ordMax f := (multAt_eq_ordMax H (ι x) hf_span) ▸ hw
  have hprime : (Ideal.span {f}).IsPrime := by
    let e : (W.presheaf.stalk (ι x) ⧸ Ideal.span {f}) ≃+* X.presheaf.stalk x :=
      (Ideal.quotEquivOfEq hf_span.symm).trans (stalkQuotEquiv ι x)
    have _ : IsDomain (W.presheaf.stalk (ι x) ⧸ Ideal.span {f}) :=
      e.toMulEquiv.isDomain (X.presheaf.stalk x)
    exact (Ideal.Quotient.isDomain_iff_prime (Ideal.span {f})).mp inferInstance
  have hfm : f ∈ maximalIdeal (W.presheaf.stalk (ι x)) :=
    IsLocalRing.le_maximalIdeal hprime.ne_top (Ideal.subset_span rfl)
  by_contra hlt; push Not at hlt
  have hco1 : Order.coheight (ι x) ≤ 1 := by
    cases hc : Order.coheight (ι x) with
    | top => rw [hc] at hlt; exact absurd hlt (by decide)
    | coe n =>
      rw [hc] at hlt; have hn : n < 2 := by exact_mod_cast hlt
      exact_mod_cast (show n ≤ 1 by omega)
  have hdim_le : ringKrullDim (W.presheaf.stalk (ι x)) ≤ (1 : ℕ) := by
    rw [ringKrullDim_stalk_eq_coheight]; exact WithBot.coe_le_coe.mpr hco1
  by_cases hbot : maximalIdeal (W.presheaf.stalk (ι x)) = ⊥
  · rw [hbot, Ideal.mem_bot] at hfm; exact hf0 hfm
  · have _ : Ring.KrullDimLE 1 (W.presheaf.stalk (ι x)) := Ring.krullDimLE_iff.mpr hdim_le
    have hf_max : Ideal.span {f} = maximalIdeal (W.presheaf.stalk (ι x)) := by
      rcases Ring.krullDimLE_one_iff.mp inferInstance (Ideal.span {f}) hprime with hmin | hmax
      · exact absurd (Ideal.mem_bot.mp (hmin.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le
          (Ideal.subset_span rfl))) hf0
      · exact IsLocalRing.eq_maximalIdeal hmax
    have hf2 : f ∈ maximalIdeal (W.presheaf.stalk (ι x)) ^ 2 :=
      Ideal.pow_le_pow_right (by omega : 2 ≤ ordMax f) (mem_maximalIdeal_pow_ordMax hf0)
    have hle_sq : maximalIdeal (W.presheaf.stalk (ι x)) ≤
        ⊥ ⊔ maximalIdeal (W.presheaf.stalk (ι x)) • maximalIdeal (W.presheaf.stalk (ι x)) := by
      conv_lhs => rw [← hf_max]
      rw [Ideal.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (show f ∈
        maximalIdeal (W.presheaf.stalk (ι x)) • maximalIdeal (W.presheaf.stalk (ι x)) by
        rwa [smul_eq_mul, ← sq])
    exact hbot (le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
      (maximalIdeal (W.presheaf.stalk (ι x))).fg_of_isNoetherianRing
      (maximalIdeal_le_ringJacobson _) hle_sq) bot_le)

private theorem isN1_of_ringEquiv {R S : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [TauCeti.Ring.IsN1 R] (e : R ≃+* S) : TauCeti.Ring.IsN1 S := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have _ : IsLocalization (⊥ : Submonoid R) S :=
    ⟨fun ⟨x, hx⟩ ↦ by change IsUnit (e x); rw [Submonoid.mem_bot.mp hx, map_one]; exact isUnit_one,
     fun y ↦ ⟨(e.symm y, 1), by
       change y * e 1 = e (e.symm y); rw [map_one, mul_one, e.apply_symm_apply]⟩,
     fun {x₁ x₂} h ↦ ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact e.injective h⟩⟩
  exact TauCeti.Ring.isN1_of_isLocalization (⊥ : Submonoid R) S

private theorem multAt_le_one_of_mem_regularLocus {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {x : X} (hx : x ∈ X.regularLocus) :
    multAt H (ι x) ≤ 1 := by
  have _ := H.isNoetherianW; have _ := H.isRegularW; have _ := H.isClosedImmersion
  obtain ⟨f, hf_span⟩ := H.locallyPrincipal (ι x)
  have hf0 : f ≠ 0 := stalk_gen_ne_zero H (ι x) hf_span
  rw [multAt_eq_ordMax H (ι x) hf_span]
  have _ : IsRegularLocalRing (X.presheaf.stalk x) := Scheme.mem_regularLocus.mp hx
  have _ : IsRegularLocalRing (W.presheaf.stalk (ι x) ⧸ Ideal.span {f}) :=
    .of_ringEquiv ((stalkQuotEquiv ι x).symm.trans (Ideal.quotEquivOfEq hf_span))
  by_cases hfm : f ∈ maximalIdeal (W.presheaf.stalk (ι x))
  · have hnot2 : f ∉ maximalIdeal (W.presheaf.stalk (ι x)) ^ 2 :=
      (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hfm hf0).mp inferInstance
    by_contra hgt; push Not at hgt
    exact hnot2 (Ideal.pow_le_pow_right hgt (mem_maximalIdeal_pow_ordMax hf0))
  · by_contra hgt; push Not at hgt
    exact hfm (Ideal.pow_le_pow_right (by omega : 1 ≤ ordMax f)
      (mem_maximalIdeal_pow_ordMax hf0) |> fun h ↦ by simpa only [pow_one] using h)

/-- **Closedness of `equimultipleLocus H m`** (parameterized by the height-2 Zariski–Nagata
inequality `hzn` matching `SpaceCurveOrder.mem_maximalIdeal_pow_of_mem_heightTwo_pow`). -/
theorem isClosed_equimultipleLocus {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι)
    (hregX : HasNonemptyOpenRegular X)
    (hregC : ∀ (η : W), Order.coheight η = 2 →
      HasNonemptyOpenRegular
        (Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme)
    (hn1 : ∀ (η : W), Order.coheight η = 2 →
      ∀ c : (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme,
        TauCeti.Ring.IsN1
          ((Scheme.IdealSheafData.vanishingIdeal
            ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme.presheaf.stalk c))
    (hzn : ∀ {S : Type u} [CommRing S] [IsRegularLocalRing S]
      (_ : ringKrullDim S = 3) (p : Ideal S) [p.IsPrime]
      (_ : ringKrullDim (S ⧸ p) = 1) [TauCeti.Ring.IsN1 (S ⧸ p)]
      {f : S} {m : ℕ},
      algebraMap S (Localization.AtPrime p) f ∈
        (p.map (algebraMap S (Localization.AtPrime p))) ^ m →
      f ∈ maximalIdeal S ^ m)
    (m : ℕ) :
    IsClosed (equimultipleLocus H m) := by
  have _ := H.isNoetherianW; have _ := H.isRegularW; have _ := H.isIntegralX
  have _ := H.isClosedImmersion
  rcases m with _ | m
  · exact (show equimultipleLocus H 0 = Set.univ by ext w; simp [mem_equimultipleLocus_iff]) ▸
      isClosed_univ
  rcases m with _ | m
  · exact (show equimultipleLocus H 1 = Set.range ι by
      ext w; rw [mem_equimultipleLocus_iff, one_le_multAt_iff]) ▸ ι.isClosedEmbedding.isClosed_range
  let M : ℕ := m + 2; have hM2 : 2 ≤ M := by omega
  refine isClosed_of_specializes_of_exists_open_disjoint (equimultipleLocus H M) ?_ ?_
  · intro w₁ w₂ hw₁ hsp
    by_cases heq : w₁ = w₂
    · exact heq ▸ hw₁
    have hco1_ge : 2 ≤ Order.coheight w₁ := coheight_ge_two_of_mem_equimultipleLocus H hM2 hw₁
    have hlt : Order.coheight w₁ < Order.coheight w₂ :=
      coheight_lt_of_specializes_ne_of_dim_le H.dimW hsp heq
    have hco2_le : Order.coheight w₂ ≤ 3 := coheight_le_of_topologicalKrullDim_le H.dimW w₂
    have hco1 : Order.coheight w₁ = 2 := by
      cases hc : Order.coheight w₁ with
      | top => rw [hc] at hlt; exact absurd (hlt.le.trans hco2_le) (by decide)
      | coe n =>
        rw [hc] at hco1_ge hlt
        have hn1 : 2 ≤ n := by exact_mod_cast hco1_ge
        have hn2 : n < 3 := by exact_mod_cast hlt.trans_le hco2_le
        have : n = 2 := by omega
        subst this; rfl
    have hco2 : Order.coheight w₂ = 3 := coheight_eq_succ_of_specializes_ne H.dimW hco1 hsp heq
    let S := W.presheaf.stalk w₂
    have hdimS : ringKrullDim S = 3 := by rw [ringKrullDim_stalk_eq_coheight, hco2]; rfl
    let _ : Algebra S (W.presheaf.stalk w₁) := (W.presheaf.stalkSpecializes hsp).hom.toAlgebra
    let p : Ideal S :=
      (maximalIdeal (W.presheaf.stalk w₁)).comap (W.presheaf.stalkSpecializes hsp).hom
    have _ : p.IsPrime := (maximalIdeal.isMaximal _).isPrime.comap _
    have _ : IsLocalization.AtPrime (W.presheaf.stalk w₁) p :=
      TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hsp
    let Z₁ : Closeds W := ⟨closure ({w₁} : Set W), isClosed_closure⟩
    let I₁ := Scheme.IdealSheafData.vanishingIdeal Z₁
    let C₁ := I₁.subscheme; let j₁ := I₁.subschemeι
    obtain ⟨c₂, hc₂⟩ : w₂ ∈ Set.range j₁ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact specializes_iff_mem_closure.mp hsp
    have hp_eq_I₁ : I₁.stalkIdeal w₂ = p := by
      obtain ⟨U, hU, hw₂U, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w₂)
      rw [I₁.stalkIdeal_eq_map_germ ⟨U, hU⟩ w₂ hw₂U]
      exact Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
        (U := ⟨U, hU⟩) hw₂U hsp
    let eC : (S ⧸ p) ≃+* C₁.presheaf.stalk c₂ := by
      have h1 := stalkQuotEquiv j₁ c₂
      rw [hc₂, Scheme.IdealSheafData.ker_subschemeι I₁, hp_eq_I₁] at h1; exact h1
    have _ : IsDomain (S ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr inferInstance
    have _ : IsDomain (C₁.presheaf.stalk c₂) := eC.symm.toMulEquiv.isDomain (S ⧸ p)
    have _ : TauCeti.Ring.IsN1 (C₁.presheaf.stalk c₂) := hn1 w₁ hco1 c₂
    have _ : TauCeti.Ring.IsN1 (S ⧸ p) := isN1_of_ringEquiv eC.symm
    have hp_dim : ringKrullDim (S ⧸ p) = 1 := by
      rw [ringKrullDim_eq_of_ringEquiv eC, ringKrullDim_stalk_eq_coheight]
      have hle1 : Order.coheight c₂ ≤ 1 := WithBot.coe_le_coe.mp
        ((TauCeti.coheight_le_topologicalKrullDim c₂).trans
          (topologicalKrullDim_vanishingIdeal_closure_le (d := 3) (k := 2) H.dimW hco1.ge))
      have hne_gen : c₂ ≠ genericPoint C₁ := fun h ↦ heq (by
        rw [← hc₂, h,
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton])
      have hge1 : 1 ≤ Order.coheight c₂ := by
        rw [Order.one_le_iff_pos, Order.coheight_pos]; intro hmax
        exact hne_gen ((genericPoint_specializes c₂).antisymm (Scheme.le_iff_specializes.mp
          (hmax (Scheme.le_iff_specializes.mpr (genericPoint_specializes c₂))))).eq.symm
      rw [le_antisymm hle1 hge1]; rfl
    obtain ⟨f, hf_span⟩ := H.locallyPrincipal w₂
    have hf0 : f ≠ 0 := stalk_gen_ne_zero H w₂ hf_span
    have hf_span₁ : ι.ker.stalkIdeal w₁ =
        Ideal.span {(W.presheaf.stalkSpecializes hsp).hom f} := by
      obtain ⟨U, hU, hw₂U, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w₂)
      have hw₁U : w₁ ∈ U := hsp.mem_open U.isOpen hw₂U
      rw [ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ w₁ hw₁U]
      have hcomp : (W.presheaf.germ U w₁ hw₁U).hom =
          (W.presheaf.stalkSpecializes hsp).hom.comp (W.presheaf.germ U w₂ hw₂U).hom :=
        RingHom.ext fun t ↦
          (ConcreteCategory.congr_hom (W.presheaf.germ_stalkSpecializes hw₂U hsp) t).symm
      rw [hcomp, ← Ideal.map_map, ← ι.ker.stalkIdeal_eq_map_germ ⟨U, hU⟩ w₂ hw₂U, hf_span,
        Ideal.map_span, Set.image_singleton]
    have hf₁_ne0 : (W.presheaf.stalkSpecializes hsp).hom f ≠ 0 := stalk_gen_ne_zero H w₁ hf_span₁
    have hf_loc₁ : (W.presheaf.stalkSpecializes hsp).hom f ∈
        maximalIdeal (W.presheaf.stalk w₁) ^ M :=
      Ideal.pow_le_pow_right ((multAt_eq_ordMax H w₁ hf_span₁) ▸ hw₁)
        (mem_maximalIdeal_pow_ordMax hf₁_ne0)
    let eLocAlg := IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk w₁)
      (Localization.AtPrime p)
    have hf_loc_p : algebraMap S (Localization.AtPrime p) f ∈
        (p.map (algebraMap S (Localization.AtPrime p))) ^ M := by
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
        ← IsLocalRing.map_ringEquiv_maximalIdeal eLocAlg.toRingEquiv, ← Ideal.map_pow,
        ← eLocAlg.commutes f]
      exact Ideal.mem_map_of_mem eLocAlg.toRingEquiv.toRingHom hf_loc₁
    rw [mem_equimultipleLocus_iff, multAt_eq_ordMax H w₂ hf_span]
    exact (le_ordMax_iff hf0 M).mpr (hzn hdimS p hp_dim hf_loc_p)
  · intro Z hirr hno_gen
    let η : W := hirr.genericPoint
    have hη_gen : IsGenericPoint η (Z : Set W) :=
      hirr.isGenericPoint_genericPoint_closure.trans Z.isClosed.closure_eq
    have hηZ : η ∈ (Z : Set W) := hη_gen.mem
    have hZ_eq : (Z : Set W) = closure ({η} : Set W) := hη_gen.def.symm
    have hη_not : η ∉ equimultipleLocus H M := hno_gen η hηZ hη_gen
    have hlt_η : multAt H η < M := by rw [mem_equimultipleLocus_iff] at hη_not; omega
    have hco_le : Order.coheight η ≤ 3 := coheight_le_of_topologicalKrullDim_le H.dimW η
    rcases (show Order.coheight η = 0 ∨ Order.coheight η = 1 ∨
        Order.coheight η = 2 ∨ Order.coheight η = 3 by
      cases hc : Order.coheight η with
      | top => rw [hc] at hco_le; exact absurd hco_le (by decide)
      | coe n =>
        rw [hc] at hco_le; have hn : n ≤ 3 := by exact_mod_cast hco_le
        rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;> simp)
      with h0 | h1 | h2 | h3
    · exact ⟨(Set.range ι)ᶜ, ι.isClosedEmbedding.isClosed_range.isOpen_compl,
        ⟨η, hηZ, notMem_range_of_coheight_eq_zero H h0⟩, Set.disjoint_left.mpr fun w ⟨_, hw⟩
        hwE ↦ hw (equimultipleLocus_subset_range H (by omega) hwE)⟩
    · by_cases hη_range : η ∈ Set.range ι
      · obtain ⟨xη, hxη⟩ := hη_range
        have hZ_sub : (Z : Set W) ⊆ Set.range ι := hZ_eq ▸
          ι.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr ⟨xη, hxη⟩)
        obtain ⟨U_X, hUX_ne, hUX_reg⟩ := hregX
        let U : Set W := (ι '' (U_X : Set X)ᶜ)ᶜ
        have hη_eq_gen : η = ι (genericPoint X) := by
          have hsp : ι (genericPoint X) ⤳ η := hxη ▸ (genericPoint_specializes xη).map ι.continuous
          by_contra hne
          have hlt0 := coheight_lt_of_specializes_ne_of_dim_le H.dimW hsp (Ne.symm hne)
          rw [h1] at hlt0
          exact notMem_range_of_coheight_eq_zero H (Order.lt_one_iff.mp hlt0) ⟨genericPoint X, rfl⟩
        have hηU : η ∈ U := fun ⟨y, hy_not, hyη⟩ ↦ hy_not
          ((ι.isClosedEmbedding.injective (hyη.trans hη_eq_gen)) ▸ hUX_ne.elim fun x hx ↦
            (genericPoint_specializes x).mem_open U_X.isOpen hx)
        refine ⟨U, (ι.isClosedEmbedding.isClosedMap _ U_X.isOpen.isClosed_compl).isOpen_compl,
          ⟨η, hηZ, hηU⟩, Set.disjoint_left.mpr fun w ⟨hwZ, hwU⟩ hwE ↦ ?_⟩
        obtain ⟨x, rfl⟩ := hZ_sub hwZ
        have hxU : x ∈ U_X := by by_contra hnot; exact hwU ⟨x, hnot, rfl⟩
        have hle1 : multAt H (ι x) ≤ 1 := multAt_le_one_of_mem_regularLocus H (hUX_reg hxU)
        rw [mem_equimultipleLocus_iff] at hwE; omega
      · exact ⟨(Set.range ι)ᶜ, ι.isClosedEmbedding.isClosed_range.isOpen_compl, ⟨η, hηZ, hη_range⟩,
          Set.disjoint_left.mpr fun w ⟨_, hw⟩ hwE ↦
            hw (equimultipleLocus_subset_range H (by omega) hwE)⟩
    · rw [hZ_eq]; exact exists_open_disjoint_equimultipleLocus_of_curve H h2 (hregC η h2) hlt_η
    · refine ⟨Set.univ, isOpen_univ, ⟨η, hηZ, trivial⟩,
        Set.disjoint_left.mpr fun w ⟨hwZ, _⟩ hwE ↦ ?_⟩
      have hwη : w = η := by
        by_contra hne
        have hlt4 := coheight_lt_of_specializes_ne_of_dim_le H.dimW
          (specializes_iff_mem_closure.mpr (hZ_eq ▸ hwZ)) (Ne.symm hne)
        rw [h3] at hlt4; exact not_le.mpr hlt4 (coheight_le_of_topologicalKrullDim_le H.dimW w)
      exact hη_not (hwη ▸ hwE)

/-- Specialization of `isClosed_equimultipleLocus` when `W` is a J-2 scheme and 1D curves in `W`
have N-1 stalks. -/
theorem isClosed_equimultipleLocus_of_isJ2Scheme {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) [IsJ2Scheme W]
    (hn1 : ∀ (η : W), Order.coheight η = 2 →
      ∀ c : (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme,
        TauCeti.Ring.IsN1
          ((Scheme.IdealSheafData.vanishingIdeal
            ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme.presheaf.stalk c))
    (hzn : ∀ {S : Type u} [CommRing S] [IsRegularLocalRing S]
      (_ : ringKrullDim S = 3) (p : Ideal S) [p.IsPrime]
      (_ : ringKrullDim (S ⧸ p) = 1) [TauCeti.Ring.IsN1 (S ⧸ p)]
      {f : S} {m : ℕ},
      algebraMap S (Localization.AtPrime p) f ∈
        (p.map (algebraMap S (Localization.AtPrime p))) ^ m →
      f ∈ maximalIdeal S ^ m)
    (m : ℕ) :
    IsClosed (equimultipleLocus H m) := by
  have _ := H.isIntegralX; have _ := H.isClosedImmersion
  have _ : IsJ2Scheme X := IsJ2Scheme.of_locallyOfFiniteType ι
  refine isClosed_equimultipleLocus H (HasNonemptyOpenRegular.of_isJ2Scheme X) ?_ hn1 hzn m
  intro η _
  have _ : IsJ2Scheme (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme :=
    IsJ2Scheme.of_locallyOfFiniteType
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩).subschemeι
  exact HasNonemptyOpenRegular.of_isJ2Scheme _

private theorem isNoetherian_subscheme_of_isNoetherian {W : Scheme.{u}} [IsNoetherian W]
    (I : W.IdealSheafData) : IsNoetherian I.subscheme := by
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : CompactSpace I.subscheme := ⟨I.subschemeι.isClosedEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]; exact I.subschemeι.isClosedEmbedding.isClosed_range.isCompact)⟩
  exact ⟨⟩

/-- **Under standard Lean axioms, specialization over a complete Noetherian local base** (no J-2
assumption on `W`!):
if `π : W ⟶ Spec (.of S)` is proper over a complete Noetherian local ring `S` and
`HasNonemptyOpenRegular X`, then `equimultipleLocus H m` is Zariski-closed for every `m : ℕ`. -/
theorem isClosed_equimultipleLocus_of_isProper_specComplete {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι)
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (π : W ⟶ Spec (.of S)) [IsProper π]
    (hregX : HasNonemptyOpenRegular X)
    (hzn : ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R]
      (_ : ringKrullDim R = 3) (p : Ideal R) [p.IsPrime]
      (_ : ringKrullDim (R ⧸ p) = 1) [TauCeti.Ring.IsN1 (R ⧸ p)]
      {f : R} {m : ℕ},
      algebraMap R (Localization.AtPrime p) f ∈
        (p.map (algebraMap R (Localization.AtPrime p))) ^ m →
      f ∈ maximalIdeal R ^ m)
    (m : ℕ) :
    IsClosed (equimultipleLocus H m) := by
  have _ := H.isNoetherianW
  refine isClosed_equimultipleLocus H hregX ?_ ?_ hzn m
  · intro η hη
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsNoetherian I.subscheme := isNoetherian_subscheme_of_isNoetherian I
    exact hasNonemptyOpenRegular_of_isProper_specLocal
      (topologicalKrullDim_vanishingIdeal_closure_le (d := 3) (k := 2) H.dimW hη.ge)
      (I.subschemeι ≫ π)
  · intro η hη c
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
    have _ : IsNoetherian I.subscheme := isNoetherian_subscheme_of_isNoetherian I
    exact isN1_stalk_of_isProper_specComplete
      (topologicalKrullDim_vanishingIdeal_closure_le (d := 3) (k := 2) H.dimW hη.ge)
      (I.subschemeι ≫ π) c

/-- **Global multiplicity bound**: whenever every `equimultipleLocus H m` is closed, `multAt H` is
uniformly bounded across `W`. -/
theorem exists_max_multAt {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι)
    (hclosed : ∀ m : ℕ, IsClosed (equimultipleLocus H m)) :
    ∃ M : ℕ, ∀ w : W, multAt H w ≤ M := by
  have _ := H.isNoetherianW
  obtain ⟨M, hM⟩ := WellFoundedGT.monotone_chain_condition
    ({ toFun := fun m ↦ OrderDual.toDual ⟨equimultipleLocus H m, hclosed m⟩
       monotone' := fun _ _ hm _ hw ↦ hm.trans hw } : ℕ →o (Closeds W)ᵒᵈ)
  refine ⟨M, fun w ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have heq : equimultipleLocus H (multAt H w + 1) = equimultipleLocus H M :=
    (congrArg (fun z : (Closeds W)ᵒᵈ ↦ ((OrderDual.ofDual z : Closeds W) : Set W))
      (hM (multAt H w + 1) (by omega))).symm
  have hw_succ : w ∈ equimultipleLocus H (multAt H w + 1) := heq ▸ Nat.le_of_lt hgt
  rw [mem_equimultipleLocus_iff] at hw_succ; omega

end EquimultipleClosed

/-! ### Section 4: Infinite Closed-Point Chains in Noetherian Proper Towers -/

section ClosedPointChains

/-- Every nonempty closed subset of a Noetherian `T₀` topological space contains a closed point. -/
theorem exists_closedPoint_of_isClosed_nonempty {W : Type*} [TopologicalSpace W]
    [NoetherianSpace W] [T0Space W] {Z : Set W} (hZ_closed : IsClosed Z) (hZ_ne : Z.Nonempty) :
    ∃ w ∈ Z, IsClosed ({w} : Set W) := by
  let S : Set (Closeds W) := {K | (K : Set W) ⊆ Z ∧ (K : Set W).Nonempty}
  have hSne : S.Nonempty := ⟨⟨Z, hZ_closed⟩, subset_rfl, hZ_ne⟩
  let K₀ : Closeds W := wellFounded_lt.min S hSne
  have hK₀_mem : K₀ ∈ S := wellFounded_lt.min_mem S hSne
  obtain ⟨w, hwK₀⟩ := hK₀_mem.2
  have hcl_eq : ∀ y ∈ (K₀ : Set W), closure ({y} : Set W) = (K₀ : Set W) := fun y hy ↦ by
    have hsub : closure ({y} : Set W) ⊆ (K₀ : Set W) :=
      K₀.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
    refine le_antisymm hsub ?_
    by_contra hnot
    exact wellFounded_lt.not_lt_min S
      (x := ⟨closure ({y} : Set W), isClosed_closure⟩)
      ⟨hsub.trans hK₀_mem.1, y, subset_closure rfl⟩
      (lt_of_le_of_ne hsub fun heq ↦ hnot (congrArg SetLike.coe heq).ge)
  refine ⟨w, hK₀_mem.1 hwK₀, ?_⟩
  have hsing : closure ({w} : Set W) = {w} := subset_antisymm (fun y hy ↦
    ((specializes_iff_mem_closure.mpr (by rw [hcl_eq y (hcl_eq w hwK₀ ▸ hy)]; exact hwK₀)).antisymm
      (specializes_iff_mem_closure.mpr hy)).eq) subset_closure
  rw [← hsing]; exact isClosed_closure

private def towerComp {W : ℕ → Type u} (π : ∀ n, W (n + 1) → W n) (n : ℕ) :
    ∀ (m : ℕ), n ≤ m → W m → W n
  | 0, h => fun x ↦ (Nat.le_zero.mp h) ▸ x
  | m + 1, h => if heq : n = m + 1 then fun x ↦ heq ▸ x
      else fun x ↦ towerComp π n m (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) (π m x)

private theorem towerComp_self {W : ℕ → Type u} (π : ∀ n, W (n + 1) → W n) (n : ℕ) (x : W n) :
    towerComp π n n le_rfl x = x := by cases n <;> simp [towerComp]

private theorem towerComp_succ {W : ℕ → Type u} (π : ∀ n, W (n + 1) → W n) {n m : ℕ}
    (h : n ≤ m) (x : W (m + 1)) :
    towerComp π n (m + 1) (Nat.le_succ_of_le h) x = towerComp π n m h (π m x) := by
  simp [towerComp, show n ≠ m + 1 by omega]

private theorem towerComp_isClosedMap {W : ℕ → Type u} [∀ n, TopologicalSpace (W n)]
    {π : ∀ n, W (n + 1) → W n} (hπ_closed : ∀ n, IsClosedMap (π n))
    (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m), IsClosedMap (towerComp π n m h)
  | 0, h => by
    obtain rfl : n = 0 := Nat.le_zero.mp h
    simpa [show towerComp π 0 0 h = id from funext fun _ ↦ by simp [towerComp]] using IsClosedMap.id
  | m + 1, h => by
    by_cases heq : n = m + 1
    · subst heq
      simpa [show towerComp π (m + 1) (m + 1) h = id from funext fun _ ↦ by simp [towerComp]]
        using IsClosedMap.id
    · have hle : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h heq)
      rw [show towerComp π n (m + 1) h = towerComp π n m hle ∘ π m from
        funext fun x ↦ towerComp_succ π hle x]
      exact (towerComp_isClosedMap hπ_closed n m hle).comp (hπ_closed m)

private theorem towerComp_step {W : ℕ → Type u} (π : ∀ n, W (n + 1) → W n) (n : ℕ) :
    ∀ (m : ℕ) (h : n + 1 ≤ m) (x : W m),
      π n (towerComp π (n + 1) m h x) = towerComp π n m (Nat.le_of_succ_le h) x
  | 0, h, _ => absurd h (by omega)
  | m + 1, h, x => by
    by_cases heq : n + 1 = m + 1
    · obtain rfl : n = m := by omega
      rw [towerComp_self, towerComp_succ π le_rfl, towerComp_self]
    · have hle : n + 1 ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h heq)
      rw [towerComp_succ π hle, towerComp_succ π (Nat.le_of_succ_le hle)]
      exact towerComp_step π n m hle (π m x)

/-- **Noetherian proper-tower infinite closed-point chain extractor**: given a tower of
Noetherian `T₀` spaces `W n` with continuous closed transition maps `π n : W (n + 1) → W n` and
nonempty closed subsets `E n ⊆ W n` satisfying `π n '' E (n + 1) ⊆ E n`, there exists a sequence
of closed points `x n ∈ E n` with `π n (x (n + 1)) = x n` for all `n : ℕ`. -/
theorem exists_infinite_closedPoint_chain {W : ℕ → Type u} [∀ n, TopologicalSpace (W n)]
    [∀ n, NoetherianSpace (W n)] [∀ n, T0Space (W n)]
    (π : ∀ n, W (n + 1) → W n) (hπ_cont : ∀ n, Continuous (π n))
    (hπ_closed : ∀ n, IsClosedMap (π n))
    (E : ∀ n, Set (W n)) (hE_closed : ∀ n, IsClosed (E n))
    (hE_ne : ∀ n, (E n).Nonempty) (hE_map : ∀ n, π n '' E (n + 1) ⊆ E n) :
    ∃ x : ∀ n, W n,
      (∀ n, x n ∈ E n) ∧ (∀ n, IsClosed ({x n} : Set (W n))) ∧ ∀ n, π n (x (n + 1)) = x n := by
  let K : ∀ n, ℕ → Set (W n) := fun n k ↦ towerComp π n (n + k) (Nat.le_add_right n k) '' E (n + k)
  have hK_closed : ∀ n k, IsClosed (K n k) := fun n k ↦
    towerComp_isClosedMap hπ_closed n (n + k) (Nat.le_add_right n k) _ (hE_closed (n + k))
  have hK_anti : ∀ n, Antitone (K n) := fun n ↦
    antitone_nat_of_succ_le fun k _ ⟨y, hy, hyEq⟩ ↦
      ⟨π (n + k) y, hE_map (n + k) ⟨y, hy, rfl⟩,
        hyEq ▸ (towerComp_succ π (Nat.le_add_right n k) y).symm⟩
  have hstab : ∀ n, ∃ N : ℕ, ∀ k, N ≤ k → K n k = K n N := fun n ↦ by
    obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
      ({ toFun := fun k ↦ OrderDual.toDual ⟨K n k, hK_closed n k⟩
         monotone' := fun _ _ hk ↦ hK_anti n hk } : ℕ →o (Closeds (W n))ᵒᵈ)
    exact ⟨N, fun k hk ↦
      (congrArg (fun z : (Closeds (W n))ᵒᵈ ↦ ((OrderDual.ofDual z : Closeds (W n)) : Set (W n)))
        (hN k hk)).symm⟩
  choose N hN using hstab
  let F : ∀ n, Set (W n) := fun n ↦ K n (N n)
  have hF_sub : ∀ n, F n ⊆ E n := fun n ↦
    (hK_anti n (Nat.zero_le (N n))).trans fun _ ⟨y, hy, hyEq⟩ ↦
      hyEq ▸ (by change towerComp π n n le_rfl y ∈ E n; rwa [towerComp_self])
  have hK_eq_image : ∀ {n m : ℕ} (h : n ≤ m), towerComp π n m h '' E m = K n (m - n) := fun h ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; simp only [K, Nat.add_sub_cancel_left]
  have hF_surj : ∀ n, π n '' F (n + 1) = F n := fun n ↦ by
    let M := max (N n) (N (n + 1)) + n + 1
    have hM1 : n + 1 ≤ M := by omega
    have hM0 : n ≤ M := Nat.le_of_succ_le hM1
    have hEq1 : F (n + 1) = towerComp π (n + 1) M hM1 '' E M := by
      rw [hK_eq_image hM1]; exact (hN (n + 1) (M - (n + 1)) (by omega)).symm
    have hEq0 : F n = towerComp π n M hM0 '' E M := by
      rw [hK_eq_image hM0]; exact (hN n (M - n) (by omega)).symm
    rw [hEq1, hEq0, ← Set.image_comp]; exact Set.image_congr fun z _ ↦ towerComp_step π n M hM1 z
  have hstep : ∀ (n : ℕ) (w : W n), w ∈ F n → IsClosed ({w} : Set (W n)) →
      ∃ w' : W (n + 1), w' ∈ F (n + 1) ∧ IsClosed ({w'} : Set (W (n + 1))) ∧ π n w' = w := by
    intro n w hwF hw_cl
    have hfib_ne : (F (n + 1) ∩ (π n) ⁻¹' {w}).Nonempty := by
      obtain ⟨u, huF, huw⟩ : w ∈ π n '' F (n + 1) := (hF_surj n).symm ▸ hwF
      exact ⟨u, huF, huw⟩
    obtain ⟨w', ⟨hw'F, hw'eq⟩, hw'_cl⟩ := exists_closedPoint_of_isClosed_nonempty
      ((hK_closed (n + 1) (N (n + 1))).inter (hw_cl.preimage (hπ_cont n))) hfib_ne
    exact ⟨w', hw'F, hw'_cl, hw'eq⟩
  let x0_ex := exists_closedPoint_of_isClosed_nonempty (hK_closed 0 (N 0))
    ((hE_ne (0 + N 0)).image _)
  let build : ∀ n : ℕ, {w : W n // w ∈ F n ∧ IsClosed ({w} : Set (W n))} :=
    Nat.rec ⟨x0_ex.choose, x0_ex.choose_spec⟩ fun n prev ↦
      let nxt := hstep n prev.1 prev.2.1 prev.2.2
      ⟨nxt.choose, nxt.choose_spec.1, nxt.choose_spec.2.1⟩
  refine ⟨fun n ↦ (build n).1, fun n ↦ hF_sub n (build n).2.1, fun n ↦ (build n).2.2, fun n ↦ ?_⟩
  change π n (hstep n (build n).1 (build n).2.1 (build n).2.2).choose = (build n).1
  exact (hstep n (build n).1 (build n).2.1 (build n).2.2).choose_spec.2.2

/-- Scheme-level specialization of `exists_infinite_closedPoint_chain` for a tower of Noetherian
schemes with proper transition morphisms. -/
theorem exists_infinite_closedPoint_chain_scheme (W : ℕ → Scheme.{u})
    [∀ n, IsNoetherian (W n)]
    (π : ∀ n, W (n + 1) ⟶ W n) [∀ n, IsProper (π n)]
    (E : ∀ n, Set (W n)) (hE_closed : ∀ n, IsClosed (E n))
    (hE_ne : ∀ n, (E n).Nonempty) (hE_map : ∀ n, π n '' E (n + 1) ⊆ E n) :
    ∃ x : ∀ n, W n,
      (∀ n, x n ∈ E n) ∧ (∀ n, IsClosed ({x n} : Set (W n))) ∧ ∀ n, π n (x (n + 1)) = x n :=
  exists_infinite_closedPoint_chain (W := fun n ↦ (W n : Type u)) (fun n ↦ ⇑(π n))
    (fun n ↦ (π n).continuous) (fun n ↦ (π n).isClosedMap) E hE_closed hE_ne hE_map

end ClosedPointChains

end PaperLib.AlgebraicGeometry
