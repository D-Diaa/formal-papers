module

public import PaperLib.Combinatorics.MatroidHodge.ChowHodge
public import PaperLib.Combinatorics.MatroidHodge.ConormalHodge
public import PaperLib.Combinatorics.MatroidHodge.LorentzianProduct

import PaperLib.Combinatorics.Matroid.UniformTutte
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Chow Kähler Log-Concavity, Homogenized Independence Polynomials, and Mason's Conjecture

Develops two main bodies of results under standard Lean axioms:
1. **Consolidated Chow Kähler and Conormal Hodge Log-Concavity API**: extraction of Poincaré
   Betti symmetry, Betti unimodality, reduced characteristic nonnegativity/log-concavity/positivity,
   and unified Chow–Conormal Hodge inequality summaries (`HasChowKahlerPackage.finrank_symm`,
   `HasChowKahlerPackage.isUnimodalFin_finrank`, `HasChowKahlerPackage.reducedCharCoeff_nonneg`,
   `isLogConcaveFin_reducedCharCoeff_of_hasChowKahlerPackage`,
   `reducedCharCoeff_logConcave_and_pos`, `unsignedWhitneyFirst_hodge_inequalities`,
   `chowAndConormalLogConcavity_summary`).
2. **Brändén–Huh–Anari–Liu–Oveis Gharan–Vinzant Proof of Mason's Strongest Conjecture**: defines
   the homogenized independence polynomial `Matroid.indepHomogPoly` on `Option M.E`, proves
   $\mathrm{M}$-convexity of its support (`Matroid.isMConvex_support_indepHomogPoly`) and
   Lorentzian signature of all $(|E| - 2)$-fold scalar Hessians directly via parallel classes of
   `M ／ S` (`Matroid.hasLorentzianQuadDerivs_indepHomogPoly`), establishes Lorentzianity
   (`Matroid.isLorentzian_indepHomogPoly`, `Matroid.isLorentzian_bivarHomogenize_indepCount`), and
   deduces Mason's strongest ultra-log-concavity of order `|E(M)|`
   (`Matroid.isUltraLogConcaveFin_indepCount_orderGround`,
    `Matroid.indepCount_ultraLogConcave_nat`),
   Mason's middle conjecture (`Matroid.indepCount_middle_ultraLogConcave_nat`,
   `Matroid.isLogConcaveFin_factorial_mul_indepCount`), exponential-normalized log-concavity
   (`Matroid.isLogConcaveFin_indepCount_div_factorial_rank`), and Mason's weak log-concavity
   (`Matroid.isLogConcaveFin_indepCount_of_lorentzian`, `Matroid.indepCount_sq_ge_mul`).
3. **Non-Degenerate and Boundary Witnesses**: explicit checks on `unif 3 4`, Boolean equality on
   `freeOn (Set.univ : Set (Fin 4))`, `unif 2 4` (including failure of order-`M.rank` ULC), and
   `unif 0 1` loopless sharpness.

## Main declarations
- `Matroid.HasChowKahlerPackage.finrank_symm`,
  `Matroid.HasChowKahlerPackage.isUnimodalFin_finrank`,
  `Matroid.HasChowKahlerPackage.reducedCharCoeff_nonneg`,
  `Matroid.isLogConcaveFin_reducedCharCoeff_of_hasChowKahlerPackage`,
  `Matroid.hasNoInternalZerosFin_reducedCharCoeff_of_hasChowKahlerPackage`,
  `Matroid.isUnimodalFin_reducedCharCoeff_of_hasChowKahlerPackage`,
  `Matroid.reducedCharCoeff_logConcave_and_pos`,
  `Matroid.unsignedWhitneyFirst_hodge_inequalities`,
  `Matroid.chowAndConormalLogConcavity_summary`.
- `Matroid.indepHomogPoly`, `Matroid.indepHomogPoly_def`, `Matroid.coeff_indepHomogPoly`,
  `Matroid.mem_support_indepHomogPoly_iff`, `Matroid.indepHomogPoly_isHomogeneous`,
  `Matroid.coeff_indepHomogPoly_nonneg`, `Matroid.eval_one_indepHomogPoly`,
  `Matroid.rename_indepHomogPoly_eq_bivarHomogenize`, `Matroid.isMConvex_support_indepHomogPoly`.
- `Matroid.hasLorentzianQuadDerivs_indepHomogPoly`, `Matroid.isLorentzian_indepHomogPoly`,
  `Matroid.isLorentzian_bivarHomogenize_indepCount`,
  `Matroid.isUltraLogConcaveFin_indepCount_orderGround`,
  `Matroid.indepCount_ultraLogConcave_nat`, `Matroid.indepCount_ultraLogConcave_cleared_nat`,
  `Matroid.indepCount_middle_ultraLogConcave_nat`,
  `Matroid.isLogConcaveFin_factorial_mul_indepCount`,
  `Matroid.isLogConcaveFin_indepCount_div_factorial_rank`,
  `Matroid.isLogConcaveFin_indepCount_of_lorentzian`, `Matroid.indepCount_sq_ge_mul`.
- `Matroid.unif_indepCount`, `Matroid.freeOn_indepCount`,
  `Matroid.unif_three_four_chow_ulc_witness`, `Matroid.freeOn_fin4_mason_equality`,
  `Matroid.unif_two_four_mason_and_rank_witness`,
  `Matroid.not_isUltraLogConcaveFin_rank_unif_two_four`,
  `Matroid.unif_zero_one_not_hasChowKahlerPackage`.
-/

public section

open Set Finset MvPolynomial

namespace Matroid

/-! ### 1. Consolidated Chow Kähler and Conormal Hodge Log-Concavity API -/

section ChowConormalBridge

variable {α : Type*}

/-- **Chow Betti Symmetry from `HasChowKahlerPackage`**: if `M` satisfies
`M.HasChowKahlerPackage d`, then
`finrank ℝ (chowPiece ℝ M k) = finrank ℝ (chowPiece ℝ M (d - k))` for every `k ≤ d`. -/
theorem HasChowKahlerPackage.finrank_symm {M : Matroid α} [M.Finite] {d k : ℕ}
    (h : M.HasChowKahlerPackage d) (hk : k ≤ d) :
    Module.finrank ℝ (chowPiece ℝ M k) = Module.finrank ℝ (chowPiece ℝ M (d - k)) := by
  obtain ⟨_, _, _, hKP, _, _⟩ := h
  exact GradedAlgebra.finrank_eq_finrank_sub_of_satisfiesPoincareDuality
    (chowPiece ℝ M) d hKP.1 k hk

/-- **Chow Betti Unimodality from `HasChowKahlerPackage`**: if `M` satisfies
`M.HasChowKahlerPackage d`, then `k ↦ finrank ℝ (chowPiece ℝ M k)` on `Fin (d + 1)` is unimodal. -/
theorem HasChowKahlerPackage.isUnimodalFin_finrank {M : Matroid α} [M.Finite] {d : ℕ}
    (h : M.HasChowKahlerPackage d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ Module.finrank ℝ (chowPiece ℝ M i.1)) := by
  obtain ⟨_, _, _, hKP, _, _⟩ := h
  exact GradedAlgebra.isUnimodalFin_finrank_of_satisfiesHardLefschetz (chowPiece ℝ M) d hKP.2.1

/-- **Mixed-Intersection Nonnegativity Bridge**: `M.HasChowKahlerPackage d` implies
`0 ≤ M.reducedCharCoeff k` for every `k ≤ d`. -/
theorem HasChowKahlerPackage.reducedCharCoeff_nonneg {M : Matroid α} [M.Finite] {d : ℕ}
    (h : M.HasChowKahlerPackage d) {k : ℕ} (hk : k ≤ d) : 0 ≤ M.reducedCharCoeff k := by
  obtain ⟨_, _, _, _, hLNP, hmix⟩ := h
  have hnn := hLNP.mixedIntersection_nonneg k hk
  rw [hmix k hk] at hnn
  exact_mod_cast hnn

/-- **Mixed-Intersection Log-Concavity Bridge**: `M.HasChowKahlerPackage d` implies
`IsLogConcaveFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1)`. -/
theorem isLogConcaveFin_reducedCharCoeff_of_hasChowKahlerPackage {M : Matroid α} [M.Finite]
    {d : ℕ} (h : M.HasChowKahlerPackage d) :
    IsLogConcaveFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1) := by
  obtain ⟨_, _, _, _, hLNP, hmix⟩ := h
  have hlc := hLNP.isLogConcaveFin_mixedIntersection
  intro k hk
  have hstep := hlc k hk
  dsimp only at hstep ⊢
  rw [hmix k (by omega), hmix (k + 2) (by omega), hmix (k + 1) (by omega)] at hstep
  exact_mod_cast hstep

/-- **Mixed-Intersection Internal Zero-Freeness Bridge**: `M.HasChowKahlerPackage d` implies
`HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1)`. -/
theorem hasNoInternalZerosFin_reducedCharCoeff_of_hasChowKahlerPackage {M : Matroid α}
    [M.Finite] {d : ℕ} (h : M.HasChowKahlerPackage d) :
    HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1) := by
  obtain ⟨_, _, _, _, hLNP, hmix⟩ := h
  have hnoz := hLNP.hasNoInternalZerosFin_mixedIntersection
  intro i j k hij hjk hai hak
  dsimp only at hai hak ⊢
  have hp := hnoz hij hjk
    (by dsimp only; rw [hmix i.1 (Nat.lt_succ_iff.mp i.2)]; exact_mod_cast hai)
    (by dsimp only; rw [hmix k.1 (Nat.lt_succ_iff.mp k.2)]; exact_mod_cast hak)
  dsimp only at hp
  rw [hmix j.1 (Nat.lt_succ_iff.mp j.2)] at hp
  exact_mod_cast hp

/-- **Mixed-Intersection Unimodality Bridge**: `M.HasChowKahlerPackage d` implies
`IsUnimodalFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1)`. -/
theorem isUnimodalFin_reducedCharCoeff_of_hasChowKahlerPackage {M : Matroid α} [M.Finite]
    {d : ℕ} (h : M.HasChowKahlerPackage d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1) :=
  (isLogConcaveFin_reducedCharCoeff_of_hasChowKahlerPackage h).isUnimodalFin (Nat.succ_pos d)
    (fun i ↦ h.reducedCharCoeff_nonneg (Nat.lt_succ_iff.mp i.2))
    (hasNoInternalZerosFin_reducedCharCoeff_of_hasChowKahlerPackage h)

/-- **Strict Positivity, Log-Concavity, and Unimodality of Reduced Characteristic Coefficients**:
for every finite loopless matroid `M` of rank `d + 1`, `μ^k(M)` (`k ≤ d`) is strictly positive,
log-concave, internal-zero-free, and unimodal on `Fin (d + 1)`. -/
theorem reducedCharCoeff_logConcave_and_pos (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) :
    (∀ k ≤ d, 0 < M.reducedCharCoeff k) ∧
    IsLogConcaveFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1) ∧
    HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1) ∧
    IsUnimodalFin (fun i : Fin (d + 1) ↦ M.reducedCharCoeff i.1) :=
  let hKP := chowRing_kahlerPackage M hd
  ⟨fun _ hk ↦ reducedCharCoeff_pos M hd hk,
    isLogConcaveFin_reducedCharCoeff_of_hasChowKahlerPackage hKP,
    hasNoInternalZerosFin_reducedCharCoeff_of_hasChowKahlerPackage hKP,
    isUnimodalFin_reducedCharCoeff_of_hasChowKahlerPackage hKP⟩

/-- **Consolidated Loopless Whitney Inequality Package**: for every finite loopless matroid `M`,
`(w_0^+(M), …, w_{r(M)}^+(M))` is strictly positive, log-concave, internal-zero-free, unimodal,
top-heavy, and flawless. -/
theorem unsignedWhitneyFirst_hodge_inequalities (M : Matroid α) [M.Finite] [M.Loopless] :
    (∀ k ≤ M.rank, 0 < M.unsignedWhitneyFirst k) ∧
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) ∧
    HasNoInternalZerosFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) ∧
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) ∧
    IsTopHeavyFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) ∧
    IsFlawlessFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) :=
  ⟨fun _ hk ↦ unsignedWhitneyFirst_pos M hk,
    isLogConcaveFin_unsignedWhitneyFirst M,
    hasNoInternalZerosFin_unsignedWhitneyFirst M,
    isUnimodalFin_unsignedWhitneyFirst M,
    isTopHeavyFin_unsignedWhitneyFirst M,
    isFlawlessFin_unsignedWhitneyFirst M⟩

/-- **Unified Chow–Conormal Hodge Inequality Summary**: for every finite matroid `M`, characteristic
polynomial coefficients (Heron–Rota–Welsh), reduced Whitney counts (Brylawski), independent-set
`h`-vectors (Dawson), and independent-set counts (Welsh–Mason) satisfy log-concavity, unimodality,
and top-heaviness. -/
theorem chowAndConormalLogConcavity_summary (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦
      (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) ∧
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦
      (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) ∧
    IsLogConcaveFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) ∧
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ M.indepHVector i.1) ∧
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ M.indepHVector i.1) ∧
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) ∧
    IsTopHeavyFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) :=
  ⟨isLogConcaveFin_charPolyCoeff M,
    isUnimodalFin_charPolyCoeff M,
    isLogConcaveFin_reducedWhitneyCount M,
    isLogConcaveFin_indepHVector M,
    isUnimodalFin_indepHVector M,
    isLogConcaveFin_indepCount M,
    isTopHeavyFin_indepCount M⟩

end ChowConormalBridge

/-! ### 2. Homogenized Independence Polynomial and M-Convexity -/

section IndepHomogPolyDef

/-- The homogenized independence polynomial of a finite matroid `M` over a commutative semiring
`K`: $P_M(x_e, x_0) = \sum_{I \in \mathcal{I}(M)} (\prod_{e \in I} X_{\mathrm{some}\, e})
X_{\mathrm{none}}^{|E(M)| - |I|}$. -/
noncomputable def indepHomogPoly (K : Type*) [CommSemiring K] {α : Type*}
    (M : Matroid α) : MvPolynomial (Option M.E) K :=
  ∑ᶠ I : {I : Set α // M.Indep I},
    (∏ᶠ e ∈ Subtype.val ⁻¹' I.1,
      (MvPolynomial.X (some e) : MvPolynomial (Option M.E) K)) *
      MvPolynomial.X none ^ (M.E.ncard - I.1.ncard)

/-- Definitional unfolding of `Matroid.indepHomogPoly`. -/
lemma indepHomogPoly_def (K : Type*) [CommSemiring K] {α : Type*}
    (M : Matroid α) :
    M.indepHomogPoly K =
      ∑ᶠ I : {I : Set α // M.Indep I},
        (∏ᶠ e ∈ Subtype.val ⁻¹' I.1,
          (MvPolynomial.X (some e) : MvPolynomial (Option M.E) K)) *
          MvPolynomial.X none ^ (M.E.ncard - I.1.ncard) := (rfl)

end IndepHomogPolyDef

section IndepHomogPolyAPI

variable {K α : Type*}

private lemma finite_set_indep (M : Matroid α) [M.Finite] : {I : Set α | M.Indep I}.Finite :=
  M.ground_finite.powerset.subset fun _ hI ↦ hI.subset_ground

private lemma finite_subtype_indep (M : Matroid α) [M.Finite] :
    _root_.Finite {I : Set α // M.Indep I} := (finite_set_indep M).to_subtype

private lemma preimage_val_ncard_eq {M : Matroid α} {I : Set α} (hI : I ⊆ M.E) :
    (Subtype.val ⁻¹' I : Set M.E).ncard = I.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    Subtype.image_preimage_coe M.E I, Set.inter_eq_self_of_subset_right hI]

private noncomputable def indepExp (M : Matroid α) [M.Finite] (I : Set α) :
    Option M.E →₀ ℕ :=
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : DecidablePred (· ∈ I) := Classical.decPred _
  Finsupp.onFinset Finset.univ
    (fun x ↦ match x with
      | none => M.E.ncard - I.ncard
      | some e => if (e : α) ∈ I then 1 else 0)
    (fun _ _ ↦ Finset.mem_univ _)

private lemma indepExp_none (M : Matroid α) [M.Finite] (I : Set α) :
    indepExp M I none = M.E.ncard - I.ncard := rfl

private lemma indepExp_some (M : Matroid α) [M.Finite] (I : Set α) (e : M.E) :
    indepExp M I (some e) = @ite ℕ ((e : α) ∈ I) (Classical.propDecidable _) 1 0 := rfl

private lemma indepExp_some_le_one (M : Matroid α) [M.Finite] (I : Set α) (e : M.E) :
    indepExp M I (some e) ≤ 1 := by
  rw [indepExp_some]; split_ifs <;> omega

private lemma indepExp_some_eq_one_iff (M : Matroid α) [M.Finite] {I : Set α} {e : M.E} :
    indepExp M I (some e) = 1 ↔ (e : α) ∈ I := by
  rw [indepExp_some]; split_ifs with h <;> simp [h]

private lemma indepExp_some_eq_zero_iff (M : Matroid α) [M.Finite] {I : Set α} {e : M.E} :
    indepExp M I (some e) = 0 ↔ (e : α) ∉ I := by
  rw [indepExp_some]; split_ifs with h <;> simp [h]

private lemma indepExp_degree (M : Matroid α) [M.Finite] {I : Set α} (hI : M.Indep I) :
    (indepExp M I).degree = M.E.ncard := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  rw [Finsupp.degree_eq_sum, Fintype.sum_option, indepExp_none]
  have hsum : (∑ e : M.E, indepExp M I (some e)) = I.ncard := by
    simp_rw [indepExp_some]
    rw [Finset.sum_boole, Nat.cast_id]
    have hpre : (Finset.univ.filter fun e : M.E ↦ (e : α) ∈ I).card =
        (Subtype.val ⁻¹' I : Set M.E).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [hpre, preimage_val_ncard_eq hI.subset_ground]
  have hle : I.ncard ≤ M.E.ncard := Set.ncard_le_ncard hI.subset_ground M.ground_finite
  omega

private lemma indepTerm_eq_monomial [CommSemiring K] (M : Matroid α) [M.Finite] (I : Set α) :
    (∏ᶠ e ∈ Subtype.val ⁻¹' I,
      (MvPolynomial.X (some e) : MvPolynomial (Option M.E) K)) *
      MvPolynomial.X none ^ (M.E.ncard - I.ncard) =
      monomial (indepExp M I) (1 : K) := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let s : Finset M.E := (Set.toFinite (Subtype.val ⁻¹' I : Set M.E)).toFinset
  have hprod : (∏ e ∈ s, (MvPolynomial.X (some e) : MvPolynomial (Option M.E) K)) =
      monomial (∑ e ∈ s, Finsupp.single (some e) 1) (1 : K) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, mul_one]
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _),
    show (Set.toFinite _).toFinset = s from rfl, hprod, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]
  refine congrArg (fun a : Option M.E →₀ ℕ ↦ monomial a (1 : K)) (Finsupp.ext fun x ↦ ?_)
  rcases x with _ | e
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finset.sum_apply', indepExp_none,
      Finset.sum_eq_zero (fun _ _ ↦ Finsupp.single_eq_of_ne (by simp)), zero_add]
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), add_zero]
    have hsum : ∀ (t : Finset M.E),
        (∑ u ∈ t, Finsupp.single (some u : Option M.E) (1 : ℕ)) (some e) =
          @ite ℕ (e ∈ t) (Classical.propDecidable _) 1 0 := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a u hau ih =>
        rw [Finset.sum_cons, Finsupp.add_apply, ih]
        by_cases hae : a = e
        · subst hae; have : a ∉ u := hau; simp [this]
        · rw [Finsupp.single_eq_of_ne (fun h ↦ hae (Option.some.inj h).symm), zero_add]
          simp [Ne.symm hae]
    rw [hsum, indepExp_some]
    have hmem : e ∈ s ↔ (e : α) ∈ I := by simp [s]
    by_cases heI : (e : α) ∈ I
    · simp only [hmem.mpr heI, heI, ↓reduceIte]
    · simp only [mt hmem.mp heI, heI, ↓reduceIte]

private lemma indepExp_injOn (M : Matroid α) [M.Finite] :
    Set.InjOn (indepExp M) {I : Set α | M.Indep I} := by
  intro I hI J hJ hEq
  ext x
  refine ⟨fun hxI ↦ ?_, fun hxJ ↦ ?_⟩
  · have h1 := congrArg (fun f : Option M.E →₀ ℕ ↦ f (some ⟨x, hI.subset_ground hxI⟩)) hEq
    rw [(indepExp_some_eq_one_iff M (I := I)).mpr hxI, eq_comm, indepExp_some_eq_one_iff] at h1
    exact h1
  · have h1 := congrArg (fun f : Option M.E →₀ ℕ ↦ f (some ⟨x, hJ.subset_ground hxJ⟩)) hEq
    rw [(indepExp_some_eq_one_iff M (I := J)).mpr hxJ, indepExp_some_eq_one_iff] at h1
    exact h1

private lemma eq_indepExp_iff (M : Matroid α) [M.Finite] (m : Option M.E →₀ ℕ) :
    (∃ I : Set α, M.Indep I ∧ indepExp M I = m) ↔
      M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}) ∧
        (∀ e : M.E, m (some e) ≤ 1) ∧ m.degree = M.E.ncard := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  constructor
  · rintro ⟨I, hI, rfl⟩
    have hset : Subtype.val '' {e : M.E | indepExp M I (some e) ≠ 0} = I := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq]
      refine ⟨?_, fun hx ↦ ⟨⟨x, hI.subset_ground hx⟩, ?_, rfl⟩⟩
      · rintro ⟨e, he, rfl⟩
        exact by_contra fun h ↦ he ((indepExp_some_eq_zero_iff M).mpr h)
      · rw [(indepExp_some_eq_one_iff M).mpr hx]; exact one_ne_zero
    exact ⟨hset.symm ▸ hI, indepExp_some_le_one M I, indepExp_degree M hI⟩
  · rintro ⟨hI, hle, hdeg⟩
    refine ⟨Subtype.val '' {e : M.E | m (some e) ≠ 0}, hI, Finsupp.ext fun x ↦ ?_⟩
    have hsum : (∑ e : M.E, m (some e)) =
        (Subtype.val '' {e : M.E | m (some e) ≠ 0}).ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_eq_toFinset_card _ (Set.toFinite _),
        show (Set.toFinite {e : M.E | m (some e) ≠ 0}).toFinset =
          Finset.univ.filter (fun e : M.E ↦ m (some e) ≠ 0) from by ext; simp,
        Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have := hle e
      by_cases hm0 : m (some e) = 0
      · simp [hm0]
      · simp only [hm0, ne_eq, not_false_eq_true, ↓reduceIte]; omega
    rcases x with _ | e
    · rw [indepExp_none, ← hsum]
      rw [Finsupp.degree_eq_sum, Fintype.sum_option] at hdeg
      omega
    · have hmem : (e : α) ∈ Subtype.val '' {e : M.E | m (some e) ≠ 0} ↔ m (some e) ≠ 0 := by
        simp [Subtype.val_injective.eq_iff]
      by_cases hm : m (some e) = 0
      · rw [hm, indepExp_some_eq_zero_iff]; simp [hmem, hm]
      · have hm1 : m (some e) = 1 := by have := hle e; omega
        rw [hm1, indepExp_some_eq_one_iff]; exact hmem.mpr hm

private lemma indepHomogPoly_eq_sum_monomial [CommSemiring K] (M : Matroid α) [M.Finite] :
    M.indepHomogPoly K =
      ∑ᶠ I : {I : Set α // M.Indep I}, monomial (indepExp M I.1) (1 : K) := by
  rw [indepHomogPoly_def]
  exact congrArg finsum (funext fun I ↦ indepTerm_eq_monomial (K := K) M I.1)

/-- Coefficient extraction for `Matroid.indepHomogPoly`. -/
theorem coeff_indepHomogPoly [CommSemiring K] (M : Matroid α) [M.Finite]
    (m : Option M.E →₀ ℕ) :
    (M.indepHomogPoly K).coeff m =
      @ite K (M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}) ∧
        (∀ e : M.E, m (some e) ≤ 1) ∧ m.degree = M.E.ncard)
        (Classical.propDecidable _) 1 0 := by
  classical
  have := finite_subtype_indep M
  let _ : Fintype {I : Set α // M.Indep I} := Fintype.ofFinite _
  rw [indepHomogPoly_eq_sum_monomial, finsum_eq_sum_of_fintype, coeff_sum]
  simp_rw [coeff_monomial]
  split_ifs with hm
  · obtain ⟨I, hI, hIm⟩ := (eq_indepExp_iff M m).mpr hm
    rw [Finset.sum_eq_single (⟨I, hI⟩ : {I : Set α // M.Indep I})
      (fun J _ hne ↦ ite_eq_right_iff.mpr fun hJ ↦
        absurd (Subtype.ext (indepExp_injOn M J.2 hI (Eq.trans hJ hIm.symm))) hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), hIm]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · exact Finset.sum_eq_zero fun I _ ↦ ite_eq_right_iff.mpr fun hEq ↦
      absurd ((eq_indepExp_iff M m).mp ⟨I.1, I.2, hEq⟩) hm

/-- Membership characterization for the support of `Matroid.indepHomogPoly`. -/
theorem mem_support_indepHomogPoly_iff [CommSemiring K] [Nontrivial K] (M : Matroid α) [M.Finite]
    (m : Option M.E →₀ ℕ) :
    m ∈ (M.indepHomogPoly K).support ↔
      M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}) ∧
        (∀ e : M.E, m (some e) ≤ 1) ∧ m.degree = M.E.ncard := by
  rw [mem_support_iff, coeff_indepHomogPoly]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (by simp) h

private lemma mem_support_indepHomogPoly_iff_exists [CommSemiring K] [Nontrivial K]
    (M : Matroid α) [M.Finite] (m : Option M.E →₀ ℕ) :
    m ∈ (M.indepHomogPoly K).support ↔ ∃ I : Set α, M.Indep I ∧ indepExp M I = m := by
  rw [mem_support_indepHomogPoly_iff, eq_indepExp_iff]

/-- For every finite matroid `M`, `M.indepHomogPoly K` is homogeneous of degree `M.E.ncard`. -/
theorem indepHomogPoly_isHomogeneous [CommSemiring K] (M : Matroid α) [M.Finite] :
    (M.indepHomogPoly K).IsHomogeneous M.E.ncard := by
  have := finite_subtype_indep M
  let _ : Fintype {I : Set α // M.Indep I} := Fintype.ofFinite _
  rw [indepHomogPoly_eq_sum_monomial, finsum_eq_sum_of_fintype, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun I _ ↦
    (mem_homogeneousSubmodule M.E.ncard _).mpr (isHomogeneous_monomial _ (indepExp_degree M I.2))

/-- Every coefficient of `M.indepHomogPoly K` over an ordered semiring with `0 ≤ 1` is
nonnegative. -/
theorem coeff_indepHomogPoly_nonneg [CommSemiring K] [PartialOrder K] [ZeroLEOneClass K]
    (M : Matroid α) [M.Finite] (m : Option M.E →₀ ℕ) :
    0 ≤ (M.indepHomogPoly K).coeff m := by
  rw [coeff_indepHomogPoly]; split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Evaluating `M.indepHomogPoly K` at the all-ones vector gives the total number of independent
sets of `M`. -/
theorem eval_one_indepHomogPoly (K : Type*) [CommSemiring K] (M : Matroid α) [M.Finite] :
    MvPolynomial.eval (1 : Option M.E → K) (M.indepHomogPoly K) =
      ({I : Set α | M.Indep I}.ncard : K) := by
  have hs := finite_set_indep M
  have := hs.to_subtype
  let _ : Fintype {I : Set α // M.Indep I} := Fintype.ofFinite _
  rw [indepHomogPoly_eq_sum_monomial, finsum_eq_sum_of_fintype, map_sum]
  simp_rw [eval_monomial, Pi.one_apply, one_pow, Finsupp.prod,
    Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ hs, ← Fintype.card_coe hs.toFinset]
  exact congrArg Nat.cast <| Fintype.card_of_bijective
    (f := fun I : {I : Set α // M.Indep I} ↦ (⟨I.1, hs.mem_toFinset.mpr I.2⟩ : hs.toFinset))
    ⟨fun _ _ h ↦ Subtype.ext (by simpa using h), fun y ↦ ⟨⟨y.1, hs.mem_toFinset.mp y.2⟩, rfl⟩⟩

/-- Collapsing ground element variables `some e ↦ X 0` and the homogenizing variable `none ↦ X 1`
specializes `M.indepHomogPoly K` to the bivariate homogenization of `M.indepCount`. -/
theorem rename_indepHomogPoly_eq_bivarHomogenize (K : Type*) [CommSemiring K] (M : Matroid α)
    [M.Finite] :
    MvPolynomial.rename (Option.elim' (1 : Fin 2) fun _ ↦ 0) (M.indepHomogPoly K) =
      bivarHomogenize M.E.ncard (fun k : Fin (M.E.ncard + 1) ↦ (M.indepCount k.1 : K)) := by
  classical
  have hs := finite_set_indep M
  have := hs.to_subtype
  let _ : Fintype {I : Set α // M.Indep I} := Fintype.ofFinite _
  rw [indepHomogPoly_def, finsum_eq_sum_of_fintype, map_sum]
  have hterm : ∀ I : {I : Set α // M.Indep I},
      MvPolynomial.rename (Option.elim' (1 : Fin 2) fun _ ↦ 0)
        ((∏ᶠ e ∈ Subtype.val ⁻¹' I.1,
            (MvPolynomial.X (some e) : MvPolynomial (Option M.E) K)) *
          MvPolynomial.X none ^ (M.E.ncard - I.1.ncard)) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ I.1.ncard *
          MvPolynomial.X 1 ^ (M.E.ncard - I.1.ncard) := fun I ↦ by
    have hfinP : (Subtype.val ⁻¹' I.1 : Set M.E).Finite :=
      I.2.finite.preimage Subtype.val_injective.injOn
    rw [map_mul, map_pow, rename_X, Option.elim'_none,
      finprod_mem_eq_finite_toFinset_prod _ hfinP, map_prod,
      Finset.prod_congr rfl (g := fun _ : M.E ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) K))
        (fun e _ ↦ by rw [rename_X]; rfl),
      Finset.prod_const, ← Set.ncard_eq_toFinset_card _ hfinP,
      preimage_val_ncard_eq I.2.subset_ground]
  simp_rw [hterm]
  let g : {I : Set α // M.Indep I} → Fin (M.E.ncard + 1) := fun I ↦
    ⟨I.1.ncard, Nat.lt_succ_of_le (Set.ncard_le_ncard I.2.subset_ground M.ground_finite)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _), bivarHomogenize_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ I ∈ Finset.univ.filter (fun I : {I : Set α // M.Indep I} ↦ g I = k),
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ I.1.ncard *
          MvPolynomial.X 1 ^ (M.E.ncard - I.1.ncard) =
        MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (M.E.ncard - (k : ℕ)) := by
    intro I hI
    have hIk : I.1.ncard = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hI).2
    rw [hIk]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  have hfinK : {I : Set α | M.Indep I ∧ I.ncard = (k : ℕ)}.Finite := hs.subset fun _ h ↦ h.1
  rw [indepCount_def, Set.ncard_eq_toFinset_card _ hfinK,
    ← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)]
  simp only [map_natCast]
  congr 1
  refine Finset.card_nbij (fun I ↦ I.1)
    (fun I hI ↦ hfinK.mem_toFinset.mpr ⟨I.2, congrArg Fin.val (Finset.mem_filter.mp hI).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun I hI ↦ by
      obtain ⟨hInd, hcard⟩ := hfinK.mem_toFinset.mp hI
      exact ⟨⟨I, hInd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hcard⟩, rfl⟩)

/-- **Matroid Independent-Set M-Convexity**: for any nontrivial commutative semiring `K` and finite
matroid `M`, the support of `M.indepHomogPoly K` is `M`-convex. -/
theorem isMConvex_support_indepHomogPoly (K : Type*) [CommSemiring K] [Nontrivial K]
    (M : Matroid α) [M.Finite] :
    IsMConvex ((M.indepHomogPoly K).support : Set (Option M.E →₀ ℕ)) := by
  classical
  intro a ha b hb v hv
  obtain ⟨I, hI, rfl⟩ := (mem_support_indepHomogPoly_iff_exists (K := K) M a).mp
    (Finset.mem_coe.mp ha)
  obtain ⟨J, hJ, rfl⟩ := (mem_support_indepHomogPoly_iff_exists (K := K) M b).mp
    (Finset.mem_coe.mp hb)
  have hI_le : I.ncard ≤ M.E.ncard := Set.ncard_le_ncard hI.subset_ground M.ground_finite
  have hJ_le : J.ncard ≤ M.E.ncard := Set.ncard_le_ncard hJ.subset_ground M.ground_finite
  rcases v with _ | e
  · rw [indepExp_none, indepExp_none] at hv
    have hlt : I.encard < J.encard := by
      rw [← hI.finite.cast_ncard_eq, ← hJ.finite.cast_ncard_eq, Nat.cast_lt]; omega
    obtain ⟨x, ⟨hxJ, hxI⟩, hins⟩ := hI.exists_insert_of_encard_lt hJ hlt
    let x' : M.E := ⟨x, hJ.subset_ground hxJ⟩
    have ha_x : indepExp M I (some x') = 0 := (indepExp_some_eq_zero_iff M).mpr hxI
    have hb_x : indepExp M J (some x') = 1 := (indepExp_some_eq_one_iff M).mpr hxJ
    refine ⟨some x', by omega, Finset.mem_coe.mpr
      ((mem_support_indepHomogPoly_iff_exists (K := K) M _).mpr
        ⟨insert x I, hins, Finsupp.ext fun u ↦ ?_⟩)⟩
    rcases u with _ | u
    · rw [Finsupp.add_apply, Finsupp.tsub_apply, indepExp_none, indepExp_none,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp),
        Set.ncard_insert_of_notMem hxI hI.finite]
      omega
    · rw [Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne (by simp), tsub_zero]
      by_cases hux : u = x'
      · subst hux
        have hxins : (x' : α) ∈ insert x I := by dsimp [x']; exact Set.mem_insert _ _
        rw [Finsupp.single_eq_same, ha_x, zero_add,
          (indepExp_some_eq_one_iff M (I := insert x I)).mpr hxins]
      · have hne_val : (u : α) ≠ x := fun h ↦ hux (Subtype.ext h)
        rw [Finsupp.single_eq_of_ne (fun h ↦ hux (Option.some.inj h)), add_zero]
        by_cases huI : (u : α) ∈ I
        · rw [(indepExp_some_eq_one_iff M (I := I)).mpr huI,
            (indepExp_some_eq_one_iff M (I := insert x I)).mpr (Or.inr huI)]
        · rw [(indepExp_some_eq_zero_iff M (I := I)).mpr huI,
            (indepExp_some_eq_zero_iff M (I := insert x I)).mpr (by simp [hne_val, huI])]
  · have ha_e : indepExp M I (some e) = 1 := by
      have := indepExp_some_le_one M I e; omega
    have hb_e : indepExp M J (some e) = 0 := by
      have := indepExp_some_le_one M J e; omega
    have heI : (e : α) ∈ I := (indepExp_some_eq_one_iff M).mp ha_e
    have heJ : (e : α) ∉ J := (indepExp_some_eq_zero_iff M).mp hb_e
    let I' : Set α := I \ {(e : α)}
    have hI' : M.Indep I' := hI.subset Set.sdiff_subset
    have hcard_I' : I'.ncard + 1 = I.ncard :=
      Set.ncard_sdiff_singleton_add_one heI hI.finite
    rcases le_or_gt I.ncard J.ncard with hIJ | hJI
    · have hlt : I'.encard < J.encard := by
        rw [← hI'.finite.cast_ncard_eq, ← hJ.finite.cast_ncard_eq, Nat.cast_lt]; omega
      obtain ⟨x, ⟨hxJ, hxI'⟩, hins⟩ := hI'.exists_insert_of_encard_lt hJ hlt
      have hxe : x ≠ (e : α) := fun h ↦ heJ (h ▸ hxJ)
      have hxI : x ∉ I := fun h ↦ hxI' ⟨h, hxe⟩
      let x' : M.E := ⟨x, hJ.subset_ground hxJ⟩
      have ha_x : indepExp M I (some x') = 0 := (indepExp_some_eq_zero_iff M).mpr hxI
      have hb_x : indepExp M J (some x') = 1 := (indepExp_some_eq_one_iff M).mpr hxJ
      have hex' : e ≠ x' := fun h ↦ hxe (congrArg Subtype.val h).symm
      refine ⟨some x', by omega, Finset.mem_coe.mpr
        ((mem_support_indepHomogPoly_iff_exists (K := K) M _).mpr
          ⟨insert x I', hins, Finsupp.ext fun u ↦ ?_⟩)⟩
      rcases u with _ | u
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, indepExp_none, indepExp_none,
          Finsupp.single_eq_of_ne (by simp),
          Finsupp.single_eq_of_ne (by simp), tsub_zero, add_zero,
          Set.ncard_insert_of_notMem hxI' hI'.finite, hcard_I']
      · rw [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hux : u = x'
        · subst hux
          have hxins : (x' : α) ∈ insert x I' := by dsimp [x']; exact Set.mem_insert _ _
          rw [Finsupp.single_eq_of_ne (fun h ↦ hex' (Option.some.inj h).symm),
            Finsupp.single_eq_same, tsub_zero, ha_x, zero_add,
            (indepExp_some_eq_one_iff M (I := insert x I')).mpr hxins]
        · by_cases hue : u = e
          · subst hue
            rw [Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (fun h ↦ hex' (Option.some.inj h)),
              ha_e, tsub_self, zero_add,
              (indepExp_some_eq_zero_iff M (I := insert x I')).mpr (by simp [I', hxe.symm])]
          · rw [Finsupp.single_eq_of_ne (fun h ↦ hue (Option.some.inj h)),
              Finsupp.single_eq_of_ne (fun h ↦ hux (Option.some.inj h)),
              tsub_zero, add_zero]
            have hux_val : (u : α) ≠ x := fun h ↦ hux (Subtype.ext h)
            have hue_val : (u : α) ≠ (e : α) := fun h ↦ hue (Subtype.ext h)
            by_cases huI : (u : α) ∈ I
            · rw [(indepExp_some_eq_one_iff M (I := I)).mpr huI,
                (indepExp_some_eq_one_iff M (I := insert x I')).mpr (Or.inr ⟨huI, hue_val⟩)]
            · rw [(indepExp_some_eq_zero_iff M (I := I)).mpr huI,
                (indepExp_some_eq_zero_iff M (I := insert x I')).mpr
                  (by simp [I', hux_val, huI])]
    · refine ⟨none, by simp only [indepExp_none]; omega, Finset.mem_coe.mpr
        ((mem_support_indepHomogPoly_iff_exists (K := K) M _).mpr
          ⟨I', hI', Finsupp.ext fun u ↦ ?_⟩)⟩
      rcases u with _ | u
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, indepExp_none, indepExp_none,
          Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_same, tsub_zero]
        omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Option.some_ne_none (x := u)), add_zero]
        by_cases hue : u = e
        · subst hue
          rw [Finsupp.single_eq_same, ha_e, tsub_self,
            (indepExp_some_eq_zero_iff M (I := I')).mpr (by simp [I'])]
        · rw [Finsupp.single_eq_of_ne (fun h ↦ hue (Option.some.inj h)), tsub_zero]
          have hue_val : (u : α) ≠ (e : α) := fun h ↦ hue (Subtype.ext h)
          by_cases huI : (u : α) ∈ I
          · rw [(indepExp_some_eq_one_iff M (I := I)).mpr huI,
              (indepExp_some_eq_one_iff M (I := I')).mpr ⟨huI, hue_val⟩]
          · rw [(indepExp_some_eq_zero_iff M (I := I)).mpr huI,
              (indepExp_some_eq_zero_iff M (I := I')).mpr (by simp [I', huI])]

end IndepHomogPolyAPI

/-! ### 3. Lorentzianity of `indepHomogPoly` and Mason's Strongest Conjecture -/

section MasonConjecture

private lemma scalarHessian_iterPDeriv_apply {σ R : Type*} [CommRing R]
    (f : MvPolynomial σ R) (α : σ →₀ ℕ) (i j : σ) :
    scalarHessian (MvPolynomial.iterPDeriv α f) i j =
      f.coeff (α + Finsupp.single i 1 + Finsupp.single j 1) *
        ((α + Finsupp.single i 1 + Finsupp.single j 1).prod fun _ k ↦ (k.factorial : R)) := by
  classical
  have hstep : MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.iterPDeriv α f)) =
      MvPolynomial.iterPDeriv (α + Finsupp.single i 1 + Finsupp.single j 1) f := by
    have hcomm : MvPolynomial.iterPDeriv (Finsupp.single i 1 + Finsupp.single j 1 + α) f =
        MvPolynomial.iterPDeriv (α + Finsupp.single i 1 + Finsupp.single j 1) f := by
      congr 1; rw [add_comm _ α, ← add_assoc]
    rw [← hcomm, iterPDeriv_add, iterPDeriv_add, mul_apply_eq_comp, mul_apply_eq_comp,
      iterPDeriv_single, iterPDeriv_single, pow_one, pow_one]; rfl
  rw [scalarHessian_apply, hstep]
  let β : σ →₀ ℕ := α + Finsupp.single i 1 + Finsupp.single j 1
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  simp_rw [iterPDeriv_monomial, constantCoeff_monomial]
  have hkill : ∀ m : σ →₀ ℕ, m ≠ β →
      (if m - β = 0 then f.coeff m * (β.prod fun w k ↦ ((m w).descFactorial k : R))
        else 0) = 0 := fun m hm ↦ by
    by_cases hsub : m - β = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
      have hle : m ≤ β := tsub_eq_zero_iff_le.mp hsub
      have hlt : ∃ v ∈ β.support, m v < β v := by
        by_contra hall; push Not at hall
        exact hm (Finsupp.ext fun v ↦ le_antisymm (hle v) (by
          by_cases hv : v ∈ β.support
          · exact hall v hv
          · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _))
      obtain ⟨v, hv, hltv⟩ := hlt
      have hprod0 : (β.prod fun w k ↦ ((m w).descFactorial k : R)) = 0 :=
        Finset.prod_eq_zero hv (show ((m v).descFactorial (β v) : R) = 0 by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hltv, Nat.cast_zero])
      rw [hprod0, mul_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hsub
  by_cases hβ : β ∈ f.support
  · rw [Finset.sum_eq_single β (fun m _ hm ↦ hkill m hm) (fun hnot ↦ absurd hβ hnot),
      tsub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; exact Finsupp.prod_congr fun _ _ ↦ by rw [Nat.descFactorial_self]
  · rw [notMem_support_iff.mp hβ, zero_mul]
    exact Finset.sum_eq_zero fun m hm ↦ hkill m fun h ↦ hβ (h ▸ hm)

private lemma factorial_add_two (a : ℕ) : (a + 2).factorial = (a + 2) * (a + 1) * a.factorial := by
  rw [Nat.factorial_succ (a + 1), Nat.factorial_succ a]; ring

private lemma factorial_add_one (a : ℕ) : (a + 1).factorial = (a + 1) * a.factorial :=
  Nat.factorial_succ a

private lemma contract_isNonloop_iff_indep {α : Type*} {M : Matroid α} {S : Set α}
    (hS : M.Indep S) {e : α} : (M ／ S).IsNonloop e ↔ e ∉ S ∧ M.Indep (insert e S) := by
  rw [← indep_singleton, hS.contract_indep_iff, Set.disjoint_singleton_left, Set.singleton_union]

private lemma indep_insert_insert_iff_of_isNonloop {α : Type*} {M : Matroid α} {S : Set α}
    (hS : M.Indep S) {e f : α} (he : (M ／ S).IsNonloop e) (hf : (M ／ S).IsNonloop f)
    (hef : e ≠ f) :
    M.Indep (insert e (insert f S)) ↔
      Flat.ofClosure (M ／ S) {e} ≠ Flat.ofClosure (M ／ S) {f} := by
  have he_nS : e ∉ S := ((contract_isNonloop_iff_indep hS).mp he).1
  have hf_nS : f ∉ S := ((contract_isNonloop_iff_indep hS).mp hf).1
  have heq : insert e (insert f S) = {e, f} ∪ S := by ext x; simp [or_assoc]
  have hdisj : Disjoint ({e, f} : Set α) S :=
    Set.disjoint_insert_left.mpr ⟨he_nS, Set.disjoint_singleton_left.mpr hf_nS⟩
  have hc := hS.contract_indep_iff (J := {e, f})
  rw [and_iff_right hdisj] at hc
  rw [heq, ← hc, ne_eq, SetLike.ext'_iff, Flat.coe_ofClosure, Flat.coe_ofClosure,
    he.closure_eq_closure_iff_eq_or_dep hf]
  simp [hef]

private lemma indepCount_eq_zero_of_ncard_lt {α : Type*} (M : Matroid α) [M.Finite] {k : ℕ}
    (hk : M.E.ncard < k) : M.indepCount k = 0 := by
  rw [indepCount_def, show {I : Set α | M.Indep I ∧ I.ncard = k} = ∅ by
    ext I; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hI _
    have := Set.ncard_le_ncard hI.subset_ground M.ground_finite
    omega, Set.ncard_empty]

private lemma rank_le_ncard_ground {α : Type*} (M : Matroid α) [M.Finite] :
    M.rank ≤ M.E.ncard := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact hB.ncard_eq_rank ▸ Set.ncard_le_ncard hB.subset_ground M.ground_finite

private lemma coeff_indepHomogPoly_eq_one {K α : Type*} [CommSemiring K] {M : Matroid α}
    [M.Finite] {m : Option M.E →₀ ℕ}
    (h1 : M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}))
    (h2 : ∀ e : M.E, m (some e) ≤ 1) (h3 : m.degree = M.E.ncard) :
    (M.indepHomogPoly K).coeff m = 1 := by
  rw [coeff_indepHomogPoly]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2, h3⟩ h

private lemma coeff_indepHomogPoly_eq_zero {K α : Type*} [CommSemiring K] {M : Matroid α}
    [M.Finite] {m : Option M.E →₀ ℕ}
    (h : ¬ (M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}) ∧
      (∀ e : M.E, m (some e) ≤ 1) ∧ m.degree = M.E.ncard)) :
    (M.indepHomogPoly K).coeff m = 0 := by
  rw [coeff_indepHomogPoly]
  split_ifs with hm
  · exact absurd hm h
  · rfl

/-- **Lorentzian Quadratic Derivatives of `Matroid.indepHomogPoly`**: over any linearly ordered
field `K`, every `(|E(M)| - 2)`-fold partial derivative of `M.indepHomogPoly K` has a scalar
Hessian with Lorentzian signature `sigPos ≤ 1`, proved directly via the parallel-class
decomposition of the contraction `M ／ S`. -/
theorem hasLorentzianQuadDerivs_indepHomogPoly {K α : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (M : Matroid α) [M.Finite] [Fintype M.E] :
    (M.indepHomogPoly K).HasLorentzianQuadDerivs M.E.ncard := by
  classical
  refine ⟨indepHomogPoly_isHomogeneous M, coeff_indepHomogPoly_nonneg M, fun α0 hα0 ↦ ?_⟩
  let H : Matrix (Option M.E) (Option M.E) K :=
    scalarHessian (MvPolynomial.iterPDeriv α0 (M.indepHomogPoly K))
  let S : Set α := Subtype.val '' {e : M.E | α0 (some e) ≠ 0}
  by_cases hvalid : (∀ e : M.E, α0 (some e) ≤ 1) ∧ M.Indep S
  · obtain ⟨hα_le, hS⟩ := hvalid
    let a : ℕ := α0 none
    let N : Matroid α := M ／ S
    let U : Finset M.E := Finset.univ.filter fun e : M.E ↦ N.IsNonloop (e : α)
    let cl : M.E → N.Flat := fun e ↦ Flat.ofClosure N {(e : α)}
    let C : Finset N.Flat := U.image cl
    have hprod_fac : ∀ β : Option M.E →₀ ℕ, (∀ e : M.E, β (some e) ≤ 1) →
        (β.prod fun _ k ↦ (k.factorial : K)) = ((β none).factorial : K) := by
      intro β hβ
      rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fintype.prod_option]
      have hones : ∏ e : M.E, ((β (some e)).factorial : K) = 1 :=
        Finset.prod_eq_one fun e _ ↦ by
          have := hβ e
          rcases (by omega : β (some e) = 0 ∨ β (some e) = 1) with h0 | h1
          · simp [h0]
          · simp [h1]
      rw [hones, mul_one]
    have hdeg_step : ∀ i j : Option M.E,
        (α0 + Finsupp.single i 1 + Finsupp.single j 1).degree = M.E.ncard := fun i j ↦ by
      rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
      exact hα0
    have hmem_S_iff : ∀ e : M.E, (e : α) ∈ S ↔ α0 (some e) ≠ 0 := fun e ↦ by
      simp [S, Subtype.val_injective.eq_iff]
    have hH_nn : H none none = ((a + 2).factorial : K) := by
      let β := α0 + Finsupp.single (none : Option M.E) 1 + Finsupp.single none 1
      have hβ_le : ∀ e : M.E, β (some e) ≤ 1 := fun e ↦ by
        simp only [Finsupp.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
          Finsupp.single_eq_of_ne, add_zero, β]
        exact hα_le e
      have hβ_S : Subtype.val '' {e : M.E | β (some e) ≠ 0} = S := by
        ext x; simp [β, S, Finsupp.add_apply]
      have hcoeff : (M.indepHomogPoly K).coeff β = 1 :=
        coeff_indepHomogPoly_eq_one (hβ_S.symm ▸ hS) hβ_le (hdeg_step none none)
      rw [show H none none = (M.indepHomogPoly K).coeff β *
          (β.prod fun _ k ↦ (k.factorial : K)) from scalarHessian_iterPDeriv_apply _ α0 none none,
        hcoeff, one_mul, hprod_fac β hβ_le]
      simp [β, a, Finsupp.add_apply]
    have hH_ns : ∀ e : M.E, H none (some e) =
        if e ∈ U then ((a + 1).factorial : K) else 0 := fun e ↦ by
      let β := α0 + Finsupp.single (none : Option M.E) 1 + Finsupp.single (some e) 1
      rw [show H none (some e) = (M.indepHomogPoly K).coeff β *
          (β.prod fun _ k ↦ (k.factorial : K)) from
          scalarHessian_iterPDeriv_apply _ α0 none (some e)]
      by_cases heU : e ∈ U
      · obtain ⟨he_nS, he_ind⟩ :=
          (contract_isNonloop_iff_indep hS).mp (Finset.mem_filter.mp heU).2
        have hαe0 : α0 (some e) = 0 := not_not.mp ((mt (hmem_S_iff e).mpr) he_nS)
        have hβ_le : ∀ u : M.E, β (some u) ≤ 1 := fun u ↦ by
          by_cases hue : u = e
          · subst hue; simp [β, Finsupp.add_apply, hαe0]
          · simp only [Finsupp.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
              Finsupp.single_eq_of_ne, add_zero, Option.some.injEq, Ne.symm hue,
              Finsupp.single_eq_of_ne', β]
            exact hα_le u
        have hβ_S : Subtype.val '' {u : M.E | β (some u) ≠ 0} = insert (e : α) S := by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, Set.mem_insert_iff, S]
          constructor
          · rintro ⟨u, hu, rfl⟩
            by_cases hue : u = e
            · exact Or.inl (congrArg Subtype.val hue)
            · right; refine ⟨u, ?_, rfl⟩
              simpa [β, Finsupp.add_apply, Ne.symm hue] using hu
          · rintro (rfl | ⟨u, hu, rfl⟩)
            · exact ⟨e, by simp [β, Finsupp.add_apply], rfl⟩
            · refine ⟨u, ?_, rfl⟩
              simp [β, Finsupp.add_apply, hu]
        rw [coeff_indepHomogPoly_eq_one (hβ_S.symm ▸ he_ind) hβ_le (hdeg_step none (some e)),
          one_mul, hprod_fac β hβ_le]
        simp [heU, β, a, Finsupp.add_apply]
      · have hnot : ¬ (M.Indep (Subtype.val '' {u : M.E | β (some u) ≠ 0}) ∧
            (∀ u : M.E, β (some u) ≤ 1) ∧ β.degree = M.E.ncard) := by
          rintro ⟨hInd, hle, _⟩
          apply heU
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (contract_isNonloop_iff_indep hS).mpr ?_⟩
          have he_nS : (e : α) ∉ S := by
            intro heS
            have h1 : α0 (some e) = 1 := by
              have := hα_le e; have := (hmem_S_iff e).mp heS; omega
            have hle_e := hle e
            simp [β, Finsupp.add_apply, h1] at hle_e
          refine ⟨he_nS, hInd.subset ?_⟩
          rintro x (rfl | ⟨u, hu, rfl⟩)
          · exact ⟨e, by simp [β, Finsupp.add_apply], rfl⟩
          · refine ⟨u, ?_, rfl⟩
            simp only [Set.mem_ofPred_eq, ne_eq, β, Finsupp.add_apply] at hu ⊢; omega
        rw [coeff_indepHomogPoly_eq_zero hnot, zero_mul]
        simp only [heU, ↓reduceIte]
    have hH_sn : ∀ e : M.E, H (some e) none = H none (some e) := fun e ↦
      (scalarHessian_isSymm _).apply none (some e)
    have hH_ss : ∀ e f : M.E, H (some e) (some f) =
        if e ∈ U ∧ f ∈ U ∧ cl e ≠ cl f then (a.factorial : K) else 0 := fun e f ↦ by
      let β := α0 + Finsupp.single (some e : Option M.E) 1 + Finsupp.single (some f) 1
      rw [show H (some e) (some f) = (M.indepHomogPoly K).coeff β *
          (β.prod fun _ k ↦ (k.factorial : K)) from
          scalarHessian_iterPDeriv_apply _ α0 (some e) (some f)]
      by_cases hUef : e ∈ U ∧ f ∈ U
      · obtain ⟨heU, hfU⟩ := hUef
        have heNL : N.IsNonloop (e : α) := (Finset.mem_filter.mp heU).2
        have hfNL : N.IsNonloop (f : α) := (Finset.mem_filter.mp hfU).2
        have he_nS : (e : α) ∉ S := ((contract_isNonloop_iff_indep hS).mp heNL).1
        have hf_nS : (f : α) ∉ S := ((contract_isNonloop_iff_indep hS).mp hfNL).1
        have hαe0 : α0 (some e) = 0 := not_not.mp ((mt (hmem_S_iff e).mpr) he_nS)
        have hαf0 : α0 (some f) = 0 := not_not.mp ((mt (hmem_S_iff f).mpr) hf_nS)
        by_cases hef : e = f
        · subst hef
          have hnot : ¬ (M.Indep (Subtype.val '' {v : M.E | β (some v) ≠ 0}) ∧
              (∀ v : M.E, β (some v) ≤ 1) ∧ β.degree = M.E.ncard) := fun ⟨_, hle, _⟩ ↦ by
            have := hle e
            simp [β, Finsupp.add_apply, hαe0] at this
          rw [coeff_indepHomogPoly_eq_zero hnot, zero_mul]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        · have hef_val : (e : α) ≠ (f : α) := fun h ↦ hef (Subtype.ext h)
          have hβ_le : ∀ v : M.E, β (some v) ≤ 1 := fun v ↦ by
            by_cases hve : v = e
            · subst hve
              simp [β, Finsupp.add_apply, hαe0, Ne.symm hef]
            · by_cases hvf : v = f
              · subst hvf
                simp [β, Finsupp.add_apply, hαf0, hef]
              · simp only [Finsupp.add_apply, ne_eq, Option.some.injEq, Ne.symm hve,
                  not_false_eq_true, Finsupp.single_eq_of_ne', add_zero, Ne.symm hvf, β]
                exact hα_le v
          have hβ_S : Subtype.val '' {v : M.E | β (some v) ≠ 0} =
              insert (e : α) (insert (f : α) S) := by
            ext x
            simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, Set.mem_insert_iff, S]
            constructor
            · rintro ⟨v, hv, rfl⟩
              by_cases hve : v = e
              · exact Or.inl (congrArg Subtype.val hve)
              · by_cases hvf : v = f
                · exact Or.inr (Or.inl (congrArg Subtype.val hvf))
                · right; right; refine ⟨v, ?_, rfl⟩
                  simpa [β, Finsupp.add_apply, Ne.symm hve, Ne.symm hvf] using hv
            · rintro (rfl | rfl | ⟨v, hv, rfl⟩)
              · exact ⟨e, by simp [β, Finsupp.add_apply], rfl⟩
              · exact ⟨f, by simp [β, Finsupp.add_apply], rfl⟩
              · refine ⟨v, ?_, rfl⟩
                simp [β, Finsupp.add_apply, hv]
          have hind_iff := indep_insert_insert_iff_of_isNonloop hS heNL hfNL hef_val
          by_cases hcl : cl e ≠ cl f
          · have hInd : M.Indep (insert (e : α) (insert (f : α) S)) := hind_iff.mpr hcl
            rw [coeff_indepHomogPoly_eq_one (hβ_S.symm ▸ hInd) hβ_le (hdeg_step (some e) (some f)),
              one_mul, hprod_fac β hβ_le]
            simp [heU, hfU, hcl, β, a, Finsupp.add_apply]
          · have hnInd : ¬ M.Indep (insert (e : α) (insert (f : α) S)) := mt hind_iff.mp hcl
            have hnot : ¬ (M.Indep (Subtype.val '' {v : M.E | β (some v) ≠ 0}) ∧
                (∀ v : M.E, β (some v) ≤ 1) ∧ β.degree = M.E.ncard) := fun ⟨hInd, _⟩ ↦
              hnInd (hβ_S ▸ hInd)
            rw [coeff_indepHomogPoly_eq_zero hnot, zero_mul]
            simp only [hcl, and_false, ↓reduceIte]
      · have hnot : ¬ (M.Indep (Subtype.val '' {v : M.E | β (some v) ≠ 0}) ∧
            (∀ v : M.E, β (some v) ≤ 1) ∧ β.degree = M.E.ncard) := by
          rintro ⟨hInd, hle, _⟩
          have hcheck : ∀ u : M.E, (u = e ∨ u = f) → u ∈ U := fun u hu ↦ by
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (contract_isNonloop_iff_indep hS).mpr ?_⟩
            have hge1 : 1 ≤ (Finsupp.single (some e : Option M.E) (1 : ℕ) +
                Finsupp.single (some f) (1 : ℕ)) (some u) := by
              rcases hu with rfl | rfl <;> simp
            have hβu : β (some u) = α0 (some u) + (Finsupp.single (some e : Option M.E) (1 : ℕ) +
                Finsupp.single (some f) (1 : ℕ)) (some u) := by
              simp [β, Finsupp.add_apply]; omega
            have hu_nS : (u : α) ∉ S := fun huS ↦ by
              have h1 : α0 (some u) = 1 := by
                have := hα_le u; have := (hmem_S_iff u).mp huS; omega
              have := hle u; omega
            refine ⟨hu_nS, hInd.subset ?_⟩
            rintro x (rfl | ⟨v, hv, rfl⟩)
            · refine ⟨u, ?_, rfl⟩
              change β (some u) ≠ 0; omega
            · refine ⟨v, ?_, rfl⟩
              simp only [Set.mem_ofPred_eq, ne_eq, β, Finsupp.add_apply] at hv ⊢; omega
          exact hUef ⟨hcheck e (Or.inl rfl), hcheck f (Or.inr rfl)⟩
        have hnotU : ¬ (e ∈ U ∧ f ∈ U ∧ cl e ≠ cl f) := fun h ↦ hUef ⟨h.1, h.2.1⟩
        rw [coeff_indepHomogPoly_eq_zero hnot, zero_mul]
        simp only [hnotU, ↓reduceIte]
    rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker]
    let φ : (Option M.E → K) →ₗ[K] K :=
      { toFun := fun x ↦ ((a + 2 : ℕ) : K) * x none + ∑ e ∈ U, x (some e)
        map_add' := fun _ _ ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_add, Finset.mul_sum]; ring }
    refine ⟨φ, fun x hx ↦ ?_⟩
    let x0 : K := x none
    let SU : K := ∑ e ∈ U, x (some e)
    let SF : N.Flat → K := fun F ↦ ∑ e ∈ U.filter (fun e ↦ cl e = F), x (some e)
    have hSU : SU = -(((a + 2 : ℕ) : K) * x0) := by
      have hx' : ((a + 2 : ℕ) : K) * x0 + SU = 0 := hx
      linarith
    have hns_sum : ∑ f : M.E, H none (some f) * x (some f) = ((a + 1).factorial : K) * SU := by
      have hcongr : ∀ f : M.E, H none (some f) * x (some f) =
          if f ∈ U then ((a + 1).factorial : K) * x (some f) else 0 := fun f ↦ by
        rw [hH_ns f]; split_ifs <;> simp
      simp_rw [hcongr, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have hsn_sum : ∑ e : M.E, x (some e) * (H (some e) none * x0) =
        ((a + 1).factorial : K) * SU * x0 := by
      have hcongr : ∀ e : M.E, x (some e) * (H (some e) none * x0) =
          if e ∈ U then ((a + 1).factorial : K) * x (some e) * x0 else 0 := fun e ↦ by
        rw [hH_sn e, hH_ns e]; split_ifs <;> [ring; simp]
      simp_rw [hcongr, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, ← Finset.mul_sum]
    have hss_sum : ∑ e : M.E, x (some e) * ∑ f : M.E, H (some e) (some f) * x (some f) =
        (a.factorial : K) * (SU ^ 2 - ∑ F ∈ C, SF F ^ 2) := by
      have hinner : ∀ e : M.E,
          x (some e) * ∑ f : M.E, H (some e) (some f) * x (some f) =
            if e ∈ U then (a.factorial : K) * x (some e) * (SU - SF (cl e)) else 0 := fun e ↦ by
        by_cases heU : e ∈ U
        · simp only [heU, ↓reduceIte]
          have hf_congr : ∀ f : M.E, H (some e) (some f) * x (some f) =
              (if f ∈ U then (a.factorial : K) * x (some f) else 0) -
                (if f ∈ U ∧ cl f = cl e then (a.factorial : K) * x (some f) else 0) := fun f ↦ by
            rw [hH_ss e f]
            by_cases hfU : f ∈ U
            · by_cases hcl : cl e = cl f
              · simp [hfU, hcl]
              · simp [heU, hfU, hcl, Ne.symm hcl]
            · simp [hfU]
          simp_rw [hf_congr, Finset.sum_sub_distrib, ← Finset.sum_filter]
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
            show Finset.univ.filter (fun f : M.E ↦ f ∈ U ∧ cl f = cl e) =
              U.filter (fun f : M.E ↦ cl f = cl e) by ext f; simp [and_comm],
            ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp only [SU, SF]; ring
        · simp only [heU, ↓reduceIte]
          have hzero : ∀ f : M.E, H (some e) (some f) * x (some f) = 0 := fun f ↦ by
            have hnotU : ¬ (e ∈ U ∧ f ∈ U ∧ cl e ≠ cl f) := fun h ↦ heU h.1
            rw [hH_ss e f]; simp only [hnotU, ↓reduceIte, zero_mul]
          rw [Finset.sum_congr rfl (fun f _ ↦ hzero f), Finset.sum_const_zero, mul_zero]
      simp_rw [hinner, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsplit : ∑ e ∈ U, (a.factorial : K) * x (some e) * (SU - SF (cl e)) =
          (a.factorial : K) * SU * SU -
            (a.factorial : K) * ∑ e ∈ U, x (some e) * SF (cl e) := by
        have h1 : ∀ e ∈ U, (a.factorial : K) * x (some e) * (SU - SF (cl e)) =
            (a.factorial : K) * SU * x (some e) - (a.factorial : K) * (x (some e) * SF (cl e)) :=
          fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hfib : ∑ e ∈ U, x (some e) * SF (cl e) = ∑ F ∈ C, SF F ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := cl)
          (fun e he ↦ Finset.mem_image_of_mem cl he)]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        have hcongr : ∀ e ∈ U.filter (fun e ↦ cl e = F), x (some e) * SF (cl e) =
            x (some e) * SF F := fun e he ↦ by
          rw [(Finset.mem_filter.mp he).2]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, sq]
      rw [hsplit, hfib]; ring
    have hQ : H.toQuadraticForm' x =
        (a.factorial : K) * (((a + 2 : ℕ) : K) * x0 ^ 2 - ∑ F ∈ C, SF F ^ 2) := by
      rw [Matrix.toQuadraticForm'_apply, dotProduct, Fintype.sum_option]
      simp_rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
      rw [hH_nn, hns_sum]
      have hmid : ∑ e : M.E, x (some e) * (H (some e) none * x0 +
          ∑ f : M.E, H (some e) (some f) * x (some f)) =
          (∑ e : M.E, x (some e) * (H (some e) none * x0)) +
            ∑ e : M.E, x (some e) * ∑ f : M.E, H (some e) (some f) * x (some f) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hmid, hsn_sum, hss_sum, factorial_add_two, factorial_add_one, hSU]
      dsimp only [x0]; push_cast; ring
    have hcard_le : C.card ≤ a + 2 := by
      let A : Finset M.E := Finset.univ.filter fun e : M.E ↦ α0 (some e) ≠ 0
      have hdisj : Disjoint U A := Finset.disjoint_left.mpr fun e heU heA ↦ by
        have he_nS := ((contract_isNonloop_iff_indep hS).mp (Finset.mem_filter.mp heU).2).1
        exact he_nS ((hmem_S_iff e).mpr (Finset.mem_filter.mp heA).2)
      have hU_A_le : U.card + A.card ≤ Fintype.card M.E := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hA_card : A.card = ∑ e : M.E, α0 (some e) := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have := hα_le e
        by_cases h : α0 (some e) = 0
        · simp [h]
        · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; omega
      have hcardE : Fintype.card M.E = M.E.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hsum_deg : a + (∑ e : M.E, α0 (some e)) + 2 = M.E.ncard := by
        rw [Finsupp.sum_fintype α0 _ (fun _ ↦ rfl), Fintype.sum_option] at hα0
        exact hα0
      have hU_le : U.card ≤ a + 2 := by omega
      exact (Finset.card_image_le (f := cl)).trans hU_le
    have hsum_SF : ∑ F ∈ C, SF F = SU :=
      Finset.sum_fiberwise_of_maps_to (fun e he ↦ Finset.mem_image_of_mem cl he)
        (fun e ↦ x (some e))
    have hcs := sq_sum_le_card_mul_sum_sq (s := C) (f := SF)
    rw [hsum_SF, hSU] at hcs
    have ha2_pos : (0 : K) < ((a + 2 : ℕ) : K) := by positivity
    have hcs2 : ((a + 2 : ℕ) : K) * (((a + 2 : ℕ) : K) * x0 ^ 2) ≤
        ((a + 2 : ℕ) : K) * ∑ F ∈ C, SF F ^ 2 := by
      have hcardK : (C.card : K) ≤ ((a + 2 : ℕ) : K) := Nat.cast_le.mpr hcard_le
      have hsq_nn : 0 ≤ ∑ F ∈ C, SF F ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hcardK hsq_nn
      calc ((a + 2 : ℕ) : K) * (((a + 2 : ℕ) : K) * x0 ^ 2)
          = (-(((a + 2 : ℕ) : K) * x0)) ^ 2 := by ring
        _ ≤ (C.card : K) * ∑ F ∈ C, SF F ^ 2 := hcs
        _ ≤ ((a + 2 : ℕ) : K) * ∑ F ∈ C, SF F ^ 2 := hmul
    have hle_sum : ((a + 2 : ℕ) : K) * x0 ^ 2 ≤ ∑ F ∈ C, SF F ^ 2 :=
      le_of_mul_le_mul_left hcs2 ha2_pos
    rw [hQ]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hle_sum)
  · have hH0 : H = 0 := by
      ext i j
      let β : Option M.E →₀ ℕ := α0 + Finsupp.single i 1 + Finsupp.single j 1
      have hnot : ¬ (M.Indep (Subtype.val '' {e : M.E | β (some e) ≠ 0}) ∧
          (∀ e : M.E, β (some e) ≤ 1) ∧ β.degree = M.E.ncard) := by
        rintro ⟨hInd, hle, _⟩
        apply hvalid; refine ⟨fun e ↦ ?_, hInd.subset ?_⟩
        · have := hle e; simp only [β, Finsupp.add_apply] at this; omega
        · rintro _ ⟨e, he, rfl⟩
          refine ⟨e, ?_, rfl⟩
          simp only [Set.mem_ofPred_eq, ne_eq] at he ⊢
          have hβe : β (some e) = α0 (some e) + Finsupp.single i 1 (some e) +
              Finsupp.single j 1 (some e) := by simp [β]
          omega
      rw [show H i j = (M.indepHomogPoly K).coeff β * (β.prod fun _ k ↦ (k.factorial : K)) from
          scalarHessian_iterPDeriv_apply _ α0 i j,
        coeff_indepHomogPoly_eq_zero hnot, zero_mul, Matrix.zero_apply]
    change H.HasLorentzianSignature
    rw [hH0, Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker]
    exact ⟨0, fun x _ ↦ by simp [Matrix.toQuadraticForm'_apply]⟩

/-- **Lorentzianity of the Homogenized Independence Polynomial** (Brändén–Huh 2020;
Anari–Liu–Oveis Gharan–Vinzant 2019): over any linearly ordered field `K`, `M.indepHomogPoly K` is
Lorentzian of degree `M.E.ncard`. -/
theorem isLorentzian_indepHomogPoly (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type*} (M : Matroid α) [M.Finite] [Fintype M.E] :
    (M.indepHomogPoly K).IsLorentzian M.E.ncard :=
  ⟨hasLorentzianQuadDerivs_indepHomogPoly M, isMConvex_support_indepHomogPoly K M⟩

/-- **Lorentzianity of the Bivariate Independent-Set Polynomial**: for every finite matroid `M`,
the bivariate homogenization of `k ↦ (M.indepCount k : ℝ)` of degree `M.E.ncard` is Lorentzian. -/
theorem isLorentzian_bivarHomogenize_indepCount {α : Type*} (M : Matroid α) [M.Finite] :
    (bivarHomogenize M.E.ncard
      (fun k : Fin (M.E.ncard + 1) ↦ (M.indepCount k.1 : ℝ))).IsLorentzian M.E.ncard := by
  let _ : Fintype M.E := M.ground_finite.fintype
  rw [← rename_indepHomogPoly_eq_bivarHomogenize ℝ M]
  exact (isLorentzian_indepHomogPoly ℝ M).rename (Option.elim' (1 : Fin 2) fun _ ↦ 0)

/-- **Mason's Strongest Conjecture** (Brändén–Huh 2020; Anari–Liu–Oveis Gharan–Vinzant 2019):
for every finite matroid `M`, the independent-set count sequence `(I_0(M), …, I_{|E|}(M))` is
ultra-log-concave of order `|E(M)|`. -/
theorem isUltraLogConcaveFin_indepCount_orderGround {α : Type*} (M : Matroid α) [M.Finite] :
    IsUltraLogConcaveFin (fun k : Fin (M.E.ncard + 1) ↦ (M.indepCount k.1 : ℝ)) :=
  (hasLorentzianQuadDerivs_bivarHomogenize_iff (fun _ ↦ Nat.cast_nonneg _)).mp
    (isLorentzian_bivarHomogenize_indepCount M).hasLorentzianQuadDerivs

/-- Natural-number binomial form of **Mason's Strongest Conjecture**: for `k + 2 ≤ M.E.ncard`,
`C(|E|, k + 1)^2 * I_k(M) * I_{k + 2}(M) ≤ C(|E|, k) * C(|E|, k + 2) * I_{k + 1}(M)^2`. -/
theorem indepCount_ultraLogConcave_nat {α : Type*} (M : Matroid α) [M.Finite] {k : ℕ}
    (hk : k + 2 ≤ M.E.ncard) :
    M.E.ncard.choose (k + 1) ^ 2 * (M.indepCount k * M.indepCount (k + 2)) ≤
      M.E.ncard.choose k * M.E.ncard.choose (k + 2) * M.indepCount (k + 1) ^ 2 := by
  have h := isUltraLogConcaveFin_indepCount_orderGround M k hk
  dsimp only at h
  exact_mod_cast h

/-- Cleared-denominator natural-number form of **Mason's Strongest Conjecture**: for
`k + 2 ≤ M.E.ncard`,
`(k + 2) * (|E| - k) * I_k(M) * I_{k + 2}(M) ≤ (k + 1) * (|E| - k - 1) * I_{k + 1}(M)^2`. -/
theorem indepCount_ultraLogConcave_cleared_nat {α : Type*} (M : Matroid α) [M.Finite] {k : ℕ}
    (hk : k + 2 ≤ M.E.ncard) :
    (k + 2) * (M.E.ncard - k) * (M.indepCount k * M.indepCount (k + 2)) ≤
      (k + 1) * (M.E.ncard - k - 1) * M.indepCount (k + 1) ^ 2 := by
  have h :=
    isUltraLogConcaveFin_iff_cleared.mp (isUltraLogConcaveFin_indepCount_orderGround M) k hk
  dsimp only at h
  exact_mod_cast h

/-- **Mason's Middle Conjecture**: for every finite matroid `M` and every `k : ℕ`,
`(k + 2) * I_k(M) * I_{k + 2}(M) ≤ (k + 1) * I_{k + 1}(M)^2`. -/
theorem indepCount_middle_ultraLogConcave_nat {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    (k + 2) * (M.indepCount k * M.indepCount (k + 2)) ≤ (k + 1) * M.indepCount (k + 1) ^ 2 := by
  by_cases hk : k + 2 ≤ M.E.ncard
  · have hcl := indepCount_ultraLogConcave_cleared_nat M hk
    have hstep : (M.E.ncard - k) * ((k + 2) * (M.indepCount k * M.indepCount (k + 2))) ≤
        (M.E.ncard - k) * ((k + 1) * M.indepCount (k + 1) ^ 2) := by
      calc (M.E.ncard - k) * ((k + 2) * (M.indepCount k * M.indepCount (k + 2)))
          = (k + 2) * (M.E.ncard - k) * (M.indepCount k * M.indepCount (k + 2)) := by ring
        _ ≤ (k + 1) * (M.E.ncard - k - 1) * M.indepCount (k + 1) ^ 2 := hcl
        _ ≤ (k + 1) * (M.E.ncard - k) * M.indepCount (k + 1) ^ 2 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = (M.E.ncard - k) * ((k + 1) * M.indepCount (k + 1) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by omega)
  · rw [indepCount_eq_zero_of_ncard_lt M (k := k + 2) (by omega), mul_zero, mul_zero]
    exact Nat.zero_le _

/-- Factorial-scaled form of **Mason's Middle Conjecture**: `k ↦ k! * I_k(M)` is log-concave on
`Fin (M.rank + 1)`. -/
theorem isLogConcaveFin_factorial_mul_indepCount {α : Type*} (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun k : Fin (M.rank + 1) ↦ k.1.factorial * M.indepCount k.1) := by
  intro k _
  dsimp only
  have hmid := indepCount_middle_ultraLogConcave_nat M k
  have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfac2 : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
    rw [Nat.factorial_succ (k + 1), hfac1]
  rw [hfac1, hfac2]
  calc k.factorial * M.indepCount k * ((k + 2) * ((k + 1) * k.factorial) * M.indepCount (k + 2))
      = k.factorial ^ 2 * (k + 1) * ((k + 2) * (M.indepCount k * M.indepCount (k + 2))) := by ring
    _ ≤ k.factorial ^ 2 * (k + 1) * ((k + 1) * M.indepCount (k + 1) ^ 2) :=
        Nat.mul_le_mul_left _ hmid
    _ = ((k + 1) * k.factorial * M.indepCount (k + 1)) ^ 2 := by ring

/-- **Exponential-Normalized Log-Concavity of Independent-Set Counts**: `k ↦ I_k(M) / k!` is
log-concave on `Fin (M.rank + 1)` over `ℝ`. -/
theorem isLogConcaveFin_indepCount_div_factorial_rank {α : Type*} (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun k : Fin (M.rank + 1) ↦ (M.indepCount k.1 : ℝ) / (k.1.factorial : ℝ)) := by
  intro k _
  dsimp only
  have hmid : ((k + 2 : ℕ) : ℝ) * ((M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * (M.indepCount (k + 1) : ℝ) ^ 2 := by
    exact_mod_cast indepCount_middle_ultraLogConcave_nat M k
  have hstep : ((k + 1 : ℕ) : ℝ) * ((M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ)) ≤
      ((k + 2 : ℕ) : ℝ) * (M.indepCount (k + 1) : ℝ) ^ 2 := by
    have h1 : ((k + 1 : ℕ) : ℝ) * ((M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ)) ≤
        ((k + 2 : ℕ) : ℝ) * ((M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity)
    have h2 : ((k + 1 : ℕ) : ℝ) * (M.indepCount (k + 1) : ℝ) ^ 2 ≤
        ((k + 2 : ℕ) : ℝ) * (M.indepCount (k + 1) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity)
    exact (h1.trans hmid).trans h2
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfac2 : ((k + 2).factorial : ℝ) =
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast factorial_add_two k
  rw [hfac1, hfac2, div_mul_div_comm, div_pow, mul_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc (M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ) *
        (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2)
      = (k.factorial : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) * ((M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ))) := by ring
    _ ≤ (k.factorial : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) *
          (((k + 2 : ℕ) : ℝ) * (M.indepCount (k + 1) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (M.indepCount (k + 1) : ℝ) ^ 2 *
          ((k.factorial : ℝ) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) := by
        ring

/-- **Mason's Weak Conjecture via Lorentzian Polynomials**: `k ↦ M.indepCount k` is log-concave on
`Fin (M.rank + 1)`, proved directly from `indepCount_middle_ultraLogConcave_nat`. -/
theorem isLogConcaveFin_indepCount_of_lorentzian {α : Type*} (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun k : Fin (M.rank + 1) ↦ M.indepCount k.1) := by
  intro k _
  dsimp only
  have hmid := indepCount_middle_ultraLogConcave_nat M k
  have hle : (k + 1) * (M.indepCount k * M.indepCount (k + 2)) ≤
      (k + 2) * (M.indepCount k * M.indepCount (k + 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (hle.trans hmid) (Nat.succ_pos k)

/-- **Mason's Weak Log-Concavity (Natural-Number Inequality)**: for every finite matroid `M`
and `k ≥ 1`, `M.indepCount (k - 1) * M.indepCount (k + 1) ≤ M.indepCount k ^ 2`. -/
theorem indepCount_sq_ge_mul {α : Type*} (M : Matroid α) [M.Finite] {k : ℕ} (hk1 : 1 ≤ k) :
    M.indepCount (k - 1) * M.indepCount (k + 1) ≤ M.indepCount k ^ 2 := by
  have hmid := indepCount_middle_ultraLogConcave_nat M (k - 1)
  have hk_add : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hk_add2 : (k - 1) + 2 = k + 1 := by omega
  rw [hk_add, hk_add2] at hmid
  have hle : k * (M.indepCount (k - 1) * M.indepCount (k + 1)) ≤
      (k + 1) * (M.indepCount (k - 1) * M.indepCount (k + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (hle.trans hmid) hk1

end MasonConjecture

/-! ### 4. Non-Degenerate and Boundary Witnesses -/

section Witnesses

/-- Closed-form independent-set count of `unif r n`: `(unif r n).indepCount k = C(n, k)` for
`k ≤ r` and `0` otherwise. -/
theorem unif_indepCount (r n k : ℕ) :
    (unif r n).indepCount k = if k ≤ r then n.choose k else 0 := by
  rw [indepCount_def]
  by_cases hkr : k ≤ r
  · simp only [hkr, ↓reduceIte]
    let s : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
    have hset : {I : Set (Fin n) | (unif r n).Indep I ∧ I.ncard = k} =
        (fun t : Finset (Fin n) ↦ (t : Set (Fin n))) '' (s : Set (Finset (Fin n))) := by
      ext I
      simp only [Set.mem_ofPred_eq, unif_indep_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, s]
      constructor
      · rintro ⟨_, hcard⟩
        have hfin : I.Finite := Set.toFinite I
        refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
        rw [← Set.ncard_eq_toFinset_card I hfin]; exact hcard
      · rintro ⟨t, ht, rfl⟩
        rw [← (Finset.finite_toSet t).cast_ncard_eq, Set.ncard_coe_finset, ht]
        exact ⟨Nat.cast_le.mpr hkr, rfl⟩
    rw [hset, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · simp only [hkr, ↓reduceIte]
    have hzero : {I : Set (Fin n) | (unif r n).Indep I ∧ I.ncard = k} = ∅ := by
      ext I
      simp only [Set.mem_ofPred_eq, unif_indep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hcard
      rw [← (Set.toFinite I).cast_ncard_eq, hcard, Nat.cast_le] at hle
      exact hkr hle
    rw [hzero, Set.ncard_empty]

/-- Closed-form independent-set count of a finite free matroid `freeOn E`:
`(freeOn E).indepCount k = E.ncard.choose k`. -/
theorem freeOn_indepCount {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ) :
    (freeOn E).indepCount k = E.ncard.choose k := by
  rw [indepCount_def]
  let s : Finset (Finset α) := hE.toFinset.powersetCard k
  have hset : {I : Set α | (freeOn E).Indep I ∧ I.ncard = k} =
      (fun t : Finset α ↦ (t : Set α)) '' (s : Set (Finset α)) := by
    ext I
    simp only [Set.mem_ofPred_eq, freeOn_indep_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard, s]
    constructor
    · rintro ⟨hIE, hcard⟩
      have hfin : I.Finite := hE.subset hIE
      refine ⟨hfin.toFinset, ⟨fun x hx ↦ hE.mem_toFinset.mpr (hIE (hfin.mem_toFinset.mp hx)),
        ?_⟩, hfin.coe_toFinset⟩
      rw [← Set.ncard_eq_toFinset_card I hfin]; exact hcard
    · rintro ⟨t, ⟨htE, hcard⟩, rfl⟩
      refine ⟨fun x hx ↦ hE.mem_toFinset.mp (htE hx), ?_⟩
      rw [Set.ncard_coe_finset]; exact hcard
  rw [hset, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, Set.ncard_eq_toFinset_card E hE]

/-- Non-degenerate Chow Kähler and Mason ULC witness on `unif 3 4` (`rank = 3`, `|E| = 4`,
`I = (1, 4, 6, 4, 0)`). -/
theorem unif_three_four_chow_ulc_witness :
    (unif 3 4).rank = 3 ∧
    (unif 3 4).E.ncard = 4 ∧
    Module.finrank ℝ (chowPiece ℝ (unif 3 4) 0) = Module.finrank ℝ (chowPiece ℝ (unif 3 4) 2) ∧
    IsUnimodalFin (fun i : Fin 3 ↦ Module.finrank ℝ (chowPiece ℝ (unif 3 4) i.1)) ∧
    IsLogConcaveFin (fun i : Fin 3 ↦ (unif 3 4).reducedCharCoeff i.1) ∧
    IsUltraLogConcaveFin (fun k : Fin 5 ↦ ((unif 3 4).indepCount k.1 : ℝ)) ∧
    (unif 3 4).indepCount 0 = 1 ∧ (unif 3 4).indepCount 1 = 4 ∧
    (unif 3 4).indepCount 2 = 6 ∧ (unif 3 4).indepCount 3 = 4 ∧
    (unif 3 4).indepCount 4 = 0 := by
  have hr : (unif 3 4).rank = 3 := by rw [unif_rank_eq]; decide
  have hE : (unif 3 4).E.ncard = 4 := by rw [unif_ground, Set.ncard_univ, Nat.card_fin]
  have hL : (unif 3 4).Loopless := unif_loopless_iff.mpr (Or.inr (by decide))
  have hKP := chowRing_kahlerPackage (unif 3 4) hr
  have hulc := isUltraLogConcaveFin_indepCount_orderGround (unif 3 4)
  rw [hE] at hulc
  refine ⟨hr, hE, hKP.finrank_symm (by omega), hKP.isUnimodalFin_finrank,
    isLogConcaveFin_reducedCharCoeff_of_hasChowKahlerPackage hKP, hulc, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [unif_indepCount]; decide)

/-- Boolean equality attainment witness on `freeOn (Set.univ : Set (Fin 4))` (`U_{4,4}`):
Mason's ultra-log-concavity inequality holds with exact equality at every `k ≤ 2`. -/
theorem freeOn_fin4_mason_equality :
    let M : Matroid (Fin 4) := freeOn Set.univ
    M.E.ncard = 4 ∧ M.rank = 4 ∧
    (∀ k : ℕ, M.indepCount k = Nat.choose 4 k) ∧
    IsUltraLogConcaveFin (fun k : Fin 5 ↦ (M.indepCount k.1 : ℝ)) ∧
    ∀ (k : ℕ), k + 2 ≤ 4 →
      ((Nat.choose 4 (k + 1) : ℝ) ^ 2) * ((M.indepCount k : ℝ) * (M.indepCount (k + 2) : ℝ)) =
        (Nat.choose 4 k : ℝ) * (Nat.choose 4 (k + 2) : ℝ) *
          ((M.indepCount (k + 1) : ℝ) ^ 2) := by
  dsimp only
  have hE : (freeOn (Set.univ : Set (Fin 4))).E.ncard = 4 := by
    rw [freeOn_ground, Set.ncard_univ, Nat.card_fin]
  have hr : (freeOn (Set.univ : Set (Fin 4))).rank = 4 := by
    rw [← (by rw [unif_def, unifOn_eq_freeOn (by simp)] : unif 4 4 = freeOn Set.univ),
      unif_rank_eq]; decide
  have hcnt : ∀ k : ℕ, (freeOn (Set.univ : Set (Fin 4))).indepCount k = Nat.choose 4 k := by
    intro k
    rw [freeOn_indepCount (Set.finite_univ) k, Set.ncard_univ, Nat.card_fin]
  have hulc : IsUltraLogConcaveFin
      (fun k : Fin 5 ↦ ((freeOn (Set.univ : Set (Fin 4))).indepCount k.1 : ℝ)) := by
    have h := isUltraLogConcaveFin_indepCount_orderGround (freeOn (Set.univ : Set (Fin 4)))
    rwa [hE] at h
  refine ⟨hE, hr, hcnt, hulc, fun k _ ↦ ?_⟩
  rw [hcnt k, hcnt (k + 1), hcnt (k + 2)]
  ring

/-- Non-degenerate witness on `unif 2 4` (`rank = 2`, `|E| = 4`, `I = (1, 4, 6, 0, 0)`):
ultra-log-concavity holds at order `|E| = 4` and weak log-concavity holds on `Fin 3`. -/
theorem unif_two_four_mason_and_rank_witness :
    (unif 2 4).rank = 2 ∧
    (unif 2 4).E.ncard = 4 ∧
    (unif 2 4).indepCount 0 = 1 ∧ (unif 2 4).indepCount 1 = 4 ∧
    (unif 2 4).indepCount 2 = 6 ∧ (unif 2 4).indepCount 3 = 0 ∧
    (unif 2 4).indepCount 4 = 0 ∧
    IsUltraLogConcaveFin (fun k : Fin 5 ↦ ((unif 2 4).indepCount k.1 : ℝ)) ∧
    IsLogConcaveFin (fun k : Fin 3 ↦ (unif 2 4).indepCount k.1) := by
  have hr : (unif 2 4).rank = 2 := by rw [unif_rank_eq]; decide
  have hE : (unif 2 4).E.ncard = 4 := by rw [unif_ground, Set.ncard_univ, Nat.card_fin]
  have hulc := isUltraLogConcaveFin_indepCount_orderGround (unif 2 4)
  rw [hE] at hulc
  have hlc := isLogConcaveFin_indepCount_of_lorentzian (unif 2 4)
  rw [hr] at hlc
  refine ⟨hr, hE, ?_, ?_, ?_, ?_, ?_, hulc, hlc⟩ <;> (rw [unif_indepCount]; decide)

/-- Negative boundary witness: Mason's ultra-log-concavity holds at order `|E(M)|` rather than
order `M.rank`; on `unif 2 4` (`rank = 2`, `I = (1, 4, 6)`), order-`M.rank` ULC fails at `k = 0`
since `C(2, 1)^2 * 1 * 6 = 24 > 16 = C(2, 0) * C(2, 2) * 4^2`. -/
theorem not_isUltraLogConcaveFin_rank_unif_two_four :
    ¬ IsUltraLogConcaveFin
      (fun k : Fin ((unif 2 4).rank + 1) ↦ ((unif 2 4).indepCount k.1 : ℝ)) := by
  have hr : (unif 2 4).rank = 2 := by rw [unif_rank_eq]; decide
  intro h
  have h0 := h 0 (by omega)
  dsimp only at h0
  rw [hr, unif_indepCount, unif_indepCount, unif_indepCount] at h0
  norm_num [Nat.choose] at h0

/-- Loopless sharpness witness: `unif 0 1` fails `HasChowKahlerPackage 0` because element `0` is a
loop (`μ^0 = 0`, contradicting `deg(1) > 0` from the Kähler package). -/
theorem unif_zero_one_not_hasChowKahlerPackage :
    ¬ (unif 0 1).Loopless ∧ (unif 0 1).rank = 0 ∧ ¬ (unif 0 1).HasChowKahlerPackage 0 := by
  have hr : (unif 0 1).rank = 0 := by rw [unif_rank_eq]; decide
  have hloop : (unif 0 1).IsLoop 0 := unif_isLoop_iff.mpr rfl
  have hnotL : ¬ (unif 0 1).Loopless := fun hL ↦
    loopless_iff_forall_not_isLoop.mp hL 0 (Set.mem_univ 0) hloop
  refine ⟨hnotL, hr, ?_⟩
  rintro ⟨deg, ℓ, hℓ, hKP, _, hmix⟩
  have hvan : chowPiece ℝ (unif 0 1) (0 + 1) = ⊥ :=
    chowPiece_eq_bot_of_rank_eq_zero ℝ hr le_rfl
  let _ : Nontrivial (ChowRing ℝ (unif 0 1)) :=
    (chowRingAlgEquivOfRankLeOne ℝ (by omega : (unif 0 1).rank ≤ 1)).toEquiv.nontrivial_congr.mpr
      inferInstance
  have hpos := GradedAlgebra.deg_pow_pos_of_satisfiesKahlerPackage (chowPiece ℝ (unif 0 1)) 0
    hvan hKP
  have hmu0 : (unif 0 1).reducedCharCoeff 0 = 0 := by
    rw [reducedCharCoeff_def, reducedCharPoly_def, hloop.charPoly_eq_zero,
      Polynomial.zero_divByMonic, Polynomial.coeff_zero, mul_zero]
  have h0 := hmix 0 le_rfl
  rw [GradedAlgebra.mixedIntersection_apply, hmu0, Int.cast_zero] at h0
  rw [show (⟨ℓ ^ 0, GradedAlgebra.pow_mem_of_mem_one (chowPiece ℝ (unif 0 1)) hℓ 0⟩ :
      chowPiece ℝ (unif 0 1) 0) =
      ⟨bergmanBetaClass ℝ (unif 0 1) ^ (0 - 0) * bergmanAlphaClass ℝ (unif 0 1) ^ 0,
        GradedAlgebra.mixed_pow_mul_mem_top (chowPiece ℝ (unif 0 1)) 0
          (bergmanBetaClass_mem_chowPiece_one ℝ (unif 0 1))
          (bergmanAlphaClass_mem_chowPiece_one ℝ (unif 0 1)) le_rfl⟩ by ext; simp, h0] at hpos
  exact lt_irrefl 0 hpos

end Witnesses

end Matroid
