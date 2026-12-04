module

public import PaperLib.Probability.MarkovProcess.QuasiStationary.SubMarkov

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Order.Extension.Linear
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Pollett–van Doorn Quasi-Stationary Classification and Schneider's Theorem

Spectral radius identification, top right eigenvector support structure, Schneider's
distinguished-class right eigenvector theorem, and the Pollett–van Doorn bijection between maximal
communicating classes and quasi-stationary distributions (QSDs) for finite-state sub-Markov
matrices.

## Main declarations

* `PaperLib.Matrix.IsDistinguishedClass`, `PaperLib.Matrix.backwardBasin`,
  `PaperLib.Matrix.qsdOfMaximal`.
* `PaperLib.Matrix.exists_maximalClass_perronRoot_eq`,
  `PaperLib.Matrix.perronRoot_eq_sup_commClass`,
  `PaperLib.Matrix.exists_nonneg_mulVec_perronRoot`,
  `PaperLib.Matrix.exists_terminal_commClass_in_support`,
  `PaperLib.Matrix.reflReach_unique_top_maximalClass_of_mem_support`.
* `PaperLib.Matrix.IsDistinguishedClass.exists_right_eigenvector`,
  `PaperLib.Matrix.IsDistinguishedClass.eq_smul_of_support_subset_backwardBasin`.
* `PaperLib.Matrix.existsUnique_qsd_of_isMaximalClass`,
  `PaperLib.Matrix.isQuasiStationary_qsdOfMaximal`,
  `PaperLib.Matrix.existsUnique_maximalClass_of_isQuasiStationary`,
  `PaperLib.Matrix.setOf_isQuasiStationary_eq_range_qsdOfMaximal`,
  `PaperLib.Matrix.qsdOfMaximal_inj_of_isMaximalClass`.
* `PaperLib.Matrix.finTwoPollettWitness`, `PaperLib.Matrix.finThreeSchneiderSharpness`
  (+ `_properties`).

## References

* P. Collet, S. Martínez, and J. San Martín, *Quasi-Stationary Distributions: Markov Chains,
  Diffusions and Dynamical Systems*, Springer, 2012, doi:10.1007/978-3-642-33131-2.
* E. A. van Doorn and P. K. Pollett, *Quasi-stationary distributions for discrete-state models*,
  European J. Oper. Res. 230 (2013), 1–14, doi:10.1016/j.ejor.2013.01.032.
* H. Schneider, *The influence of the marked reduced graph of a nonnegative matrix on the Jordan
  form and on related properties: A survey*, Linear Algebra Appl. 84 (1986), 161–189,
  doi:10.1016/0024-3795(86)90313-7.
* U. G. Rothblum, *Algebraic eigenspaces of nonnegative matrices*, Linear Algebra Appl. 12 (1975),
  281–292, doi:10.1016/0024-3795(75)90050-6.
* J. N. Darroch and E. Seneta, *On quasi-stationary distributions in absorbing discrete-time
  finite Markov chains*, J. Appl. Probab. 2 (1965), 88–100, doi:10.1017/s0021900200031600.
-/

public section

open Filter Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open Matrix
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.Matrix

/-! ### 1. Distinguished Classes and Backward Basins -/

section Defs

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A subset `J ⊆ S` is a **distinguished class** of `P` (in Schneider's sense) if it is a
reflexive communicating class whose Perron root strictly exceeds the Perron root of every distinct
reflexive communicating class `K` reaching `J`. -/
@[expose] def IsDistinguishedClass (P : Matrix S S ℝ) (J : Set S) : Prop :=
  IsCommClass P J ∧ ∀ K : Set S, IsCommClass P K → K ≠ J →
    (∃ i ∈ K, ∃ j ∈ J, ReflReach P i j) →
    ∀ [Fintype J] [Fintype K], perronRoot (P.submatrixClass K) < perronRoot (P.submatrixClass J)

theorem isDistinguishedClass_def (P : Matrix S S ℝ) (J : Set S) :
    IsDistinguishedClass P J ↔ IsCommClass P J ∧ ∀ K : Set S, IsCommClass P K → K ≠ J →
      (∃ i ∈ K, ∃ j ∈ J, ReflReach P i j) → ∀ [Fintype J] [Fintype K],
        perronRoot (P.submatrixClass K) < perronRoot (P.submatrixClass J) := by rfl

/-- Given `[Fintype J]`, `J` is a distinguished class of `P` iff `IsCommClass P J` and every
distinct reflexive communicating class `K` reaching `J` has strictly smaller Perron root. -/
@[simp, grind =] theorem isDistinguishedClass_iff_of_fintype (P : Matrix S S ℝ) (J : Set S)
    [Fintype J] :
    IsDistinguishedClass P J ↔ IsCommClass P J ∧ ∀ K : Set S, IsCommClass P K → K ≠ J →
      (∃ i ∈ K, ∃ j ∈ J, ReflReach P i j) → ∀ [Fintype K],
        perronRoot (P.submatrixClass K) < perronRoot (P.submatrixClass J) := by
  rw [isDistinguishedClass_def]
  refine and_congr_right fun _ ↦ forall₄_congr fun K _ _ _ ↦ ⟨fun h _ ↦ h, fun h _ _ ↦ ?_⟩
  convert h

/-- The **backward basin** of `J ⊆ S` under `P`: all states reflexively reaching `J`. -/
@[expose] def backwardBasin (P : Matrix S S ℝ) (J : Set S) : Set S :=
  {i : S | ∃ j ∈ J, ReflReach P i j}

theorem backwardBasin_def (P : Matrix S S ℝ) (J : Set S) :
    backwardBasin P J = {i : S | ∃ j ∈ J, ReflReach P i j} := by rfl

@[grind =] theorem mem_backwardBasin_iff (P : Matrix S S ℝ) (J : Set S) (i : S) :
    i ∈ backwardBasin P J ↔ ∃ j ∈ J, ReflReach P i j := by rfl

/-- Every set `J` is contained in its backward basin `backwardBasin P J`. -/
theorem subset_backwardBasin (P : Matrix S S ℝ) (J : Set S) : J ⊆ backwardBasin P J :=
  fun i hi ↦ (mem_backwardBasin_iff P J i).mpr ⟨i, hi, ReflReach.refl P i⟩

end Defs

/-! ### Private Helpers: Submatrix Sums, Transposes, and Irreducibility -/

section PrivateHelpers

private lemma sum_subtype_eq_sum_filter {S : Type*} [Fintype S] (C : Set S) [Fintype C]
    [DecidablePred (· ∈ C)] (f : S → ℝ) :
    ∑ y : C, f y.1 = ∑ y ∈ Finset.univ.filter (· ∈ C), f y := by
  rw [show ∑ y : C, f y.1 =
      ∑ y ∈ (Finset.univ : Finset C).map ⟨Subtype.val, Subtype.coe_injective⟩, f y by
    rw [Finset.sum_map]; rfl]
  exact Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl

private lemma mulVec_submatrixClass_eq_of_zero {S : Type*} [Fintype S] (P : Matrix S S ℝ)
    (B : Set S) [Fintype B] (f : S → ℝ) (hzero : ∀ x ∈ B, ∀ y ∉ B, P x y * f y = 0) :
    P.submatrixClass B *ᵥ (fun y : B ↦ f y.1) = fun x : B ↦ (P *ᵥ f) x.1 := by
  classical
  ext x; simp only [mulVec, dotProduct, submatrixClass_apply]
  rw [sum_subtype_eq_sum_filter B (fun y ↦ P x.1 y * f y)]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦
    hzero x.1 x.2 y fun hyB ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyB⟩)

private lemma mulVec_eq_submatrixClass_add_filter {S : Type*} [Fintype S] (P : Matrix S S ℝ)
    {A C : Set S} [Fintype C] [DecidablePred (fun y : S ↦ y ∈ A ∧ y ∉ C)]
    (f : S → ℝ) (hf_out : ∀ y ∉ A, f y = 0) (x : C) :
    (P *ᵥ f) x.1 = (P.submatrixClass C *ᵥ (fun y : C ↦ f y.1)) x +
      ∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ A ∧ y ∉ C), P x.1 y * f y := by
  classical
  simp only [mulVec, dotProduct, submatrixClass_apply]
  rw [sum_subtype_eq_sum_filter C (fun y ↦ P x.1 y * f y),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]; congr 1
  refine (Finset.sum_subset (fun y hy ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩) fun y hy1 hy2 ↦ ?_).symm
  rw [hf_out y (fun h ↦ hy2 (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hy1).2⟩)), mul_zero]

private lemma perronRoot_transpose {S : Type*} [Fintype S] (A : Matrix S S ℝ) :
    perronRoot Aᵀ = perronRoot A := by
  classical
  let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix S S ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    show Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ by ext i j; rfl, Matrix.spectrum_transpose]

private lemma perronRoot_submatrixClass_transpose {S : Type*} (P : Matrix S S ℝ) (K : Set S)
    [Fintype K] : perronRoot (Pᵀ.submatrixClass K) = perronRoot (P.submatrixClass K) := by
  rw [show Pᵀ.submatrixClass K = (P.submatrixClass K)ᵀ from rfl, perronRoot_transpose]

private lemma perronRoot_eq_of_commClass_pos_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {B : Set S} (hB : IsCommClass P B) [Fintype B]
    {ρ : ℝ} (hρ : 0 < ρ) {u : B → ℝ} (hu : ∀ x : B, 0 < u x)
    (heig : P.submatrixClass B *ᵥ u = ρ • u) :
    perronRoot (P.submatrixClass B) = ρ := by
  obtain ⟨b₀, hb₀B⟩ := hB.1
  have _ : Nonempty B := ⟨⟨b₀, hb₀B⟩⟩
  have hcomm : P.IsCommunicatingClass B := by
    by_cases hn : Nontrivial B
    · exact hB.isCommunicatingClass_of_nontrivial hP hn
    · rw [not_nontrivial_iff_subsingleton] at hn
      have h1 := congrFun heig ⟨b₀, hb₀B⟩
      have huniv : (Finset.univ : Finset B) = {⟨b₀, hb₀B⟩} := by
        ext b; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim b _),
          fun _ ↦ Finset.mem_univ b⟩
      simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
        Pi.smul_apply, smul_eq_mul] at h1
      refine hB.isCommunicatingClass_of_hasAccess hP hb₀B
        (hasAccess_of_pos (lt_of_le_of_ne (hP b₀ b₀) fun h0 ↦ ?_))
      rw [← h0, zero_mul] at h1
      exact (mul_pos hρ (hu ⟨b₀, hb₀B⟩)).ne h1
  exact perronRoot_eq_of_isIrreducible_mulVec (Matrix.isIrreducible_submatrixClass hP hcomm)
    hρ.le hu heig

end PrivateHelpers

/-! ### 2. Spectral Radius Identification and Top Right Eigenvector Support Structure -/

section PerronAndSupport

variable {S : Type*} [Fintype S] [DecidableEq S]

private noncomputable def commClassSetoid {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    Setoid S := ⟨ReflCommunicates P, reflCommunicates_equivalence hP⟩

private noncomputable def commClassPoset {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) : Type _ :=
  Quotient (commClassSetoid hP)

private noncomputable instance instPartialOrderCommClassPoset {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) : PartialOrder (commClassPoset hP) where
  le := Quotient.lift₂ (fun i j ↦ ReflReach P i j) fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ (ha.2.trans hP h).trans hP hb.1, fun h ↦ (ha.1.trans hP h).trans hP hb.2⟩
  le_refl x := Quotient.inductionOn x fun i ↦ ReflReach.refl P i
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 ↦ h1.trans hP h2
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h1 h2 ↦
    Quotient.sound (s := commClassSetoid hP) ⟨h1, h2⟩

private lemma perronRoot_le_exists_commClass [Nonempty S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    ∃ J : Set S, IsCommClass P J ∧
      ∀ [Fintype J], P.perronRoot ≤ perronRoot (P.submatrixClass J) := by
  classical
  let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix S S ℂ) := Matrix.linftyOpNormedAlgebra
  let M : Matrix S S ℂ := P.map Complex.ofReal
  let b : S → LinearExtension (commClassPoset hP) := fun i ↦
    toLinearExtension (α := commClassPoset hP) (Quotient.mk (commClassSetoid hP) i)
  have hbt : M.BlockTriangular b := fun i j hlt ↦ by
    change (P i j : ℂ) = 0; suffices P i j = 0 by simp [this]
    by_contra hne
    exact not_lt_of_ge ((toLinearExtension (α := commClassPoset hP)).monotone
      (reflReach_of_pos (lt_of_le_of_ne (hP i j) (Ne.symm hne)))) hlt
  obtain ⟨z, hz_spec, hz_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius M
  have hroot : M.charpoly.IsRoot z := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz_spec
  rw [hbt.charpoly, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨a, ha_mem, ha_eval⟩ := hroot
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp ha_mem
  let J : Set S := commClass P i₀
  let hequiv : {x : S // b x = b i₀} ≃ J := Equiv.subtypeEquivRight fun x ↦
    ⟨fun hbx ↦ (Quotient.eq (r := commClassSetoid hP)).mp (Eq.symm hbx),
      fun hxJ ↦ Quotient.sound (s := commClassSetoid hP) hxJ.symm⟩
  refine ⟨J, isCommClass_commClass hP i₀, fun {_} ↦ ?_⟩
  let _ : NormedRing (Matrix J J ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix J J ℂ) := Matrix.linftyOpNormedAlgebra
  have hreind : Matrix.reindex hequiv hequiv (M.toSquareBlock b (b i₀)) =
      (P.submatrixClass J).map Complex.ofReal := by
    ext x y; rfl
  have hz_memJ : z ∈ spectrum ℂ ((P.submatrixClass J).map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by rwa [← hreind, Matrix.charpoly_reindex])
  have hle_rad : spectralRadius ℂ M ≤
      spectralRadius ℂ ((P.submatrixClass J).map Complex.ofReal) := by
    rw [← hz_norm, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ ((P.submatrixClass J).map Complex.ofReal)) ↦
      (‖k‖₊ : ℝ≥0∞)) z hz_memJ
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot P,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot (P.submatrixClass J)] at hle_rad
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg _)).mp hle_rad

/-- On a nonempty finite state space, the Perron root of a sub-Markov matrix `P` is strictly
positive and is attained at some maximal class `K`. -/
theorem exists_maximalClass_perronRoot_eq [Nonempty S] {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    0 < P.perronRoot ∧ ∃ K : Set S, IsMaximalClass P K ∧
      ∀ [Fintype K], perronRoot (P.submatrixClass K) = P.perronRoot := by
  classical
  obtain ⟨J, hJ, hle⟩ := perronRoot_le_exists_commClass hP.nonneg
  have _ : Fintype J := Fintype.ofFinite J
  obtain ⟨K, hKmax, _, hJK⟩ := exists_maximal_accessible_perronRoot_ge hP.nonneg hJ
  have hKeq : ∀ [Fintype K], perronRoot (P.submatrixClass K) = P.perronRoot := fun {_} ↦
    le_antisymm (perronRoot_submatrixClass_le hP.nonneg K) (hle.trans hJK)
  have _ : Fintype K := Fintype.ofFinite K
  have hKeq₀ : perronRoot (P.submatrixClass K) = P.perronRoot := hKeq
  exact ⟨hKeq₀ ▸ hKmax.perronRoot_pos hP, K, hKmax, fun {_} ↦ hKeq⟩

/-- On a nonempty finite state space, `P.perronRoot` equals the maximum of
`perronRoot (P.submatrixClass J)` over all reflexive communicating classes `J`. -/
theorem perronRoot_eq_sup_commClass [Nonempty S] {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    (∀ J : Set S, IsCommClass P J → ∀ [Fintype J], perronRoot (P.submatrixClass J) ≤ P.perronRoot) ∧
      ∃ K : Set S, IsMaximalClass P K ∧
        ∀ [Fintype K], perronRoot (P.submatrixClass K) = P.perronRoot :=
  ⟨fun J _ _ ↦ perronRoot_submatrixClass_le hP.nonneg J, (exists_maximalClass_perronRoot_eq hP).2⟩

end PerronAndSupport

section TopEigenvectorOrthogonality

/-- Every sub-Markov matrix `P` on a nonempty finite state space admits a nonzero nonnegative
right eigenvector for `P.perronRoot`. -/
theorem exists_nonneg_mulVec_perronRoot {S : Type*} [Fintype S] [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    ∃ h : S → ℝ, (∀ i, 0 ≤ h i) ∧ (∃ i, 0 < h i) ∧ P *ᵥ h = P.perronRoot • h := by
  obtain ⟨r, hr, hrad, h, hh_nn, hh_ne, hPh⟩ := exists_mulVec_eq_smul_of_nonneg hP.nonneg
  have hr_eq : r = P.perronRoot := by
    have h1 := spectralRadius_map_ofReal_eq_ofReal_perronRoot P; rw [hrad] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (perronRoot_nonneg P) hr).mp h1).symm
  subst hr_eq; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hh_ne
  exact ⟨h, hh_nn, ⟨i₀, lt_of_le_of_ne (hh_nn i₀) (Ne.symm hi₀)⟩, hPh⟩

/-- Orthogonality between a nonnegative right `P.perronRoot`-eigenvector `h` and any nonnegative
left `ρ`-eigenvector `ν` with `ρ ≠ P.perronRoot`: `ν ⬝ᵥ h = 0` and `ν` vanishes on `{i | 0 < h i}`.
-/
theorem dotProduct_eq_zero_and_support_disjoint_of_vecMul_ne {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} {h ν : S → ℝ} (hh : ∀ i, 0 ≤ h i) (hPh : P *ᵥ h = P.perronRoot • h)
    (hν : ∀ i, 0 ≤ ν i) {ρ : ℝ} (hνP : ν ᵥ* P = ρ • ν) (hne : ρ ≠ P.perronRoot) :
    ν ⬝ᵥ h = 0 ∧ (∀ i ∈ {i : S | 0 < h i}, ν i = 0) ∧
      ∀ [DecidablePred (· ∈ {i : S | 0 < h i})],
        ∑ i ∈ Finset.univ.filter (· ∈ {i : S | 0 < h i}), ν i = 0 := by
  have hpair : ρ * (ν ⬝ᵥ h) = P.perronRoot * (ν ⬝ᵥ h) := by
    have h1 := dotProduct_mulVec ν P h
    rw [hνP, hPh, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1; exact h1.symm
  have hdot : ν ⬝ᵥ h = 0 :=
    (mul_eq_zero.mp (by linear_combination hpair : (ρ - P.perronRoot) * (ν ⬝ᵥ h) = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  have hzero : ∀ i ∈ {i : S | 0 < h i}, ν i = 0 := fun i hi ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hν x) (hh x)).mp hdot i (Finset.mem_univ i))).resolve_right
        (Set.mem_ofPred_eq.mp hi).ne'
  exact ⟨hdot, hzero, fun {_} ↦ Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2⟩

end TopEigenvectorOrthogonality

section TopEigenvectorSupport

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For any nonnegative right `P.perronRoot`-eigenvector `h` of a nonnegative matrix `P`, the
complement of `{i | 0 < h i}` is closed under `P`, and every reflexive communicating class is
either contained in `{i | 0 < h i}` or disjoint from it. -/
theorem isClosedSet_compl_support_of_mulVec_perronRoot {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {h : S → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hPh : P *ᵥ h = P.perronRoot • h) :
    IsClosedSet P {i : S | 0 < h i}ᶜ ∧
      ∀ C : Set S, IsCommClass P C → C ⊆ {i : S | 0 < h i} ∨ Disjoint C {i : S | 0 < h i} := by
  set U : Set S := {i : S | 0 < h i}
  have hclosed : IsClosedSet P Uᶜ := (isClosedSet_iff_eq_zero hP _).mpr fun i hi j hj ↦ by
    have hhi : h i = 0 := le_antisymm (not_lt.mp hi) (hh i)
    have hrow : ∑ y : S, P i y * h y = 0 := by simpa [mulVec, dotProduct, hhi] using congrFun hPh i
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hP i y) (hh y)).mp hrow j (Finset.mem_univ j))).resolve_right (not_not.mp hj).ne'
  refine ⟨hclosed, fun C hC ↦ ?_⟩
  by_cases hsub : C ⊆ U
  · exact Or.inl hsub
  · obtain ⟨x, hxC, hxU⟩ := Set.not_subset.mp hsub
    exact Or.inr (Set.disjoint_left.mpr fun y hyC hyU ↦
      ((isClosedSet_iff P Uᶜ).mp hclosed x hxU y (hC.2.1 x hxC y hyC).1) hyU)

private lemma reflTransGen_in_support_of_reflReach {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {U : Set S} (hclosed : IsClosedSet P Uᶜ) {i j : S} (hj : j ∈ U) (hij : ReflReach P i j) :
    Relation.ReflTransGen (fun x y ↦ x ∈ U ∧ y ∈ U ∧ 0 < P x y) i j := by
  have hrt := (reflReach_iff_reflTransGen hP i j).mp hij
  induction hrt with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hbU : b ∈ U := by_contra fun hb_not ↦
      ((isClosedSet_iff P Uᶜ).mp hclosed b hb_not c (reflReach_of_pos hbc)) hj
    exact (ih hbU ((reflReach_iff_reflTransGen hP i b).mpr hab)).tail ⟨hbU, hj, hbc⟩

/-- From every `i` in the support `U = {i | 0 < h i}` of a nonnegative right `P.perronRoot`
eigenvector `h` of a sub-Markov matrix `P`, there is a finite `P`-path inside `U` to a terminal
communicating class `B ⊆ U` (reaching no distinct communicating class inside `U`), and every such
class `B` satisfies `perronRoot (P.submatrixClass B) = P.perronRoot` and `min_{x ∈ B} h x > 0`. -/
theorem exists_terminal_commClass_in_support [Nonempty S] {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {h : S → ℝ} (hh : ∀ i, 0 ≤ h i) (hPh : P *ᵥ h = P.perronRoot • h)
    {i : S} (hi : i ∈ {x : S | 0 < h x}) :
    let U := {x : S | 0 < h x}
    ∃ B : Set S, IsCommClass P B ∧ B ⊆ U ∧
      (∃ j ∈ B, Relation.ReflTransGen (fun x y ↦ x ∈ U ∧ y ∈ U ∧ 0 < P x y) i j) ∧
      (∀ C : Set S, IsCommClass P C → C ⊆ U → ¬ ClassStrictAccess P B C) ∧
      (∀ [Fintype B], perronRoot (P.submatrixClass B) = P.perronRoot) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ x ∈ B, m ≤ h x := by
  classical
  set U : Set S := {x : S | 0 < h x}
  obtain ⟨hclosed, hclass_union⟩ := isClosedSet_compl_support_of_mulVec_perronRoot hP.nonneg hh hPh
  have hρ_pos : 0 < P.perronRoot := (exists_maximalClass_perronRoot_eq hP).1
  let allSets : Finset (Set S) := Finset.image (fun K : Finset S ↦ (K : Set S)) Finset.univ
  have hmem_all (K : Set S) : K ∈ allSets :=
    Finset.mem_image.mpr ⟨K.toFinset, Finset.mem_univ _, Set.coe_toFinset K⟩
  let 𝒞 : Finset (Set S) := allSets.filter fun B ↦
    IsCommClass P B ∧ B ⊆ U ∧ ∃ j ∈ B, ReflReach P i j
  have hi_comm := isCommClass_commClass hP.nonneg i
  have hi_sub : commClass P i ⊆ U := (hclass_union _ hi_comm).resolve_right fun hd ↦
    Set.disjoint_left.mp hd (ReflCommunicates.refl P i) hi
  obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image 𝒞
    (fun B ↦ (accessibleClosure P B).toFinset.card)
    ⟨commClass P i, Finset.mem_filter.mpr ⟨hmem_all _, hi_comm, hi_sub,
      ⟨i, ReflCommunicates.refl P i, ReflReach.refl P i⟩⟩⟩
  obtain ⟨hB_comm, hB_sub, j₀, hj₀B, hij₀⟩ := (Finset.mem_filter.mp hB_mem).2
  have hB_term : ∀ C : Set S, IsCommClass P C → C ⊆ U → ¬ ClassStrictAccess P B C := by
    intro C hC_comm hC_sub ⟨hne, b₁, hb₁, c₁, hc₁, hbc⟩
    have hC_mem : C ∈ 𝒞 := Finset.mem_filter.mpr ⟨hmem_all C, hC_comm, hC_sub,
      ⟨c₁, hc₁, (hij₀.trans hP.nonneg (hB_comm.2.1 j₀ hj₀B b₁ hb₁).1).trans hP.nonneg hbc⟩⟩
    have hssub : (accessibleClosure P C).toFinset ⊂ (accessibleClosure P B).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b₁, Set.mem_toFinset.mpr (subset_accessibleClosure P B hb₁), fun hb₁C ↦ ?_⟩
        obtain ⟨c₂, hc₂, hc₂b₁⟩ := (mem_accessibleClosure_iff P C b₁).mp (Set.mem_toFinset.mp hb₁C)
        have hb₁c₂ := hbc.trans hP.nonneg (hC_comm.2.1 c₁ hc₁ c₂ hc₂).1
        exact hne (hB_comm.eq_of_mem_of_mem hC_comm hb₁
          (by_contra fun hnot ↦ hC_comm.2.2 c₂ hc₂ b₁ hnot ⟨hc₂b₁, hb₁c₂⟩))
      · intro z hz
        obtain ⟨c₂, hc₂, hc₂z⟩ := (mem_accessibleClosure_iff P C z).mp (Set.mem_toFinset.mp hz)
        exact Set.mem_toFinset.mpr ((mem_accessibleClosure_iff P B z).mpr
          ⟨b₁, hb₁, (hbc.trans hP.nonneg (hC_comm.2.1 c₁ hc₁ c₂ hc₂).1).trans hP.nonneg hc₂z⟩)
    exact (hB_min C hC_mem).not_gt (Finset.card_lt_card hssub)
  have hB_perron : ∀ [Fintype B], perronRoot (P.submatrixClass B) = P.perronRoot := fun {_} ↦ by
    refine perronRoot_eq_of_commClass_pos_mulVec hP.nonneg hB_comm hρ_pos
      (fun x : B ↦ hB_sub x.2) ?_
    rw [mulVec_submatrixClass_eq_of_zero P B h fun x hxB y hyB ↦ ?_]
    · ext x; exact congrFun hPh x.1
    · by_cases hPxy : P x y = 0
      · rw [hPxy, zero_mul]
      · by_cases hyU : y ∈ U
        · have hCy := isCommClass_commClass hP.nonneg y
          have hCy_sub := (hclass_union _ hCy).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (ReflCommunicates.refl P y) hyU
          exact absurd ⟨fun heq ↦ hyB (heq ▸ ReflCommunicates.refl P y), x, hxB, y,
            ReflCommunicates.refl P y,
            reflReach_of_pos (lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy))⟩
            (hB_term _ hCy hCy_sub)
        · rw [le_antisymm (not_lt.mp hyU) (hh y), mul_zero]
  have hB_fin_ne : B.toFinset.Nonempty := Set.toFinset_nonempty.mpr hB_comm.1
  exact ⟨B, hB_comm, hB_sub,
    ⟨j₀, hj₀B, reflTransGen_in_support_of_reflReach hP.nonneg hclosed (hB_sub hj₀B) hij₀⟩,
    hB_term, hB_perron, ⟨B.toFinset.inf' hB_fin_ne h,
      (Finset.lt_inf'_iff hB_fin_ne).mpr fun x hx ↦ hB_sub (Set.mem_toFinset.mp hx),
      fun x hx ↦ Finset.inf'_le h (Set.mem_toFinset.mpr hx)⟩⟩

/-- If `K` is the unique maximal class of `P` with Perron root `P.perronRoot`, then every state in
the support `{i | 0 < h i}` of a nonnegative right `P.perronRoot`-eigenvector `h` reaches `K`. -/
theorem reflReach_unique_top_maximalClass_of_mem_support [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsSubMarkov P) {h : S → ℝ} (hh : ∀ i, 0 ≤ h i) (hPh : P *ᵥ h = P.perronRoot • h)
    {K : Set S}
    (huniq : ∀ M : Set S, IsMaximalClass P M →
      (∀ [Fintype M], perronRoot (P.submatrixClass M) = P.perronRoot) → M = K)
    {i : S} (hi : i ∈ {x : S | 0 < h x}) :
    ∃ k ∈ K, ReflReach P i k := by
  classical
  obtain ⟨B, hB_comm, _, ⟨j, hjB, hpath⟩, _, hB_ρ, _⟩ :=
    exists_terminal_commClass_in_support hP hh hPh hi
  have hij : ReflReach P i j := (reflReach_iff_reflTransGen hP.nonneg i j).mpr
    (Relation.ReflTransGen.head_induction_on hpath Relation.ReflTransGen.refl
      fun hstep _ ih ↦ Relation.ReflTransGen.head hstep.2.2 ih)
  have _ : Fintype B := Fintype.ofFinite B
  obtain ⟨M, hM_max, ⟨b, hbB, m, hmM, hbm⟩, hBM_le⟩ :=
    exists_maximal_accessible_perronRoot_ge hP.nonneg hB_comm
  have hM_eq : M = K := huniq M hM_max fun {_} ↦
    le_antisymm (perronRoot_submatrixClass_le hP.nonneg M) (hB_ρ ▸ hBM_le)
  subst hM_eq
  exact ⟨m, hmM, (hij.trans hP.nonneg (hB_comm.2.1 j hjB b hbB).1).trans hP.nonneg hbm⟩

end TopEigenvectorSupport

/-! ### 3. Schneider's Distinguished-Class Right Eigenvector Theorem -/

section SchneiderDistinguished

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma resolvent_mulVec_pos_and_eq {T : Type*} [Fintype T] [DecidableEq T]
    {B : Matrix T T ℝ} (hB : ∀ i j, 0 ≤ B i j) (hreach : ∀ i j : T, ReflReach B i j)
    {μ : ℝ} (hμ : perronRoot B < μ) {u : T → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_pos : ∃ j : T, 0 < u j) :
    let R := (μ • (1 : Matrix T T ℝ) - B)⁻¹
    (∀ i : T, 0 < (R *ᵥ u) i) ∧ B *ᵥ (R *ᵥ u) + u = μ • (R *ᵥ u) := by
  set R := (μ • (1 : Matrix T T ℝ) - B)⁻¹
  have hμ_pos : 0 < μ := lt_of_le_of_lt (perronRoot_nonneg B) hμ
  obtain ⟨u_unit, hu_unit⟩ := isUnit_smul_one_sub_of_perronRoot_lt hμ
  have hR_left : (μ • (1 : Matrix T T ℝ) - B) * R = 1 := by
    rw [show R = (μ • (1 : Matrix T T ℝ) - B)⁻¹ from rfl,
      Matrix.inv_eq_right_inv (by rw [← hu_unit]; exact u_unit.mul_inv), ← hu_unit, u_unit.mul_inv]
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hu_pos
    obtain ⟨k, hk⟩ := hreach i j₀
    have hsum := hasSum_inv_smul_one_sub_apply hμ i j₀
    have hRij₀ : 0 < R i j₀ := by
      rw [show R i j₀ = (μ • (1 : Matrix T T ℝ) - B)⁻¹ i j₀ from rfl, ← hsum.tsum_eq]
      exact lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hμ_pos) (k + 1)) hk)
        (hsum.summable.le_tsum k fun n _ ↦
          mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) (n + 1)) (pow_apply_nonneg hB n i j₀))
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (inv_smul_one_sub_nonneg_of_perronRoot_lt hB hμ i j) (hu_nn j))
      ⟨j₀, Finset.mem_univ j₀, mul_pos hRij₀ hj₀⟩
  · have h1 : (μ • (1 : Matrix T T ℝ) - B) *ᵥ (R *ᵥ u) = u := by
      rw [mulVec_mulVec, hR_left, one_mulVec]
    rw [sub_mulVec, smul_mulVec, one_mulVec] at h1
    ext i; have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

private lemma backwardBasin_closed_compl {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (J : Set S) :
    ∀ i ∉ backwardBasin P J, ∀ j ∈ backwardBasin P J, P i j = 0 := by
  intro i hi j hj
  by_contra hne
  obtain ⟨k, hkJ, hjk⟩ := (mem_backwardBasin_iff P J j).mp hj
  exact hi ((mem_backwardBasin_iff P J i).mpr
    ⟨k, hkJ, (reflReach_of_pos (lt_of_le_of_ne (hP i j) (Ne.symm hne))).trans hP hjk⟩)

private lemma commClass_subset_backwardBasin {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J : Set S} {x : S} (hx : x ∈ backwardBasin P J) : commClass P x ⊆ backwardBasin P J := by
  intro z hz
  obtain ⟨j, hjJ, hxj⟩ := (mem_backwardBasin_iff P J x).mp hx
  exact (mem_backwardBasin_iff P J z).mpr ⟨j, hjJ, ((mem_commClass_iff P x z).mp hz).2.trans hP hxj⟩

private lemma submatrixClass_reflReach_of_isCommClass {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {C : Set S} (hC : IsCommClass P C) [Fintype C] (x y : C) :
    ReflReach (P.submatrixClass C) x y := by
  by_cases hxy : x = y
  · subst hxy; exact ReflReach.refl _ x
  · have hcomm := hC.isCommunicatingClass_of_nontrivial hP ⟨x, y, hxy⟩
    obtain ⟨m, _, hm⟩ := (hcomm.2.1 x.1 x.2 y.1 y.2).1
    exact ⟨m, by rwa [pow_submatrixClass_eq_of_isCommunicatingClass hP hcomm m x y]⟩

private lemma exists_step_from_commClass_in_basin {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J K : Set S} (hJ : IsCommClass P J) (hK : IsCommClass P K) (hKJ_ne : K ≠ J)
    (hK_sub : K ⊆ backwardBasin P J) :
    ∃ x ∈ K, ∃ y ∈ backwardBasin P J, y ∉ K ∧ 0 < P x y ∧
      ClassStrictAccess P K (commClass P y) := by
  obtain ⟨x₀, hx₀K⟩ := hK.1
  obtain ⟨j₀, hj₀J, hxj₀⟩ := (mem_backwardBasin_iff P J x₀).mp (hK_sub hx₀K)
  have hj₀_not_K : j₀ ∉ K := fun hj₀K ↦ hKJ_ne (hK.eq_of_mem_of_mem hJ hj₀K hj₀J)
  have hwalk : ∀ z, Relation.ReflTransGen P.supportDigraph.Adj x₀ z → z ∉ K → ReflReach P z j₀ →
      ∃ x ∈ K, ∃ y ∈ backwardBasin P J, y ∉ K ∧ 0 < P x y ∧
        ClassStrictAccess P K (commClass P y) := by
    intro z hxz
    induction hxz with
    | refl => intro hzK _; exact absurd hx₀K hzK
    | @tail b c _ hbc ih =>
      intro hcK hcj₀
      by_cases hbK : b ∈ K
      · exact ⟨b, hbK, c, (mem_backwardBasin_iff P J c).mpr ⟨j₀, hj₀J, hcj₀⟩, hcK, hbc,
          ⟨fun heq ↦ hcK (heq ▸ ReflCommunicates.refl P c), b, hbK, c,
            ReflCommunicates.refl P c, reflReach_of_pos hbc⟩⟩
      · exact ih hbK ((reflReach_of_pos hbc).trans hP hcj₀)
  exact hwalk j₀ ((reflReach_iff_reflTransGen hP x₀ j₀).mp hxj₀) hj₀_not_K (ReflReach.refl P j₀)

private lemma reach_depth_ssubset_in_basin {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J C D : Set S} (hC : IsCommClass P C) (hD : IsCommClass P D)
    (hCD : ClassStrictAccess P C D) (hD_sub : D ⊆ backwardBasin P J) :
    accessibleClosure P D ∩ backwardBasin P J ⊂ accessibleClosure P C ∩ backwardBasin P J := by
  have hcd_all := ((classStrictAccess_iff_forall hP hC hD).mp hCD).2
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun z ⟨⟨d₀, hd₀D, hdz⟩, hz_b⟩ ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨c₀, hc₀C⟩ := hC.1
    exact ⟨⟨c₀, hc₀C, (hcd_all c₀ hc₀C d₀ hd₀D).trans hP hdz⟩, hz_b⟩
  · obtain ⟨c₀, hc₀C⟩ := hC.1; obtain ⟨d₁, hd₁D⟩ := hD.1
    obtain ⟨j, hjJ, hdj⟩ := (mem_backwardBasin_iff P J d₁).mp (hD_sub hd₁D)
    have hc₀_in : c₀ ∈ accessibleClosure P D ∩ backwardBasin P J := by
      rw [heq]; exact ⟨subset_accessibleClosure P C hc₀C,
        (mem_backwardBasin_iff P J c₀).mpr ⟨j, hjJ, (hcd_all c₀ hc₀C d₁ hd₁D).trans hP hdj⟩⟩
    obtain ⟨⟨d₀, hd₀D, hdc⟩, _⟩ := hc₀_in
    exact hCD.1 (hC.eq_of_mem_of_mem hD hc₀C
      (by_contra fun hnot ↦ hD.2.2 d₀ hd₀D c₀ hnot ⟨hdc, hcd_all c₀ hc₀C d₀ hd₀D⟩))

private lemma basin_step_stays_in_J {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J : Set S} (hJ : IsCommClass P J) {x y : S} (hx : x ∈ J) (hy : y ∈ backwardBasin P J)
    (hxy : 0 < P x y) : y ∈ J := by
  obtain ⟨j₀, hj₀J, hyj₀⟩ := (mem_backwardBasin_iff P J y).mp hy
  by_contra hy_not
  exact hJ.2.2 x hx y hy_not ⟨reflReach_of_pos hxy, hyj₀.trans hP (hJ.2.1 j₀ hj₀J x hx).1⟩

private lemma singleton_of_distinguished_zero {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J : Set S} (hJ : IsCommClass P J) [Fintype J] (hρ0 : perronRoot (P.submatrixClass J) = 0)
    {i₀ : S} (hi₀J : i₀ ∈ J) : ∀ x ∈ J, x = i₀ := by
  intro x hxJ; by_contra hne
  have hirr := Matrix.isIrreducible_submatrixClass hP
    (hJ.isCommunicatingClass_of_nontrivial hP
      ⟨⟨x, hxJ⟩, ⟨i₀, hi₀J⟩, fun e ↦ hne (congrArg Subtype.val e)⟩)
  have _ : Nonempty J := ⟨⟨i₀, hi₀J⟩⟩
  linarith [perronRoot_pos_of_isIrreducible hirr]

/-- **Schneider's distinguished-class right eigenvector theorem (existence)**: for any entrywise
nonnegative matrix `P` and distinguished class `J`, there exists a nonnegative right eigenvector
`h` for `perronRoot (P.submatrixClass J)` whose strict positivity locus `{i | 0 < h i}` equals
`backwardBasin P J`. -/
theorem IsDistinguishedClass.exists_right_eigenvector {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {J : Set S} (hJ : IsDistinguishedClass P J) [Fintype J] :
    ∃ h : S → ℝ, (∀ i, 0 ≤ h i) ∧ {i : S | 0 < h i} = backwardBasin P J ∧
      P *ᵥ h = perronRoot (P.submatrixClass J) • h := by
  classical
  obtain ⟨hJ_comm, hJ_dist⟩ := (isDistinguishedClass_iff_of_fintype P J).mp hJ
  set ρ := perronRoot (P.submatrixClass J)
  obtain ⟨i₀, hi₀J⟩ := hJ_comm.1
  by_cases hρ0 : ρ = 0
  · have hA_eq_J : backwardBasin P J = J := Set.Subset.antisymm (fun x hxA ↦ by_contra fun hxJ ↦ by
      obtain ⟨j, hjJ, hxj⟩ := (mem_backwardBasin_iff P J x).mp hxA
      have _ : Fintype (commClass P x) := Fintype.ofFinite _
      have hlt := hJ_dist (commClass P x) (isCommClass_commClass hP x)
        (fun heq ↦ hxJ (heq ▸ ReflCommunicates.refl P x))
        ⟨x, ReflCommunicates.refl P x, j, hjJ, hxj⟩
      linarith [perronRoot_nonneg (P.submatrixClass (commClass P x))]) (subset_backwardBasin P J)
    have hJ_sing : J = {i₀} := Set.ext fun x ↦
      ⟨fun hx ↦ singleton_of_distinguished_zero hP hJ_comm hρ0 hi₀J x hx, fun hx ↦ hx.symm ▸ hi₀J⟩
    have hPi₀ : P i₀ i₀ = 0 := by
      by_contra hne
      have hirr := Matrix.isIrreducible_submatrixClass hP
        (hJ_comm.isCommunicatingClass_of_hasAccess hP hi₀J
          (hasAccess_of_pos (lt_of_le_of_ne (hP i₀ i₀) (Ne.symm hne))))
      have _ : Nonempty J := ⟨⟨i₀, hi₀J⟩⟩
      linarith [perronRoot_pos_of_isIrreducible hirr]
    refine ⟨fun i ↦ if i = i₀ then 1 else 0,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [hA_eq_J, hJ_sing]
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      split_ifs with h <;> simp [h]
    · ext i
      simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hρ0, zero_smul, Pi.zero_apply]
      by_cases hii₀ : i = i₀
      · subst hii₀; exact hPi₀
      · exact backwardBasin_closed_compl hP J i
          (by rw [hA_eq_J, hJ_sing, Set.mem_singleton_iff]; exact hii₀)
          i₀ (subset_backwardBasin P J hi₀J)
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (perronRoot_nonneg _) (Ne.symm hρ0)
    have _ : Nonempty J := ⟨⟨i₀, hi₀J⟩⟩
    have hirrJ := Matrix.isIrreducible_submatrixClass hP
      (hJ_comm.isCommunicatingClass_of_perronRoot_pos hP hρ_pos)
    obtain ⟨rJ, uJ, _, hrJ_pos, huJ_pos, _, hPuJ, _, _⟩ :=
      exists_left_right_perron_eigenvectors hirrJ
    have hrJ_eq : rJ = ρ :=
      (perronRoot_eq_of_isIrreducible_mulVec hirrJ hrJ_pos.le huJ_pos hPuJ).symm
    subst hrJ_eq
    have hexists_stage : ∀ m : ℕ, ∃ h : S → ℝ,
        (∀ x, 0 ≤ h x) ∧ (∀ x ∉ backwardBasin P J, h x = 0) ∧ (∀ x : J, h x.1 = uJ x) ∧
        (∀ x ∈ backwardBasin P J,
          (accessibleClosure P (commClass P x) ∩ backwardBasin P J).toFinset.card ≤ m →
          0 < h x ∧ (P *ᵥ h) x = ρ * h x) := by
      intro m; induction m with
      | zero =>
        refine ⟨fun x ↦ if hx : x ∈ J then uJ ⟨x, hx⟩ else 0,
          fun x ↦ by dsimp only; split_ifs with hx <;> [exact (huJ_pos ⟨x, hx⟩).le; exact le_rfl],
          fun x hxA ↦ by simp [show x ∉ J from fun hxJ ↦ hxA (subset_backwardBasin P J hxJ)],
          fun x ↦ by simp [x.2], fun x hxA hcard ↦ ?_⟩
        have hx_mem : x ∈ (accessibleClosure P (commClass P x) ∩ backwardBasin P J).toFinset :=
          Set.mem_toFinset.mpr ⟨subset_accessibleClosure P _ (ReflCommunicates.refl P x), hxA⟩
        exact (Nat.not_lt_zero _ (lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hx_mem⟩) hcard)).elim
      | succ m ih =>
        obtain ⟨h₀, hh₀_nn, hh₀_out, hh₀_J, hh₀_le⟩ := ih
        let solveVec (C : Set S) : C → ℝ :=
          let _ : Fintype C := Fintype.ofFinite C
          let uC : C → ℝ := fun x ↦
            ∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ backwardBasin P J ∧ y ∉ C), P x.1 y * h₀ y
          (ρ • (1 : Matrix C C ℝ) - P.submatrixClass C)⁻¹ *ᵥ uC
        let solveAt (C : Set S) (x : S) : ℝ := if hx : x ∈ C then solveVec C ⟨x, hx⟩ else 0
        let h₁ : S → ℝ := fun x ↦
          if hxJ : x ∈ J then uJ ⟨x, hxJ⟩
          else if x ∈ backwardBasin P J then
            if (accessibleClosure P (commClass P x) ∩ backwardBasin P J).toFinset.card = m + 1 then
              solveAt (commClass P x) x
            else h₀ x
          else 0
        have hsolve_prop : ∀ (C : Set S), IsCommClass P C → C ⊆ backwardBasin P J → C ≠ J →
            (accessibleClosure P C ∩ backwardBasin P J).toFinset.card = m + 1 →
            (∀ x : C, 0 < solveVec C x) ∧
              ∀ x : C, (let _ : Fintype C := Fintype.ofFinite C
                (P.submatrixClass C *ᵥ solveVec C) x) +
                (∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ backwardBasin P J ∧ y ∉ C),
                  P x.1 y * h₀ y) = ρ * solveVec C x := by
          intro C hC hCA hCJ hcardC
          let _ : Fintype C := Fintype.ofFinite C
          set uC : C → ℝ := fun x ↦
            ∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ backwardBasin P J ∧ y ∉ C), P x.1 y * h₀ y
          obtain ⟨x₁, hx₁C, y₁, hy₁A, hy₁_not_C, hPx₁y₁, hstrict⟩ :=
            exists_step_from_commClass_in_basin hP hJ_comm hC hCJ hCA
          have hlt_card := Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
            (reach_depth_ssubset_in_basin hP hC (isCommClass_commClass hP y₁) hstrict
              (commClass_subset_backwardBasin hP hy₁A)))
          have huC_pos : ∃ x : C, 0 < uC x := ⟨⟨x₁, hx₁C⟩, Finset.sum_pos'
            (fun y _ ↦ mul_nonneg (hP x₁ y) (hh₀_nn y))
            ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁A, hy₁_not_C⟩,
              mul_pos hPx₁y₁ (hh₀_le y₁ hy₁A (by omega)).1⟩⟩
          obtain ⟨c₀, hc₀C⟩ := hC.1
          obtain ⟨j₀, hj₀J, hcj₀⟩ := (mem_backwardBasin_iff P J c₀).mp (hCA hc₀C)
          obtain ⟨hposC, heqC⟩ := resolvent_mulVec_pos_and_eq (B := P.submatrixClass C)
            (fun a b : C ↦ hP a.1 b.1) (submatrixClass_reflReach_of_isCommClass hP hC)
            (hJ_dist C hC hCJ ⟨c₀, hc₀C, j₀, hj₀J, hcj₀⟩)
            (fun x ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP x.1 y) (hh₀_nn y)) huC_pos
          exact ⟨hposC, fun x ↦ by
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun heqC x⟩
        have hh₁_eq_h₀_of_le : ∀ z ∈ backwardBasin P J,
            (accessibleClosure P (commClass P z) ∩ backwardBasin P J).toFinset.card ≤ m →
            h₁ z = h₀ z := fun z hzA hle ↦ by
          have hne_succ :
              (accessibleClosure P (commClass P z) ∩ backwardBasin P J).toFinset.card ≠ m + 1 := by
            omega
          by_cases hzJ : z ∈ J
          · simp only [h₁, hzJ, ↓reduceDIte]; exact (hh₀_J ⟨z, hzJ⟩).symm
          · simp only [h₁, hzJ, hzA, hne_succ, ↓reduceDIte, ↓reduceIte]
        have hh₁_out : ∀ z ∉ backwardBasin P J, h₁ z = 0 := fun z hzA ↦ by
          have hzJ : z ∉ J := fun hzJ ↦ hzA (subset_backwardBasin P J hzJ)
          simp only [h₁, hzJ, hzA, ↓reduceDIte, ↓reduceIte]
        have hh₁_J : ∀ z : J, h₁ z.1 = uJ z := fun z ↦ by simp only [h₁, z.2, ↓reduceDIte]
        have hh₁_nn : ∀ z, 0 ≤ h₁ z := fun z ↦ by
          by_cases hzJ : z ∈ J
          · rw [hh₁_J ⟨z, hzJ⟩]; exact (huJ_pos ⟨z, hzJ⟩).le
          · by_cases hzA : z ∈ backwardBasin P J
            · by_cases hcard :
                (accessibleClosure P (commClass P z) ∩ backwardBasin P J).toFinset.card = m + 1
              · have hz_mem : z ∈ commClass P z := ReflCommunicates.refl P z
                simp only [h₁, hzJ, hzA, hcard, ↓reduceDIte, ↓reduceIte, solveAt, hz_mem]
                exact ((hsolve_prop (commClass P z) (isCommClass_commClass hP z)
                  (commClass_subset_backwardBasin hP hzA)
                  (fun heq ↦ hzJ (heq ▸ hz_mem)) hcard).1 ⟨z, hz_mem⟩).le
              · simp only [h₁, hzJ, hzA, hcard, ↓reduceDIte, ↓reduceIte]; exact hh₀_nn z
            · rw [hh₁_out z hzA]
        refine ⟨h₁, hh₁_nn, hh₁_out, hh₁_J, fun x hxA hcard ↦ ?_⟩
        by_cases hxJ : x ∈ J
        · rw [hh₁_J ⟨x, hxJ⟩]; refine ⟨huJ_pos ⟨x, hxJ⟩, ?_⟩
          have hJ_eq := mulVec_submatrixClass_eq_of_zero P J h₁ fun a haJ y hyJ ↦ by
            by_cases hyA : y ∈ backwardBasin P J
            · by_cases hPay : P a y = 0
              · rw [hPay, zero_mul]
              · exact absurd (basin_step_stays_in_J hP hJ_comm haJ hyA
                  (lt_of_le_of_ne (hP a y) (Ne.symm hPay))) hyJ
            · rw [hh₁_out y hyA, mul_zero]
          have h1 := congrFun hJ_eq ⟨x, hxJ⟩
          rw [show (fun y : J ↦ h₁ y.1) = uJ from funext hh₁_J, hPuJ] at h1; exact h1.symm
        · rcases Nat.of_le_succ hcard with hle_m | heq_succ
          · rw [hh₁_eq_h₀_of_le x hxA hle_m]
            refine ⟨(hh₀_le x hxA hle_m).1, ?_⟩
            rw [← (hh₀_le x hxA hle_m).2]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hPxy : P x y = 0
            · simp [hPxy]
            · by_cases hyA : y ∈ backwardBasin P J
              · have hsub : accessibleClosure P (commClass P y) ⊆
                    accessibleClosure P (commClass P x) := fun z hz ↦ by
                  obtain ⟨w, hw, hwz⟩ := (mem_accessibleClosure_iff P _ z).mp hz
                  exact (mem_accessibleClosure_iff P _ z).mpr ⟨x, ReflCommunicates.refl P x,
                    ((reflReach_of_pos (lt_of_le_of_ne (hP x y) (Ne.symm hPxy))).trans hP
                      ((mem_commClass_iff P y w).mp hw).1).trans hP hwz⟩
                rw [hh₁_eq_h₀_of_le y hyA ((Finset.card_le_card (Set.toFinset_subset_toFinset.mpr
                  (Set.inter_subset_inter_left (backwardBasin P J) hsub))).trans hle_m)]
              · rw [hh₁_out y hyA, hh₀_out y hyA]
          · let C := commClass P x
            have hC := isCommClass_commClass hP x
            have hCA := commClass_subset_backwardBasin hP hxA
            have hCJ : C ≠ J := fun heq ↦ hxJ (heq ▸ ReflCommunicates.refl P x)
            have hh₁_on_C : ∀ z : C, h₁ z.1 = solveVec C z := fun ⟨z, hzC⟩ ↦ by
              have hz_eq : commClass P z = C := (hC.eq_commClass hP hzC).symm
              have hzJ : z ∉ J := fun h ↦ hCJ (hC.eq_of_mem_of_mem hJ_comm hzC h)
              have hz_card :
                  (accessibleClosure P (commClass P z) ∩ backwardBasin P J).toFinset.card =
                    m + 1 := hz_eq ▸ heq_succ
              simp only [h₁, hzJ, hCA hzC, hz_card, ↓reduceDIte, ↓reduceIte]
              rw [congrArg (fun K ↦ solveAt K z) hz_eq]; simp only [solveAt, hzC, ↓reduceDIte]
            obtain ⟨hposC, heqC⟩ := hsolve_prop C hC hCA hCJ heq_succ
            have hxC : x ∈ C := ReflCommunicates.refl P x
            rw [hh₁_on_C ⟨x, hxC⟩]; refine ⟨hposC ⟨x, hxC⟩, ?_⟩
            let _ : Fintype C := Fintype.ofFinite C
            rw [mulVec_eq_submatrixClass_add_filter P h₁ hh₁_out ⟨x, hxC⟩,
              show (fun y : C ↦ h₁ y.1) = solveVec C from funext hh₁_on_C, ← heqC ⟨x, hxC⟩]
            congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
            obtain ⟨hyA, hy_notC⟩ := (Finset.mem_filter.mp hy).2
            by_cases hPxy : P x y = 0
            · simp [hPxy]
            · have hstrict : ClassStrictAccess P C (commClass P y) :=
                ⟨fun heq ↦ hy_notC (heq ▸ ReflCommunicates.refl P y), x, hxC, y,
                  ReflCommunicates.refl P y,
                  reflReach_of_pos (lt_of_le_of_ne (hP x y) (Ne.symm hPxy))⟩
              have hlt_card := Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
                (reach_depth_ssubset_in_basin hP hC (isCommClass_commClass hP y) hstrict
                  (commClass_subset_backwardBasin hP hyA)))
              rw [hh₁_eq_h₀_of_le y hyA (Nat.lt_succ_iff.mp (hlt_card.trans_eq heq_succ))]
    obtain ⟨h, hh_nn, hh_out, _, hh_in⟩ := hexists_stage (Fintype.card S)
    refine ⟨h, hh_nn, Set.ext fun x ↦
      ⟨fun hx ↦ by_contra fun hxA ↦ (Set.mem_ofPred_eq.mp hx).ne' (hh_out x hxA),
       fun hxA ↦ (hh_in x hxA (Finset.card_le_univ _)).1⟩, ?_⟩
    ext x; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hxA : x ∈ backwardBasin P J
    · exact (hh_in x hxA (Finset.card_le_univ _)).2
    · rw [hh_out x hxA, mul_zero]; simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hyA : y ∈ backwardBasin P J
      · rw [backwardBasin_closed_compl hP J x hxA y hyA, zero_mul]
      · rw [hh_out y hyA, mul_zero]

/-- **Schneider's distinguished-class right eigenvector theorem (uniqueness)**: if `h` is a
nonnegative right `perronRoot (P.submatrixClass J)`-eigenvector with `{i | 0 < h i} =
backwardBasin P J`, then every nonzero nonnegative right `perronRoot (P.submatrixClass J)`
eigenvector `h'` supported in `backwardBasin P J` is a positive scalar multiple of `h`. -/
theorem IsDistinguishedClass.eq_smul_of_support_subset_backwardBasin {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {J : Set S} (hJ : IsDistinguishedClass P J) [Fintype J]
    {h h' : S → ℝ} (hh : ∀ i, 0 ≤ h i) (hh_supp : {i : S | 0 < h i} = backwardBasin P J)
    (hPh : P *ᵥ h = perronRoot (P.submatrixClass J) • h)
    (hh' : ∀ i, 0 ≤ h' i) (hh'_pos : ∃ i, 0 < h' i)
    (hh'_supp : {i : S | 0 < h' i} ⊆ backwardBasin P J)
    (hPh' : P *ᵥ h' = perronRoot (P.submatrixClass J) • h') :
    ∃ c : ℝ, 0 < c ∧ h' = c • h := by
  classical
  obtain ⟨hJ_comm, hJ_dist⟩ := (isDistinguishedClass_iff_of_fintype P J).mp hJ
  set ρ := perronRoot (P.submatrixClass J)
  have hh_pos_A : ∀ x ∈ backwardBasin P J, 0 < h x := fun x hxA ↦ by rwa [← hh_supp] at hxA
  have hh_out : ∀ x ∉ backwardBasin P J, h x = 0 := fun x hxA ↦
    le_antisymm (not_lt.mp fun hgt ↦ hxA (hh_supp ▸ hgt)) (hh x)
  have hh'_out : ∀ x ∉ backwardBasin P J, h' x = 0 := fun x hxA ↦
    le_antisymm (not_lt.mp fun hgt ↦ hxA (hh'_supp hgt)) (hh' x)
  have hdet_by_J : ∀ g₁ g₂ : S → ℝ,
      (∀ x ∉ backwardBasin P J, g₁ x = 0) → (∀ x ∉ backwardBasin P J, g₂ x = 0) →
      P *ᵥ g₁ = ρ • g₁ → P *ᵥ g₂ = ρ • g₂ → (∀ x ∈ J, g₁ x = g₂ x) → g₁ = g₂ := by
    intro g₁ g₂ hg₁_out hg₂_out hg₁_eig hg₂_eig hJ_eq
    suffices hstage : ∀ m : ℕ, ∀ x ∈ backwardBasin P J,
        (accessibleClosure P (commClass P x) ∩ backwardBasin P J).toFinset.card ≤ m →
        g₁ x = g₂ x by
      ext x
      by_cases hxA : x ∈ backwardBasin P J
      · exact hstage (Fintype.card S) x hxA (Finset.card_le_univ _)
      · rw [hg₁_out x hxA, hg₂_out x hxA]
    intro m; induction m with
    | zero =>
      intro x hxA hcard
      have hx_mem : x ∈ (accessibleClosure P (commClass P x) ∩ backwardBasin P J).toFinset :=
        Set.mem_toFinset.mpr ⟨subset_accessibleClosure P _ (ReflCommunicates.refl P x), hxA⟩
      exact (Nat.not_lt_zero _ (lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hx_mem⟩) hcard)).elim
    | succ m ih =>
      intro x hxA hcard
      by_cases hxJ : x ∈ J
      · exact hJ_eq x hxJ
      · rcases Nat.of_le_succ hcard with hle_m | heq_succ
        · exact ih x hxA hle_m
        · set C := commClass P x
          have hC := isCommClass_commClass hP x
          have hCA := commClass_subset_backwardBasin hP hxA
          have hCJ : C ≠ J := fun heq ↦ hxJ (heq ▸ ReflCommunicates.refl P x)
          let _ : Fintype C := Fintype.ofFinite C
          obtain ⟨c₀, hc₀C⟩ := hC.1
          obtain ⟨j₀, hj₀J, hcj₀⟩ := (mem_backwardBasin_iff P J c₀).mp (hCA hc₀C)
          obtain ⟨u_unit, hu_unit⟩ :=
            isUnit_smul_one_sub_of_perronRoot_lt (hJ_dist C hC hCJ ⟨c₀, hc₀C, j₀, hj₀J, hcj₀⟩)
          set uC : C → ℝ := fun z ↦
            ∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ backwardBasin P J ∧ y ∉ C), P z.1 y * g₁ y
          have hlin : ∀ (g : S → ℝ), (∀ y ∉ backwardBasin P J, g y = 0) → P *ᵥ g = ρ • g →
              (∀ y ∈ backwardBasin P J, y ∉ C → ∀ z : C, P z.1 y ≠ 0 → g y = g₁ y) →
              (ρ • (1 : Matrix C C ℝ) - P.submatrixClass C) *ᵥ (fun z : C ↦ g z.1) = uC := by
            intro g hg_out hg_eig hg_prev
            rw [sub_mulVec, smul_mulVec, one_mulVec]; ext z
            have hz := congrFun hg_eig z.1
            rw [mulVec_eq_submatrixClass_add_filter P g hg_out z] at hz
            have hsum_eq :
                ∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ backwardBasin P J ∧ y ∉ C),
                  P z.1 y * g y = uC z := Finset.sum_congr rfl fun y hy ↦ by
              obtain ⟨hyA, hy_notC⟩ := (Finset.mem_filter.mp hy).2
              by_cases hPzy : P z.1 y = 0
              · simp [hPzy]
              · rw [hg_prev y hyA hy_notC z hPzy]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢; linarith
          have hprev₂ : ∀ y ∈ backwardBasin P J, y ∉ C → ∀ z : C, P z.1 y ≠ 0 → g₂ y = g₁ y := by
            intro y hyA hy_notC z hPzy
            have hstrict : ClassStrictAccess P C (commClass P y) :=
              ⟨fun heq ↦ hy_notC (heq ▸ ReflCommunicates.refl P y), z.1, z.2, y,
                ReflCommunicates.refl P y,
                reflReach_of_pos (lt_of_le_of_ne (hP z.1 y) (Ne.symm hPzy))⟩
            have hlt_card := Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
              (reach_depth_ssubset_in_basin hP hC (isCommClass_commClass hP y) hstrict
                (commClass_subset_backwardBasin hP hyA)))
            exact (ih y hyA (Nat.lt_succ_iff.mp (hlt_card.trans_eq heq_succ))).symm
          have hsolve (g : S → ℝ) (h : (ρ • (1 : Matrix C C ℝ) - P.submatrixClass C) *ᵥ
              (fun z : C ↦ g z.1) = uC) : (fun z : C ↦ g z.1) = u_unit.inv *ᵥ uC := by
            have := congrArg (u_unit.inv *ᵥ ·) h
            rwa [mulVec_mulVec, show u_unit.inv * (ρ • (1 : Matrix C C ℝ) - P.submatrixClass C) = 1
              from by rw [← hu_unit]; exact u_unit.inv_mul, one_mulVec] at this
          exact congrFun ((hsolve g₁ (hlin g₁ hg₁_out hg₁_eig fun _ _ _ _ _ ↦ rfl)).trans
            (hsolve g₂ (hlin g₂ hg₂_out hg₂_eig hprev₂)).symm) ⟨x, ReflCommunicates.refl P x⟩
  have h_restr_eig : ∀ (g : S → ℝ), (∀ x ∉ backwardBasin P J, g x = 0) → P *ᵥ g = ρ • g →
      P.submatrixClass J *ᵥ (fun x : J ↦ g x.1) = ρ • (fun x : J ↦ g x.1) :=
    fun g hg_out hg_eig ↦ by
    rw [mulVec_submatrixClass_eq_of_zero P J g fun a haJ y hyJ ↦ by
      by_cases hyA : y ∈ backwardBasin P J
      · by_cases hPay : P a y = 0
        · rw [hPay, zero_mul]
        · exact absurd (basin_step_stays_in_J hP hJ_comm haJ hyA
            (lt_of_le_of_ne (hP a y) (Ne.symm hPay))) hyJ
      · rw [hg_out y hyA, mul_zero]]
    ext x; exact congrFun hg_eig x.1
  have hh'_J_ne : (fun x : J ↦ h' x.1) ≠ 0 := fun h0 ↦ by
    have heq0 := hdet_by_J h' 0 hh'_out (fun _ _ ↦ rfl) hPh' (by simp)
      (fun x hxJ ↦ congrFun h0 ⟨x, hxJ⟩)
    obtain ⟨i₁, hi₁⟩ := hh'_pos; exact hi₁.ne' (congrFun heq0 i₁)
  by_cases hρ0 : ρ = 0
  · obtain ⟨i₀, hi₀J⟩ := hJ_comm.1
    have hJ_sing := singleton_of_distinguished_zero hP hJ_comm hρ0 hi₀J
    have hhi₀_pos : 0 < h i₀ := hh_pos_A i₀ (subset_backwardBasin P J hi₀J)
    have hh'i₀_pos : 0 < h' i₀ := lt_of_le_of_ne (hh' i₀) fun h0 ↦ hh'_J_ne <| by
      ext x; simp only [Pi.zero_apply]; rw [hJ_sing x.1 x.2]; exact h0.symm
    set c : ℝ := h' i₀ / h i₀
    exact ⟨c, div_pos hh'i₀_pos hhi₀_pos, hdet_by_J h' (c • h) hh'_out
      (fun x hxA ↦ by simp [hh_out x hxA]) hPh' (by rw [mulVec_smul, hPh, smul_comm])
      fun x hxJ ↦ by rw [hJ_sing x hxJ, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hhi₀_pos.ne']⟩
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (perronRoot_nonneg _) (Ne.symm hρ0)
    have hirrJ := Matrix.isIrreducible_submatrixClass hP
      (hJ_comm.isCommunicatingClass_of_perronRoot_pos hP hρ_pos)
    obtain ⟨c, hc_pos, hc_eq⟩ := hirrJ.exists_pos_eq_smul_of_mulVec_eq_smul
      (fun x : J ↦ hh_pos_A x.1 (subset_backwardBasin P J x.2))
      (h_restr_eig h hh_out hPh) (fun x : J ↦ hh' x.1) hh'_J_ne (h_restr_eig h' hh'_out hPh')
    exact ⟨c, hc_pos, hdet_by_J h' (c • h) hh'_out (fun x hxA ↦ by simp [hh_out x hxA])
      hPh' (by rw [mulVec_smul, hPh, smul_comm]) fun x hxJ ↦ congrFun hc_eq ⟨x, hxJ⟩⟩

end SchneiderDistinguished

/-! ### 4. Pollett–van Doorn Classification of Quasi-Stationary Distributions -/

section PollettVanDoorn

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma reflReach_transpose_iff (P : Matrix S S ℝ) (i j : S) :
    ReflReach Pᵀ i j ↔ ReflReach P j i := by
  rw [reflReach_iff_eq_or_hasAccess, reflReach_iff_eq_or_hasAccess, hasAccess_transpose_iff,
    eq_comm]

private lemma isCommClass_transpose_iff (P : Matrix S S ℝ) (C : Set S) :
    IsCommClass Pᵀ C ↔ IsCommClass P C := by
  rw [isCommClass_iff, isCommClass_iff]
  simp_rw [show ∀ a b : S, ReflCommunicates Pᵀ a b ↔ ReflCommunicates P a b from fun a b ↦ by
    rw [reflCommunicates_iff, reflCommunicates_iff, reflReach_transpose_iff,
      reflReach_transpose_iff, and_comm]]

private lemma isDistinguishedClass_transpose_of_isMaximalClass {P : Matrix S S ℝ}
    {J : Set S} (hJ : IsMaximalClass P J) : IsDistinguishedClass Pᵀ J := by
  rw [isDistinguishedClass_def]
  refine ⟨(isCommClass_transpose_iff P J).mpr hJ.1, fun K hKt hKJ ⟨i, hiK, j, hjJ, hij⟩ _ _ ↦ ?_⟩
  rw [perronRoot_submatrixClass_transpose, perronRoot_submatrixClass_transpose]
  exact hJ.2 K ((isCommClass_transpose_iff P K).mp hKt)
    ⟨hKJ.symm, j, hjJ, i, hiK, (reflReach_transpose_iff P i j).mp hij⟩

private lemma backwardBasin_transpose_eq_accessibleClosure (P : Matrix S S ℝ) (J : Set S) :
    backwardBasin Pᵀ J = accessibleClosure P J := by
  ext i; rw [mem_backwardBasin_iff, mem_accessibleClosure_iff]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ reflReach_transpose_iff P i j

private lemma isMaximalClass_source_in_vecMul_support {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {v : S → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ_pos : 0 < ρ) (hvP : v ᵥ* P = ρ • v) :
    let V := {i : S | 0 < v i}
    IsClosedSet P V ∧
      ∀ i ∈ V, ∃ G : Set S, IsMaximalClass P G ∧ G ⊆ V ∧
        (∃ g ∈ G, ReflReach P g i) ∧
        ∀ [Fintype G], perronRoot (P.submatrixClass G) = ρ := by
  classical
  set V : Set S := {i : S | 0 < v i}
  have hpow : ∀ k : ℕ, v ᵥ* P ^ k = ρ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hvP, smul_smul, pow_succ]
  have hV_closed : IsClosedSet P V := by
    rw [isClosedSet_iff]
    intro i hi j ⟨k, hk⟩
    have hj_eq := congrFun (hpow k) j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj_eq
    have hrhs_pos : 0 < ρ ^ k * v j := by
      rw [← hj_eq]
      exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hv x) (pow_apply_nonneg hP.nonneg k x j))
        ⟨i, Finset.mem_univ i, mul_pos hi hk⟩
    exact pos_of_mul_pos_right hrhs_pos (pow_nonneg hρ_pos.le k)
  have hV_classes : ∀ C : Set S, IsCommClass P C → C ⊆ V ∨ Disjoint C V := fun C hC ↦ by
    by_cases hdisj : Disjoint C V
    · exact Or.inr hdisj
    · left
      obtain ⟨x, hxC, hxV⟩ := Set.not_disjoint_iff.mp hdisj
      exact fun y hyC ↦ (isClosedSet_iff P V).mp hV_closed x hxV y (hC.2.1 x hxC y hyC).1
  refine ⟨hV_closed, fun i hiV ↦ ?_⟩
  let allSets : Finset (Set S) := Finset.image (fun K : Finset S ↦ (K : Set S)) Finset.univ
  have hmem_all (K : Set S) : K ∈ allSets :=
    Finset.mem_image.mpr ⟨K.toFinset, Finset.mem_univ _, Set.coe_toFinset K⟩
  let 𝒮 : Finset (Set S) := allSets.filter fun G ↦
    IsCommClass P G ∧ G ⊆ V ∧ ∃ g ∈ G, ReflReach P g i
  have hi_comm := isCommClass_commClass hP.nonneg i
  have hi_sub : commClass P i ⊆ V := (hV_classes _ hi_comm).resolve_right fun hd ↦
    Set.disjoint_left.mp hd (ReflCommunicates.refl P i) hiV
  obtain ⟨G, hG_mem, hG_min⟩ := Finset.exists_min_image 𝒮
    (fun G ↦ (backwardBasin P G ∩ V).toFinset.card)
    ⟨commClass P i, Finset.mem_filter.mpr ⟨hmem_all _, hi_comm, hi_sub,
      ⟨i, ReflCommunicates.refl P i, ReflReach.refl P i⟩⟩⟩
  obtain ⟨hG_comm, hG_sub, g₀, hg₀G, hg₀i⟩ := (Finset.mem_filter.mp hG_mem).2
  have hG_source : ∀ H : Set S, IsCommClass P H → H ⊆ V → ¬ ClassStrictAccess P H G := by
    intro H hH_comm hH_sub hHG
    obtain ⟨hne, h₁, hh₁, g₁, hg₁, hhg⟩ := hHG
    have hH_mem : H ∈ 𝒮 := Finset.mem_filter.mpr ⟨hmem_all H, hH_comm, hH_sub,
      ⟨h₁, hh₁, (hhg.trans hP.nonneg (hG_comm.2.1 g₁ hg₁ g₀ hg₀G).1).trans hP.nonneg hg₀i⟩⟩
    have hhg_all := ((classStrictAccess_iff_forall hP.nonneg hH_comm hG_comm).mp
      ⟨hne, h₁, hh₁, g₁, hg₁, hhg⟩).2
    have hssub : (backwardBasin P H ∩ V).toFinset ⊂ (backwardBasin P G ∩ V).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨g₁, Set.mem_toFinset.mpr ⟨subset_backwardBasin P G hg₁, hG_sub hg₁⟩, fun hmem ↦ ?_⟩
        obtain ⟨h₂, hh₂H, hgh₂⟩ := (mem_backwardBasin_iff P H g₁).mp (Set.mem_toFinset.mp hmem).1
        exact hne (hH_comm.eq_of_mem_of_mem hG_comm hh₂H
          (by_contra fun hnot ↦ hG_comm.2.2 g₁ hg₁ h₂ hnot ⟨hgh₂, hhg_all h₂ hh₂H g₁ hg₁⟩))
      · intro z hz
        obtain ⟨hz_b, hzV⟩ := Set.mem_toFinset.mp hz
        obtain ⟨h₂, hh₂H, hzh₂⟩ := (mem_backwardBasin_iff P H z).mp hz_b
        exact Set.mem_toFinset.mpr ⟨(mem_backwardBasin_iff P G z).mpr
          ⟨g₁, hg₁, hzh₂.trans hP.nonneg (hhg_all h₂ hh₂H g₁ hg₁)⟩, hzV⟩
    exact (hG_min H hH_mem).not_gt (Finset.card_lt_card hssub)
  have hG_ρ : ∀ [Fintype G], perronRoot (P.submatrixClass G) = ρ := by
    intro _
    rw [← perronRoot_submatrixClass_transpose]
    refine perronRoot_eq_of_commClass_pos_mulVec (P := Pᵀ) (fun a b ↦ hP.nonneg b a)
      ((isCommClass_transpose_iff P G).mpr hG_comm) hρ_pos (fun x : G ↦ hG_sub x.2) ?_
    rw [mulVec_submatrixClass_eq_of_zero Pᵀ G v fun y hyG x hxG ↦ ?_]
    · ext y; simpa [mulVec_transpose] using congrFun hvP y.1
    · by_cases hPxy : P x y = 0
      · change P x y * v x = 0; rw [hPxy, zero_mul]
      · by_cases hxV : x ∈ V
        · have hCx := isCommClass_commClass hP.nonneg x
          have hCx_sub := (hV_classes _ hCx).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (ReflCommunicates.refl P x) hxV
          exact absurd ⟨fun heq ↦ hxG (heq ▸ ReflCommunicates.refl P x), x,
            ReflCommunicates.refl P x, y, hyG,
            reflReach_of_pos (lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy))⟩
            (hG_source _ hCx hCx_sub)
        · rw [le_antisymm (not_lt.mp hxV) (hv x), mul_zero]
  have hG_max : IsMaximalClass P G := by
    refine ⟨hG_comm, fun D hD_comm hGD _ _ ↦ ?_⟩
    rw [hG_ρ]
    by_cases hρD0 : perronRoot (P.submatrixClass D) = 0
    · linarith
    · have hρD_pos : 0 < perronRoot (P.submatrixClass D) :=
        lt_of_le_of_ne (perronRoot_nonneg _) (Ne.symm hρD0)
      obtain ⟨d₀, hd₀D⟩ := hD_comm.1
      have _ : Nonempty D := ⟨⟨d₀, hd₀D⟩⟩
      have hirrD := Matrix.isIrreducible_submatrixClass hP.nonneg
        (hD_comm.isCommunicatingClass_of_perronRoot_pos hP.nonneg hρD_pos)
      obtain ⟨rD, uD, _, hrD_pos, huD_pos, _, hPuD, _, _⟩ :=
        exists_left_right_perron_eigenvectors hirrD
      have hrD_eq : rD = perronRoot (P.submatrixClass D) :=
        (perronRoot_eq_of_isIrreducible_mulVec hirrD hrD_pos.le huD_pos hPuD).symm
      subst hrD_eq
      obtain ⟨hGD_ne, g₁, hg₁G, d₁, hd₁D, hgd₁⟩ := hGD
      have hD_sub : D ⊆ V := fun d hdD ↦ (isClosedSet_iff P V).mp hV_closed g₁ (hG_sub hg₁G) d
        (hgd₁.trans hP.nonneg (hD_comm.2.1 d₁ hd₁D d hdD).1)
      have hex_in : ∃ x ∈ V, x ∉ D ∧ ∃ y ∈ D, 0 < P x y := by
        have hg₁_not_D : g₁ ∉ D := fun h ↦ hGD_ne (hG_comm.eq_of_mem_of_mem hD_comm hg₁G h)
        have hwalk : ∀ z, Relation.ReflTransGen P.supportDigraph.Adj g₁ z → z ∈ D →
            ∃ x ∈ V, x ∉ D ∧ ∃ y ∈ D, 0 < P x y := by
          intro z hgz
          induction hgz with
          | refl => intro h; exact absurd h hg₁_not_D
          | @tail b c hab hbc ih =>
            intro hcD
            by_cases hbD : b ∈ D
            · exact ih hbD
            · exact ⟨b, (isClosedSet_iff P V).mp hV_closed g₁ (hG_sub hg₁G) b
                ((reflReach_iff_reflTransGen hP.nonneg g₁ b).mpr hab), hbD, c, hcD, hbc⟩
        exact hwalk d₁ ((reflReach_iff_reflTransGen hP.nonneg g₁ d₁).mp hgd₁) hd₁D
      obtain ⟨x₁, hx₁V, hx₁_not_D, y₁, hy₁D, hPx₁y₁⟩ := hex_in
      set vD : D → ℝ := fun y ↦ v y.1
      have hvD_uD_pos : 0 < vD ⬝ᵥ uD :=
        Finset.sum_pos (fun y _ ↦ mul_pos (hD_sub y.2) (huD_pos y)) Finset.univ_nonempty
      have hpair_gt : perronRoot (P.submatrixClass D) * (vD ⬝ᵥ uD) < ρ * (vD ⬝ᵥ uD) := by
        have hlhs : perronRoot (P.submatrixClass D) * (vD ⬝ᵥ uD) =
            (vD ᵥ* P.submatrixClass D) ⬝ᵥ uD := by
          rw [← dotProduct_mulVec, hPuD, dotProduct_smul, smul_eq_mul]
        have hrhs : ρ * (vD ⬝ᵥ uD) = ∑ y : D, ((v ᵥ* P) y.1) * uD y := by
          rw [hvP]; simp [dotProduct, vD, mul_assoc, Finset.mul_sum]
        rw [hlhs, hrhs]
        simp only [dotProduct, vecMul, submatrixClass_apply, vD]
        refine Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_right ?_ (huD_pos y).le)
          ⟨⟨y₁, hy₁D⟩, Finset.mem_univ _, mul_lt_mul_of_pos_right ?_ (huD_pos ⟨y₁, hy₁D⟩)⟩
        · rw [sum_subtype_eq_sum_filter D (fun x ↦ v x * P x y.1)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ ↦ mul_nonneg (hv x) (hP.nonneg x y.1)
        · rw [sum_subtype_eq_sum_filter D (fun x ↦ v x * P x y₁),
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D)]
          have hrem : 0 < ∑ x ∈ Finset.univ.filter (· ∉ D), v x * P x y₁ :=
            Finset.sum_pos' (fun x _ ↦ mul_nonneg (hv x) (hP.nonneg x y₁))
              ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁_not_D⟩, mul_pos hx₁V hPx₁y₁⟩
          linarith
      exact lt_of_mul_lt_mul_right hpair_gt hvD_uD_pos.le
  exact ⟨G, hG_max, hG_sub, ⟨g₀, hg₀G, hg₀i⟩, hG_ρ⟩

private lemma support_vecMul_subset_maximalThreshold {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {v : S → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ_pos : 0 < ρ) (hvP : v ᵥ* P = ρ • v) :
    ∀ i, 0 < v i → i ∈ maximalThreshold P ρ := by
  classical
  obtain ⟨hclosed, hsource⟩ := isMaximalClass_source_in_vecMul_support hP hv hρ_pos hvP
  intro i hi
  rw [maximalThreshold_eq_not_reaches hP.nonneg]
  intro K hK hKgt k hk hik
  have hk_pos : 0 < v k := (isClosedSet_iff P {x | 0 < v x}).mp hclosed i hi k hik
  obtain ⟨G, hG_max, _, ⟨g, hgG, hgk⟩, hG_ρ⟩ := hsource k hk_pos
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype K := Fintype.ofFinite K
  by_cases hGK : G = K
  · subst hGK
    linarith [show ρ < perronRoot (P.submatrixClass G) from hKgt,
      show perronRoot (P.submatrixClass G) = ρ from hG_ρ]
  · linarith [hG_max.2 K hK.1 ⟨hGK, g, hgG, k, hk, hgk⟩,
      show ρ < perronRoot (P.submatrixClass K) from hKgt,
      show perronRoot (P.submatrixClass G) = ρ from hG_ρ]

/-- Uniqueness on `maximalThreshold P`: if `J` is a maximal class that is the unique maximal class
inside `maximalThreshold P (perronRoot (P.submatrixClass J))` attaining Perron root
`perronRoot (P.submatrixClass J)`, then any nonzero nonnegative row vector `v` supported in
`maximalThreshold P (perronRoot (P.submatrixClass J))` with
`v ᵥ* P = perronRoot (P.submatrixClass J) • v` is a positive scalar multiple of any nonnegative left
eigenvector `ν` on `accessibleClosure P J` with eigenvalue `perronRoot (P.submatrixClass J)`. -/
theorem eq_smul_qsd_of_support_subset_maximalThreshold {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {J : Set S} (hJ : IsMaximalClass P J) [Fintype J]
    (huniq_thresh : ∀ K : Set S, IsMaximalClass P K →
      K ⊆ maximalThreshold P (perronRoot (P.submatrixClass J)) →
      (∀ [Fintype K], perronRoot (P.submatrixClass K) = perronRoot (P.submatrixClass J)) → K = J)
    {ν v : S → ℝ} (hν_nn : ∀ i, 0 ≤ ν i) (hν_supp : {i : S | 0 < ν i} = accessibleClosure P J)
    (hνP : ν ᵥ* P = perronRoot (P.submatrixClass J) • ν)
    (hv_nn : ∀ i, 0 ≤ v i) (hv_pos : ∃ i, 0 < v i)
    (hv_supp : ∀ i, 0 < v i → i ∈ maximalThreshold P (perronRoot (P.submatrixClass J)))
    (hvP : v ᵥ* P = perronRoot (P.submatrixClass J) • v) :
    ∃ c : ℝ, 0 < c ∧ v = c • ν := by
  classical
  have hJT : IsDistinguishedClass Pᵀ J := isDistinguishedClass_transpose_of_isMaximalClass hJ
  have hv_sub : {i : S | 0 < v i} ⊆ backwardBasin Pᵀ J := by
    rw [backwardBasin_transpose_eq_accessibleClosure]
    intro i hiV
    obtain ⟨_, hsource⟩ :=
      isMaximalClass_source_in_vecMul_support hP hv_nn (hJ.perronRoot_pos hP) hvP
    obtain ⟨G, hG_max, hG_sub, ⟨g, hgG, hgi⟩, hG_ρ⟩ := hsource i hiV
    have hGJ := huniq_thresh G hG_max (fun x hxG ↦ hv_supp x (hG_sub hxG)) hG_ρ
    subst hGJ
    exact (mem_accessibleClosure_iff P G i).mpr ⟨g, hgG, hgi⟩
  have hPTv : Pᵀ *ᵥ v = perronRoot (Pᵀ.submatrixClass J) • v := by
    rw [mulVec_transpose, perronRoot_submatrixClass_transpose]; exact hvP
  have hPTν : Pᵀ *ᵥ ν = perronRoot (Pᵀ.submatrixClass J) • ν := by
    rw [mulVec_transpose, perronRoot_submatrixClass_transpose]; exact hνP
  have hν_suppT : {i : S | 0 < ν i} = backwardBasin Pᵀ J := by
    rwa [backwardBasin_transpose_eq_accessibleClosure]
  exact hJT.eq_smul_of_support_subset_backwardBasin (fun i j ↦ hP.nonneg j i)
    hν_nn hν_suppT hPTν hv_nn hv_pos hv_sub hPTv

/-- **Pollett–van Doorn existence, support, and threshold uniqueness for a maximal class**:
for a sub-Markov matrix `P` with pairwise distinct maximal Perron roots, every maximal class `J`
admits a unique QSD `ν` with eigenvalue `perronRoot (P.submatrixClass J)`; moreover
`{i | 0 < ν i} = accessibleClosure P J`, and any nonzero nonnegative row vector `v` supported in
`maximalThreshold P (perronRoot (P.submatrixClass J))` satisfying
`v ᵥ* P = perronRoot (P.submatrixClass J) • v` is a positive scalar multiple of `ν`. -/
theorem exists_qsd_and_threshold_unique_of_isMaximalClass {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J], perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J))
    {J : Set S} (hJ : IsMaximalClass P J) [Fintype J] :
    ∃ ν : S → ℝ, IsQuasiStationary P ν ∧ ν ᵥ* P = perronRoot (P.submatrixClass J) • ν ∧
      {i : S | 0 < ν i} = accessibleClosure P J ∧
      (∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∃ i, 0 < v i) →
        (∀ i, 0 < v i → i ∈ maximalThreshold P (perronRoot (P.submatrixClass J))) →
        v ᵥ* P = perronRoot (P.submatrixClass J) • v → ∃ c : ℝ, 0 < c ∧ v = c • ν) ∧
      ∀ ν' : S → ℝ, IsQuasiStationary P ν' →
        ν' ᵥ* P = perronRoot (P.submatrixClass J) • ν' → ν' = ν := by
  classical
  set ρ := perronRoot (P.submatrixClass J)
  have hJT : IsDistinguishedClass Pᵀ J := isDistinguishedClass_transpose_of_isMaximalClass hJ
  obtain ⟨w, hw_nn, hw_supp, hPTw⟩ :=
    hJT.exists_right_eigenvector (fun i j ↦ hP.nonneg j i)
  change Pᵀ *ᵥ w = perronRoot (Pᵀ.submatrixClass J) • w at hPTw
  change {i : S | 0 < w i} = backwardBasin Pᵀ J at hw_supp
  rw [perronRoot_submatrixClass_transpose, mulVec_transpose] at hPTw
  rw [backwardBasin_transpose_eq_accessibleClosure] at hw_supp
  obtain ⟨j₀, hj₀J⟩ := hJ.1.1
  have hsum_pos : 0 < ∑ i, w i := Finset.sum_pos' (fun i _ ↦ hw_nn i)
    ⟨j₀, Finset.mem_univ j₀, by
      change j₀ ∈ {i | 0 < w i}; rw [hw_supp]; exact subset_accessibleClosure P J hj₀J⟩
  set ν : S → ℝ := (∑ i, w i)⁻¹ • w
  have hν_prob : IsProbDist ν := isProbDist_iff.mpr
    ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw_nn i), by
      simp only [ν, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hsum_pos.ne'⟩
  have hνP : ν ᵥ* P = ρ • ν := by rw [smul_vecMul, hPTw, smul_comm]
  have hν_supp : {i : S | 0 < ν i} = accessibleClosure P J := by
    rw [← hw_supp]; ext i; simp [ν, mul_pos_iff_of_pos_left (inv_pos.mpr hsum_pos)]
  have hthresh : ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∃ i, 0 < v i) →
      (∀ i, 0 < v i → i ∈ maximalThreshold P ρ) → v ᵥ* P = ρ • v → ∃ c : ℝ, 0 < c ∧ v = c • ν :=
    fun v hv_nn hv_pos hv_supp hvP ↦ eq_smul_qsd_of_support_subset_maximalThreshold hP hJ
      (fun K hK _ hKρ ↦ by_contra fun hne ↦ hdist hK hJ hne hKρ)
      hν_prob.nonneg hν_supp hνP hv_nn hv_pos hv_supp hvP
  refine ⟨ν, (isQuasiStationary_iff_vecMul_eq_smul P ν).mpr ⟨hν_prob, ρ, hνP⟩, hνP, hν_supp,
    hthresh, fun ν' hν'_qsd hν'P ↦ ?_⟩
  have hν'_prob := ((isQuasiStationary_iff P ν').mp hν'_qsd).1
  obtain ⟨c, _, hc_eq⟩ := hthresh ν' hν'_prob.nonneg hν'_prob.exists_pos
    (support_vecMul_subset_maximalThreshold hP hν'_prob.nonneg (hJ.perronRoot_pos hP) hν'P) hν'P
  have hc1 : c = 1 := by
    have hs := hν'_prob.sum_eq_one; rw [hc_eq] at hs
    simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hν_prob.sum_eq_one] using hs
  rw [hc_eq, hc1, one_smul]

/-- For every maximal class `J` of a sub-Markov matrix `P` with pairwise distinct maximal Perron
roots, there exists a unique QSD `ν` satisfying `ν ᵥ* P = perronRoot (P.submatrixClass J) • ν`. -/
theorem existsUnique_qsd_of_isMaximalClass {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J], perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J))
    {J : Set S} (hJ : IsMaximalClass P J) [Fintype J] :
    ∃! ν : S → ℝ, IsQuasiStationary P ν ∧ ν ᵥ* P = perronRoot (P.submatrixClass J) • ν := by
  obtain ⟨ν, hν_qsd, hνP, _, _, huniq⟩ :=
    exists_qsd_and_threshold_unique_of_isMaximalClass hP hdist hJ
  exact ⟨ν, ⟨hν_qsd, hνP⟩, fun ν' ⟨h1, h2⟩ ↦ huniq ν' h1 h2⟩

/-- The canonical quasi-stationary distribution associated with a maximal class `J` (defaulting to
`0` when no unique QSD with eigenvalue `perronRoot (P.submatrixClass J)` exists). -/
noncomputable def qsdOfMaximal (P : Matrix S S ℝ) (J : Set S) : S → ℝ := by
  classical
  exact if h : ∃! ν : S → ℝ, IsQuasiStationary P ν ∧
      ∀ [Fintype J], ν ᵥ* P = perronRoot (P.submatrixClass J) • ν
    then h.choose else 0

theorem qsdOfMaximal_def (P : Matrix S S ℝ) (J : Set S) :
    qsdOfMaximal P J = (by
      classical
      exact if h : ∃! ν : S → ℝ, IsQuasiStationary P ν ∧
          ∀ [Fintype J], ν ᵥ* P = perronRoot (P.submatrixClass J) • ν
        then h.choose else 0) := by rfl

/-- Complete specification of `qsdOfMaximal P J`: QSD property, left eigenvalue equation, exact
support `accessibleClosure P J`, uniqueness up to positive scalar among all nonnegative left
eigenvectors for `perronRoot (P.submatrixClass J)`, and QSD uniqueness. -/
theorem isQuasiStationary_qsdOfMaximal {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J], perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J))
    {J : Set S} (hJ : IsMaximalClass P J) [Fintype J] :
    IsQuasiStationary P (qsdOfMaximal P J) ∧
      (qsdOfMaximal P J) ᵥ* P = perronRoot (P.submatrixClass J) • (qsdOfMaximal P J) ∧
      {i : S | 0 < qsdOfMaximal P J i} = accessibleClosure P J ∧
      (∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∃ i, 0 < v i) →
        v ᵥ* P = perronRoot (P.submatrixClass J) • v →
        ∃ c : ℝ, 0 < c ∧ v = c • qsdOfMaximal P J) ∧
      ∀ ν' : S → ℝ, IsQuasiStationary P ν' →
        ν' ᵥ* P = perronRoot (P.submatrixClass J) • ν' → ν' = qsdOfMaximal P J := by
  classical
  obtain ⟨ν, hν_qsd, hνP, hν_supp, hthresh, huniq⟩ :=
    exists_qsd_and_threshold_unique_of_isMaximalClass hP hdist hJ
  have hex : ∃! μ : S → ℝ, IsQuasiStationary P μ ∧
      ∀ [Fintype J], μ ᵥ* P = perronRoot (P.submatrixClass J) • μ :=
    ⟨ν, ⟨hν_qsd, fun {_} ↦ by convert hνP⟩, fun μ ⟨h1, h2⟩ ↦ huniq μ h1 h2⟩
  have heq : qsdOfMaximal P J = ν := by
    rw [qsdOfMaximal_def]; simp only [hex, ↓reduceDIte]
    exact huniq hex.choose hex.choose_spec.1.1 hex.choose_spec.1.2
  rw [heq]
  exact ⟨hν_qsd, hνP, hν_supp, fun v hv_nn hv_pos hvP ↦
    hthresh v hv_nn hv_pos
      (support_vecMul_subset_maximalThreshold hP hv_nn (hJ.perronRoot_pos hP) hvP) hvP, huniq⟩

/-- **Pollett–van Doorn classification (exhaustion & bijection)**: under sub-Markov `P` with
pairwise distinct maximal Perron roots, every QSD `ν` of `P` equals `qsdOfMaximal P J` for a
unique maximal class `J`. -/
theorem existsUnique_maximalClass_of_isQuasiStationary {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J], perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J))
    {ν : S → ℝ} (hν : IsQuasiStationary P ν) :
    ∃! J : Set S, IsMaximalClass P J ∧ ν = qsdOfMaximal P J := by
  classical
  obtain ⟨hν_prob, ρ, hνP⟩ := (isQuasiStationary_iff_vecMul_eq_smul P ν).mp hν
  have hρ_pos : 0 < ρ := (IsQuasiStationary.eigenvalue_pos_and_le_one hP hν_prob hνP).1
  obtain ⟨i₀, hi₀⟩ := hν_prob.exists_pos
  obtain ⟨_, hsource⟩ := isMaximalClass_source_in_vecMul_support hP hν_prob.nonneg hρ_pos hνP
  obtain ⟨J, hJ_max, _, _, hJ_ρ⟩ := hsource i₀ hi₀
  have _ : Fintype J := Fintype.ofFinite J
  have hρ_eq : ρ = perronRoot (P.submatrixClass J) := hJ_ρ.symm; subst hρ_eq
  refine ⟨J, ⟨hJ_max, (isQuasiStationary_qsdOfMaximal hP hdist hJ_max).2.2.2.2 ν hν hνP⟩,
    fun K ⟨hK_max, hν_eqK⟩ ↦ by_contra fun hKJ ↦ ?_⟩
  have _ : Fintype K := Fintype.ofFinite K
  have hKP := (isQuasiStationary_qsdOfMaximal hP hdist hK_max).2.1
  rw [← hν_eqK, hνP] at hKP
  have hs1 : ∑ x, (perronRoot (P.submatrixClass J) • ν) x =
      ∑ x, (perronRoot (P.submatrixClass K) • ν) x := by rw [hKP]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hν_prob.sum_eq_one, mul_one] at hs1
  exact hdist hK_max hJ_max hKJ hs1.symm

/-- Injectivity of `J ↦ qsdOfMaximal P J` on the maximal classes of `P`. -/
theorem qsdOfMaximal_inj_of_isMaximalClass {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J], perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J))
    {I J : Set S} (hI : IsMaximalClass P I) (hJ : IsMaximalClass P J)
    (heq : qsdOfMaximal P I = qsdOfMaximal P J) : I = J := by
  classical have _ : Fintype I := Fintype.ofFinite I
  obtain ⟨K, _, hKuniq⟩ := existsUnique_maximalClass_of_isQuasiStationary hP hdist
    (isQuasiStationary_qsdOfMaximal hP hdist hI).1
  exact (hKuniq I ⟨hI, rfl⟩).trans (hKuniq J ⟨hJ, heq⟩).symm

/-- **Pollett–van Doorn finite range enumeration**: for any enumeration `C : Fin κ → Set S` of the
maximal classes of `P`, the set of all QSDs of `P` equals
`Set.range (fun α ↦ qsdOfMaximal P (C α))`. -/
theorem setOf_isQuasiStationary_eq_range_qsdOfMaximal {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J], perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J))
    {κ : ℕ} {C : Fin κ → Set S} (hCmax : ∀ α : Fin κ, IsMaximalClass P (C α))
    (hCsurj : ∀ J : Set S, IsMaximalClass P J → ∃ α : Fin κ, C α = J) :
    {ν : S → ℝ | IsQuasiStationary P ν} = Set.range (fun α : Fin κ ↦ qsdOfMaximal P (C α)) := by
  classical ext ν; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun hν ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · obtain ⟨J, ⟨hJ_max, rfl⟩, _⟩ := existsUnique_maximalClass_of_isQuasiStationary hP hdist hν
    obtain ⟨α, rfl⟩ := hCsurj J hJ_max; exact ⟨α, rfl⟩
  · subst hα; have _ : Fintype (C α) := Fintype.ofFinite _
    exact (isQuasiStationary_qsdOfMaximal hP hdist (hCmax α)).1

end PollettVanDoorn

/-! ### 5. Concrete `Fin 2` and `Fin 3` Spectral and Sharpness Witnesses -/

section Witnesses

/-- Concrete `2 × 2` Pollett–van Doorn witness `[[1/2, 1/4], [0, 1/4]]`. -/
@[expose] noncomputable def finTwoPollettWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 4]]

theorem finTwoPollettWitness_def :
    finTwoPollettWitness = Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 4]] := by rfl

/-- Concrete `3 × 3` sharpness witness `[[1/2, 0, 0], [0, 3/4, 0], [0, 1/8, 1/2]]` for the
support restriction `{i | 0 < h' i} ⊆ backwardBasin P J` in Schneider's theorem. -/
@[expose] noncomputable def finThreeSchneiderSharpness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 0, 0], ![0, 3 / 4, 0], ![0, 1 / 8, 1 / 2]]

theorem finThreeSchneiderSharpness_def :
    finThreeSchneiderSharpness =
      Matrix.of ![![(1 / 2 : ℝ), 0, 0], ![0, 3 / 4, 0], ![0, 1 / 8, 1 / 2]] := by rfl

private lemma pow_eq_zero_of_row_zero {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {i : S} (hi : ∀ j, j ≠ i → A i j = 0) :
    ∀ (k : ℕ) (j : S), j ≠ i → (A ^ k) i j = 0 := fun k ↦ by
  induction k with
  | zero => intro j hj; simp [Ne.symm hj]
  | succ k ih =>
    intro j hj; rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : l = i <;> [subst hli; skip] <;> [rw [ih j hj, mul_zero]; rw [hi l hli, zero_mul]]

private lemma pow_eq_zero_of_col_zero {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {j : S} (hj : ∀ i, i ≠ j → A i j = 0) :
    ∀ (k : ℕ) (i : S), i ≠ j → (A ^ k) i j = 0 := fun k ↦ by
  induction k with
  | zero => intro i hi; simp [hi]
  | succ k ih =>
    intro i hi; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l = j <;> [subst hlj; skip] <;> [rw [ih i hi, zero_mul]; rw [hj l hlj, mul_zero]]

private lemma perronRoot_singleton_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n}
    (hxx : 0 < A x x) [Fintype ({x} : Set (Fin n))] :
    perronRoot (A.submatrixClass {x}) = A x x := by
  have hirr : (A.submatrixClass {x}).IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess fun a b ↦ by
      rw [submatrixClass_apply, a.2, b.2]; exact hxx.le]
    exact fun a b ↦ ⟨1, le_rfl, by rw [pow_one, submatrixClass_apply, a.2, b.2]; exact hxx⟩
  refine perronRoot_eq_of_isIrreducible_mulVec hirr hxx.le (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext a; have huniv : (Finset.univ : Finset ({x} : Set (Fin n))) = {⟨x, rfl⟩} := by
    ext b; simp [Subtype.ext_iff]
  simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
    Pi.smul_apply, smul_eq_mul, mul_one, Set.mem_singleton_iff.mp a.2]

/-- Verification of `finTwoPollettWitness`: sub-Markov, cemetery access, maximal classes `{0}` and
`{1}` with Perron roots `1/2` and `1/4`, and exact QSD set `{![0, 1], ![1/2, 1/2]}`. -/
theorem finTwoPollettWitness_properties :
    IsSubMarkov finTwoPollettWitness ∧ HasCemeteryAccess finTwoPollettWitness ∧
      IsMaximalClass finTwoPollettWitness ({0} : Set (Fin 2)) ∧
      IsMaximalClass finTwoPollettWitness ({1} : Set (Fin 2)) ∧
      {ν : Fin 2 → ℝ | IsQuasiStationary finTwoPollettWitness ν} =
        {![0, 1], ![(1 / 2 : ℝ), 1 / 2]} := by
  set P := finTwoPollettWitness
  have hP : IsSubMarkov P := (isSubMarkov_iff P).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, finTwoPollettWitness_def],
     fun i ↦ by fin_cases i <;> norm_num [P, finTwoPollettWitness_def, Fin.sum_univ_two]⟩
  have hacc : HasCemeteryAccess P :=
    (hasCemeteryAccess_iff_exists_killingProb_pos hP.isRowSubstochastic).mpr fun i ↦
      ⟨i, ⟨0, by simp⟩, by fin_cases i <;>
        norm_num [P, finTwoPollettWitness_def, killingProb_apply, Fin.sum_univ_two]⟩
  have hno10 : ¬ ReflReach P 1 0 := fun ⟨k, hk⟩ ↦ by
    linarith [pow_eq_zero_of_row_zero (A := P) (i := (1 : Fin 2))
      (fun j hj ↦ by fin_cases j <;> [norm_num [P, finTwoPollettWitness_def]; exact absurd rfl hj])
      k 0 (by decide)]
  have hC : ∀ x : Fin 2, IsCommClass P ({x} : Set (Fin 2)) := fun x ↦
    ⟨⟨x, rfl⟩, fun a ha b hb ↦ by rw [ha, hb]; exact ReflCommunicates.refl P x,
      fun a ha k hk hcomm ↦ by
        rw [Set.mem_singleton_iff] at ha; rw [ha] at hcomm
        fin_cases x <;> fin_cases k <;> [exact hk rfl; exact hno10 hcomm.2;
          exact hno10 hcomm.1; exact hk rfl]⟩
  have hρ (x : Fin 2) [Fintype ({x} : Set (Fin 2))] : perronRoot (P.submatrixClass {x}) = P x x :=
    perronRoot_singleton_fin (by fin_cases x <;> norm_num [P, finTwoPollettWitness_def])
  have hM1 : IsMaximalClass P ({1} : Set (Fin 2)) :=
    ((isClosedSet_iff_eq_zero hP.nonneg _).mpr fun i hi j hj ↦ by
      rw [Set.mem_singleton_iff] at hi; subst hi
      fin_cases j <;> [norm_num [P, finTwoPollettWitness_def]; exact absurd rfl hj]).isMaximalClass
      (hC 1)
  have hM0 : IsMaximalClass P ({0} : Set (Fin 2)) := by
    refine ⟨hC 0, fun K hK ⟨hne, i, hi, k, hk, _⟩ _ _ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hi; subst hi
    have hk1 : k = 1 := by
      fin_cases k <;> [exact absurd ((hC 0).eq_of_mem_of_mem hK rfl hk) hne; rfl]
    subst hk1; obtain rfl := hK.eq_of_mem_of_mem (hC 1) hk rfl
    rw [hρ 0, hρ 1]; norm_num [P, finTwoPollettWitness_def]
  have hdist : ∀ ⦃I J : Set (Fin 2)⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J],
        perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J) := by
    intro I J hI hJ hne _ _; obtain ⟨x, hx⟩ := hI.1.1; obtain ⟨y, hy⟩ := hJ.1.1
    obtain rfl := hI.1.eq_of_mem_of_mem (hC x) hx rfl
    obtain rfl := hJ.1.eq_of_mem_of_mem (hC y) hy rfl
    rw [hρ x, hρ y]; fin_cases x <;> fin_cases y <;>
      first | exact absurd rfl hne | norm_num [P, finTwoPollettWitness_def]
  have hν1 : IsQuasiStationary P ![0, 1] := (isQuasiStationary_iff_vecMul_eq_smul P _).mpr
    ⟨isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
      1 / 4, by ext j; fin_cases j <;>
        norm_num [P, finTwoPollettWitness_def, vecMul, dotProduct, Fin.sum_univ_two]⟩
  have hν0 : IsQuasiStationary P ![(1 / 2 : ℝ), 1 / 2] :=
    (isQuasiStationary_iff_vecMul_eq_smul P _).mpr
      ⟨isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
        1 / 2, by ext j; fin_cases j <;>
          norm_num [P, finTwoPollettWitness_def, vecMul, dotProduct, Fin.sum_univ_two]⟩
  refine ⟨hP, hacc, hM0, hM1, Set.Subset.antisymm ?_
    fun ν hν ↦ by rcases hν with rfl | rfl <;> assumption⟩
  intro ν hν
  obtain ⟨J, ⟨hJ_max, rfl⟩, _⟩ := existsUnique_maximalClass_of_isQuasiStationary hP hdist hν
  obtain ⟨x, hx⟩ := hJ_max.1.1
  obtain rfl := hJ_max.1.eq_of_mem_of_mem (hC x) hx rfl; classical
  have _ : Fintype ({x} : Set (Fin 2)) := Fintype.ofFinite _
  fin_cases x <;> [right; left]
  · exact ((isQuasiStationary_qsdOfMaximal hP hdist hJ_max).2.2.2.2 ![(1 / 2 : ℝ), 1 / 2] hν0
      (by rw [hρ]; ext j; fin_cases j <;>
        norm_num [P, finTwoPollettWitness_def, vecMul, dotProduct, Fin.sum_univ_two])).symm
  · exact ((isQuasiStationary_qsdOfMaximal hP hdist hJ_max).2.2.2.2 ![0, 1] hν1
      (by rw [hρ]; ext j; fin_cases j <;>
        norm_num [P, finTwoPollettWitness_def, vecMul, dotProduct, Fin.sum_univ_two])).symm

/-- Verification of `finThreeSchneiderSharpness`: sub-Markov, cemetery access, pairwise distinct
maximal Perron roots (`1/2 ≠ 3/4`), distinguished class `{0}` with `backwardBasin {0} = {0}`, yet
admitting two linearly independent nonnegative right `(1/2)`-eigenvectors `![1, 0, 0]` and
`![1, 0, 1]` whose second support `{0, 2}` strictly exceeds `backwardBasin {0}`. -/
theorem finThreeSchneiderSharpness_properties :
    IsSubMarkov finThreeSchneiderSharpness ∧ HasCemeteryAccess finThreeSchneiderSharpness ∧
      (∀ ⦃I J : Set (Fin 3)⦄, IsMaximalClass finThreeSchneiderSharpness I →
        IsMaximalClass finThreeSchneiderSharpness J → I ≠ J → ∀ [Fintype I] [Fintype J],
          perronRoot (finThreeSchneiderSharpness.submatrixClass I) ≠
            perronRoot (finThreeSchneiderSharpness.submatrixClass J)) ∧
      IsDistinguishedClass finThreeSchneiderSharpness ({0} : Set (Fin 3)) ∧
      backwardBasin finThreeSchneiderSharpness ({0} : Set (Fin 3)) = ({0} : Set (Fin 3)) ∧
      finThreeSchneiderSharpness *ᵥ ![(1 : ℝ), 0, 0] = (1 / 2 : ℝ) • ![(1 : ℝ), 0, 0] ∧
      finThreeSchneiderSharpness *ᵥ ![(1 : ℝ), 0, 1] = (1 / 2 : ℝ) • ![(1 : ℝ), 0, 1] ∧
      {i : Fin 3 | 0 < (![(1 : ℝ), 0, 1] : Fin 3 → ℝ) i} ≠
        backwardBasin finThreeSchneiderSharpness ({0} : Set (Fin 3)) ∧
      ¬ ∃ c : ℝ, (![(1 : ℝ), 0, 1] : Fin 3 → ℝ) = c • ![(1 : ℝ), 0, 0] := by
  set P := finThreeSchneiderSharpness
  have hP : IsSubMarkov P := (isSubMarkov_iff P).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, finThreeSchneiderSharpness_def],
     fun i ↦ by fin_cases i <;> norm_num [P, finThreeSchneiderSharpness_def, Fin.sum_univ_three]⟩
  have hacc : HasCemeteryAccess P :=
    (hasCemeteryAccess_iff_exists_killingProb_pos hP.isRowSubstochastic).mpr fun i ↦
      ⟨i, ⟨0, by simp⟩, by fin_cases i <;>
        norm_num [P, finThreeSchneiderSharpness_def, killingProb_apply, Fin.sum_univ_three]⟩
  have hpow_col0 := pow_eq_zero_of_col_zero (A := P) (j := (0 : Fin 3)) fun i hi ↦ by
    fin_cases i <;> [exact absurd rfl hi; norm_num [P, finThreeSchneiderSharpness_def];
      norm_num [P, finThreeSchneiderSharpness_def]]
  have hpow_row0 := pow_eq_zero_of_row_zero (A := P) (i := (0 : Fin 3)) fun j hj ↦ by
    fin_cases j <;> [exact absurd rfl hj; norm_num [P, finThreeSchneiderSharpness_def];
      norm_num [P, finThreeSchneiderSharpness_def]]
  have hpow_row1 := pow_eq_zero_of_row_zero (A := P) (i := (1 : Fin 3)) fun j hj ↦ by
    fin_cases j <;> [norm_num [P, finThreeSchneiderSharpness_def]; exact absurd rfl hj;
      norm_num [P, finThreeSchneiderSharpness_def]]
  have hpow_col2 := pow_eq_zero_of_col_zero (A := P) (j := (2 : Fin 3)) fun i hi ↦ by
    fin_cases i <;> [norm_num [P, finThreeSchneiderSharpness_def];
      norm_num [P, finThreeSchneiderSharpness_def]; exact absurd rfl hi]
  have hC : ∀ x : Fin 3, IsCommClass P ({x} : Set (Fin 3)) := fun x ↦
    ⟨⟨x, rfl⟩, fun a ha b hb ↦ by rw [ha, hb]; exact ReflCommunicates.refl P x,
      fun a ha k hk ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha; subst a
        have hxk : x ≠ k := fun h ↦ hk (h ▸ rfl)
        fin_cases x <;> dsimp at hm₁ hm₂ hxk <;>
          [linarith [hpow_row0 m₁ k (Ne.symm hxk)];
           linarith [hpow_row1 m₁ k (Ne.symm hxk)];
           linarith [hpow_col2 m₂ k (Ne.symm hxk)]]⟩
  have hρ (x : Fin 3) [Fintype ({x} : Set (Fin 3))] : perronRoot (P.submatrixClass {x}) = P x x :=
    perronRoot_singleton_fin (by fin_cases x <;> norm_num [P, finThreeSchneiderSharpness_def])
  have hnotM2 : ¬ IsMaximalClass P ({2} : Set (Fin 3)) := by
    intro hM; classical
    have _ : Fintype ({2} : Set (Fin 3)) := Fintype.ofFinite _
    have _ : Fintype ({1} : Set (Fin 3)) := Fintype.ofFinite _
    have hne21 : ({2} : Set (Fin 3)) ≠ {1} := fun heq ↦ by
      have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := heq ▸ rfl; simp at this
    have hlt := hM.2 {1} (hC 1) ⟨hne21, 2, rfl, 1, rfl,
      reflReach_of_pos (by norm_num [P, finThreeSchneiderSharpness_def])⟩
    rw [hρ 1, hρ 2] at hlt; norm_num [P, finThreeSchneiderSharpness_def] at hlt
  have hdist : ∀ ⦃I J : Set (Fin 3)⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J],
        perronRoot (P.submatrixClass I) ≠ perronRoot (P.submatrixClass J) := by
    intro I J hI hJ hne _ _; obtain ⟨x, hx⟩ := hI.1.1; obtain ⟨y, hy⟩ := hJ.1.1
    obtain rfl := hI.1.eq_of_mem_of_mem (hC x) hx rfl
    obtain rfl := hJ.1.eq_of_mem_of_mem (hC y) hy rfl
    rw [hρ x, hρ y]; fin_cases x <;> fin_cases y <;>
      first | exact absurd rfl hne | exact absurd hI hnotM2 | exact absurd hJ hnotM2
            | norm_num [P, finThreeSchneiderSharpness_def]
  have hbasin0 : backwardBasin P ({0} : Set (Fin 3)) = ({0} : Set (Fin 3)) := by
    refine Set.Subset.antisymm (fun i hi ↦ ?_) (subset_backwardBasin P {0})
    obtain ⟨j, hj, ⟨k, hk⟩⟩ := (mem_backwardBasin_iff P {0} i).mp hi
    rw [Set.mem_singleton_iff] at hj ⊢; subst hj; by_contra hi0; linarith [hpow_col0 k i hi0]
  have hdist0 : IsDistinguishedClass P ({0} : Set (Fin 3)) := (isDistinguishedClass_def P {0}).mpr
    ⟨hC 0, fun K hK hne ⟨i, hiK, j, hj0, hij⟩ _ _ ↦ by
      have hi_mem : i ∈ backwardBasin P {0} := (mem_backwardBasin_iff P {0} i).mpr ⟨j, hj0, hij⟩
      rw [hbasin0, Set.mem_singleton_iff] at hi_mem; subst hi_mem
      exact absurd (hK.eq_of_mem_of_mem (hC 0) hiK rfl) hne⟩
  refine ⟨hP, hacc, hdist, hdist0, hbasin0, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [P, finThreeSchneiderSharpness_def, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      norm_num [P, finThreeSchneiderSharpness_def, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hbasin0]; intro heq
    have hmem : (2 : Fin 3) ∈ {i : Fin 3 | 0 < (![(1 : ℝ), 0, 1] : Fin 3 → ℝ) i} := by norm_num
    rw [heq, Set.mem_singleton_iff] at hmem; exact absurd hmem (by decide)
  · rintro ⟨c, hc⟩; have h2 := congrFun hc 2; norm_num at h2

end Witnesses
end PaperLib.Matrix
