module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import PaperLib.InformationTheory.EntanglementAssistedCode.LinearCodeHull

/-!
# Unit-Infinity Extended Generalized Reed–Solomon Codes and Dual Hull Criteria

This module formalizes the unit-infinity extended Generalized Reed–Solomon code
`unitExtGrsCode α v k` on coordinate set `Option ι`, mapping each polynomial `f` of degree `< k`
to `(some i ↦ v_i f(α_i), none ↦ [X^{k-1}] f)`, proves its `[|ι| + 1, k, |ι| + 2 - k]` MDS bounds
and explicit Euclidean dual, and establishes polynomial characterizations of when a codeword of
`grsCode α v k` or `unitExtGrsCode α v k` belongs to its Euclidean or `σ`-Galois (Hermitian) dual.

## Main declarations

* `TauCeti.LinearCode.unitExtGrsEval`: the evaluation-and-top-coefficient linear map on
  `Polynomial.degreeLT F k` into `Option ι → F`.
* `TauCeti.LinearCode.unitExtGrsCode`: the unit-infinity extended GRS code of length `|ι| + 1`.
* `TauCeti.LinearCode.dualUnitExtGrsEval`: the dual evaluation linear map into `Option ι → F` with
  coordinate `none` equal to `- [X^{|ι| - k}] g`.

* `TauCeti.LinearCode.finrank_unitExtGrsCode`, `TauCeti.LinearCode.hammingMinDist_unitExtGrsCode`,
  `TauCeti.LinearCode.isMDS_unitExtGrsCode`: exact MDS parameters `[|ι| + 1, k, |ι| + 2 - k]`.
* `TauCeti.LinearCode.sum_grsNodalUnit_mul_eval_eq_coeff`: barycentric top-coefficient identity
  `∑ i, grsNodalUnit hα i * p.eval (α i) = p.coeff (|ι| - 1)` for `deg p < |ι|`.
* `TauCeti.LinearCode.euclideanDual_unitExtGrsCode`: explicit Euclidean dual of `unitExtGrsCode`.
* `TauCeti.LinearCode.mem_euclideanDual_grsCode_eval_iff`,
  `TauCeti.LinearCode.mem_euclideanDual_unitExtGrsCode_eval_iff`,
  `TauCeti.LinearCode.mem_galoisDual_grsCode_eval_iff`, and
  `TauCeti.LinearCode.mem_galoisDual_unitExtGrsCode_eval_iff`: polynomial characterizations of
  membership in the Euclidean and Galois/Hermitian duals (and thus in the Euclidean and Hermitian
  hulls) of GRS and unit-extended GRS codes.
-/

public section

noncomputable section

namespace TauCeti

namespace LinearCode

open Module Polynomial

/-! ### 1. Definition of Unit-Infinity Extended GRS Codes -/

section Definitions

variable {F ι : Type*} [Field F]

/-- The linear evaluation map `Polynomial.degreeLT F k →ₗ[F] (Option ι → F)` sending `f` to
`v i * f.eval (α i)` at `some i` and `f.coeff (k - 1)` at `none` (the point at infinity). -/
def unitExtGrsEval (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (Option ι → F) where
  toFun f o := Option.elim o ((f : F[X]).coeff (k - 1)) fun i ↦ (v i : F) * (f : F[X]).eval (α i)
  map_add' f g := by
    ext o
    cases o <;> simp [mul_add]
  map_smul' c f := by
    ext o
    cases o <;> simp [mul_left_comm]

/-- Defining formula for `unitExtGrsEval`. -/
theorem unitExtGrsEval_def (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (o : Option ι) :
    unitExtGrsEval α v k f o =
      Option.elim o ((f : F[X]).coeff (k - 1)) fun i ↦ (v i : F) * (f : F[X]).eval (α i) := by rfl

/-- Evaluation of `unitExtGrsEval` at a finite coordinate `some i`. -/
@[simp, grind =]
theorem unitExtGrsEval_apply_some (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) :
    unitExtGrsEval α v k f (some i) = (v i : F) * (f : F[X]).eval (α i) := by rfl

/-- Evaluation of `unitExtGrsEval` at the point at infinity `none`. -/
@[simp, grind =]
theorem unitExtGrsEval_apply_none (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) :
    unitExtGrsEval α v k f none = (f : F[X]).coeff (k - 1) := by rfl

/-- The **unit-infinity extended Generalized Reed–Solomon code** `GRS_k(α, v, ∞)` on `Option ι`,
defined as the range of `unitExtGrsEval α v k`. -/
def unitExtGrsCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) : LinearCode F (Option ι) :=
  LinearMap.range (unitExtGrsEval α v k)

/-- Defining equation `unitExtGrsCode α v k = LinearMap.range (unitExtGrsEval α v k)`. -/
theorem unitExtGrsCode_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    unitExtGrsCode α v k = LinearMap.range (unitExtGrsEval α v k) := by rfl

/-- Membership characterization for `unitExtGrsCode α v k`. -/
theorem mem_unitExtGrsCode {α : ι → F} {v : ι → Fˣ} {k : ℕ} {x : Option ι → F} :
    x ∈ unitExtGrsCode α v k ↔
      ∃ f ∈ Polynomial.degreeLT F k,
        (∀ i : ι, (v i : F) * f.eval (α i) = x (some i)) ∧ f.coeff (k - 1) = x none := by
  rw [unitExtGrsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ ↦ rfl, rfl⟩
  · rintro ⟨f, hf, hsome, hnone⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    ext o
    cases o with
    | none => exact hnone
    | some i => exact hsome i

/-- At `k = 0`, `unitExtGrsCode α v 0` is the zero code `⊥`. -/
@[simp]
theorem unitExtGrsCode_zero (α : ι → F) (v : ι → Fˣ) :
    unitExtGrsCode α v 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨f, hf, hsome, hnone⟩ := mem_unitExtGrsCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  subst hf0
  rw [Submodule.mem_bot]
  ext o
  cases o with
  | none => simpa using hnone.symm
  | some i => simpa using (hsome i).symm

end Definitions

/-! ### 2. Dimension, Minimum Distance, and MDS Property -/

section Parameters

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Helper: if `f ∈ Polynomial.degreeLT F k` (`1 ≤ k`) has `f.coeff (k - 1) = 0`, then
`f ∈ Polynomial.degreeLT F (k - 1)`. -/
theorem mem_degreeLT_pred_of_coeff_eq_zero {k : ℕ} (hk1 : 1 ≤ k) {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (hcoeff : f.coeff (k - 1) = 0) :
    f ∈ Polynomial.degreeLT F (k - 1) := by
  rw [Polynomial.mem_degreeLT] at hf ⊢
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hf ⊢
    have hne : f.natDegree ≠ k - 1 := by
      intro heq
      apply Polynomial.leadingCoeff_ne_zero.mpr hf0
      rw [Polynomial.leadingCoeff, heq, hcoeff]
    omega

/-- `unitExtGrsEval α v k` is injective whenever `α` is injective and `k ≤ Fintype.card ι + 1`. -/
theorem injective_unitExtGrsEval {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Function.Injective (unitExtGrsEval α v k) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  rw [Submodule.mem_bot]
  ext1
  by_cases hk0 : k = 0
  · subst hk0
    have hmem := f.2
    rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hmem
    exact Polynomial.degree_eq_bot.mp (by
      cases hdeg : (f : F[X]).degree with
      | bot => rfl
      | coe d =>
        rw [hdeg] at hmem
        exact absurd hmem (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  · have hk1 : 1 ≤ k := by omega
    have hnone : (f : F[X]).coeff (k - 1) = 0 := by
      simpa using congrFun hf none
    have hpred : (f : F[X]) ∈ Polynomial.degreeLT F (k - 1) :=
      mem_degreeLT_pred_of_coeff_eq_zero hk1 f.2 hnone
    have hzero_eval : grsEvalLinearMap α v (k - 1) ⟨(f : F[X]), hpred⟩ = 0 := by
      ext i
      simpa [grsEvalLinearMap_apply] using congrFun hf (some i)
    have hinj := injective_grsEvalLinearMap hα v (k := k - 1) (by omega)
    have hsub : (⟨(f : F[X]), hpred⟩ : Polynomial.degreeLT F (k - 1)) = 0 :=
      hinj (hzero_eval.trans (map_zero _).symm)
    simpa only [Submodule.coe_zero] using
      congrArg (Subtype.val : Polynomial.degreeLT F (k - 1) → F[X]) hsub

/-- Exact dimension formula `finrank F (unitExtGrsCode α v k) = k` for `k ≤ Fintype.card ι + 1`. -/
@[simp]
theorem finrank_unitExtGrsCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    finrank F (unitExtGrsCode α v k) = k := by
  rw [unitExtGrsCode_def, LinearMap.finrank_range_of_inj (injective_unitExtGrsEval hα v hk),
    (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]

/-- For `1 ≤ k ≤ Fintype.card ι + 1`, `unitExtGrsCode α v k` is nonzero. -/
theorem unitExtGrsCode_ne_bot {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    unitExtGrsCode α v k ≠ ⊥ := by
  intro hbot
  have hdim := finrank_unitExtGrsCode hα v hk
  rw [hbot, finrank_bot] at hdim
  omega

/-- For `k ≤ Fintype.card ι`, `unitExtGrsCode α v k` is a proper code (`≠ ⊤`). -/
theorem unitExtGrsCode_ne_top {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    unitExtGrsCode α v k ≠ ⊤ := by
  intro htop
  have hle : k ≤ Fintype.card ι + 1 := by omega
  have hdim := finrank_unitExtGrsCode hα v hle
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_option] at hdim
  omega

/-- Every nonzero codeword `unitExtGrsEval α v k f` (`f ≠ 0`, `1 ≤ k ≤ |ι| + 1`) has Hamming weight
at least `Fintype.card ι + 2 - k`. -/
theorem card_add_two_sub_le_hammingNorm_unitExtGrsEval [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1)
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    Fintype.card ι + 2 - k ≤ hammingNorm (unitExtGrsEval α v k f) := by
  classical
  have hp0 : (f : F[X]) ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  by_cases htop : (f : F[X]).coeff (k - 1) = 0
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      subst hk_eq
      have hdeg := f.2
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hdeg
      have hnd : (f : F[X]).natDegree = 0 := by omega
      apply Polynomial.leadingCoeff_ne_zero.mpr hp0
      rw [Polynomial.leadingCoeff, hnd]
      exact htop
    have hpred : (f : F[X]) ∈ Polynomial.degreeLT F (k - 1) :=
      mem_degreeLT_pred_of_coeff_eq_zero hk1 f.2 htop
    have hfnz : (⟨(f : F[X]), hpred⟩ : Polynomial.degreeLT F (k - 1)) ≠ 0 :=
      fun h ↦ hp0 (congrArg Subtype.val h)
    have hbase := card_sub_add_one_le_hammingNorm_grsEvalLinearMap hα v
      (k := k - 1) (by omega) (by omega) hfnz
    have hle : hammingNorm (grsEvalLinearMap α v (k - 1) ⟨(f : F[X]), hpred⟩) ≤
        hammingNorm (unitExtGrsEval α v k f) := by
      simp only [hammingNorm]
      refine Finset.card_le_card_of_injOn some (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Option.some.inj h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        grsEvalLinearMap_apply, unitExtGrsEval_apply_some] at hi ⊢
      exact hi
    omega
  · by_cases hcard_lt : Fintype.card ι + 1 = k
    · subst hcard_lt
      have hnone_mem : (none : Option ι) ∈
          Finset.univ.filter (fun o ↦ unitExtGrsEval α v (Fintype.card ι + 1) f o ≠ 0) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, htop⟩
      have hpos : 1 ≤ hammingNorm (unitExtGrsEval α v (Fintype.card ι + 1) f) :=
        Finset.card_pos.mpr ⟨none, hnone_mem⟩
      omega
    · have hk_le : k ≤ Fintype.card ι := by omega
      have hbase := card_sub_add_one_le_hammingNorm_grsEvalLinearMap hα v hk1 hk_le hf0
      let S_some : Finset (Option ι) :=
        (Finset.univ.filter (fun i ↦ grsEvalLinearMap α v k f i ≠ 0)).map
          ⟨some, Option.some_injective ι⟩
      let S_all : Finset (Option ι) :=
        Finset.univ.filter (fun o ↦ unitExtGrsEval α v k f o ≠ 0)
      have hsub : insert none S_some ⊆ S_all := by
        intro o ho
        rcases Finset.mem_insert.mp ho with rfl | ho'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩
        · rcases Finset.mem_map.mp ho' with ⟨i, hi, rfl⟩
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa only [Function.Embedding.coeFn_mk, unitExtGrsEval_apply_some,
            grsEvalLinearMap_apply] using hi.2
      have hnotMem : none ∉ S_some := by simp [S_some]
      have hcard_ins : (insert none S_some).card = hammingNorm (grsEvalLinearMap α v k f) + 1 := by
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map]
        rfl
      have hle : (insert none S_some).card ≤ hammingNorm (unitExtGrsEval α v k f) :=
        Finset.card_le_card hsub
      omega

/-- Exact minimum Hamming distance `Fintype.card ι + 2 - k` of `unitExtGrsCode α v k` for
`1 ≤ k ≤ Fintype.card ι + 1`. -/
@[simp]
theorem hammingMinDist_unitExtGrsCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    (unitExtGrsCode α v k : Set (Option ι → F)).hammingMinDist = Fintype.card ι + 2 - k := by
  have hne : unitExtGrsCode α v k ≠ ⊥ := unitExtGrsCode_ne_bot hα v hk1 hk
  have hne_add : (unitExtGrsCode α v k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : Fintype.card ι + 2 - k ≤
      ((unitExtGrsCode α v k).toAddSubgroup : Set (Option ι → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, unitExtGrsCode_def, LinearMap.mem_range] at hx
    obtain ⟨f, rfl⟩ := hx
    have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
    exact card_add_two_sub_le_hammingNorm_unitExtGrsEval hα v hk1 hk hf0
  have hlow : Fintype.card ι + 2 - k ≤
      (unitExtGrsCode α v k : Set (Option ι → F)).hammingMinDist := by
    simpa only [Submodule.coe_toAddSubgroup] using hlb
  have hsing := finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_unitExtGrsCode hα v hk, Fintype.card_option] at hsing
  omega

/-- **MDS theorem for unit-infinity extended GRS codes**: for `1 ≤ k ≤ Fintype.card ι + 1`,
`unitExtGrsCode α v k` is an `[|ι| + 1, k, |ι| + 2 - k]` MDS code. -/
theorem isMDS_unitExtGrsCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    IsMDS (unitExtGrsCode α v k) := by
  rw [isMDS_iff_of_ne_bot (unitExtGrsCode_ne_bot hα v hk1 hk),
    finrank_unitExtGrsCode hα v hk, hammingMinDist_unitExtGrsCode hα v hk1 hk,
    Fintype.card_option]
  omega

end Parameters

/-! ### 3. Barycentric Top-Coefficient Identity and Explicit Euclidean Dual -/

section Duality

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Barycentric top-coefficient identity**: for an injective evaluation locus `α : ι → F` and any
polynomial `p : F[X]` with `p.degree < ↑(Fintype.card ι)`,
`∑ i : ι, (grsNodalUnit hα i : F) * p.eval (α i) = p.coeff (Fintype.card ι - 1)`. -/
theorem sum_grsNodalUnit_mul_eval_eq_coeff {α : ι → F} (hα : Function.Injective α)
    {p : F[X]} (hp : p.degree < ↑(Fintype.card ι)) :
    ∑ i : ι, (grsNodalUnit hα i : F) * p.eval (α i) = p.coeff (Fintype.card ι - 1) := by
  classical
  have hp' : p.degree < ↑(Finset.univ : Finset ι).card := by
    rwa [Finset.card_univ]
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn hp'
  rw [Finset.card_univ] at hlag
  refine Eq.trans ?_ hlag.symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_grsNodalUnit, div_eq_mul_inv, mul_comm, Finset.prod_inv_distrib]

/-- The dual evaluation linear map `Polynomial.degreeLT F (|ι| + 1 - k) →ₗ[F] (Option ι → F)` for
`unitExtGrsCode α v k`, sending `g` to `grsDualMultiplier hα v i * g.eval (α i)` at `some i` and
`- g.coeff (|ι| - k)` at `none`. -/
def dualUnitExtGrsEval {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F (Fintype.card ι + 1 - k) →ₗ[F] (Option ι → F) where
  toFun g o :=
    Option.elim o (-(g : F[X]).coeff (Fintype.card ι - k))
      fun i ↦ (grsDualMultiplier hα v i : F) * (g : F[X]).eval (α i)
  map_add' f g := by
    ext o
    cases o
    · simp [add_comm]
    · simp [mul_add]
  map_smul' c g := by
    ext o
    cases o <;> simp [mul_left_comm]

/-- Defining formula for `dualUnitExtGrsEval`. -/
theorem dualUnitExtGrsEval_def {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (k : ℕ)
    (g : Polynomial.degreeLT F (Fintype.card ι + 1 - k)) (o : Option ι) :
    dualUnitExtGrsEval hα v k g o =
      Option.elim o (-(g : F[X]).coeff (Fintype.card ι - k))
        fun i ↦ (grsDualMultiplier hα v i : F) * (g : F[X]).eval (α i) := by rfl

/-- Evaluation of `dualUnitExtGrsEval` at `some i`. -/
@[simp, grind =]
theorem dualUnitExtGrsEval_apply_some {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (k : ℕ) (g : Polynomial.degreeLT F (Fintype.card ι + 1 - k)) (i : ι) :
    dualUnitExtGrsEval hα v k g (some i) =
      (grsDualMultiplier hα v i : F) * (g : F[X]).eval (α i) := by rfl

/-- Evaluation of `dualUnitExtGrsEval` at `none`. -/
@[simp, grind =]
theorem dualUnitExtGrsEval_apply_none {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (k : ℕ) (g : Polynomial.degreeLT F (Fintype.card ι + 1 - k)) :
    dualUnitExtGrsEval hα v k g none = -(g : F[X]).coeff (Fintype.card ι - k) := by rfl

/-- `dualUnitExtGrsEval hα v k` is injective for `1 ≤ k ≤ Fintype.card ι`. -/
theorem injective_dualUnitExtGrsEval {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    Function.Injective (dualUnitExtGrsEval hα v k) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  rw [Submodule.mem_bot]
  ext1
  have hnone : (g : F[X]).coeff (Fintype.card ι - k) = 0 :=
    neg_eq_zero.mp (by simpa using congrFun hg none)
  have hsub_eq : Fintype.card ι + 1 - k - 1 = Fintype.card ι - k := by omega
  have hpred : (g : F[X]) ∈ Polynomial.degreeLT F (Fintype.card ι + 1 - k - 1) :=
    mem_degreeLT_pred_of_coeff_eq_zero (by omega) g.2 (by rwa [hsub_eq])
  rw [hsub_eq] at hpred
  have hzero_eval :
      grsEvalLinearMap α (grsDualMultiplier hα v) (Fintype.card ι - k) ⟨(g : F[X]), hpred⟩ = 0 := by
    ext i
    simpa [grsEvalLinearMap_apply] using congrFun hg (some i)
  have hinj := injective_grsEvalLinearMap hα (grsDualMultiplier hα v)
    (k := Fintype.card ι - k) (by omega)
  have hsub :
      (⟨(g : F[X]), hpred⟩ : Polynomial.degreeLT F (Fintype.card ι - k)) = 0 :=
    hinj (hzero_eval.trans (map_zero _).symm)
  simpa only [Submodule.coe_zero] using
    congrArg (Subtype.val : Polynomial.degreeLT F (Fintype.card ι - k) → F[X]) hsub

/-- Top-degree product coefficient: for `f ∈ degreeLT F (a + 1)` and `g ∈ degreeLT F (b + 1)`,
then `(f * g).coeff (a + b) = f.coeff a * g.coeff b`. -/
theorem coeff_mul_of_mem_degreeLT {a b : ℕ} {f g : F[X]}
    (hf : f ∈ Polynomial.degreeLT F (a + 1)) (hg : g ∈ Polynomial.degreeLT F (b + 1)) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [Polynomial.mem_degreeLT] at hf hg
  rw [Polynomial.coeff_mul]
  have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single (a, b)]
  · intro pq hpq hne
    have hab : pq.1 + pq.2 = a + b := Finset.mem_antidiagonal.mp hpq
    by_cases hgt : a < pq.1
    · have h0 : f.coeff pq.1 = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hf (Nat.cast_le.mpr (by omega)))
      rw [h0, zero_mul]
    · have hgt2 : b < pq.2 := by
        have hne1 : pq.1 ≠ a := fun h1 ↦ hne (Prod.ext h1 (by omega))
        omega
      have h0 : g.coeff pq.2 = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hg (Nat.cast_le.mpr (by omega)))
      rw [h0, mul_zero]
  · intro hnot
    exact absurd hmem hnot

/-- **Explicit Euclidean dual of `unitExtGrsCode`**: for `1 ≤ k ≤ Fintype.card ι`,
`Submodule.euclideanDual (unitExtGrsCode α v k) = LinearMap.range (dualUnitExtGrsEval hα v k)`. -/
theorem euclideanDual_unitExtGrsCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    Submodule.euclideanDual (unitExtGrsCode α v k) =
      LinearMap.range (dualUnitExtGrsEval hα v k) := by
  have hle : LinearMap.range (dualUnitExtGrsEval hα v k) ≤
      Submodule.euclideanDual (unitExtGrsCode α v k) := by
    rintro y ⟨g, rfl⟩
    rw [Submodule.mem_euclideanDual]
    rintro x ⟨f, rfl⟩
    rw [dotProduct, Fintype.sum_option]
    simp only [unitExtGrsEval_apply_none, dualUnitExtGrsEval_apply_none,
      unitExtGrsEval_apply_some, dualUnitExtGrsEval_apply_some]
    have hsum : ∑ i : ι, ((v i : F) * (f : F[X]).eval (α i)) *
        ((grsDualMultiplier hα v i : F) * (g : F[X]).eval (α i)) =
        ∑ i : ι, (grsNodalUnit hα i : F) * ((f : F[X]) * (g : F[X])).eval (α i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coe_grsDualMultiplier, Polynomial.eval_mul]
      have hv : (v i : F) * (↑(v i)⁻¹ : F) = 1 := Units.mul_inv (v i)
      calc ((v i : F) * (f : F[X]).eval (α i)) *
            (((↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F)) * (g : F[X]).eval (α i))
          = ((v i : F) * (↑(v i)⁻¹ : F)) *
              ((grsNodalUnit hα i : F) * ((f : F[X]).eval (α i) * (g : F[X]).eval (α i))) := by
              ring
        _ = (grsNodalUnit hα i : F) * ((f : F[X]).eval (α i) * (g : F[X]).eval (α i)) := by
              rw [hv, one_mul]
    have hdeg : ((f : F[X]) * (g : F[X])).degree < ↑(Fintype.card ι) := by
      by_cases hfg0 : (f : F[X]) * (g : F[X]) = 0
      · rw [hfg0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hf0 : (f : F[X]) ≠ 0 := left_ne_zero_of_mul hfg0
        have hg0 : (g : F[X]) ≠ 0 := right_ne_zero_of_mul hfg0
        have hdf : (f : F[X]).natDegree < k :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
        have hdg : (g : F[X]).natDegree < Fintype.card ι + 1 - k :=
          (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp g.2)
        rw [Polynomial.degree_eq_natDegree hfg0, Polynomial.natDegree_mul hf0 hg0]
        exact Nat.cast_lt.mpr (by omega)
    have hf_mem : (f : F[X]) ∈ Polynomial.degreeLT F ((k - 1) + 1) := by
      convert f.2 using 2; omega
    have hg_mem : (g : F[X]) ∈ Polynomial.degreeLT F ((Fintype.card ι - k) + 1) := by
      convert g.2 using 2; omega
    have hcoeff := coeff_mul_of_mem_degreeLT hf_mem hg_mem
    have hidx : k - 1 + (Fintype.card ι - k) = Fintype.card ι - 1 := by omega
    rw [hsum, sum_grsNodalUnit_mul_eval_eq_coeff hα hdeg, ← hidx, hcoeff]
    ring
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim := Submodule.finrank_add_finrank_euclideanDual (unitExtGrsCode α v k)
  rw [finrank_unitExtGrsCode hα v (by omega), Fintype.card_option] at hdim
  rw [LinearMap.finrank_range_of_inj (injective_dualUnitExtGrsEval hα v hk1 hk),
    (Polynomial.degreeLTEquiv F (Fintype.card ι + 1 - k)).finrank_eq, Module.finrank_fin_fun]
  omega

end Duality

/-! ### 4. Polynomial Characterizations of Codeword Membership in Duals and Hulls -/

section HullCriteria

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma units_mul_eq_iff (u : Fˣ) (x y : F) :
    (u : F) * x = y ↔ (↑u⁻¹ : F) * y = x := by
  constructor
  · intro h
    rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    rw [← h, ← mul_assoc, Units.mul_inv, one_mul]

/-- **Polynomial criterion for Euclidean-dual membership in a GRS code**: for `k ≤ |ι|` and
`f : Polynomial.degreeLT F k`, the codeword `grsEvalLinearMap α v k f` lies in
`Submodule.euclideanDual (grsCode α v k)` if and only if there exists
`g ∈ Polynomial.degreeLT F (|ι| - k)` such that `(v i)² f(α i) = u_i g(α i)` for all `i`. -/
theorem mem_euclideanDual_grsCode_eval_iff {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) (f : Polynomial.degreeLT F k) :
    grsEvalLinearMap α v k f ∈ Submodule.euclideanDual (grsCode α v k) ↔
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι - k),
        ∀ i : ι, (v i : F) ^ 2 * (f : F[X]).eval (α i) =
          (grsNodalUnit hα i : F) * g.eval (α i) := by
  rw [euclideanDual_grsCode hα v hk, mem_grsCode]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [grsEvalLinearMap_apply, coe_grsDualMultiplier]
  simpa only [sq, mul_assoc] using (units_mul_eq_iff (v i)
    ((v i : F) * (f : F[X]).eval (α i)) ((grsNodalUnit hα i : F) * g.eval (α i))).symm

/-- **Polynomial criterion for Euclidean-dual membership in a unit-extended GRS code**: for
`1 ≤ k ≤ |ι|` and `f : Polynomial.degreeLT F k`, `unitExtGrsEval α v k f` lies in
`Submodule.euclideanDual (unitExtGrsCode α v k)` iff there exists
`g ∈ Polynomial.degreeLT F (|ι| + 1 - k)` such that `(v i)² f(α i) = u_i g(α i)` for all `i` and
`f.coeff (k - 1) = - g.coeff (|ι| - k)`. -/
theorem mem_euclideanDual_unitExtGrsCode_eval_iff {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (f : Polynomial.degreeLT F k) :
    unitExtGrsEval α v k f ∈ Submodule.euclideanDual (unitExtGrsCode α v k) ↔
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι + 1 - k),
        (∀ i : ι, (v i : F) ^ 2 * (f : F[X]).eval (α i) =
          (grsNodalUnit hα i : F) * g.eval (α i)) ∧
        (f : F[X]).coeff (k - 1) = -g.coeff (Fintype.card ι - k) := by
  rw [euclideanDual_unitExtGrsCode hα v hk1 hk, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨g, hg⟩, hfg⟩
    refine ⟨g, hg, fun i ↦ ?_, ?_⟩
    · have hi := congrFun hfg (some i)
      simp only [unitExtGrsEval_apply_some, dualUnitExtGrsEval_apply_some,
        coe_grsDualMultiplier] at hi
      simpa only [sq, mul_assoc] using (units_mul_eq_iff (v i)
        ((v i : F) * (f : F[X]).eval (α i)) ((grsNodalUnit hα i : F) * g.eval (α i))).mpr
        (by simpa only [mul_assoc] using hi)
    · simpa using (congrFun hfg none).symm
  · rintro ⟨g, hg, hsome, hnone⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    ext o
    cases o with
    | none => simpa using hnone.symm
    | some i =>
      simp only [unitExtGrsEval_apply_some, dualUnitExtGrsEval_apply_some,
        coe_grsDualMultiplier]
      simpa only [mul_assoc] using (units_mul_eq_iff (v i)
        ((v i : F) * (f : F[X]).eval (α i)) ((grsNodalUnit hα i : F) * g.eval (α i))).mp
        (by simpa only [sq, mul_assoc] using hsome i)

/-- **Polynomial criterion for Galois/Hermitian-dual membership in a GRS code**: for `σ : F ≃+* F`,
`k ≤ |ι|`, and `f`, `grsEvalLinearMap α v k f ∈ σ.galoisDual (grsCode α v k)`
iff there exists `g ∈ Polynomial.degreeLT F (|ι| - k)` such that
`((v i) * σ (v i)) * σ (f.eval (α i)) = u_i * g.eval (α i)` for all `i`. -/
theorem mem_galoisDual_grsCode_eval_iff (σ : F ≃+* F) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) (f : Polynomial.degreeLT F k) :
    grsEvalLinearMap α v k f ∈ σ.galoisDual (grsCode α v k) ↔
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι - k),
        ∀ i : ι, ((v i : F) * σ (v i : F)) * σ ((f : F[X]).eval (α i)) =
          (grsNodalUnit hα i : F) * g.eval (α i) := by
  rw [PaperLib.LinearCode.mem_galoisDual_iff_mem_euclideanDual, euclideanDual_grsCode hα v hk,
    mem_grsCode]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [semilinearMonomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.one_apply,
    Units.val_one, one_mul, grsEvalLinearMap_apply, map_mul, coe_grsDualMultiplier]
  simpa only [mul_assoc] using (units_mul_eq_iff (v i)
    (σ (v i : F) * σ ((f : F[X]).eval (α i))) ((grsNodalUnit hα i : F) * g.eval (α i))).symm

/-- Power-Frobenius specialization of `mem_galoisDual_grsCode_eval_iff` when `σ x = x ^ q`:
`grsEvalLinearMap α v k f ∈ σ.galoisDual (grsCode α v k)` iff there exists
`g ∈ Polynomial.degreeLT F (|ι| - k)` satisfying `v_i^(q + 1) * (f ^ q)(α i) = u_i * g(α i)`. -/
theorem mem_galoisDual_grsCode_eval_pow_iff {σ : F ≃+* F} {q : ℕ}
    (hσ : ∀ x : F, σ x = x ^ q) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) (f : Polynomial.degreeLT F k) :
    grsEvalLinearMap α v k f ∈ σ.galoisDual (grsCode α v k) ↔
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι - k),
        ∀ i : ι, (v i : F) ^ (q + 1) * ((f : F[X]) ^ q).eval (α i) =
          (grsNodalUnit hα i : F) * g.eval (α i) := by
  rw [mem_galoisDual_grsCode_eval_iff σ hα v hk f]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [hσ (v i : F), hσ ((f : F[X]).eval (α i)), Polynomial.eval_pow, pow_succ']

/-- **Polynomial criterion for Galois/Hermitian-dual membership in a unit-extended GRS code**: for
`σ : F ≃+* F`, `1 ≤ k ≤ |ι|`, and `f : Polynomial.degreeLT F k`,
`unitExtGrsEval α v k f ∈ σ.galoisDual (unitExtGrsCode α v k)` iff there exists
`g ∈ Polynomial.degreeLT F (|ι| + 1 - k)` with
`((v i) * σ (v i)) * σ (f.eval (α i)) = u_i * g.eval (α i)` for all `i` and
`σ (f.coeff (k - 1)) = - g.coeff (|ι| - k)`. -/
theorem mem_galoisDual_unitExtGrsCode_eval_iff (σ : F ≃+* F) {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (f : Polynomial.degreeLT F k) :
    unitExtGrsEval α v k f ∈ σ.galoisDual (unitExtGrsCode α v k) ↔
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι + 1 - k),
        (∀ i : ι, ((v i : F) * σ (v i : F)) * σ ((f : F[X]).eval (α i)) =
          (grsNodalUnit hα i : F) * g.eval (α i)) ∧
        σ ((f : F[X]).coeff (k - 1)) = -g.coeff (Fintype.card ι - k) := by
  rw [PaperLib.LinearCode.mem_galoisDual_iff_mem_euclideanDual,
    euclideanDual_unitExtGrsCode hα v hk1 hk, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨g, hg⟩, hfg⟩
    refine ⟨g, hg, fun i ↦ ?_, ?_⟩
    · have hi := congrFun hfg (some i)
      simp only [semilinearMonomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.one_apply,
        Units.val_one, one_mul, unitExtGrsEval_apply_some, map_mul,
        dualUnitExtGrsEval_apply_some, coe_grsDualMultiplier] at hi
      simpa only [mul_assoc] using (units_mul_eq_iff (v i)
        (σ (v i : F) * σ ((f : F[X]).eval (α i))) ((grsNodalUnit hα i : F) * g.eval (α i))).mpr
        (by simpa only [mul_assoc] using hi)
    · have hnone := congrFun hfg none
      simpa using hnone.symm
  · rintro ⟨g, hg, hsome, hnone⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    ext o
    cases o with
    | none => simpa using hnone.symm
    | some i =>
      simp only [semilinearMonomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.one_apply,
        Units.val_one, one_mul, unitExtGrsEval_apply_some, map_mul,
        dualUnitExtGrsEval_apply_some, coe_grsDualMultiplier]
      simpa only [mul_assoc] using (units_mul_eq_iff (v i)
        (σ (v i : F) * σ ((f : F[X]).eval (α i))) ((grsNodalUnit hα i : F) * g.eval (α i))).mp
        (by simpa only [mul_assoc] using hsome i)

/-- Frobenius specialization of `mem_galoisDual_unitExtGrsCode_eval_iff` when `σ x = x ^ q`. -/
theorem mem_galoisDual_unitExtGrsCode_eval_pow_iff {σ : F ≃+* F} {q : ℕ}
    (hσ : ∀ x : F, σ x = x ^ q) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (f : Polynomial.degreeLT F k) :
    unitExtGrsEval α v k f ∈ σ.galoisDual (unitExtGrsCode α v k) ↔
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι + 1 - k),
        (∀ i : ι, (v i : F) ^ (q + 1) * ((f : F[X]) ^ q).eval (α i) =
          (grsNodalUnit hα i : F) * g.eval (α i)) ∧
        ((f : F[X]).coeff (k - 1)) ^ q = -g.coeff (Fintype.card ι - k) := by
  rw [mem_galoisDual_unitExtGrsCode_eval_iff σ hα v hk1 hk f]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
  congr! 1
  · refine forall_congr' fun i ↦ ?_
    rw [hσ (v i : F), hσ ((f : F[X]).eval (α i)), Polynomial.eval_pow, pow_succ']
  · rw [hσ ((f : F[X]).coeff (k - 1))]

end HullCriteria

/-! ### 5. Concrete `[6, 3, 4]_5` MDS Witness over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFiveUnitExt : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The `[6, 3, 4]_5` unit-extended Reed–Solomon code over `ZMod 5` is MDS. -/
theorem isMDS_unitExtGrsCode_zmod_five :
    IsMDS (unitExtGrsCode (id : ZMod 5 → ZMod 5) 1 3) :=
  isMDS_unitExtGrsCode Function.injective_id 1 (by omega) (by simp)

end ConcreteWitness

end LinearCode

end TauCeti

end
