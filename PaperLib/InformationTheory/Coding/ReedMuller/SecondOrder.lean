module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.Projective
public import PaperLib.InformationTheory.Coding.ReedMuller.WeightEnumerator
public import PaperLib.LinearAlgebra.QuadraticForm.FiniteFieldWeight

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Homogeneous, Projective, and Binary Reed–Muller Codes

This module establishes:
1. The characteristic-free isomorphism between quadratic forms on `Fin m → F` and
   $\mathrm{HRM}_q(2, m)$.
2. The equivalence $\mathrm{HRM}_q(2, m + 1) \simeq_F \mathrm{RM}_q^P(2, m)$ with weight
   scaling $q - 1$ (Lachaud, S{\o}rensen).
3. Rational exact-division bridges and positivity for finite-field quadratic-form counts.
4. $\mathcal{R}_2(2, m) \simeq_{\mathbb{F}_2} \mathrm{Quad}(\mathbb{F}_2^m) \times
   \mathbb{F}_2$, weight distributions of $\mathcal{R}_2(2, m)$, $\mathrm{HRM}_q(2, m)$,
   $\mathrm{RM}_q^P(2, m)$ (MacWilliams–Sloane, Li 2019), and concrete witnesses.
-/

public section

noncomputable section

open Finset MvPolynomial QuadraticForm Submodule TauCeti
open ProjectiveReedMuller (stdRep stdRep_ne_zero mk_stdRep)
open scoped BigOperators

namespace ReedMuller

/-! ### 1. Second-order homogeneous Reed–Muller code and quadratic form isomorphism -/

/-- The **second-order homogeneous Reed–Muller code** $\mathrm{HRM}_q(2, m)$ over any field `F`,
defined as the evaluations on `Fin m → F` of homogeneous polynomials of degree `2`. -/
def homogeneousReedMullerCode (F : Type*) [Field F] (m : ℕ) : LinearCode F (Fin m → F) :=
  LinearMap.range ((evalFuncLinearMap F m).domRestrict (homogeneousSubmodule (Fin m) F 2))

/-- Definitional formula for `ReedMuller.homogeneousReedMullerCode`. -/
theorem homogeneousReedMullerCode_def (F : Type*) [Field F] (m : ℕ) :
    homogeneousReedMullerCode F m = LinearMap.range
      ((evalFuncLinearMap F m).domRestrict (homogeneousSubmodule (Fin m) F 2)) := (rfl)

/-- Membership characterization for `homogeneousReedMullerCode F m`. -/
@[simp, grind =]
theorem mem_homogeneousReedMullerCode_iff {F : Type*} [Field F] {m : ℕ} {c : (Fin m → F) → F} :
    c ∈ homogeneousReedMullerCode F m ↔
      ∃ f : MvPolynomial (Fin m) F, f.IsHomogeneous 2 ∧ evalFuncLinearMap F m f = c := by
  simp only [homogeneousReedMullerCode_def, LinearMap.mem_range, LinearMap.domRestrict_apply,
    Subtype.exists, mem_homogeneousSubmodule, exists_prop]

/-- Evaluation of any degree-`2` homogeneous polynomial lies in `homogeneousReedMullerCode`. -/
theorem eval_mem_homogeneousReedMullerCode_of_isHomogeneous {F : Type*} [Field F] {m : ℕ}
    {f : MvPolynomial (Fin m) F} (hf : f.IsHomogeneous 2) :
    evalFuncLinearMap F m f ∈ homogeneousReedMullerCode F m :=
  mem_homogeneousReedMullerCode_iff.mpr ⟨f, hf, rfl⟩

/-- Every codeword of `homogeneousReedMullerCode F m` is homogeneous of degree `2`. -/
theorem apply_smul_of_mem_homogeneousReedMullerCode {F : Type*} [Field F] {m : ℕ}
    {c : (Fin m → F) → F} (hc : c ∈ homogeneousReedMullerCode F m) (a : F) (x : Fin m → F) :
    c (a • x) = a ^ 2 * c x := by
  obtain ⟨f, hf, rfl⟩ := mem_homogeneousReedMullerCode_iff.mp hc
  rw [evalFuncLinearMap_apply, evalFuncLinearMap_apply, ← f.support_sum_monomial_coeff,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = 2 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hd)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul,
    show (d.prod fun _ e ↦ a ^ e) = a ^ 2 from
      (Finset.prod_pow_eq_pow_sum d.support d a).trans (by rw [hdeg])]; ring

/-- Every codeword of `homogeneousReedMullerCode F m` vanishes at `0`. -/
theorem apply_zero_of_mem_homogeneousReedMullerCode {F : Type*} [Field F] {m : ℕ}
    {c : (Fin m → F) → F} (hc : c ∈ homogeneousReedMullerCode F m) : c 0 = 0 := by
  simpa using apply_smul_of_mem_homogeneousReedMullerCode hc 0 0

/-- Over a finite field `F`, `homogeneousReedMullerCode F m ≤ TauCeti.reedMullerCode F 2 m`. -/
theorem homogeneousReedMullerCode_le_reedMullerCode_two (F : Type*) [Field F] [Fintype F]
    (m : ℕ) : homogeneousReedMullerCode F m ≤ reedMullerCode F 2 m := by
  intro c hc; obtain ⟨f, hf, rfl⟩ := mem_homogeneousReedMullerCode_iff.mp hc
  simpa using eval_mem_reedMullerCode_of_totalDegree_le F (r := 2) hf.totalDegree_le

private lemma quadForm_mem_homogeneousReedMullerCode {F : Type*} [Field F] :
    ∀ {m : ℕ} (Q : QuadraticForm F (Fin m → F)),
      (Q : (Fin m → F) → F) ∈ homogeneousReedMullerCode F m
  | 0, Q => mem_homogeneousReedMullerCode_iff.mpr ⟨0, isHomogeneous_zero _ _ 2,
      funext fun x ↦ by rw [Subsingleton.elim x 0, QuadraticMap.map_zero]; simp⟩
  | m + 1, Q => by
    classical
    let ι : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) :=
      ⟨⟨Fin.cons (α := fun _ ↦ F) 0, fun _ _ ↦ funext (Fin.cases (by simp) fun _ ↦ by simp)⟩,
        fun _ _ ↦ funext (Fin.cases (by simp) fun _ ↦ by simp)⟩
    obtain ⟨f', hf', hev'⟩ :=
      mem_homogeneousReedMullerCode_iff.mp (quadForm_mem_homogeneousReedMullerCode (Q.comp ι))
    let e₀ : Fin (m + 1) → F := Pi.single 0 1; let L := (QuadraticMap.polarBilin Q e₀).comp ι
    refine mem_homogeneousReedMullerCode_iff.mpr ⟨C (Q e₀) * X 0 ^ 2 + rename Fin.succ f' +
        X 0 * ∑ j : Fin m, C (L (Pi.single j 1)) * X (Fin.succ j),
      ((isHomogeneous_C_mul_X_pow _ 0 2).add hf'.rename_isHomogeneous).add
        ((isHomogeneous_X F 0).mul (IsHomogeneous.sum _ _ _ fun j _ ↦
          (isHomogeneous_X F (Fin.succ j)).C_mul _)), funext fun x ↦ ?_⟩
    have hx : x = x 0 • e₀ + ι (Fin.tail x) :=
      funext (Fin.cases (by simp [e₀, ι]) fun _ ↦ by simp [e₀, ι, Fin.tail])
    have hL : L (Fin.tail x) = ∑ j : Fin m, L (Pi.single j 1) * x (Fin.succ j) := by
      rw [show Fin.tail x = ∑ j : Fin m, x (Fin.succ j) • Pi.single j (1 : F) from
        funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply, Fin.tail], map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]
    have hev_tail : eval (x ∘ Fin.succ) f' = Q (ι (Fin.tail x)) := by
      have h := congrFun hev' (Fin.tail x); rwa [evalFuncLinearMap_apply] at h
    rw [evalFuncLinearMap_apply]; simp only [map_add, map_mul, map_pow, map_sum, eval_C, eval_X,
      eval_rename]
    conv_rhs => rw [hx, QuadraticMap.map_add Q, Q.map_smul, smul_eq_mul,
      QuadraticMap.polar_smul_left, smul_eq_mul,
      show QuadraticMap.polar Q e₀ (ι (Fin.tail x)) = L (Fin.tail x) from rfl, hL, ← hev_tail]
    ring

private lemma fin_sum_one_eq_single {m : ℕ} {f : Fin m → ℕ} (hf : ∑ i : Fin m, f i = 1) :
    ∃ j : Fin m, f j = 1 ∧ ∀ k ≠ j, f k = 0 := by
  obtain ⟨j, _⟩ : ∃ j, f j ≠ 0 := by by_contra h; push Not at h; simp [h] at hf
  have := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨j, by omega, fun k hne ↦ ?_⟩
  have h := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ ({j, k} : Finset _))
  rw [Finset.sum_pair hne.symm] at h; omega

private lemma finsupp_sum_two_eq_add {m : ℕ} {d : Fin m →₀ ℕ} (hd : ∑ i : Fin m, d i = 2) :
    ∃ i j : Fin m, d = Finsupp.single i 1 + Finsupp.single j 1 := by
  obtain ⟨i, _⟩ : ∃ i, d i ≠ 0 := by by_contra h; push Not at h; simp [h] at hd
  let d' := d - Finsupp.single i 1
  have hadd : d' + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le fun k ↦ by by_cases h : k = i <;> simp [h]; omega
  have hsum1 : ∑ k : Fin m, d' k = 1 := by
    have h : ∑ k, (d' k + (Finsupp.single i 1) k) = 2 := by
      simpa [← Finsupp.add_apply, hadd] using hd
    simp [Finset.sum_add_distrib, Finsupp.single_apply] at h; omega
  obtain ⟨j, hj1, hoth⟩ := fin_sum_one_eq_single hsum1
  exact ⟨i, j, by rw [← hadd, add_comm, show d' = Finsupp.single j 1 from Finsupp.ext fun k ↦
    by by_cases hkj : k = j <;> [simp [hkj, hj1]; simp [hkj, hoth k hkj]]]⟩

private lemma exists_quadForm_of_mem_homogeneous {F : Type*} [Field F] {m : ℕ}
    {c : (Fin m → F) → F} (hc : c ∈ homogeneousReedMullerCode F m) :
    ∃ Q : QuadraticForm F (Fin m → F), (Q : (Fin m → F) → F) = c := by
  classical
  obtain ⟨f, hf, rfl⟩ := mem_homogeneousReedMullerCode_iff.mp hc
  suffices h : ∀ s : Finset (Fin m →₀ ℕ), (∀ d ∈ s, ∑ i : Fin m, d i = 2) →
      ∃ Q : QuadraticForm F (Fin m → F), (Q : (Fin m → F) → F) =
        evalFuncLinearMap F m (∑ d ∈ s, monomial d (f.coeff d)) by
    obtain ⟨Q, hQ⟩ := h f.support fun d hd ↦ by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf (mem_support_iff.mp hd)
    exact ⟨Q, hQ.trans (congrArg _ f.support_sum_monomial_coeff)⟩
  intro s hs; induction s using Finset.induction_on with
  | empty => exact ⟨0, by ext x; simp⟩
  | @insert d s hd ih =>
    obtain ⟨Q₀, hQ₀⟩ := ih fun d' hd' ↦ hs d' (Finset.mem_insert_of_mem hd')
    obtain ⟨i, j, hij⟩ := finsupp_sum_two_eq_add (hs d (Finset.mem_insert_self d s))
    refine ⟨f.coeff d • QuadraticMap.proj i j + Q₀, funext fun x ↦ ?_⟩
    rw [Finset.sum_insert hd, map_add, Pi.add_apply, ← hQ₀, add_apply, smul_apply,
      QuadraticMap.proj_apply, smul_eq_mul, evalFuncLinearMap_apply, eval_monomial, hij,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]

/-- Characteristic-free linear isomorphism between quadratic forms on `Fin m → F` and
`homogeneousReedMullerCode F m`. -/
def quadFormEquivHomogeneousReedMullerCode (F : Type*) [Field F] (m : ℕ) :
    QuadraticForm F (Fin m → F) ≃ₗ[F] homogeneousReedMullerCode F m where
  toFun Q := ⟨(Q : (Fin m → F) → F), quadForm_mem_homogeneousReedMullerCode Q⟩
  map_add' _ _ := Subtype.ext (by ext x; simp)
  map_smul' _ _ := Subtype.ext (by ext x; simp)
  invFun c := Classical.choose (exists_quadForm_of_mem_homogeneous c.2)
  left_inv Q := QuadraticMap.ext fun x ↦ congrFun (Classical.choose_spec
    (exists_quadForm_of_mem_homogeneous (quadForm_mem_homogeneousReedMullerCode Q))) x
  right_inv c := Subtype.ext (Classical.choose_spec (exists_quadForm_of_mem_homogeneous c.2))

/-- Forward evaluation of `quadFormEquivHomogeneousReedMullerCode` on `Fin m → F`. -/
@[simp]
theorem quadFormEquivHomogeneousReedMullerCode_apply_coe (F : Type*) [Field F] (m : ℕ)
    (Q : QuadraticForm F (Fin m → F)) :
    ((quadFormEquivHomogeneousReedMullerCode F m Q : homogeneousReedMullerCode F m) :
      (Fin m → F) → F) = (Q : (Fin m → F) → F) := by
  rw [quadFormEquivHomogeneousReedMullerCode]; rfl

/-- Inverse evaluation of `quadFormEquivHomogeneousReedMullerCode` on `Fin m → F`. -/
@[simp]
theorem quadFormEquivHomogeneousReedMullerCode_symm_apply_coe (F : Type*) [Field F] (m : ℕ)
    (c : homogeneousReedMullerCode F m) :
    (((quadFormEquivHomogeneousReedMullerCode F m).symm c : QuadraticForm F (Fin m → F)) :
      (Fin m → F) → F) = (c : (Fin m → F) → F) :=
  congrArg Subtype.val ((quadFormEquivHomogeneousReedMullerCode F m).apply_symm_apply c)

/-- Membership characterization of `homogeneousReedMullerCode F m` via `QuadraticForm`. -/
theorem mem_homogeneousReedMullerCode_iff_exists_quadForm {F : Type*} [Field F] {m : ℕ}
    {c : (Fin m → F) → F} :
    c ∈ homogeneousReedMullerCode F m ↔
      ∃ Q : QuadraticForm F (Fin m → F), (Q : (Fin m → F) → F) = c :=
  ⟨exists_quadForm_of_mem_homogeneous,
   fun ⟨Q, hQ⟩ ↦ hQ ▸ quadForm_mem_homogeneousReedMullerCode Q⟩

/-! ### 2. Projective-homogeneous equivalence and weight scaling -/

private lemma stdRep_mem_projectiveCode {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {c : (Fin (m + 1) → F) → F} (hc : c ∈ homogeneousReedMullerCode F (m + 1)) :
    (fun P ↦ c (stdRep P)) ∈ ProjectiveReedMuller.code F m 2 := by
  obtain ⟨f, hf, hfc⟩ := mem_homogeneousReedMullerCode_iff.mp hc
  exact (ProjectiveReedMuller.mem_code_iff F).mpr
    ⟨f, hf, funext fun P ↦ by rw [← hfc, evalFuncLinearMap_apply]⟩

private lemma homogeneous_eq_of_stdRep_eq {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {c₁ c₂ : (Fin (m + 1) → F) → F} (hc₁ : c₁ ∈ homogeneousReedMullerCode F (m + 1))
    (hc₂ : c₂ ∈ homogeneousReedMullerCode F (m + 1))
    (heq : ∀ P : Projectivization F (Fin (m + 1) → F), c₁ (stdRep P) = c₂ (stdRep P)) :
    c₁ = c₂ := by
  ext x; by_cases hx : x = 0
  · simp [hx, apply_zero_of_mem_homogeneousReedMullerCode hc₁,
      apply_zero_of_mem_homogeneousReedMullerCode hc₂]
  · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F x (stdRep (Projectivization.mk F x hx))
      hx (stdRep_ne_zero _)).mp (mk_stdRep _).symm
    rw [← ha, apply_smul_of_mem_homogeneousReedMullerCode hc₁,
      apply_smul_of_mem_homogeneousReedMullerCode hc₂, heq]

/-- Over every field `F` (including `ZMod 2`), evaluating at `ProjectiveReedMuller.stdRep` gives
`homogeneousReedMullerCode F (m + 1) ≃ₗ[F] ProjectiveReedMuller.code F m 2`. -/
def homogeneousToProjectiveEquiv (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    homogeneousReedMullerCode F (m + 1) ≃ₗ[F] ProjectiveReedMuller.code F m 2 :=
  let hex (d : ProjectiveReedMuller.code F m 2) := (ProjectiveReedMuller.mem_code_iff F).mp d.2
  { toFun := fun c ↦ ⟨fun P ↦ (c : (Fin (m + 1) → F) → F) (stdRep P),
      stdRep_mem_projectiveCode c.2⟩
    map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl
    invFun := fun d ↦ ⟨evalFuncLinearMap F (m + 1) (Classical.choose (hex d)),
      eval_mem_homogeneousReedMullerCode_of_isHomogeneous (Classical.choose_spec (hex d)).1⟩
    left_inv := fun c ↦ Subtype.ext <| homogeneous_eq_of_stdRep_eq
      (eval_mem_homogeneousReedMullerCode_of_isHomogeneous
        (Classical.choose_spec (hex ⟨_, stdRep_mem_projectiveCode c.2⟩)).1)
      c.2 fun P ↦ by
        simpa [evalFuncLinearMap_apply] using
          congrFun (Classical.choose_spec (hex ⟨_, stdRep_mem_projectiveCode c.2⟩)).2 P
    right_inv := fun d ↦ Subtype.ext <| funext fun P ↦ by
      simpa [evalFuncLinearMap_apply] using congrFun (Classical.choose_spec (hex d)).2 P }

/-- Forward evaluation of `homogeneousToProjectiveEquiv` on projective points. -/
@[simp]
theorem homogeneousToProjectiveEquiv_apply_coe (F : Type*) [Field F] [DecidableEq F] (m : ℕ)
    (c : homogeneousReedMullerCode F (m + 1)) :
    ((homogeneousToProjectiveEquiv F m c : ProjectiveReedMuller.code F m 2) :
      Projectivization F (Fin (m + 1) → F) → F) =
      fun P ↦ (c : (Fin (m + 1) → F) → F) (stdRep P) := by
  rw [homogeneousToProjectiveEquiv]; rfl

/-- Inverse evaluation of `homogeneousToProjectiveEquiv` at `ProjectiveReedMuller.stdRep P`. -/
@[simp]
theorem homogeneousToProjectiveEquiv_symm_apply_stdRep (F : Type*) [Field F] [DecidableEq F]
    (m : ℕ) (d : ProjectiveReedMuller.code F m 2) (P : Projectivization F (Fin (m + 1) → F)) :
    (((homogeneousToProjectiveEquiv F m).symm d : homogeneousReedMullerCode F (m + 1)) :
      (Fin (m + 1) → F) → F) (stdRep P) =
      (d : Projectivization F (Fin (m + 1) → F) → F) P :=
  congrFun (congrArg Subtype.val ((homogeneousToProjectiveEquiv F m).apply_symm_apply d)) P

private def projTimesUnitsEquivNonzero (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    Projectivization F (Fin (m + 1) → F) × Fˣ ≃ {v : Fin (m + 1) → F // v ≠ 0} :=
  let hex : ∀ v : {v : Fin (m + 1) → F // v ≠ 0},
      ∃ a : Fˣ, a • stdRep (Projectivization.mk F v.1 v.2) = v.1 := fun v ↦
    (Projectivization.mk_eq_mk_iff F v.1 _ v.2 (stdRep_ne_zero _)).mp (by rw [mk_stdRep])
  { toFun := fun p ↦ ⟨p.2.1 • stdRep p.1, smul_ne_zero p.2.ne_zero (stdRep_ne_zero p.1)⟩
    invFun := fun v ↦ ⟨Projectivization.mk F v.1 v.2, Classical.choose (hex v)⟩
    left_inv := fun ⟨P, a⟩ ↦ by
      let v : {v : Fin (m + 1) → F // v ≠ 0} :=
        ⟨a.1 • stdRep P, smul_ne_zero a.ne_zero (stdRep_ne_zero P)⟩
      have hP : Projectivization.mk F v.1 v.2 = P := ((Projectivization.mk_eq_mk_iff F v.1
        (stdRep P) v.2 (stdRep_ne_zero P)).mpr ⟨a, rfl⟩).trans (mk_stdRep P)
      have hs := Classical.choose_spec (hex v)
      rw [Units.smul_def] at hs; conv_lhs at hs => rhs; rw [hP]
      exact Prod.ext hP (Units.ext ((smul_left_inj (stdRep_ne_zero P)).mp hs))
    right_inv := fun v ↦ Subtype.ext (Classical.choose_spec (hex v)) }

/-- Exact Hamming-weight scaling between `homogeneousReedMullerCode F (m + 1)` and
`ProjectiveReedMuller.code F m 2`. -/
theorem hammingNorm_eq_card_sub_one_mul_homogeneousToProjectiveEquiv
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    [Fintype (Projectivization F (Fin (m + 1) → F))]
    (c : homogeneousReedMullerCode F (m + 1)) :
    hammingNorm (c : (Fin (m + 1) → F) → F) =
      (Fintype.card F - 1) * hammingNorm
        ((homogeneousToProjectiveEquiv F m c : ProjectiveReedMuller.code F m 2) :
          Projectivization F (Fin (m + 1) → F) → F) := by
  classical
  let P := Projectivization F (Fin (m + 1) → F); let FN := (Fin (m + 1) → F) → F
  let e := projTimesUnitsEquivNonzero F m
  have hne : ∀ (p : P) (a : Fˣ), (c : FN) (a.1 • stdRep p) ≠ 0 ↔ (c : FN) (stdRep p) ≠ 0 :=
    fun p a ↦ by rw [apply_smul_of_mem_homogeneousReedMullerCode c.2, mul_ne_zero_iff,
      and_iff_right (pow_ne_zero 2 a.ne_zero)]
  have hcard : {x : Fin (m + 1) → F // (c : FN) x ≠ 0} ≃
      {p : P // (c : FN) (stdRep p) ≠ 0} × Fˣ :=
    { toFun := fun ⟨x, hx⟩ ↦
        let hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ apply_zero_of_mem_homogeneousReedMullerCode c.2)
        ⟨⟨(e.symm ⟨x, hx0⟩).1, (hne _ (e.symm ⟨x, hx0⟩).2).mp <| by
          have hv : (e (e.symm ⟨x, hx0⟩)).1 = x := congrArg Subtype.val (e.apply_symm_apply _)
          dsimp [e, projTimesUnitsEquivNonzero] at hv ⊢; rwa [hv]⟩, (e.symm ⟨x, hx0⟩).2⟩
      invFun := fun ⟨⟨p, hp⟩, a⟩ ↦ ⟨(e (p, a)).1, by
        dsimp [e, projTimesUnitsEquivNonzero]; exact (hne p a).mpr hp⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (e.apply_symm_apply _)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦
        let h := Prod.ext_iff.mp (e.symm_apply_apply _); Prod.ext (Subtype.ext h.1) h.2 }
  rw [hammingNorm, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr hcard,
    Nat.card_prod, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, mul_comm,
    Nat.card_eq_fintype_card]; congr 1
  rw [hammingNorm, ← Fintype.card_subtype]; rfl

/-- Weight-distribution scaling between `ProjectiveReedMuller.code F m 2` and
`homogeneousReedMullerCode F (m + 1)`. -/
theorem weightDistribution_projectiveReedMullerCode_two_eq
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    [Fintype (Projectivization F (Fin (m + 1) → F))] (w : ℕ) :
    (ProjectiveReedMuller.code F m 2 :
        Set (Projectivization F (Fin (m + 1) → F) → F)).weightDistribution w =
      (homogeneousReedMullerCode F (m + 1) :
        Set ((Fin (m + 1) → F) → F)).weightDistribution ((Fintype.card F - 1) * w) := by
  let e := homogeneousToProjectiveEquiv F m
  rw [Set.weightDistribution_def, Set.weightDistribution_def]; exact Nat.card_congr
    { toFun := fun ⟨d, hd, hdw⟩ ↦ ⟨(e.symm ⟨d, hd⟩ : _), Subtype.coe_prop _, by
        rw [hammingNorm_eq_card_sub_one_mul_homogeneousToProjectiveEquiv]; simpa [e] using
          congrArg ((Fintype.card F - 1) * ·) hdw⟩
      invFun := fun ⟨c, hc, hcw⟩ ↦ ⟨(e ⟨c, hc⟩ : _), Subtype.coe_prop _,
        Nat.mul_left_cancel (Nat.sub_pos_of_lt Fintype.one_lt_card)
          ((hammingNorm_eq_card_sub_one_mul_homogeneousToProjectiveEquiv ⟨c, hc⟩).symm.trans hcw)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun P ↦ by simp [e])
      right_inv := fun ⟨_, _, _⟩ ↦
        Subtype.ext (by dsimp only; rw [Subtype.coe_eta, e.symm_apply_apply]) }

/-! ### 3. Rational exact-division bridges for quadratic-form counts -/

private lemma nat_cast_q_mul_pred_div_two (q : ℕ) :
    ((q * (q - 1) / 2 : ℕ) : ℚ) = (q : ℚ) * ((q : ℚ) - 1) / 2 := by
  rcases q with _ | q; · simp
  have hcast : ((2 * ((q + 1) * q / 2) : ℕ) : ℚ) = (((q + 1) * q : ℕ) : ℚ) :=
    congrArg Nat.cast (Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self (q + 1))))
  simp only [Nat.add_sub_cancel]; push_cast at hcast ⊢; linarith

private lemma nat_cast_ite_sub_mul {q m k N : ℕ} (hq : 1 ≤ q) (h0 : k > m → (N : ℚ) = 0) :
    ((if k ≤ m then N * ((q ^ m - q ^ k) * q) else 0 : ℕ) : ℚ) =
      (N : ℚ) * (((q : ℚ) ^ m - (q : ℚ) ^ k) * q) := by
  by_cases hle : k ≤ m <;> [simp [hle, Nat.cast_sub (Nat.pow_le_pow_right hq hle)];
    simp [hle, h0 (by omega)]]

private lemma quadFormRat_is_nat {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (∀ ℓ : ℕ, ∃ N : ℕ, (N : ℚ) = quadFormOddRankRat (q : ℚ) m ℓ) ∧
      (∀ j : ℕ, ∀ τ : ℤ, τ = 1 ∨ τ = -1 →
        ∃ N : ℕ, (N : ℚ) = quadFormOffMidpointRat (q : ℚ) m j τ) := by
  have hqQ : (2 : ℚ) ≤ q := (by exact_mod_cast hq); have hq1 : 1 ≤ q := by omega
  induction m with
  | zero => exact ⟨fun _ ↦ ⟨0, by rw [quadFormOddRankRat_of_lt (by omega)]; norm_num⟩,
    fun j τ _ ↦ ⟨0, by rcases eq_or_ne j 0 with rfl | _ <;>
      [simp; (rw [quadFormOffMidpointRat_of_lt τ (by omega)]; norm_num)]⟩⟩
  | succ m ih =>
    rcases ih with ⟨ihOdd, ihEven⟩; refine ⟨fun ℓ ↦ ?_, fun j τ hτ ↦ ?_⟩
    · cases ℓ with
      | zero => obtain ⟨N₀, hN₀⟩ := ihOdd 0; exact ⟨q - 1 + N₀ * q, by
          rw [← quadFormOddRankRat_succ_zero (q : ℚ) m, ← hN₀]; push_cast [hq1]; rfl⟩
      | succ ℓ =>
        obtain ⟨N₁, hN₁⟩ := ihOdd ℓ; obtain ⟨N₂, hN₂⟩ := ihEven (ℓ + 1) 1 (Or.inl rfl)
        obtain ⟨N₃, hN₃⟩ := ihEven (ℓ + 1) (-1) (Or.inr rfl); obtain ⟨N₄, hN₄⟩ := ihOdd (ℓ + 1)
        have ht₁ := nat_cast_ite_sub_mul (q := q) (m := m) (k := 2 * (ℓ + 1) - 1) (N := N₁)
          hq1 fun _ ↦ hN₁ ▸ quadFormOddRankRat_of_lt (by omega)
        refine ⟨(if 2 * (ℓ + 1) - 1 ≤ m then N₁ * ((q ^ m - q ^ (2 * (ℓ + 1) - 1)) * q) else 0) +
          (N₂ + N₃) * (q ^ (2 * (ℓ + 1)) * (q - 1)) + N₄ * q ^ (2 * (ℓ + 1) + 1), ?_⟩
        rw [← quadFormOddRankRat_succ_pos hqQ m (ℓ := ℓ + 1) (by omega), show ℓ + 1 - 1 = ℓ by
          omega, ← hN₁, ← hN₂, ← hN₃, ← hN₄, Nat.cast_add, Nat.cast_add, ht₁]
        push_cast [hq1]; rfl
    · rcases j with _ | _ | j
      · exact ⟨0, by simp⟩
      · obtain ⟨N₁, hN₁⟩ := ihEven 1 τ hτ; obtain ⟨N₀, hN₀⟩ := ihOdd 0
        refine ⟨(if τ = 1 then (q ^ m - 1) * q else 0) + N₁ * q ^ 2 + N₀ * (q * (q - 1) / 2), ?_⟩
        rcases hτ with rfl | rfl <;>
          rw [← quadFormOffMidpointRat_succ_one hqQ m (by simp), ← hN₁, ← hN₀] <;>
          simp [Nat.cast_sub (Nat.one_le_pow m q hq1), nat_cast_q_mul_pred_div_two]
      · obtain ⟨N₁, hN₁⟩ := ihEven (j + 1) τ hτ; obtain ⟨N₂, hN₂⟩ := ihEven (j + 2) τ hτ
        obtain ⟨N₀, hN₀⟩ := ihOdd (j + 1)
        have ht₁ := nat_cast_ite_sub_mul (q := q) (m := m) (k := 2 * (j + 2) - 2) (N := N₁) hq1
          fun _ ↦ hN₁ ▸ quadFormOffMidpointRat_of_lt τ (by omega)
        refine ⟨(if 2 * (j + 2) - 2 ≤ m then N₁ * ((q ^ m - q ^ (2 * (j + 2) - 2)) * q) else 0) +
          N₂ * q ^ (2 * (j + 2)) + N₀ * (q ^ (2 * (j + 2) - 2) * (q * (q - 1) / 2)), ?_⟩
        rw [← quadFormOffMidpointRat_succ_ge_two hqQ m (j := j + 2) (by omega) τ,
          show j + 2 - 1 = j + 1 by omega, ← hN₁, ← hN₂, ← hN₀, Nat.cast_add, Nat.cast_add, ht₁]
        push_cast; rw [nat_cast_q_mul_pred_div_two]

/-- Exact rational cast bridge for `QuadraticForm.quadFormOddRankCount` when `2 ≤ q`. -/
theorem cast_quadFormOddRankCount_eq_rat {q : ℕ} (hq : 2 ≤ q) (m ℓ : ℕ) :
    (quadFormOddRankCount q m ℓ : ℚ) = quadFormOddRankRat (q : ℚ) m ℓ := by
  obtain ⟨N, hN⟩ := (quadFormRat_is_nat hq m).1 ℓ
  rw [← nat_eq_quadFormOddRankCount_of_rat hq hN, hN]

/-- Exact rational cast bridge for `QuadraticForm.quadFormOffMidpointCount` when `2 ≤ q` and
`τ ∈ {1, -1}`. -/
theorem cast_quadFormOffMidpointCount_eq_rat {q : ℕ} (hq : 2 ≤ q) (m j : ℕ) {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1) :
    (quadFormOffMidpointCount q m j τ : ℚ) = quadFormOffMidpointRat (q : ℚ) m j τ := by
  obtain ⟨N, hN⟩ := (quadFormRat_is_nat hq m).2 j τ hτ
  rw [← nat_eq_quadFormOffMidpointCount_of_rat hq hτ hN, hN]

/-- Exact rational cast bridge for `QuadraticForm.quadFormMidpointCount` when `2 ≤ q`. -/
theorem cast_quadFormMidpointCount_eq_rat {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (quadFormMidpointCount q m : ℚ) =
      ∑ ℓ ∈ Finset.range ((m + 1) / 2), quadFormOddRankRat (q : ℚ) m ℓ := by
  rw [quadFormMidpointCount_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ cast_quadFormOddRankCount_eq_rat hq m ℓ

private lemma prod_Icc_q_pow_sub_one_pos {q : ℚ} (hq : 1 < q) (k a b : ℕ) (hk : 1 ≤ k)
    (ha : 1 ≤ a) : 0 < ∏ i ∈ Finset.Icc a b, (q ^ (k * i) - 1) :=
  Finset.prod_pos fun i hi ↦ sub_pos.mpr <| one_lt_pow₀ hq
    (Nat.mul_pos hk (by have := (Finset.mem_Icc.mp hi).1; omega)).ne'

/-- Positivity of `QuadraticForm.quadFormOddRankCount q m ℓ` when `2 ≤ q` and `2 * ℓ + 1 ≤ m`. -/
theorem quadFormOddRankCount_pos {q m ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 2 * ℓ + 1 ≤ m) :
    0 < quadFormOddRankCount q m ℓ := by
  rw [← Nat.cast_pos (α := ℚ), cast_quadFormOddRankCount_eq_rat hq m ℓ, quadFormOddRankRat_def]
  have hqQ : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  simpa [hℓ] using div_pos (mul_pos (pow_pos (by linarith) _)
    (by simpa using prod_Icc_q_pow_sub_one_pos hqQ 1 (m - 2 * ℓ) m (by omega) (by omega)))
    (prod_Icc_q_pow_sub_one_pos hqQ 2 1 ℓ (by omega) (by omega))

/-- Positivity of `QuadraticForm.quadFormOffMidpointCount q m j τ` when `2 ≤ q`, `1 ≤ j`,
`2 * j ≤ m`, and `τ ∈ {1, -1}`. -/
theorem quadFormOffMidpointCount_pos {q m j : ℕ} {τ : ℤ} (hq : 2 ≤ q) (hj : 1 ≤ j)
    (h2j : 2 * j ≤ m) (hτ : τ = 1 ∨ τ = -1) :
    0 < quadFormOffMidpointCount q m j τ := by
  rw [← Nat.cast_pos (α := ℚ), cast_quadFormOffMidpointCount_eq_rat hq m j hτ,
    quadFormOffMidpointRat_def]
  have hqQ : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqj : (2 : ℚ) ≤ (q : ℚ) ^ j := by exact_mod_cast hq.trans (Nat.le_self_pow (by omega) q)
  have hfac : 0 < (q : ℚ) ^ j + (τ : ℚ) := by rcases hτ with rfl | rfl <;> norm_num <;> linarith
  simpa [hj, h2j] using div_pos (mul_pos (mul_pos (pow_pos (by linarith) _) hfac)
    (by simpa using prod_Icc_q_pow_sub_one_pos hqQ 1 (m - 2 * j + 1) m (by omega) (by omega)))
    (mul_pos (by norm_num) (prod_Icc_q_pow_sub_one_pos hqQ 2 1 j (by omega) (by omega)))

/-- Rational closed form for `E(2, m, j, 1) + E(2, m, j, -1)`. -/
theorem cast_quadFormOffMidpointCount_binary_add (m j : ℕ) :
    (quadFormOffMidpointCount 2 m j 1 : ℚ) + (quadFormOffMidpointCount 2 m j (-1) : ℚ) =
      if 1 ≤ j ∧ 2 * j ≤ m then
        (2 : ℚ) ^ (j ^ 2 + j) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, ((2 : ℚ) ^ i - 1)) /
          (∏ i ∈ Finset.Icc 1 j, ((2 : ℚ) ^ (2 * i) - 1))
      else 0 := by
  rw [cast_quadFormOffMidpointCount_eq_rat (by decide) m j (Or.inl rfl),
    cast_quadFormOffMidpointCount_eq_rat (by decide) m j (Or.inr rfl),
    quadFormOffMidpointRat_def, quadFormOffMidpointRat_def]
  norm_num; split_ifs with h
  · field_simp [(prod_Icc_q_pow_sub_one_pos (q := 2) (by norm_num) 2 1 j
      (by omega) (by omega)).ne']; rw [pow_add]; ring
  · ring

/-- Exact `ℕ` closed form for `E(2, m, j, 1) + E(2, m, j, -1)`. -/
theorem quadFormOffMidpointCount_binary_add (m j : ℕ) :
    quadFormOffMidpointCount 2 m j 1 + quadFormOffMidpointCount 2 m j (-1) =
      if 1 ≤ j ∧ 2 * j ≤ m then
        2 ^ (j ^ 2 + j) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (2 ^ i - 1)) /
          (∏ i ∈ Finset.Icc 1 j, (2 ^ (2 * i) - 1))
      else 0 := by
  have hq := cast_quadFormOffMidpointCount_binary_add m j; split_ifs at hq ⊢ with h
  · refine Nat.eq_div_of_mul_eq_left (Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
      (Nat.one_lt_pow (by have := (Finset.mem_Icc.mp hi).1; omega) (by decide))).ne' ?_
    rw [← Nat.cast_inj (R := ℚ)]; push_cast
    simp only [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, hq, div_mul_cancel₀ _ (prod_Icc_q_pow_sub_one_pos (q := 2) (by norm_num)
        2 1 j (by omega) (by omega)).ne']
  · rw [← Nat.cast_add] at hq; exact_mod_cast hq

/-! ### 4. Exact weight distributions of `R_2(2, m)`, `HRM_q(2, m)`, and `PRM_q(2, m)` -/

private lemma hammingNorm_add_const_zmod_two {m : ℕ}
    (Q : QuadraticForm (ZMod 2) (Fin m → ZMod 2)) :
    hammingNorm (fun x ↦ Q x + 1) = 2 ^ m - hammingNorm (Q : (Fin m → ZMod 2) → ZMod 2) :=
  Nat.eq_sub_of_add_eq <| by
    simp only [hammingNorm, show ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬a ≠ 0 by decide]
    rw [add_comm, Finset.card_filter_add_card_filter_not]; simp [ZMod.card]

private lemma quadForm_add_const_mem_binary_two {m : ℕ}
    (Q : QuadraticForm (ZMod 2) (Fin m → ZMod 2)) (c : ZMod 2) :
    (fun x ↦ Q x + c) ∈ reedMullerCode (ZMod 2) 2 m :=
  (reedMullerCode (ZMod 2) 2 m).add_mem (homogeneousReedMullerCode_le_reedMullerCode_two
    (ZMod 2) m (quadFormEquivHomogeneousReedMullerCode (ZMod 2) m Q).2)
    ((show c • monomialFun (ZMod 2) 0 = (fun _ ↦ c) from funext fun _ ↦ by simp) ▸
      (reedMullerCode (ZMod 2) 2 m).smul_mem c
        (monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)))

private lemma exists_quadForm_prod_of_mem_binary_two {m : ℕ} {g : (Fin m → ZMod 2) → ZMod 2}
    (hg : g ∈ reedMullerCode (ZMod 2) 2 m) :
    ∃ p : QuadraticForm (ZMod 2) (Fin m → ZMod 2) × ZMod 2, (fun x ↦ p.1 x + p.2) = g := by
  rw [reedMullerCode_def] at hg
  refine Submodule.span_induction ?_ ⟨0, by ext x; simp⟩ ?_ ?_ hg
  · rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.mem_coe, mem_reducedExponentsLE_iff, ZMod.card] at hi
    have hsum_le : ∑ j : Fin m, i j ≤ 2 := by exact_mod_cast hi.2
    rcases Nat.lt_trichotomy (∑ j : Fin m, i j) 1 with h0 | h1 | hgt
    · exact ⟨(0, 1), by ext x; simp [show i = 0 from funext fun j ↦
        Finset.sum_eq_zero_iff.mp (by omega : ∑ j, i j = 0) j (Finset.mem_univ j)]⟩
    · obtain ⟨j₀, hj₀1, hoth⟩ := fin_sum_one_eq_single h1
      exact ⟨(QuadraticMap.proj j₀ j₀, 0), funext fun x ↦ by
        rw [add_zero, QuadraticMap.proj_apply, monomialFun_apply, Finset.prod_eq_single j₀
          (fun j _ hne ↦ by rw [hoth j hne, pow_zero]) (by simp), hj₀1, pow_one]
        generalize x j₀ = a; revert a; decide⟩
    · obtain ⟨Q, hQ⟩ := exists_quadForm_of_mem_homogeneous (c := monomialFun (ZMod 2) i)
        (mem_homogeneousReedMullerCode_iff.mpr
          ⟨monomial (Finsupp.equivFunOnFinite.symm i) 1, isHomogeneous_monomial 1
            (by simpa [Finsupp.degree_eq_sum] using (by omega : ∑ j, i j = 2)),
            funext fun x ↦ by simp [evalFuncLinearMap_apply, eval_monomial,
              Finsupp.prod_fintype, monomialFun_apply]⟩)
      exact ⟨(Q, 0), funext fun x ↦ by simp [hQ]⟩
  · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ + p₂, by ext x; simp [add_apply]; ring⟩
  · rintro a _ _ ⟨p, rfl⟩; exact ⟨a • p, by ext x; simp [smul_apply, smul_eq_mul, mul_add]⟩

/-- Linear isomorphism `TauCeti.reedMullerCode (ZMod 2) 2 m ≃ₗ[ZMod 2]
QuadraticForm (ZMod 2) (Fin m → ZMod 2) × ZMod 2`, induced by `(Q, c) ↦ (x ↦ Q x + c)`. -/
def reedMullerBinaryTwoEquivQuadFormProd (m : ℕ) :
    reedMullerCode (ZMod 2) 2 m ≃ₗ[ZMod 2]
      (QuadraticForm (ZMod 2) (Fin m → ZMod 2) × ZMod 2) :=
  LinearEquiv.symm
    { toFun := fun p ↦ ⟨fun x ↦ p.1 x + p.2, quadForm_add_const_mem_binary_two p.1 p.2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun x ↦ by simp [add_apply]; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun x ↦ by simp [smul_apply, mul_add]
      invFun := fun f ↦ Classical.choose (exists_quadForm_prod_of_mem_binary_two f.2)
      left_inv := fun ⟨Q, c⟩ ↦
        have hs := Classical.choose_spec
          (exists_quadForm_prod_of_mem_binary_two (quadForm_add_const_mem_binary_two Q c))
        have h0 : _ = c := by simpa using congrFun hs 0
        Prod.ext (QuadraticMap.ext fun x ↦ add_right_cancel (h0 ▸ congrFun hs x)) h0
      right_inv := fun f ↦ Subtype.ext
        (Classical.choose_spec (exists_quadForm_prod_of_mem_binary_two f.2)) }

/-- Inverse evaluation of `reedMullerBinaryTwoEquivQuadFormProd` on `Fin m → ZMod 2`. -/
@[simp]
theorem reedMullerBinaryTwoEquivQuadFormProd_symm_apply_coe (m : ℕ)
    (p : QuadraticForm (ZMod 2) (Fin m → ZMod 2) × ZMod 2) :
    ((reedMullerBinaryTwoEquivQuadFormProd m).symm p : (Fin m → ZMod 2) → ZMod 2) =
      fun x ↦ p.1 x + p.2 := by rw [reedMullerBinaryTwoEquivQuadFormProd]; rfl

private lemma binary_two_weightDistribution_split (m w : ℕ) (hw : w ≤ 2 ^ m) :
    (reedMullerCode (ZMod 2) 2 m : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w =
      Nat.card {Q : QuadraticForm (ZMod 2) (Fin m → ZMod 2) //
        hammingNorm (Q : (Fin m → ZMod 2) → ZMod 2) = w} +
      Nat.card {Q : QuadraticForm (ZMod 2) (Fin m → ZMod 2) //
        hammingNorm (Q : (Fin m → ZMod 2) → ZMod 2) = 2 ^ m - w} := by
  classical
  let QF := QuadraticForm (ZMod 2) (Fin m → ZMod 2); let FN := (Fin m → ZMod 2) → ZMod 2
  have : Finite QF := Finite.of_injective (DFunLike.coe : QF → FN) fun _ _ h ↦
    QuadraticMap.ext (congrFun h)
  let e := reedMullerBinaryTwoEquivQuadFormProd m
  have hnorm : ∀ Q : QF, hammingNorm (Q : FN) ≤ 2 ^ m := fun Q ↦ by
    simpa [ZMod.card] using hammingNorm_le_card_fintype (x := (Q : FN))
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hval : ∀ {f : FN} (hf : f ∈ reedMullerCode (ZMod 2) 2 m),
      (fun x ↦ (e ⟨f, hf⟩).1 x + (e ⟨f, hf⟩).2) = f := fun hf ↦
    (reedMullerBinaryTwoEquivQuadFormProd_symm_apply_coe m _).symm.trans
      (congrArg Subtype.val (e.symm_apply_apply ⟨_, hf⟩))
  have heq : {f : FN // f ∈ (reedMullerCode (ZMod 2) 2 m : Set _) ∧ hammingNorm f = w} ≃
      {Q : QF // hammingNorm (Q : FN) = w} ⊕ {Q : QF // hammingNorm (Q : FN) = 2 ^ m - w} :=
    { toFun := fun ⟨f, hf, hfw⟩ ↦
        let p := e ⟨f, hf⟩; have hf' : (fun x ↦ p.1 x + p.2) = f := hval hf
        if hc0 : p.2 = 0 then Sum.inl ⟨p.1, by simpa [← hf', hc0] using hfw⟩
        else Sum.inr ⟨p.1, (hz2 p.2).elim (fun h ↦ absurd h hc0) fun h ↦ by
          rw [← hf', h, hammingNorm_add_const_zmod_two] at hfw; have := hnorm p.1; omega⟩
      invFun := Sum.elim (fun ⟨Q, hQ⟩ ↦ ⟨_, (e.symm (Q, 0)).2, by simpa [e] using hQ⟩)
        fun ⟨Q, hQ⟩ ↦ ⟨_, (e.symm (Q, 1)).2, by
          simp only [e, reedMullerBinaryTwoEquivQuadFormProd_symm_apply_coe,
            hammingNorm_add_const_zmod_two, hQ]; have := hnorm Q; omega⟩
      left_inv := fun ⟨f, hf, _⟩ ↦ Subtype.ext <| by
        rcases hz2 (e ⟨f, hf⟩).2 with h2 | h2
        · simpa [h2, e] using (by simpa [h2] using hval hf : (fun x ↦ (e ⟨f, hf⟩).1 x) = f)
        · simpa [h2, e] using
            (by simpa [h2] using hval hf : (fun x ↦ (e ⟨f, hf⟩).1 x + 1) = f)
      right_inv := fun s ↦ by rcases s with ⟨Q, _⟩ | ⟨Q, _⟩ <;>
        [simp [e.apply_symm_apply (Q, 0)]; simp [e.apply_symm_apply (Q, 1)]] }
  rw [Set.weightDistribution_def, Nat.card_congr heq, Nat.card_sum]

private lemma offMidpoint_weights_inj {q m j₁ j₂ : ℕ} (hq : 2 ≤ q) (hj₁ : 1 ≤ j₁)
    (h2j₁ : 2 * j₁ ≤ m) (h2j₂ : 2 * j₂ ≤ m) :
    let mid := q ^ m - q ^ (m - 1); let d := fun j ↦ (q - 1) * q ^ (m - j - 1)
    0 < mid - d j₁ ∧ mid - d j₁ < mid ∧ mid < mid + d j₁ ∧ mid + d j₁ < q ^ m ∧
      (mid - d j₁ = mid - d j₂ → j₁ = j₂) ∧ (mid + d j₁ = mid + d j₂ → j₁ = j₂) ∧
      mid - d j₁ ≠ mid + d j₂ := by
  intro mid d
  have hd_lt : d j₁ < q ^ (m - 1) := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega : m - j₁ - 1 ≤ m - 2))).trans_lt <| by
      rw [Nat.sub_mul, one_mul, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
      exact Nat.sub_lt (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hmid_ge : q ^ (m - 1) ≤ mid := by
    have := Nat.mul_le_mul_right (q ^ (m - 1)) hq
    rw [← pow_succ', show m - 1 + 1 = m by omega] at this; dsimp [mid]; omega
  have : 0 < d j₁ := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have : q ^ (m - 1) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hd_inj : d j₁ = d j₂ → j₁ = j₂ := fun h ↦ by
    have := Nat.pow_right_injective hq (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) h); omega
  exact ⟨by omega, by omega, by omega, by dsimp [mid]; omega,
    fun h ↦ hd_inj (by omega), fun h ↦ hd_inj (by omega), by omega⟩

private lemma sum_offMidpoint_single {q m j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (h2j : 2 * j ≤ m)
    (A B : ℕ → ℕ) (sub : Bool) :
    let w := if sub then q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1)
             else q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1)
    (∑ j' ∈ Finset.Icc 1 (m / 2),
      ((if w = q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j' - 1) then A j' else 0) +
       (if w = q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j' - 1) then B j' else 0))) =
      if sub then A j else B j := by
  intro w; have hinj := offMidpoint_weights_inj hq hj h2j h2j; dsimp only at hinj
  refine (Finset.sum_eq_single j (fun j' hj' hne ↦ ?_) fun h ↦ absurd (Finset.mem_Icc.mpr
    ⟨hj, (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩) h).trans ?_
  · have hj'm := (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hj').2).trans (Nat.mul_div_le m 2)
    have h₁ := offMidpoint_weights_inj hq hj h2j hj'm
    have h₂ := offMidpoint_weights_inj hq (Finset.mem_Icc.mp hj').1 hj'm h2j
    dsimp only at h₁ h₂; cases sub <;> dsimp [w]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h₂.2.2.2.2.2.2.symm,
        ite_eq_right_iff.mpr fun h ↦ absurd (h₂.2.2.2.2.2.1 h.symm) hne, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h₁.2.2.2.2.1 h).symm hne,
        ite_eq_right_iff.mpr fun h ↦ absurd h h₁.2.2.2.2.2.2, add_zero]
  · cases sub <;> dsimp [w] <;> simp [hinj.2.2.2.2.2.2, hinj.2.2.2.2.2.2.symm]

private lemma sum_offMidpoint_eq_zero_of_not_range {q m w : ℕ} (hq : 2 ≤ q) (hw : q ^ m ≤ w)
    (A B : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (m / 2),
      ((if w = q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1) then A j else 0) +
       (if w = q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1) then B j else 0)) = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    have hjm := (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hj).2).trans (Nat.mul_div_le m 2)
    have := offMidpoint_weights_inj (m := m) hq (Finset.mem_Icc.mp hj).1 hjm hjm
    dsimp only at this
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero]

private lemma two_pow_sub_half {m : ℕ} (hm : 1 ≤ m) : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by
  rw [show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm]]; omega

/-- Complete piecewise Hamming-weight distribution of `TauCeti.reedMullerCode (ZMod 2) 2 m`. -/
theorem weightDistribution_reedMullerCode_binary_two (m w : ℕ) :
    (reedMullerCode (ZMod 2) 2 m : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w =
      if w = 0 then 1
      else if w = 2 ^ m then 1
      else if 1 ≤ m ∧ w = 2 ^ (m - 1) then 2 * quadFormMidpointCount 2 m
      else ∑ j ∈ Finset.Icc 1 (m / 2),
        ((if w = 2 ^ (m - 1) - 2 ^ (m - j - 1) then
            quadFormOffMidpointCount 2 m j 1 + quadFormOffMidpointCount 2 m j (-1) else 0) +
         (if w = 2 ^ (m - 1) + 2 ^ (m - j - 1) then
            quadFormOffMidpointCount 2 m j 1 + quadFormOffMidpointCount 2 m j (-1) else 0)) := by
  let f := fun j ↦ quadFormOffMidpointCount 2 m j 1 + quadFormOffMidpointCount 2 m j (-1)
  rcases eq_or_ne w 0 with rfl | hw0; · simp [Set.weightDistribution_zero]
  by_cases hwgt : 2 ^ m < w
  · rw [Set.weightDistribution_eq_zero_of_card_lt (by simpa [ZMod.card] using hwgt)]
    have hmid : ¬(1 ≤ m ∧ w = 2 ^ (m - 1)) := fun ⟨_, h⟩ ↦
      (Nat.pow_le_pow_right (by decide) (by omega : m - 1 ≤ m)).not_gt (h ▸ hwgt)
    simp only [hw0, show w ≠ 2 ^ m by omega, hmid, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (m / 2) with hm | _; · simp [hm]
    simpa only [two_pow_sub_half (by omega : 1 ≤ m), show 2 - 1 = 1 by rfl, one_mul] using
      (sum_offMidpoint_eq_zero_of_not_range (q := 2) (by decide) hwgt.le f f).symm
  rw [binary_two_weightDistribution_split m w (by omega),
    card_quadraticForm_hammingNorm_eq (ZMod 2) m w,
    card_quadraticForm_hammingNorm_eq (ZMod 2) m (2 ^ m - w)]
  simp only [ZMod.card]; have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
  rcases eq_or_ne w (2 ^ m) with rfl | hwm
  · rw [sum_offMidpoint_eq_zero_of_not_range (q := 2) (by decide) le_rfl _ _]
    simp [show ¬(1 ≤ m ∧ 2 ^ m = 2 ^ m - 2 ^ (m - 1)) by omega]
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hw0 hwgt hwm; omega
  have hhalf := two_pow_sub_half hm
  simp only [hw0, show 2 ^ m - w ≠ 0 by omega, hwm, hm, true_and, hhalf,
    show 2 - 1 = 1 by rfl, one_mul, ↓reduceIte]
  rcases eq_or_ne w (2 ^ (m - 1)) with rfl | hmid; · simp [hhalf, two_mul]
  simp only [hmid, show 2 ^ m - w ≠ 2 ^ (m - 1) by omega, ↓reduceIte, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm := Nat.mul_le_of_le_div 2 j m (Finset.mem_Icc.mp hj).2
  have : 2 ^ (m - j - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : 0 < 2 ^ (m - j - 1) := pow_pos (by decide) _; split_ifs <;> omega

/-- Binary second-order Reed–Muller weight multiplicity at `w = 0`. -/
theorem weightDistribution_reedMullerCode_binary_two_zero (m : ℕ) :
    (reedMullerCode (ZMod 2) 2 m : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (Submodule.zero_mem _)

/-- Binary second-order Reed–Muller weight multiplicity at full weight `w = 2 ^ m`. -/
theorem weightDistribution_reedMullerCode_binary_two_full (m : ℕ) :
    (reedMullerCode (ZMod 2) 2 m :
      Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ m) = 1 := by
  rw [weightDistribution_reedMullerCode_binary_two]; simp

/-- Binary second-order Reed–Muller weight multiplicity at midpoint `2 ^ (m - 1)` (`1 ≤ m`). -/
theorem weightDistribution_reedMullerCode_binary_two_midpoint {m : ℕ} (hm : 1 ≤ m) :
    (reedMullerCode (ZMod 2) 2 m :
        Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - 1)) =
      2 * quadFormMidpointCount 2 m := by
  rw [weightDistribution_reedMullerCode_binary_two]
  simp [(Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m - 1 < m)).ne, hm]

private lemma binary_two_shift_aux {m j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ m) (sub : Bool) :
    let w := if sub then 2 ^ (m - 1) - 2 ^ (m - j - 1) else 2 ^ (m - 1) + 2 ^ (m - j - 1)
    (reedMullerCode (ZMod 2) 2 m : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w =
      2 ^ (j ^ 2 + j) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (2 ^ i - 1)) /
        (∏ i ∈ Finset.Icc 1 j, (2 ^ (2 * i) - 1)) := by
  intro w; have hinj := offMidpoint_weights_inj (q := 2) (m := m) (by decide) hj h2j h2j
  let f := fun j' ↦ quadFormOffMidpointCount 2 m j' 1 + quadFormOffMidpointCount 2 m j' (-1)
  have hsum := sum_offMidpoint_single (q := 2) (by decide) hj h2j f f sub
  simp only [two_pow_sub_half (by omega : 1 ≤ m), show 2 - 1 = 1 by rfl, one_mul] at hinj hsum
  rw [weightDistribution_reedMullerCode_binary_two]; cases sub <;> dsimp [w] at * <;>
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ by omega, hsum] <;>
    simp [f, quadFormOffMidpointCount_binary_add, hj, h2j]

/-- Binary second-order Reed–Muller weight multiplicity at `2 ^ (m - 1) - 2 ^ (m - j - 1)`. -/
theorem weightDistribution_reedMullerCode_binary_two_sub_shift {m j : ℕ} (hj : 1 ≤ j)
    (h2j : 2 * j ≤ m) :
    (reedMullerCode (ZMod 2) 2 m :
      Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - 1) - 2 ^ (m - j - 1)) =
      2 ^ (j ^ 2 + j) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (2 ^ i - 1)) /
        (∏ i ∈ Finset.Icc 1 j, (2 ^ (2 * i) - 1)) := binary_two_shift_aux hj h2j true

/-- Binary second-order Reed–Muller weight multiplicity at `2 ^ (m - 1) + 2 ^ (m - j - 1)`. -/
theorem weightDistribution_reedMullerCode_binary_two_add_shift {m j : ℕ} (hj : 1 ≤ j)
    (h2j : 2 * j ≤ m) :
    (reedMullerCode (ZMod 2) 2 m :
      Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - 1) + 2 ^ (m - j - 1)) =
      2 ^ (j ^ 2 + j) * (∏ i ∈ Finset.Icc (m - 2 * j + 1) m, (2 ^ i - 1)) /
        (∏ i ∈ Finset.Icc 1 j, (2 ^ (2 * i) - 1)) := binary_two_shift_aux hj h2j false

/-- Complete Hamming-weight distribution of `homogeneousReedMullerCode F m` over an arbitrary
finite field `F` (`q = Fintype.card F`). -/
theorem weightDistribution_homogeneousReedMullerCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m w : ℕ) :
    let q := Fintype.card F
    (homogeneousReedMullerCode F m : Set ((Fin m → F) → F)).weightDistribution w =
      if w = 0 then 1
      else if 1 ≤ m ∧ w = q ^ m - q ^ (m - 1) then quadFormMidpointCount q m
      else ∑ j ∈ Finset.Icc 1 (m / 2),
        ((if w = q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1) then
            quadFormOffMidpointCount q m j 1 else 0) +
         (if w = q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1) then
            quadFormOffMidpointCount q m j (-1) else 0)) := by
  intro q; let e := quadFormEquivHomogeneousReedMullerCode F m
  rw [Set.weightDistribution_def, ← QuadraticForm.card_quadraticForm_hammingNorm_eq F m w]
  exact Nat.card_congr
    { toFun := fun ⟨c, hc, hcw⟩ ↦ ⟨e.symm ⟨c, hc⟩, by simpa [e] using hcw⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨(e Q : _), Subtype.coe_prop _, by simpa [e] using hQ⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp [e])
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _) }

/-- Weight multiplicity of `homogeneousReedMullerCode F m` at `w = 0`. -/
theorem weightDistribution_homogeneousReedMullerCode_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) :
    (homogeneousReedMullerCode F m : Set ((Fin m → F) → F)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (Submodule.zero_mem _)

/-- Weight multiplicity of `homogeneousReedMullerCode F m` at midpoint `q ^ m - q ^ (m - 1)`. -/
theorem weightDistribution_homogeneousReedMullerCode_midpoint (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) :
    let q := Fintype.card F
    (homogeneousReedMullerCode F m : Set ((Fin m → F) → F)).weightDistribution
        (q ^ m - q ^ (m - 1)) = quadFormMidpointCount q m := by
  intro q; dsimp only [q]
  have := Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) (by omega : m - 1 < m)
  rw [weightDistribution_homogeneousReedMullerCode]
  simp [show Fintype.card F ^ m - Fintype.card F ^ (m - 1) ≠ 0 by omega, hm]

/-- Weight multiplicity of `homogeneousReedMullerCode F m` at signed off-midpoint weights. -/
theorem weightDistribution_homogeneousReedMullerCode_offMidpoint (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m j : ℕ} {τ : ℤ} (hj : 1 ≤ j) (h2j : 2 * j ≤ m) (hτ : τ = 1 ∨ τ = -1) :
    let q := Fintype.card F
    (homogeneousReedMullerCode F m : Set ((Fin m → F) → F)).weightDistribution
        (if τ = 1 then q ^ m - q ^ (m - 1) - (q - 1) * q ^ (m - j - 1)
         else q ^ m - q ^ (m - 1) + (q - 1) * q ^ (m - j - 1)) =
      quadFormOffMidpointCount q m j τ := by
  intro q; dsimp only [q]; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hinj := offMidpoint_weights_inj hq hj h2j h2j; dsimp only at hinj
  rw [weightDistribution_homogeneousReedMullerCode]
  rcases hτ with rfl | rfl <;> simp only [↓reduceIte, show ((-1 : ℤ) = 1) ↔ False by decide] <;>
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by omega] <;>
    [exact sum_offMidpoint_single hq hj h2j _ _ true;
     exact sum_offMidpoint_single hq hj h2j _ _ false]

/-- Complete Hamming-weight distribution of `ProjectiveReedMuller.code F m 2` over an arbitrary
finite field `F` (`q = Fintype.card F`). -/
theorem weightDistribution_projectiveReedMullerCode_two
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    [Fintype (Projectivization F (Fin (m + 1) → F))] (w : ℕ) :
    let q := Fintype.card F
    (ProjectiveReedMuller.code F m 2 :
        Set (Projectivization F (Fin (m + 1) → F) → F)).weightDistribution w =
      if w = 0 then 1
      else if w = q ^ m then quadFormMidpointCount q (m + 1)
      else ∑ j ∈ Finset.Icc 1 ((m + 1) / 2),
        ((if w = q ^ m - q ^ (m - j) then quadFormOffMidpointCount q (m + 1) j 1 else 0) +
         (if w = q ^ m + q ^ (m - j) then quadFormOffMidpointCount q (m + 1) j (-1) else 0)) := by
  intro q; dsimp only [q]
  rw [weightDistribution_projectiveReedMullerCode_two_eq,
    weightDistribution_homogeneousReedMullerCode]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcanc : ∀ a b, ((Fintype.card F - 1) * a = (Fintype.card F - 1) * b) ↔ a = b :=
    fun a b ↦ ⟨fun h ↦ Nat.mul_left_cancel (by omega) h, fun h ↦ h ▸ rfl⟩
  have hpow : Fintype.card F ^ (m + 1) - Fintype.card F ^ m =
      (Fintype.card F - 1) * Fintype.card F ^ m := by rw [Nat.sub_mul, one_mul, pow_succ']
  simp only [Nat.add_sub_cancel, hpow, mul_eq_zero, Nat.sub_eq_zero_iff_le,
    show ¬(Fintype.card F ≤ 1) by omega, false_or, show 1 ≤ m + 1 by omega, true_and, hcanc]
  congr 1; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm := Nat.mul_le_of_le_div 2 j (m + 1) (Finset.mem_Icc.mp hj).2
  simp only [show m + 1 - j - 1 = m - j by omega, ← Nat.mul_sub_left_distrib, ← mul_add, hcanc]

/-- Weight multiplicity of `ProjectiveReedMuller.code F m 2` at `w = 0`. -/
theorem weightDistribution_projectiveReedMullerCode_two_zero
    (F : Type*) [Field F] [DecidableEq F] (m : ℕ)
    [Fintype (Projectivization F (Fin (m + 1) → F))] :
    (ProjectiveReedMuller.code F m 2 :
        Set (Projectivization F (Fin (m + 1) → F) → F)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (Submodule.zero_mem _)

/-- Weight multiplicity of `ProjectiveReedMuller.code F m 2` at midpoint weight `q ^ m`. -/
theorem weightDistribution_projectiveReedMullerCode_two_midpoint
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    [Fintype (Projectivization F (Fin (m + 1) → F))] :
    let q := Fintype.card F
    (ProjectiveReedMuller.code F m 2 :
      Set (Projectivization F (Fin (m + 1) → F) → F)).weightDistribution (q ^ m) =
      quadFormMidpointCount q (m + 1) := by
  intro q; rw [weightDistribution_projectiveReedMullerCode_two]; simp [q, Fintype.card_ne_zero]

/-- Weight multiplicity of `ProjectiveReedMuller.code F m 2` at signed off-midpoint weights
`q ^ m ∓ q ^ (m - j)`. -/
theorem weightDistribution_projectiveReedMullerCode_two_offMidpoint
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m j : ℕ} {τ : ℤ}
    [Fintype (Projectivization F (Fin (m + 1) → F))]
    (hj : 1 ≤ j) (h2j : 2 * j ≤ m + 1) (hτ : τ = 1 ∨ τ = -1) :
    let q := Fintype.card F
    (ProjectiveReedMuller.code F m 2 :
        Set (Projectivization F (Fin (m + 1) → F) → F)).weightDistribution
        (if τ = 1 then q ^ m - q ^ (m - j) else q ^ m + q ^ (m - j)) =
      quadFormOffMidpointCount q (m + 1) j τ := by
  intro q; dsimp only [q]
  have hmain := weightDistribution_homogeneousReedMullerCode_offMidpoint F
    (m := m + 1) (j := j) (τ := τ) hj h2j hτ
  have hpow : Fintype.card F ^ (m + 1) - Fintype.card F ^ m =
      (Fintype.card F - 1) * Fintype.card F ^ m := by rw [Nat.sub_mul, one_mul, pow_succ']
  rw [weightDistribution_projectiveReedMullerCode_two_eq]
  rcases hτ with rfl | rfl <;>
    simp only [↓reduceIte, show ((-1 : ℤ) = 1) ↔ False by decide, Nat.add_sub_cancel, hpow,
      show m + 1 - j - 1 = m - j by omega] at hmain ⊢ <;>
    [rwa [Nat.mul_sub_left_distrib]; rwa [mul_add]]

/-- Concrete witness for `TauCeti.reedMullerCode (ZMod 2) 2 3`: exact counts `(1, 28, 70, 28, 1)`
at weights `(0, 2, 4, 6, 8)` summing to `128 = 2 ^ 7`. -/
theorem weightDistribution_reedMullerCode_binary_two_fin3 :
    (reedMullerCode (ZMod 2) 2 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 0 = 1 ∧
    (reedMullerCode (ZMod 2) 2 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 2 = 28 ∧
    (reedMullerCode (ZMod 2) 2 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 4 = 70 ∧
    (reedMullerCode (ZMod 2) 2 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 6 = 28 ∧
    (reedMullerCode (ZMod 2) 2 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 8 = 1 := by
  simp only [weightDistribution_reedMullerCode_binary_two, quadFormMidpointCount_def,
    quadFormOffMidpointCount_def, quadFormOddRankCount_def]; decide

/-- Concrete witness for `homogeneousReedMullerCode (ZMod 3) 2`: exact counts `(1, 12, 8, 6)` at
weights `(0, 4, 6, 8)` summing to `27 = 3 ^ 3`. -/
theorem weightDistribution_homogeneousReedMullerCode_zmod_three :
    (homogeneousReedMullerCode (ZMod 3) 2 :
        Set ((Fin 2 → ZMod 3) → ZMod 3)).weightDistribution 0 = 1 ∧
    (homogeneousReedMullerCode (ZMod 3) 2 :
        Set ((Fin 2 → ZMod 3) → ZMod 3)).weightDistribution 4 = 12 ∧
    (homogeneousReedMullerCode (ZMod 3) 2 :
        Set ((Fin 2 → ZMod 3) → ZMod 3)).weightDistribution 6 = 8 ∧
    (homogeneousReedMullerCode (ZMod 3) 2 :
        Set ((Fin 2 → ZMod 3) → ZMod 3)).weightDistribution 8 = 6 := by
  simp only [weightDistribution_homogeneousReedMullerCode, ZMod.card,
    quadFormMidpointCount_def, quadFormOffMidpointCount_def, quadFormOddRankCount_def]; decide

/-- Concrete witness for `ProjectiveReedMuller.code (ZMod 2) 2 2`: exact counts `(1, 21, 35, 7)`
at weights `(0, 2, 4, 6)` summing to `64 = 2 ^ 6`. -/
theorem weightDistribution_projectiveReedMullerCode_two_zmod_two :
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) :=
      Fintype.ofEquiv _ (ProjectiveReedMuller.projCellEquiv (ZMod 2) 2)
    (ProjectiveReedMuller.code (ZMod 2) 2 2 :
        Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 0 = 1 ∧
    (ProjectiveReedMuller.code (ZMod 2) 2 2 :
        Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 2 = 21 ∧
    (ProjectiveReedMuller.code (ZMod 2) 2 2 :
        Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 4 = 35 ∧
    (ProjectiveReedMuller.code (ZMod 2) 2 2 :
        Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)).weightDistribution 6 = 7 := by
  intro _
  simp only [weightDistribution_projectiveReedMullerCode_two, ZMod.card,
    quadFormMidpointCount_def, quadFormOffMidpointCount_def, quadFormOddRankCount_def]; decide

end ReedMuller
