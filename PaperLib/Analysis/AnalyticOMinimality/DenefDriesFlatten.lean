/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DenefDriesCube

/-!
# Projective Analytic Flattening for `anDivInvLang` Terms

Represents arbitrary `anDivInvLang`-terms over `Fin K` under reciprocal coordinate normalization
(`decodeCoord`) by finite disjunctions of projective analytic branches (`ProjBranch` /
`TupleBranch`) with auxiliary witnesses in $[-1, 1]^m$.

## Main declarations

* `FirstOrder.Language.anDivInv_realize_anDiv_of_not`,
  `FirstOrder.Language.anDivInv_realize_anAnalyticFun_of_not_mem`: vanishing of restricted division
  and restricted analytic symbols outside their domains in every model of `anDivInvTheory`.
* `FirstOrder.Language.decodeCoord`, `FirstOrder.Language.OuterPos`,
  `FirstOrder.Language.ProjBranch`, `FirstOrder.Language.TupleBranch`,
  `FirstOrder.Language.Represents`, `FirstOrder.Language.RepresentsTuple`: projective-pair branch
  representation.
* `FirstOrder.Language.exists_projRep`, `FirstOrder.Language.exists_tupleRep_of_projReps`:
  structural induction proving every `anDivInvLang`-term (and finite tuple of terms) admits a
  uniform finite projective analytic representation across all models of `anDivInvTheory`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure Filter Topology

namespace FirstOrder.Language

section UniversalEval

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- Outside $|x| \le |y|$ with $y \ne 0$, the restricted division term `anDiv` vanishes in every
model of `anDivInvTheory`. -/
lemma anDivInv_realize_anDiv_of_not {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (v : γ → M)
    (h : t₂.realize v = 0 ∨ (t₂.realize v) ^ 2 < (t₁.realize v) ^ 2) :
    (anDiv t₁ t₂).realize v = 0 := by
  let x : M := t₁.realize v
  let y : M := t₂.realize v
  have hval : (anDiv t₁ t₂).realize v =
      (anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).realize
        (Sum.elim Empty.elim ![x, y]) := by
    change funMap (L := anDivInvLang) _ (fun i ↦ (![t₁, t₂] i).realize v) =
      funMap (L := anDivInvLang) _
        (fun i ↦ (![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] i).realize _)
    congr 1; ext i; fin_cases i <;> rfl
  rw [hval]
  let φ : anDivInvLang.BoundedFormula Empty 2 :=
    ((Term.var (Sum.inr 1) =' anConst 0) ⊔
      anLt (anMul (Term.var (Sum.inr 1)) (Term.var (Sum.inr 1)))
        (anMul (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))) ⟹
      (anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) =' anConst 0)
  have hqf : φ.IsQF := ((isQF_equal _ _).sup (isQF_anLt _ _)).imp (isQF_equal _ _)
  have hM := realize_of_realize_real_of_isQF (φ := φ) hqf (fun z ↦ by
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, realize_anLt_real, realize_anMul_real, realize_anDiv_real,
      realize_anConst_real, Term.realize_var, Sum.elim_inr]
    intro hz
    apply Real.restrictedDivFun_of_not
    rintro ⟨hle, hne⟩
    rcases hz with h0 | hlt
    · exact hne h0
    · have hsq : (z 0) ^ 2 ≤ (z 1) ^ 2 := by
        simpa only [sq_abs] using sq_le_sq.mpr (by simpa only [abs_abs] using hle)
      linarith [sq (z 0), sq (z 1)]) M ![x, y]
  simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, anDivInv_realize_anLt, anDivInv_realize_anMul,
    anDivInv_realize_anConst_zero, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hM
  exact hM (h.imp id fun hlt ↦ by simpa only [sq] using hlt)

/-- Outside `InUnitCubeM`, every restricted analytic function symbol vanishes in every model of
`anDivInvTheory`. -/
lemma anDivInv_realize_anAnalyticFun_of_not_mem {γ : Type*} {k : ℕ}
    (g : (Fin k → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (Real.unitCube k))
    (ts : Fin k → anDivInvLang.Term γ)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (v : γ → M)
    (hnot : ¬ InUnitCubeM M (fun j ↦ (ts j).realize v)) :
    (anAnalyticFun g hg ts).realize v = 0 := by
  let x : Fin k → M := fun j ↦ (ts j).realize v
  have hval : (anAnalyticFun g hg ts).realize v =
      (anAnalyticFun g hg (fun j ↦ Term.var (Sum.inr j))).realize (Sum.elim Empty.elim x) := by
    change funMap (L := anDivInvLang) _ _ = funMap (L := anDivInvLang) _ _
    congr 1
  rw [hval]
  let vars : Fin k → anDivInvLang.Term (Empty ⊕ Fin k) := fun j ↦ Term.var (Sum.inr j)
  let φ : anDivInvLang.BoundedFormula Empty k :=
    (∼(anInCube vars)) ⟹ (anAnalyticFun g hg vars =' anConst 0)
  have hqf : φ.IsQF := (isQF_anInCube vars).not.imp (isQF_equal _ _)
  have hM := realize_of_realize_real_of_isQF (φ := φ) hqf (fun z ↦ by
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_anInCube_real,
      BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, realize_anConst_real,
      vars, Term.realize_var, Sum.elim_inr]
    intro hnot_z
    exact Set.indicator_of_notMem hnot_z g) M x
  simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_not, anDivInv_realize_anInCube,
    BoundedFormula.realize_bdEqual, anDivInv_realize_anConst_zero,
    vars, Term.realize_var, Sum.elim_inr] at hM
  exact hM hnot

/-- Coordinate projection is real-analytic on the unit cube. -/
lemma analyticOnNhd_proj_unitCube {K : ℕ} (i : Fin K) :
    AnalyticOnNhd ℝ (fun p : Fin K → ℝ ↦ p i) (Real.unitCube K) :=
  fun _ _ ↦ (analyticAt_pi_iff.mp analyticAt_id) i

/-- Precomposing a unit-cube analytic function with a coordinate map preserves analyticity. -/
lemma analyticOnNhd_comp_coord {k K : ℕ} {g : (Fin k → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (Real.unitCube k)) (σ : Fin k → Fin K) :
    AnalyticOnNhd ℝ (fun p : Fin K → ℝ ↦ g (fun j ↦ p (σ j))) (Real.unitCube K) := by
  intro p hp
  have hmem : (fun j ↦ p (σ j)) ∈ Real.unitCube k :=
    Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hp) (σ j)
  have hmap : AnalyticAt ℝ (fun q : Fin K → ℝ ↦ fun j ↦ q (σ j)) p :=
    analyticAt_pi_iff.mpr fun j ↦ (analyticAt_pi_iff.mp analyticAt_id) (σ j)
  exact (hg _ hmem).comp hmap

private lemma evalAn_eq_term_of_real_eq {K : ℕ}
    (g : (Fin K → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (Real.unitCube K))
    (rhs : anDivInvLang.Term (Fin K ⊕ Fin 0))
    (hreal : ∀ p ∈ Real.unitCube K, g p = rhs.realize (Sum.elim p Fin.elim0))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u) :
    evalAn M g hg u = rhs.realize (Sum.elim u Fin.elim0) := by
  let vars : Fin K → anDivInvLang.Term (Fin K ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let φ : anDivInvLang.Formula (Fin K) :=
    anInCube vars ⟹ (anAnalyticFun g hg vars =' rhs)
  have hR : ∀ p : Fin K → ℝ, Formula.Realize φ p := fun p ↦ by
    simp only [φ, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
      BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, vars, Term.realize, Sum.elim_inl]
    intro hp
    rw [Set.indicator_of_mem hp]
    convert hreal p hp using 2
    exact funext fun x ↦ by cases x with | inl _ => rfl | inr i => exact Fin.elim0 i
  have hM := realize_formula_of_realize_real_of_isQF
    ((isQF_anInCube vars).imp (isQF_equal _ _)) hR M u
  simp only [Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
    BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model, vars, Term.realize,
    Sum.elim_inl] at hM
  convert hM hu using 2
  exact funext fun x ↦ by cases x with | inl _ => rfl | inr i => exact Fin.elim0 i

/-- `evalAn` of a coordinate projection equals that coordinate on `InUnitCubeM`. -/
lemma evalAn_proj {K : ℕ} (i : Fin K)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u)
    {hp : AnalyticOnNhd ℝ (fun p : Fin K → ℝ ↦ p i) (Real.unitCube K)} :
    evalAn M (fun p ↦ p i) hp u = u i :=
  evalAn_eq_term_of_real_eq _ hp (Term.var (Sum.inl i)) (fun _ _ ↦ rfl) M hu

/-- `evalAn` respects pointwise addition on `InUnitCubeM`. -/
lemma evalAn_add {K : ℕ} {f g : (Fin K → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (Real.unitCube K)) (hg : AnalyticOnNhd ℝ g (Real.unitCube K))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u)
    {hfg : AnalyticOnNhd ℝ (fun p ↦ f p + g p) (Real.unitCube K)} :
    evalAn M (fun p ↦ f p + g p) hfg u = evalAn M f hf u + evalAn M g hg u := by
  let vars : Fin K → anDivInvLang.Term (Fin K ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  have h := evalAn_eq_term_of_real_eq (fun p ↦ f p + g p) hfg
    (anAdd (anAnalyticFun f hf vars) (anAnalyticFun g hg vars))
    (fun p hp ↦ by
      simp only [realize_anAdd_real, realize_anAnalyticFun_real, vars, Term.realize, Sum.elim_inl,
        Set.indicator_of_mem hp]) M hu
  simpa only [anDivInv_realize_anAdd, realize_anAnalyticFun_model, vars, Term.realize,
    Sum.elim_inl] using h

/-- `evalAn` respects pointwise multiplication on `InUnitCubeM`. -/
lemma evalAn_mul {K : ℕ} {f g : (Fin K → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (Real.unitCube K)) (hg : AnalyticOnNhd ℝ g (Real.unitCube K))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u)
    {hfg : AnalyticOnNhd ℝ (fun p ↦ f p * g p) (Real.unitCube K)} :
    evalAn M (fun p ↦ f p * g p) hfg u = evalAn M f hf u * evalAn M g hg u := by
  let vars : Fin K → anDivInvLang.Term (Fin K ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  have h := evalAn_eq_term_of_real_eq (fun p ↦ f p * g p) hfg
    (anMul (anAnalyticFun f hf vars) (anAnalyticFun g hg vars))
    (fun p hp ↦ by
      simp only [realize_anMul_real, realize_anAnalyticFun_real, vars, Term.realize, Sum.elim_inl,
        Set.indicator_of_mem hp]) M hu
  simpa only [anDivInv_realize_anMul, realize_anAnalyticFun_model, vars, Term.realize,
    Sum.elim_inl] using h

/-- `evalAn` respects pointwise negation on `InUnitCubeM`. -/
lemma evalAn_neg {K : ℕ} {f : (Fin K → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (Real.unitCube K))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u)
    {hn : AnalyticOnNhd ℝ (fun p ↦ -(f p)) (Real.unitCube K)} :
    evalAn M (fun p ↦ -(f p)) hn u = -(evalAn M f hf u) := by
  let vars : Fin K → anDivInvLang.Term (Fin K ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  have h := evalAn_eq_term_of_real_eq (fun p ↦ -(f p)) hn (anNeg (anAnalyticFun f hf vars))
    (fun p hp ↦ by
      simp only [realize_anNeg_real, realize_anAnalyticFun_real, vars, Term.realize, Sum.elim_inl,
        Set.indicator_of_mem hp]) M hu
  simpa only [anDivInv_realize_anNeg, realize_anAnalyticFun_model, vars, Term.realize,
    Sum.elim_inl] using h

/-- `evalAn` respects pointwise subtraction on `InUnitCubeM`. -/
lemma evalAn_sub {K : ℕ} {f g : (Fin K → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (Real.unitCube K)) (hg : AnalyticOnNhd ℝ g (Real.unitCube K))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u)
    {hfg : AnalyticOnNhd ℝ (fun p ↦ f p - g p) (Real.unitCube K)} :
    evalAn M (fun p ↦ f p - g p) hfg u = evalAn M f hf u - evalAn M g hg u := by
  let vars : Fin K → anDivInvLang.Term (Fin K ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  have h := evalAn_eq_term_of_real_eq (fun p ↦ f p - g p) hfg
    (anSub (anAnalyticFun f hf vars) (anAnalyticFun g hg vars))
    (fun p hp ↦ by
      simp only [realize_anSub_real, realize_anAnalyticFun_real, vars, Term.realize, Sum.elim_inl,
        Set.indicator_of_mem hp]) M hu
  simpa only [anDivInv_realize_anSub, realize_anAnalyticFun_model, vars, Term.realize,
    Sum.elim_inl] using h

/-- `evalAn` respects coordinate reindexing on `InUnitCubeM`. -/
lemma evalAn_comp_coord {k K : ℕ} {g : (Fin k → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (Real.unitCube k)) (σ : Fin k → Fin K)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u)
    {hcomp : AnalyticOnNhd ℝ (fun p ↦ g (fun j ↦ p (σ j))) (Real.unitCube K)} :
    evalAn M (fun p ↦ g (fun j ↦ p (σ j))) hcomp u =
      evalAn M g hg (fun j ↦ u (σ j)) := by
  let vars : Fin k → anDivInvLang.Term (Fin K ⊕ Fin 0) := fun j ↦ Term.var (Sum.inl (σ j))
  have h := evalAn_eq_term_of_real_eq _ hcomp (anAnalyticFun g hg vars)
    (fun p hp ↦ by
      have hp' : (fun j ↦ p (σ j)) ∈ Real.unitCube k :=
        Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hp) (σ j)
      simp only [realize_anAnalyticFun_real, vars, Term.realize, Sum.elim_inl,
        Set.indicator_of_mem hp']) M hu
  simpa only [realize_anAnalyticFun_model, vars, Term.realize, Sum.elim_inl] using h

/-- Left congruence of `evalAn` for `Fin.addCases`. -/
lemma evalAn_addCases_left {n a b : ℕ}
    {f : Fin a → (Fin n → ℝ) → ℝ} {g : Fin b → (Fin n → ℝ) → ℝ}
    (hfg : ∀ i, AnalyticOnNhd ℝ (Fin.addCases f g i) (Real.unitCube n))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.unitCube n))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin n → M} (hu : InUnitCubeM M u) (i : Fin a) :
    evalAn M (Fin.addCases f g (Fin.castAdd b i)) (hfg _) u = evalAn M (f i) (hf i) u :=
  evalAn_congr_of_eqOn _ (hf i) (fun _ _ ↦ by simp) M hu

/-- Right congruence of `evalAn` for `Fin.addCases`. -/
lemma evalAn_addCases_right {n a b : ℕ}
    {f : Fin a → (Fin n → ℝ) → ℝ} {g : Fin b → (Fin n → ℝ) → ℝ}
    (hfg : ∀ i, AnalyticOnNhd ℝ (Fin.addCases f g i) (Real.unitCube n))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.unitCube n))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin n → M} (hu : InUnitCubeM M u) (j : Fin b) :
    evalAn M (Fin.addCases f g (Fin.natAdd a j)) (hfg _) u = evalAn M (g j) (hg j) u :=
  evalAn_congr_of_eqOn _ (hg j) (fun _ _ ↦ by simp) M hu

/-- Last-index congruence of `evalAn` for `Fin.snoc`. -/
lemma evalAn_snoc_last {n k : ℕ}
    {f : Fin k → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hfg : AnalyticOnNhd ℝ (Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) f g (Fin.last k))
      (Real.unitCube n))
    (hg : AnalyticOnNhd ℝ g (Real.unitCube n))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin n → M} (hu : InUnitCubeM M u) :
    evalAn M (Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) f g (Fin.last k)) hfg u =
      evalAn M g hg u :=
  evalAn_congr_of_eqOn _ hg (fun _ _ ↦ by simp) M hu

/-- Prefix congruence of `evalAn` for `Fin.snoc`. -/
lemma evalAn_snoc_castSucc {n k : ℕ}
    {f : Fin k → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ} {i : Fin k}
    (hfg : AnalyticOnNhd ℝ (Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) f g i.castSucc)
      (Real.unitCube n))
    (hf : AnalyticOnNhd ℝ (f i) (Real.unitCube n))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin n → M} (hu : InUnitCubeM M u) :
    evalAn M (Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) f g i.castSucc) hfg u =
      evalAn M (f i) hf u :=
  evalAn_congr_of_eqOn _ hf (fun _ _ ↦ by simp) M hu

private lemma evalAn_vecCons_zero {n k : ℕ} {f : (Fin n → ℝ) → ℝ}
    {fs : Fin k → (Fin n → ℝ) → ℝ}
    (h : AnalyticOnNhd ℝ (Matrix.vecCons f fs 0) (Real.unitCube n))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin n → M} (hu : InUnitCubeM M u) :
    evalAn M (Matrix.vecCons f fs 0) h u =
      evalAn M f (Eq.mp (congrArg (fun φ ↦ AnalyticOnNhd ℝ φ (Real.unitCube n))
        (Matrix.cons_val_zero f fs)) h) u :=
  evalAn_congr_of_eqOn h _ (fun _ _ ↦ rfl) M hu

private lemma evalAn_vecCons_one {n k : ℕ} {f g : (Fin n → ℝ) → ℝ}
    {fs : Fin k → (Fin n → ℝ) → ℝ}
    (h : AnalyticOnNhd ℝ (Matrix.vecCons f (Matrix.vecCons g fs) 1) (Real.unitCube n))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin n → M} (hu : InUnitCubeM M u) :
    evalAn M (Matrix.vecCons f (Matrix.vecCons g fs) 1) h u =
      evalAn M g (Eq.mp (congrArg (fun φ ↦ AnalyticOnNhd ℝ φ (Real.unitCube n))
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero])) h) u :=
  evalAn_congr_of_eqOn h _ (fun _ _ ↦ rfl) M hu

end UniversalEval

section ProjectiveFlattening

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- Decode unit-cube coordinates `u ∈ [-1, 1]^K` under mode `c : Fin K → Fin 3`:
mode `0` keeps `u i`, mode `1` decodes to `(u i)⁻¹`, and mode `2` decodes to `-(u i)⁻¹`. -/
noncomputable def decodeCoord {K : ℕ} {M : Type*} [anDivInvLang.Structure M]
    [M ⊨ anDivInvTheory] (c : Fin K → Fin 3) (u : Fin K → M) : Fin K → M :=
  fun i ↦ if c i = 0 then u i else if c i = 1 then (u i)⁻¹ else -(u i)⁻¹

@[simp] lemma decodeCoord_apply {K : ℕ} {M : Type*} [anDivInvLang.Structure M]
    [M ⊨ anDivInvTheory] (c : Fin K → Fin 3) (u : Fin K → M) (i : Fin K) :
    decodeCoord c u i = if c i = 0 then u i else if c i = 1 then (u i)⁻¹ else -(u i)⁻¹ := rfl

/-- Positivity condition for reciprocal-mode coordinates `c i ≠ 0`. -/
def OuterPos {K : ℕ} {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    (c : Fin K → Fin 3) (u : Fin K → M) : Prop :=
  ∀ i : Fin K, c i ≠ 0 → 0 < u i

@[simp] lemma outerPos_iff {K : ℕ} {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    (c : Fin K → Fin 3) (u : Fin K → M) :
    OuterPos c u ↔ ∀ i : Fin K, c i ≠ 0 → 0 < u i := Iff.rfl

/-- A projective analytic branch over `Fin K`: witness dimension `m`, unit-cube analytic
equations `fEq = 0`, positivity inequalities `fPos > 0`, and a projective fraction `num / den`
with `den > 0`. -/
structure ProjBranch (K : ℕ) where
  /-- Number of auxiliary cube witness variables. -/
  m : ℕ
  /-- Number of vanishing analytic constraints. -/
  rEq : ℕ
  /-- Number of strict positivity analytic constraints. -/
  rPos : ℕ
  /-- Vanishing constraints on `[-1, 1]^(K + m)`. -/
  fEq : Fin rEq → (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of each vanishing constraint on `[-1, 1]^(K + m)`. -/
  hfEq : ∀ α, AnalyticOnNhd ℝ (fEq α) (Real.unitCube (K + m))
  /-- Strict positivity constraints on `[-1, 1]^(K + m)`. -/
  fPos : Fin rPos → (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of each positivity constraint on `[-1, 1]^(K + m)`. -/
  hfPos : ∀ β, AnalyticOnNhd ℝ (fPos β) (Real.unitCube (K + m))
  /-- Numerator analytic function on `[-1, 1]^(K + m)`. -/
  num : (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of `num`. -/
  hnum : AnalyticOnNhd ℝ num (Real.unitCube (K + m))
  /-- Positive denominator analytic function on `[-1, 1]^(K + m)`. -/
  den : (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of `den`. -/
  hden : AnalyticOnNhd ℝ den (Real.unitCube (K + m))

/-- Satisfaction of a `ProjBranch` at parameter `u ∈ [-1, 1]^K` and witness `w ∈ [-1, 1]^m`. -/
def ProjBranch.Satisfies {K : ℕ} (b : ProjBranch K) (M : Type)
    [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin K → M) (w : Fin b.m → M) : Prop :=
  InUnitCubeM M w ∧
  (∀ α, evalAn M (b.fEq α) (b.hfEq α) (Fin.append u w) = 0) ∧
  (∀ β, 0 < evalAn M (b.fPos β) (b.hfPos β) (Fin.append u w)) ∧
  0 < evalAn M b.den b.hden (Fin.append u w)

/-- A finite list of projective branches represents `t` under coordinate mode `c` uniformly across
all models of `anDivInvTheory`. -/
def Represents {K : ℕ} (c : Fin K → Fin 3) (t : anDivInvLang.Term (Fin K))
    (B : List (ProjBranch K)) : Prop :=
  ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin K → M),
    InUnitCubeM M u → OuterPos c u →
    (∃ b ∈ B, ∃ w : Fin b.m → M, b.Satisfies M u w) ∧
    (∀ b ∈ B, ∀ w : Fin b.m → M, b.Satisfies M u w →
      evalAn M b.num b.hnum (Fin.append u w) =
        t.realize (decodeCoord c u) * evalAn M b.den b.hden (Fin.append u w))

/-- A joint projective analytic branch representing a `k`-tuple of terms simultaneously. -/
structure TupleBranch (K k : ℕ) where
  /-- Number of auxiliary cube witness variables. -/
  m : ℕ
  /-- Number of vanishing analytic constraints. -/
  rEq : ℕ
  /-- Number of strict positivity analytic constraints. -/
  rPos : ℕ
  /-- Vanishing constraints on `[-1, 1]^(K + m)`. -/
  fEq : Fin rEq → (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of each vanishing constraint. -/
  hfEq : ∀ α, AnalyticOnNhd ℝ (fEq α) (Real.unitCube (K + m))
  /-- Strict positivity constraints on `[-1, 1]^(K + m)`. -/
  fPos : Fin rPos → (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of each positivity constraint. -/
  hfPos : ∀ β, AnalyticOnNhd ℝ (fPos β) (Real.unitCube (K + m))
  /-- Component numerators on `[-1, 1]^(K + m)`. -/
  nums : Fin k → (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of each component numerator. -/
  hnums : ∀ j, AnalyticOnNhd ℝ (nums j) (Real.unitCube (K + m))
  /-- Component positive denominators on `[-1, 1]^(K + m)`. -/
  dens : Fin k → (Fin (K + m) → ℝ) → ℝ
  /-- Real-analyticity of each component denominator. -/
  hdens : ∀ j, AnalyticOnNhd ℝ (dens j) (Real.unitCube (K + m))

/-- Satisfaction of a `TupleBranch` at parameter `u ∈ [-1, 1]^K` and witness `w ∈ [-1, 1]^m`. -/
def TupleBranch.Satisfies {K k : ℕ} (tb : TupleBranch K k) (M : Type)
    [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin K → M) (w : Fin tb.m → M) : Prop :=
  InUnitCubeM M w ∧
  (∀ α, evalAn M (tb.fEq α) (tb.hfEq α) (Fin.append u w) = 0) ∧
  (∀ β, 0 < evalAn M (tb.fPos β) (tb.hfPos β) (Fin.append u w)) ∧
  (∀ j, 0 < evalAn M (tb.dens j) (tb.hdens j) (Fin.append u w))

/-- A finite list of `TupleBranch`es jointly represents a `k`-tuple of terms `ts` under mode `c`. -/
def RepresentsTuple {K k : ℕ} (c : Fin K → Fin 3)
    (ts : Fin k → anDivInvLang.Term (Fin K)) (TBs : List (TupleBranch K k)) : Prop :=
  ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin K → M),
    InUnitCubeM M u → OuterPos c u →
    (∃ tb ∈ TBs, ∃ w : Fin tb.m → M, tb.Satisfies M u w) ∧
    (∀ tb ∈ TBs, ∀ w : Fin tb.m → M, tb.Satisfies M u w →
      ∀ j : Fin k, evalAn M (tb.nums j) (tb.hnums j) (Fin.append u w) =
        (ts j).realize (decodeCoord c u) * evalAn M (tb.dens j) (tb.hdens j) (Fin.append u w))

private def TupleBranch.empty (K : ℕ) : TupleBranch K 0 where
  m := 0
  rEq := 0
  rPos := 0
  fEq := Fin.elim0
  hfEq := fun i ↦ Fin.elim0 i
  fPos := Fin.elim0
  hfPos := fun i ↦ Fin.elim0 i
  nums := Fin.elim0
  hnums := fun i ↦ Fin.elim0 i
  dens := Fin.elim0
  hdens := fun i ↦ Fin.elim0 i

private def leftBlock {K m₁ m₂ : ℕ} : Fin (K + m₁) → Fin (K + (m₁ + m₂)) :=
  Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j ↦ Fin.natAdd K (Fin.castAdd m₂ j))

private def rightBlock {K m₁ m₂ : ℕ} : Fin (K + m₂) → Fin (K + (m₁ + m₂)) :=
  Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j ↦ Fin.natAdd K (Fin.natAdd m₁ j))

private lemma append_comp_leftBlock {α : Type*} {K m₁ m₂ : ℕ}
    (u : Fin K → α) (w₁ : Fin m₁ → α) (w₂ : Fin m₂ → α) :
    (fun i ↦ Fin.append u (Fin.append w₁ w₂) (leftBlock i)) = Fin.append u w₁ := by
  ext i; refine Fin.addCases (fun _ ↦ by simp [leftBlock]) (fun _ ↦ by simp [leftBlock]) i

private lemma append_comp_rightBlock {α : Type*} {K m₁ m₂ : ℕ}
    (u : Fin K → α) (w₁ : Fin m₁ → α) (w₂ : Fin m₂ → α) :
    (fun i ↦ Fin.append u (Fin.append w₁ w₂) (rightBlock i)) = Fin.append u w₂ := by
  ext i; refine Fin.addCases (fun _ ↦ by simp [rightBlock]) (fun _ ↦ by simp [rightBlock]) i

private def TupleBranch.snoc {K k : ℕ} (tb : TupleBranch K k) (b : ProjBranch K) :
    TupleBranch K (k + 1) where
  m := tb.m + b.m
  rEq := tb.rEq + b.rEq
  rPos := tb.rPos + b.rPos
  fEq := Fin.addCases
    (fun α p ↦ tb.fEq α (fun i ↦ p (leftBlock i)))
    (fun α p ↦ b.fEq α (fun i ↦ p (rightBlock i)))
  hfEq := Fin.addCases
    (fun α ↦ by simpa only [Fin.addCases_left] using analyticOnNhd_comp_coord (tb.hfEq α) leftBlock)
    (fun α ↦ by
      simpa only [Fin.addCases_right] using analyticOnNhd_comp_coord (b.hfEq α) rightBlock)
  fPos := Fin.addCases
    (fun β p ↦ tb.fPos β (fun i ↦ p (leftBlock i)))
    (fun β p ↦ b.fPos β (fun i ↦ p (rightBlock i)))
  hfPos := Fin.addCases
    (fun β ↦ by
      simpa only [Fin.addCases_left] using analyticOnNhd_comp_coord (tb.hfPos β) leftBlock)
    (fun β ↦ by
      simpa only [Fin.addCases_right] using analyticOnNhd_comp_coord (b.hfPos β) rightBlock)
  nums := Fin.snoc (fun j p ↦ tb.nums j (fun i ↦ p (leftBlock i)))
    (fun p ↦ b.num (fun i ↦ p (rightBlock i)))
  hnums := Fin.lastCases
    (by simpa only [Fin.snoc_last] using analyticOnNhd_comp_coord b.hnum rightBlock)
    (fun j ↦ by
      simpa only [Fin.snoc_castSucc] using analyticOnNhd_comp_coord (tb.hnums j) leftBlock)
  dens := Fin.snoc (fun j p ↦ tb.dens j (fun i ↦ p (leftBlock i)))
    (fun p ↦ b.den (fun i ↦ p (rightBlock i)))
  hdens := Fin.lastCases
    (by simpa only [Fin.snoc_last] using analyticOnNhd_comp_coord b.hden rightBlock)
    (fun j ↦ by
      simpa only [Fin.snoc_castSucc] using analyticOnNhd_comp_coord (tb.hdens j) leftBlock)

private lemma TupleBranch.snoc_satisfies {K k : ℕ} (tb : TupleBranch K k) (b : ProjBranch K)
    (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u) (w₁ : Fin tb.m → M) (w₂ : Fin b.m → M) :
    (tb.snoc b).Satisfies M u (Fin.append w₁ w₂) ↔ tb.Satisfies M u w₁ ∧ b.Satisfies M u w₂ := by
  dsimp only [TupleBranch.Satisfies, ProjBranch.Satisfies, TupleBranch.snoc]
  constructor
  · rintro ⟨hw, heq, hpos, hden⟩
    obtain ⟨hw₁, hw₂⟩ := inUnitCubeM_append.mp hw
    have huv := inUnitCubeM_append.mpr ⟨hu, hw⟩
    refine ⟨⟨hw₁, fun α ↦ ?_, fun β ↦ ?_, fun j ↦ ?_⟩, ⟨hw₂, fun α ↦ ?_, fun β ↦ ?_, ?_⟩⟩
    · have h := heq (Fin.castAdd b.rEq α)
      rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfEq i) leftBlock) M huv,
        evalAn_comp_coord (tb.hfEq α) leftBlock M huv, append_comp_leftBlock] at h
      exact h
    · have h := hpos (Fin.castAdd b.rPos β)
      rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfPos i) leftBlock) M huv,
        evalAn_comp_coord (tb.hfPos β) leftBlock M huv, append_comp_leftBlock] at h
      exact h
    · have h := hden j.castSucc
      rw [evalAn_snoc_castSucc _ (analyticOnNhd_comp_coord (tb.hdens j) leftBlock) M huv,
        evalAn_comp_coord (tb.hdens j) leftBlock M huv, append_comp_leftBlock] at h
      exact h
    · have h := heq (Fin.natAdd tb.rEq α)
      rw [evalAn_addCases_right _ (fun i ↦ analyticOnNhd_comp_coord (b.hfEq i) rightBlock) M huv,
        evalAn_comp_coord (b.hfEq α) rightBlock M huv, append_comp_rightBlock] at h
      exact h
    · have h := hpos (Fin.natAdd tb.rPos β)
      rw [evalAn_addCases_right _ (fun i ↦ analyticOnNhd_comp_coord (b.hfPos i) rightBlock) M huv,
        evalAn_comp_coord (b.hfPos β) rightBlock M huv, append_comp_rightBlock] at h
      exact h
    · have h := hden (Fin.last k)
      rw [evalAn_snoc_last _ (analyticOnNhd_comp_coord b.hden rightBlock) M huv,
        evalAn_comp_coord b.hden rightBlock M huv, append_comp_rightBlock] at h
      exact h
  · rintro ⟨⟨hw₁, heq₁, hpos₁, hden₁⟩, ⟨hw₂, heq₂, hpos₂, hden₂⟩⟩
    have hw : InUnitCubeM M (Fin.append w₁ w₂) := inUnitCubeM_append.mpr ⟨hw₁, hw₂⟩
    have huv := inUnitCubeM_append.mpr ⟨hu, hw⟩
    refine ⟨hw, fun α ↦ ?_, fun β ↦ ?_, fun j ↦ ?_⟩
    · refine Fin.addCases (fun α₁ ↦ ?_) (fun α₂ ↦ ?_) α
      · rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfEq i) leftBlock) M huv,
          evalAn_comp_coord (tb.hfEq α₁) leftBlock M huv, append_comp_leftBlock]
        exact heq₁ α₁
      · rw [evalAn_addCases_right _ (fun i ↦ analyticOnNhd_comp_coord (b.hfEq i) rightBlock) M huv,
          evalAn_comp_coord (b.hfEq α₂) rightBlock M huv, append_comp_rightBlock]
        exact heq₂ α₂
    · refine Fin.addCases (fun β₁ ↦ ?_) (fun β₂ ↦ ?_) β
      · rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfPos i) leftBlock) M huv,
          evalAn_comp_coord (tb.hfPos β₁) leftBlock M huv, append_comp_leftBlock]
        exact hpos₁ β₁
      · rw [evalAn_addCases_right _ (fun i ↦ analyticOnNhd_comp_coord (b.hfPos i) rightBlock) M huv,
          evalAn_comp_coord (b.hfPos β₂) rightBlock M huv, append_comp_rightBlock]
        exact hpos₂ β₂
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [evalAn_snoc_last _ (analyticOnNhd_comp_coord b.hden rightBlock) M huv,
          evalAn_comp_coord b.hden rightBlock M huv, append_comp_rightBlock]
        exact hden₂
      · rw [evalAn_snoc_castSucc _ (analyticOnNhd_comp_coord (tb.hdens j') leftBlock) M huv,
          evalAn_comp_coord (tb.hdens j') leftBlock M huv, append_comp_leftBlock]
        exact hden₁ j'

/-- Combine per-coordinate projective representations into a joint tuple representation. -/
theorem exists_tupleRep_of_projReps {K : ℕ} (c : Fin K → Fin 3) :
    ∀ {k : ℕ} (ts : Fin k → anDivInvLang.Term (Fin K)),
      (∀ j : Fin k, ∃ B, Represents c (ts j) B) →
      ∃ TBs : List (TupleBranch K k), RepresentsTuple c ts TBs
  | 0, _, _ =>
    ⟨[TupleBranch.empty K], fun M _ _ u _ _ ↦
      ⟨⟨TupleBranch.empty K, List.mem_cons_self, Fin.elim0,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
       fun _ _ _ _ j ↦ Fin.elim0 j⟩⟩
  | k + 1, ts, hts => by
    obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c (fun j : Fin k ↦ ts j.castSucc)
      (fun j ↦ hts j.castSucc)
    obtain ⟨B, hB⟩ := hts (Fin.last k)
    refine ⟨TBs.flatMap fun tb ↦ B.map fun b ↦ tb.snoc b, fun M _ _ u hu hmv ↦ ?_⟩
    obtain ⟨⟨tb₀, htb₀, w₁₀, hw₁₀⟩, hfun₁⟩ := hTBs M u hu hmv
    obtain ⟨⟨b₀, hb₀, w₂₀, hw₂₀⟩, hfun₂⟩ := hB M u hu hmv
    constructor
    · refine ⟨tb₀.snoc b₀, List.mem_flatMap.mpr ⟨tb₀, htb₀, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩,
        Fin.append w₁₀ w₂₀, (tb₀.snoc_satisfies b₀ M hu w₁₀ w₂₀).mpr ⟨hw₁₀, hw₂₀⟩⟩
    · intro tb' htb' w hsat j
      rcases List.mem_flatMap.mp htb' with ⟨tb, htb, hmem⟩
      rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
      let w₁ : Fin tb.m → M := fun i ↦ w (Fin.castAdd b.m i)
      let w₂ : Fin b.m → M := fun i ↦ w (Fin.natAdd tb.m i)
      have hw_eq : Fin.append w₁ w₂ = (w : Fin (tb.m + b.m) → M) := by
        ext i; refine Fin.addCases (fun _ ↦ by simp [w₁]) (fun _ ↦ by simp [w₂]) i
      obtain ⟨hsat₁, hsat₂⟩ := (tb.snoc_satisfies b M hu w₁ w₂).mp (by rwa [hw_eq])
      have huv := inUnitCubeM_append.mpr ⟨hu, inUnitCubeM_append.mpr ⟨hsat₁.1, hsat₂.1⟩⟩
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have h1 : evalAn M ((tb.snoc b).nums (Fin.last k)) ((tb.snoc b).hnums (Fin.last k))
            (Fin.append u w) = evalAn M b.num b.hnum (Fin.append u w₂) :=
          (congrArg _ (congrArg (Fin.append u) hw_eq.symm)).trans
            ((evalAn_congr_of_eqOn ((tb.snoc b).hnums (Fin.last k))
              (analyticOnNhd_comp_coord b.hnum (rightBlock (m₁ := tb.m) (m₂ := b.m)))
              (fun _ _ ↦ by simp [TupleBranch.snoc]) M huv).trans
              ((evalAn_comp_coord b.hnum _ M huv).trans
                (congrArg _ (append_comp_rightBlock u w₁ w₂))))
        have h2 : evalAn M ((tb.snoc b).dens (Fin.last k)) ((tb.snoc b).hdens (Fin.last k))
            (Fin.append u w) = evalAn M b.den b.hden (Fin.append u w₂) :=
          (congrArg _ (congrArg (Fin.append u) hw_eq.symm)).trans
            ((evalAn_congr_of_eqOn ((tb.snoc b).hdens (Fin.last k))
              (analyticOnNhd_comp_coord b.hden (rightBlock (m₁ := tb.m) (m₂ := b.m)))
              (fun _ _ ↦ by simp [TupleBranch.snoc]) M huv).trans
              ((evalAn_comp_coord b.hden _ M huv).trans
                (congrArg _ (append_comp_rightBlock u w₁ w₂))))
        rw [h1, h2]
        exact hfun₂ b hb w₂ hsat₂
      · have h1 : evalAn M ((tb.snoc b).nums j'.castSucc) ((tb.snoc b).hnums j'.castSucc)
            (Fin.append u w) = evalAn M (tb.nums j') (tb.hnums j') (Fin.append u w₁) :=
          (congrArg _ (congrArg (Fin.append u) hw_eq.symm)).trans
            ((evalAn_congr_of_eqOn ((tb.snoc b).hnums j'.castSucc)
              (analyticOnNhd_comp_coord (tb.hnums j') (leftBlock (m₁ := tb.m) (m₂ := b.m)))
              (fun _ _ ↦ by simp [TupleBranch.snoc]) M huv).trans
              ((evalAn_comp_coord (tb.hnums j') _ M huv).trans
                (congrArg _ (append_comp_leftBlock u w₁ w₂))))
        have h2 : evalAn M ((tb.snoc b).dens j'.castSucc) ((tb.snoc b).hdens j'.castSucc)
            (Fin.append u w) = evalAn M (tb.dens j') (tb.hdens j') (Fin.append u w₁) :=
          (congrArg _ (congrArg (Fin.append u) hw_eq.symm)).trans
            ((evalAn_congr_of_eqOn ((tb.snoc b).hdens j'.castSucc)
              (analyticOnNhd_comp_coord (tb.hdens j') (leftBlock (m₁ := tb.m) (m₂ := b.m)))
              (fun _ _ ↦ by simp [TupleBranch.snoc]) M huv).trans
              ((evalAn_comp_coord (tb.hdens j') _ M huv).trans
                (congrArg _ (append_comp_leftBlock u w₁ w₂))))
        rw [h1, h2]
        exact hfun₁ tb htb w₁ hsat₁ j'

/-- Promote a `TupleBranch` to a `ProjBranch` with the same witness dimension by appending extra
equations and positivity conditions (automatically preserving `tb.dens j > 0`). -/
private def ProjBranch.ofTuple {K k e p : ℕ} (tb : TupleBranch K k)
    (extraEq : Fin e → (Fin (K + tb.m) → ℝ) → ℝ)
    (hExtraEq : ∀ i, AnalyticOnNhd ℝ (extraEq i) (Real.unitCube (K + tb.m)))
    (extraPos : Fin p → (Fin (K + tb.m) → ℝ) → ℝ)
    (hExtraPos : ∀ i, AnalyticOnNhd ℝ (extraPos i) (Real.unitCube (K + tb.m)))
    (num : (Fin (K + tb.m) → ℝ) → ℝ) (hnum : AnalyticOnNhd ℝ num (Real.unitCube (K + tb.m)))
    (den : (Fin (K + tb.m) → ℝ) → ℝ) (hden : AnalyticOnNhd ℝ den (Real.unitCube (K + tb.m))) :
    ProjBranch K where
  m := tb.m
  rEq := tb.rEq + e
  rPos := (tb.rPos + k) + p
  fEq := Fin.addCases tb.fEq extraEq
  hfEq := Fin.addCases (fun α ↦ by simpa only [Fin.addCases_left] using tb.hfEq α)
    (fun i ↦ by simpa only [Fin.addCases_right] using hExtraEq i)
  fPos := Fin.addCases (Fin.addCases tb.fPos tb.dens) extraPos
  hfPos := Fin.addCases
    (Fin.addCases
      (fun β ↦ by simpa only [Fin.addCases_left] using tb.hfPos β)
      (fun j ↦ by simpa only [Fin.addCases_left, Fin.addCases_right] using tb.hdens j))
    (fun i ↦ by simpa only [Fin.addCases_right] using hExtraPos i)
  num := num
  hnum := hnum
  den := den
  hden := hden

private lemma ProjBranch.ofTuple_satisfies {K k e p : ℕ} (tb : TupleBranch K k)
    (extraEq : Fin e → (Fin (K + tb.m) → ℝ) → ℝ)
    (hExtraEq : ∀ i, AnalyticOnNhd ℝ (extraEq i) (Real.unitCube (K + tb.m)))
    (extraPos : Fin p → (Fin (K + tb.m) → ℝ) → ℝ)
    (hExtraPos : ∀ i, AnalyticOnNhd ℝ (extraPos i) (Real.unitCube (K + tb.m)))
    (num : (Fin (K + tb.m) → ℝ) → ℝ) (hnum : AnalyticOnNhd ℝ num (Real.unitCube (K + tb.m)))
    (den : (Fin (K + tb.m) → ℝ) → ℝ) (hden : AnalyticOnNhd ℝ den (Real.unitCube (K + tb.m)))
    (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u) (w : Fin tb.m → M) :
    (ProjBranch.ofTuple tb extraEq hExtraEq extraPos hExtraPos num hnum den hden).Satisfies M u w ↔
      tb.Satisfies M u w ∧
      (∀ i, evalAn M (extraEq i) (hExtraEq i) (Fin.append u w) = 0) ∧
      (∀ i, 0 < evalAn M (extraPos i) (hExtraPos i) (Fin.append u w)) ∧
      0 < evalAn M den hden (Fin.append u w) := by
  dsimp only [ProjBranch.Satisfies, TupleBranch.Satisfies, ProjBranch.ofTuple]
  have hL : ∀ i, AnalyticOnNhd ℝ (Fin.addCases tb.fPos tb.dens i) (Real.unitCube (K + tb.m)) :=
    Fin.addCases (fun β ↦ by simpa only [Fin.addCases_left] using tb.hfPos β)
      (fun j ↦ by simpa only [Fin.addCases_right] using tb.hdens j)
  constructor
  · rintro ⟨hw, heq, hpos, hden_pos⟩
    have huv := inUnitCubeM_append.mpr ⟨hu, hw⟩
    refine ⟨⟨hw, fun α ↦ ?_, fun β ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_, hden_pos⟩
    · have h := heq (Fin.castAdd e α)
      rwa [evalAn_addCases_left _ tb.hfEq M huv] at h
    · have h := hpos (Fin.castAdd p (Fin.castAdd k β))
      rw [evalAn_addCases_left _ hL M huv, evalAn_addCases_left _ tb.hfPos M huv] at h
      exact h
    · have h := hpos (Fin.castAdd p (Fin.natAdd tb.rPos j))
      rw [evalAn_addCases_left _ hL M huv, evalAn_addCases_right _ tb.hdens M huv] at h
      exact h
    · have h := heq (Fin.natAdd tb.rEq i)
      rwa [evalAn_addCases_right _ hExtraEq M huv] at h
    · have h := hpos (Fin.natAdd (tb.rPos + k) i)
      rwa [evalAn_addCases_right _ hExtraPos M huv] at h
  · rintro ⟨⟨hw, heq₁, hpos₁, hden₁⟩, heq₂, hpos₂, hden_pos⟩
    have huv := inUnitCubeM_append.mpr ⟨hu, hw⟩
    refine ⟨hw, fun α ↦ ?_, fun β ↦ ?_, hden_pos⟩
    · refine Fin.addCases (fun α₁ ↦ ?_) (fun i ↦ ?_) α
      · rw [evalAn_addCases_left _ tb.hfEq M huv]; exact heq₁ α₁
      · rw [evalAn_addCases_right _ hExtraEq M huv]; exact heq₂ i
    · refine Fin.addCases (fun β' ↦ ?_) (fun i ↦ ?_) β
      · rw [evalAn_addCases_left _ hL M huv]
        refine Fin.addCases (fun β₁ ↦ ?_) (fun j ↦ ?_) β'
        · rw [evalAn_addCases_left _ tb.hfPos M huv]; exact hpos₁ β₁
        · rw [evalAn_addCases_right _ tb.hdens M huv]; exact hden₁ j
      · rw [evalAn_addCases_right _ hExtraPos M huv]; exact hpos₂ i

/-- Single branch inside `unitCube k` for a restricted analytic function applied to a `TupleBranch`,
introducing `k` cube witness coordinates `z ∈ [-1, 1]^k` with equations `d_j * z_j - n_j = 0`. -/
private def ProjBranch.insideAnalytic {K k : ℕ} (tb : TupleBranch K k)
    (g : (Fin k → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (Real.unitCube k)) : ProjBranch K where
  m := tb.m + k
  rEq := tb.rEq + k
  rPos := tb.rPos + k
  fEq := Fin.addCases
    (fun α p ↦ tb.fEq α (fun i ↦ p (leftBlock i)))
    (fun j p ↦ tb.dens j (fun i ↦ p (leftBlock i)) * p (Fin.natAdd K (Fin.natAdd tb.m j)) -
      tb.nums j (fun i ↦ p (leftBlock i)))
  hfEq := Fin.addCases
    (fun α ↦ by
      simpa only [Fin.addCases_left] using analyticOnNhd_comp_coord (tb.hfEq α) leftBlock)
    (fun j ↦ by
      rw [Fin.addCases_right]
      exact ((analyticOnNhd_comp_coord (tb.hdens j) leftBlock).mul
        (analyticOnNhd_proj_unitCube _)).sub (analyticOnNhd_comp_coord (tb.hnums j) leftBlock))
  fPos := Fin.addCases
    (fun β p ↦ tb.fPos β (fun i ↦ p (leftBlock i)))
    (fun j p ↦ tb.dens j (fun i ↦ p (leftBlock i)))
  hfPos := Fin.addCases
    (fun β ↦ by
      simpa only [Fin.addCases_left] using analyticOnNhd_comp_coord (tb.hfPos β) leftBlock)
    (fun j ↦ by
      simpa only [Fin.addCases_right] using analyticOnNhd_comp_coord (tb.hdens j) leftBlock)
  num := fun p ↦ g (fun j ↦ p (Fin.natAdd K (Fin.natAdd tb.m j)))
  hnum := analyticOnNhd_comp_coord hg (fun j ↦ Fin.natAdd K (Fin.natAdd tb.m j))
  den := fun _ ↦ 1
  hden := analyticOnNhd_const

private lemma ProjBranch.insideAnalytic_satisfies {K k : ℕ} (tb : TupleBranch K k)
    (g : (Fin k → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (Real.unitCube k))
    (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {u : Fin K → M} (hu : InUnitCubeM M u) (w : Fin tb.m → M) (z : Fin k → M) :
    (ProjBranch.insideAnalytic tb g hg).Satisfies M u (Fin.append w z) ↔
      tb.Satisfies M u w ∧ InUnitCubeM M z ∧
      ∀ j : Fin k, evalAn M (tb.dens j) (tb.hdens j) (Fin.append u w) * z j =
        evalAn M (tb.nums j) (tb.hnums j) (Fin.append u w) := by
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  dsimp only [ProjBranch.Satisfies, TupleBranch.Satisfies, ProjBranch.insideAnalytic]
  have hrelF : ∀ j : Fin k, AnalyticOnNhd ℝ
      (fun p : Fin (K + (tb.m + k)) → ℝ ↦
        tb.dens j (fun i ↦ p (leftBlock i)) * p (Fin.natAdd K (Fin.natAdd tb.m j)) -
          tb.nums j (fun i ↦ p (leftBlock i)))
      (Real.unitCube (K + (tb.m + k))) := fun j ↦
    ((analyticOnNhd_comp_coord (tb.hdens j) leftBlock).mul
      (analyticOnNhd_proj_unitCube _)).sub (analyticOnNhd_comp_coord (tb.hnums j) leftBlock)
  constructor
  · rintro ⟨hwz, heq, hpos, _⟩
    obtain ⟨hw, hz⟩ := inUnitCubeM_append.mp hwz
    have huv := inUnitCubeM_append.mpr ⟨hu, hwz⟩
    refine ⟨⟨hw, fun α ↦ ?_, fun β ↦ ?_, fun j ↦ ?_⟩, hz, fun j ↦ ?_⟩
    · have h := heq (Fin.castAdd k α)
      rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfEq i) leftBlock) M huv,
        evalAn_comp_coord (tb.hfEq α) leftBlock M huv, append_comp_leftBlock] at h
      exact h
    · have h := hpos (Fin.castAdd k β)
      rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfPos i) leftBlock) M huv,
        evalAn_comp_coord (tb.hfPos β) leftBlock M huv, append_comp_leftBlock] at h
      exact h
    · have h := hpos (Fin.natAdd tb.rPos j)
      rw [evalAn_addCases_right _ (fun i ↦ analyticOnNhd_comp_coord (tb.hdens i) leftBlock) M huv,
        evalAn_comp_coord (tb.hdens j) leftBlock M huv, append_comp_leftBlock] at h
      exact h
    · have h := heq (Fin.natAdd tb.rEq j)
      have hdL := analyticOnNhd_comp_coord (tb.hdens j) (leftBlock (m₁ := tb.m) (m₂ := k))
      have hnL := analyticOnNhd_comp_coord (tb.hnums j) (leftBlock (m₁ := tb.m) (m₂ := k))
      have hpj := analyticOnNhd_proj_unitCube (K := K + (tb.m + k))
        (Fin.natAdd K (Fin.natAdd tb.m j))
      rw [evalAn_addCases_right _ hrelF M huv, evalAn_sub (hdL.mul hpj) hnL M huv,
        evalAn_mul hdL hpj M huv, evalAn_comp_coord (tb.hdens j) leftBlock M huv,
        append_comp_leftBlock, evalAn_comp_coord (tb.hnums j) leftBlock M huv,
        append_comp_leftBlock, evalAn_proj _ M huv, Fin.append_right, Fin.append_right] at h
      exact sub_eq_zero.mp h
  · rintro ⟨⟨hw, heq₁, hpos₁, hden₁⟩, hz, hrel⟩
    have hwz := inUnitCubeM_append.mpr ⟨hw, hz⟩
    have huv := inUnitCubeM_append.mpr ⟨hu, hwz⟩
    refine ⟨hwz, fun α ↦ ?_, fun β ↦ ?_, ?_⟩
    · refine Fin.addCases (fun α₁ ↦ ?_) (fun j ↦ ?_) α
      · rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfEq i) leftBlock) M huv,
          evalAn_comp_coord (tb.hfEq α₁) leftBlock M huv, append_comp_leftBlock]
        exact heq₁ α₁
      · have hdL := analyticOnNhd_comp_coord (tb.hdens j) (leftBlock (m₁ := tb.m) (m₂ := k))
        have hnL := analyticOnNhd_comp_coord (tb.hnums j) (leftBlock (m₁ := tb.m) (m₂ := k))
        have hpj := analyticOnNhd_proj_unitCube (K := K + (tb.m + k))
          (Fin.natAdd K (Fin.natAdd tb.m j))
        rw [evalAn_addCases_right _ hrelF M huv, evalAn_sub (hdL.mul hpj) hnL M huv,
          evalAn_mul hdL hpj M huv, evalAn_comp_coord (tb.hdens j) leftBlock M huv,
          append_comp_leftBlock, evalAn_comp_coord (tb.hnums j) leftBlock M huv,
          append_comp_leftBlock, evalAn_proj _ M huv, Fin.append_right, Fin.append_right]
        exact sub_eq_zero.mpr (hrel j)
    · refine Fin.addCases (fun β₁ ↦ ?_) (fun j ↦ ?_) β
      · rw [evalAn_addCases_left _ (fun i ↦ analyticOnNhd_comp_coord (tb.hfPos i) leftBlock) M huv,
          evalAn_comp_coord (tb.hfPos β₁) leftBlock M huv, append_comp_leftBlock]
        exact hpos₁ β₁
      · rw [evalAn_addCases_right _ (fun i ↦ analyticOnNhd_comp_coord (tb.hdens i) leftBlock) M huv,
          evalAn_comp_coord (tb.hdens j) leftBlock M huv, append_comp_leftBlock]
        exact hden₁ j
    · rw [evalAn_const 1 analyticOnNhd_const M huv, map_one]; exact zero_lt_one

/-- Six sign-and-norm branches for `Real.restrictedDivFun` applied to a 2-tuple branch `tb`:
(0) `B = 0` → `0/1`, (1) `A² - B² > 0` → `0/1`,
(2) `B > 0 ∧ B² - A² = 0` → `A/B`, (3) `B > 0 ∧ B² - A² > 0` → `A/B`,
(4) `-B > 0 ∧ B² - A² = 0` → `(-A)/(-B)`, (5) `-B > 0 ∧ B² - A² > 0` → `(-A)/(-B)`. -/
private def divB0 {K : ℕ} (tb : TupleBranch K 2) : ProjBranch K :=
  ProjBranch.ofTuple tb ![fun p ↦ tb.nums 1 p * tb.dens 0 p]
    (fun i ↦ by fin_cases i; exact (tb.hnums 1).mul (tb.hdens 0))
    Fin.elim0 (fun i ↦ Fin.elim0 i)
    (fun _ ↦ 0) analyticOnNhd_const (fun _ ↦ 1) analyticOnNhd_const

private def divB1 {K : ℕ} (tb : TupleBranch K 2) : ProjBranch K :=
  let hA := (tb.hnums 0).mul (tb.hdens 1)
  let hB := (tb.hnums 1).mul (tb.hdens 0)
  ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i)
    ![fun p ↦ (tb.nums 0 p * tb.dens 1 p) * (tb.nums 0 p * tb.dens 1 p) -
      (tb.nums 1 p * tb.dens 0 p) * (tb.nums 1 p * tb.dens 0 p)]
    (fun i ↦ by fin_cases i; exact (hA.mul hA).sub (hB.mul hB))
    (fun _ ↦ 0) analyticOnNhd_const (fun _ ↦ 1) analyticOnNhd_const

private def divB2 {K : ℕ} (tb : TupleBranch K 2) : ProjBranch K :=
  let hA := (tb.hnums 0).mul (tb.hdens 1)
  let hB := (tb.hnums 1).mul (tb.hdens 0)
  ProjBranch.ofTuple tb
    ![fun p ↦ (tb.nums 1 p * tb.dens 0 p) * (tb.nums 1 p * tb.dens 0 p) -
      (tb.nums 0 p * tb.dens 1 p) * (tb.nums 0 p * tb.dens 1 p)]
    (fun i ↦ by fin_cases i; exact (hB.mul hB).sub (hA.mul hA))
    ![fun p ↦ tb.nums 1 p * tb.dens 0 p] (fun i ↦ by fin_cases i; exact hB)
    (fun p ↦ tb.nums 0 p * tb.dens 1 p) hA (fun p ↦ tb.nums 1 p * tb.dens 0 p) hB

private def divB3 {K : ℕ} (tb : TupleBranch K 2) : ProjBranch K :=
  let hA := (tb.hnums 0).mul (tb.hdens 1)
  let hB := (tb.hnums 1).mul (tb.hdens 0)
  ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i)
    ![fun p ↦ tb.nums 1 p * tb.dens 0 p,
      fun p ↦ (tb.nums 1 p * tb.dens 0 p) * (tb.nums 1 p * tb.dens 0 p) -
        (tb.nums 0 p * tb.dens 1 p) * (tb.nums 0 p * tb.dens 1 p)]
    (fun i ↦ by fin_cases i; exacts [hB, (hB.mul hB).sub (hA.mul hA)])
    (fun p ↦ tb.nums 0 p * tb.dens 1 p) hA (fun p ↦ tb.nums 1 p * tb.dens 0 p) hB

private def divB4 {K : ℕ} (tb : TupleBranch K 2) : ProjBranch K :=
  let hA := (tb.hnums 0).mul (tb.hdens 1)
  let hB := (tb.hnums 1).mul (tb.hdens 0)
  ProjBranch.ofTuple tb
    ![fun p ↦ (tb.nums 1 p * tb.dens 0 p) * (tb.nums 1 p * tb.dens 0 p) -
      (tb.nums 0 p * tb.dens 1 p) * (tb.nums 0 p * tb.dens 1 p)]
    (fun i ↦ by fin_cases i; exact (hB.mul hB).sub (hA.mul hA))
    ![fun p ↦ -(tb.nums 1 p * tb.dens 0 p)] (fun i ↦ by fin_cases i; exact hB.neg)
    (fun p ↦ -(tb.nums 0 p * tb.dens 1 p)) hA.neg
    (fun p ↦ -(tb.nums 1 p * tb.dens 0 p)) hB.neg

private def divB5 {K : ℕ} (tb : TupleBranch K 2) : ProjBranch K :=
  let hA := (tb.hnums 0).mul (tb.hdens 1)
  let hB := (tb.hnums 1).mul (tb.hdens 0)
  ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i)
    ![fun p ↦ -(tb.nums 1 p * tb.dens 0 p),
      fun p ↦ (tb.nums 1 p * tb.dens 0 p) * (tb.nums 1 p * tb.dens 0 p) -
        (tb.nums 0 p * tb.dens 1 p) * (tb.nums 0 p * tb.dens 1 p)]
    (fun i ↦ by fin_cases i; exacts [hB.neg, (hB.mul hB).sub (hA.mul hA)])
    (fun p ↦ -(tb.nums 0 p * tb.dens 1 p)) hA.neg
    (fun p ↦ -(tb.nums 1 p * tb.dens 0 p)) hB.neg

private def restrictedDivBranches {K : ℕ} (tb : TupleBranch K 2) : List (ProjBranch K) :=
  [divB0 tb, divB1 tb, divB2 tb, divB3 tb, divB4 tb, divB5 tb]

private def singletonBranch {K : ℕ}
    (num : (Fin (K + 0) → ℝ) → ℝ) (hnum : AnalyticOnNhd ℝ num (Real.unitCube (K + 0)))
    (den : (Fin (K + 0) → ℝ) → ℝ) (hden : AnalyticOnNhd ℝ den (Real.unitCube (K + 0))) :
    ProjBranch K where
  m := 0
  rEq := 0
  rPos := 0
  fEq := Fin.elim0
  hfEq := fun i ↦ Fin.elim0 i
  fPos := Fin.elim0
  hfPos := fun i ↦ Fin.elim0 i
  num := num
  hnum := hnum
  den := den
  hden := hden

private lemma represents_singletonBranch {K : ℕ} {c : Fin K → Fin 3}
    {t : anDivInvLang.Term (Fin K)}
    (num : (Fin (K + 0) → ℝ) → ℝ) (hnum : AnalyticOnNhd ℝ num (Real.unitCube (K + 0)))
    (den : (Fin (K + 0) → ℝ) → ℝ) (hden : AnalyticOnNhd ℝ den (Real.unitCube (K + 0)))
    (hpos : ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
      (u : Fin K → M), InUnitCubeM M u → OuterPos c u →
      0 < evalAn M den hden (Fin.append u Fin.elim0))
    (heq : ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
      (u : Fin K → M), InUnitCubeM M u → OuterPos c u →
      evalAn M num hnum (Fin.append u Fin.elim0) =
        t.realize (decodeCoord c u) * evalAn M den hden (Fin.append u Fin.elim0)) :
    Represents c t [singletonBranch num hnum den hden] := fun M _ _ u hu hmv ↦ by
  refine ⟨⟨singletonBranch num hnum den hden, List.mem_cons_self, Fin.elim0,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hpos M u hu hmv⟩,
    fun b hb w _ ↦ ?_⟩
  rcases List.mem_singleton.mp hb with rfl
  have hw : (w : Fin 0 → M) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  change evalAn M num hnum (Fin.append u (w : Fin 0 → M)) =
    t.realize (decodeCoord c u) * evalAn M den hden (Fin.append u (w : Fin 0 → M))
  rw [hw]
  exact heq M u hu hmv

private lemma represents_restrictedDiv_of_tupleRep {K : ℕ} (c : Fin K → Fin 3)
    (ts : Fin 2 → anDivInvLang.Term (Fin K)) {TBs : List (TupleBranch K 2)}
    (hTBs : RepresentsTuple c ts TBs) :
    Represents c
      (Term.func (RealExpansionFunc.familySym Real.restrictedDivFun
        (Or.inr Real.restrictedDivFun_mem_divInvFamily) : anDivInvLang.Functions 2) ts)
      (TBs.flatMap restrictedDivBranches) := by
  intro M _ _ u hu hmv
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  obtain ⟨⟨tb₀, htb₀, w₀, hsat₀⟩, hfun⟩ := hTBs M u hu hmv
  have hdiv_eq : (Term.func (RealExpansionFunc.familySym Real.restrictedDivFun
      (Or.inr Real.restrictedDivFun_mem_divInvFamily) : anDivInvLang.Functions 2) ts).realize
      (decodeCoord c u) = (anDiv (ts 0) (ts 1)).realize (decodeCoord c u) := by
    change funMap (L := anDivInvLang) _ _ = funMap (L := anDivInvLang) _ _
    congr 1; ext i; fin_cases i <;> rfl
  let v₀ : M := (ts 0).realize (decodeCoord c u)
  let v₁ : M := (ts 1).realize (decodeCoord c u)
  constructor
  · have huv₀ := inUnitCubeM_append.mpr ⟨hu, hsat₀.1⟩
    let Av : M := evalAn M (tb₀.nums 0) (tb₀.hnums 0) (Fin.append u w₀) *
      evalAn M (tb₀.dens 1) (tb₀.hdens 1) (Fin.append u w₀)
    let Bv : M := evalAn M (tb₀.nums 1) (tb₀.hnums 1) (Fin.append u w₀) *
      evalAn M (tb₀.dens 0) (tb₀.hdens 0) (Fin.append u w₀)
    have hA₀ := (tb₀.hnums 0).mul (tb₀.hdens 1)
    have hB₀ := (tb₀.hnums 1).mul (tb₀.hdens 0)
    have h1pos : 0 < evalAn M (fun _ ↦ (1 : ℝ)) analyticOnNhd_const (Fin.append u w₀) := by
      rw [evalAn_const 1 analyticOnNhd_const M huv₀, map_one]; exact zero_lt_one
    have hAv : ∀ {h : AnalyticOnNhd ℝ (fun p ↦ tb₀.nums 0 p * tb₀.dens 1 p)
        (Real.unitCube (K + tb₀.m))},
        evalAn M (fun p ↦ tb₀.nums 0 p * tb₀.dens 1 p) h (Fin.append u w₀) = Av :=
      fun {_} ↦ evalAn_mul (tb₀.hnums 0) (tb₀.hdens 1) M huv₀
    have hBv : ∀ {h : AnalyticOnNhd ℝ (fun p ↦ tb₀.nums 1 p * tb₀.dens 0 p)
        (Real.unitCube (K + tb₀.m))},
        evalAn M (fun p ↦ tb₀.nums 1 p * tb₀.dens 0 p) h (Fin.append u w₀) = Bv :=
      fun {_} ↦ evalAn_mul (tb₀.hnums 1) (tb₀.hdens 0) M huv₀
    have hBA : ∀ {h : AnalyticOnNhd ℝ (fun p ↦
        tb₀.nums 1 p * tb₀.dens 0 p * (tb₀.nums 1 p * tb₀.dens 0 p) -
        tb₀.nums 0 p * tb₀.dens 1 p * (tb₀.nums 0 p * tb₀.dens 1 p))
        (Real.unitCube (K + tb₀.m))},
        evalAn M (fun p ↦ tb₀.nums 1 p * tb₀.dens 0 p * (tb₀.nums 1 p * tb₀.dens 0 p) -
        tb₀.nums 0 p * tb₀.dens 1 p * (tb₀.nums 0 p * tb₀.dens 1 p)) h (Fin.append u w₀) =
        Bv * Bv - Av * Av := fun {_} ↦ by
      rw [evalAn_sub (hB₀.mul hB₀) (hA₀.mul hA₀) M huv₀, evalAn_mul hB₀ hB₀ M huv₀,
        evalAn_mul hA₀ hA₀ M huv₀, hBv, hAv]
    have hAB : ∀ {h : AnalyticOnNhd ℝ (fun p ↦
        tb₀.nums 0 p * tb₀.dens 1 p * (tb₀.nums 0 p * tb₀.dens 1 p) -
        tb₀.nums 1 p * tb₀.dens 0 p * (tb₀.nums 1 p * tb₀.dens 0 p))
        (Real.unitCube (K + tb₀.m))},
        evalAn M (fun p ↦ tb₀.nums 0 p * tb₀.dens 1 p * (tb₀.nums 0 p * tb₀.dens 1 p) -
        tb₀.nums 1 p * tb₀.dens 0 p * (tb₀.nums 1 p * tb₀.dens 0 p)) h (Fin.append u w₀) =
        Av * Av - Bv * Bv := fun {_} ↦ by
      rw [evalAn_sub (hA₀.mul hA₀) (hB₀.mul hB₀) M huv₀, evalAn_mul hA₀ hA₀ M huv₀,
        evalAn_mul hB₀ hB₀ M huv₀, hAv, hBv]
    have hB0_case : Bv = 0 →
        ∃ b ∈ TBs.flatMap restrictedDivBranches, ∃ w : Fin b.m → M, b.Satisfies M u w :=
      fun hB0 ↦ ⟨divB0 tb₀, List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [restrictedDivBranches]⟩, w₀,
        (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
          ⟨hsat₀, Fin.forall_fin_one.mpr (by rw [evalAn_vecCons_zero _ M huv₀, hBv]; exact hB0),
            fun i ↦ Fin.elim0 i, h1pos⟩⟩
    rcases lt_trichotomy (Bv * Bv) (Av * Av) with hgt | heq | hlt
    · refine ⟨divB1 tb₀, List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [restrictedDivBranches]⟩, w₀, ?_⟩
      dsimp only [divB1]
      exact (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
        ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_one.mpr (by
          rw [evalAn_vecCons_zero _ M huv₀, hAB]; exact sub_pos.mpr hgt), h1pos⟩
    · rcases lt_trichotomy Bv 0 with hBn | hB0 | hBp
      · refine ⟨divB4 tb₀,
          List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [restrictedDivBranches]⟩, w₀, ?_⟩
        dsimp only [divB4]
        exact (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
          ⟨hsat₀, Fin.forall_fin_one.mpr (by
            rw [evalAn_vecCons_zero _ M huv₀, hBA]; exact sub_eq_zero.mpr heq),
            Fin.forall_fin_one.mpr (by
              rw [evalAn_vecCons_zero _ M huv₀, evalAn_neg hB₀ M huv₀, hBv]; linarith),
            by rw [evalAn_neg hB₀ M huv₀, hBv]; linarith⟩
      · exact hB0_case hB0
      · refine ⟨divB2 tb₀,
          List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [restrictedDivBranches]⟩, w₀, ?_⟩
        dsimp only [divB2]
        exact (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
          ⟨hsat₀, Fin.forall_fin_one.mpr (by
            rw [evalAn_vecCons_zero _ M huv₀, hBA]; exact sub_eq_zero.mpr heq),
            Fin.forall_fin_one.mpr (by rw [evalAn_vecCons_zero _ M huv₀, hBv]; exact hBp),
            by rw [hBv]; exact hBp⟩
    · rcases lt_trichotomy Bv 0 with hBn | hB0 | hBp
      · refine ⟨divB5 tb₀,
          List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [restrictedDivBranches]⟩, w₀, ?_⟩
        dsimp only [divB5]
        exact (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
          ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_two.mpr
            ⟨by rw [evalAn_vecCons_zero _ M huv₀, evalAn_neg hB₀ M huv₀, hBv]; linarith,
             by rw [evalAn_vecCons_one _ M huv₀, hBA]; exact sub_pos.mpr hlt⟩,
            by rw [evalAn_neg hB₀ M huv₀, hBv]; linarith⟩
      · exact hB0_case hB0
      · refine ⟨divB3 tb₀,
          List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [restrictedDivBranches]⟩, w₀, ?_⟩
        dsimp only [divB3]
        exact (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
          ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_two.mpr
            ⟨by rw [evalAn_vecCons_zero _ M huv₀, hBv]; exact hBp,
             by rw [evalAn_vecCons_one _ M huv₀, hBA]; exact sub_pos.mpr hlt⟩,
            by rw [hBv]; exact hBp⟩
  · intro b hb w hsat
    rcases List.mem_flatMap.mp hb with ⟨tb, htb, hmem⟩
    have hAt : AnalyticOnNhd ℝ (fun p ↦ tb.nums 0 p * tb.dens 1 p) (Real.unitCube (K + tb.m)) :=
      (tb.hnums 0).mul (tb.hdens 1)
    have hBt : AnalyticOnNhd ℝ (fun p ↦ tb.nums 1 p * tb.dens 0 p) (Real.unitCube (K + tb.m)) :=
      (tb.hnums 1).mul (tb.hdens 0)
    have hrel_AB : ∀ (w' : Fin tb.m → M) (hsat_tb : tb.Satisfies M u w'),
        let d := evalAn M (tb.dens 0) (tb.hdens 0) (Fin.append u w') *
          evalAn M (tb.dens 1) (tb.hdens 1) (Fin.append u w')
        0 < d ∧
        (∀ {hA}, evalAn M (fun p ↦ tb.nums 0 p * tb.dens 1 p) hA (Fin.append u w') = v₀ * d) ∧
        (∀ {hB}, evalAn M (fun p ↦ tb.nums 1 p * tb.dens 0 p) hB (Fin.append u w') = v₁ * d) :=
      fun w' hsat_tb ↦ by
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        refine ⟨mul_pos (hsat_tb.2.2.2 0) (hsat_tb.2.2.2 1), fun {_} ↦ ?_, fun {_} ↦ ?_⟩
        · rw [evalAn_mul (tb.hnums 0) (tb.hdens 1) M huv, hfun tb htb w' hsat_tb 0]; ring
        · rw [evalAn_mul (tb.hnums 1) (tb.hdens 0) M huv, hfun tb htb w' hsat_tb 1]; ring
    have hzero : ∀ (w' : Fin tb.m → M) (hsat_tb : tb.Satisfies M u w'),
        v₁ = 0 ∨ v₁ ^ 2 < v₀ ^ 2 →
        evalAn M (fun _ ↦ (0 : ℝ)) analyticOnNhd_const (Fin.append u w') =
          (anDiv (ts 0) (ts 1)).realize (decodeCoord c u) *
            evalAn M (fun _ ↦ (1 : ℝ)) analyticOnNhd_const (Fin.append u w') :=
      fun w' hsat_tb hnot ↦ by
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        rw [anDivInv_realize_anDiv_of_not (ts 0) (ts 1) M _ hnot, zero_mul,
          evalAn_const 0 analyticOnNhd_const M huv, map_zero]
    have hval : ∀ (w' : Fin tb.m → M) (hsat_tb : tb.Satisfies M u w'),
        v₀ ^ 2 ≤ v₁ ^ 2 → v₁ ≠ 0 →
        evalAn M (fun p ↦ tb.nums 0 p * tb.dens 1 p) hAt (Fin.append u w') =
          (anDiv (ts 0) (ts 1)).realize (decodeCoord c u) *
            evalAn M (fun p ↦ tb.nums 1 p * tb.dens 0 p) hBt (Fin.append u w') :=
      fun w' hsat_tb hsq hne ↦ by
        obtain ⟨_, hAeq, hBeq⟩ := hrel_AB w' hsat_tb
        rw [anDivInv_realize_anDiv_of_le_of_ne_zero M (ts 0) (ts 1) _ hsq hne, hAeq, hBeq]
        change v₀ * _ = v₀ / v₁ * (v₁ * _)
        rw [← mul_assoc (v₀ / v₁), div_mul_cancel₀ v₀ hne]
    have hval_neg : ∀ (w' : Fin tb.m → M) (hsat_tb : tb.Satisfies M u w'),
        v₀ ^ 2 ≤ v₁ ^ 2 → v₁ ≠ 0 →
        evalAn M (fun p ↦ -(tb.nums 0 p * tb.dens 1 p)) hAt.neg (Fin.append u w') =
          (anDiv (ts 0) (ts 1)).realize (decodeCoord c u) *
            evalAn M (fun p ↦ -(tb.nums 1 p * tb.dens 0 p)) hBt.neg (Fin.append u w') :=
      fun w' hsat_tb hsq hne ↦ by
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        rw [evalAn_neg hAt M huv, evalAn_neg hBt M huv, mul_neg, hval w' hsat_tb hsq hne]
    have hsq_le : ∀ {w' : Fin tb.m → M} (hsat_tb : tb.Satisfies M u w') {h},
        0 ≤ evalAn M (fun p ↦ tb.nums 1 p * tb.dens 0 p * (tb.nums 1 p * tb.dens 0 p) -
          tb.nums 0 p * tb.dens 1 p * (tb.nums 0 p * tb.dens 1 p)) h (Fin.append u w') →
          v₀ ^ 2 ≤ v₁ ^ 2 :=
      fun {w'} hsat_tb {_} hle ↦ by
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        obtain ⟨hd, hA, hB⟩ := hrel_AB w' hsat_tb
        rw [evalAn_sub (hBt.mul hBt) (hAt.mul hAt) M huv, evalAn_mul hBt hBt M huv,
          evalAn_mul hAt hAt M huv, hA, hB] at hle
        have hsub : 0 ≤ (v₁ ^ 2 - v₀ ^ 2) *
            (evalAn M (tb.dens 0) (tb.hdens 0) (Fin.append u w') *
              evalAn M (tb.dens 1) (tb.hdens 1) (Fin.append u w')) ^ 2 := by nlinarith
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hsub (sq_pos_of_pos hd))
    have hsq_lt : ∀ {w' : Fin tb.m → M} (hsat_tb : tb.Satisfies M u w') {h},
        0 < evalAn M (fun p ↦ tb.nums 0 p * tb.dens 1 p * (tb.nums 0 p * tb.dens 1 p) -
          tb.nums 1 p * tb.dens 0 p * (tb.nums 1 p * tb.dens 0 p)) h (Fin.append u w') →
          v₁ ^ 2 < v₀ ^ 2 :=
      fun {w'} hsat_tb {_} hlt ↦ by
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        obtain ⟨hd, hA, hB⟩ := hrel_AB w' hsat_tb
        rw [evalAn_sub (hAt.mul hAt) (hBt.mul hBt) M huv, evalAn_mul hAt hAt M huv,
          evalAn_mul hBt hBt M huv, hA, hB] at hlt
        have hsub : 0 < (v₀ ^ 2 - v₁ ^ 2) *
            (evalAn M (tb.dens 0) (tb.hdens 0) (Fin.append u w') *
              evalAn M (tb.dens 1) (tb.hdens 1) (Fin.append u w')) ^ 2 := by nlinarith
        exact sub_pos.mp (pos_of_mul_pos_left hsub (sq_pos_of_pos hd).le)
    simp only [restrictedDivBranches, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [hdiv_eq]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [divB0] at hsat
      obtain ⟨hsat_tb, heq, _, _⟩ :=
        (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
      obtain ⟨hd, _, hB⟩ := hrel_AB w hsat_tb
      have h0 := heq 0
      rw [evalAn_vecCons_zero _ M (inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩), hB] at h0
      exact hzero w hsat_tb (Or.inl ((mul_eq_zero.mp h0).resolve_right hd.ne'))
    · dsimp only [divB1] at hsat
      obtain ⟨hsat_tb, _, hpos, _⟩ :=
        (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
      have hp := hpos 0
      rw [evalAn_vecCons_zero _ M (inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩)] at hp
      exact hzero w hsat_tb (Or.inr (hsq_lt hsat_tb hp))
    · dsimp only [divB2] at hsat
      obtain ⟨hsat_tb, heq, hpos, _⟩ :=
        (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
      have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
      have hBpos := hpos 0; rw [evalAn_vecCons_zero _ M huv, (hrel_AB w hsat_tb).2.2] at hBpos
      have hd0 := heq 0; rw [evalAn_vecCons_zero _ M huv] at hd0
      exact hval w hsat_tb (hsq_le hsat_tb hd0.ge) (left_ne_zero_of_mul hBpos.ne')
    · dsimp only [divB3] at hsat
      obtain ⟨hsat_tb, _, hpos, _⟩ :=
        (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
      have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
      have hBpos := hpos 0; rw [evalAn_vecCons_zero _ M huv, (hrel_AB w hsat_tb).2.2] at hBpos
      have hd1 := hpos 1; rw [evalAn_vecCons_one _ M huv] at hd1
      exact hval w hsat_tb (hsq_le hsat_tb hd1.le) (left_ne_zero_of_mul hBpos.ne')
    · dsimp only [divB4] at hsat
      obtain ⟨hsat_tb, heq, hpos, _⟩ :=
        (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
      have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
      have hBn := hpos 0
      rw [evalAn_vecCons_zero _ M huv, evalAn_neg hBt M huv, (hrel_AB w hsat_tb).2.2] at hBn
      have hd0 := heq 0; rw [evalAn_vecCons_zero _ M huv] at hd0
      exact hval_neg w hsat_tb (hsq_le hsat_tb hd0.ge)
        (left_ne_zero_of_mul (neg_ne_zero.mp hBn.ne'))
    · dsimp only [divB5] at hsat
      obtain ⟨hsat_tb, _, hpos, _⟩ :=
        (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
      have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
      have hBn := hpos 0
      rw [evalAn_vecCons_zero _ M huv, evalAn_neg hBt M huv, (hrel_AB w hsat_tb).2.2] at hBn
      have hd1 := hpos 1; rw [evalAn_vecCons_one _ M huv] at hd1
      exact hval_neg w hsat_tb (hsq_le hsat_tb hd1.le)
        (left_ne_zero_of_mul (neg_ne_zero.mp hBn.ne'))

private def invB0 {K : ℕ} (tb : TupleBranch K 1) : ProjBranch K :=
  ProjBranch.ofTuple tb ![tb.nums 0] (fun i ↦ by fin_cases i; exact tb.hnums 0)
    Fin.elim0 (fun i ↦ Fin.elim0 i) (fun _ ↦ 0) analyticOnNhd_const
    (fun _ ↦ 1) analyticOnNhd_const

private def invBPos {K : ℕ} (tb : TupleBranch K 1) : ProjBranch K :=
  ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i) ![tb.nums 0]
    (fun i ↦ by fin_cases i; exact tb.hnums 0) (tb.dens 0) (tb.hdens 0)
    (tb.nums 0) (tb.hnums 0)

private def invBNeg {K : ℕ} (tb : TupleBranch K 1) : ProjBranch K :=
  ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i) ![fun p ↦ -(tb.nums 0 p)]
    (fun i ↦ by fin_cases i; exact (tb.hnums 0).neg)
    (fun p ↦ -(tb.dens 0 p)) (tb.hdens 0).neg (fun p ↦ -(tb.nums 0 p)) (tb.hnums 0).neg

/-- Projective-pair flattening: every `anDivInvLang`-term over `Fin K` is represented under any
coordinate mode `c : Fin K → Fin 3` by a finite list of projective analytic branches. -/
theorem exists_projRep {K : ℕ} (c : Fin K → Fin 3) :
    ∀ t : anDivInvLang.Term (Fin K), ∃ B : List (ProjBranch K), Represents c t B
  | .var i => by
    rcases eq_or_ne (c i) 0 with hci0 | hci0
    · refine ⟨_, represents_singletonBranch
        (fun p : Fin (K + 0) → ℝ ↦ p (Fin.castAdd 0 i)) (analyticOnNhd_proj_unitCube _)
        (fun _ ↦ 1) analyticOnNhd_const (fun M _ _ u hu _ ↦ ?_) (fun M _ _ u hu _ ↦ ?_)⟩
      · have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
          inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
        rw [evalAn_const 1 analyticOnNhd_const M h0, map_one]; exact zero_lt_one
      · have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
          inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
        rw [evalAn_proj _ M h0, evalAn_const 1 analyticOnNhd_const M h0, map_one, mul_one,
          Fin.append_left]
        simp [decodeCoord, hci0]
    · rcases eq_or_ne (c i) 1 with hci1 | hci1
      · refine ⟨_, represents_singletonBranch (fun _ ↦ (1 : ℝ)) analyticOnNhd_const
          (fun p : Fin (K + 0) → ℝ ↦ p (Fin.castAdd 0 i)) (analyticOnNhd_proj_unitCube _)
          (fun M _ _ u hu hmv ↦ ?_) (fun M _ _ u hu hmv ↦ ?_)⟩
        · have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
            inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
          rw [evalAn_proj _ M h0, Fin.append_left]; exact hmv i hci0
        · have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
          have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
            inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
          rw [evalAn_const 1 analyticOnNhd_const M h0, map_one, evalAn_proj _ M h0, Fin.append_left]
          simp only [Term.realize_var, decodeCoord_apply, hci1, Fin.reduceEq, ↓reduceIte]
          exact (inv_mul_cancel₀ (hmv i hci0).ne').symm
      · refine ⟨_, represents_singletonBranch (fun _ ↦ (-1 : ℝ)) analyticOnNhd_const
          (fun p : Fin (K + 0) → ℝ ↦ p (Fin.castAdd 0 i)) (analyticOnNhd_proj_unitCube _)
          (fun M _ _ u hu hmv ↦ ?_) (fun M _ _ u hu hmv ↦ ?_)⟩
        · have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
            inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
          rw [evalAn_proj _ M h0, Fin.append_left]; exact hmv i hci0
        · have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
          have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
            inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
          rw [evalAn_const (-1) analyticOnNhd_const M h0, map_neg, map_one, evalAn_proj _ M h0,
            Fin.append_left]
          simp only [Term.realize_var, decodeCoord_apply, hci0, hci1, ↓reduceIte, neg_mul]
          exact congrArg Neg.neg (inv_mul_cancel₀ (hmv i hci0).ne').symm
  | .func (l := k) s ts => by
    have ih : ∀ j, ∃ B, Represents c (ts j) B := fun j ↦ exists_projRep c (ts j)
    cases s with
    | constSym r =>
      refine ⟨_, represents_singletonBranch (fun _ ↦ r) analyticOnNhd_const
        (fun _ ↦ 1) analyticOnNhd_const (fun M _ _ u hu _ ↦ ?_) (fun M _ _ u hu _ ↦ ?_)⟩
      · have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
          inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
        rw [evalAn_const 1 analyticOnNhd_const M h0, map_one]; exact zero_lt_one
      · have h0 : InUnitCubeM M (Fin.append u Fin.elim0) :=
          inUnitCubeM_append.mpr ⟨hu, fun j ↦ Fin.elim0 j⟩
        rw [evalAn_const r analyticOnNhd_const M h0, evalAn_const 1 analyticOnNhd_const M h0,
          map_one, mul_one]
        have hts : ts = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        rw [hts]
        exact (anDivInv_realize_anConst M r _).symm
    | addSym =>
      obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c ts ih
      let mkB : TupleBranch K 2 → ProjBranch K := fun tb ↦
        ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i) Fin.elim0 (fun i ↦ Fin.elim0 i)
          (fun p ↦ tb.nums 0 p * tb.dens 1 p + tb.nums 1 p * tb.dens 0 p)
          (((tb.hnums 0).mul (tb.hdens 1)).add ((tb.hnums 1).mul (tb.hdens 0)))
          (fun p ↦ tb.dens 0 p * tb.dens 1 p) ((tb.hdens 0).mul (tb.hdens 1))
      refine ⟨TBs.map mkB, fun M _ _ u hu hmv ↦ ?_⟩
      have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
      obtain ⟨⟨tb₀, htb₀, w₀, hsat₀⟩, hfun⟩ := hTBs M u hu hmv
      constructor
      · refine ⟨mkB tb₀, List.mem_map.mpr ⟨tb₀, htb₀, rfl⟩, w₀,
          (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
            ⟨hsat₀, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩⟩
        rw [evalAn_mul (tb₀.hdens 0) (tb₀.hdens 1) M (inUnitCubeM_append.mpr ⟨hu, hsat₀.1⟩)]
        exact mul_pos (hsat₀.2.2.2 0) (hsat₀.2.2.2 1)
      · intro b hb w hsat
        rcases List.mem_map.mp hb with ⟨tb, htb, rfl⟩
        obtain ⟨hsat_tb, _, _, _⟩ :=
          (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        have h0 := hfun tb htb w hsat_tb 0
        have h1 := hfun tb htb w hsat_tb 1
        have hadd : (Term.func (RealExpansionFunc.addSym : anDivInvLang.Functions 2) ts).realize
            (decodeCoord c u) =
            (ts 0).realize (decodeCoord c u) + (ts 1).realize (decodeCoord c u) := by
          change funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2)
            (fun i ↦ (ts i).realize (decodeCoord c u)) = _
          rw [← anDivInv_funMap_add M]
          congr 1; ext i; fin_cases i <;> rfl
        change evalAn M (fun p ↦ tb.nums 0 p * tb.dens 1 p + tb.nums 1 p * tb.dens 0 p)
            (((tb.hnums 0).mul (tb.hdens 1)).add ((tb.hnums 1).mul (tb.hdens 0)))
            (Fin.append u (w : Fin tb.m → M)) =
          _ * evalAn M (fun p ↦ tb.dens 0 p * tb.dens 1 p) ((tb.hdens 0).mul (tb.hdens 1))
            (Fin.append u (w : Fin tb.m → M))
        rw [evalAn_add ((tb.hnums 0).mul (tb.hdens 1)) ((tb.hnums 1).mul (tb.hdens 0)) M huv,
          evalAn_mul (tb.hnums 0) (tb.hdens 1) M huv, evalAn_mul (tb.hnums 1) (tb.hdens 0) M huv,
          evalAn_mul (tb.hdens 0) (tb.hdens 1) M huv, h0, h1, hadd]
        ring
    | mulSym =>
      obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c ts ih
      let mkB : TupleBranch K 2 → ProjBranch K := fun tb ↦
        ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i) Fin.elim0 (fun i ↦ Fin.elim0 i)
          (fun p ↦ tb.nums 0 p * tb.nums 1 p) ((tb.hnums 0).mul (tb.hnums 1))
          (fun p ↦ tb.dens 0 p * tb.dens 1 p) ((tb.hdens 0).mul (tb.hdens 1))
      refine ⟨TBs.map mkB, fun M _ _ u hu hmv ↦ ?_⟩
      have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
      obtain ⟨⟨tb₀, htb₀, w₀, hsat₀⟩, hfun⟩ := hTBs M u hu hmv
      constructor
      · refine ⟨mkB tb₀, List.mem_map.mpr ⟨tb₀, htb₀, rfl⟩, w₀,
          (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
            ⟨hsat₀, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩⟩
        rw [evalAn_mul (tb₀.hdens 0) (tb₀.hdens 1) M (inUnitCubeM_append.mpr ⟨hu, hsat₀.1⟩)]
        exact mul_pos (hsat₀.2.2.2 0) (hsat₀.2.2.2 1)
      · intro b hb w hsat
        rcases List.mem_map.mp hb with ⟨tb, htb, rfl⟩
        obtain ⟨hsat_tb, _, _, _⟩ :=
          (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
        have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
        have h0 := hfun tb htb w hsat_tb 0
        have h1 := hfun tb htb w hsat_tb 1
        have hmul : (Term.func (RealExpansionFunc.mulSym : anDivInvLang.Functions 2) ts).realize
            (decodeCoord c u) =
            (ts 0).realize (decodeCoord c u) * (ts 1).realize (decodeCoord c u) := by
          change funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
            (fun i ↦ (ts i).realize (decodeCoord c u)) = _
          rw [← anDivInv_funMap_mul M]
          congr 1; ext i; fin_cases i <;> rfl
        change evalAn M (fun p ↦ tb.nums 0 p * tb.nums 1 p) ((tb.hnums 0).mul (tb.hnums 1))
            (Fin.append u (w : Fin tb.m → M)) =
          _ * evalAn M (fun p ↦ tb.dens 0 p * tb.dens 1 p) ((tb.hdens 0).mul (tb.hdens 1))
            (Fin.append u (w : Fin tb.m → M))
        rw [evalAn_mul (tb.hnums 0) (tb.hnums 1) M huv,
          evalAn_mul (tb.hdens 0) (tb.hdens 1) M huv, h0, h1, hmul]
        ring
    | familySym f hf =>
      rcases hf with ⟨g, hg, rfl⟩ | hdiv
      · obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c ts ih
        let outHi : TupleBranch K k → Fin k → ProjBranch K := fun tb j ↦
          ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i)
            ![fun p ↦ tb.nums j p - tb.dens j p]
            (fun i ↦ by fin_cases i; exact (tb.hnums j).sub (tb.hdens j))
            (fun _ ↦ 0) analyticOnNhd_const (fun _ ↦ 1) analyticOnNhd_const
        let outLo : TupleBranch K k → Fin k → ProjBranch K := fun tb j ↦
          ProjBranch.ofTuple tb Fin.elim0 (fun i ↦ Fin.elim0 i)
            ![fun p ↦ -(tb.nums j p) - tb.dens j p]
            (fun i ↦ by fin_cases i; exact (tb.hnums j).neg.sub (tb.hdens j))
            (fun _ ↦ 0) analyticOnNhd_const (fun _ ↦ 1) analyticOnNhd_const
        let mkAll : TupleBranch K k → List (ProjBranch K) := fun tb ↦
          ProjBranch.insideAnalytic tb g hg ::
            ((List.finRange k).map (outHi tb) ++ (List.finRange k).map (outLo tb))
        refine ⟨TBs.flatMap mkAll, fun M _ _ u hu hmv ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        obtain ⟨⟨tb₀, htb₀, w₀, hsat₀⟩, hfun⟩ := hTBs M u hu hmv
        let vals : Fin k → M := fun j ↦ (ts j).realize (decodeCoord c u)
        constructor
        · by_cases hin : InUnitCubeM M vals
          · refine ⟨ProjBranch.insideAnalytic tb₀ g hg,
              List.mem_flatMap.mpr ⟨tb₀, htb₀, List.mem_cons_self⟩, Fin.append w₀ vals,
              (ProjBranch.insideAnalytic_satisfies tb₀ g hg M hu w₀ vals).mpr
                ⟨hsat₀, hin, fun j ↦ ?_⟩⟩
            exact (mul_comm _ _).trans (hfun tb₀ htb₀ w₀ hsat₀ j).symm
          · have hin' : ∃ j, vals j < -1 ∨ 1 < vals j := by
              by_contra h
              push Not at h
              exact hin fun j ↦ ⟨(h j).1, (h j).2⟩
            have huv := inUnitCubeM_append.mpr ⟨hu, hsat₀.1⟩
            have h1p : 0 < evalAn M (fun _ ↦ (1 : ℝ)) analyticOnNhd_const (Fin.append u w₀) := by
              rw [evalAn_const 1 analyticOnNhd_const M huv, map_one]; exact zero_lt_one
            rcases hin' with ⟨j, hlo | hhi⟩
            · exact ⟨outLo tb₀ j,
                List.mem_flatMap.mpr ⟨tb₀, htb₀, List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))⟩,
                w₀, (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
                  ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_one.mpr (by
                    rw [evalAn_vecCons_zero _ M huv,
                      evalAn_sub (f := fun p ↦ -(tb₀.nums j p)) (tb₀.hnums j).neg (tb₀.hdens j) M
                        huv,
                      evalAn_neg (tb₀.hnums j) M huv, hfun tb₀ htb₀ w₀ hsat₀ j]
                    nlinarith [hsat₀.2.2.2 j]), h1p⟩⟩
            · exact ⟨outHi tb₀ j,
                List.mem_flatMap.mpr ⟨tb₀, htb₀, List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))⟩,
                w₀, (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
                  ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_one.mpr (by
                    rw [evalAn_vecCons_zero _ M huv,
                      evalAn_sub (tb₀.hnums j) (tb₀.hdens j) M huv, hfun tb₀ htb₀ w₀ hsat₀ j]
                    nlinarith [hsat₀.2.2.2 j]), h1p⟩⟩
        · intro b hb w hsat
          rcases List.mem_flatMap.mp hb with ⟨tb, htb, hmem⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · let w₁ : Fin tb.m → M := fun i ↦ w (Fin.castAdd k i)
            let z : Fin k → M := fun j ↦ w (Fin.natAdd tb.m j)
            have hw_eq : Fin.append w₁ z = (w : Fin (tb.m + k) → M) := by
              ext i; refine Fin.addCases (fun _ ↦ by simp [w₁]) (fun _ ↦ by simp [z]) i
            obtain ⟨hsat_tb, hz_cube, hrel⟩ :=
              (ProjBranch.insideAnalytic_satisfies tb g hg M hu w₁ z).mp (by rwa [hw_eq])
            have hz_eq : z = vals := funext fun j ↦ by
              have h1 := hrel j
              rw [hfun tb htb w₁ hsat_tb j, mul_comm (vals j)] at h1
              exact mul_left_cancel₀ (hsat_tb.2.2.2 j).ne' h1
            have huv := inUnitCubeM_append.mpr ⟨hu, inUnitCubeM_append.mpr ⟨hsat_tb.1, hz_cube⟩⟩
            have hnum_eq : evalAn M (ProjBranch.insideAnalytic tb g hg).num
                (ProjBranch.insideAnalytic tb g hg).hnum (Fin.append u w) =
                (anAnalyticFun g hg ts).realize (decodeCoord c u) := by
              have h1 : evalAn M (ProjBranch.insideAnalytic tb g hg).num
                  (ProjBranch.insideAnalytic tb g hg).hnum (Fin.append u w) =
                  evalAn M g hg (fun j ↦ (Fin.append u (Fin.append w₁ z))
                    (Fin.natAdd K (Fin.natAdd tb.m j))) :=
                (congrArg _ (congrArg (Fin.append u) hw_eq.symm)).trans
                  (evalAn_comp_coord hg (fun j ↦ Fin.natAdd K (Fin.natAdd tb.m j)) M huv)
              rw [h1, realize_anAnalyticFun_model M g hg ts (decodeCoord c u)]
              congr 1; ext j; simp [hz_eq, vals]
            have hden_eq : evalAn M (ProjBranch.insideAnalytic tb g hg).den
                (ProjBranch.insideAnalytic tb g hg).hden (Fin.append u w) = 1 :=
              (congrArg _ (congrArg (Fin.append u) hw_eq.symm)).trans
                ((evalAn_const 1 analyticOnNhd_const M huv).trans (map_one _))
            rw [hnum_eq, hden_eq, mul_one]
            rfl
          · rcases List.mem_append.mp hrest with hhi | hlo
            · rcases List.mem_map.mp hhi with ⟨j, _, rfl⟩
              obtain ⟨hsat_tb, _, hpos, _⟩ :=
                (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
              have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
              have hj := hpos 0
              rw [evalAn_vecCons_zero _ M huv,
                evalAn_sub (tb.hnums j) (tb.hdens j) M huv, hfun tb htb w hsat_tb j] at hj
              have hgt1 : 1 < vals j := by nlinarith [hsat_tb.2.2.2 j]
              have hnot : ¬ InUnitCubeM M vals := fun h ↦ by linarith [(h j).2]
              change evalAn M (fun _ ↦ 0) analyticOnNhd_const (Fin.append u (w : Fin tb.m → M)) =
                (anAnalyticFun g hg ts).realize (decodeCoord c u) *
                  evalAn M (fun _ ↦ 1) analyticOnNhd_const (Fin.append u (w : Fin tb.m → M))
              rw [anDivInv_realize_anAnalyticFun_of_not_mem g hg ts M _ hnot, zero_mul]
              exact (evalAn_const 0 analyticOnNhd_const M huv).trans (map_zero _)
            · rcases List.mem_map.mp hlo with ⟨j, _, rfl⟩
              obtain ⟨hsat_tb, _, hpos, _⟩ :=
                (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
              have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
              have hj := hpos 0
              rw [evalAn_vecCons_zero _ M huv,
                evalAn_sub (f := fun p ↦ -(tb.nums j p)) (tb.hnums j).neg (tb.hdens j) M huv,
                evalAn_neg (tb.hnums j) M huv, hfun tb htb w hsat_tb j] at hj
              have hlt1 : vals j < -1 := by nlinarith [hsat_tb.2.2.2 j]
              have hnot : ¬ InUnitCubeM M vals := fun h ↦ by linarith [(h j).1]
              change evalAn M (fun _ ↦ 0) analyticOnNhd_const (Fin.append u (w : Fin tb.m → M)) =
                (anAnalyticFun g hg ts).realize (decodeCoord c u) *
                  evalAn M (fun _ ↦ 1) analyticOnNhd_const (Fin.append u (w : Fin tb.m → M))
              rw [anDivInv_realize_anAnalyticFun_of_not_mem g hg ts M _ hnot, zero_mul]
              exact (evalAn_const 0 analyticOnNhd_const M huv).trans (map_zero _)
      · match k, f, ts, ih, hdiv with
        | 0, _, _, _, hdiv => exact hdiv.elim
        | 1, _, ts, ih, hdiv =>
          rcases hdiv with rfl
          obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c ts ih
          let mkInv : TupleBranch K 1 → List (ProjBranch K) := fun tb ↦
            [invB0 tb, invBPos tb, invBNeg tb]
          refine ⟨TBs.flatMap mkInv, fun M _ _ u hu hmv ↦ ?_⟩
          have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
          obtain ⟨⟨tb₀, htb₀, w₀, hsat₀⟩, hfun⟩ := hTBs M u hu hmv
          have hinv_eq : (Term.func (RealExpansionFunc.familySym Real.invUnaryFun
              (Or.inr Real.invUnaryFun_mem_divInvFamily) : anDivInvLang.Functions 1) ts).realize
              (decodeCoord c u) = ((ts 0).realize (decodeCoord c u))⁻¹ := by
            have h := anDivInv_realize_anInv M (ts 0) (decodeCoord c u)
            rw [← h]; change funMap (L := anDivInvLang) _ _ = funMap (L := anDivInvLang) _ _
            congr 1; ext i; fin_cases i; rfl
          constructor
          · have huv₀ := inUnitCubeM_append.mpr ⟨hu, hsat₀.1⟩
            rcases lt_trichotomy (evalAn M (tb₀.nums 0) (tb₀.hnums 0) (Fin.append u w₀)) 0 with
              hlt | h0 | hgt
            · exact ⟨invBNeg tb₀, List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [mkInv]⟩, w₀,
                (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
                  ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_one.mpr (by
                    rw [evalAn_vecCons_zero _ M huv₀, evalAn_neg (tb₀.hnums 0) M huv₀]; linarith),
                    by rw [evalAn_neg (tb₀.hnums 0) M huv₀]; linarith⟩⟩
            · exact ⟨invB0 tb₀, List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [mkInv]⟩, w₀,
                (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
                  ⟨hsat₀, Fin.forall_fin_one.mpr (by
                    rw [evalAn_vecCons_zero _ M huv₀]; exact h0),
                    fun i ↦ Fin.elim0 i,
                    by rw [evalAn_const 1 analyticOnNhd_const M huv₀, map_one]; exact zero_lt_one⟩⟩
            · exact ⟨invBPos tb₀, List.mem_flatMap.mpr ⟨tb₀, htb₀, by simp [mkInv]⟩, w₀,
                (ProjBranch.ofTuple_satisfies tb₀ _ _ _ _ _ _ _ _ M hu w₀).mpr
                  ⟨hsat₀, fun i ↦ Fin.elim0 i, Fin.forall_fin_one.mpr (by
                    rw [evalAn_vecCons_zero _ M huv₀]; exact hgt), hgt⟩⟩
          · intro b hb w hsat
            rcases List.mem_flatMap.mp hb with ⟨tb, htb, hmem⟩
            simp only [mkInv, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl
            · obtain ⟨hsat_tb, heq, _, _⟩ :=
                (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
              have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
              have hv0 : (ts 0).realize (decodeCoord c u) = 0 := by
                have h := hfun tb htb w hsat_tb 0
                have h0 := heq 0
                rw [evalAn_vecCons_zero _ M huv] at h0
                rw [h0] at h
                exact (mul_eq_zero.mp h.symm).resolve_right (hsat_tb.2.2.2 0).ne'
              change evalAn M (fun _ ↦ 0) analyticOnNhd_const (Fin.append u (w : Fin tb.m → M)) =
                _ * evalAn M (fun _ ↦ 1) analyticOnNhd_const (Fin.append u (w : Fin tb.m → M))
              rw [hinv_eq, hv0, inv_zero, zero_mul]
              exact (evalAn_const 0 analyticOnNhd_const M huv).trans (map_zero _)
            · obtain ⟨hsat_tb, _, hpos, _⟩ :=
                (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
              have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
              have h := hfun tb htb w hsat_tb 0
              have hp := hpos 0
              rw [evalAn_vecCons_zero _ M huv] at hp
              have hne : (ts 0).realize (decodeCoord c u) ≠ 0 := fun hz ↦ by
                rw [hz, zero_mul] at h; exact hp.ne' h
              change evalAn M (tb.dens 0) (tb.hdens 0) (Fin.append u (w : Fin tb.m → M)) =
                _ * evalAn M (tb.nums 0) (tb.hnums 0) (Fin.append u (w : Fin tb.m → M))
              rw [hinv_eq, h, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
            · obtain ⟨hsat_tb, _, hpos, _⟩ :=
                (ProjBranch.ofTuple_satisfies tb _ _ _ _ _ _ _ _ M hu w).mp hsat
              have huv := inUnitCubeM_append.mpr ⟨hu, hsat_tb.1⟩
              have h := hfun tb htb w hsat_tb 0
              have hne : (ts 0).realize (decodeCoord c u) ≠ 0 := fun hz ↦ by
                have hp := hpos 0
                rw [evalAn_vecCons_zero _ M huv,
                  evalAn_neg (tb.hnums 0) M huv, h, hz, zero_mul, neg_zero] at hp
                exact lt_irrefl 0 hp
              change evalAn M (fun p ↦ -(tb.dens 0 p)) (tb.hdens 0).neg
                  (Fin.append u (w : Fin tb.m → M)) =
                _ * evalAn M (fun p ↦ -(tb.nums 0 p)) (tb.hnums 0).neg
                  (Fin.append u (w : Fin tb.m → M))
              rw [evalAn_neg (tb.hdens 0) M huv, evalAn_neg (tb.hnums 0) M huv, hinv_eq, h,
                mul_neg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        | 2, _, ts, ih, hdiv =>
          rcases hdiv with rfl
          obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c ts ih
          exact ⟨TBs.flatMap restrictedDivBranches,
            represents_restrictedDiv_of_tupleRep c ts hTBs⟩
        | _ + 3, _, _, _, hdiv => exact hdiv.elim

end ProjectiveFlattening

end FirstOrder.Language
