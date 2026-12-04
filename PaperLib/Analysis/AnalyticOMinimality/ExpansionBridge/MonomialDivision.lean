/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Quasianalytic

import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Monomial Division at the Origin and Quasianalytic Witnesses (under standard Lean axioms)

Proves monomial division at the origin for `Real.unitCubeAnalyticFamily` (via Hadamard's integral
formula and analyticity of parameter-dependent interval integrals) and `Real.mvPolynomialFamily`,
together with (under standard Lean axioms) positive, base-case, and hypothesis-sharpness witnesses
separating
quasianalytic o-minimality from smooth flat oscillation and missing monomial division.

## Main declarations

* `Real.hasMonomialDivisionAtOrigin_unitCubeAnalyticFamily`: Hadamard-integral monomial division
  witness for `Real.unitCubeAnalyticFamily`.
* `Real.hasMonomialDivisionAtOrigin_mvPolynomial`: algebraic monomial division witness for
  `Real.mvPolynomialFamily`.
* `Real.not_hasMonomialDivisionAtOrigin_singleton_coord`: negative witness failing monomial
  division at the origin.
* `Real.not_isQuasianalyticClass_of_cauchyFlatExp_mem`: sharpness witness excluding Cauchy's flat
  smooth function from every quasianalytic class.
* `Real.isOMinimal_restrictedQuasianalytic_mvPolynomial`: proved under standard Lean axioms,
  o-minimality base case for the
  unit-cube restricted polynomial family.
* `Real.not_isOMinimal_restricted_flatOscillating`: sharpness under standard Lean axioms
  counterexample showing that
  dropping quasianalyticity destroys o-minimality even for a single smooth flat function restricted
  to `Real.unitCube 1`.
-/

@[expose] public section

namespace Real

private lemma hasDerivAt_update_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ Function.update x i s) =
      fun s : ℝ ↦ Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
    ext s j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add (Function.update x i 0)

private lemma partialDeriv_zero_fun {n : ℕ} (i : Fin n) :
    Real.partialDeriv i (0 : (Fin n → ℝ) → ℝ) = 0 := by
  ext x; simp [Real.partialDeriv_apply]

private lemma iteratedPartialDeriv_zero_fun {n : ℕ} (m : Fin n →₀ ℕ) :
    Real.iteratedPartialDeriv m (0 : (Fin n → ℝ) → ℝ) = 0 := by
  rw [Real.iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin n)),
      l.foldl (fun g j ↦ (Real.partialDeriv j)^[m j] g) (0 : (Fin n → ℝ) → ℝ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      have hiter : ∀ r : ℕ, (Real.partialDeriv a)^[r] (0 : (Fin n → ℝ) → ℝ) = 0 := by
        intro r
        induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply', ihr, partialDeriv_zero_fun]
      rw [hiter, ih]
  exact hfold (List.finRange n)

private lemma partialDeriv_comp_update_zero {n : ℕ} {i j : Fin n} (hji : j ≠ i)
    (f : (Fin n → ℝ) → ℝ) :
    Real.partialDeriv j (fun x ↦ f (Function.update x i 0)) =
      fun x ↦ Real.partialDeriv j f (Function.update x i 0) := by
  ext x
  simp only [Real.partialDeriv_apply, Function.update_of_ne hji]
  congr 1; ext t
  rw [Function.update_comm hji]

private lemma iteratedPartialDeriv_comp_update_zero {n : ℕ} (i : Fin n) {m : Fin n →₀ ℕ}
    (hm : m i = 0) (f : (Fin n → ℝ) → ℝ) :
    Real.iteratedPartialDeriv m (fun x ↦ f (Function.update x i 0)) =
      fun x ↦ Real.iteratedPartialDeriv m f (Function.update x i 0) := by
  rw [Real.iteratedPartialDeriv_def, Real.iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin n)) (g : (Fin n → ℝ) → ℝ),
      l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) (fun x ↦ g (Function.update x i 0)) =
        fun x ↦ (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g) (Function.update x i 0) := by
    intro l g
    induction l generalizing g with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      by_cases hai : a = i
      · subst hai; simp only [hm, Function.iterate_zero, id_eq]; exact ih g
      · have hiter : ∀ r : ℕ, (Real.partialDeriv a)^[r] (fun x ↦ g (Function.update x i 0)) =
            fun x ↦ ((Real.partialDeriv a)^[r] g) (Function.update x i 0) := by
          intro r
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [Function.iterate_succ_apply' (Real.partialDeriv a) r
              (fun x ↦ g (Function.update x i 0)), ihr, partialDeriv_comp_update_zero hai,
              ← Function.iterate_succ_apply' (Real.partialDeriv a) r g]
        rw [hiter, ih]
  exact hfold (List.finRange n) f

/-- Under standard Lean axioms, positive non-vacuity witness: `Real.unitCubeAnalyticFamily`
satisfies
`Real.HasMonomialDivisionAtOrigin`. -/
theorem hasMonomialDivisionAtOrigin_unitCubeAnalyticFamily :
    HasMonomialDivisionAtOrigin unitCubeAnalyticFamily := by
  rintro n i f ⟨U, hU, hsub, hf⟩ hvan
  obtain ⟨ε, hε, hBsub⟩ := exists_pos_openCube_subset hU hsub
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-(1 + ε)) (1 + ε)
  have hB_open : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hB_cube : Real.unitCube n ⊆ B := fun x hx j _ ↦ by
    have hxj := Real.mem_unitCube_iff.mp hx j
    exact ⟨by linarith, by linarith⟩
  have h0_B : (0 : Fin n → ℝ) ∈ B := hB_cube (Real.mem_unitCube_iff.mpr fun _ ↦ by norm_num)
  have hB_conn : IsPreconnected B :=
    (convex_pi fun _ _ ↦ convex_Ioo (-(1 + ε)) (1 + ε)).isPreconnected
  have hfB : AnalyticOnNhd ℝ f B := hf.mono hBsub
  -- Step 1: `h x = f (Function.update x i 0)` vanishes identically on `B`.
  let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) j
  have hP_apply : ∀ x : Fin n → ℝ, P x = Function.update x i 0 := fun x ↦ by
    ext j
    by_cases hji : j = i
    · subst hji; simp [P]
    · simp [P, hji]
  have hP_maps : ∀ x ∈ B, Function.update x i 0 ∈ B := fun x hx j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact ⟨by linarith, by linarith⟩
    · rw [Function.update_of_ne hji]; exact hx j (Set.mem_univ j)
  let h : (Fin n → ℝ) → ℝ := fun x ↦ f (Function.update x i 0)
  have hh_an : AnalyticOnNhd ℝ h B := fun x hx ↦ by
    have hfun : h = fun y ↦ f (P y) := funext fun y ↦ by simp [h, hP_apply]
    rw [hfun]
    exact (hfB _ (hP_apply x ▸ hP_maps x hx)).comp (P.analyticAt x)
  have hh_taylor : Real.formalTaylorAt 0 h = 0 := by
    rw [formalTaylorAt_eq_zero_iff]
    intro m
    by_cases hmi : m i = 0
    · rw [iteratedPartialDeriv_comp_update_zero i hmi f]
      dsimp only
      have h0eq : Function.update (0 : Fin n → ℝ) i 0 = 0 := by
        ext j; by_cases hji : j = i <;> simp [hji]
      rw [h0eq]
      have hcoeff := hvan m hmi
      rw [Real.coeff_formalTaylorAt, mul_eq_zero] at hcoeff
      exact hcoeff.resolve_left (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m j))))
    · have hle : Finsupp.single i 1 ≤ m := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp; omega
        · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
      have hm_eq : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
      rw [← hm_eq, ← iteratedPartialDeriv_partialDeriv_of_analyticOnNhd hB_open i
        (m - Finsupp.single i 1) hh_an h0_B]
      have hp0 : Real.partialDeriv i h = 0 := by
        ext x
        have hconst : (fun t : ℝ ↦ h (Function.update x i t)) = fun _ ↦ h x := by
          ext t; simp [h]
        simp [Real.partialDeriv_apply, hconst]
      rw [hp0, iteratedPartialDeriv_zero_fun]; rfl
  have hh_zero : ∀ x ∈ B, f (Function.update x i 0) = 0 :=
    eqOn_zero_of_formalTaylorAt_eq_zero hB_open Set.Subset.rfl hB_conn h0_B hh_an hh_taylor
  -- Step 2: Define the Hadamard integral quotient `g` and verify `f x = x i * g x` on `B`.
  let g : (Fin n → ℝ) → ℝ :=
    fun x ↦ ∫ t in (0 : ℝ)..1, Real.partialDeriv i f (Function.update x i (t * x i))
  have hf_eq_mul : ∀ x ∈ B, f x = x i * g x := by
    intro x hx
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.update x i (t * x i) ∈ B := fun t ht j _ ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        have hxi := hx j (Set.mem_univ j)
        exact ⟨by nlinarith [ht.1, ht.2, hxi.1, hxi.2], by nlinarith [ht.1, ht.2, hxi.1, hxi.2]⟩
      · rw [Function.update_of_ne hji]; exact hx j (Set.mem_univ j)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (Function.update x i (s * x i)))
          (x i * Real.partialDeriv i f (Function.update x i (t * x i))) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hupd : HasDerivAt (fun s : ℝ ↦ Function.update x i (s * x i))
          (x i • Pi.single i (1 : ℝ)) t := by
        have h1 := HasDerivAt.scomp t (hasDerivAt_update_self i x (t * x i))
          ((hasDerivAt_id' t).mul_const (x i))
        simpa [Function.comp_def, one_mul] using h1
      have hcomp := (hfB _ (hmem t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hupd
      rw [map_smul, smul_eq_mul,
        ← partialDeriv_eq_fderiv_single i (hfB _ (hmem t ht)).differentiableAt] at hcomp
      exact hcomp
    have hcont_pd : ContinuousOn
        (fun t : ℝ ↦ Real.partialDeriv i f (Function.update x i (t * x i))) (Set.Icc 0 1) := by
      refine (analyticOnNhd_partialDeriv hB_open i hfB).continuousOn.comp ?_ hmem
      exact (continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using (continuous_id.fun_mul continuous_const)
        · simpa [Function.update_of_ne hji] using continuous_const).continuousOn
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ x i * Real.partialDeriv i f (Function.update x i (t * x i)))
        MeasureTheory.volume 0 1 :=
      (hcont_pd.const_mul (x i)).intervalIntegrable_of_Icc zero_le_one
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hFTC
    simp only [one_mul, zero_mul, Function.update_eq_self, hh_zero x hx, sub_zero] at hFTC
    exact hFTC.symm
  -- Step 3: Prove `g` is analytic on `B` (splitting on `c i = 0` vs `c i ≠ 0`).
  have hg_an : AnalyticOnNhd ℝ g B := by
    intro c hc
    by_cases hci : c i = 0
    · let L : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun t ↦
        ContinuousLinearMap.pi fun j ↦
          if j = i then t • ContinuousLinearMap.proj (R := ℝ) i
          else ContinuousLinearMap.proj (R := ℝ) j
      have hL_apply : ∀ (t : ℝ) (z : Fin n → ℝ), c + L t (z - c) = Function.update z i (t * z i) :=
        fun t z ↦ by
          ext j
          by_cases hji : j = i
          · subst hji; simp [L, hci]
          · simp [L, hji]
      have hL_cont : Continuous L := by
        let e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
          ContinuousLinearMap.pi fun j ↦
            if j = i then ContinuousLinearMap.proj (R := ℝ) i else 0
        let L₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
          ContinuousLinearMap.pi fun j ↦
            if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) j
        have hL_eq : L = fun t : ℝ ↦ t • e + L₀ := by
          ext t z j
          by_cases hji : j = i <;> simp [L, e, L₀, hji]
        rw [hL_eq]
        fun_prop
      have hL_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖L t‖ ≤ 1 := fun t ht ↦
        (L t).opNorm_le_bound zero_le_one fun w ↦ by
          rw [one_mul]
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦ ?_
          by_cases hji : j = i
          · subst hji
            simp only [L, ContinuousLinearMap.pi_apply, ↓reduceIte,
              smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (norm_le_pi_norm w j)
          · simp only [L, ContinuousLinearMap.pi_apply, hji, ↓reduceIte,
              ContinuousLinearMap.proj_apply]
            exact norm_le_pi_norm w j
      have hg_int := (analyticOnNhd_partialDeriv hB_open i hfB c hc).intervalIntegral_comp
        (a := (0 : ℝ)) (b := 1) hL_cont.aestronglyMeasurable
        (.of_forall fun t ht ↦ hL_norm t <| Set.Ioc_subset_Icc_self <|
          by rwa [Set.uIoc_of_le zero_le_one] at ht)
      exact hg_int.congr (.of_forall fun z ↦ by simp only [g, hL_apply])
    · have hinv_an : AnalyticAt ℝ (fun z : Fin n → ℝ ↦ (z i)⁻¹ * f z) c :=
        (((ContinuousLinearMap.proj (R := ℝ) i).analyticAt c).inv hci).mul (hfB c hc)
      refine hinv_an.congr ?_
      have hopen_ne : IsOpen (B ∩ {z : Fin n → ℝ | z i ≠ 0}) :=
        hB_open.inter (isOpen_ne.preimage (continuous_apply i))
      filter_upwards [hopen_ne.mem_nhds ⟨hc, hci⟩] with z ⟨hzB, hzi⟩
      have hfz := hf_eq_mul z hzB
      rw [hfz, inv_mul_cancel_left₀ hzi]
  exact ⟨g, ⟨B, hB_open, hB_cube, hg_an⟩, fun x hx ↦ hf_eq_mul x (hB_cube hx)⟩

/-- Positive witness: `Real.mvPolynomialFamily` satisfies `Real.HasMonomialDivisionAtOrigin`. -/
theorem hasMonomialDivisionAtOrigin_mvPolynomial :
    HasMonomialDivisionAtOrigin Real.mvPolynomialFamily := by
  intro n i f hf hvan
  rcases mem_mvPolynomialFamily_iff.mp hf with ⟨P, rfl⟩
  obtain ⟨Q, hQ⟩ := Real.exists_mvPolynomial_eq_X_mul_of_coeff_eq_zero i P hvan
  exact ⟨fun x ↦ MvPolynomial.eval x Q, mem_mvPolynomialFamily_iff.mpr ⟨Q, rfl⟩, fun x _ ↦ hQ x⟩

/-- Negative witness: the singleton family `{x ↦ x 0}` in arity `1` fails
`Real.HasMonomialDivisionAtOrigin` because it does not contain the constant function `1`. -/
theorem not_hasMonomialDivisionAtOrigin_singleton_coord :
    ¬ HasMonomialDivisionAtOrigin (fun | 1 => {fun x ↦ x 0} | _ => ∅) := by
  intro hdiv
  have hvan : ∀ m : Fin 1 →₀ ℕ, m 0 = 0 →
      MvPowerSeries.coeff m (Real.formalTaylorAt 0 (fun x : Fin 1 → ℝ ↦ x 0)) = 0 := by
    intro m hm
    have hX : (fun x : Fin 1 → ℝ ↦ x 0) = fun x ↦ MvPolynomial.eval x (MvPolynomial.X 0) := by
      ext x; simp
    rw [hX, Real.formalTaylorAt_zero_mvPolynomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_X]
    have hne : Finsupp.single (0 : Fin 1) 1 ≠ m := fun heq ↦ by
      have h0 := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) heq
      simp [hm] at h0
    simp [hne]
  obtain ⟨g, hg_mem, hgx⟩ := hdiv 1 0 (Set.mem_singleton (fun x : Fin 1 → ℝ ↦ x 0)) hvan
  rcases Set.mem_singleton_iff.mp hg_mem with rfl
  have hhalf : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) ∈ Real.unitCube 1 := by
    rw [Real.mem_unitCube_iff]
    intro i; fin_cases i; norm_num
  have hbad := hgx ![(1 / 2 : ℝ)] hhalf
  norm_num at hbad

/-- Sharpness witness: no function family containing Cauchy's flat smooth function
`x ↦ Real.cauchyFlatExp (x 0)` is a quasianalytic class. -/
theorem not_isQuasianalyticClass_of_cauchyFlatExp_mem {C : Real.FunctionFamily}
    (hmem : (fun x : Fin 1 → ℝ ↦ Real.cauchyFlatExp (x 0)) ∈ C 1) :
    ¬ IsQuasianalyticClass C := by
  intro hQA
  have h0 : (0 : Fin 1 → ℝ) ∈ Real.unitCube 1 := by
    rw [Real.mem_unitCube_iff]; intro i; norm_num
  have h1 : (![(1 : ℝ)] : Fin 1 → ℝ) ∈ Real.unitCube 1 := by
    rw [Real.mem_unitCube_iff]; intro i; fin_cases i; norm_num
  have hzero := hQA.2.2.2.2.2.2 1 0 h0 _ hmem Real.formalTaylorAt_zero_cauchyFlatExp ![(1 : ℝ)] h1
  exact Real.cauchyFlatExp_one_ne_zero hzero

/-- Base case (under standard Lean axioms): the unit-cube restricted polynomial family
`Real.restrictedQuasianalyticFamily Real.mvPolynomialFamily` is first-order o-minimal on `ℝ`. -/
theorem isOMinimal_restrictedQuasianalytic_mvPolynomial :
    (FirstOrder.Language.realExpansion
      (Real.restrictedQuasianalyticFamily Real.mvPolynomialFamily)).IsOMinimal ℝ := by
  refine Real.isOMinimal_realExpansion_of_isQFDefinableIn
    (Real.semialgebraicOMinimalStructure.isDefinable_of_isQFDefinableIn fun {n} f hf ↦ ?_)
  rcases mem_restrictedQuasianalyticFamily_iff.mp hf with ⟨g, hg, rfl⟩
  rcases mem_mvPolynomialFamily_iff.mp hg with ⟨P, rfl⟩
  have hCube : Real.semialgebraicOMinimalStructure.IsDefinable (Real.unitCube n) := by
    rw [Real.unitCube_def]
    exact Real.OMinimalStructure.isDefinable_pi_Icc Real.semialgebraicOMinimalStructure _ _
  have huniv : Real.unitCube n ∪ Set.univ = Set.univ := Set.union_univ _
  rw [← huniv]
  exact (Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial
    Real.semialgebraicOMinimalStructure hCube P).glue
    (Real.OMinimalStructure.IsDefinableFun.const
      (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n) 0)
    (fun x hx ↦ Set.indicator_of_mem hx _)
    (fun x hx ↦ Set.indicator_of_notMem hx.2 _)

/-- Sharpness (under standard Lean axioms) counterexample: dropping quasianalyticity destroys
o-minimality even for a
single smooth flat function restricted to `Real.unitCube 1`. -/
theorem not_isOMinimal_restricted_flatOscillating :
    ¬ (FirstOrder.Language.realExpansion
      (Real.restrictedQuasianalyticFamily
        (fun | 1 => {fun x ↦ Real.flatOscillatingFun (x 0)} | _ => ∅))).IsOMinimal ℝ := by
  intro hOmin
  let C : Real.FunctionFamily | 1 => {fun x ↦ Real.flatOscillatingFun (x 0)} | _ => ∅
  let g : (Fin 1 → ℝ) → ℝ := (Real.unitCube 1).indicator (fun x ↦ Real.flatOscillatingFun (x 0))
  have hg : g ∈ restrictedQuasianalyticFamily C 1 :=
    indicator_unitCube_mem_restrictedQuasianalyticFamily (Set.mem_singleton _)
  have hS_qf : FirstOrder.Language.IsQFDefinableIn (restrictedQuasianalyticFamily C)
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ Real.flatOscillatingFun (x 0) = 0} := by
    refine (((FirstOrder.Language.IsQFDefinableIn.sublevel
      (FirstOrder.Language.IsTermFun.const (-1 : ℝ)) (FirstOrder.Language.IsTermFun.proj 0)).inter
      (FirstOrder.Language.IsQFDefinableIn.sublevel
        (FirstOrder.Language.IsTermFun.proj 0) (FirstOrder.Language.IsTermFun.const 1))).inter
      (FirstOrder.Language.IsQFDefinableIn.eqLocus
        (FirstOrder.Language.IsTermFun.of_mem hg) FirstOrder.Language.IsTermFun.zero)).of_eq ?_
    ext x
    simp only [Set.mem_inter_iff, FirstOrder.Language.mem_basicSublevelSet_iff, Set.mem_ofPred_eq,
      Set.mem_Icc]
    refine and_congr_right fun h12 ↦ ?_
    have hx : x ∈ Real.unitCube 1 := Real.mem_unitCube_iff.mpr fun i ↦ by fin_cases i; exact h12
    simp only [g, Set.indicator_of_mem hx]
  exact Real.not_isFiniteUnionOfPointsAndIntervals_flatOscillatingFun_zero_Icc
    (hOmin.isFiniteUnionOfPointsAndIntervals_of_definable₁
      (((FirstOrder.Language.realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr
        hS_qf).definable))

end Real
