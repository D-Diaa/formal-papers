/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DifferentialTameness
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic

/-!
# Pfaffian Closure and Linear ODE Definability in O-Minimal Structures

Formalizes Pfaffian-closed o-minimal structures `Real.OMinimalStructure.IsPfaffianClosed`, Pfaffian
upper bounds and closures (`IsPfaffianUpperBound`, `IsPfaffianClosureOf`), proves closure under
antiderivatives, `Real.exp`, and first-order linear ODEs with definable `C¹` coefficients, and
deduces that no polynomially bounded o-minimal structure is Pfaffian closed.

## Main declarations

* `Real.OMinimalStructure.IsPfaffianClosed`, `IsPfaffianUpperBound`, `IsPfaffianClosureOf`,
  `IsPfaffianClosureOf.unique`, `isPfaffianClosureOf_self_of_isPfaffianClosed`: Pfaffian-closed
  structures and uniqueness of Pfaffian closures.
* `Real.OMinimalStructure.isDefinableFun_of_isPfaffianClosed_of_hasDerivAt`,
  `isDefinableFun_expUnaryFun_of_isPfaffianClosed`, `isExpansion_exp_of_isPfaffianClosed`,
  `not_isPolynomiallyBounded_of_isPfaffianClosed`, `not_isPfaffianClosed_of_isPolynomiallyBounded`,
  `isDefinableFun_of_isPfaffianClosed_linear_ode`: antiderivative, exponential, and linear ODE
  definability in Pfaffian-closed o-minimal structures.
-/

@[expose] public section

namespace Real.OMinimalStructure

/-- A geometric o-minimal structure `D` on `ℝ` is *Pfaffian closed* if every Rolle leaf of a
nowhere-vanishing `D`-definable `C¹` 1-form on a `D`-definable open set `U ⊆ Fin n → ℝ` is
definable in `D`. -/
def IsPfaffianClosed (D : Real.OMinimalStructure) : Prop :=
  ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) (L : Set (Fin n → ℝ)),
    IsOpen U → D.IsDefinable U → ContDiffOn ℝ 1 a U → D.IsDefinableMap U a →
      (∀ x ∈ U, a x ≠ 0) → Real.IsRolleLeaf U a L → D.IsDefinable L

lemma isPfaffianClosed_def (D : Real.OMinimalStructure) :
    D.IsPfaffianClosed =
      (∀ (n : ℕ) (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) (L : Set (Fin n → ℝ)),
        IsOpen U → D.IsDefinable U → ContDiffOn ℝ 1 a U → D.IsDefinableMap U a →
          (∀ x ∈ U, a x ≠ 0) → Real.IsRolleLeaf U a L → D.IsDefinable L) := rfl

@[grind =] lemma isPfaffianClosed_iff {D : Real.OMinimalStructure} :
    D.IsPfaffianClosed ↔
      ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) (L : Set (Fin n → ℝ)),
        IsOpen U → D.IsDefinable U → ContDiffOn ℝ 1 a U → D.IsDefinableMap U a →
          (∀ x ∈ U, a x ≠ 0) → Real.IsRolleLeaf U a L → D.IsDefinable L := Iff.rfl

/-- `D.IsPfaffianUpperBound D'` states that `D'` is a Pfaffian-closed o-minimal expansion of `D`.
-/
def IsPfaffianUpperBound (D D' : Real.OMinimalStructure) : Prop := D ≤ D' ∧ D'.IsPfaffianClosed

lemma isPfaffianUpperBound_def (D D' : Real.OMinimalStructure) :
    D.IsPfaffianUpperBound D' = (D ≤ D' ∧ D'.IsPfaffianClosed) := rfl

@[grind =] lemma isPfaffianUpperBound_iff {D D' : Real.OMinimalStructure} :
    D.IsPfaffianUpperBound D' ↔ D ≤ D' ∧ D'.IsPfaffianClosed := Iff.rfl

/-- `D.IsPfaffianClosureOf P` states that `P` is the least Pfaffian-closed o-minimal expansion of
`D`. -/
def IsPfaffianClosureOf (D P : Real.OMinimalStructure) : Prop :=
  D.IsPfaffianUpperBound P ∧ ∀ D' : Real.OMinimalStructure, D.IsPfaffianUpperBound D' → P ≤ D'

lemma isPfaffianClosureOf_def (D P : Real.OMinimalStructure) :
    D.IsPfaffianClosureOf P =
      (D.IsPfaffianUpperBound P ∧
        ∀ D' : Real.OMinimalStructure, D.IsPfaffianUpperBound D' → P ≤ D') := rfl

@[grind =] lemma isPfaffianClosureOf_iff {D P : Real.OMinimalStructure} :
    D.IsPfaffianClosureOf P ↔
      D.IsPfaffianUpperBound P ∧
        ∀ D' : Real.OMinimalStructure, D.IsPfaffianUpperBound D' → P ≤ D' := Iff.rfl

/-- Expanded characterization of `Real.OMinimalStructure.IsPfaffianClosureOf` unfolding
`IsPfaffianUpperBound`. -/
lemma isPfaffianClosureOf_iff_forall {D P : Real.OMinimalStructure} :
    D.IsPfaffianClosureOf P ↔
      D ≤ P ∧ P.IsPfaffianClosed ∧
        ∀ D' : Real.OMinimalStructure, D ≤ D' → D'.IsPfaffianClosed → P ≤ D' :=
  ⟨fun ⟨⟨hDP, hPf⟩, hmin⟩ ↦ ⟨hDP, hPf, fun D' hle hPf' ↦ hmin D' ⟨hle, hPf'⟩⟩,
    fun ⟨hDP, hPf, hmin⟩ ↦ ⟨⟨hDP, hPf⟩, fun D' ⟨hle, hPf'⟩ ↦ hmin D' hle hPf'⟩⟩

/-- Uniqueness of the Pfaffian closure of an o-minimal structure on `ℝ`. -/
theorem IsPfaffianClosureOf.unique {D P₁ P₂ : Real.OMinimalStructure}
    (h₁ : D.IsPfaffianClosureOf P₁) (h₂ : D.IsPfaffianClosureOf P₂) : P₁ = P₂ :=
  le_antisymm (h₁.2 P₂ h₂.1) (h₂.2 P₁ h₁.1)

@[simp] lemma isPfaffianUpperBound_self_iff {D : Real.OMinimalStructure} :
    D.IsPfaffianUpperBound D ↔ D.IsPfaffianClosed :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩

/-- Every Pfaffian-closed o-minimal structure on `ℝ` is its own Pfaffian closure. -/
theorem isPfaffianClosureOf_self_of_isPfaffianClosed {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) : D.IsPfaffianClosureOf D :=
  ⟨⟨le_rfl, hP⟩, fun _ h ↦ h.1⟩

@[simp] lemma isPfaffianClosureOf_self_iff {D : Real.OMinimalStructure} :
    D.IsPfaffianClosureOf D ↔ D.IsPfaffianClosed :=
  ⟨fun h ↦ h.1.2, isPfaffianClosureOf_self_of_isPfaffianClosed⟩

/-- In any Pfaffian-closed o-minimal structure `D`, every global antiderivative of a globally
`D`-definable `C¹` function `a : ℝ → ℝ` is globally definable in `D`. -/
theorem isDefinableFun_of_isPfaffianClosed_of_hasDerivAt {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) {a g : ℝ → ℝ} (ha_c1 : ContDiff ℝ 1 a)
    (ha_def : D.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ a (x 0)))
    (hg : ∀ t : ℝ, HasDerivAt g (a t) t) :
    D.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ g (x 0)) := by
  have ha_map_c1 : ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ ![a (x 0), -1]) Set.univ :=
    (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact ha_c1.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const).contDiffOn
  have ha_map_def : D.IsDefinableMap Set.univ (fun x : Fin 2 → ℝ ↦ ![a (x 0), -1]) := by
    refine isDefinableMap_iff.mpr ⟨IsDefinable.univ D 2, fun i ↦ ?_⟩
    fin_cases i
    · have hproj : D.IsDefinableMap Set.univ (fun x : Fin 2 → ℝ ↦ ![x 0]) :=
        isDefinableMap_iff.mpr ⟨IsDefinable.univ D 2, fun j ↦ by
          fin_cases j; exact IsDefinableFun.proj (IsDefinable.univ D 2) 0⟩
      exact (ha_def.comp_map hproj (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl
    · exact IsDefinableFun.const (IsDefinable.univ D 2) (-1)
  have hne : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), (![a (x 0), -1] : Fin 2 → ℝ) ≠ 0 :=
    fun x _ h ↦ by have h1 := congrFun h 1; norm_num at h1
  have hleaf := hP 2 Set.univ (fun x ↦ ![a (x 0), -1]) {z : Fin 2 → ℝ | z 1 = g (z 0)}
    isOpen_univ (IsDefinable.univ D 2) ha_map_c1 ha_map_def hne
    (Real.isRolleLeaf_antiderivative ha_c1 hg)
  rw [isDefinableFun_iff]
  refine hleaf.of_eq ?_
  ext z
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp [Fin.init, hlast]

/-- In any Pfaffian-closed o-minimal structure `D`, `Real.expUnaryFun` is globally definable. -/
theorem isDefinableFun_expUnaryFun_of_isPfaffianClosed {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) : D.IsDefinableFun Set.univ Real.expUnaryFun := by
  have ha_c1 : ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ ![x 1, -1]) Set.univ :=
    (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const).contDiffOn
  have ha_def : D.IsDefinableMap Set.univ (fun x : Fin 2 → ℝ ↦ ![x 1, -1]) :=
    isDefinableMap_iff.mpr ⟨IsDefinable.univ D 2, fun i ↦ by
      fin_cases i
      · exact IsDefinableFun.proj (IsDefinable.univ D 2) 1
      · exact IsDefinableFun.const (IsDefinable.univ D 2) (-1)⟩
  have hne : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), (![x 1, -1] : Fin 2 → ℝ) ≠ 0 :=
    fun x _ h ↦ by have h1 := congrFun h 1; norm_num at h1
  have hleaf := hP 2 Set.univ (fun x ↦ ![x 1, -1]) {z : Fin 2 → ℝ | z 1 = Real.exp (z 0)}
    isOpen_univ (IsDefinable.univ D 2) ha_c1 ha_def hne Real.isRolleLeaf_exp
  rw [isDefinableFun_iff]
  refine hleaf.of_eq ?_
  ext z
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp [Fin.init, hlast]

/-- Every Pfaffian-closed o-minimal structure on `ℝ` expands `Real.expFunctionFamily`. -/
theorem isExpansion_exp_of_isPfaffianClosed {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) : D.IsExpansion Real.expFunctionFamily := by
  intro n f hf
  match n with
  | 0 => exact hf.elim
  | 1 =>
    rcases Real.mem_expFunctionFamily_one_iff.mp hf with rfl
    exact isDefinableFun_expUnaryFun_of_isPfaffianClosed hP
  | _ + 2 => exact hf.elim

/-- No Pfaffian-closed o-minimal structure on `ℝ` is polynomially bounded. -/
theorem not_isPolynomiallyBounded_of_isPfaffianClosed {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) : ¬ D.IsPolynomiallyBounded :=
  fun hpoly ↦ not_isExpansion_exp_of_isPolynomiallyBounded hpoly
    (isExpansion_exp_of_isPfaffianClosed hP)

/-- No polynomially bounded o-minimal structure on `ℝ` is Pfaffian closed. -/
theorem not_isPfaffianClosed_of_isPolynomiallyBounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) : ¬ D.IsPfaffianClosed :=
  fun hP ↦ not_isPolynomiallyBounded_of_isPfaffianClosed hP hpoly

private lemma isDefinableFun_exp_comp_of_isPfaffianClosed {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun Set.univ f) :
    D.IsDefinableFun Set.univ (fun x ↦ Real.exp (f x)) := by
  have hf_map : D.IsDefinableMap Set.univ (fun x : Fin n → ℝ ↦ ![f x]) :=
    isDefinableMap_iff.mpr ⟨IsDefinable.univ D n, fun i ↦ by fin_cases i; exact hf⟩
  exact ((isDefinableFun_expUnaryFun_of_isPfaffianClosed hP).comp_map hf_map
    (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- In any Pfaffian-closed o-minimal structure `D` on `ℝ`, every global solution `g : ℝ → ℝ` of a
first-order linear ODE `g'(t) = a(t) * g(t) + b(t)` with globally `D`-definable `C¹` coefficients
`a, b` is globally definable in `D`. -/
theorem isDefinableFun_of_isPfaffianClosed_linear_ode {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) {a b g : ℝ → ℝ} (ha_c1 : ContDiff ℝ 1 a) (hb_c1 : ContDiff ℝ 1 b)
    (ha_def : D.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ a (x 0)))
    (hb_def : D.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ b (x 0)))
    (hg : ∀ t : ℝ, HasDerivAt g (a t * g t + b t) t) :
    D.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ g (x 0)) := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a s
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (a t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (ha_c1.continuous.intervalIntegrable 0 t)
      (ha_c1.continuous.stronglyMeasurableAtFilter _ _)
      ha_c1.continuous.continuousAt
  have hA_def : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ A (x 0)) :=
    isDefinableFun_of_isPfaffianClosed_of_hasDerivAt hP ha_c1 ha_def hA_deriv
  have hA_c1 : ContDiff ℝ 1 A :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hA_deriv t).differentiableAt, by
      have hd : deriv A = a := funext fun t ↦ (hA_deriv t).deriv
      rw [hd]; exact ha_c1.continuous⟩
  have hM_def : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (-A (x 0))) :=
    isDefinableFun_exp_comp_of_isPfaffianClosed hP hA_def.neg
  have hMinv_def : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (A (x 0))) :=
    isDefinableFun_exp_comp_of_isPfaffianClosed hP hA_def
  let H : ℝ → ℝ := fun t ↦ Real.exp (-A t) * g t
  have hMb_c1 : ContDiff ℝ 1 (fun t ↦ Real.exp (-A t) * b t) :=
    (Real.contDiff_exp.comp hA_c1.neg).mul hb_c1
  have hMb_def : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (-A (x 0)) * b (x 0)) :=
    hM_def.mul hb_def
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (Real.exp (-A t) * b t) t := fun t ↦ by
    have hM_d : HasDerivAt (fun s ↦ Real.exp (-A s)) (Real.exp (-A t) * (-a t)) t :=
      (hA_deriv t).neg.exp
    convert hM_d.mul (hg t) using 1
    ring
  have hH_def : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ H (x 0)) :=
    isDefinableFun_of_isPfaffianClosed_of_hasDerivAt hP hMb_c1 hMb_def hH_deriv
  refine (hMinv_def.mul hH_def).congr fun x _ ↦ ?_
  dsimp only [H]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end Real.OMinimalStructure
