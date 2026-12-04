module

public import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitution.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Algebra.GelfandRadius

/-!
# Substitution Operators, Complexification, and Natural Length Functions

Defines the real substitution operator `Dynamics.CompactSubstitution.substOp` on `C(A, ℝ)` and its
complexification `Dynamics.CompactSubstitution.substOpComplex` on `C(A, ℂ)` for any continuous
substitution on a compact alphabet `A`, proves exact iterate formulas, equality of iterate operator
norms and Gelfand spectral radii, lower bounds `1 ≤ gelfandRadius ϱ.substOp` and strict expansion
`1 < gelfandRadius ϱ.substOp` on nontrivial Hausdorff primitive alphabets, and basic properties of
natural length functions, proved under standard Lean axioms.

## Main declarations

* `Dynamics.ofRealContinuousMap`, `Dynamics.reContinuousMap`, `Dynamics.imContinuousMap`:
  isometric real embedding `C(A, ℝ) →L[ℝ] C(A, ℂ)` and real/imaginary coordinate projections.
* `Dynamics.CompactSubstitution.substOp`, `Dynamics.CompactSubstitution.substOpComplex`:
  bounded real and complexified substitution operators, iterate sum formulas, positivity,
  intertwining with `ofRealContinuousMap` / `reContinuousMap` / `imContinuousMap`, equality of
  iterate operator norms (`norm_substOpComplex_pow`), equality of Gelfand spectral radii
  (`gelfandRadius_substOpComplex`), lower bound `one_le_gelfandRadius_substOp`, and strict
  expansion `one_lt_gelfandRadius_substOp` / `IsPrimitive.one_lt_gelfandRadius_substOp`.
* `Dynamics.CompactSubstitution.IsNaturalLengthFunction`: predicate for a nonnegative nonzero
  continuous eigenfunction of `substOp` with nonzero eigenvalue, strict positivity of `lam`
  (`IsNaturalLengthFunction.pos_lam`), strict positivity everywhere under primitivity
  (`IsNaturalLengthFunction.pos_of_isPrimitive`), and equality `lam = gelfandRadius ϱ.substOp`
  (`IsNaturalLengthFunction.eq_gelfandRadius_of_isPrimitive`).
* `Dynamics.gelfandRadius_unitIdSubst_substOpComplex`,
  `Dynamics.one_lt_gelfandRadius_fibonacciSubst_substOp`: concrete spectral-radius witnesses.
-/

public section

open Filter Topology

namespace Dynamics

section RealComplexMaps

/-- The bounded real-linear embedding `C(A, ℝ) →L[ℝ] C(A, ℂ)` induced by `Complex.ofRealCLM`. -/
noncomputable def ofRealContinuousMap (A : Type*) [TopologicalSpace A] : C(A, ℝ) →L[ℝ] C(A, ℂ) :=
  Complex.ofRealCLM.compLeftContinuous ℝ A

theorem ofRealContinuousMap_def (A : Type*) [TopologicalSpace A] :
    ofRealContinuousMap A = Complex.ofRealCLM.compLeftContinuous ℝ A := by
  rfl

@[simp]
theorem ofRealContinuousMap_apply {A : Type*} [TopologicalSpace A] (f : C(A, ℝ)) (b : A) :
    ofRealContinuousMap A f b = (f b : ℂ) := by
  rfl

/-- Real-part continuous linear map `C(A, ℂ) →L[ℝ] C(A, ℝ)`. -/
noncomputable def reContinuousMap (A : Type*) [TopologicalSpace A] : C(A, ℂ) →L[ℝ] C(A, ℝ) :=
  Complex.reCLM.compLeftContinuous ℝ A

theorem reContinuousMap_def (A : Type*) [TopologicalSpace A] :
    reContinuousMap A = Complex.reCLM.compLeftContinuous ℝ A := by
  rfl

@[simp]
theorem reContinuousMap_apply {A : Type*} [TopologicalSpace A] (f : C(A, ℂ)) (b : A) :
    reContinuousMap A f b = (f b).re := by
  rfl

/-- Imaginary-part continuous linear map `C(A, ℂ) →L[ℝ] C(A, ℝ)`. -/
noncomputable def imContinuousMap (A : Type*) [TopologicalSpace A] : C(A, ℂ) →L[ℝ] C(A, ℝ) :=
  Complex.imCLM.compLeftContinuous ℝ A

theorem imContinuousMap_def (A : Type*) [TopologicalSpace A] :
    imContinuousMap A = Complex.imCLM.compLeftContinuous ℝ A := by
  rfl

@[simp]
theorem imContinuousMap_apply {A : Type*} [TopologicalSpace A] (f : C(A, ℂ)) (b : A) :
    imContinuousMap A f b = (f b).im := by
  rfl

@[simp]
theorem reContinuousMap_ofRealContinuousMap {A : Type*} [TopologicalSpace A] (f : C(A, ℝ)) :
    reContinuousMap A (ofRealContinuousMap A f) = f := by
  ext b
  simp

@[simp]
theorem imContinuousMap_ofRealContinuousMap {A : Type*} [TopologicalSpace A] (f : C(A, ℝ)) :
    imContinuousMap A (ofRealContinuousMap A f) = 0 := by
  ext b
  simp

/-- Real-and-imaginary decomposition of `f : C(A, ℂ)` via `ofRealContinuousMap`. -/
theorem ofReal_re_add_I_smul_ofReal_im {A : Type*} [TopologicalSpace A] (f : C(A, ℂ)) :
    ofRealContinuousMap A (reContinuousMap A f) +
      Complex.I • ofRealContinuousMap A (imContinuousMap A f) = f := by
  ext b
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ofRealContinuousMap_apply,
    reContinuousMap_apply, imContinuousMap_apply, smul_eq_mul]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (f b)

/-- On a compact space `A`, `ofRealContinuousMap A` is an isometry. -/
theorem norm_ofRealContinuousMap {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : C(A, ℝ)) :
    ‖ofRealContinuousMap A f‖ = ‖f‖ := by
  simp only [ContinuousMap.norm_eq_iSup_norm, ofRealContinuousMap_apply, Complex.norm_real]

end RealComplexMaps

namespace CompactSubstitution

section ListHelpers

private lemma list_sum_map_add {B M : Type*} [AddCommMonoid M] (l : List B) (f g : B → M) :
    (l.map (f + g)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    abel

private lemma list_sum_map_smul {B R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (l : List B) (c : R) (f : B → M) :
    (l.map (c • f)).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.smul_apply, ih, smul_add]

private lemma norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le x xs.sum).trans (add_le_add_right ih _)

private lemma list_sum_map_ofReal {B : Type*} (l : List B) (f : B → ℝ) :
    (l.map (fun c ↦ (f c : ℂ))).sum = ((l.map f).sum : ℂ) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sum_map_re {B : Type*} (l : List B) (f : B → ℂ) :
    ((l.map f).sum).re = (l.map fun c ↦ (f c).re).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sum_map_im {B : Type*} (l : List B) (f : B → ℂ) :
    ((l.map f).sum).im = (l.map fun c ↦ (f c).im).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sum_map_flatMap {B C M : Type*} [AddCommMonoid M]
    (l : List B) (u : B → List C) (f : C → M) :
    ((l.flatMap u).map f).sum = (l.map fun c ↦ ((u c).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_mul_length_le_sum {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, c ≤ x) :
    c * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    have hx : c ≤ x := h x List.mem_cons_self
    have hxs : c * xs.length ≤ xs.sum := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

end ListHelpers

section CompactOperator

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- The real substitution operator `M_ϱ : C(A, ℝ) →L[ℝ] C(A, ℝ)` defined by
`(ϱ.substOp f) b = ((ϱ.word b).map f).sum`. -/
noncomputable def substOp (ϱ : CompactSubstitution A) : C(A, ℝ) →L[ℝ] C(A, ℝ) :=
  let L : ℕ := Classical.choose ϱ.exists_word_length_le
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun b ↦ ((ϱ.word b).map f).sum, ϱ.continuous_sum_map_word f.continuous⟩
      map_add' := fun f g ↦ by
        ext b
        exact list_sum_map_add (ϱ.word b) f g
      map_smul' := fun c f ↦ by
        ext b
        exact list_sum_map_smul (ϱ.word b) c f }
    L fun f ↦ by
      have hL : ∀ b : A, (ϱ.word b).length ≤ L := Classical.choose_spec ϱ.exists_word_length_le
      refine (ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg L) (norm_nonneg f))).2 fun b ↦ ?_
      calc
        ‖((ϱ.word b).map f).sum‖ ≤ ((ϱ.word b).map fun c ↦ ‖f c‖).sum := by
          simpa [Function.comp_def] using
            (norm_list_sum_le ((ϱ.word b).map fun c ↦ f c))
        _ ≤ ((ϱ.word b).map fun _ ↦ ‖f‖).sum := by
          apply List.sum_le_sum
          intro c _
          exact f.norm_coe_le_norm c
        _ = (ϱ.word b).length * ‖f‖ := by
          simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ‖f‖ := by
          gcongr
          exact_mod_cast hL b

theorem substOp_def (ϱ : CompactSubstitution A) (f : C(A, ℝ)) :
    ϱ.substOp f = ⟨fun b ↦ ((ϱ.word b).map f).sum, ϱ.continuous_sum_map_word f.continuous⟩ := by
  rfl

@[simp, grind =]
theorem substOp_apply (ϱ : CompactSubstitution A) (f : C(A, ℝ)) (b : A) :
    ϱ.substOp f b = ((ϱ.word b).map f).sum := by
  rfl

/-- Applying the `n`-th power of `ϱ.substOp` sums `f` over `ϱ.wordIter n b`. -/
theorem substOp_pow_apply (ϱ : CompactSubstitution A) (n : ℕ) (f : C(A, ℝ)) (b : A) :
    ((ϱ.substOp ^ n) f) b = ((ϱ.wordIter n b).map f).sum := by
  induction n generalizing f b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp,
      substOp_apply, wordIter_succ', list_sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro c _
    exact ih f c

/-- `substOp` preserves pointwise nonnegativity. -/
theorem substOp_nonneg (ϱ : CompactSubstitution A) {f : C(A, ℝ)} (hf : ∀ b : A, 0 ≤ f b)
    (b : A) : 0 ≤ ϱ.substOp f b := by
  rw [substOp_apply]
  exact List.sum_nonneg fun y hy ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    exact hf c

/-- Every power of `substOp` preserves pointwise nonnegativity. -/
theorem substOp_pow_nonneg (ϱ : CompactSubstitution A) (n : ℕ) {f : C(A, ℝ)}
    (hf : ∀ b : A, 0 ≤ f b) (b : A) : 0 ≤ ((ϱ.substOp ^ n) f) b := by
  rw [substOp_pow_apply]
  exact List.sum_nonneg fun y hy ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    exact hf c

/-- `substOp` is monotone with respect to the pointwise order on `C(A, ℝ)`. -/
theorem substOp_mono (ϱ : CompactSubstitution A) {f g : C(A, ℝ)} (hfg : ∀ b : A, f b ≤ g b)
    (b : A) : ϱ.substOp f b ≤ ϱ.substOp g b := by
  have hsub : 0 ≤ ϱ.substOp (g - f) b := ϱ.substOp_nonneg (fun c ↦ sub_nonneg.mpr (hfg c)) b
  rw [map_sub, ContinuousMap.sub_apply] at hsub
  linarith

/-- Every power of `substOp` is monotone with respect to the pointwise order on `C(A, ℝ)`. -/
theorem substOp_pow_mono (ϱ : CompactSubstitution A) (n : ℕ) {f g : C(A, ℝ)}
    (hfg : ∀ b : A, f b ≤ g b) (b : A) :
    ((ϱ.substOp ^ n) f) b ≤ ((ϱ.substOp ^ n) g) b := by
  have hsub : 0 ≤ ((ϱ.substOp ^ n) (g - f)) b :=
    ϱ.substOp_pow_nonneg n (fun c ↦ sub_nonneg.mpr (hfg c)) b
  rw [map_sub, ContinuousMap.sub_apply] at hsub
  linarith

/-- Applying `(ϱ.substOp ^ n)` to the constant function `1` computes the word length
`(ϱ.wordIter n b).length`. -/
theorem substOp_pow_one_apply (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    ((ϱ.substOp ^ n) 1) b = ((ϱ.wordIter n b).length : ℝ) := by
  rw [substOp_pow_apply]
  have h1 : ((ϱ.wordIter n b).map (1 : C(A, ℝ))) =
      List.replicate (ϱ.wordIter n b).length (1 : ℝ) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [h1, List.sum_replicate, nsmul_eq_mul, mul_one]

/-- The complexified substitution operator `M_{ϱ,ℂ} : C(A, ℂ) →L[ℂ] C(A, ℂ)`. -/
noncomputable def substOpComplex (ϱ : CompactSubstitution A) : C(A, ℂ) →L[ℂ] C(A, ℂ) :=
  let L : ℕ := Classical.choose ϱ.exists_word_length_le
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun b ↦ ((ϱ.word b).map f).sum, ϱ.continuous_sum_map_word f.continuous⟩
      map_add' := fun f g ↦ by
        ext b
        exact list_sum_map_add (ϱ.word b) f g
      map_smul' := fun c f ↦ by
        ext b
        exact list_sum_map_smul (ϱ.word b) c f }
    L fun f ↦ by
      have hL : ∀ b : A, (ϱ.word b).length ≤ L := Classical.choose_spec ϱ.exists_word_length_le
      refine (ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg L) (norm_nonneg f))).2 fun b ↦ ?_
      calc
        ‖((ϱ.word b).map f).sum‖ ≤ ((ϱ.word b).map fun c ↦ ‖f c‖).sum := by
          simpa [Function.comp_def] using
            (norm_list_sum_le ((ϱ.word b).map fun c ↦ f c))
        _ ≤ ((ϱ.word b).map fun _ ↦ ‖f‖).sum := by
          apply List.sum_le_sum
          intro c _
          exact f.norm_coe_le_norm c
        _ = (ϱ.word b).length * ‖f‖ := by
          simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ‖f‖ := by
          gcongr
          exact_mod_cast hL b

theorem substOpComplex_def (ϱ : CompactSubstitution A) (f : C(A, ℂ)) :
    ϱ.substOpComplex f =
      ⟨fun b ↦ ((ϱ.word b).map f).sum, ϱ.continuous_sum_map_word f.continuous⟩ := by
  rfl

@[simp, grind =]
theorem substOpComplex_apply (ϱ : CompactSubstitution A) (f : C(A, ℂ)) (b : A) :
    ϱ.substOpComplex f b = ((ϱ.word b).map f).sum := by
  rfl

/-- Applying the `n`-th power of `ϱ.substOpComplex` sums `f` over `ϱ.wordIter n b`. -/
theorem substOpComplex_pow_apply (ϱ : CompactSubstitution A) (n : ℕ) (f : C(A, ℂ)) (b : A) :
    ((ϱ.substOpComplex ^ n) f) b = ((ϱ.wordIter n b).map f).sum := by
  induction n generalizing f b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp,
      substOpComplex_apply, wordIter_succ', list_sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro c _
    exact ih f c

/-- `substOpComplex` commutes with the real embedding `ofRealContinuousMap`. -/
theorem substOpComplex_ofRealContinuousMap (ϱ : CompactSubstitution A) (f : C(A, ℝ)) :
    ϱ.substOpComplex (ofRealContinuousMap A f) = ofRealContinuousMap A (ϱ.substOp f) := by
  ext b
  simp only [substOpComplex_apply, ofRealContinuousMap_apply, substOp_apply]
  exact list_sum_map_ofReal (ϱ.word b) f

/-- `substOpComplex` intertwines `reContinuousMap` with `substOp`. -/
theorem reContinuousMap_substOpComplex (ϱ : CompactSubstitution A) (f : C(A, ℂ)) :
    reContinuousMap A (ϱ.substOpComplex f) = ϱ.substOp (reContinuousMap A f) := by
  ext b
  simp only [reContinuousMap_apply, substOpComplex_apply, substOp_apply]
  rw [list_sum_map_re]
  rfl

/-- `substOpComplex` intertwines `imContinuousMap` with `substOp`. -/
theorem imContinuousMap_substOpComplex (ϱ : CompactSubstitution A) (f : C(A, ℂ)) :
    imContinuousMap A (ϱ.substOpComplex f) = ϱ.substOp (imContinuousMap A f) := by
  ext b
  simp only [imContinuousMap_apply, substOpComplex_apply, substOp_apply]
  rw [list_sum_map_im]
  rfl

/-- Every power of `substOpComplex` commutes with the real embedding `ofRealContinuousMap`. -/
theorem substOpComplex_pow_ofRealContinuousMap (ϱ : CompactSubstitution A) (n : ℕ) (f : C(A, ℝ)) :
    (ϱ.substOpComplex ^ n) (ofRealContinuousMap A f) =
      ofRealContinuousMap A ((ϱ.substOp ^ n) f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp,
      mul_apply_eq_comp, ih, substOpComplex_ofRealContinuousMap]

/-- Pointwise norm domination of `(ϱ.substOpComplex ^ n) f` by `(ϱ.substOp ^ n) ‖f‖`. -/
theorem norm_substOpComplex_pow_apply_le (ϱ : CompactSubstitution A) (n : ℕ) (f : C(A, ℂ))
    (b : A) :
    ‖((ϱ.substOpComplex ^ n) f) b‖ ≤
      ((ϱ.substOp ^ n) ⟨fun c ↦ ‖f c‖, f.continuous.norm⟩) b := by
  rw [substOpComplex_pow_apply, substOp_pow_apply]
  simpa [Function.comp_def] using (norm_list_sum_le ((ϱ.wordIter n b).map fun c ↦ f c))

/-- Exact equality of iterate operator norms between the complexified and real substitution
operators. -/
theorem norm_substOpComplex_pow (ϱ : CompactSubstitution A) (n : ℕ) :
    ‖ϱ.substOpComplex ^ n‖ = ‖ϱ.substOp ^ n‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    let g : C(A, ℝ) := ⟨fun c ↦ ‖f c‖, f.continuous.norm⟩
    have hgnorm : ‖g‖ = ‖f‖ := by
      simp only [ContinuousMap.norm_eq_iSup_norm, g, ContinuousMap.coe_mk, norm_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg f))).2 fun b ↦ ?_
    calc
      ‖((ϱ.substOpComplex ^ n) f) b‖ ≤ ((ϱ.substOp ^ n) g) b :=
        ϱ.norm_substOpComplex_pow_apply_le n f b
      _ ≤ ‖(ϱ.substOp ^ n) g‖ := ContinuousMap.apply_le_norm _ b
      _ ≤ ‖ϱ.substOp ^ n‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖ϱ.substOp ^ n‖ * ‖f‖ := by rw [hgnorm]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    calc
      ‖(ϱ.substOp ^ n) f‖ = ‖ofRealContinuousMap A ((ϱ.substOp ^ n) f)‖ :=
        (norm_ofRealContinuousMap _).symm
      _ = ‖(ϱ.substOpComplex ^ n) (ofRealContinuousMap A f)‖ := by
        rw [ϱ.substOpComplex_pow_ofRealContinuousMap n f]
      _ ≤ ‖ϱ.substOpComplex ^ n‖ * ‖ofRealContinuousMap A f‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖ϱ.substOpComplex ^ n‖ * ‖f‖ := by rw [norm_ofRealContinuousMap]

/-- The complexified and real substitution operators have identical Gelfand spectral radii. -/
theorem gelfandRadius_substOpComplex (ϱ : CompactSubstitution A) :
    gelfandRadius ϱ.substOpComplex = gelfandRadius ϱ.substOp :=
  tendsto_nhds_unique (tendsto_gelfandRadius ϱ.substOpComplex)
    ((tendsto_gelfandRadius ϱ.substOp).congr fun n ↦ by rw [← ϱ.norm_substOpComplex_pow n])

/-- On any nonempty compact alphabet `A`, every power of `substOp` has operator norm at least `1`,
so `1 ≤ gelfandRadius ϱ.substOp`. -/
theorem one_le_gelfandRadius_substOp [Nonempty A] (ϱ : CompactSubstitution A) :
    1 ≤ gelfandRadius ϱ.substOp := by
  have hb₀ := Classical.arbitrary A
  have h1norm : ‖(1 : C(A, ℝ))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp
  have hpow : ∀ n : ℕ, (1 : ℝ) ≤ ‖ϱ.substOp ^ n‖ := fun n ↦ by
    have hlen : (1 : ℝ) ≤ ((ϱ.substOp ^ n) 1) hb₀ := by
      rw [ϱ.substOp_pow_one_apply]
      exact_mod_cast ϱ.one_le_length_wordIter n hb₀
    calc
      (1 : ℝ) ≤ ‖((ϱ.substOp ^ n) 1) hb₀‖ := hlen.trans (le_abs_self _)
      _ ≤ ‖(ϱ.substOp ^ n) 1‖ := ContinuousMap.norm_coe_le_norm _ hb₀
      _ ≤ ‖ϱ.substOp ^ n‖ * ‖(1 : C(A, ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ϱ.substOp ^ n‖ * 1 := mul_le_mul_of_nonneg_left h1norm (norm_nonneg _)
      _ = ‖ϱ.substOp ^ n‖ := mul_one _
  refine ge_of_tendsto (tendsto_gelfandRadius ϱ.substOp) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (1 : ℝ) = (1 : ℝ) ^ ((n : ℝ)⁻¹) := (Real.one_rpow _).symm
    _ ≤ ‖ϱ.substOp ^ n‖ ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow zero_le_one (hpow n) (by positivity)

/-- If some positive iterate `ϱ.wordIter m` expands every letter to length at least `2` on a
nonempty compact alphabet `A`, then `1 < gelfandRadius ϱ.substOp`. -/
theorem one_lt_gelfandRadius_substOp_of_iter [Nonempty A] (ϱ : CompactSubstitution A) {m : ℕ}
    (hm : 1 ≤ m) (h₂ : ∀ b : A, 2 ≤ (ϱ.wordIter m b).length) :
    1 < gelfandRadius ϱ.substOp := by
  have hb₀ := Classical.arbitrary A
  have hiter_pow : ∀ k : ℕ, ∀ b : A, 2 ^ k ≤ (ϱ.wordIter (k * m) b).length := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [Nat.succ_mul, wordIter_add, List.length_flatMap]
      have hge : ∀ x ∈ (ϱ.wordIter (k * m) b).map (fun c ↦ (ϱ.wordIter m c).length), 2 ≤ x := by
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact h₂ c
      have hsum : 2 * (ϱ.wordIter (k * m) b).length ≤
          ((ϱ.wordIter (k * m) b).map fun c ↦ (ϱ.wordIter m c).length).sum := by
        have h := list_mul_length_le_sum hge
        simpa using h
      calc
        2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        _ ≤ 2 * (ϱ.wordIter (k * m) b).length := Nat.mul_le_mul_left 2 (ih b)
        _ ≤ ((ϱ.wordIter (k * m) b).map fun c ↦ (ϱ.wordIter m c).length).sum := hsum
  have h1norm : ‖(1 : C(A, ℝ))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp
  have hnorm_km : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ‖ϱ.substOp ^ (k * m)‖ := fun k ↦ by
    have hval : (2 : ℝ) ^ k ≤ ((ϱ.substOp ^ (k * m)) 1) hb₀ := by
      rw [ϱ.substOp_pow_one_apply]
      exact_mod_cast hiter_pow k hb₀
    calc
      (2 : ℝ) ^ k ≤ ‖((ϱ.substOp ^ (k * m)) 1) hb₀‖ := hval.trans (le_abs_self _)
      _ ≤ ‖(ϱ.substOp ^ (k * m)) 1‖ := ContinuousMap.norm_coe_le_norm _ hb₀
      _ ≤ ‖ϱ.substOp ^ (k * m)‖ * ‖(1 : C(A, ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ϱ.substOp ^ (k * m)‖ * 1 := mul_le_mul_of_nonneg_left h1norm (norm_nonneg _)
      _ = ‖ϱ.substOp ^ (k * m)‖ := mul_one _
  have hm_pos : 0 < m := hm
  have hmul_atTop : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (Nat.le_mul_of_pos_right k hm_pos)⟩
  have hsub : Tendsto (fun k : ℕ ↦ ‖ϱ.substOp ^ (k * m)‖ ^ (((k * m : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (gelfandRadius ϱ.substOp)) :=
    (tendsto_gelfandRadius ϱ.substOp).comp hmul_atTop
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have h2m_gt : (1 : ℝ) < (2 : ℝ) ^ ((m : ℝ)⁻¹) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hle : (2 : ℝ) ^ ((m : ℝ)⁻¹) ≤ gelfandRadius ϱ.substOp := by
    refine ge_of_tendsto hsub ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by positivity
    have hrpow_eq : ((2 : ℝ) ^ k) ^ (((k * m : ℕ) : ℝ)⁻¹) = (2 : ℝ) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two]
      congr 1
      push_cast
      field_simp [hk_pos.ne', hm_real.ne']
    rw [← hrpow_eq]
    exact Real.rpow_le_rpow (by positivity) (hnorm_km k) (by positivity)
  exact h2m_gt.trans_le hle

/-- If `ϱ` is primitive on a nonempty compact alphabet and sends at least one letter to a word of
length at least `2`, then `1 < gelfandRadius ϱ.substOp`. -/
theorem one_lt_gelfandRadius_substOp [Nonempty A] {ϱ : CompactSubstitution A}
    (hϱ : ϱ.IsPrimitive) (h₂ : ∃ b₀ : A, 2 ≤ (ϱ.word b₀).length) :
    1 < gelfandRadius ϱ.substOp := by
  obtain ⟨m, hm, hiter⟩ := hϱ.exists_iter_two_le_length h₂
  exact ϱ.one_lt_gelfandRadius_substOp_of_iter hm hiter

/-- On a nontrivial compact Hausdorff alphabet `A`, every primitive substitution satisfies
`1 < gelfandRadius ϱ.substOp`. -/
theorem IsPrimitive.one_lt_gelfandRadius_substOp [T2Space A] [Nontrivial A]
    {ϱ : CompactSubstitution A} (hϱ : ϱ.IsPrimitive) :
    1 < gelfandRadius ϱ.substOp :=
  ϱ.one_lt_gelfandRadius_substOp hϱ hϱ.exists_two_le_word_length

end CompactOperator

section NaturalLength

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- Predicate expressing that `ℓ : C(A, ℝ)` with eigenvalue `lam : ℝ` is a natural length
function for `ϱ`: `ℓ` is nonnegative, somewhere strictly positive, `lam ≠ 0`, and
`ϱ.substOp ℓ = lam • ℓ`. -/
def IsNaturalLengthFunction (ϱ : CompactSubstitution A)
    (ℓ : C(A, ℝ)) (lam : ℝ) : Prop :=
  (∀ b : A, 0 ≤ ℓ b) ∧ (∃ b : A, 0 < ℓ b) ∧ lam ≠ 0 ∧ ϱ.substOp ℓ = lam • ℓ

theorem isNaturalLengthFunction_def (ϱ : CompactSubstitution A)
    (ℓ : C(A, ℝ)) (lam : ℝ) :
    ϱ.IsNaturalLengthFunction ℓ lam =
      ((∀ b : A, 0 ≤ ℓ b) ∧ (∃ b : A, 0 < ℓ b) ∧ lam ≠ 0 ∧ ϱ.substOp ℓ = lam • ℓ) := by
  rfl

@[simp, grind =]
theorem isNaturalLengthFunction_iff (ϱ : CompactSubstitution A)
    (ℓ : C(A, ℝ)) (lam : ℝ) :
    ϱ.IsNaturalLengthFunction ℓ lam ↔
      (∀ b : A, 0 ≤ ℓ b) ∧ (∃ b : A, 0 < ℓ b) ∧ lam ≠ 0 ∧ ϱ.substOp ℓ = lam • ℓ := by
  rfl

/-- Any natural length function has strictly positive eigenvalue `lam > 0`. -/
theorem IsNaturalLengthFunction.pos_lam {ϱ : CompactSubstitution A}
    {ℓ : C(A, ℝ)} {lam : ℝ} (h : ϱ.IsNaturalLengthFunction ℓ lam) : 0 < lam := by
  rcases h with ⟨hnonneg, ⟨b₀, hb₀⟩, hne, heig⟩
  have hval : 0 ≤ lam * ℓ b₀ := by
    have heval := DFunLike.congr_fun heig b₀
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at heval
    rw [← heval]
    exact ϱ.substOp_nonneg hnonneg b₀
  have hle : 0 ≤ lam := nonneg_of_mul_nonneg_left hval hb₀
  exact lt_of_le_of_ne hle hne.symm

/-- Iterated action of `substOp` on a natural length function: `(ϱ.substOp ^ n) ℓ = lam ^ n • ℓ`. -/
theorem IsNaturalLengthFunction.substOp_pow {ϱ : CompactSubstitution A}
    {ℓ : C(A, ℝ)} {lam : ℝ} (h : ϱ.IsNaturalLengthFunction ℓ lam) (n : ℕ) :
    (ϱ.substOp ^ n) ℓ = lam ^ n • ℓ := by
  rcases h with ⟨_, _, _, heig⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      map_smul, heig, smul_smul, pow_succ]

/-- For a primitive substitution, every natural length function is strictly positive everywhere. -/
theorem IsNaturalLengthFunction.pos_of_isPrimitive {ϱ : CompactSubstitution A}
    (hϱ : ϱ.IsPrimitive) {ℓ : C(A, ℝ)} {lam : ℝ}
    (h : ϱ.IsNaturalLengthFunction ℓ lam) (b : A) : 0 < ℓ b := by
  have hlam : 0 < lam := h.pos_lam
  have hpow := h.substOp_pow
  rcases h with ⟨hnonneg, ⟨b₀, hb₀⟩, _, _⟩
  let U : Set A := {c : A | 0 < ℓ c}
  have hU_open : IsOpen U := isOpen_lt continuous_const ℓ.continuous
  obtain ⟨n, hn⟩ := ϱ.isPrimitive_iff.mp hϱ U hU_open ⟨b₀, hb₀⟩
  obtain ⟨c, hc_mem, hcU⟩ := hn b
  have heval := DFunLike.congr_fun (hpow n) b
  simp only [ContinuousMap.smul_apply, smul_eq_mul] at heval
  have hsum_pos : 0 < ((ϱ.wordIter n b).map ℓ).sum := by
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hc_mem
    rw [hsplit, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hl₁ : 0 ≤ (l₁.map ℓ).sum := List.sum_nonneg fun y hy ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
      exact hnonneg d
    have hl₂ : 0 ≤ (l₂.map ℓ).sum := List.sum_nonneg fun y hy ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
      exact hnonneg d
    have hcpos : 0 < ℓ c := hcU
    linarith
  rw [substOp_pow_apply] at heval
  rw [heval] at hsum_pos
  exact pos_of_mul_pos_right hsum_pos (pow_nonneg hlam.le n)

/-- For a primitive substitution on a nonempty compact alphabet, the eigenvalue of any natural
length function equals `gelfandRadius ϱ.substOp`. -/
theorem IsNaturalLengthFunction.eq_gelfandRadius_of_isPrimitive [Nonempty A]
    {ϱ : CompactSubstitution A} (hϱ : ϱ.IsPrimitive) {ℓ : C(A, ℝ)} {lam : ℝ}
    (h : ϱ.IsNaturalLengthFunction ℓ lam) :
    lam = gelfandRadius ϱ.substOp := by
  have hlam : 0 < lam := h.pos_lam
  have hpos : ∀ b : A, 0 < ℓ b := h.pos_of_isPrimitive hϱ
  obtain ⟨bmin, _, hbmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty ℓ.continuous.continuousOn
  let m : ℝ := ℓ bmin
  have hm_pos : 0 < m := hpos bmin
  have hm_le : ∀ b : A, m ≤ ℓ b := fun b ↦ hbmin (Set.mem_univ b)
  have hℓ_norm_pos : 0 < ‖ℓ‖ :=
    lt_of_lt_of_le hm_pos ((le_abs_self (ℓ bmin)).trans (ContinuousMap.norm_coe_le_norm ℓ bmin))
  have hlo : ∀ n : ℕ, m * lam ^ n ≤ ‖ϱ.substOp ^ n‖ * ‖ℓ‖ := fun n ↦ by
    have heval := DFunLike.congr_fun (h.substOp_pow n) bmin
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at heval
    calc
      m * lam ^ n = lam ^ n * ℓ bmin := mul_comm _ _
      _ ≤ ‖((ϱ.substOp ^ n) ℓ) bmin‖ := by rw [heval]; exact le_abs_self _
      _ ≤ ‖(ϱ.substOp ^ n) ℓ‖ := ContinuousMap.norm_coe_le_norm _ bmin
      _ ≤ ‖ϱ.substOp ^ n‖ * ‖ℓ‖ := ContinuousLinearMap.le_opNorm _ _
  have hhi : ∀ n : ℕ, ‖ϱ.substOp ^ n‖ ≤ (‖ℓ‖ / m) * lam ^ n := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun b ↦ ?_
    have hbound : ∀ c : A, |f c| ≤ (‖f‖ / m) * ℓ c := fun c ↦ by
      have hfc : |f c| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f c
      have hmc : 1 ≤ ℓ c / m := (one_le_div hm_pos).mpr (hm_le c)
      calc
        |f c| ≤ ‖f‖ * 1 := by linarith
        _ ≤ ‖f‖ * (ℓ c / m) := mul_le_mul_of_nonneg_left hmc (norm_nonneg f)
        _ = (‖f‖ / m) * ℓ c := by ring
    let g : C(A, ℝ) := ⟨fun c ↦ |f c|, f.continuous.norm⟩
    have h1 : |((ϱ.substOp ^ n) f) b| ≤ ((ϱ.substOp ^ n) g) b := by
      rw [substOp_pow_apply, substOp_pow_apply]
      have hnorm := norm_list_sum_le ((ϱ.wordIter n b).map fun c ↦ f c)
      rw [List.map_map] at hnorm
      simpa only [Real.norm_eq_abs, Function.comp_def, g, ContinuousMap.coe_mk] using hnorm
    have h2 : ((ϱ.substOp ^ n) g) b ≤ ((ϱ.substOp ^ n) ((‖f‖ / m) • ℓ)) b :=
      ϱ.substOp_pow_mono n hbound b
    rw [map_smul, h.substOp_pow n, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, smul_eq_mul] at h2
    calc
      ‖((ϱ.substOp ^ n) f) b‖ = |((ϱ.substOp ^ n) f) b| := Real.norm_eq_abs _
      _ ≤ (‖f‖ / m) * (lam ^ n * ℓ b) := h1.trans h2
      _ ≤ (‖f‖ / m) * (lam ^ n * ‖ℓ‖) := by
        gcongr
        exact (le_abs_self (ℓ b)).trans (ContinuousMap.norm_coe_le_norm ℓ b)
      _ = (‖ℓ‖ / m) * lam ^ n * ‖f‖ := by ring
  refine le_antisymm ?_ ?_
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (m / ‖ℓ‖) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_const_rpow (div_pos hm_pos hℓ_norm_pos).ne').tendsto.comp h0
      simpa [Function.comp_def] using hc
    have hlim : Tendsto (fun n : ℕ ↦ (m / ‖ℓ‖) ^ ((n : ℝ)⁻¹) * lam) atTop (𝓝 lam) := by
      simpa using h1.mul_const lam
    refine le_of_tendsto_of_tendsto hlim (tendsto_gelfandRadius ϱ.substOp) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : (m / ‖ℓ‖) * lam ^ n ≤ ‖ϱ.substOp ^ n‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ_norm_pos]
      exact hlo n
    calc
      (m / ‖ℓ‖) ^ ((n : ℝ)⁻¹) * lam
          = ((m / ‖ℓ‖) * lam ^ n) ^ ((n : ℝ)⁻¹) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast lam n,
              ← Real.rpow_mul hlam.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      _ ≤ ‖ϱ.substOp ^ n‖ ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hdiv (by positivity)
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (‖ℓ‖ / m) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_const_rpow (div_pos hℓ_norm_pos hm_pos).ne').tendsto.comp h0
      simpa [Function.comp_def] using hc
    have hlim : Tendsto (fun n : ℕ ↦ (‖ℓ‖ / m) ^ ((n : ℝ)⁻¹) * lam) atTop (𝓝 lam) := by
      simpa using h1.mul_const lam
    refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius ϱ.substOp) hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc
      ‖ϱ.substOp ^ n‖ ^ ((n : ℝ)⁻¹)
          ≤ ((‖ℓ‖ / m) * lam ^ n) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (norm_nonneg _) (hhi n) (by positivity)
      _ = (‖ℓ‖ / m) ^ ((n : ℝ)⁻¹) * lam := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast lam n,
              ← Real.rpow_mul hlam.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

end NaturalLength

end CompactSubstitution

section OperatorWitnesses

/-- The complexified substitution operator of `unitIdSubst` has Gelfand spectral radius `1`. -/
theorem gelfandRadius_unitIdSubst_substOpComplex :
    gelfandRadius unitIdSubst.substOpComplex = 1 := by
  have hid : unitIdSubst.substOpComplex = 1 := by
    ext f b
    simp
  rw [hid, gelfandRadius_one]

/-- The real substitution operator of `fibonacciSubst` has Gelfand spectral radius strictly
greater than `1`. -/
theorem one_lt_gelfandRadius_fibonacciSubst_substOp :
    1 < gelfandRadius fibonacciSubst.substOp :=
  fibonacciSubst_isPrimitive.one_lt_gelfandRadius_substOp

end OperatorWitnesses

end Dynamics
