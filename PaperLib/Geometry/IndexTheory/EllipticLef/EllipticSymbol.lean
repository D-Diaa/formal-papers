/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates

import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Classical Differential Symbols and Globally Elliptic Even-Order Extensions

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops:

1. **Polynomial classical differential symbols** on `CoordinateSpace n`: linear frequency symbols
   `classicalOfInner`, iterated coordinate-derivative symbols `classicalDerivSymbol`, multi-index
   word encodings `multiIndexList` and `multiIndexDirs` (with compatibility with
   `multiIndexDeriv`), and the Euclidean Laplacian symbol powers `euclidLapSymbol` and
   `euclidLapPow`.
2. **Matrix-valued differential symbols**: complexified smooth matrix operators `matrixCLM` and
   arbitrary-order classical differential symbols `diffOpClassicalSymbol` with exact quantization
   on Schwartz functions and homogeneous principal symbol extraction.
3. **Positivity and globally elliptic extensions**: covector pullback injectivity along local
   smooth charts (`covectorPullback_ne_zero_of_chart_inv`), complexified Hermitian positivity of
   even-order principal symbols in orthonormal fiber frames
   (`re_inner_principal_matrixDiffOp_pos`), smooth cutoffs separating closed sets from interiors
   (`exists_smooth_cutoff_of_subset_interior`), and globally elliptic extensions blending a
   locally positive even-order differential symbol with `euclidLapPow` both in Euclidean space
   (`exists_elliptic_extension_of_re_inner_pos`) and over arbitrary smooth manifold bundle charts
   (`exists_elliptic_extension_bundle_chart`).

## References

* L. Hörmander (2007), *The Analysis of Linear Partial Differential Operators III*, Springer.
* M. A. Shubin (2001), *Pseudodifferential Operators and Spectral Theory*, Springer.
* R. T. Seeley (1967), *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10.
* M. Zworski (2012), *Semiclassical Analysis*, American Mathematical Society.
-/

public section

noncomputable section

open Bundle Finset Filter MeasureTheory Metric Module Real Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace LineDeriv Manifold Matrix SchwartzMap
  RealInnerProductSpace

namespace PaperLib.Geometry.IndexTheory

/-! ### 1. Polynomial Classical Differential Symbols -/

section ClassicalDiffSymbols

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private theorem hasCompactSpatialSupport_sum_classical {ι : Type*} {m : ℝ}
    (S : Finset ι) (a : ι → ClassicalSymbol n V W m)
    (ha : ∀ x ∈ S, (a x).toSymbol.HasCompactSpatialSupport) :
    (∑ x ∈ S, a x).toSymbol.HasCompactSpatialSupport := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ClassicalSymbol.toSymbol_zero]
    exact Symbol.hasCompactSpatialSupport_zero
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, ClassicalSymbol.toSymbol_add]
    exact (ha x (Finset.mem_insert_self x S)).add
      (ih fun y hy ↦ ha y (Finset.mem_insert_of_mem hy))

private theorem coefficient_sum_classical {ι : Type*} {m : ℝ}
    (S : Finset ι) (a : ι → ClassicalSymbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (∑ x ∈ S, a x).toSymbol.coefficient p = ∑ x ∈ S, (a x).toSymbol.coefficient p := by
  rw [ClassicalSymbol.toSymbol_sum, Symbol.coefficient_sum, Finset.sum_apply]

private theorem coefficient_principal_sum_classical {ι : Type*} {m : ℝ}
    (S : Finset ι) (a : ι → ClassicalSymbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (∑ x ∈ S, a x).principal.coefficient p = ∑ x ∈ S, (a x).principal.coefficient p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ClassicalSymbol.principal_add,
      HomogeneousSymbol.coefficient_add, Pi.add_apply, ih]

private theorem coefficient_principal_inclusion_zero {m m' : ℝ} {k : ℕ} (hk0 : k = 0)
    (hm : m' = m - (k : ℝ)) (b : ClassicalSymbol n V W m')
    (p : CoordinateSpace n × CoordinateSpace n) :
    (ClassicalSymbol.inclusion k hm b).principal.coefficient p = b.principal.coefficient p := by
  subst hk0
  rw [ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
    HomogeneousSymbol.coefficient_castDegree, ← ClassicalSymbol.coefficient_principal]

/-- Smoothness of the frequency-linear symbol `(x, ξ) ↦ ⟪ξ, v⟫ • id_V`. -/
theorem contDiff_inner_smul_id (v : CoordinateSpace n) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)).smul contDiff_const

/-- The order-`1` frequency-only linear classical symbol `(x, ξ) ↦ ⟪ξ, v⟫ • id_V`. -/
def classicalOfInner (v : CoordinateSpace n) : ClassicalSymbol n V V 1 where
  toSymbol := Symbol.ofInner v
  term
    | 0 =>
      (HomogeneousSymbol.mk' (m := 1)
        (fun p : CoordinateSpace n × CoordinateSpace n ↦
          ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
        (contDiff_inner_smul_id (V := V) v).contDiffOn
        (fun x ξ t ht _ ↦ by
          simp only [real_inner_smul_left, Complex.ofReal_mul, Real.rpow_one, mul_smul]
          norm_cast)).castDegree (by simp)
    | _ + 1 => 0
  exists_remainder' := ⟨default, fun
    | 0 => ⟨Symbol.inclusion (by simp) (Symbol.ofInner v), fun p ↦ by simp⟩
    | N + 1 => ⟨Symbol.ofBoundedFrequencySupport
        (fun p ↦ (1 - (default : FrequencyCutoff (CoordinateSpace n)) p.2) •
          (((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V))
        (((contDiff_const.sub (FrequencyCutoff.contDiff default)).comp contDiff_snd).smul
          (contDiff_inner_smul_id (V := V) v))
        2
        (fun x ξ hξ ↦ by
          rw [FrequencyCutoff.apply_eq_one_of_two_le_norm default hξ, sub_self, zero_smul]),
        fun ⟨x, ξ⟩ ↦ by
          rw [Symbol.coefficient_ofBoundedFrequencySupport, Finset.sum_range_succ']
          simp only [HomogeneousSymbol.coefficient_zero, Pi.zero_apply, smul_zero,
            Finset.sum_const_zero, zero_add, HomogeneousSymbol.coefficient_castDegree,
            Symbol.coefficient_ofInner]
          rcases eq_or_ne ξ 0 with rfl | hξ
          · simp
          · rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, sub_smul, one_smul]⟩⟩

/-- The underlying full symbol of `classicalOfInner v` is `Symbol.ofInner v`. -/
@[simp]
theorem toSymbol_classicalOfInner (v : CoordinateSpace n) :
    (classicalOfInner (V := V) v).toSymbol = Symbol.ofInner v := by
  simp only [classicalOfInner]

/-- Away from `ξ = 0`, the principal symbol of `classicalOfInner v` is `⟪ξ, v⟫ • id_V`. -/
@[simp]
theorem coefficient_principal_classicalOfInner_of_ne_zero (v : CoordinateSpace n)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (classicalOfInner (V := V) v).principal.coefficient (x, ξ) =
      ((⟪ξ, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [ClassicalSymbol.coefficient_principal, classicalOfInner,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ]

/-- The order-`l.length` classical differential monomial symbol `∏_{j ∈ l} (i ⟪ξ, e_j⟫) • id_V`. -/
def classicalDerivSymbol : (l : List (Fin n)) → ClassicalSymbol n V V (l.length : ℝ)
  | [] =>
    ClassicalSymbol.inclusion (m := (([] : List (Fin n)).length : ℝ)) 0 (by simp)
      (ClassicalSymbol.ofSpatial (fun _ ↦ ContinuousLinearMap.id ℂ V) contDiff_const)
  | j :: rest =>
    ClassicalSymbol.inclusion 0 (by simp [add_comm])
      ((Complex.I • classicalOfInner (EuclideanSpace.single j (1 : ℝ))).comp
        (classicalDerivSymbol rest))

/-- Full symbol coefficient formula for `classicalDerivSymbol l`. -/
@[simp]
theorem coefficient_classicalDerivSymbol (l : List (Fin n))
    (p : CoordinateSpace n × CoordinateSpace n) :
    (classicalDerivSymbol (V := V) l).toSymbol.coefficient p =
      (∏ t : Fin l.length,
        (Complex.I * (⟪p.2, EuclideanSpace.single (l.get t) (1 : ℝ)⟫ : ℂ))) •
        ContinuousLinearMap.id ℂ V := by
  induction l with
  | nil => simp [classicalDerivSymbol]
  | cons j rest ih =>
    simp only [classicalDerivSymbol, ClassicalSymbol.toSymbol_inclusion,
      Symbol.coefficient_inclusion, ClassicalSymbol.toSymbol_comp, Symbol.coefficient_comp,
      ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul, Pi.smul_apply,
      toSymbol_classicalOfInner, Symbol.coefficient_ofInner, ih, List.length_cons,
      Fin.prod_univ_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul]
    congr 1
    ring

/-- Principal symbol formula for `classicalDerivSymbol l` away from `ξ = 0`. -/
@[simp]
theorem coefficient_principal_classicalDerivSymbol_of_ne_zero (l : List (Fin n))
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (classicalDerivSymbol (V := V) l).principal.coefficient (x, ξ) =
      (∏ t : Fin l.length,
        (Complex.I * (⟪ξ, EuclideanSpace.single (l.get t) (1 : ℝ)⟫ : ℂ))) •
        ContinuousLinearMap.id ℂ V := by
  induction l with
  | nil =>
    rw [classicalDerivSymbol, coefficient_principal_inclusion_zero rfl,
      ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ x hξ]
    simp
  | cons j rest ih =>
    rw [classicalDerivSymbol, coefficient_principal_inclusion_zero rfl,
      ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp,
      ClassicalSymbol.principal_smul, HomogeneousSymbol.coefficient_smul, Pi.smul_apply,
      coefficient_principal_classicalOfInner_of_ne_zero _ x hξ, ih]
    simp only [List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul]
    congr 1
    ring

/-- Canonical list representation of a multi-index `α : Fin n → ℕ`. -/
def multiIndexList (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (α j) j

/-- Canonical coordinate direction tuple for a multi-index `α : Fin n → ℕ`. -/
@[expose] def multiIndexDirs (α : Fin n → ℕ) : Fin (multiIndexList α).length → CoordinateSpace n :=
  fun t ↦ EuclideanSpace.single ((multiIndexList α).get t) (1 : ℝ)

/-- Length of `multiIndexList α` equals the total multi-index degree `∑ j, α j`. -/
theorem length_multiIndexList (α : Fin n → ℕ) :
    (multiIndexList α).length = ∑ j : Fin n, α j := by
  simp only [multiIndexList, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]

/-- Multiplicity of coordinate `j` in `multiIndexList α` equals `α j`. -/
theorem count_multiIndexList (α : Fin n → ℕ) (j : Fin n) :
    (multiIndexList α).count j = α j := by
  rw [multiIndexList, List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate]
  rw [← Fin.sum_univ_def]
  simp [beq_iff_eq]

/-- Product of `i ⟪ξ, multiIndexDirs α t⟫` over `t` equals `i^{|α|} ∏_j ξ_j^{α_j}`. -/
theorem prod_multiIndexList_dirs (α : Fin n → ℕ) (ξ : CoordinateSpace n) :
    (∏ t : Fin (multiIndexList α).length,
      (Complex.I * (⟪ξ, multiIndexDirs α t⟫ : ℂ))) =
      Complex.I ^ (∑ j : Fin n, α j) *
        ∏ j : Fin n, ((ξ.ofLp j : ℝ) : ℂ) ^ (α j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [length_multiIndexList]
  have hinner : ∀ t : Fin (multiIndexList α).length,
      (⟪ξ, multiIndexDirs α t⟫ : ℂ) = ((ξ.ofLp ((multiIndexList α).get t) : ℝ) : ℂ) := fun t ↦ by
    simp only [multiIndexDirs, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial]
  simp_rw [hinner]
  rw [← List.prod_ofFn (f := fun t ↦ ((ξ.ofLp ((multiIndexList α).get t) : ℝ) : ℂ))]
  have hmap : List.ofFn (fun t : Fin (multiIndexList α).length ↦
        ((ξ.ofLp ((multiIndexList α).get t) : ℝ) : ℂ)) =
      (multiIndexList α).map (fun j ↦ ((ξ.ofLp j : ℝ) : ℂ)) := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
  rw [hmap, multiIndexList, List.map_flatMap]
  have hflat : ∀ L : List (Fin n),
      (L.flatMap fun a ↦ (List.replicate (α a) a).map (fun j ↦ ((ξ.ofLp j : ℝ) : ℂ))).prod =
      (L.map fun a ↦ ((ξ.ofLp a : ℝ) : ℂ) ^ (α a)).prod := fun L ↦ by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.prod_append, List.map_replicate, List.prod_replicate,
        List.map_cons, List.prod_cons, ih]
  rw [hflat, ← Fin.prod_univ_def]

/-- On a Schwartz function `u : 𝓢(CoordinateSpace n, ℂ)` whose real and imaginary parts equal
smooth functions `g_re, g_im`, the iterated line derivative `∂^{multiIndexDirs α}` agrees with
`multiIndexDeriv` for any commuting family of coordinate partial derivations. -/
theorem iteratedLineDerivOp_multiIndexDirs_eq_multiIndexDeriv
    (deriv : Fin n →
      Derivation ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    (hcomm : ∀ i j : Fin n,
      Commute (deriv i : Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
        (deriv j : Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯))
    (happly : ∀ (j : Fin n)
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) (z : CoordinateSpace n),
      deriv j f z = fderiv ℝ (f : CoordinateSpace n → ℝ) z (EuclideanSpace.single j (1 : ℝ)))
    (u : 𝓢(CoordinateSpace n, ℂ))
    (g_re g_im : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    (hu : ∀ y, u y = (g_re y : ℂ) + Complex.I * (g_im y : ℂ))
    (α : Fin n → ℕ) (y : CoordinateSpace n) :
    ∂^{multiIndexDirs α} u y =
      (multiIndexDeriv deriv hcomm α g_re y : ℂ) +
        Complex.I * (multiIndexDeriv deriv hcomm α g_im y : ℂ) := by
  have hstep : ∀ (j : Fin n) (w : 𝓢(CoordinateSpace n, ℂ))
      (f₁ f₂ : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      (∀ z, w z = (f₁ z : ℂ) + Complex.I * (f₂ z : ℂ)) →
      ∀ z, ∂_{EuclideanSpace.single j (1 : ℝ)} w z =
        (deriv j f₁ z : ℂ) + Complex.I * (deriv j f₂ z : ℂ) := by
    intro j w f₁ f₂ hw z
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : (w : CoordinateSpace n → ℂ) =
        (fun x ↦ Complex.ofRealCLM (f₁ x)) + (fun x ↦ Complex.I • Complex.ofRealCLM (f₂ x)) := by
      funext x
      rw [Pi.add_apply, hw x]
      simp [Complex.ofRealCLM_apply]
    have hd1 : HasFDerivAt (fun x ↦ Complex.ofRealCLM (f₁ x))
        (Complex.ofRealCLM.comp (fderiv ℝ (f₁ : CoordinateSpace n → ℝ) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        ((contMDiffAt_iff_contDiffAt.mp (f₁.contMDiff z)).differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun x ↦ Complex.I • Complex.ofRealCLM (f₂ x))
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (f₂ : CoordinateSpace n → ℝ) z))) z :=
      (Complex.ofRealCLM.hasFDerivAt.comp z
        ((contMDiffAt_iff_contDiffAt.mp (f₂.contMDiff z)).differentiableAt
          (by simp)).hasFDerivAt).const_smul Complex.I
    have htot := hd1.add hd2
    rw [← hfun] at htot
    rw [htot.fderiv]
    simp [happly, Complex.ofRealCLM_apply]
  have hlist : ∀ (l : List (Fin n)) (w : 𝓢(CoordinateSpace n, ℂ))
      (f₁ f₂ : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      (∀ z, w z = (f₁ z : ℂ) + Complex.I * (f₂ z : ℂ)) →
      ∀ z, ∂^{fun t : Fin l.length ↦ EuclideanSpace.single (l.get t) (1 : ℝ)} w z =
        (l.foldr (fun j h ↦ deriv j h) f₁ z : ℂ) +
          Complex.I * (l.foldr (fun j h ↦ deriv j h) f₂ z : ℂ) := by
    intro l
    induction l with
    | nil =>
      intro w f₁ f₂ hw z
      simpa using hw z
    | cons j rest ih =>
      intro w f₁ f₂ hw z
      have hsucc :
          ∂^{fun t : Fin (j :: rest).length ↦ EuclideanSpace.single ((j :: rest).get t) (1 : ℝ)} w =
            ∂_{EuclideanSpace.single j (1 : ℝ)}
              (∂^{fun t : Fin rest.length ↦ EuclideanSpace.single (rest.get t) (1 : ℝ)} w) := by
        rw [LineDeriv.iteratedLineDerivOp_succ_left]
        rfl
      rw [hsucc, List.foldr_cons, List.foldr_cons]
      exact hstep j _ _ _ (ih w f₁ f₂ hw) z
  have hsingle_add : ∀ (j : Fin n) (β : Fin n → ℕ),
      multiIndexDeriv deriv hcomm (Pi.single j 1 + β) =
        (deriv j : Module.End ℝ _) * multiIndexDeriv deriv hcomm β := fun j β ↦ by
    rw [multiIndexDeriv_add, multiIndexDeriv_single, pow_one]
  have hfold_gen : ∀ (l : List (Fin n)) (β : Fin n → ℕ)
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      l.foldr (fun j h ↦ deriv j h) (multiIndexDeriv deriv hcomm β f) =
        multiIndexDeriv deriv hcomm (β + fun j ↦ l.count j) f := by
    intro l
    induction l with
    | nil =>
      intro β f
      have hzero : β + (fun _ : Fin n ↦ 0) = β := by ext j; simp
      simp [hzero]
    | cons j rest ih =>
      intro β f
      rw [List.foldr_cons, ih β f]
      have hmul : deriv j (multiIndexDeriv deriv hcomm (β + fun k ↦ rest.count k) f) =
          ((deriv j : Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) *
            multiIndexDeriv deriv hcomm (β + fun k ↦ rest.count k)) f := rfl
      rw [hmul, ← hsingle_add]
      have hidx : (Pi.single j 1 : Fin n → ℕ) + (β + fun k ↦ rest.count k) =
          β + fun k ↦ (j :: rest).count k := by
        ext k
        change ((Pi.single j 1 : Fin n → ℕ) k + (β k + rest.count k)) = β k + (j :: rest).count k
        rw [List.count_cons, Pi.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj, beq_iff_eq, Ne.symm hkj]
      rw [hidx]
  have hfold : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      (multiIndexList α).foldr (fun j h ↦ deriv j h) f = multiIndexDeriv deriv hcomm α f :=
    fun f ↦ by
      have h0 := hfold_gen (multiIndexList α) 0 f
      have hα : (0 : Fin n → ℕ) + (fun j ↦ (multiIndexList α).count j) = α := by
        ext j
        simp [count_multiIndexList]
      simpa [multiIndexDeriv_zero, hα] using h0
  rw [← hfold g_re, ← hfold g_im]
  exact hlist (multiIndexList α) u g_re g_im hu y

/-- Smooth Euclidean Laplacian symbol `∑_j ξ_j² • id_V` of order `2`. -/
def euclidLapSymbol : ClassicalSymbol n V V 2 :=
  ∑ j : Fin n, ClassicalSymbol.inclusion (m := 2) 0 (by norm_num)
    ((classicalOfInner (EuclideanSpace.single j (1 : ℝ))).comp
      (classicalOfInner (EuclideanSpace.single j (1 : ℝ))))

/-- Principal symbol of `euclidLapSymbol` away from `ξ = 0` equals `‖ξ‖² • id_V`. -/
theorem coefficient_principal_euclidLapSymbol_of_ne_zero (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (euclidLapSymbol (V := V)).principal.coefficient (x, ξ) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [euclidLapSymbol, coefficient_principal_sum_classical]
  have hterm : ∀ j : Fin n,
      (ClassicalSymbol.inclusion (m := 2) (0 : ℕ) (by norm_num)
        ((classicalOfInner (V := V) (EuclideanSpace.single j (1 : ℝ))).comp
          (classicalOfInner (EuclideanSpace.single j (1 : ℝ))))).principal.coefficient (x, ξ) =
        (((ξ.ofLp j) ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := fun j ↦ by
    rw [coefficient_principal_inclusion_zero rfl, ClassicalSymbol.principal_comp,
      HomogeneousSymbol.coefficient_comp, coefficient_principal_classicalOfInner_of_ne_zero _ x hξ]
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
      smul_smul, sq, Complex.ofReal_mul]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `d`-th power of the smooth Euclidean Laplacian symbol, of order `d + d`. -/
def euclidLapPow : (d : ℕ) → ClassicalSymbol n V V ((d + d : ℕ) : ℝ)
  | 0 =>
    ClassicalSymbol.inclusion (m := ((0 + 0 : ℕ) : ℝ)) 0 (by simp)
      (ClassicalSymbol.ofSpatial (fun _ ↦ ContinuousLinearMap.id ℂ V) contDiff_const)
  | d + 1 =>
    ClassicalSymbol.inclusion 0 (by push_cast; ring)
      (euclidLapSymbol.comp (euclidLapPow d))

/-- Principal symbol of `euclidLapPow d` away from `ξ = 0` equals `‖ξ‖^{2d} • id_V`. -/
theorem coefficient_principal_euclidLapPow_of_ne_zero (d : ℕ) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (euclidLapPow (V := V) d).principal.coefficient (x, ξ) =
      ((‖ξ‖ ^ (2 * d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  induction d with
  | zero =>
    rw [euclidLapPow, coefficient_principal_inclusion_zero rfl,
      ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ x hξ]
    simp
  | succ d ih =>
    rw [euclidLapPow, coefficient_principal_inclusion_zero rfl, ClassicalSymbol.principal_comp,
      HomogeneousSymbol.coefficient_comp, coefficient_principal_euclidLapSymbol_of_ne_zero x hξ, ih]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [← pow_add]
    ring_nf

end ClassicalDiffSymbols

/-! ### 2. Matrix-Valued Differential Operators and Classical Differential Symbols -/

section MatrixDiffSymbols

/-- Complex-linear matrix operator on `EuclideanSpace ℂ (Fin r)` built from a real matrix
entry family `B b a : CoordinateSpace n → ℝ`. -/
def matrixCLM {n r₁ r₂ : ℕ} (B : Fin r₂ → Fin r₁ → CoordinateSpace n → ℝ)
    (y : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun b ↦ ∑ a : Fin r₁, ((B b a y : ℝ) : ℂ) * v.ofLp a
      map_add' v w := by
        ext b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' c v := by
        ext b
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring }

/-- Coordinatewise application formula for `matrixCLM`. -/
@[simp]
theorem matrixCLM_apply {n r₁ r₂ : ℕ} (B : Fin r₂ → Fin r₁ → CoordinateSpace n → ℝ)
    (y : CoordinateSpace n) (v : EuclideanSpace ℂ (Fin r₁)) (b : Fin r₂) :
    (matrixCLM B y v).ofLp b = ∑ a : Fin r₁, ((B b a y : ℝ) : ℂ) * v.ofLp a := by
  simp only [matrixCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

/-- Smoothness of `matrixCLM B` when all matrix entries `B b a` are smooth. -/
theorem contDiff_matrixCLM {n r₁ r₂ : ℕ} (B : Fin r₂ → Fin r₁ → CoordinateSpace n → ℝ)
    (hB : ∀ b a, ContDiff ℝ ∞ (B b a)) :
    ContDiff ℝ ∞ (matrixCLM B) := by
  let elem (b : Fin r₂) (a : Fin r₁) :
      EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂) :=
    LinearMap.toContinuousLinearMap
      { toFun v := v.ofLp a • EuclideanSpace.single b (1 : ℂ)
        map_add' v w := by simp [add_smul]
        map_smul' c v := by simp [smul_smul] }
  have heq : matrixCLM B = fun y ↦ ∑ b : Fin r₂, ∑ a : Fin r₁,
      ((B b a y : ℝ) : ℂ) • elem b a := by
    funext y
    ext v b
    simp only [matrixCLM_apply, sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have helem : ∀ b' a', ((elem b' a' v).ofLp b) = if b = b' then v.ofLp a' else 0 :=
      fun b' a' ↦ by
      change (v.ofLp a' • EuclideanSpace.single b' (1 : ℂ)).ofLp b = _
      simp [PiLp.single_apply]
    simp_rw [helem, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  exact ContDiff.sum fun b _ ↦ ContDiff.sum fun a _ ↦
    (Complex.ofRealCLM.contDiff.comp (hB b a)).smul contDiff_const

/-- Compact support of `matrixCLM B` when all entry supports lie in a common compact set. -/
theorem hasCompactSupport_matrixCLM {n r₁ r₂ : ℕ}
    (B : Fin r₂ → Fin r₁ → CoordinateSpace n → ℝ)
    (hK : ∃ K : Set (CoordinateSpace n), IsCompact K ∧ ∀ b a, tsupport (B b a) ⊆ K) :
    HasCompactSupport (matrixCLM B) := by
  obtain ⟨K, hKc, hBK⟩ := hK
  refine HasCompactSupport.of_support_subset_isCompact hKc fun y hy ↦ ?_
  by_contra hnot
  apply hy
  ext v b
  simp only [matrixCLM_apply, zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have h0 : B b a y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hBK b a h)
  simp [h0]

section GeneralDiffSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Order-`d` classical differential symbol `∑_{|α| ≤ d} a_α(x) (iξ)^α` associated to a smooth
multi-indexed operator coefficient family `a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] W)`. -/
def diffOpClassicalSymbol (a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] W))
    (ha : ∀ α, ContDiff ℝ ∞ (a α)) (d : ℕ) :
    ClassicalSymbol n V W (d : ℝ) :=
  ∑ k ∈ (Finset.range (d + 1)).attach,
    ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
      ClassicalSymbol.inclusion (m := (d : ℝ)) (d - k.1)
        (by
          have hk : k.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)
          have hlen : (multiIndexList α.1).length = k.1 := by
            rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]
          rw [hlen, Nat.cast_sub hk]
          ring)
        (ClassicalSymbol.inclusion (m := ((multiIndexList α.1).length : ℝ)) 0 (by simp)
          ((ClassicalSymbol.ofSpatial (a α.1) (ha α.1)).comp
            (classicalDerivSymbol (multiIndexList α.1))))

/-- `diffOpClassicalSymbol` has compact spatial support whenever every coefficient `a α` has
compact support. -/
theorem hasCompactSpatialSupport_diffOpClassicalSymbol
    (a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] W))
    (ha : ∀ α, ContDiff ℝ ∞ (a α)) (hsupp : ∀ α, HasCompactSupport (a α)) (d : ℕ) :
    (diffOpClassicalSymbol a ha d).toSymbol.HasCompactSpatialSupport := by
  refine hasCompactSpatialSupport_sum_classical _ _ fun k _ ↦
    hasCompactSpatialSupport_sum_classical _ _ fun α _ ↦ ?_
  rw [ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_inclusion,
    ClassicalSymbol.toSymbol_comp, ClassicalSymbol.toSymbol_ofSpatial]
  refine ((((Symbol.hasCompactSpatialSupport_ofSpatial_iff _).mpr
    (hsupp α.1)).comp_right _).inclusion _).inclusion _

/-- Full symbol coefficient formula for `diffOpClassicalSymbol`. -/
theorem coefficient_diffOpClassicalSymbol
    (a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] W))
    (ha : ∀ α, ContDiff ℝ ∞ (a α)) (d : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (diffOpClassicalSymbol a ha d).toSymbol.coefficient p =
      ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          (∏ t : Fin (multiIndexList α).length,
            (Complex.I * (⟪p.2, multiIndexDirs α t⟫ : ℂ))) •
            a α p.1 := by
  rw [diffOpClassicalSymbol, coefficient_sum_classical]
  simp_rw [coefficient_sum_classical, ClassicalSymbol.toSymbol_inclusion,
    Symbol.coefficient_inclusion, ClassicalSymbol.toSymbol_comp, Symbol.coefficient_comp,
    ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial,
    coefficient_classicalDerivSymbol, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  rw [← Finset.sum_attach (s := Finset.range (d + 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_attach (s := Finset.piAntidiag Finset.univ k.1)]
  rfl

/-- Exact quantization formula for `diffOpClassicalSymbol` on Schwartz functions. -/
theorem quantizeSchwartzValue_diffOpClassicalSymbol [CompleteSpace V] [CompleteSpace W]
    (a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] W))
    (ha : ∀ α, ContDiff ℝ ∞ (a α)) (d : ℕ)
    (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    quantizeSchwartzValue (diffOpClassicalSymbol a ha d).toSymbol.coefficient u y =
      ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          a α y (∂^{multiIndexDirs α} u y) := by
  let idx : Finset (Σ k : ℕ, Fin n → ℕ) :=
    (Finset.range (d + 1)).sigma fun k ↦
      Finset.piAntidiag (Finset.univ : Finset (Fin n)) k
  have hcoeff : (diffOpClassicalSymbol a ha d).toSymbol.coefficient =
      differentialSymbol idx
        (fun s ↦ multiIndexDirs s.2)
        (fun s ↦ a s.2) := by
    funext p
    rw [coefficient_diffOpClassicalSymbol, differentialSymbol_def, Finset.sum_sigma]
  rw [hcoeff, quantizeSchwartzValue_differentialSymbol, Finset.sum_sigma]

/-- Principal symbol of `diffOpClassicalSymbol` away from `ξ = 0` keeps only degree-`d` terms. -/
theorem coefficient_principal_diffOpClassicalSymbol_of_ne_zero
    (a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] W))
    (ha : ∀ α, ContDiff ℝ ∞ (a α)) (d : ℕ)
    (y : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (diffOpClassicalSymbol a ha d).principal.coefficient (y, ξ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
        (Complex.I ^ d * ∏ j : Fin n, ((ξ.ofLp j : ℝ) : ℂ) ^ (α j)) •
          a α y := by
  rw [diffOpClassicalSymbol, coefficient_principal_sum_classical]
  simp_rw [coefficient_principal_sum_classical]
  have hlt : ∀ k : {x // x ∈ Finset.range (d + 1)}, k.1 ≠ d →
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.1).attach,
        (ClassicalSymbol.inclusion (m := (d : ℝ)) (d - k.1)
          (by
            have hk : k.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)
            have hlen : (multiIndexList α.1).length = k.1 := by
              rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]
            rw [hlen, Nat.cast_sub hk]
            ring)
          (ClassicalSymbol.inclusion (m := ((multiIndexList α.1).length : ℝ)) 0 (by simp)
            ((ClassicalSymbol.ofSpatial (a α.1) (ha α.1)).comp
              (classicalDerivSymbol (multiIndexList α.1))))).principal.coefficient (y, ξ) = 0 := by
    intro k hne
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hk : k.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)) hne
    rw [ClassicalSymbol.coefficient_principal,
      ClassicalSymbol.term_inclusion_of_lt _ _ _ (by omega)]
    rfl
  rw [Finset.sum_eq_single ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩
    (fun k _ hne ↦ hlt k (fun h ↦ hne (Subtype.ext h)))
    (fun h ↦ absurd (Finset.mem_attach _ _) h)]
  rw [← Finset.sum_attach (s := Finset.piAntidiag Finset.univ d)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsumα : ∑ j : Fin n, α.1 j = d := (Finset.mem_piAntidiag.mp α.2).1
  rw [coefficient_principal_inclusion_zero (Nat.sub_self d),
    coefficient_principal_inclusion_zero rfl,
    ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp,
    ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ y hξ,
    coefficient_principal_classicalDerivSymbol_of_ne_zero _ y hξ,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  congr 1
  simpa [multiIndexDirs, hsumα] using prod_multiIndexList_dirs α.1 ξ

end GeneralDiffSymbol

end MatrixDiffSymbols

/-! ### 3. Positivity and Globally Elliptic Even-Order Extensions -/

section EllipticExtensions

/-- Pullback of a nonzero Euclidean covector `ξ ≠ 0` along a local smooth coordinate chart
`(cmap, csymm)` satisfying `cmap ∘ csymm =ᶠ[𝓝 y] id` is a nonzero cotangent covector. -/
theorem covectorPullback_ne_zero_of_chart_inv
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ} {cmap : M → CoordinateSpace n} {csymm : CoordinateSpace n → M}
    {y : CoordinateSpace n}
    (hinv : cmap ∘ csymm =ᶠ[𝓝 y] id)
    (hcs : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) I csymm y)
    (hcm : MDifferentiableAt I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y))
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (innerSL ℝ ξ).comp (mfderiv I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y)) ≠ 0 := by
  intro h0
  have hcomp_id :
      (mfderiv I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y)).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) I csymm y) =
      ContinuousLinearMap.id ℝ (CoordinateSpace n) := by
    have hcomp := (hcm.hasMFDerivAt.comp y hcs.hasMFDerivAt).mfderiv
    have hid := ((hasMFDerivAt_id (I := 𝓘(ℝ, CoordinateSpace n))
      y).congr_of_eventuallyEq hinv).mfderiv
    exact hcomp.symm.trans hid
  have hzero_ξ : inner ℝ ξ ξ = 0 := by
    have h1 := congrArg (fun T ↦ T (mfderiv 𝓘(ℝ, CoordinateSpace n) I csymm y ξ)) h0
    simp only [zero_apply] at h1
    have h2 := congrArg (fun T ↦ T ξ) hcomp_id
    change (mfderiv I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y))
      ((mfderiv 𝓘(ℝ, CoordinateSpace n) I csymm y) ξ) = ξ at h2
    change (innerSL ℝ ξ) ((mfderiv I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y))
      ((mfderiv 𝓘(ℝ, CoordinateSpace n) I csymm y) ξ)) = 0 at h1
    rw [h2] at h1
    exact h1
  exact hξ (inner_self_eq_zero.mp hzero_ξ)

/-- Pointwise Hermitian positivity of the principal symbol of a complexified real-matrix
even-order differential operator matching a strictly positive real fiber operator `σ` in an
orthonormal frame `e` for a symmetric bilinear fiber form `g`. -/
theorem re_inner_principal_matrixDiffOp_pos {n r d : ℕ}
    {Vx : Type*} [AddCommGroup Vx] [Module ℝ Vx]
    (g : Vx → Vx → ℝ)
    (hg_add : ∀ u v w, g (u + v) w = g u w + g v w)
    (hg_smul : ∀ (c : ℝ) u w, g (c • u) w = c * g u w)
    (hg_symm : ∀ u w, g u w = g w u)
    (e : Fin r → Vx)
    (he_orth : ∀ a b : Fin r, g (e a) (e b) = if a = b then 1 else 0)
    (σ : Vx →ₗ[ℝ] Vx)
    (hσ_pos : ∀ w : Vx, w ≠ 0 → 0 < (-1 : ℝ) ^ d * g (σ w) w)
    (B : (Fin n → ℕ) → Fin r → Fin r → CoordinateSpace n → ℝ)
    (hB : ∀ α b a, ContDiff ℝ ∞ (B α b a))
    {y ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hmatch : ∀ b a : Fin r,
      ∑ α ∈ Finset.piAntidiag Finset.univ (d + d),
        (∏ j : Fin n, (ξ.ofLp j) ^ (α j)) * B α b a y = g (e b) (σ (e a)))
    {v : EuclideanSpace ℂ (Fin r)} (hv : v ≠ 0) :
    0 < (inner ℂ v ((diffOpClassicalSymbol (fun α ↦ matrixCLM (B α))
      (fun α ↦ contDiff_matrixCLM _ (hB α)) (d + d)).principal.coefficient (y, ξ) v)).re := by
  have hg_zero_left : ∀ w, g 0 w = 0 := fun w ↦ by
    have h := hg_smul 0 0 w
    simpa using h
  have hg_zero_right : ∀ u, g u 0 = 0 := fun u ↦ by rw [hg_symm, hg_zero_left]
  have hg_add_right : ∀ u v w, g u (v + w) = g u v + g u w := fun u v w ↦ by
    rw [hg_symm, hg_add, hg_symm, hg_symm w u]
  have hg_smul_right : ∀ (c : ℝ) u w, g u (c • w) = c * g u w := fun c u w ↦ by
    rw [hg_symm, hg_smul, hg_symm]
  have hg_sum_left : ∀ (s : Finset (Fin r)) (u : Fin r → Vx) (w : Vx),
      g (∑ k ∈ s, u k) w = ∑ k ∈ s, g (u k) w := by
    intro s u w
    induction s using Finset.induction_on with
    | empty => simp [hg_zero_left]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hg_add, ih]
  have hg_sum_right : ∀ (s : Finset (Fin r)) (u : Vx) (w : Fin r → Vx),
      g u (∑ k ∈ s, w k) = ∑ k ∈ s, g u (w k) := fun s u w ↦ by
    rw [hg_symm, hg_sum_left]
    exact Finset.sum_congr rfl fun k _ ↦ hg_symm _ _
  have hIpow : (Complex.I : ℂ) ^ (d + d) = ((-1 : ℝ) ^ d : ℂ) := by
    rw [← two_mul, pow_mul, Complex.I_sq]
    norm_cast
  have hmat : ∀ b a : Fin r,
      ((diffOpClassicalSymbol (fun α ↦ matrixCLM (B α))
        (fun α ↦ contDiff_matrixCLM _ (hB α)) (d + d)).principal.coefficient (y, ξ)
        (EuclideanSpace.single a (1 : ℂ))).ofLp b =
      (((-1 : ℝ) ^ d * g (σ (e a)) (e b) : ℝ) : ℂ) := by
    intro b a
    rw [coefficient_principal_diffOpClassicalSymbol_of_ne_zero _ _ _ y hξ]
    simp only [sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, matrixCLM_apply, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hIpow]
    have hfact :
        ∑ α ∈ Finset.piAntidiag Finset.univ (d + d),
          (((-1 : ℝ) ^ d : ℂ) *
            ∏ j : Fin n, ((ξ.ofLp j : ℝ) : ℂ) ^ α j) *
            ((B α b a y : ℝ) : ℂ) =
        (((-1 : ℝ) ^ d * ∑ α ∈ Finset.piAntidiag Finset.univ (d + d),
          (∏ j : Fin n, (ξ.ofLp j) ^ α j) * B α b a y : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hfact]
    congr 2
    rw [hmatch b a, hg_symm]
  have hcoord : ∀ b : Fin r,
      ((diffOpClassicalSymbol (fun α ↦ matrixCLM (B α))
        (fun α ↦ contDiff_matrixCLM _ (hB α)) (d + d)).principal.coefficient (y, ξ) v).ofLp b =
        ∑ a : Fin r, (((-1 : ℝ) ^ d * g (σ (e a)) (e b) : ℝ) : ℂ) * v.ofLp a := by
    intro b
    have hv_sum : v = ∑ a : Fin r, v.ofLp a • EuclideanSpace.single a (1 : ℂ) := by
      ext c
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hmat]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  let v_re : Vx := ∑ a : Fin r, (v.ofLp a).re • e a
  let v_im : Vx := ∑ a : Fin r, (v.ofLp a).im • e a
  have hre_eq :
      (inner ℂ v ((diffOpClassicalSymbol (fun α ↦ matrixCLM (B α))
        (fun α ↦ contDiff_matrixCLM _ (hB α)) (d + d)).principal.coefficient (y, ξ) v)).re =
        (-1 : ℝ) ^ d * g (σ v_re) v_re + (-1 : ℝ) ^ d * g (σ v_im) v_im := by
    rw [PiLp.inner_apply, Complex.re_sum]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, hcoord, Finset.sum_mul, Complex.re_sum]
    have hterm : ∀ b a : Fin r,
        (((((-1 : ℝ) ^ d * g (σ (e a)) (e b) : ℝ) : ℂ) * v.ofLp a) * star (v.ofLp b)).re =
        ((-1 : ℝ) ^ d * g (σ (e a)) (e b)) *
          ((v.ofLp a).re * (v.ofLp b).re + (v.ofLp a).im * (v.ofLp b).im) := fun b a ↦ by
      rw [mul_assoc, Complex.re_ofReal_mul]
      simp [Complex.mul_re]
    simp_rw [hterm]
    have hexp : ∀ (w : Vx) (c : Fin r → ℝ), w = ∑ a, c a • e a →
        g (σ w) w = ∑ b, ∑ a, g (σ (e a)) (e b) * (c a * c b) := by
      intro w c hw
      rw [hw, map_sum, hg_sum_left, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, hg_smul, hg_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hg_smul_right]
      ring
    rw [hexp v_re (fun a ↦ (v.ofLp a).re) rfl, hexp v_im (fun a ↦ (v.ofLp a).im) rfl,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hre_eq]
  have hnonneg : ∀ w : Vx, 0 ≤ (-1 : ℝ) ^ d * g (σ w) w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw, hg_zero_right]
    · exact (hσ_pos w hw).le
  have hcoord_zero : ∀ (c : Fin r → ℝ), (∑ a : Fin r, c a • e a) = 0 → ∀ a, c a = 0 := by
    intro c hc a
    have h0 := congrArg (g (e a)) hc
    rw [hg_zero_right, hg_sum_right] at h0
    simp only [hg_smul_right, he_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  by_cases hre0 : v_re = 0
  · have him_ne : v_im ≠ 0 := by
      intro him0
      apply hv
      ext a
      exact Complex.ext (hcoord_zero _ hre0 a) (hcoord_zero _ him0 a)
    linarith [hnonneg v_re, hσ_pos v_im him_ne]
  · linarith [hσ_pos v_re hre0, hnonneg v_im]

/-- Smooth `[0, 1]`-valued cutoff on `CoordinateSpace n` that is identically `1` on a neighborhood
of a closed set `K` and has topological support inside `S`, whenever `K ⊆ interior S`. -/
theorem exists_smooth_cutoff_of_subset_interior {n : ℕ}
    {K S : Set (CoordinateSpace n)} (hK : IsClosed K) (hKS : K ⊆ interior S) :
    ∃ κ : CoordinateSpace n → ℝ,
      ContDiff ℝ ∞ κ ∧
      (∀ y, κ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ K, κ y = 1) ∧
      tsupport κ ⊆ S := by
  obtain ⟨κ, h0, h1, hIcc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, CoordinateSpace n)
    isOpen_interior.isClosed_compl hK
    (Set.disjoint_compl_left_iff_subset.mpr hKS)
  refine ⟨κ, contMDiff_iff_contDiff.mp κ.contMDiff, hIcc, h1, ?_⟩
  intro y hy
  have hyW : y ∈ interior S := by
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((eventually_nhdsSet_iff_forall.mp h0) y hnot)) hy
  exact interior_subset hyW

/-- **Globally elliptic extension** of any even-order smooth differential symbol
`diffOpClassicalSymbol a ha (d + d)` on a finite-dimensional complex inner product space `V`
whose principal symbol has strictly positive Hermitian real part on a set `S` containing a
neighborhood of a closed set `K`. -/
theorem exists_elliptic_extension_of_re_inner_pos {n d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (a : (Fin n → ℕ) → CoordinateSpace n → (V →L[ℂ] V))
    (ha : ∀ α, ContDiff ℝ ∞ (a α))
    {K S : Set (CoordinateSpace n)} (hK : IsClosed K) (hKS : K ⊆ interior S)
    (hpos : ∀ y ∈ S, ∀ {ξ : CoordinateSpace n}, ξ ≠ 0 → ∀ {v : V}, v ≠ 0 →
      0 < (inner ℂ v ((diffOpClassicalSymbol a ha (d + d)).principal.coefficient (y, ξ) v)).re) :
    ∃ a_ext : ClassicalSymbol n V V ((d + d : ℕ) : ℝ),
      a_ext.IsElliptic ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ ξ,
        (diffOpClassicalSymbol a ha (d + d)).toSymbol.coefficient (y, ξ) =
          a_ext.toSymbol.coefficient (y, ξ) := by
  obtain ⟨κ, hκ_sm, hκ_Icc, hκ_one, hκ_ts⟩ := exists_smooth_cutoff_of_subset_interior hK hKS
  have hMκ_sm : ContDiff ℝ ∞ (fun y ↦ ((κ y : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) :=
    (Complex.ofRealCLM.contDiff.comp hκ_sm).smul contDiff_const
  have hM1κ_sm : ContDiff ℝ ∞ (fun y ↦ ((1 - κ y : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hκ_sm)).smul contDiff_const
  let Mκ : ClassicalSymbol n V V 0 := ClassicalSymbol.ofSpatial _ hMκ_sm
  let M1κ : ClassicalSymbol n V V 0 := ClassicalSymbol.ofSpatial _ hM1κ_sm
  let a_ext : ClassicalSymbol n V V ((d + d : ℕ) : ℝ) :=
    ClassicalSymbol.inclusion (m := ((d + d : ℕ) : ℝ)) 0 (by simp)
        (Mκ.comp (diffOpClassicalSymbol a ha (d + d))) +
      ClassicalSymbol.inclusion (m := ((d + d : ℕ) : ℝ)) 0 (by simp)
        (M1κ.comp (euclidLapPow d))
  refine ⟨a_ext, ?_, ?_⟩
  · rw [ClassicalSymbol.isElliptic_iff]
    intro y ξ hξ
    rw [ContinuousLinearMap.isInvertible_iff_bijective]
    have hinj : Function.Injective (a_ext.principal.coefficient (y, ξ)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have hprinc : a_ext.principal.coefficient (y, ξ) =
          ((κ y : ℝ) : ℂ) • (diffOpClassicalSymbol a ha (d + d)).principal.coefficient (y, ξ) +
          (((1 - κ y : ℝ) * ‖ξ‖ ^ (2 * d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
        dsimp only [a_ext]
        rw [ClassicalSymbol.principal_add, HomogeneousSymbol.coefficient_add, Pi.add_apply,
          coefficient_principal_inclusion_zero rfl, coefficient_principal_inclusion_zero rfl,
          ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp,
          ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp]
        dsimp only [Mκ, M1κ]
        rw [ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ y hξ,
          ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ y hξ,
          coefficient_principal_euclidLapPow_of_ne_zero d y hξ]
        simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.id_comp, smul_smul, Complex.ofReal_mul]
        congr 2
        ring
      have hpos_v : 0 < (inner ℂ v (a_ext.principal.coefficient (y, ξ) v)).re := by
        rw [hprinc]
        have hv_re : (inner ℂ v v).re = ‖v‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
          inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hv_re]
        have hξ_pos : 0 < ‖ξ‖ ^ (2 * d) := pow_pos (norm_pos_iff.mpr hξ) _
        have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
        rcases eq_or_lt_of_le (hκ_Icc y).1 with hκ0 | hκ_pos
        · rw [← hκ0]
          have h1 : 0 < (1 - (0 : ℝ)) * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by positivity
          linarith
        · have hy_mem : y ∈ S := hκ_ts (subset_tsupport κ (ne_of_gt hκ_pos))
          have hL_strict := hpos y hy_mem hξ hv0
          have h1κ_nonneg : 0 ≤ 1 - κ y := sub_nonneg.mpr (hκ_Icc y).2
          have hterm1 : 0 < κ y *
              (inner ℂ v
                ((diffOpClassicalSymbol a ha (d + d)).principal.coefficient (y, ξ) v)).re :=
            mul_pos hκ_pos hL_strict
          have hterm2 : 0 ≤ (1 - κ y) * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by positivity
          linarith
      rw [hv, inner_zero_right, Complex.zero_re] at hpos_v
      exact lt_irrefl 0 hpos_v
    exact ⟨hinj,
      (LinearMap.injective_iff_surjective
        (f := (a_ext.principal.coefficient (y, ξ)).toLinearMap)).mp hinj⟩
  · intro x hx
    filter_upwards [(eventually_nhdsSet_iff_forall.mp hκ_one) x hx] with y hy ξ
    simp only [a_ext, ClassicalSymbol.toSymbol_add, Symbol.coefficient_add, Pi.add_apply,
      ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_comp, Symbol.coefficient_comp, Mκ, M1κ,
      ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial, hy, sub_self,
      Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.zero_comp, add_zero]

/-- **Globally elliptic bundle-chart extension**: given any boundaryless smooth manifold `M`,
smooth finite-rank real vector bundle `(F, V)` with a smooth chart `(cmap, csymm)` over a
coordinate region `S`, a symmetric fiber metric `fiberInner` with local orthonormal frame `e`, and
an even-order bundle differential operator `L` of order `2d` with strictly positive principal
symbol `(-1)^d g_x(σ_L(x, ξ) v, v) > 0`, any smooth real matrix representation `B` matching
`bundlePrincipalSymbol L` on `S` admits a globally elliptic classical symbol extension matching
`diffOpClassicalSymbol (fun α ↦ matrixCLM (B α))` near any closed subset `K ⊆ interior S`. -/
theorem exists_elliptic_extension_bundle_chart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {n r d : ℕ}
    {cmap : M → CoordinateSpace n} {csymm : CoordinateSpace n → M}
    (fiberInner : ∀ x : M, V x → V x → ℝ)
    (h_add : ∀ x u v w, fiberInner x (u + v) w = fiberInner x u w + fiberInner x v w)
    (h_smul : ∀ x (c : ℝ) u w, fiberInner x (c • u) w = c * fiberInner x u w)
    (h_symm : ∀ x u w, fiberInner x u w = fiberInner x w u)
    (e : ∀ x : M, Fin r → V x)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (B : (Fin n → ℕ) → Fin r → Fin r → CoordinateSpace n → ℝ)
    (hB : ∀ α b a, ContDiff ℝ ∞ (B α b a))
    {K S : Set (CoordinateSpace n)} (hK : IsClosed K) (hKS : K ⊆ interior S)
    (hinv : ∀ y ∈ S, cmap ∘ csymm =ᶠ[𝓝 y] id)
    (hcs : ∀ y ∈ S, MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) I csymm y)
    (hcm : ∀ y ∈ S, MDifferentiableAt I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y))
    (horth : ∀ y ∈ S, ∀ a b : Fin r,
      fiberInner (csymm y) (e (csymm y) a) (e (csymm y) b) = if a = b then 1 else 0)
    (hmatch : ∀ y ∈ S, ∀ (b a : Fin r) (ξ : CoordinateSpace n),
      ∑ α ∈ Finset.piAntidiag Finset.univ (d + d),
        (∏ j : Fin n, (ξ.ofLp j) ^ (α j)) * B α b a y =
      fiberInner (csymm y) (e (csymm y) b)
        (bundlePrincipalSymbol I F V F V L (csymm y) BoundarylessManifold.isInteriorPoint
          ((innerSL ℝ ξ).comp (mfderiv I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y)))
          (e (csymm y) a))) :
    ∃ a_ext : ClassicalSymbol n (EuclideanSpace ℂ (Fin r))
        (EuclideanSpace ℂ (Fin r)) ((d + d : ℕ) : ℝ),
      a_ext.IsElliptic ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ ξ,
        (diffOpClassicalSymbol (fun α ↦ matrixCLM (B α))
          (fun α ↦ contDiff_matrixCLM _ (hB α)) (d + d)).toSymbol.coefficient (y, ξ) =
          a_ext.toSymbol.coefficient (y, ξ) := by
  refine exists_elliptic_extension_of_re_inner_pos
    (fun α ↦ matrixCLM (B α)) (fun α ↦ contDiff_matrixCLM _ (hB α)) hK hKS ?_
  intro y hy ξ hξ v hv
  have hξM_ne := covectorPullback_ne_zero_of_chart_inv (hinv y hy) (hcs y hy) (hcm y hy) hξ
  exact re_inner_principal_matrixDiffOp_pos (fiberInner (csymm y))
    (h_add (csymm y)) (h_smul (csymm y)) (h_symm (csymm y))
    (e (csymm y)) (horth y hy)
    (bundlePrincipalSymbol I F V F V L (csymm y) BoundarylessManifold.isInteriorPoint
      ((innerSL ℝ ξ).comp (mfderiv I 𝓘(ℝ, CoordinateSpace n) cmap (csymm y))))
    (fun w hw ↦ hL_pos (csymm y) _ w hξM_ne hw)
    B hB hξ (fun b a ↦ hmatch y hy b a ξ) hv

/-- Non-vacuity witness for `exists_elliptic_extension_of_re_inner_pos`: the negative 1D
second-derivative operator `-∂²` on `CoordinateSpace 1` has strictly positive principal symbol
`ξ²` everywhere and admits a globally elliptic extension matching it near `{0}`. -/
private example :
    ∃ a_ext : ClassicalSymbol 1 ℂ ℂ ((1 + 1 : ℕ) : ℝ),
      a_ext.IsElliptic ∧
      ∀ x ∈ ({0} : Set (CoordinateSpace 1)), ∀ᶠ y in 𝓝 x, ∀ ξ,
        (diffOpClassicalSymbol
          (fun α (_ : CoordinateSpace 1) ↦
            if α = fun _ ↦ 2 then -ContinuousLinearMap.id ℂ ℂ else 0)
          (fun _ ↦ contDiff_const) (1 + 1)).toSymbol.coefficient (y, ξ) =
          a_ext.toSymbol.coefficient (y, ξ) := by
  refine exists_elliptic_extension_of_re_inner_pos
    (d := 1)
    (fun α (_ : CoordinateSpace 1) ↦
      if α = fun _ ↦ 2 then -ContinuousLinearMap.id ℂ ℂ else 0)
    (fun _ ↦ contDiff_const)
    isClosed_singleton (by simp : ({0} : Set (CoordinateSpace 1)) ⊆ interior Set.univ) ?_
  intro y _ ξ hξ v hv
  rw [coefficient_principal_diffOpClassicalSymbol_of_ne_zero _ _ _ y hξ]
  have hmem : (fun _ : Fin 1 ↦ 2) ∈
      Finset.piAntidiag (Finset.univ : Finset (Fin 1)) (1 + 1) := by
    simp [Finset.mem_piAntidiag]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ 2)
    (fun α _ hne ↦ by simp [hne])
    (fun h ↦ absurd hmem h)]
  have hI2 : (Complex.I : ℂ) ^ (1 + 1) = -1 := by norm_num [pow_two]
  have hξ0 : ξ.ofLp 0 ≠ 0 := by
    intro h0
    apply hξ
    ext i
    fin_cases i
    exact h0
  simp only [↓reduceIte, hI2, Fin.prod_univ_one, smul_apply, ContinuousLinearMap.id_apply,
    smul_neg, neg_mul, one_mul, neg_smul, neg_neg]
  rw [inner_smul_right]
  have hv_re : (inner ℂ v v).re = ‖v‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
  have hsq : (((ξ.ofLp 0 : ℝ) : ℂ) ^ 2) = (((ξ.ofLp 0) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hsq, Complex.re_ofReal_mul, hv_re]
  exact mul_pos (sq_pos_of_ne_zero hξ0) (sq_pos_of_pos (norm_pos_iff.mpr hv))

end EllipticExtensions

end PaperLib.Geometry.IndexTheory
