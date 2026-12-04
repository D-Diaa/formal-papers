/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Convex.Cone.InnerDual

/-!
# Conjugate-Invariant Hermitian Cones, Ryshkov Polyhedra, and Voronoï Dual Stars

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the real Euclidean geometry of conjugate-invariant archimedean Hermitian forms over a number field
`F` (`hermSubspace`, `fromHerm`, `rankOneHerm`), openness and contractibility of `archCone F N`,
closedness and sublevel boundedness of the Ryshkov polyhedron `ryshkovSet F N`, Carathéodory
closure of `finCone`, geodesic midpoint minimal-vector intersection (`ryshkov_midpoint`), Farkas
cone membership (`cone_of_face`), and the poset `VoronoiFace F N` of open contractible dual stars
`voronoiStar F S`.
-/

public noncomputable section

open Finset Function Matrix Module NumberField Set Submodule
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open scoped BigOperators ComplexOrder Matrix NumberField RealInnerProductSpace

namespace PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

/-! ### 1. Conjugate-Invariant Hermitian Hilbert Space and Rank-One Lattice Forms -/

/-- Equivalence indexing complex embeddings `F →+* ℂ` by `Fin [F : ℚ]`
(`\label{def:vt-rcs-herm}`). -/
@[expose]
def embFinEquiv (F : Type) [Field F] [NumberField F] :
    Fin (Module.finrank ℚ F) ≃ (F →+* ℂ) :=
  (Fintype.equivFinOfCardEq (NumberField.Embeddings.card F ℂ)).symm

/-- Euclidean coordinate embedding of an archimedean matrix family (`\label{def:vt-rcs-herm}`). -/
@[expose]
def toAmb (F : Type) [Field F] [NumberField F] (N : ℕ)
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2) :=
  WithLp.toLp 2 fun p ↦
    if p.2.2.2.val = 0 then (H (embFinEquiv F p.1) p.2.1 p.2.2.1).re
    else (H (embFinEquiv F p.1) p.2.1 p.2.2.1).im

/-- Matrix-family reconstruction from real Euclidean coordinates (`\label{def:vt-rcs-herm}`). -/
@[expose]
def fromAmb (F : Type) [Field F] [NumberField F] (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2)) :
    (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
  fun σ i j ↦ ⟨x.ofLp ((embFinEquiv F).symm σ, i, j, 0), x.ofLp ((embFinEquiv F).symm σ, i, j, 1)⟩

private theorem from_toAmb (F : Type) [Field F] [NumberField F] (N : ℕ)
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    fromAmb F N (toAmb F N H) = H :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦
    Complex.ext (by simp [toAmb, fromAmb, WithLp.ofLp_toLp])
      (by simp [toAmb, fromAmb, WithLp.ofLp_toLp])

private theorem fromAmb_add (F : Type) [Field F] [NumberField F] (N : ℕ)
    (x y : EuclideanSpace ℝ (Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2)) :
    fromAmb F N (x + y) = fromAmb F N x + fromAmb F N y :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦ Complex.ext rfl rfl

private theorem fromAmb_smul (F : Type) [Field F] [NumberField F] (N : ℕ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2)) :
    fromAmb F N (c • x) = c • fromAmb F N x :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦
    Complex.ext (by simp [fromAmb, Complex.real_smul]) (by simp [fromAmb, Complex.real_smul])

/-- Real Euclidean subspace of conjugate-invariant archimedean Hermitian matrix families over a
number field `F` in rank `N` (`\label{def:vt-rcs-herm}`). -/
@[expose]
def hermSubspace (F : Type) [Field F] [NumberField F] (N : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2)) where
  carrier := {x |
    (∀ σ : F →+* ℂ, (fromAmb F N x σ).IsHermitian) ∧
      ∀ σ : F →+* ℂ,
        fromAmb F N x (ComplexEmbedding.conjugate σ) = (fromAmb F N x σ).map star}
  zero_mem' := by
    have hz : fromAmb F N 0 = 0 := funext fun _ ↦ Matrix.ext fun _ _ ↦ Complex.ext rfl rfl
    exact ⟨fun _ ↦ by simp [hz], fun _ ↦ Matrix.ext fun _ _ ↦ by simp [hz]⟩
  add_mem' {x y} hx hy := ⟨fun σ ↦ by simpa [fromAmb_add] using (hx.1 σ).add (hy.1 σ),
    fun σ ↦ Matrix.ext fun i j ↦ by
      simpa [fromAmb_add] using congrArg (fun M ↦ M i j) (congrArg₂ (· + ·) (hx.2 σ) (hy.2 σ))⟩
  smul_mem' c x hx := ⟨fun σ ↦ by
      rw [fromAmb_smul, Matrix.IsHermitian, ← Matrix.ext_iff]
      intro i j
      have hji := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hx.1 σ).eq
      simp only [conjTranspose_apply, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul] at hji ⊢
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hji],
    fun σ ↦ Matrix.ext fun i j ↦ by
      have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hx.2 σ)
      simp only [fromAmb_smul, Pi.smul_apply, Matrix.smul_apply, Matrix.map_apply,
        Complex.real_smul] at hij ⊢
      rw [hij, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]⟩

/-- Matrix-family evaluation on `hermSubspace F N` (`\label{def:vt-rcs-herm}`). -/
@[expose]
def fromHerm {F : Type} [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
  fromAmb F N y.1

/-- Injectivity of `fromHerm` (`\label{prop:vt-rcs-herm}`). -/
theorem fromHerm_inj {F : Type} [Field F] [NumberField F] {N : ℕ} :
    Function.Injective (fromHerm (F := F) (N := N)) := fun x y hxy ↦
  Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun ⟨s, i, j, b⟩ ↦ by
    have hij := congrArg (fun H ↦ H (embFinEquiv F s) i j) hxy
    fin_cases b
    · simpa [fromHerm, fromAmb] using congrArg Complex.re hij
    · simpa [fromHerm, fromAmb] using congrArg Complex.im hij

/-- Additivity of `fromHerm` (`\label{prop:vt-rcs-herm}`). -/
@[simp]
theorem fromHerm_add {F : Type} [Field F] [NumberField F] {N : ℕ}
    (x y : ↥(hermSubspace F N)) :
    fromHerm (x + y) = fromHerm x + fromHerm y :=
  fromAmb_add F N x.1 y.1

/-- Real scalar homogeneity of `fromHerm` (`\label{prop:vt-rcs-herm}`). -/
@[simp]
theorem fromHerm_smul {F : Type} [Field F] [NumberField F] {N : ℕ}
    (c : ℝ) (x : ↥(hermSubspace F N)) :
    fromHerm (c • x) = c • fromHerm x :=
  fromAmb_smul F N c x.1

/-- Finite-sum linearity of `fromHerm` (`\label{prop:vt-rcs-herm}`). -/
theorem fromHerm_sum {F : Type} [Field F] [NumberField F] {N : ℕ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (f : ι → ↥(hermSubspace F N)) :
    fromHerm (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • fromHerm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact funext fun _ ↦ Matrix.ext fun _ _ ↦ Complex.ext rfl rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, fromHerm_add, fromHerm_smul, ih]

/-- Hermitian entry symmetry `star (fromHerm y σ j i) = fromHerm y σ i j`
(`\label{prop:vt-rcs-herm}`). -/
theorem fromHerm_herm {F : Type} [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) (σ : F →+* ℂ) (i j : Fin N) :
    star (fromHerm y σ j i) = fromHerm y σ i j := by
  simpa [fromHerm, fromAmb, conjTranspose_apply] using
    congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (y.2.1 σ).eq

/-- Realization of any conjugate-invariant Hermitian matrix family in `hermSubspace F N`
(`\label{prop:vt-rcs-herm}`). -/
theorem exists_herm_family (F : Type) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (hherm : ∀ σ : F →+* ℂ, (H σ).IsHermitian)
    (hconj : ∀ σ : F →+* ℂ, H (ComplexEmbedding.conjugate σ) = (H σ).map star) :
    ∃ y : ↥(hermSubspace F N), fromHerm y = H := by
  refine ⟨⟨toAmb F N H, ?_⟩, from_toAmb F N H⟩
  change (∀ σ : F →+* ℂ, (fromAmb F N (toAmb F N H) σ).IsHermitian) ∧ _
  rw [from_toAmb]
  exact ⟨hherm, hconj⟩

/-- Real dimension bound `finrank ℝ ↥(hermSubspace F N) ≤ [F : ℚ] * N ^ 2`
(`\label{prop:vt-rcs-herm}`). -/
theorem finrank_herm_le (F : Type) [Field F] [NumberField F] (N : ℕ) :
    Module.finrank ℝ ↥(hermSubspace F N) ≤ Module.finrank ℚ F * N ^ 2 := by
  let proj : ↥(hermSubspace F N) →ₗ[ℝ] ((F →+* ℂ) × Fin N × Fin N → ℝ) :=
    { toFun := fun y p ↦
        if p.2.1.val ≤ p.2.2.val then (fromHerm y p.1 p.2.1 p.2.2).re
        else (fromHerm y p.1 p.2.2 p.2.1).im
      map_add' := fun x y ↦ funext fun p ↦ by
        rw [fromHerm_add]
        dsimp only [Pi.add_apply]
        split_ifs
        all_goals simp [Complex.add_re, Complex.add_im]
      map_smul' := fun c x ↦ funext fun p ↦ by
        rw [fromHerm_smul]
        dsimp only [Pi.smul_apply, smul_eq_mul]
        split_ifs
        all_goals simp [Matrix.smul_apply, Complex.real_smul] }
  have hinj : Function.Injective proj := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz ↦ fromHerm_inj ?_)
    rw [show fromHerm (0 : ↥(hermSubspace F N)) = 0 from
      funext fun _ ↦ Matrix.ext fun _ _ ↦ Complex.ext rfl rfl]
    refine funext fun σ ↦ Matrix.ext fun i j ↦ Complex.ext ?_ ?_
    · by_cases hij : i ≤ j
      · simpa [proj, hij] using congrFun hz (σ, i, j)
      · have hre : (fromHerm z σ j i).re = (fromHerm z σ i j).re := by
          simpa using congrArg Complex.re (fromHerm_herm z σ i j)
        exact hre.symm.trans (by simpa [proj, le_of_not_ge hij] using congrFun hz (σ, j, i))
    · change (fromHerm z σ i j).im = 0
      have him : -(fromHerm z σ j i).im = (fromHerm z σ i j).im := by
        simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im (fromHerm_herm z σ i j)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simpa [proj, not_le_of_gt hlt] using congrFun hz (σ, j, i)
      · linarith
      · linarith [show (fromHerm z σ j i).im = 0 by
          simpa [proj, not_le_of_gt hgt] using congrFun hz (σ, i, j)]
  let _ : FiniteDimensional ℝ ↥(hermSubspace F N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F N)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
    NumberField.Embeddings.card F ℂ, Fintype.card_fin] at hle
  simpa [sq, mul_assoc] using hle

/-- Rank-one conjugate-invariant Hermitian form associated to `v : Fin N → 𝓞 F`
(`\label{def:vt-rcs-herm}`). -/
@[expose]
def rankOneHerm (F : Type) [Field F] [NumberField F] {N : ℕ}
    (v : Fin N → 𝓞 F) : ↥(hermSubspace F N) :=
  ⟨toAmb F N fun σ ↦ Matrix.of fun i j ↦
      σ (algebraMap (𝓞 F) F (v i)) * star (σ (algebraMap (𝓞 F) F (v j))), by
    change (∀ σ : F →+* ℂ, (fromAmb F N _ σ).IsHermitian) ∧ _
    rw [from_toAmb]
    exact ⟨fun _ ↦ by
        rw [Matrix.IsHermitian, ← Matrix.ext_iff]
        exact fun _ _ ↦ by simp [conjTranspose_apply, mul_comm],
      fun _ ↦ Matrix.ext fun _ _ ↦ by simp [ComplexEmbedding.conjugate_coe_eq]⟩⟩

/-- Matrix entry evaluation of `rankOneHerm F v` (`\label{prop:vt-rcs-herm}`). -/
@[simp]
theorem rankOne_eval (F : Type) [Field F] [NumberField F] {N : ℕ}
    (v : Fin N → 𝓞 F) (σ : F →+* ℂ) (i j : Fin N) :
    fromHerm (rankOneHerm F v) σ i j =
      σ (algebraMap (𝓞 F) F (v i)) * star (σ (algebraMap (𝓞 F) F (v j))) := by
  unfold fromHerm rankOneHerm
  dsimp only
  rw [from_toAmb]
  rfl

private theorem inner_amb_eq (F : Type) [Field F] [NumberField F] (N : ℕ)
    (x y : EuclideanSpace ℝ (Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2)) :
    inner ℝ x y = ∑ σ : F →+* ℂ, ∑ i : Fin N, ∑ j : Fin N,
      ((fromAmb F N x σ i j).re * (fromAmb F N y σ i j).re +
        (fromAmb F N x σ i j).im * (fromAmb F N y σ i j).im) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ p : Fin (Module.finrank ℚ F) × Fin N × Fin N × Fin 2, y.ofLp p * x.ofLp p) = _
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (embFinEquiv F).symm]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fromAmb, mul_comm]

/-- Trace inner-product formula `⟪x, y⟫ = ∑ σ, Re(Tr(fromHerm x σ * fromHerm y σ))`
(`\label{prop:vt-rcs-herm}`). -/
theorem inner_eq_trace (F : Type) [Field F] [NumberField F] {N : ℕ}
    (x y : ↥(hermSubspace F N)) :
    inner ℝ x y = ∑ σ : F →+* ℂ, ((fromHerm x σ * fromHerm y σ).trace).re := by
  change inner ℝ x.1 y.1 = _
  rw [inner_amb_eq]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change ((fromHerm x σ i j).re * (fromHerm y σ i j).re +
      (fromHerm x σ i j).im * (fromHerm y σ i j).im) =
    (fromHerm x σ i j * fromHerm y σ j i).re
  rw [(fromHerm_herm y σ j i).symm]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Inner-product duality `⟪rankOneHerm F v, y⟫ = archTraceEval F (fromHerm y) v`
(`\label{prop:vt-rcs-herm}`). -/
theorem inner_rankOne (F : Type) [Field F] [NumberField F] {N : ℕ}
    (v : Fin N → 𝓞 F) (y : ↥(hermSubspace F N)) :
    inner ℝ (rankOneHerm F v) y = archTraceEval F (fromHerm y) v := by
  change inner ℝ (rankOneHerm F v).1 y.1 = ∑ σ : F →+* ℂ,
    (star (fun i ↦ σ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
      (fromHerm y σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F) F (v i)))).re
  rw [inner_amb_eq]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let w : Fin N → ℂ := fun i ↦ σ (algebraMap (𝓞 F) F (v i))
  have hrk : ∀ i j : Fin N, fromAmb F N (rankOneHerm F v).1 σ i j = w i * star (w j) :=
    fun i j ↦ rankOne_eval F v σ i j
  simp only [hrk, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change ((w i * star (w j)).re * (fromHerm y σ i j).re +
      (w i * star (w j)).im * (fromHerm y σ i j).im) =
    (star (w i) * (fromHerm y σ i j * w j)).re
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ### 2. Openness, Coercivity, and Ryshkov Compactness -/

/-- Standard identity Hermitian element in `hermSubspace F N` (`\label{def:vt-rcs-ryshkov}`). -/
@[expose]
def stdHerm (F : Type) [Field F] [NumberField F] (N : ℕ) : ↥(hermSubspace F N) :=
  ⟨toAmb F N (stdArchMetric F N), by
    change (∀ σ : F →+* ℂ, (fromAmb F N _ σ).IsHermitian) ∧ _
    rw [from_toAmb]
    exact ⟨fun σ ↦ ((isArchMetric_stdArchMetric F N).1 σ).1,
      (isArchMetric_stdArchMetric F N).2⟩⟩

/-- Open positive-definite archimedean Hermitian metric cone in `hermSubspace F N`
(`\label{def:vt-rcs-ryshkov}`). -/
@[expose]
def archCone (F : Type) [Field F] [NumberField F] (N : ℕ) : Set ↥(hermSubspace F N) :=
  {y | IsArchMetric F N (fromHerm y)}

/-- Closed Ryshkov polyhedron `{y ∈ archCone F N | 1 ≤ archMin F (fromHerm y)}`
(`\label{def:vt-rcs-ryshkov}`). -/
@[expose]
def ryshkovSet (F : Type) [Field F] [NumberField F] (N : ℕ) : Set ↥(hermSubspace F N) :=
  {y | y ∈ archCone F N ∧ 1 ≤ archMin F (fromHerm y)}

/-- Evaluation `fromHerm (stdHerm F N) = stdArchMetric F N` (`\label{thm:vt-rcs-ryshkov}`). -/
@[simp]
theorem stdHerm_eval (F : Type) [Field F] [NumberField F] (N : ℕ) :
    fromHerm (stdHerm F N) = stdArchMetric F N :=
  from_toAmb F N (stdArchMetric F N)

/-- Membership `stdHerm F N ∈ archCone F N` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem std_mem_cone (F : Type) [Field F] [NumberField F] (N : ℕ) :
    stdHerm F N ∈ archCone F N := by
  change IsArchMetric F N (fromHerm (stdHerm F N))
  rw [stdHerm_eval]
  exact isArchMetric_stdArchMetric F N

/-- Membership `stdHerm F N ∈ ryshkovSet F N` for `1 ≤ N` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem std_mem_ryshkov (F : Type) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    stdHerm F N ∈ ryshkovSet F N := by
  refine ⟨std_mem_cone F N, ?_⟩
  rw [stdHerm_eval, (archMin_stdArchMetric F hN).1]
  exact_mod_cast (Module.finrank_pos : 1 ≤ Module.finrank ℚ F)

private theorem cont_fromHerm (F : Type) [Field F] [NumberField F] {N : ℕ}
    (σ : F →+* ℂ) (i j : Fin N) :
    Continuous fun y : ↥(hermSubspace F N) ↦ fromHerm y σ i j := by
  let _ : FiniteDimensional ℝ ↥(hermSubspace F N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F N)
  exact LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun y ↦ fromHerm y σ i j
       map_add' := fun x y ↦ by simp [fromHerm_add]
       map_smul' := fun c x ↦ by simp [fromHerm_smul, Complex.real_smul] } :
      ↥(hermSubspace F N) →ₗ[ℝ] ℂ)

private theorem quad_im_zero {F : Type} [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) (σ : F →+* ℂ) (u : Fin N → ℂ) :
    (star u ⬝ᵥ (fromHerm y σ *ᵥ u)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fromHerm_herm y σ i j]
  ring

/-- Topological openness of `archCone F N` in `hermSubspace F N` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem archCone_open (F : Type) [Field F] [NumberField F] {N : ℕ} (_hN : 1 ≤ N) :
    IsOpen (archCone F N) := by
  let Sph := Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1
  let _ : CompactSpace ↥Sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let Z : (F →+* ℂ) → Set (↥(hermSubspace F N) × ↥Sph) := fun σ ↦
    {p | (star p.2.1.ofLp ⬝ᵥ (fromHerm p.1 σ *ᵥ p.2.1.ofLp)).re ≤ 0}
  have hZ_cl : ∀ σ : F →+* ℂ, IsClosed (Prod.fst '' Z σ) := fun σ ↦ by
    refine isClosedMap_fst_of_compactSpace (Z σ) (isClosed_le ?_ continuous_const)
    rw [show (fun p : ↥(hermSubspace F N) × ↥Sph ↦
        (star p.2.1.ofLp ⬝ᵥ (fromHerm p.1 σ *ᵥ p.2.1.ofLp)).re) = fun p ↦ ∑ i : Fin N,
          ∑ j : Fin N, (star (p.2.1.ofLp i) * (fromHerm p.1 σ i j * p.2.1.ofLp j)).re from
      funext fun _ ↦ by simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]]
    have hcoord : ∀ k : Fin N, Continuous fun p : ↥(hermSubspace F N) × ↥Sph ↦ p.2.1.ofLp k :=
      fun k ↦ (continuous_apply k).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      Complex.continuous_re.comp ((Complex.continuous_conj.comp (hcoord i)).mul
        (((cont_fromHerm F σ i j).comp continuous_fst).mul (hcoord j)))
  have heq : archCone F N = ⋂ σ : F →+* ℂ, (Prod.fst '' Z σ)ᶜ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_image, Prod.exists]
    refine ⟨fun hy σ ⟨y0, u, huZ, hy0⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · subst y0
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hu_ne : u.1.ofLp ≠ 0 := fun hz ↦ by
        have hn : ‖u.1‖ = 0 := by
          rw [← WithLp.toLp_ofLp 2 u.1, hz]
          simp
        exact zero_ne_one (hn.symm.trans hu_norm)
      have hp := (Complex.lt_def.mp ((hy.1 σ).dotProduct_mulVec_pos hu_ne)).1
      change (star u.1.ofLp ⬝ᵥ (fromHerm y σ *ᵥ u.1.ofLp)).re ≤ 0 at huZ
      linarith [Complex.zero_re ▸ hp]
    · refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos (y.2.1 σ) fun x hx ↦ ?_, y.2.2⟩
      let u0 : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
      have hu0_pos : 0 < ‖u0‖ := norm_pos_iff.mpr fun hz ↦ hx (congrArg WithLp.ofLp hz)
      let u : ↥Sph := ⟨(‖u0‖⁻¹ : ℝ) • u0, by simp [Sph, norm_smul, inv_mul_cancel₀ hu0_pos.ne']⟩
      have hpos_u : 0 < (star u.1.ofLp ⬝ᵥ (fromHerm y σ *ᵥ u.1.ofLp)).re :=
        lt_of_not_ge fun hle ↦ hnot σ ⟨y, u, hle, rfl⟩
      rw [show u.1.ofLp = (((‖u0‖⁻¹ : ℝ) : ℂ) • x) from funext fun _ ↦ by
          simp [u, u0, Complex.real_smul],
        mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
        Complex.re_ofReal_mul] at hpos_u
      refine Complex.lt_def.mpr ⟨?_, (quad_im_zero y σ x).symm⟩
      by_contra hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖u0‖⁻¹) (le_of_not_gt hle)]
  rw [heq]
  exact isOpen_iInter_of_finite fun σ ↦ (hZ_cl σ).isOpen_compl

/-- Positive linear combination stability of `IsArchMetric` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem metric_combo (F : Type) [Field F] {N : ℕ}
    {HA HB : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsArchMetric F N HA) (hB : IsArchMetric F N HB)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IsArchMetric F N (a • HA + b • HB) := by
  have hsc : ∀ (c : ℝ) (M : Matrix (Fin N) (Fin N) ℂ), c • M = (c : ℂ) • M :=
    fun _ _ ↦ Matrix.ext fun _ _ ↦ Complex.real_smul
  refine ⟨fun σ ↦ ?_, fun σ ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hherm : (a • HA σ + b • HB σ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_add, hsc a, hsc b, conjTranspose_smul,
        conjTranspose_smul, (hA.1 σ).1.eq, (hB.1 σ).1.eq]
      simp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    have pA := Complex.lt_def.mp ((hA.1 σ).dotProduct_mulVec_pos hx)
    have pB := Complex.lt_def.mp ((hB.1 σ).dotProduct_mulVec_pos hx)
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, add_mulVec, dotProduct_add, hsc a, hsc b,
      smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, Complex.lt_def]
    simp only [smul_eq_mul, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← pA.2, ← pB.2, mul_zero, add_zero]
    exact ⟨(eq_or_lt_of_le ha).elim (fun ha0 ↦ by simpa [← ha0] using mul_pos (by linarith) pB.1)
      fun ha_pos ↦ add_pos_of_pos_of_nonneg (mul_pos ha_pos pA.1) (mul_nonneg hb pB.1.le), trivial⟩
  · have cA := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hA.2 σ)
    have cB := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hB.2 σ)
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply] at cA cB ⊢
    simp [cA, cB, Complex.real_smul]

/-- Convexity and contractibility of `archCone F N` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem archCone_convex (F : Type) [Field F] [NumberField F] (N : ℕ) :
    Convex ℝ (archCone F N) ∧ ContractibleSpace ↥(archCone F N) := by
  have hconv : Convex ℝ (archCone F N) := fun x hx y hy a b ha hb hab ↦ by
    change IsArchMetric F N (fromHerm (a • x + b • y))
    rw [fromHerm_add, fromHerm_smul, fromHerm_smul]
    exact metric_combo F hx hy ha hb (by linarith)
  exact ⟨hconv, hconv.contractibleSpace ⟨stdHerm F N, std_mem_cone F N⟩⟩

/-- Strict positivity of `⟪q, y⟫` for `q, y ∈ archCone F N` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem inner_cone_pos (F : Type) [Field F] [NumberField F] {N : ℕ}
    {q y : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) (hy : y ∈ archCone F N) :
    0 ≤ inner ℝ q y ∧ (1 ≤ N → 0 < inner ℝ q y) := by
  have hterm : ∀ σ : F →+* ℂ, (0 ≤ ((fromHerm q σ * fromHerm y σ).trace).re) ∧
      (1 ≤ N → 0 < ((fromHerm q σ * fromHerm y σ).trace).re) := fun σ ↦ by
    let U : Matrix (Fin N) (Fin N) ℂ := ↑(hy.1 σ).1.eigenvectorUnitary
    let d : Fin N → ℝ := (hy.1 σ).1.eigenvalues
    have hUU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self (hy.1 σ).1.eigenvectorUnitary
    have htr : ((fromHerm q σ * fromHerm y σ).trace).re =
        ∑ k : Fin N, (star (U.col k) ⬝ᵥ (fromHerm q σ *ᵥ U.col k)).re * d k := by
      have hspec : fromHerm y σ = U * Matrix.diagonal (Complex.ofReal ∘ d) * Uᴴ := by
        simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          (hy.1 σ).1.spectral_theorem
      rw [hspec, show fromHerm q σ * (U * Matrix.diagonal (Complex.ofReal ∘ d) * Uᴴ) =
          (fromHerm q σ * U * Matrix.diagonal (Complex.ofReal ∘ d)) * Uᴴ by
            simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (Uᴴ * fromHerm q σ * U) k k = star (U.col k) ⬝ᵥ (fromHerm q σ *ᵥ U.col k) by
        rw [Matrix.mul_assoc]
        simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum]]
      simp
    have hcol_pos : ∀ k : Fin N,
        0 < (star (U.col k) ⬝ᵥ (fromHerm q σ *ᵥ U.col k)).re * d k := fun k ↦
      mul_pos ((Complex.lt_def.mp ((hq.1 σ).dotProduct_mulVec_pos fun hz ↦ one_ne_zero <|
        (show (Uᴴ * U) k k = 1 by rw [hUU, Matrix.one_apply_eq]).symm.trans
          (by simp [Matrix.mul_apply, show ∀ i, U i k = 0 from fun i ↦ congrFun hz i]))).1)
        ((hy.1 σ).eigenvalues_pos k)
    rw [htr]
    exact ⟨Finset.sum_nonneg fun k _ ↦ (hcol_pos k).le, fun hN ↦
      lt_of_lt_of_le (hcol_pos ⟨0, hN⟩)
        (Finset.single_le_sum (fun k _ ↦ (hcol_pos k).le) (Finset.mem_univ (⟨0, hN⟩ : Fin N)))⟩
  rw [inner_eq_trace]
  obtain ⟨σz⟩ := (inferInstance : Nonempty (F →+* ℂ))
  exact ⟨Finset.sum_nonneg fun σ _ ↦ (hterm σ).1, fun hN ↦
    lt_of_lt_of_le ((hterm σz).2 hN)
      (Finset.single_le_sum (fun σ _ ↦ (hterm σ).1) (Finset.mem_univ σz))⟩

/-- Topological closedness of `ryshkovSet F N` (`\label{thm:vt-rcs-ryshkov}`). -/
theorem ryshkovSet_closed (F : Type) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    IsClosed (ryshkovSet F N) := by
  let m : ℕ := Module.finrank ℚ F * N
  let bigC : ℝ := (m : ℝ) ^ m * ((NumberField.discr F).natAbs : ℝ) ^ N
  have hbigC_pos : 0 < bigC := mul_pos
    (pow_pos (Nat.cast_pos.mpr (Nat.mul_pos Module.finrank_pos hN)) m)
    (pow_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))) N)
  let SA : Set ↥(hermSubspace F N) :=
    ⋂ (σ : F →+* ℂ) (u : Fin N → ℂ), {y | 0 ≤ (star u ⬝ᵥ (fromHerm y σ *ᵥ u)).re}
  let SB : Set ↥(hermSubspace F N) := {y | bigC⁻¹ ≤ archDetProd F (fromHerm y)}
  let SC : Set ↥(hermSubspace F N) :=
    ⋂ (v : {v : Fin N → 𝓞 F // v ≠ 0}), {y | 1 ≤ inner ℝ (rankOneHerm F v.1) y}
  have heq : ryshkovSet F N = SA ∩ (SB ∩ SC) := by
    ext y
    refine ⟨fun ⟨hy_cone, hy_min⟩ ↦
      ⟨Set.mem_iInter₂.mpr fun σ u ↦
        if hu : u = 0 then by simp [hu]
        else (Complex.lt_def.mp ((hy_cone.1 σ).dotProduct_mulVec_pos hu)).1.le,
       (inv_le_iff_one_le_mul₀' hbigC_pos).mpr <| by
         rw [show bigC * archDetProd F (fromHerm y) = (m : ℝ) ^ m *
           (((NumberField.discr F).natAbs : ℝ) ^ N * archDetProd F (fromHerm y)) from mul_assoc ..]
         exact (one_le_pow₀ hy_min).trans (archMin_pow_le_discr_mul_det F hN hy_cone),
       Set.mem_iInter.mpr fun v ↦ by
         change 1 ≤ inner ℝ (rankOneHerm F v.1) y
         rw [inner_rankOne]
         exact hy_min.trans (archMin_le_archTraceEval F hy_cone v.2)⟩,
     fun ⟨hA, hB, hC⟩ ↦ ?_⟩
    have hy_cone : y ∈ archCone F N := ⟨fun σ ↦ by
      have hpsd : (fromHerm y σ).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨y.2.1 σ, fun u ↦ Complex.le_def.mpr
          ⟨Set.mem_iInter₂.mp hA σ u, (quad_im_zero y σ u).symm⟩⟩
      refine hpsd.posDef_iff_det_ne_zero.mpr fun hz ↦ lt_irrefl (0 : ℝ) ?_
      have hdet_pos : 0 < ∏ τ : F →+* ℂ, ((fromHerm y τ).det).re :=
        lt_of_lt_of_le (inv_pos.mpr hbigC_pos) hB
      rwa [Finset.prod_eq_zero (Finset.mem_univ σ) (by simp [hz])] at hdet_pos, y.2.2⟩
    obtain ⟨_, ⟨vz, hvz⟩, _⟩ := archMin_pos_and_finite F hN hy_cone
    have hvz_ge : 1 ≤ inner ℝ (rankOneHerm F vz) y := Set.mem_iInter.mp hC ⟨vz, hvz.1⟩
    exact ⟨hy_cone, by rwa [inner_rankOne, hvz.2] at hvz_ge⟩
  rw [heq]
  have hclA : IsClosed SA := isClosed_iInter fun σ ↦ isClosed_iInter fun u ↦ by
    have hquad : (fun y : ↥(hermSubspace F N) ↦ (star u ⬝ᵥ (fromHerm y σ *ᵥ u)).re) =
        fun y ↦ ∑ i : Fin N, ∑ j : Fin N, (star (u i) * (fromHerm y σ i j * u j)).re :=
      funext fun _ ↦ by simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
    refine isClosed_le continuous_const ?_
    rw [hquad]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ Complex.continuous_re.comp
        (continuous_const.mul ((cont_fromHerm F σ i j).mul continuous_const))
  have hdet : Continuous fun y : ↥(hermSubspace F N) ↦ archDetProd F (fromHerm y) := by
    change Continuous fun y : ↥(hermSubspace F N) ↦ ∏ σ : F →+* ℂ, ((fromHerm y σ).det).re
    refine continuous_finsetProd Finset.univ fun σ _ ↦ Complex.continuous_re.comp ?_
    rw [show (fun y : ↥(hermSubspace F N) ↦ (fromHerm y σ).det) = fun y ↦
      ∑ p : Equiv.Perm (Fin N), ((Equiv.Perm.sign p : ℤ) : ℂ) * ∏ i : Fin N, fromHerm y σ (p i) i
        from funext fun _ ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
    exact continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ cont_fromHerm F σ (p i) i)
  exact hclA.inter ((isClosed_le continuous_const hdet).inter
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)))

/-- Uniform positive `stdHerm` margin under any nonempty compact subset of `archCone F N`
(`\label{thm:vt-rcs-ryshkov}`). -/
theorem cone_margin_pos (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {K : Set ↥(hermSubspace F N)} (hK : IsCompact K)
    (hK_sub : K ⊆ archCone F N) (_hKne : K.Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, q - ε • stdHerm F N ∈ archCone F N := by
  suffices h : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K ∩ K, q - ε • stdHerm F N ∈ archCone F N by
    simpa only [Set.inter_self] using h
  refine IsCompact.induction_on (p := fun S ↦ ∃ ε : ℝ, 0 < ε ∧
      ∀ q ∈ S ∩ K, q - ε • stdHerm F N ∈ archCone F N) hK ⟨1, zero_lt_one, by simp⟩
    (fun _ _ hst ⟨ε, hε, ht⟩ ↦ ⟨ε, hε, fun q hq ↦ ht q ⟨hst hq.1, hq.2⟩⟩)
    (fun s t ⟨ε₁, h₁, hs⟩ ⟨ε₂, h₂, ht⟩ ↦ ?_) fun q hq ↦ ?_
  · have shrink : ∀ {δ : ℝ}, 0 < δ → min ε₁ ε₂ ≤ δ → ∀ p ∈ archCone F N,
        p - δ • stdHerm F N ∈ archCone F N → p - min ε₁ ε₂ • stdHerm F N ∈ archCone F N :=
      fun {δ} hδ hle p hpc hpd ↦ by
        have hc : p - min ε₁ ε₂ • stdHerm F N =
            (1 - min ε₁ ε₂ / δ) • p + (min ε₁ ε₂ / δ) • (p - δ • stdHerm F N) := by
          rw [sub_smul, one_smul, smul_sub, smul_smul, div_mul_cancel₀ _ hδ.ne']
          abel
        exact hc ▸ (archCone_convex F N).1 hpc hpd (sub_nonneg.mpr ((div_le_one hδ).mpr hle))
          (div_nonneg (lt_min h₁ h₂).le hδ.le) (by ring)
    exact ⟨min ε₁ ε₂, lt_min h₁ h₂, fun p hp ↦ hp.1.elim
      (fun hps ↦ shrink h₁ (min_le_left _ _) p (hK_sub hp.2) (hs p ⟨hps, hp.2⟩))
      (fun hpt ↦ shrink h₂ (min_le_right _ _) p (hK_sub hp.2) (ht p ⟨hpt, hp.2⟩))⟩
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      ((archCone_open F hN).preimage (continuous_snd.sub (continuous_fst.smul continuous_const)))
      ((0 : ℝ), q) (by simpa using hK_sub hq)
    refine ⟨Metric.ball q (r / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds q (half_pos hr_pos)), r / 2, half_pos hr_pos, fun p hp ↦ ?_⟩
    refine @hr_sub ((r / 2 : ℝ), p) (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq, abs_of_pos hr_pos] using half_lt_self hr_pos)
      (lt_trans (Metric.mem_ball.mp hp.1) (half_lt_self hr_pos))

/-- Boundedness of uniform compact-cone Ryshkov sublevels (`\label{thm:vt-rcs-ryshkov}`). -/
theorem ryshkov_sublevel_bdd (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {K : Set ↥(hermSubspace F N)} (hK : IsCompact K)
    (hK_sub : K ⊆ archCone F N) (M : ℝ) :
    Bornology.IsBounded {y | y ∈ ryshkovSet F N ∧ ∃ q ∈ K, inner ℝ q y ≤ M} := by
  by_cases hKne : K.Nonempty
  · obtain ⟨ε, hε_pos, hε_cone⟩ := cone_margin_pos F hN hK hK_sub hKne
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp (archCone_open F hN) (stdHerm F N) (std_mem_cone F N)
    have hrad_pos : 0 < r / 2 := half_pos hr_pos
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(r / 2)⁻¹ * (ε⁻¹ * max M 0), fun y ⟨hy_rysh, q, hqK, hqM⟩ ↦ ?_⟩
    have hnn := (inner_cone_pos F (hε_cone q hqK) hy_rysh.1).1
    rw [inner_sub_left, real_inner_smul_left (stdHerm F N) y ε] at hnn
    have htr_le : inner ℝ (stdHerm F N) y ≤ ε⁻¹ * max M 0 :=
      (le_inv_mul_iff₀' hε_pos).mpr (by linarith [hnn, hqM, le_max_left M 0])
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]
      positivity
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hz_cone : stdHerm F N - ((r / 2) / ‖y‖) • y ∈ archCone F N := hr_ball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hrad_pos hy_pos), div_mul_cancel₀ _ hy_pos.ne']
        exact half_lt_self hr_pos)
      have hz_nn := (inner_cone_pos F hz_cone hy_rysh.1).1
      rw [inner_sub_left, real_inner_smul_left y y ((r / 2) / ‖y‖), real_inner_self_eq_norm_sq,
        sq, ← mul_assoc, div_mul_cancel₀ _ hy_pos.ne'] at hz_nn
      exact (le_inv_mul_iff₀' hrad_pos).mpr (by linarith)
  · simp [Set.not_nonempty_iff_eq_empty.mp hKne]

/-! ### 3. Polyhedral Cones and Geodesic Midpoint Minimal Sets -/

/-- Nonnegative convex cone in `hermSubspace F N` generated by `A` (`\label{def:vt-rcs-cone}`). -/
@[expose]
def finCone {F : Type} [Field F] [NumberField F] {N : ℕ}
    (A : Finset ↥(hermSubspace F N)) : Set ↥(hermSubspace F N) :=
  {q | ∃ c : ↥(hermSubspace F N) → ℝ, (∀ a ∈ A, 0 ≤ c a) ∧ q = ∑ a ∈ A, c a • a}

/-- Inclusion monotonicity of `finCone` (`\label{thm:vt-rcs-cone}`). -/
theorem finCone_mono {F : Type} [Field F] [NumberField F] {N : ℕ}
    {A B : Finset ↥(hermSubspace F N)} (hAB : A ⊆ B) :
    finCone A ⊆ finCone B := by
  classical
  rintro q ⟨c, hc_nn, rfl⟩
  refine ⟨fun x ↦ if x ∈ A then c x else 0, fun x _ ↦ ?_,
    (Finset.sum_congr rfl fun x hxA ↦ by simp [hxA]).trans
      (Finset.sum_subset hAB fun x _ hxA ↦ by simp [hxA])⟩
  by_cases hx : x ∈ A
  · simp [hx, hc_nn x hx]
  · simp [hx]

/-- Convexity of `finCone A` (`\label{thm:vt-rcs-cone}`). -/
theorem finCone_convex {F : Type} [Field F] [NumberField F] {N : ℕ}
    (A : Finset ↥(hermSubspace F N)) :
    Convex ℝ (finCone A) := by
  rintro p ⟨cp, hcp, rfl⟩ q ⟨cq, hcq, rfl⟩ s t hs ht _
  refine ⟨fun a ↦ s * cp a + t * cq a,
    fun a ha ↦ add_nonneg (mul_nonneg hs (hcp a ha)) (mul_nonneg ht (hcq a ha)), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [add_smul, smul_smul, smul_smul]

/-- Carathéodory linear-independence shrinking inside `finCone A` (`\label{thm:vt-rcs-cone}`). -/
theorem cone_linIndep {F : Type} [Field F] [NumberField F] {N : ℕ}
    (A : Finset ↥(hermSubspace F N)) {q : ↥(hermSubspace F N)} (hq : q ∈ finCone A) :
    ∃ B ⊆ A, LinearIndependent ℝ (Subtype.val : ↥B → ↥(hermSubspace F N)) ∧
      ∃ c : ↥(hermSubspace F N) → ℝ, (∀ b ∈ B, 0 < c b) ∧ q = ∑ b ∈ B, c b • b := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    obtain ⟨c, hc_nn, hq_eq⟩ := hq
    by_cases hex0 : ∃ a ∈ A, c a = 0
    · obtain ⟨az, hazA, hcz⟩ := hex0
      obtain ⟨B, hBA, hli, c', hc'_pos, hq'⟩ := ih (A.erase az) (Finset.erase_ssubset hazA)
        ⟨c, fun a ha ↦ hc_nn a (Finset.mem_of_mem_erase ha), by
          rw [hq_eq, ← Finset.add_sum_erase A (fun a ↦ c a • a) hazA, hcz, zero_smul, zero_add]⟩
      exact ⟨B, hBA.trans (Finset.erase_subset az A), hli, c', hc'_pos, hq'⟩
    · push Not at hex0
      have hc_pos : ∀ a ∈ A, 0 < c a := fun a ha ↦ lt_of_le_of_ne (hc_nn a ha) (Ne.symm (hex0 a ha))
      by_cases hli : LinearIndependent ℝ (Subtype.val : ↥A → ↥(hermSubspace F N))
      · exact ⟨A, Finset.Subset.rfl, hli, c, hc_pos, hq_eq⟩
      · obtain ⟨g0, hg0_sum, az, haz_ne⟩ := Fintype.not_linearIndependent_iff.mp hli
        let g : ↥A → ℝ := if 0 < g0 az then g0 else -g0
        have hg_sum : ∑ a : ↥A, g a • a.1 = 0 := by
          dsimp only [g]
          split_ifs
          · exact hg0_sum
          · simpa only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] using hg0_sum
        have hgaz : 0 < g az := by
          dsimp only [g]
          split_ifs with hp
          · exact hp
          · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) haz_ne)
        let P : Finset ↥A := Finset.univ.filter fun a ↦ 0 < g a
        obtain ⟨am, hamP, ham_min⟩ := Finset.exists_min_image P (fun a ↦ c a.1 / g a)
          ⟨az, Finset.mem_filter.mpr ⟨Finset.mem_univ az, hgaz⟩⟩
        have hgam : 0 < g am := (Finset.mem_filter.mp hamP).2
        let t : ℝ := c am.1 / g am
        have ht_pos : 0 < t := div_pos (hc_pos am.1 am.2) hgam
        let gExt : ↥(hermSubspace F N) → ℝ := fun x ↦ if hx : x ∈ A then g ⟨x, hx⟩ else 0
        let cNew : ↥(hermSubspace F N) → ℝ := fun x ↦ c x - t * gExt x
        have hcNew_nn : ∀ x ∈ A, 0 ≤ cNew x := fun x hx ↦ by
          dsimp only [cNew, gExt]
          simp only [hx, ↓reduceDIte]
          by_cases hgx : 0 < g ⟨x, hx⟩
          · linarith [(le_div_iff₀ hgx).mp
              (ham_min ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩))]
          · linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hgx), hc_nn x hx]
        have hq_new : q = ∑ x ∈ A, cNew x • x := by
          have hgExt_sum : ∑ x ∈ A, gExt x • x = 0 := by
            rw [← Finset.sum_coe_sort A (fun x ↦ gExt x • x)]
            exact (Finset.sum_congr rfl fun a _ ↦ by simp [gExt, a.2]).trans hg_sum
          have hexp : ∑ x ∈ A, cNew x • x = (∑ x ∈ A, c x • x) - t • ∑ x ∈ A, gExt x • x := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [sub_smul, mul_smul]
          rw [hexp, hgExt_sum, smul_zero, sub_zero, ← hq_eq]
        obtain ⟨B, hBA, hliB, c', hc'_pos, hq'⟩ := ih (A.erase am.1) (Finset.erase_ssubset am.2)
          ⟨cNew, fun x hx ↦ hcNew_nn x (Finset.mem_of_mem_erase hx), by
            rw [hq_new, ← Finset.add_sum_erase A (fun x ↦ cNew x • x) am.2,
              show cNew am.1 = 0 by simp [cNew, gExt, t, am.2, div_mul_cancel₀ _ hgam.ne'],
              zero_smul, zero_add]⟩
        exact ⟨B, hBA.trans (Finset.erase_subset am.1 A), hliB, c', hc'_pos, hq'⟩

/-- Topological closedness of finitely generated cones `finCone A` (`\label{thm:vt-rcs-cone}`). -/
theorem finCone_closed {F : Type} [Field F] [NumberField F] {N : ℕ}
    (A : Finset ↥(hermSubspace F N)) :
    IsClosed (finCone A) := by
  classical
  let LIfam : Finset (Finset ↥(hermSubspace F N)) :=
    A.powerset.filter fun B ↦ LinearIndependent ℝ (Subtype.val : ↥B → ↥(hermSubspace F N))
  have hunion : finCone A = ⋃ B ∈ LIfam, finCone B := Set.ext fun q ↦ by
    simp only [Set.mem_iUnion]
    exact ⟨fun hq ↦ let ⟨B, hBA, hli, c, hc_pos, hq_eq⟩ := cone_linIndep A hq
        ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hli⟩,
          c, fun b hb ↦ (hc_pos b hb).le, hq_eq⟩,
      fun ⟨B, hB, hqB⟩ ↦ finCone_mono (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) hqB⟩
  rw [hunion]
  refine LIfam.finite_toSet.isClosed_biUnion fun B hB ↦ ?_
  have hli := (Finset.mem_filter.mp hB).2
  let W : Submodule ℝ ↥(hermSubspace F N) :=
    Submodule.span ℝ (Set.range (Subtype.val : ↥B → ↥(hermSubspace F N)))
  let _ : FiniteDimensional ℝ ↥(hermSubspace F N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F N)
  let _ : FiniteDimensional ℝ ↥W := FiniteDimensional.finiteDimensional_submodule W
  let bas : Module.Basis ↥B ℝ ↥W := Module.Basis.span hli
  let hcont := LinearMap.continuous_of_finiteDimensional bas.equivFun.toLinearMap
  let QW : Set ↥W := ⋂ b : ↥B, {w : ↥W | 0 ≤ bas.equivFun w b}
  have himg_eq : (Subtype.val : ↥W → ↥(hermSubspace F N)) '' QW = finCone B := by
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun x ↦ if hx : x ∈ B then bas.equivFun w ⟨x, hx⟩ else 0,
        fun x hx ↦ by simpa [hx] using Set.mem_iInter.mp hw ⟨x, hx⟩, ?_⟩
      have hval := congrArg (Subtype.val : ↥W → ↥(hermSubspace F N)) (bas.sum_equivFun w).symm
      rw [Submodule.coe_sum] at hval
      rw [hval, ← Finset.sum_coe_sort B]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp only [b.2, ↓reduceDIte, Submodule.coe_smul_of_tower]
        exact congrArg (bas.equivFun w b • ·)
          (congrArg Subtype.val (Module.Basis.span_apply hli b))
    · rintro ⟨c, hc_nn, rfl⟩
      refine ⟨bas.equivFun.symm fun b : ↥B ↦ c b.1, Set.mem_iInter.mpr fun b ↦ ?_, ?_⟩
      · change 0 ≤ bas.equivFun (bas.equivFun.symm fun a : ↥B ↦ c a.1) b
        rw [LinearEquiv.apply_symm_apply]
        exact hc_nn b.1 b.2
      · rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, ← Finset.sum_coe_sort B]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [Submodule.coe_smul_of_tower]
          exact congrArg (c b.1 • ·) (congrArg Subtype.val (Module.Basis.span_apply hli b))
  rw [← himg_eq]
  exact W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap QW
    (isClosed_iInter fun b ↦ isClosed_le continuous_const ((continuous_apply b).comp hcont))

private def blockMat (F : Type) [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) :
    Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℂ :=
  Matrix.of fun α β ↦
    let p := finProdFinEquiv.symm α
    let q := finProdFinEquiv.symm β
    if p.1 = q.1 then fromHerm y (embFinEquiv F p.1) p.2 q.2 else 0

private def blockVec (F : Type) [Field F] [NumberField F] {N : ℕ}
    (v : Fin N → 𝓞 F) : Fin (Module.finrank ℚ F * N) → ℂ :=
  fun α ↦ embFinEquiv F (finProdFinEquiv.symm α).1
    (algebraMap (𝓞 F) F (v (finProdFinEquiv.symm α).2))

private theorem blockMat_quad (F : Type) [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) (u : Fin (Module.finrank ℚ F * N) → ℂ) :
    hermQuad (blockMat F y) u =
      ∑ s : Fin (Module.finrank ℚ F),
        (star (fun i ↦ u (finProdFinEquiv (s, i))) ⬝ᵥ
          (fromHerm y (embFinEquiv F s) *ᵥ fun i ↦ u (finProdFinEquiv (s, i)))).re := by
  change (star u ⬝ᵥ (blockMat F y *ᵥ u)).re = _
  simp only [dotProduct, mulVec]
  rw [Complex.re_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [Pi.star_apply]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [blockMat, Matrix.of_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp
  · exact fun s' _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [blockMat, Matrix.of_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [Ne.symm hne]
  · exact fun hm ↦ absurd (Finset.mem_univ s) hm

private theorem blockQuad_eq (F : Type) [Field F] [NumberField F] {N : ℕ}
    (y : ↥(hermSubspace F N)) (v : Fin N → 𝓞 F) :
    hermQuad (blockMat F y) (blockVec F v) = inner ℝ (rankOneHerm F v) y := by
  rw [blockMat_quad, inner_rankOne]
  change _ = ∑ σ : F →+* ℂ, (star (fun i ↦ σ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
    (fromHerm y σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F) F (v i)))).re
  rw [← Equiv.sum_comp (embFinEquiv F)]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [blockVec, Equiv.symm_apply_apply]

private theorem block_posHerm (F : Type) [Field F] [NumberField F] {N : ℕ}
    {y : ↥(hermSubspace F N)} (hy : y ∈ archCone F N) :
    PosHerm (blockMat F y) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    intro α β
    let p := finProdFinEquiv.symm α
    let q := finProdFinEquiv.symm β
    change star (if q.1 = p.1 then fromHerm y (embFinEquiv F q.1) q.2 p.2 else 0) =
      if p.1 = q.1 then fromHerm y (embFinEquiv F p.1) p.2 q.2 else 0
    by_cases hpq : q.1 = p.1
    · simp [hpq, fromHerm_herm y (embFinEquiv F p.1) p.2 q.2]
    · simp [hpq, show p.1 ≠ q.1 from fun h ↦ hpq h.symm]
  · rw [blockMat_quad]
    obtain ⟨α, hα⟩ := Function.ne_iff.mp hu
    let sz := (finProdFinEquiv.symm α).1
    have husz_ne : (fun i ↦ u (finProdFinEquiv (sz, i))) ≠ 0 := fun hz ↦ hα (by
      have h0 := congrFun hz (finProdFinEquiv.symm α).2
      rwa [finProdFinEquiv.apply_symm_apply α] at h0)
    have hnn : ∀ s : Fin (Module.finrank ℚ F),
        0 ≤ (star (fun i ↦ u (finProdFinEquiv (s, i))) ⬝ᵥ
          (fromHerm y (embFinEquiv F s) *ᵥ fun i ↦ u (finProdFinEquiv (s, i)))).re := fun s ↦
      if hus : (fun i ↦ u (finProdFinEquiv (s, i))) = 0 then by simp [hus]
      else (Complex.lt_def.mp ((hy.1 (embFinEquiv F s)).dotProduct_mulVec_pos hus)).1.le
    exact lt_of_lt_of_le
      ((Complex.lt_def.mp ((hy.1 (embFinEquiv F sz)).dotProduct_mulVec_pos husz_ne)).1)
      (Finset.single_le_sum (fun s _ ↦ hnn s) (Finset.mem_univ sz))

/-- Midpoint convexity of `ryshkovSet F N` and intersection law for unit-norm minimal vectors
(`\label{thm:vt-rcs-midpoint}`). -/
theorem ryshkov_midpoint (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N)
    {yA yB : ↥(hermSubspace F N)} (hyA : yA ∈ ryshkovSet F N) (hyB : yB ∈ ryshkovSet F N) :
    (1 / 2 : ℝ) • yA + (1 / 2 : ℝ) • yB ∈ ryshkovSet F N ∧
      ∀ v : Fin N → 𝓞 F, v ≠ 0 →
        (inner ℝ (rankOneHerm F v) ((1 / 2 : ℝ) • yA + (1 / 2 : ℝ) • yB) = 1 ↔
          inner ℝ (rankOneHerm F v) yA = 1 ∧ inner ℝ (rankOneHerm F v) yB = 1) := by
  let U : Set (Fin (Module.finrank ℚ F * N) → ℂ) :=
    Set.range fun v : {v : Fin N → 𝓞 F // v ≠ 0} ↦ blockVec F v.1
  have hmid := convex_hermMins (blockMat F yA) (blockMat F yB) U
    (block_posHerm F hyA.1) (block_posHerm F hyB.1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by
      rintro _ ⟨v, rfl⟩
      rw [blockQuad_eq, inner_rankOne]
      exact hyA.2.trans (archMin_le_archTraceEval F hyA.1 v.2))
    (by
      rintro _ ⟨v, rfl⟩
      rw [blockQuad_eq, inner_rankOne]
      exact hyB.2.trans (archMin_le_archTraceEval F hyB.1 v.2))
  have hbm_lin : blockMat F ((1 / 2 : ℝ) • yA + (1 / 2 : ℝ) • yB) =
      (1 - (1 / 2 : ℝ)) • blockMat F yA + (1 / 2 : ℝ) • blockMat F yB := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    refine Matrix.ext fun α β ↦ ?_
    simp only [blockMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      fromHerm_add, fromHerm_smul, Pi.add_apply, Pi.smul_apply]
    split_ifs
    · rfl
    · simp
  have hcone_mid : (1 / 2 : ℝ) • yA + (1 / 2 : ℝ) • yB ∈ archCone F N :=
    (archCone_convex F N).1 hyA.1 hyB.1 (by norm_num) (by norm_num) (by ring)
  refine ⟨⟨hcone_mid, ?_⟩, fun v hv ↦ ?_⟩
  · obtain ⟨_, ⟨vz, hvz⟩, _⟩ := archMin_pos_and_finite F hN hcone_mid
    rw [← hvz.2, ← inner_rankOne, ← blockQuad_eq, hbm_lin]
    exact hmid.2.1 (blockVec F vz) ⟨⟨vz, hvz.1⟩, rfl⟩
  · have huU : blockVec F v ∈ U := ⟨⟨v, hv⟩, rfl⟩
    have hm_iff := Set.ext_iff.mp hmid.2.2 (blockVec F v)
    rw [← hbm_lin, mem_hermMins, Set.mem_inter_iff, mem_hermMins, mem_hermMins] at hm_iff
    simpa only [huU, true_and, blockQuad_eq] using hm_iff

/-! ### 4. Ryshkov Minimizer Faces and Farkas Cone Membership -/

/-- Iterated midpoint intersection across any nonempty finite family in `P ⊆ ryshkovSet F N`
(`\label{thm:vt-rcs-farkas}`). -/
theorem ryshkov_fold_mid (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N)
    {P : Set ↥(hermSubspace F N)} (hP_sub : P ⊆ ryshkovSet F N)
    (hP_mid : ∀ a ∈ P, ∀ b ∈ P, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ P)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ↥(hermSubspace F N))
    (hf : ∀ i ∈ s, f i ∈ P) :
    ∃ y ∈ P, ∀ v : Fin N → 𝓞 F, v ≠ 0 →
      (inner ℝ (rankOneHerm F v) y = 1 ↔ ∀ i ∈ s, inner ℝ (rankOneHerm F v) (f i) = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs_ne : s.Nonempty
    · obtain ⟨yz, hyzP, hyz_iff⟩ := ih hs_ne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfa : f a ∈ P := hf a (Finset.mem_insert_self a s)
      have hstep := ryshkov_midpoint F hN (hP_sub hfa) (hP_sub hyzP)
      refine ⟨(1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • yz, hP_mid (f a) hfa yz hyzP, fun v hv ↦ ?_⟩
      rw [hstep.2 v hv, hyz_iff v hv, Finset.forall_mem_insert]
    · refine ⟨f a, hf a (Finset.mem_insert_self a s), fun _ _ ↦ ?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp hs_ne]

/-- Set of Ryshkov polyhedron minimizers of `⟪q, ·⟫` (`\label{def:vt-rcs-farkas}`). -/
@[expose]
def ryshkovArgmin (F : Type) [Field F] [NumberField F] {N : ℕ}
    (q : ↥(hermSubspace F N)) : Set ↥(hermSubspace F N) :=
  {y | y ∈ ryshkovSet F N ∧ ∀ z ∈ ryshkovSet F N, inner ℝ q y ≤ inner ℝ q z}

/-- Set of nonzero lattice vectors minimal across all Ryshkov minimizers of `q`
(`\label{def:vt-rcs-farkas}`). -/
@[expose]
def faceSet (F : Type) [Field F] [NumberField F] {N : ℕ}
    (q : ↥(hermSubspace F N)) : Set (Fin N → 𝓞 F) :=
  Set.ofPred fun v : Fin N → 𝓞 F ↦ v ≠ 0 ∧ ∀ y ∈ ryshkovSet F N,
    (∀ z ∈ ryshkovSet F N, inner ℝ q y ≤ inner ℝ q z) →
      inner ℝ (rankOneHerm F v) y = 1

/-- Membership characterization of `faceSet F q` (`\label{def:vt-rcs-farkas}`). -/
theorem mem_faceSet (F : Type) [Field F] [NumberField F] {N : ℕ}
    (q : ↥(hermSubspace F N)) (v : Fin N → 𝓞 F) :
    v ∈ faceSet F q ↔ v ≠ 0 ∧ ∀ y ∈ ryshkovArgmin F q, inner ℝ (rankOneHerm F v) y = 1 :=
  ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun y hy ↦ h y hy.1 hy.2⟩,
   fun ⟨hv, h⟩ ↦ ⟨hv, fun y hy hmin ↦ h y ⟨hy, hmin⟩⟩⟩

/-- Every `y ∈ ryshkovSet F N` attaining `1` on `A` minimizes `finCone (A.image (rankOneHerm F))`
(`\label{thm:vt-rcs-farkas}`). -/
theorem cone_mem_argmin (F : Type) [Field F] [NumberField F] {N : ℕ}
    {A : Finset (Fin N → 𝓞 F)} {q y : ↥(hermSubspace F N)}
    (hq : q ∈ finCone (A.image (rankOneHerm F))) (hy : y ∈ ryshkovSet F N)
    (hA : ∀ u ∈ A, u ≠ 0 ∧ inner ℝ (rankOneHerm F u) y = 1) :
    y ∈ ryshkovArgmin F q := by
  classical
  obtain ⟨c, hc_nn, rfl⟩ := hq
  refine ⟨hy, fun z hz ↦ ?_⟩
  rw [sum_inner, sum_inner]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [real_inner_smul_left x y (c x), real_inner_smul_left x z (c x)]
  obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hx
  rw [(hA u huA).2, mul_one, inner_rankOne]
  exact le_mul_of_one_le_right (hc_nn _ hx)
    (hz.2.trans (archMin_le_archTraceEval F hz.1 (hA u huA).1))

/-- Nonemptiness and unit-minimum attainment on `ryshkovArgmin F q`, plus finiteness of
`faceSet F q` (`\label{thm:vt-rcs-farkas}`). -/
theorem argmin_nonempty_bdry (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {q : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) :
    (ryshkovArgmin F q).Nonempty ∧
      (∀ y ∈ ryshkovArgmin F q, y ∈ archCone F N ∧ archMin F (fromHerm y) = 1) ∧
      (faceSet F q).Finite := by
  let M : ℝ := inner ℝ q (stdHerm F N)
  let L : Set ↥(hermSubspace F N) := ryshkovSet F N ∩ {y | inner ℝ q y ≤ M}
  have hcont_q : Continuous fun y : ↥(hermSubspace F N) ↦ inner ℝ q y :=
    Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
  have hL_bdd : Bornology.IsBounded L :=
    (ryshkov_sublevel_bdd F hN isCompact_singleton (Set.singleton_subset_iff.mpr hq) M).subset
      fun _ ⟨hy, hle⟩ ↦ ⟨hy, q, rfl, hle⟩
  let _ : FiniteDimensional ℝ ↥(hermSubspace F N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F N)
  obtain ⟨yz, hyzL, hyz_min⟩ := (Metric.isCompact_of_isClosed_isBounded
    ((ryshkovSet_closed F hN).inter (isClosed_le hcont_q continuous_const)) hL_bdd).exists_isMinOn
    ⟨stdHerm F N, std_mem_ryshkov F hN, le_rfl⟩ hcont_q.continuousOn
  have hyz_arg : yz ∈ ryshkovArgmin F q := ⟨hyzL.1, fun z hz ↦
    if hzM : inner ℝ q z ≤ M then isMinOn_iff.mp hyz_min z ⟨hz, hzM⟩
    else hyzL.2.trans (le_of_not_ge hzM)⟩
  have hbdry : ∀ y ∈ ryshkovArgmin F q, y ∈ archCone F N ∧ archMin F (fromHerm y) = 1 :=
    fun y hy ↦ ⟨hy.1.1, le_antisymm (by
      by_contra hgt
      let μ : ℝ := archMin F (fromHerm y)
      have hlt_min : 1 < μ := lt_of_not_ge hgt
      have hμ_pos : 0 < μ := lt_trans zero_lt_one hlt_min
      have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
      have hy_sc_cone : μ⁻¹ • y ∈ archCone F N := by
        change IsArchMetric F N (fromHerm (μ⁻¹ • y))
        rw [fromHerm_smul]
        simpa using metric_combo F hy.1.1 hy.1.1 hinv_pos.le le_rfl (by linarith)
      have hy_sc_rysh : μ⁻¹ • y ∈ ryshkovSet F N := ⟨hy_sc_cone, by
        obtain ⟨_, ⟨vz, hvz⟩, _⟩ := archMin_pos_and_finite F hN hy_sc_cone
        rw [← hvz.2, ← inner_rankOne, real_inner_smul_right (rankOneHerm F vz) y μ⁻¹, inner_rankOne]
        exact (inv_mul_cancel₀ hμ_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (archMin_le_archTraceEval F hy.1.1 hvz.1) hinv_pos.le)⟩
      have hle_sc := hy.2 (μ⁻¹ • y) hy_sc_rysh
      rw [real_inner_smul_right q y μ⁻¹] at hle_sc
      nlinarith [(inner_cone_pos F hq hy.1.1).2 hN, inv_lt_one_of_one_lt₀ hlt_min]) hy.1.2⟩
  have hyz_bdry := hbdry yz hyz_arg
  refine ⟨⟨yz, hyz_arg⟩, hbdry, (archMin_pos_and_finite F hN hyz_bdry.1).2.2.subset fun v hv ↦ ?_⟩
  rw [mem_archMinVecs_iff, hyz_bdry.2, ← inner_rankOne]
  exact ⟨hv.1, ((mem_faceSet F q v).mp hv).2 yz hyz_arg⟩

/-- Finite set of Ryshkov face minimal vectors associated to `q ∈ archCone F N`
(`\label{def:vt-rcs-farkas}`). -/
@[expose]
def faceFinset (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {q : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) :
    Finset (Fin N → 𝓞 F) :=
  (argmin_nonempty_bdry F hN hq).2.2.toFinset

/-- Membership equivalence `v ∈ faceFinset F hN hq ↔ v ∈ faceSet F q`
(`\label{def:vt-rcs-farkas}`). -/
@[simp]
theorem mem_faceFinset (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {q : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) (v : Fin N → 𝓞 F) :
    v ∈ faceFinset F hN hq ↔ v ∈ faceSet F q :=
  Set.Finite.mem_toFinset _

/-- Cone stability under adding rank-one lattice sums (`\label{thm:vt-rcs-farkas}`). -/
theorem cone_add_sum (F : Type) [Field F] [NumberField F] {N : ℕ}
    {q : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) (A : Finset (Fin N → 𝓞 F)) :
    q + ∑ u ∈ A, rankOneHerm F u ∈ archCone F N := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hq
  | insert v A hv ih =>
      rw [Finset.sum_insert hv, ← add_assoc, add_right_comm q (rankOneHerm F v)]
      let qA := q + ∑ u ∈ A, rankOneHerm F u
      refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos ((qA + rankOneHerm F v).2.1 σ)
        fun x hx ↦ ?_, (qA + rankOneHerm F v).2.2⟩
      have hp := Complex.lt_def.mp ((ih.1 σ).dotProduct_mulVec_pos hx)
      let w : Fin N → ℂ := fun i ↦ σ (algebraMap (𝓞 F) F (v i))
      have hrk : star x ⬝ᵥ (fromHerm (rankOneHerm F v) σ *ᵥ x) =
          ((Complex.normSq (star x ⬝ᵥ w) : ℝ) : ℂ) := by
        have hlhs : star x ⬝ᵥ (fromHerm (rankOneHerm F v) σ *ᵥ x) =
            (star x ⬝ᵥ w) * star (star x ⬝ᵥ w) := by
          simp only [dotProduct, mulVec, rankOne_eval, Pi.star_apply, Finset.mul_sum, star_sum,
            star_mul', star_star, Finset.sum_mul, w]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hlhs, Complex.star_def, Complex.mul_conj]
      change (0 : ℂ) < star x ⬝ᵥ (fromHerm (qA + rankOneHerm F v) σ *ᵥ x)
      rw [fromHerm_add, Pi.add_apply, add_mulVec, dotProduct_add, hrk, Complex.lt_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero]
      exact ⟨lt_of_lt_of_le hp.1 (le_add_of_nonneg_right (Complex.normSq_nonneg _)), hp.2⟩

/-- Relative-interior Ryshkov minimizer realizing `faceSet F q` (`\label{thm:vt-rcs-farkas}`). -/
theorem exists_argmin_eq (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {q : ↥(hermSubspace F N)}
    (hq : q ∈ archCone F N) :
    (faceFinset F hN hq).Nonempty ∧
      ∃ ys ∈ ryshkovArgmin F q, archMinVecs F (fromHerm ys) = faceSet F q := by
  classical
  obtain ⟨⟨yz, hyz_arg⟩, hbdry, _⟩ := argmin_nonempty_bdry F hN hq
  have hyz_bdry := hbdry yz hyz_arg
  let Mz : Finset (Fin N → 𝓞 F) := (archMin_pos_and_finite F hN hyz_bdry.1).2.2.toFinset
  let D : Finset (Fin N → 𝓞 F) := Mz \ faceFinset F hN hq
  have hex_w : ∀ v : ↥D, ∃ y ∈ ryshkovArgmin F q, inner ℝ (rankOneHerm F v.1) y ≠ 1 :=
    fun v ↦ by
      have hvMz := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp v.2).1
      have hvNot := (mem_faceFinset F hN hq v.1).not.mp (Finset.mem_sdiff.mp v.2).2
      by_contra hall
      push Not at hall
      exact hvNot ((mem_faceSet F q v.1).mpr ⟨hvMz.1, hall⟩)
  choose yOf hyOf_arg hyOf_ne using hex_w
  have harg_mid : ∀ a ∈ ryshkovArgmin F q, ∀ b ∈ ryshkovArgmin F q,
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ ryshkovArgmin F q := fun a ha b hb ↦
    ⟨(ryshkov_midpoint F hN ha.1 hb.1).1, fun z hz ↦ by
      rw [inner_add_right, real_inner_smul_right q a (1 / 2), real_inner_smul_right q b (1 / 2)]
      linarith [ha.2 z hz, hb.2 z hz]⟩
  obtain ⟨ys, hys_arg, hys_iff⟩ := ryshkov_fold_mid F hN (P := ryshkovArgmin F q)
    (fun _ hy ↦ hy.1) harg_mid Finset.univ ⟨none, Finset.mem_univ none⟩
    (Option.elim' yz yOf) (fun o _ ↦ Option.casesOn o hyz_arg hyOf_arg)
  have hys_bdry := hbdry ys hys_arg
  have heq_set : archMinVecs F (fromHerm ys) = faceSet F q := Set.ext fun v ↦ by
    rw [mem_archMinVecs_iff, hys_bdry.2, ← inner_rankOne]
    refine ⟨fun ⟨hv_ne, hv_one⟩ ↦ ?_, fun hv ↦ ?_⟩
    · have hall := (hys_iff v hv_ne).mp hv_one
      have hvMz : v ∈ Mz := (Set.Finite.mem_toFinset _).mpr <| by
        rw [mem_archMinVecs_iff, hyz_bdry.2, ← inner_rankOne]
        exact ⟨hv_ne, hall none (Finset.mem_univ _)⟩
      by_contra hvNot
      have hvD : v ∈ D := Finset.mem_sdiff.mpr ⟨hvMz, (mem_faceFinset F hN hq v).not.mpr hvNot⟩
      exact hyOf_ne ⟨v, hvD⟩ (hall (some ⟨v, hvD⟩) (Finset.mem_univ _))
    · have hvm := (mem_faceSet F q v).mp hv
      exact ⟨hvm.1, (hys_iff v hvm.1).mpr fun o _ ↦
        Option.casesOn o (hvm.2 yz hyz_arg) (fun d ↦ hvm.2 (yOf d) (hyOf_arg d))⟩
  obtain ⟨vz, hvz⟩ := (archMin_pos_and_finite F hN hys_bdry.1).2.1
  exact ⟨⟨vz, (mem_faceFinset F hN hq vz).mpr (heq_set ▸ hvz)⟩, ys, hys_arg, heq_set⟩

/-- Finiteness of bounded-trace lattice sublevel sets (`\label{thm:vt-rcs-farkas}`). -/
theorem sublevel_finite (F : Type) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) (B : ℝ) :
    (Set.ofPred fun v : Fin N → 𝓞 F ↦ archTraceEval F H v ≤ B).Finite := by
  have himg : vecCoordEquiv F N '' (Set.ofPred fun v : Fin N → 𝓞 F ↦ archTraceEval F H v ≤ B) ⊆
      Set.ofPred fun w : Fin (Module.finrank ℚ F * N) → ℤ ↦
        intQuadEval (traceGramMat F H) w ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    change intQuadEval (traceGramMat F H) (vecCoordEquiv F N x) ≤ B
    rwa [intQuadEval_traceGramMat F H x]
  exact ((finite_sublevel_intQuadEval (posDef_traceGramMat F hH) B).subset himg).of_finite_image
    (vecCoordEquiv F N).injective.injOn

private theorem exists_cone_sep {F : Type} [Field F] [NumberField F] {N : ℕ}
    (A : Finset ↥(hermSubspace F N)) {q : ↥(hermSubspace F N)} (hnot : q ∉ finCone A) :
    ∃ z : ↥(hermSubspace F N), (∀ a ∈ A, 0 ≤ inner ℝ a z) ∧ inner ℝ q z < 0 := by
  let Cprop : ProperCone ℝ ↥(hermSubspace F N) :=
    { toSubmodule :=
        { carrier := finCone A
          zero_mem' := ⟨0, fun _ _ ↦ le_rfl, (Finset.sum_eq_zero fun _ _ ↦ zero_smul ℝ _).symm⟩
          add_mem' := fun ⟨c₁, h₁, hq₁⟩ ⟨c₂, h₂, hq₂⟩ ↦
            ⟨c₁ + c₂, fun a ha ↦ add_nonneg (h₁ a ha) (h₂ a ha), by
              rw [hq₁, hq₂, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ (add_smul (c₁ a) (c₂ a) a).symm⟩
          smul_mem' := fun ⟨r, hr⟩ _ ⟨c, hc, hqc⟩ ↦
            ⟨fun a ↦ r * c a, fun a ha ↦ mul_nonneg hr (hc a ha), by
              rw [hqc, ← Nonneg.coe_smul, Finset.smul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ (mul_smul r (c a) a).symm⟩ }
      isClosed' := finCone_closed A }
  obtain ⟨z, hf_nn, hqz_neg⟩ := Cprop.hyperplane_separation' (show q ∉ Cprop from hnot)
  exact ⟨z, fun a ha ↦ hf_nn a (finCone_mono (Finset.singleton_subset_iff.mpr ha)
    ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp⟩), hqz_neg⟩

/-- Farkas cone membership `q ∈ finCone ((faceFinset F hN hq).image (rankOneHerm F))`
(`\label{thm:vt-rcs-farkas}`). -/
theorem cone_of_face (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {q : ↥(hermSubspace F N)}
    (hq : q ∈ archCone F N) :
    q ∈ finCone ((faceFinset F hN hq).image (rankOneHerm F)) := by
  classical
  by_contra hnot
  obtain ⟨z, hf_nn, hqz_neg⟩ := exists_cone_sep ((faceFinset F hN hq).image (rankOneHerm F)) hnot
  obtain ⟨_, ys, hys_arg, hys_eq⟩ := exists_argmin_eq F hN hq
  have hys_bdry := (argmin_nonempty_bdry F hN hq).2.1 ys hys_arg
  have hhalf_ys : (1 / 2 : ℝ) • ys ∈ archCone F N := by
    change IsArchMetric F N (fromHerm ((1 / 2 : ℝ) • ys))
    rw [fromHerm_smul]
    simpa using metric_combo F hys_bdry.1 hys_bdry.1 (by norm_num) le_rfl (by norm_num)
  let pert : ℝ → ↥(hermSubspace F N) := fun t ↦ (1 / 2 : ℝ) • ys + t • z
  have hpert_cont : Continuous pert :=
    continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)
  obtain ⟨δA, hδA_pos, hδA_sub⟩ := Metric.isOpen_iff.mp
    ((archCone_open F hN).preimage hpert_cont) (0 : ℝ) (by simpa [pert] using hhalf_ys)
  have hSub_fin : (Set.ofPred fun x : Fin N → 𝓞 F ↦
      x ≠ 0 ∧ archTraceEval F (fromHerm ys) x ≤ 2).Finite :=
    (sublevel_finite F hys_bdry.1 2).subset fun _ hx ↦ hx.2
  let Bad : Finset (Fin N → 𝓞 F) := hSub_fin.toFinset \ faceFinset F hN hq
  have hpt : ∀ x : ↥Bad, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      1 ≤ inner ℝ (rankOneHerm F x.1) ys + ε * inner ℝ (rankOneHerm F x.1) z := fun x ↦ by
    have hxSub := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp x.2).1
    have hxNot : x.1 ∉ archMinVecs F (fromHerm ys) := by
      rw [hys_eq, ← mem_faceFinset F hN hq]
      exact (Finset.mem_sdiff.mp x.2).2
    have hge_one : 1 ≤ inner ℝ (rankOneHerm F x.1) ys := by
      rw [inner_rankOne, ← hys_bdry.2]
      exact archMin_le_archTraceEval F hys_bdry.1 hxSub.1
    have hne_one : inner ℝ (rankOneHerm F x.1) ys ≠ 1 := fun he_one ↦
      hxNot ⟨hxSub.1, by rwa [← inner_rankOne, hys_bdry.2]⟩
    let den : ℝ := |inner ℝ (rankOneHerm F x.1) z| + 1
    have hden_pos : 0 < den := by positivity
    refine ⟨(inner ℝ (rankOneHerm F x.1) ys - 1) / den,
      div_pos (sub_pos.mpr (lt_of_le_of_ne hge_one hne_one.symm)) hden_pos, fun ε _ hε_lt ↦ ?_⟩
    have hmul := (lt_div_iff₀ hden_pos).mp hε_lt
    nlinarith [show -den ≤ inner ℝ (rankOneHerm F x.1) z by
      linarith [neg_le_abs (inner ℝ (rankOneHerm F x.1) z)]]
  choose dOf hd_pos hd_ok using hpt
  obtain ⟨δB, hδB_pos, hδB_ok⟩ : ∃ δB : ℝ, 0 < δB ∧ ∀ ε : ℝ, 0 < ε → ε < δB →
      ∀ x ∈ Bad, 1 ≤ inner ℝ (rankOneHerm F x) ys + ε * inner ℝ (rankOneHerm F x) z :=
    if hBne : Bad.attach.Nonempty then
      ⟨Bad.attach.inf' hBne dOf, (Finset.lt_inf'_iff hBne).mpr fun x _ ↦ hd_pos x,
        fun ε hε_pos hεlt x hx ↦ hd_ok ⟨x, hx⟩ ε hε_pos (lt_of_lt_of_le hεlt
          (Finset.inf'_le dOf (Finset.mem_attach _ ⟨x, hx⟩)))⟩
    else ⟨1, zero_lt_one, fun _ _ _ x hx ↦
      absurd (Finset.mem_attach Bad ⟨x, hx⟩) (Finset.not_nonempty_iff_eq_empty.mp hBne ▸
        Finset.notMem_empty _)⟩
  let ε : ℝ := min (δA / 2) (δB / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδA_pos) (half_pos hδB_pos)
  have hhalf_pert : (1 / 2 : ℝ) • ys + ε • z ∈ archCone F N := @hδA_sub ε (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδA_pos))
  have hsplit : ys + ε • z = (1 / 2 : ℝ) • ys + ((1 / 2 : ℝ) • ys + ε • z) := by
    rw [← add_assoc, ← add_smul]
    norm_num
  have hpert_cone : ys + ε • z ∈ archCone F N := by
    rw [hsplit]
    change IsArchMetric F N (fromHerm ((1 / 2 : ℝ) • ys + ((1 / 2 : ℝ) • ys + ε • z)))
    rw [fromHerm_add]
    simpa using metric_combo F hhalf_ys hhalf_pert zero_le_one zero_le_one (by norm_num)
  have hpert_rysh : ys + ε • z ∈ ryshkovSet F N := ⟨hpert_cone, by
    obtain ⟨_, ⟨vx, hvx⟩, _⟩ := archMin_pos_and_finite F hN hpert_cone
    rw [← hvx.2, ← inner_rankOne]
    by_cases hvx_face : vx ∈ faceFinset F hN hq
    · have hf_ge : 0 ≤ inner ℝ (rankOneHerm F vx) z :=
        hf_nn (rankOneHerm F vx) (Finset.mem_image_of_mem _ hvx_face)
      have hys_one :=
        ((mem_faceSet F q vx).mp ((mem_faceFinset F hN hq vx).mp hvx_face)).2 ys hys_arg
      rw [inner_add_right, real_inner_smul_right (rankOneHerm F vx) z ε, hys_one]
      linarith [mul_nonneg hε_pos.le hf_ge]
    · by_cases hvx_le : archTraceEval F (fromHerm ys) vx ≤ 2
      · rw [inner_add_right, real_inner_smul_right (rankOneHerm F vx) z ε]
        exact hδB_ok ε hε_pos ((min_le_right _ _).trans_lt (half_lt_self hδB_pos)) vx
          (Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hvx.1, hvx_le⟩, hvx_face⟩)
      · have hgt_two : 2 < inner ℝ (rankOneHerm F vx) ys :=
          inner_rankOne F vx ys ▸ lt_of_not_ge hvx_le
        have hnn_half : 0 ≤ inner ℝ (rankOneHerm F vx) ((1 / 2 : ℝ) • ys + ε • z) := by
          rw [inner_rankOne]
          exact (archMin_pos_and_finite F hN hhalf_pert).1.le.trans
            (archMin_le_archTraceEval F hhalf_pert hvx.1)
        rw [hsplit, inner_add_right, real_inner_smul_right (rankOneHerm F vx) ys (1 / 2)]
        linarith⟩
  have hmin_le := hys_arg.2 _ hpert_rysh
  rw [inner_add_right, real_inner_smul_right q z ε] at hmin_le
  nlinarith

/-! ### 5. Voronoï Face Poset and Open Contractible Stars -/

/-- Farkas inclusion equivalence `faceFinset ⊆ faceFinset ↔ q ∈ finCone`
(`\label{thm:vt-rcs-stars}`). -/
theorem face_sub_iff (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {q qz : ↥(hermSubspace F N)} (hq : q ∈ archCone F N) (hqz : qz ∈ archCone F N) :
    faceFinset F hN hq ⊆ faceFinset F hN hqz ↔
      q ∈ finCone ((faceFinset F hN hqz).image (rankOneHerm F)) := by
  classical
  refine ⟨fun hsub ↦ finCone_mono (Finset.image_subset_image hsub)
    (cone_of_face F hN hq), fun hq_cone ↦ ?_⟩
  obtain ⟨_, yz, hyz_arg, hyz_eq⟩ := exists_argmin_eq F hN hqz
  have hyz_in_q : yz ∈ ryshkovArgmin F q := cone_mem_argmin F hq_cone hyz_arg.1 fun u hu ↦
    ⟨((mem_faceSet F qz u).mp ((mem_faceFinset F hN hqz u).mp hu)).1,
      ((mem_faceSet F qz u).mp ((mem_faceFinset F hN hqz u).mp hu)).2 yz hyz_arg⟩
  intro v hv
  rw [mem_faceFinset, ← hyz_eq, mem_archMinVecs_iff,
    ((argmin_nonempty_bdry F hN hqz).2.1 yz hyz_arg).2, ← inner_rankOne]
  have hvq := (mem_faceSet F q v).mp ((mem_faceFinset F hN hq v).mp hv)
  exact ⟨hvq.1, hvq.2 yz hyz_in_q⟩

/-- Poset carrier of nonempty Voronoï minimal-vector faces realized by `q ∈ archCone F N`
(`\label{def:vt-rcs-face}`). -/
structure VoronoiFace (F : Type) [Field F] [NumberField F] (N : ℕ) where
  /-- Minimal lattice vectors common to all Ryshkov minimizers of a witnessing dual form. -/
  vecs : Finset (Fin N → 𝓞 F)
  /-- Existence of `q ∈ archCone F N` whose Ryshkov face minimal vectors equal `vecs`. -/
  witness : ∃ q ∈ archCone F N, (vecs : Set (Fin N → 𝓞 F)) = faceSet F q

/-- Extensionality of `VoronoiFace F N` (`\label{def:vt-rcs-face}`). -/
@[scoped ext]
theorem VoronoiFace.ext {F : Type} [Field F] [NumberField F] {N : ℕ}
    {S T : VoronoiFace F N} (h : S.vecs = T.vecs) : S = T := by
  cases S
  cases T
  congr

/-- Partial order on `VoronoiFace F N` by subset inclusion of `vecs`
(`\label{def:vt-rcs-face}`). -/
instance instFaceOrder (F : Type) [Field F] [NumberField F] (N : ℕ) :
    PartialOrder (VoronoiFace F N) :=
  PartialOrder.lift VoronoiFace.vecs fun _ _ ↦ VoronoiFace.ext

/-- Open contractible dual Voronoï star inside `↥(archCone F N)` (`\label{def:vt-rcs-face}`). -/
@[expose]
def voronoiStar (F : Type) [Field F] [NumberField F] {N : ℕ}
    (S : VoronoiFace F N) : Set ↥(archCone F N) :=
  {x | ∀ v ∈ S.vecs, v ∈ faceSet F x.1}

/-- Membership characterization for `voronoiStar F S` (`\label{def:vt-rcs-face}`). -/
@[simp]
theorem mem_voronoiStar (F : Type) [Field F] [NumberField F] {N : ℕ}
    (S : VoronoiFace F N) (x : ↥(archCone F N)) :
    x ∈ voronoiStar F S ↔ ∀ v ∈ S.vecs, v ∈ faceSet F x.1 :=
  Iff.rfl

/-- Witnessing dual metric identification `S.vecs = faceFinset F hN hq`
(`\label{thm:vt-rcs-stars}`). -/
theorem face_vecs_eq (F : Type) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F N) :
    ∃ q ∈ archCone F N, ∀ (hq : q ∈ archCone F N), S.vecs = faceFinset F hN hq := by
  obtain ⟨q, hq, hset⟩ := S.witness
  refine ⟨q, hq, fun hq' ↦ Finset.ext fun v ↦ ?_⟩
  rw [← Finset.mem_coe, hset, mem_faceFinset F hN hq']

/-- Subset characterization `x ∈ voronoiStar F S ↔ S.vecs ⊆ faceFinset F hN x.2`
(`\label{thm:vt-rcs-stars}`). -/
theorem mem_star_sub (F : Type) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F N) (x : ↥(archCone F N)) :
    x ∈ voronoiStar F S ↔ S.vecs ⊆ faceFinset F hN x.2 :=
  ⟨fun hx _ hv ↦ (mem_faceFinset F hN x.2 _).mpr (hx _ hv),
   fun hsub _ hv ↦ (mem_faceFinset F hN x.2 _).mp (hsub hv)⟩

/-- Order-reversing inclusion `Antitone (voronoiStar F)` (`\label{thm:vt-rcs-stars}`). -/
theorem star_antitone (F : Type) [Field F] [NumberField F] {N : ℕ} :
    Antitone (voronoiStar F (N := N)) :=
  fun _ _ hle _ hx v hv ↦ hx v (hle hv)

/-- Covering of `↥(archCone F N)` by dual Voronoï stars (`\label{thm:vt-rcs-stars}`). -/
theorem voronoiStar_cover (F : Type) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    (⋃ S : VoronoiFace F N, voronoiStar F S) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr
    ⟨⟨faceFinset F hN x.2, x.1, x.2, Set.Finite.coe_toFinset _⟩,
      (mem_star_sub F hN _ x).mpr Finset.Subset.rfl⟩

/-- Openness of every Voronoï dual star `voronoiStar F S` (`\label{thm:vt-rcs-stars}`). -/
theorem voronoiStar_open (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F N) :
    IsOpen (voronoiStar F S) := by
  classical
  rw [isOpen_induced_iff]
  refine ⟨{q | ∃ hq : q ∈ archCone F N, S.vecs ⊆ faceFinset F hN hq}, Metric.isOpen_iff.mpr ?_,
    Set.ext fun x ↦ by
      rw [Set.mem_preimage, mem_star_sub F hN]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩⟩
  rintro qz ⟨hqz, hsub_qz⟩
  obtain ⟨r, hr_pos, hr_cone⟩ := Metric.isOpen_iff.mp (archCone_open F hN) qz hqz
  let rad : ℝ := r / 2
  have hrad_pos : 0 < rad := half_pos hr_pos
  let K : Set ↥(hermSubspace F N) := Metric.closedBall qz rad
  have hK_sub : K ⊆ archCone F N :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_cone
  let _ : FiniteDimensional ℝ ↥(hermSubspace F N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F N)
  have hK_comp : IsCompact K := isCompact_closedBall qz rad
  have hqzK : qz ∈ K := Metric.mem_closedBall_self hrad_pos.le
  obtain ⟨qmax, _, hqmax_ge⟩ := hK_comp.exists_isMaxOn ⟨qz, hqzK⟩
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  let M : ℝ := inner ℝ qmax (stdHerm F N)
  let L : Set ↥(hermSubspace F N) := {y | y ∈ ryshkovSet F N ∧ ∃ q ∈ K, inner ℝ q y ≤ M}
  have hL_bdd : Bornology.IsBounded L := ryshkov_sublevel_bdd F hN hK_comp hK_sub M
  have hclL_rysh : closure L ⊆ ryshkovSet F N :=
    closure_minimal (fun _ hy ↦ hy.1) (ryshkovSet_closed F hN)
  obtain ⟨ε, hε_pos, hε_margin⟩ := cone_margin_pos F hN
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hL_bdd.closure)
    (fun _ hy ↦ (hclL_rysh hy).1)
    ⟨stdHerm F N, subset_closure ⟨std_mem_ryshkov F hN, qz, hqzK, isMaxOn_iff.mp hqmax_ge qz hqzK⟩⟩
  let Vfin : Finset (Fin N → 𝓞 F) :=
    (sublevel_finite F (isArchMetric_stdArchMetric F N) ε⁻¹).toFinset
  have hface_sub_V : ∀ (q : ↥(hermSubspace F N)) (hqK : q ∈ K),
      faceFinset F hN (hK_sub hqK) ⊆ Vfin := fun q hqK v hv ↦ by
    obtain ⟨⟨yz, hyz_arg⟩, _, _⟩ := argmin_nonempty_bdry F hN (hK_sub hqK)
    have hmarg_cone := hε_margin yz (subset_closure
      ⟨hyz_arg.1, q, hqK, (hyz_arg.2 (stdHerm F N) (std_mem_ryshkov F hN)).trans
        (isMaxOn_iff.mp hqmax_ge q hqK)⟩)
    have hvf := (mem_faceSet F q v).mp ((mem_faceFinset F hN (hK_sub hqK) v).mp hv)
    have hnn : 0 ≤ inner ℝ (rankOneHerm F v) (yz - ε • stdHerm F N) := by
      rw [inner_rankOne]
      exact (archMin_pos_and_finite F hN hmarg_cone).1.le.trans
        (archMin_le_archTraceEval F hmarg_cone hvf.1)
    rw [inner_sub_right, real_inner_smul_right (rankOneHerm F v) (stdHerm F N) ε,
      hvf.2 yz hyz_arg, inner_rankOne, stdHerm_eval] at hnn
    rw [Set.Finite.mem_toFinset]
    change archTraceEval F (stdArchMetric F N) v ≤ ε⁻¹
    rw [← one_div, le_div_iff₀ hε_pos]
    linarith
  let BadFam : Finset (Finset (Fin N → 𝓞 F)) :=
    Vfin.powerset.filter fun A ↦ ¬ (S.vecs ⊆ A) ∧
      ∃ q ∈ K, ∃ hq : q ∈ archCone F N, faceFinset F hN hq = A
  have hBad_cl : IsClosed (⋃ A ∈ BadFam, finCone (A.image (rankOneHerm F))) :=
    BadFam.finite_toSet.isClosed_biUnion fun A _ ↦ finCone_closed (A.image (rankOneHerm F))
  have hqz_not : qz ∉ ⋃ A ∈ BadFam, finCone (A.image (rankOneHerm F)) := by
    simp only [Set.mem_iUnion]
    rintro ⟨A, hA_mem, hqz_coneA⟩
    obtain ⟨hnot_sub, qA, _, hqA_cone, rfl⟩ := (Finset.mem_filter.mp hA_mem).2
    exact hnot_sub (hsub_qz.trans ((face_sub_iff F hN hqz hqA_cone).mpr hqz_coneA))
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.isOpen_iff.mp hBad_cl.isOpen_compl qz hqz_not
  refine ⟨min rad δ, lt_min hrad_pos hδ_pos, fun q hq_ball ↦ ?_⟩
  have hqK : q ∈ K := Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hq_ball).le.trans (min_le_left rad δ))
  refine ⟨hK_sub hqK, ?_⟩
  by_contra hnot_sub
  exact hδ_disj (Metric.mem_ball.mpr ((Metric.mem_ball.mp hq_ball).trans_le (min_le_right rad δ)))
    (Set.mem_iUnion₂.mpr ⟨faceFinset F hN (hK_sub hqK), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hface_sub_V q hqK), hnot_sub, q, hqK, hK_sub hqK, rfl⟩,
      cone_of_face F hN (hK_sub hqK)⟩)

/-- Contractibility of every Voronoï dual star `voronoiStar F S` (`\label{thm:vt-rcs-stars}`). -/
theorem voronoiStar_contractible (F : Type) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F N) :
    ContractibleSpace ↥(voronoiStar F S) := by
  obtain ⟨qz, hqz, hS_eq⟩ := face_vecs_eq F hN S
  let AmbStar : Set ↥(hermSubspace F N) :=
    {q | ∃ hq : q ∈ archCone F N, S.vecs ⊆ faceFinset F hN hq}
  have hstar_qz : StarConvex ℝ qz AmbStar := by
    rintro q ⟨hq, hsub_q⟩ a b ha hb hab
    by_cases ha_zero : a = 0
    · rw [ha_zero, show b = 1 by linarith, zero_smul, one_smul, zero_add]
      exact ⟨hq, hsub_q⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_zero)
      refine ⟨(archCone_convex F N).1 hqz hq ha hb hab, ?_⟩
      obtain ⟨_, ys, hys_arg_q, _⟩ := exists_argmin_eq F hN hq
      have hys_arg_qz : ys ∈ ryshkovArgmin F qz :=
        cone_mem_argmin F ((face_sub_iff F hN hqz hq).mp (hS_eq hqz ▸ hsub_q)) hys_arg_q.1
          fun u hu ↦ ⟨((mem_faceSet F q u).mp ((mem_faceFinset F hN hq u).mp hu)).1,
            ((mem_faceSet F q u).mp ((mem_faceFinset F hN hq u).mp hu)).2 ys hys_arg_q⟩
      have harg_sub : ryshkovArgmin F (a • qz + b • q) ⊆ ryshkovArgmin F qz := fun y hy ↦
        ⟨hy.1, fun z hz ↦ by
          have hle_ys := hy.2 ys hys_arg_qz.1
          rw [inner_add_left, real_inner_smul_left qz y a, real_inner_smul_left q y b,
            inner_add_left, real_inner_smul_left qz ys a, real_inner_smul_left q ys b] at hle_ys
          have hqz_le : inner ℝ qz y ≤ inner ℝ qz ys := by nlinarith [hys_arg_q.2 y hy.1]
          exact hqz_le.trans (hys_arg_qz.2 z hz)⟩
      intro v hv
      rw [mem_faceFinset, mem_faceSet]
      have hvm := (mem_faceSet F qz v).mp ((mem_faceFinset F hN hqz v).mp (hS_eq hqz ▸ hv))
      exact ⟨hvm.1, fun y hy ↦ hvm.2 y (harg_sub hy)⟩
  have _ : ContractibleSpace ↥AmbStar := hstar_qz.contractibleSpace ⟨qz, hqz, by rw [hS_eq hqz]⟩
  let toAmbStar : C(↥(voronoiStar F S), ↥AmbStar) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, (mem_star_sub F hN S x.1).mp x.2⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
  let fromAmbStar : C(↥AmbStar, ↥(voronoiStar F S)) :=
    ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, (mem_star_sub F hN S ⟨y.1, y.2.1⟩).mpr y.2.2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩
  refine (contractible_iff_id_nullhomotopic ↥(voronoiStar F S)).mpr ?_
  rw [show ContinuousMap.id ↥(voronoiStar F S) =
    fromAmbStar.comp ((ContinuousMap.id ↥AmbStar).comp toAmbStar) from rfl]
  exact ((id_nullhomotopic ↥AmbStar).comp_left toAmbStar).comp_right fromAmbStar

/-! ### 6. Concrete Ground Realizations over `ℚ` -/

/-- Ground producer over `ℚ` (`N = 1`) exercising `embFinEquiv`, `toAmb`, `fromAmb`,
`hermSubspace`, `fromHerm`, `rankOneHerm`, `stdHerm`, `archCone`, `ryshkovSet`, `finCone`,
`ryshkovArgmin`, `faceSet`, `faceFinset`, `VoronoiFace`, and `voronoiStar`
(`\label{prop:vt-rcs-ground}`). -/
theorem rat_ryshkov_producers :
    embFinEquiv ℚ ⟨0, Module.finrank_pos⟩ 1 = 1 ∧
      fromAmb ℚ 1 (toAmb ℚ 1 (stdArchMetric ℚ 1)) = stdArchMetric ℚ 1 ∧
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℚ ℚ) × Fin 1 × Fin 1 × Fin 2)) ∈
        hermSubspace ℚ 1 ∧
      fromHerm (stdHerm ℚ 1) = stdArchMetric ℚ 1 ∧
      stdHerm ℚ 1 ∈ archCone ℚ 1 ∧
      stdHerm ℚ 1 ∈ ryshkovSet ℚ 1 ∧
      rankOneHerm ℚ (0 : Fin 1 → 𝓞 ℚ) ∈ finCone {rankOneHerm ℚ (0 : Fin 1 → 𝓞 ℚ)} ∧
      (ryshkovArgmin ℚ (stdHerm ℚ 1)).Nonempty ∧
      (0 : Fin 1 → 𝓞 ℚ) ∉ faceSet ℚ (stdHerm ℚ 1) ∧
      (0 : Fin 1 → 𝓞 ℚ) ∉ faceFinset ℚ le_rfl (std_mem_cone ℚ 1) ∧
      ∃ S : VoronoiFace ℚ 1, ⟨stdHerm ℚ 1, std_mem_cone ℚ 1⟩ ∈ voronoiStar ℚ S := by
  refine ⟨map_one _, from_toAmb ℚ 1 (stdArchMetric ℚ 1), (hermSubspace ℚ 1).zero_mem,
    stdHerm_eval ℚ 1, std_mem_cone ℚ 1, std_mem_ryshkov ℚ le_rfl,
    ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp⟩,
    (argmin_nonempty_bdry ℚ le_rfl (std_mem_cone ℚ 1)).1, fun h0 ↦ h0.1 rfl,
    fun h0 ↦ ((mem_faceFinset ℚ le_rfl (std_mem_cone ℚ 1) 0).mp h0).1 rfl,
    ⟨faceFinset ℚ le_rfl (std_mem_cone ℚ 1), stdHerm ℚ 1, std_mem_cone ℚ 1,
      Set.Finite.coe_toFinset _⟩, fun v hv ↦ (mem_faceFinset ℚ le_rfl (std_mem_cone ℚ 1) v).mp hv⟩

end PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

end
