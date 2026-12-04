module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Optimization.FirstOrder.DefinableSubdifferential
public import PaperLib.Optimization.FirstOrder.TameSemismoothNewton
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Semismoothness of Locally Lipschitz Tame Maps

Establishes the theorem of Bolte, Daniilidis, and Lewis (2009) that every locally Lipschitz
mapping definable in an arbitrary o-minimal structure on `ℝ` admits right directional derivatives
and is semismooth with respect to its Clarke generalized Jacobian (together with scalar, coordinate,
and Euclidean specializations, a semialgebraic witness, and a non-tame `1`-Lipschitz sharpness
witness), proved under standard Lean axioms.

## Main declarations

- **Semismoothness of locally Lipschitz definable maps (Bolte–Daniilidis–Lewis)**:
  `Optimization.exists_hasRightDirDerivAt_of_isDefinableMapOn`,
  `Optimization.isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn`,
  `Optimization.isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn_univ`,
  `Optimization.isSemismoothWrtAt_clarkeJacobian_of_isDefinableMap`,
  `Optimization.isSemismoothWrtAt_clarkeJacobian_euclideanSpace`,
  `Optimization.isSemismoothWrtAt_clarkeSubdiff_of_isDefinableMapOn`.
- **Positive and sharpness witnesses**:
  `Optimization.exists_semialgebraic_subdifferential_and_semismooth_witness`,
  `Optimization.lipschitzWith_one_not_semismoothWrtAt_infDist_geometric`.
-/

public section

open Filter Set Real.OMinimalStructure
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Optimization

section CoordinateHelpers

private noncomputable def coordCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
  (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv

private noncomputable def euclidCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
  (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).toContinuousLinearEquiv.trans (coordCLE E)

private noncomputable def prodAppendCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}
    (e₁ : (Fin n → ℝ) ≃L[ℝ] E) (e₂ : (Fin m → ℝ) ≃L[ℝ] F) : (Fin (n + m) → ℝ) ≃L[ℝ] E × F :=
  ({ toFun := fun z ↦ (e₁ (splitLeft z), e₂ (splitRight z))
     invFun := fun p ↦ Fin.append (e₁.symm p.1) (e₂.symm p.2)
     map_add' := fun _ _ ↦ Prod.ext (e₁.map_add _ _) (e₂.map_add _ _)
     map_smul' := fun _ _ ↦ Prod.ext (e₁.map_smul _ _) (e₂.map_smul _ _)
     left_inv := fun _ ↦ by
       simp [e₁.symm_apply_apply, e₂.symm_apply_apply, append_splitLeft_splitRight]
     right_inv := fun _ ↦ by
       simp [splitLeft_append, splitRight_append, e₁.apply_symm_apply, e₂.apply_symm_apply] } :
    (Fin (n + m) → ℝ) ≃ₗ[ℝ] E × F).toContinuousLinearEquiv

@[simp]
private lemma prodAppendCLE_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}
    (e₁ : (Fin n → ℝ) ≃L[ℝ] E) (e₂ : (Fin m → ℝ) ≃L[ℝ] F) (z : Fin (n + m) → ℝ) :
    prodAppendCLE e₁ e₂ z = (e₁ (splitLeft z), e₂ (splitRight z)) := rfl

private lemma defFst {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {D : Real.OMinimalStructure} {U : Set X} {p : X → A × B} (hp : IsDefinableMapOn D U p) :
    IsDefinableMapOn D U (fun x ↦ (p x).1) :=
  (IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D (A × B))
    (ContinuousLinearMap.fst ℝ A B)).comp hp (mapsTo_univ _ _)

private lemma defSnd {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {D : Real.OMinimalStructure} {U : Set X} {p : X → A × B} (hp : IsDefinableMapOn D U p) :
    IsDefinableMapOn D U (fun x ↦ (p x).2) :=
  (IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D (A × B))
    (ContinuousLinearMap.snd ℝ A B)).comp hp (mapsTo_univ _ _)

private lemma defPair {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {D : Real.OMinimalStructure} {U : Set X} {f : X → A} {g : X → B}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableMapOn D U (fun x ↦ (f x, g x)) :=
  (((IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D A)
    (ContinuousLinearMap.inl ℝ A B)).comp hf (mapsTo_univ _ _)).add
    ((IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D B)
      (ContinuousLinearMap.inr ℝ A B)).comp hg (mapsTo_univ _ _))).of_eq fun _ _ ↦ by simp

private lemma isDefinableMapOn_bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (D : Real.OMinimalStructure) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    IsDefinableMapOn D Set.univ (fun p : E × F ↦ B p.1 p.2) := by
  let eE := coordCLE E; let eF := coordCLE F; let eG := coordCLE G; let eEF := prodAppendCLE eE eF
  have hpi : D.IsDefinableMap Set.univ
      (fun z : Fin (Module.finrank ℝ E + Module.finrank ℝ F) → ℝ ↦
        eG.symm (B (eEF z).1 (eEF z).2)) := by
    refine ⟨IsDefinable.univ D _, fun k ↦ ?_⟩
    let P : MvPolynomial (Fin (Module.finrank ℝ E + Module.finrank ℝ F)) ℝ :=
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ F),
        MvPolynomial.C (eG.symm (B (eE (Pi.single i 1)) (eF (Pi.single j 1))) k) *
          MvPolynomial.X (Fin.castAdd (Module.finrank ℝ F) i) *
          MvPolynomial.X (Fin.natAdd (Module.finrank ℝ E) j)
    refine (IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D _) P).congr fun z _ ↦ ?_
    have hu : splitLeft z = ∑ i, splitLeft z i • Pi.single i (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hv : splitRight z = ∑ j, splitRight z j • Pi.single j (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (eEF z).1 = ∑ i, splitLeft z i • eE (Pi.single i 1) := by
      change eE (splitLeft z) = _; conv_lhs => rw [hu]; rw [map_sum]; simp only [map_smul]
    have h2 : (eEF z).2 = ∑ j, splitRight z j • eF (Pi.single j 1) := by
      change eF (splitRight z) = _; conv_lhs => rw [hv]; rw [map_sum]; simp only [map_smul]
    have hrhs : eG.symm (B (eEF z).1 (eEF z).2) k = ∑ i, ∑ j, splitLeft z i * splitRight z j *
        eG.symm (B (eE (Pi.single i 1)) (eF (Pi.single j 1))) k := by
      rw [h1, h2, map_sum]; simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : z (Fin.castAdd (Module.finrank ℝ F) i) = splitLeft z i := by
      conv_lhs => rw [← append_splitLeft_splitRight z, Fin.append_left]
    have hj : z (Fin.natAdd (Module.finrank ℝ E) j) = splitRight z j := by
      conv_lhs => rw [← append_splitLeft_splitRight z, Fin.append_right]
    rw [hi, hj]; ring
  exact (((isDefinableMapOn_pi_iff.2 hpi).comp_continuousLinearEquiv eEF.symm eG).mono
    (IsDefinableSet.univ D (E × F)) (subset_univ _)).of_eq fun _ _ ↦ by simp

private lemma isDefinableMapOn_bilinear_comp {X E F G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {D : Real.OMinimalStructure} {U : Set X} (B : E →ₗ[ℝ] F →ₗ[ℝ] G) {f : X → E} {g : X → F}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableMapOn D U (fun x ↦ B (f x) (g x)) :=
  ((isDefinableMapOn_bilinear D B).comp (defPair hf hg) (mapsTo_univ _ _)).of_eq fun _ _ ↦ rfl

private lemma isDefinableMapOn_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Real.OMinimalStructure} {U : Set X} {f g : X → ℝ}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableMapOn D U (fun x ↦ f x * g x) :=
  isDefinableMapOn_bilinear_comp (LinearMap.mul ℝ ℝ) hf hg

private lemma isDefinableMapOn_smul_map {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {D : Real.OMinimalStructure} {U : Set X} {f : X → ℝ} {g : X → M}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableMapOn D U (fun x ↦ f x • g x) :=
  isDefinableMapOn_bilinear_comp (LinearMap.lsmul ℝ M) hf hg

private lemma isDefinableMapOn_clm_apply {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Real.OMinimalStructure} {U : Set X} {A : X → E →L[ℝ] F} {v : X → E}
    (hA : IsDefinableMapOn D U A) (hv : IsDefinableMapOn D U v) :
    IsDefinableMapOn D U (fun x ↦ A x (v x)) :=
  isDefinableMapOn_bilinear_comp
    { toFun := fun L : E →L[ℝ] F ↦ (L : E →ₗ[ℝ] F)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    hA hv

private lemma isDefinableMapOn_sum_fin {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {D : Real.OMinimalStructure} {U : Set X} (hU : IsDefinableSet D U) {k : ℕ}
    {F : Fin k → X → M} (hF : ∀ i, IsDefinableMapOn D U (F i)) :
    IsDefinableMapOn D U (fun x ↦ ∑ i : Fin k, F i x) := by
  induction k with
  | zero => exact (IsDefinableMapOn.const D hU 0).of_eq fun _ _ ↦ by simp
  | succ k ih =>
    exact ((hF 0).add (ih fun i ↦ hF i.succ)).of_eq fun x _ ↦
      (Fin.sum_univ_succ fun i ↦ F i x).symm

private lemma isDefinableMapOn_sqrt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Real.OMinimalStructure} {U : Set X} {f : X → ℝ}
    (hf : IsDefinableMapOn D U f) (hnn : ∀ x ∈ U, 0 ≤ f x) :
    IsDefinableMapOn D U (fun x ↦ Real.sqrt (f x)) := by
  let eX := coordCLE X
  have hf_pi := isDefinableFunOn_pi_iff.1
    (hf.comp_continuousLinearEquiv eX (ContinuousLinearEquiv.refl ℝ ℝ))
  exact (((isDefinableFunOn_pi_iff.2
    (hf_pi.sqrt fun z hz ↦ hnn (eX z) hz)).comp_continuousLinearEquiv
    eX.symm (ContinuousLinearEquiv.refl ℝ ℝ)).mono hf.1 fun x hx ↦ by
      simpa using hx).of_eq fun _ _ ↦ by simp

private lemma isDefinableSet_le_of_mapOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Real.OMinimalStructure} {U : Set X} {f g : X → ℝ}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableSet D {x : X | x ∈ U ∧ f x ≤ g x} :=
  ⟨Module.finrank ℝ X, coordCLE X, (IsDefinable.le_fun
    (isDefinableFunOn_pi_iff.1
      (hf.comp_continuousLinearEquiv (coordCLE X) (ContinuousLinearEquiv.refl ℝ ℝ)))
    (isDefinableFunOn_pi_iff.1
      (hg.comp_continuousLinearEquiv (coordCLE X) (ContinuousLinearEquiv.refl ℝ ℝ)))).of_eq
    (by ext z; simp)⟩

private lemma isDefinableSet_lt_of_mapOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Real.OMinimalStructure} {U : Set X} {f g : X → ℝ}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableSet D {x : X | x ∈ U ∧ f x < g x} :=
  ⟨Module.finrank ℝ X, coordCLE X, (IsDefinable.lt_fun
    (isDefinableFunOn_pi_iff.1
      (hf.comp_continuousLinearEquiv (coordCLE X) (ContinuousLinearEquiv.refl ℝ ℝ)))
    (isDefinableFunOn_pi_iff.1
      (hg.comp_continuousLinearEquiv (coordCLE X) (ContinuousLinearEquiv.refl ℝ ℝ)))).of_eq
    (by ext z; simp)⟩

private lemma isDefinableSet_eq_of_mapOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Real.OMinimalStructure} {U : Set X} {f g : X → Y}
    (hf : IsDefinableMapOn D U f) (hg : IsDefinableMapOn D U g) :
    IsDefinableSet D {x : X | x ∈ U ∧ f x = g x} :=
  (((hf.sub hg).2.inter ((IsDefinableSet.univ D X).prod
    (IsDefinableSet.singleton D (0 : Y)))).exists_snd).of_eq (Set.ext fun _ ↦
      ⟨fun ⟨_, ⟨hxU, hy⟩, _, hy0⟩ ↦ ⟨hxU, sub_eq_zero.1 (hy.symm.trans hy0)⟩,
       fun ⟨hxU, hfg⟩ ↦ ⟨0, ⟨hxU, (sub_eq_zero.2 hfg).symm⟩, trivial, rfl⟩⟩)

private noncomputable def coordNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : ℝ := ‖(euclidCLE E).symm v‖

private lemma coordNorm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : 0 ≤ coordNorm E v := norm_nonneg _

private lemma coordNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} : coordNorm E v = 0 ↔ v = 0 := by simp [coordNorm]

private lemma coordNorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (v : E) : coordNorm E (c • v) = |c| * coordNorm E v := by
  simp [coordNorm, norm_smul]

private noncomputable def normUpperFactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  ‖(euclidCLE E : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ + 1

private noncomputable def coordUpperFactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  ‖((euclidCLE E).symm : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ + 1

private lemma normUpperFactor_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < normUpperFactor E := by unfold normUpperFactor; positivity

private lemma coordUpperFactor_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < coordUpperFactor E := by unfold coordUpperFactor; positivity

private lemma norm_le_normUpperFactor_mul_coordNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    ‖v‖ ≤ normUpperFactor E * coordNorm E v := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E := (euclidCLE E).toContinuousLinearMap
  have h1 : ‖v‖ ≤ ‖L‖ * coordNorm E v := by
    calc ‖v‖ = ‖L ((euclidCLE E).symm v)‖ :=
          congrArg norm ((euclidCLE E).apply_symm_apply v).symm
      _ ≤ ‖L‖ * coordNorm E v := L.le_opNorm _
  exact h1.trans
    (mul_le_mul_of_nonneg_right (by unfold normUpperFactor; linarith) (coordNorm_nonneg v))

private lemma coordNorm_le_coordUpperFactor_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    coordNorm E v ≤ coordUpperFactor E * ‖v‖ :=
  ((euclidCLE E).symm.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (by unfold coordUpperFactor; linarith) (norm_nonneg v))

private lemma norm_lt_of_coordNorm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} {r : ℝ} (h : coordNorm E v < r / normUpperFactor E) :
    ‖v‖ < r := by
  have hC := normUpperFactor_pos E
  exact (norm_le_normUpperFactor_mul_coordNorm v).trans_lt
    ((mul_lt_mul_of_pos_left h hC).trans_eq (mul_div_cancel₀ r hC.ne'))

private lemma coordNorm_lt_of_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} {r : ℝ} (h : ‖v‖ < r / coordUpperFactor E) :
    coordNorm E v < r := by
  have hC := coordUpperFactor_pos E
  exact (coordNorm_le_coordUpperFactor_mul_norm v).trans_lt
    ((mul_lt_mul_of_pos_left h hC).trans_eq (mul_div_cancel₀ r hC.ne'))

private lemma norm_le_of_coordNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {w : F} {v : E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : coordNorm F w ≤ (ε / (normUpperFactor F * coordUpperFactor E)) * coordNorm E v) :
    ‖w‖ ≤ ε * ‖v‖ := by
  have hCF := normUpperFactor_pos F; have hCE := coordUpperFactor_pos E
  calc ‖w‖ ≤ normUpperFactor F * coordNorm F w := norm_le_normUpperFactor_mul_coordNorm w
    _ ≤ normUpperFactor F * ((ε / (normUpperFactor F * coordUpperFactor E)) *
          (coordUpperFactor E * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left (coordNorm_le_coordUpperFactor_mul_norm v)
            (div_nonneg hε (mul_pos hCF hCE).le))) hCF.le
    _ = ε * ‖v‖ := by field_simp [hCF.ne', hCE.ne']

private lemma isDefinableMapOn_coordNorm (D : Real.OMinimalStructure) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsDefinableMapOn D Set.univ (coordNorm E) := by
  have hU : IsDefinableSet D (Set.univ : Set E) := IsDefinableSet.univ D E
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      IsDefinableMapOn D Set.univ (fun v : E ↦ (coordCLE E).symm v i) := fun i ↦
    IsDefinableMapOn.continuousLinearMap D hU
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (Module.finrank ℝ E))
        (φ := fun _ ↦ ℝ) i).comp ((coordCLE E).symm.toContinuousLinearMap))
  have hsq := isDefinableMapOn_sum_fin hU fun i ↦
    (isDefinableMapOn_mul (hcoord i) (hcoord i)).of_eq fun _ _ ↦ (sq _).symm
  refine (isDefinableMapOn_sqrt hsq (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).of_eq
    fun v _ ↦ ?_
  have heq : (euclidCLE E).symm v = WithLp.toLp 2 ((coordCLE E).symm v) := rfl
  rw [coordNorm, heq, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

end CoordinateHelpers

/-! ### Section 1: Semismoothness of Locally Lipschitz Definable Maps (Bolte–Daniilidis–Lewis) -/

section TameSemismoothness

private lemma isDefinableSet_Ioo (D : Real.OMinimalStructure) (a b : ℝ) :
    IsDefinableSet D (Ioo a b) :=
  (isDefinableSet_lt_of_mapOn (IsDefinableMapOn.const D (IsDefinableSet.univ D ℝ) a)
    (IsDefinableMapOn.id D (IsDefinableSet.univ D ℝ))).inter
    (isDefinableSet_lt_of_mapOn (IsDefinableMapOn.id D (IsDefinableSet.univ D ℝ))
      (IsDefinableMapOn.const D (IsDefinableSet.univ D ℝ) b)) |>.of_eq (by ext t; simp [mem_Ioo])

private lemma isDefinableMapOn_inv_Ioo (D : Real.OMinimalStructure) (δ : ℝ) :
    IsDefinableMapOn D (Ioo 0 δ) (fun t : ℝ ↦ t⁻¹) := by
  let I := Ioo 0 δ; have hI : IsDefinableSet D I := isDefinableSet_Ioo D 0 δ
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have h1 : D.IsDefinableFun (e1 ⁻¹' I) (fun u ↦ (u 0)⁻¹) :=
    (IsDefinableFun.proj (isDefinableSet_iff_forall.1 hI 1 e1) 0).inv fun _ hu ↦ ne_of_gt hu.1
  exact ((isDefinableFunOn_pi_iff.2 h1).comp_continuousLinearEquiv e1.symm
    (ContinuousLinearEquiv.refl ℝ ℝ)).mono hI (fun t ht ↦ by simpa [e1] using ht)
    |>.of_eq fun _ _ ↦ by simp [e1]

private lemma isDefinable₁On_of_mapOn_Ioo {D : Real.OMinimalStructure} {δ : ℝ} {f : ℝ → ℝ}
    (hf : IsDefinableMapOn D (Ioo 0 δ) f) :
    D.lang.IsDefinable₁On Set.univ f (Ioo 0 δ) := by
  rw [FirstOrder.Language.isDefinable₁On_iff]
  refine ⟨definable_lang_iff.2 (isDefinableSet_real_iff.1 hf.1), ?_⟩
  let e2 : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p ↦ ![p.1, p.2]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }
  exact definable_lang_iff.2 ((isDefinableSet_iff_forall.1 hf.2 2 e2).of_eq (Set.ext fun v ↦ by
    change (e2 v).1 ∈ Ioo 0 δ ∧ (e2 v).2 = f (e2 v).1 ↔ (v 0, v 1) ∈ Set.graphOn f (Ioo 0 δ)
    have he2 : e2 v = (v 0, v 1) := rfl
    rw [he2, Set.mem_graphOn]; exact and_congr_right fun _ ↦ eq_comm))

private lemma exists_tendsto_nhdsGT_zero_real {D : Real.OMinimalStructure} {δ M : ℝ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hf : IsDefinableMapOn D (Ioo 0 δ) f) (hbd : ∀ t ∈ Ioo 0 δ, |f t| ≤ M) :
    ∃ l : ℝ, Tendsto f (𝓝[>] 0) (𝓝 l) :=
  FirstOrder.Language.exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On ⟨hδ, le_rfl⟩
    (isDefinable₁On_of_mapOn_Ioo hf)
    ⟨-M, by rintro _ ⟨t, ht, rfl⟩; exact (abs_le.1 (hbd t ht)).1⟩
    ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (abs_le.1 (hbd t ht)).2⟩

private lemma exists_tendsto_nhdsGT_zero_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Real.OMinimalStructure} {δ M : ℝ} {γ : ℝ → E}
    (hδ : 0 < δ) (hγ : IsDefinableMapOn D (Ioo 0 δ) γ) (hbd : ∀ t ∈ Ioo 0 δ, ‖γ t‖ ≤ M) :
    ∃ v : E, Tendsto γ (𝓝[>] 0) (𝓝 v) := by
  let eE := coordCLE E
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∃ l : ℝ, Tendsto (fun t ↦ eE.symm (γ t) i) (𝓝[>] 0) (𝓝 l) := fun i ↦ by
    let p_i : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (Module.finrank ℝ E))
        (φ := fun _ ↦ ℝ) i).comp eE.symm.toContinuousLinearMap
    refine exists_tendsto_nhdsGT_zero_real hδ
      ((IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D E) p_i).comp hγ
        (mapsTo_univ _ _)) (M := ‖p_i‖ * max M 0) fun t ht ↦ ?_
    calc |p_i (γ t)| = ‖p_i (γ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p_i‖ * ‖γ t‖ := p_i.le_opNorm (γ t)
      _ ≤ ‖p_i‖ * max M 0 :=
          mul_le_mul_of_nonneg_left ((hbd t ht).trans (le_max_left _ _)) (norm_nonneg _)
  choose l hl using hcoord
  refine ⟨eE l, ((eE.continuous.tendsto l).comp (tendsto_pi_nhds.2 hl)).congr fun t ↦
    eE.apply_symm_apply (γ t)⟩

private lemma secant_tendsto_nhdsGT {t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a : ℝ ↦ (f t - f a) / (t - a)) (𝓝[>] 0) (𝓝 (f t / t)) := by
  have hnum : Tendsto (fun a : ℝ ↦ f t - f a) (𝓝[>] 0) (𝓝 (f t)) := by
    simpa using tendsto_const_nhds.sub hf0
  have hden : Tendsto (fun a : ℝ ↦ t - a) (𝓝[>] 0) (𝓝 t) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
  exact hnum.div hden ht.ne'

private lemma tendsto_clm_apply_nhdsGT {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B₁ : ℝ → E →L[ℝ] F} {B₀ : E →L[ℝ] F}
    {u : ℝ → E} {v : E} (hB₁ : Tendsto B₁ (𝓝[>] 0) (𝓝 B₀)) (hu : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun s ↦ B₁ s (u s)) (𝓝[>] 0) (𝓝 (B₀ v)) := by
  have h1 : Tendsto (fun s ↦ (B₁ s - B₀) (u s)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm0 : Tendsto (fun s ↦ ‖B₁ s - B₀‖ * ‖u s‖) (𝓝[>] 0) (𝓝 (0 * ‖v‖)) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hB₁).mul hu.norm
    rw [zero_mul] at hnorm0
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun s ↦ by simpa using (B₁ s - B₀).le_opNorm (u s)) hnorm0
  exact (zero_add (B₀ v)) ▸ (h1.add ((B₀.continuous.tendsto v).comp hu)).congr
    fun s ↦ by dsimp only [Function.comp_def]; rw [sub_apply, sub_add_cancel]

private lemma tendsto_inv_smul_of_dist_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ C : ℝ} (hρ : 0 < ρ) (_hC : 0 ≤ C) {g₀ g₁ : ℝ → F} {y₀ l : F}
    (hlim : Tendsto (fun s : ℝ ↦ s⁻¹ • (g₁ s - y₀)) (𝓝[>] 0) (𝓝 l))
    (hz_bnd : ∀ s ∈ Ioo 0 ρ, ‖g₀ s - g₁ s‖ ≤ C * s ^ 2) :
    Tendsto (fun s : ℝ ↦ s⁻¹ • (g₀ s - y₀)) (𝓝[>] 0) (𝓝 l) := by
  have herr : Tendsto (fun s : ℝ ↦ s⁻¹ • (g₀ s - g₁ s)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun s ↦ C * s)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ) fun _ _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ) fun s hs ↦ ?_)
      (by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
        nhdsWithin_le_nhds).const_mul C)
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.1.le)]
    calc s⁻¹ * ‖g₀ s - g₁ s‖ ≤ s⁻¹ * (C * s ^ 2) :=
          mul_le_mul_of_nonneg_left (hz_bnd s hs) (inv_nonneg.2 hs.1.le)
      _ = C * s := by rw [sq]; field_simp [hs.1.ne']
  simpa using (hlim.add herr).congr fun _ ↦ by rw [← smul_add, sub_add_sub_cancel']

private lemma exists_Ioo_differentiableAt_and_tendsto_deriv {D : Real.OMinimalStructure}
    {δ l : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ) (hf : IsDefinableMapOn D (Ioo 0 δ) f)
    (hlim : Tendsto (fun t : ℝ ↦ f t / t) (𝓝[>] 0) (𝓝 l)) :
    ∃ δ' ∈ Ioc 0 δ, (∀ t ∈ Ioo 0 δ', DifferentiableAt ℝ f t) ∧
      Tendsto (deriv f) (𝓝[>] 0) (𝓝 l) := by
  classical
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let U1 : Set (Fin 1 → ℝ) := e1 ⁻¹' Ioo 0 δ
  have hfin_nd : {t : ℝ | ![t] ∈ U1 ∧ ¬ DifferentiableAt ℝ f t}.Finite :=
    finite_not_differentiableAt_of_isDefinableFun (isOpen_Ioo.preimage e1.continuous)
      (isDefinableFunOn_pi_iff.1
        (hf.comp_continuousLinearEquiv e1 (ContinuousLinearEquiv.refl ℝ ℝ)))
  let Bnd : Set ℝ := {δ} ∪ ({t : ℝ | ![t] ∈ U1 ∧ ¬ DifferentiableAt ℝ f t} ∩ Ioo 0 δ)
  have hBnd_fin : Bnd.Finite := (finite_singleton δ).union (hfin_nd.inter_of_left _)
  have hBnd_ne : hBnd_fin.toFinset.Nonempty := ⟨δ, hBnd_fin.mem_toFinset.2 (Or.inl rfl)⟩
  let δ₁ : ℝ := hBnd_fin.toFinset.min' hBnd_ne
  have hδ₁_pos : 0 < δ₁ := by
    change 0 < hBnd_fin.toFinset.min' hBnd_ne
    rcases hBnd_fin.mem_toFinset.1 (Finset.min'_mem _ hBnd_ne) with h | ⟨_, ht⟩
    · rw [mem_singleton_iff.1 h]; exact hδ
    · exact ht.1
  have hδ₁_le : δ₁ ≤ δ := Finset.min'_le _ δ (hBnd_fin.mem_toFinset.2 (Or.inl rfl))
  have hdiff₁ : ∀ t ∈ Ioo 0 δ₁, DifferentiableAt ℝ f t := fun t ht ↦ by
    by_contra hnd
    exact ht.2.not_ge (Finset.min'_le _ t (hBnd_fin.mem_toFinset.2
      (Or.inr ⟨⟨⟨ht.1, ht.2.trans_le hδ₁_le⟩, hnd⟩, ht.1, ht.2.trans_le hδ₁_le⟩)))
  have hdf_def : IsDefinableMapOn D (Ioo 0 δ₁) (deriv f) := by
    have hfd := (isDefinableMapOn_fderiv isOpen_Ioo
      (hf.mono (isDefinableSet_Ioo D 0 δ₁) (Ioo_subset_Ioo_right hδ₁_le))).mono
      (isDefinableSet_Ioo D 0 δ₁) (fun t ht ↦ ⟨ht, hdiff₁ t ht⟩)
    refine ((IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D (ℝ →L[ℝ] ℝ))
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).comp hfd (mapsTo_univ _ _)).of_eq fun t ht ↦ ?_
    change fderiv ℝ f t 1 = deriv f t; rw [(hdiff₁ t ht).hasDerivAt.hasFDerivAt.fderiv]; simp
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t * (f t / t)) (𝓝[>] 0) (𝓝 (0 * l)) :=
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul hlim
    rw [zero_mul] at ht
    exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      using mul_div_cancel₀ (f t) ht0.ne')
  let M : ℝ := |l| + 2
  let Sbig : Set ℝ := {t ∈ Ioo 0 δ₁ | deriv f t ≤ -M} ∪ {t ∈ Ioo 0 δ₁ | M ≤ deriv f t}
  have hSbig_fupi : Sbig.IsFiniteUnionOfPointsAndIntervals := by
    have h1 := (isDefinableSet_real_iff.1 ((isDefinableSet_le_of_mapOn hdf_def
      (IsDefinableMapOn.const D (isDefinableSet_Ioo D 0 δ₁) (-M))).union
      (isDefinableSet_le_of_mapOn (IsDefinableMapOn.const D (isDefinableSet_Ioo D 0 δ₁) M)
        hdf_def))).isFiniteUnionOfPointsAndIntervals_fin_one
    convert h1 using 1; ext t; simp [Sbig]
  obtain ⟨δ₂, hδ₂_mem, hδ₂_cases⟩ := hSbig_fupi.exists_Ioc_subset_or_disjoint_Ioo hδ₁_pos
  rcases hδ₂_cases with hsub | hdisj
  · exfalso
    have hge : ∀ s ∈ Ioo 0 δ₂, M ≤ |deriv f s| := fun s hs ↦ by
      rcases hsub hs with ⟨_, hle⟩ | ⟨_, hge⟩
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl hge)
    have hsl_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t / t - l| < 1 :=
      ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (Iio_mem_nhds zero_lt_one)).mono
        fun _ ht ↦ by simpa [Real.norm_eq_abs] using ht
    obtain ⟨t, ht_Ioo, ht_lt⟩ :=
      (Filter.eventually_mem_set.2 (Filter.inter_mem (Ioo_mem_nhdsGT hδ₂_mem.1) hsl_lt)).exists
    have hev_mvt : ∀ᶠ a in 𝓝[>] (0 : ℝ), M ≤ |(f t - f a) / (t - a)| := by
      filter_upwards [Ioo_mem_nhdsGT ht_Ioo.1] with a ha
      have hsub_at : Icc a t ⊆ Ioo 0 δ₁ := fun _ hu ↦
        ⟨ha.1.trans_le hu.1, hu.2.trans_lt (ht_Ioo.2.trans_le hδ₂_mem.2)⟩
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f (deriv f) ha.2
        (fun u hu ↦ (hdiff₁ u (hsub_at hu)).continuousAt.continuousWithinAt)
        fun u hu ↦ (hdiff₁ u (hsub_at ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
      exact hce ▸ hge c ⟨ha.1.trans hc.1, hc.2.trans ht_Ioo.2⟩
    have hM_le : M ≤ |f t / t| := ge_of_tendsto (secant_tendsto_nhdsGT ht_Ioo.1 hf0).abs hev_mvt
    have := abs_sub_abs_le_abs_sub (f t / t) l
    linarith [show M = |l| + 2 from rfl, show |f t / t - l| < 1 from ht_lt]
  · have hbd₂ : ∀ s ∈ Ioo 0 δ₂, |deriv f s| ≤ M := fun s hs ↦ by
      by_contra hgt; push Not at hgt
      have hs1 : s ∈ Ioo 0 δ₁ := ⟨hs.1, hs.2.trans_le hδ₂_mem.2⟩
      exact Set.disjoint_left.1 hdisj hs (by
        rcases lt_abs.1 hgt with h1 | h2
        · exact Or.inr ⟨hs1, h1.le⟩
        · exact Or.inl ⟨hs1, by linarith⟩)
    obtain ⟨c, hc_lim⟩ := exists_tendsto_nhdsGT_zero_real hδ₂_mem.1
      (hdf_def.mono (isDefinableSet_Ioo D 0 δ₂) (Ioo_subset_Ioo_right hδ₂_mem.2)) hbd₂
    have hftc : Tendsto (fun t : ℝ ↦ f t / t) (𝓝[>] 0) (𝓝 c) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hev_c : ∀ᶠ s in 𝓝[>] (0 : ℝ), |deriv f s - c| < ε / 2 :=
        (Metric.tendsto_nhds.1 hc_lim (ε / 2) (half_pos hε)).mono fun _ hs ↦ by
          simpa [Real.dist_eq] using hs
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
        (hev_c.and (Ioo_mem_nhdsGT hδ₂_mem.1))
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
      have ht_mem : ∀ u ∈ Ioo 0 t, |deriv f u - c| < ε / 2 ∧ u ∈ Ioo 0 δ₂ := fun u hu ↦
        hr_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans ht.2,
          hu.1⟩
      have hev_le : ∀ᶠ a in 𝓝[>] (0 : ℝ), |(f t - f a) / (t - a) - c| ≤ ε / 2 := by
        filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
        have hsub_at : Icc a t ⊆ Ioo 0 δ₁ := fun u hu ↦ by
          rcases hu.2.eq_or_lt with rfl | hlt
          · exact ⟨ht.1, (hr_sub ⟨by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2,
              ht.1⟩).2.2.trans_le hδ₂_mem.2⟩
          · exact ⟨ha.1.trans_le hu.1,
              (ht_mem u ⟨ha.1.trans_le hu.1, hlt⟩).2.2.trans_le hδ₂_mem.2⟩
        obtain ⟨u, hu, hue⟩ := exists_hasDerivAt_eq_slope f (deriv f) ha.2
          (fun u hu ↦ (hdiff₁ u (hsub_at hu)).continuousAt.continuousWithinAt)
          fun u hu ↦ (hdiff₁ u (hsub_at ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
        exact hue ▸ (ht_mem u ⟨ha.1.trans hu.1, hu.2⟩).1.le
      have hle := le_of_tendsto ((secant_tendsto_nhdsGT ht.1 hf0).sub_const c).abs hev_le
      rw [Real.dist_eq]; linarith
    exact ⟨δ₂, ⟨hδ₂_mem.1, hδ₂_mem.2.trans hδ₁_le⟩,
      fun t ht ↦ hdiff₁ t ⟨ht.1, ht.2.trans_le hδ₂_mem.2⟩,
      tendsto_nhds_unique hftc hlim ▸ hc_lim⟩

private lemma exists_Ioo_differentiableAt_and_tendsto_deriv_map {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Real.OMinimalStructure} {δ : ℝ} {v : E} {γ : ℝ → E}
    (hδ : 0 < δ) (hγ : IsDefinableMapOn D (Ioo 0 δ) γ)
    (hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • γ t) (𝓝[>] 0) (𝓝 v)) :
    ∃ δ' ∈ Ioc 0 δ, (∀ t ∈ Ioo 0 δ', DifferentiableAt ℝ γ t) ∧
      Tendsto (deriv γ) (𝓝[>] 0) (𝓝 v) := by
  classical
  let eE := coordCLE E; let n := Module.finrank ℝ E
  let p_i : ∀ i : Fin n, E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) i).comp
      eE.symm.toContinuousLinearMap
  have hcoord : ∀ i : Fin n, ∃ δi ∈ Ioc 0 δ,
      (∀ t ∈ Ioo 0 δi, DifferentiableAt ℝ (fun s ↦ eE.symm (γ s) i) t) ∧
      Tendsto (deriv (fun s ↦ eE.symm (γ s) i)) (𝓝[>] 0) (𝓝 (eE.symm v i)) := fun i ↦
    exists_Ioo_differentiableAt_and_tendsto_deriv hδ
      ((IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D E) (p_i i)).comp hγ
        (mapsTo_univ _ _))
      ((((p_i i).continuous.tendsto v).comp hlim).congr fun s ↦ by
        simp [p_i, ContinuousLinearMap.proj_apply, div_eq_inv_mul])
  choose δi hδi_mem hδi_diff hδi_lim using hcoord
  let S : Finset ℝ := insert δ (Finset.univ.image δi)
  let δ' : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hδ'_pos : 0 < δ' := (Finset.lt_min'_iff S _).2 fun r hr ↦ by
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact hδ
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr'; exact (hδi_mem i).1
  have hdiff : ∀ t ∈ Ioo 0 δ', DifferentiableAt ℝ γ t := fun t ht ↦
    ((eE : (Fin n → ℝ) →L[ℝ] E).differentiableAt.comp t
      (differentiableAt_pi.2 fun i ↦ hδi_diff i t ⟨ht.1, ht.2.trans_le
        (Finset.min'_le S (δi i) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem δi (Finset.mem_univ i))))⟩)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (eE.apply_symm_apply (γ s)).symm)
  refine ⟨δ', ⟨hδ'_pos, Finset.min'_le S δ (Finset.mem_insert_self δ _)⟩, hdiff, ?_⟩
  have heE_lim := (eE.continuous.tendsto (eE.symm v)).comp (tendsto_pi_nhds.2 hδi_lim)
  rw [eE.apply_symm_apply] at heE_lim
  refine heE_lim.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hδ'_pos] with t ht
    change eE (fun i ↦ deriv (fun s ↦ eE.symm (γ s) i) t) = deriv γ t
    have hfun : (fun i : Fin n ↦ deriv (fun s ↦ eE.symm (γ s) i) t) = eE.symm (deriv γ t) :=
      funext fun i ↦ ((p_i i).hasFDerivAt.comp_hasDerivAt t (hdiff t ht).hasDerivAt).deriv
    rw [hfun, eE.apply_symm_apply])

private lemma definableFun_lang_add_real (D : Real.OMinimalStructure) :
    (∅ : Set ℝ).DefinableFun D.lang (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
  let R : Set (Fin 3 → ℝ) := {z | z 2 = z 0 + z 1}
  have hR : D.IsDefinable R :=
    (IsDefinable.poly_zero D (MvPolynomial.X 2 - MvPolynomial.X 0 - MvPolynomial.X 1)).of_eq (by
      ext z; simp only [R, mem_ofPred_eq, map_sub, MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith)
  rw [Set.DefinableFun, Set.empty_definable_iff]
  refine ⟨FirstOrder.Language.Relations.formula
    (R := (⟨R, hR⟩ : D.lang.Relations 3))
    ![FirstOrder.Language.Term.var (some (0 : Fin 2)),
      FirstOrder.Language.Term.var (some (1 : Fin 2)),
      FirstOrder.Language.Term.var none], Set.ext fun w ↦ ?_⟩
  simp only [Function.tupleGraph, mem_ofPred_eq, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.Relations.formula, FirstOrder.Language.Relations.boundedFormula,
    FirstOrder.Language.BoundedFormula.Realize]
  exact eq_comm

private lemma exists_definable_curve_selection_space {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {D : Real.OMinimalStructure} {S : Set X} (hS : IsDefinableSet D S)
    {x₀ : X} (hx₀ : x₀ ∈ _root_.closure S \ S) :
    ∃ (δ : ℝ) (γ : ℝ → X), 0 < δ ∧ ContinuousOn γ (Ioo 0 δ) ∧
      IsDefinableMapOn D (Ioo 0 δ) γ ∧ (∀ t ∈ Ioo 0 δ, γ t ∈ S) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 x₀) := by
  let eX := coordCLE X
  have hS_pi : (Set.univ : Set ℝ).Definable D.lang (eX ⁻¹' S) :=
    definable_lang_iff.2 (isDefinableSet_iff_forall.1 hS (Module.finrank ℝ X) eX)
  have hx₀_pi : eX.symm x₀ ∈ _root_.closure (eX ⁻¹' S) \ (eX ⁻¹' S) := by
    have hcl : _root_.closure (eX ⁻¹' S) = eX ⁻¹' _root_.closure S :=
      (eX.toHomeomorph.preimage_closure S).symm
    rw [hcl]; exact ⟨by simpa using hx₀.1, fun h ↦ hx₀.2 (by simpa using h)⟩
  obtain ⟨δ, c, hδ_pos, hc_lang, hc_cont, hc_mem, hc_lim⟩ :=
    FirstOrder.Language.exists_continuousOn_definable_curve_selection
      (definableFun_lang_add_real D) (fun z ↦ ⟨z / 2, add_halves z⟩) hS_pi hx₀_pi
  have hc_def_pi : D.IsDefinableMap Set.univ (fun v : Fin 1 → ℝ ↦ c (v 0)) := by
    refine ⟨IsDefinable.univ D 1, fun j ↦ ?_⟩
    let σ : Option (Fin 1) → Fin 2 := Option.elim' (Fin.last 1) Fin.castSucc
    have hgj : (Set.univ : Set ℝ).Definable D.lang
        {z : Fin 2 → ℝ | z (Fin.last 1) = c (Fin.init z 0) j} := by
      convert (hc_lang j).preimage_comp σ using 1
      ext z; simp only [σ, Fin.init_def]; exact eq_comm
    exact (definable_lang_iff.1 hgj).of_eq (by ext z; simp)
  let e1 : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hc_map : IsDefinableMapOn D Set.univ (fun t : ℝ ↦ eX (c t)) :=
    (((isDefinableMapOn_pi_iff.2 hc_def_pi).comp_continuousLinearEquiv e1 eX).mono
      (IsDefinableSet.univ D ℝ) (subset_univ _)).of_eq fun _ _ ↦ by simp [e1]
  have hlim_x₀ := (eX.continuous.tendsto (eX.symm x₀)).comp hc_lim
  rw [eX.apply_symm_apply] at hlim_x₀
  exact ⟨δ, fun t ↦ eX (c t), hδ_pos, eX.continuous.comp_continuousOn hc_cont,
    hc_map.mono (isDefinableSet_Ioo D 0 δ) (subset_univ _), hc_mem, hlim_x₀⟩

private lemma exists_definableMapOn_skolem {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Real.OMinimalStructure} {U : Set X} {R : Set (X × Y)}
    (hU : IsDefinableSet D U) (hR : IsDefinableSet D R)
    (hne : ∀ x ∈ U, ∃ y : Y, (x, y) ∈ R) :
    ∃ s : X → Y, IsDefinableMapOn D U s ∧ ∀ x ∈ U, (x, s x) ∈ R := by
  let eX := coordCLE X; let eY := coordCLE Y
  obtain ⟨s₀, hs₀_def, hs₀_sel⟩ :=
    exists_definableMap_skolem (isDefinableSet_iff_forall.1 hR _ (prodAppendCLE eX eY))
  have hs_univ : IsDefinableMapOn D Set.univ (fun x : X ↦ eY (s₀ (eX.symm x))) :=
    (((isDefinableMapOn_pi_iff.2 hs₀_def).comp_continuousLinearEquiv eX.symm eY).mono
      (IsDefinableSet.univ D X) (subset_univ _)).of_eq fun _ _ ↦ by simp
  refine ⟨fun x ↦ eY (s₀ (eX.symm x)), hs_univ.mono hU (subset_univ _), fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hne x hx
  have hmem := hs₀_sel (eX.symm x) ⟨eY.symm y, by
    change prodAppendCLE eX eY (Fin.append (eX.symm x) (eY.symm y)) ∈ R
    simpa [prodAppendCLE_apply, splitLeft_append, splitRight_append] using hy⟩
  change prodAppendCLE eX eY (Fin.append (eX.symm x) (s₀ (eX.symm x))) ∈ R at hmem
  simpa [prodAppendCLE_apply, splitLeft_append, splitRight_append] using hmem

section BDLMain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every locally Lipschitz map definable on a neighborhood of `x` in an o-minimal structure `D`
admits a right directional derivative `HasRightDirDerivAt G G' x`. -/
theorem exists_hasRightDirDerivAt_of_isDefinableMapOn {D : Real.OMinimalStructure}
    {U : Set E} {G : E → F} {x : E} (hU : U ∈ 𝓝 x) (hG : IsDefinableMapOn D U G)
    (hLip : VariationalAnalysis.LocallyLipschitzAt G x) :
    ∃ G' : E → F, HasRightDirDerivAt G G' x := by
  obtain ⟨K, UL, hUL, hKL⟩ := hLip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hUL)
  have hdir : ∀ v : E, ∃ w : F,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (G (x + t • v) - G x)) (𝓝[>] (0 : ℝ)) (𝓝 w) := fun v ↦ by
    let δ : ℝ := r / (‖v‖ + 1); have hδ : 0 < δ := div_pos hr (by positivity)
    have hsub : ∀ t ∈ Ioo 0 δ, x + t • v ∈ Metric.ball x r := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
        _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht.2 (by positivity)
        _ = r := div_mul_cancel₀ r (by positivity)
    let I := Ioo 0 δ; have hI : IsDefinableSet D I := isDefinableSet_Ioo D 0 δ
    have hGline : IsDefinableMapOn D I (fun t : ℝ ↦ G (x + t • v) - G x) :=
      (hG.comp ((IsDefinableMapOn.const D hI x).add (isDefinableMapOn_smul_map
        (IsDefinableMapOn.id D hI) (IsDefinableMapOn.const D hI v)))
        fun t ht ↦ (hball (hsub t ht)).1).sub (IsDefinableMapOn.const D hI (G x))
    refine exists_tendsto_nhdsGT_zero_map hδ
      (isDefinableMapOn_smul_map (isDefinableMapOn_inv_Ioo D δ) hGline)
      (M := (K : ℝ) * ‖v‖) fun t ht ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.1.le), ← dist_eq_norm]
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hKL) (x + t • v) (hball (hsub t ht)).2
      x (hball (Metric.mem_ball_self hr)).2
    rw [show dist (x + t • v) x = t * ‖v‖ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]] at hlip
    calc t⁻¹ * dist (G (x + t • v)) (G x)
        ≤ t⁻¹ * ((K : ℝ) * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 ht.1.le)
      _ = (K : ℝ) * ‖v‖ := by field_simp [ht.1.ne']
  choose G' hG' using hdir; exact ⟨G', hG'⟩

/-- **Bolte–Daniilidis–Lewis Theorem (2009, Theorem 1)**: on finite-dimensional real normed spaces,
every map `G : E → F` that is locally Lipschitz at `x` and definable on a neighborhood `U ∈ 𝓝 x` in
an arbitrary o-minimal structure `D : Real.OMinimalStructure` is semismooth at `x` with respect to
its Clarke generalized Jacobian `VariationalAnalysis.clarkeJacobian G`. -/
theorem isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn {D : Real.OMinimalStructure}
    {U : Set E} {G : E → F} {x : E} (hU : U ∈ 𝓝 x) (hG : IsDefinableMapOn D U G)
    (hLip : VariationalAnalysis.LocallyLipschitzAt G x) :
    IsSemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x := by
  obtain ⟨K, UL, hUL, hKL⟩ := hLip
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hUL)
  have hKL_ball : LipschitzOnWith K G (Metric.ball x r₀) := hKL.mono fun _ hy ↦ (hball₀ hy).2
  have hUSC : IsCompactUSCAt (VariationalAnalysis.clarkeJacobian G) x :=
    isCompactUSCAt_clarkeJacobian (Metric.ball_mem_nhds x hr₀) hKL_ball
  obtain ⟨G', hG'⟩ := exists_hasRightDirDerivAt_of_isDefinableMapOn hU hG ⟨K, UL, hUL, hKL⟩
  refine ⟨⟨K, Metric.ball x r₀, Metric.ball_mem_nhds x hr₀, hKL_ball⟩, hUSC, ⟨G', hG'⟩, ?_⟩
  have hCE₁ := normUpperFactor_pos E; have hCE₂ := coordUpperFactor_pos E
  have hCF₁ := normUpperFactor_pos F
  let r₁ : ℝ := r₀ / (2 * normUpperFactor E); have hr₁ : 0 < r₁ := div_pos hr₀ (by positivity)
  let V : Set E := {y : E | coordNorm E (y - x) < r₁}
  have hV_sub_ball : V ⊆ Metric.ball x (r₀ / 2) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact norm_lt_of_coordNorm_lt
      (by simpa [r₁, div_div, mul_comm] using show coordNorm E (y - x) < r₁ from hy)
  have hV_sub_r₀ : V ⊆ Metric.ball x r₀ := hV_sub_ball.trans (Metric.ball_subset_ball (by linarith))
  have hVo : IsOpen V := isOpen_Iio.preimage
    (continuous_norm.comp ((euclidCLE E).symm.continuous.comp (continuous_id.sub continuous_const)))
  have hV_def : IsDefinableSet D V := (isDefinableSet_lt_of_mapOn
    ((isDefinableMapOn_coordNorm D E).comp ((IsDefinableMapOn.id D (IsDefinableSet.univ D E)).sub
      (IsDefinableMapOn.const D (IsDefinableSet.univ D E) x)) (mapsTo_univ _ _))
    (IsDefinableMapOn.const D (IsDefinableSet.univ D E) r₁)).of_eq (by ext y; simp [V])
  have hG_V : IsDefinableMapOn D V G := hG.mono hV_def fun y hy ↦ (hball₀ (hV_sub_r₀ hy)).1
  have hBoul_small : ∀ ε₀ > 0, ∀ᶠ y in 𝓝 x, ∀ B ∈ VariationalAnalysis.bouligandJacobian G y,
      coordNorm F (G y - G x - B (y - x)) ≤ ε₀ * coordNorm E (y - x) := by
    intro ε₀ hε₀; by_contra hnot
    let S : Set (E × (E →L[ℝ] F)) :=
      {p | p.1 ∈ V ∧ p.1 ≠ x ∧ p.2 ∈ VariationalAnalysis.bouligandJacobian G p.1 ∧
        ε₀ * coordNorm E (p.1 - x) < coordNorm F (G p.1 - G x - p.2 (p.1 - x))}
    have hS_def : IsDefinableSet D S := by
      let fstEF : (E × (E →L[ℝ] F)) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E →L[ℝ] F)
      let W₀ : Set (E × (E →L[ℝ] F)) := {p | p.1 ∈ V}
      have hW₀ : IsDefinableSet D W₀ := hV_def.preimage_continuousLinearMap fstEF
      have hidW := IsDefinableMapOn.id D hW₀
      have hdx := (defFst hidW).sub (IsDefinableMapOn.const D hW₀ x)
      have hlhs := isDefinableMapOn_mul (IsDefinableMapOn.const D hW₀ ε₀)
        ((isDefinableMapOn_coordNorm D E).comp hdx (mapsTo_univ _ _))
      have hrhs := (isDefinableMapOn_coordNorm D F).comp
        (((hG_V.comp (defFst hidW) fun _ hp ↦ hp).sub (IsDefinableMapOn.const D hW₀ (G x))).sub
        (isDefinableMapOn_clm_apply (defSnd hidW) hdx)) (mapsTo_univ _ _)
      have hne_x : IsDefinableSet D {p : E × (E →L[ℝ] F) | p.1 ≠ x} :=
        ((IsDefinableSet.singleton D x).preimage_continuousLinearMap fstEF).compl.of_eq
          (Set.ext fun _ ↦ Iff.rfl)
      exact (((isDefinableSet_bouligandJacobian_on hVo hG_V).inter hne_x).inter
        (isDefinableSet_lt_of_mapOn hlhs hrhs)).of_eq
        (Set.ext fun _ ↦ ⟨fun ⟨⟨⟨h1, h3⟩, h2⟩, _, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
          fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h3⟩, h2⟩, h1, h4⟩⟩)
    have hfail : ∀ k : ℕ, ∃ y ∈ Metric.ball x ((k + 1 : ℝ)⁻¹) ∩ V,
        ∃ B ∈ VariationalAnalysis.bouligandJacobian G y,
          ε₀ * coordNorm E (y - x) < coordNorm F (G y - G x - B (y - x)) := fun k ↦ by
      by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset (Filter.inter_mem (Metric.ball_mem_nhds x (by positivity))
        (hVo.mem_nhds (by simp [V, coordNorm, hr₁]))) fun y hy B hB ↦ hall y hy B hB)
    choose yk hyk Bk hBk hgtk using hfail
    have hyk_ne : ∀ k, yk k ≠ x := fun k heq ↦ by
      have := hgtk k; simp [heq, coordNorm] at this
    have hyk_tend : Tendsto yk atTop (𝓝 x) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk ↦ (Metric.mem_ball.1 (hyk k).1).trans_le ?_⟩
      exact (inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans (by simpa [one_div] using hN.le)
    obtain ⟨B₀, _, φ, hφ, hB_lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) (K : ℝ)).tendsto_subseq
      fun k ↦ (Metric.mem_closedBall.2 (dist_zero_right (Bk k) ▸
        VariationalAnalysis.norm_le_of_mem_bouligandJacobian
          (Metric.isOpen_ball.mem_nhds (hV_sub_r₀ (hyk k).2)) hKL_ball (hBk k)))
    have hxB₀_cl : (x, B₀) ∈ _root_.closure S \ S :=
      ⟨mem_closure_iff_seq_limit.2 ⟨fun k ↦ (yk (φ k), Bk (φ k)),
        fun k ↦ ⟨(hyk (φ k)).2, hyk_ne (φ k), hBk (φ k), hgtk (φ k)⟩,
        (hyk_tend.comp hφ.tendsto_atTop).prodMk_nhds hB_lim⟩, fun hmem ↦ hmem.2.1 rfl⟩
    obtain ⟨δ₁, cv, hδ₁_pos, hcv_cont, hcv_def, hcv_mem, hcv_lim⟩ :=
      exists_definable_curve_selection_space hS_def hxB₀_cl
    let γ₀ : ℝ → E := fun t ↦ (cv t).1; let B_t : ℝ → E →L[ℝ] F := fun t ↦ (cv t).2
    let rfn : ℝ → ℝ := fun t ↦ coordNorm E (γ₀ t - x)
    have hγ₀_def : IsDefinableMapOn D (Ioo 0 δ₁) γ₀ := defFst hcv_def
    have hrfn_def : IsDefinableMapOn D (Ioo 0 δ₁) rfn :=
      (isDefinableMapOn_coordNorm D E).comp
        (hγ₀_def.sub (IsDefinableMapOn.const D (isDefinableSet_Ioo D 0 δ₁) x)) (mapsTo_univ _ _)
    have hrfn_cont : ContinuousOn rfn (Ioo 0 δ₁) :=
      (continuous_norm.comp ((euclidCLE E).symm.continuous.comp
        (continuous_fst.sub continuous_const))).comp_continuousOn hcv_cont
    have hrfn_pos : ∀ t ∈ Ioo 0 δ₁, 0 < rfn t := fun t ht ↦ lt_of_le_of_ne (coordNorm_nonneg _)
      fun h0 ↦ (hcv_mem t ht).2.1 (sub_eq_zero.1 (coordNorm_eq_zero_iff.1 h0.symm))
    have hrfn_lim0 : Tendsto rfn (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero (fun _ ↦ coordNorm_nonneg _) (fun t ↦ coordNorm_le_coordUpperFactor_mul_norm _)
        (by simpa using (((continuous_fst.tendsto (x, B₀)).comp
          hcv_lim).sub_const x).norm.const_mul (coordUpperFactor E))
    let t₁ : ℝ := δ₁ / 2; have ht₁_pos : 0 < t₁ := half_pos hδ₁_pos
    have ht₁_mem : t₁ ∈ Ioo 0 δ₁ := ⟨ht₁_pos, half_lt_self hδ₁_pos⟩
    let ρ : ℝ := rfn t₁; have hρ_pos : 0 < ρ := hrfn_pos t₁ ht₁_mem
    let Rinv : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo 0 t₁ ∧ rfn q.2 = q.1}
    have hRinv_def : IsDefinableSet D Rinv := by
      have hid_inv := IsDefinableMapOn.id D
        ((IsDefinableSet.univ D ℝ).prod (isDefinableSet_Ioo D 0 t₁))
      exact (isDefinableSet_eq_of_mapOn (hrfn_def.comp (defSnd hid_inv)
        fun _ hq ↦ ⟨hq.2.1, hq.2.2.trans ht₁_mem.2⟩) (defFst hid_inv)).of_eq
        (by ext q; simp [Rinv])
    have hRinv_ne : ∀ s ∈ Ioo 0 ρ, ∃ t : ℝ, (s, t) ∈ Rinv := fun s hs ↦ by
      obtain ⟨a, ha_Ioo, ha_lt⟩ := (Filter.eventually_mem_set.2 (Filter.inter_mem
        (Ioo_mem_nhdsGT ht₁_pos) (hrfn_lim0.eventually (Iio_mem_nhds hs.1)))).exists
      obtain ⟨t, ht_Icc, hrt⟩ := intermediate_value_Icc ha_Ioo.2.le
        (hrfn_cont.mono fun u hu ↦ ⟨ha_Ioo.1.trans_le hu.1, hu.2.trans_lt ht₁_mem.2⟩)
        ⟨ha_lt.le, hs.2.le⟩
      refine ⟨t, ⟨ha_Ioo.1.trans_le ht_Icc.1, lt_of_le_of_ne ht_Icc.2 ?_⟩, hrt⟩
      rintro rfl; exact hs.2.ne' hrt
    obtain ⟨τ, hτ_def, hτ_mem⟩ :=
      exists_definableMapOn_skolem (isDefinableSet_Ioo D 0 ρ) hRinv_def hRinv_ne
    have hτ_in_δ₁ : ∀ s ∈ Ioo 0 ρ, τ s ∈ Ioo 0 δ₁ := fun s hs ↦
      ⟨(hτ_mem s hs).1.1, (hτ_mem s hs).1.2.trans ht₁_mem.2⟩
    have hτ_lim0 : Tendsto τ (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨t₀, ht₀_lim⟩ := exists_tendsto_nhdsGT_zero_real hρ_pos hτ_def fun s hs ↦ by
        rw [abs_of_pos (hτ_mem s hs).1.1]; exact (hτ_mem s hs).1.2.le
      have ht₀_nn : 0 ≤ t₀ := ge_of_tendsto ht₀_lim
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ_pos) fun s hs ↦ (hτ_mem s hs).1.1.le)
      have ht₀_le : t₀ ≤ t₁ := le_of_tendsto ht₀_lim
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ_pos) fun s hs ↦ (hτ_mem s hs).1.2.le)
      rcases ht₀_nn.eq_or_lt with rfl | ht₀_pos
      · exact ht₀_lim
      · exfalso
        have ht₀_in : t₀ ∈ Ioo 0 δ₁ := ⟨ht₀_pos, ht₀_le.trans_lt ht₁_mem.2⟩
        have hr_id : Tendsto (fun s ↦ rfn (τ s)) (𝓝[>] 0) (𝓝 0) :=
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ_pos) fun s hs ↦ ((hτ_mem s hs).2).symm)
        exact (hrfn_pos t₀ ht₀_in).ne' (tendsto_nhds_unique
          ((hrfn_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀_in)).tendsto.comp ht₀_lim) hr_id)
    have hτ_gt0 : Tendsto τ (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hτ_lim0,
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ_pos) fun s hs ↦ (hτ_mem s hs).1.1⟩
    let γ₁ : ℝ → E := fun s ↦ γ₀ (τ s); let B₁ : ℝ → E →L[ℝ] F := fun s ↦ B_t (τ s)
    have hIρ : IsDefinableSet D (Ioo 0 ρ) := isDefinableSet_Ioo D 0 ρ
    have hγ₁_def : IsDefinableMapOn D (Ioo 0 ρ) γ₁ := hγ₀_def.comp hτ_def hτ_in_δ₁
    have hB₁_def : IsDefinableMapOn D (Ioo 0 ρ) B₁ := (defSnd hcv_def).comp hτ_def hτ_in_δ₁
    have hS_s : ∀ s ∈ Ioo 0 ρ, (γ₁ s, B₁ s) ∈ S := fun s hs ↦ hcv_mem (τ s) (hτ_in_δ₁ s hs)
    have hcn_γ₁ : ∀ s ∈ Ioo 0 ρ, coordNorm E (γ₁ s - x) = s := fun s hs ↦ (hτ_mem s hs).2
    have hB₁_lim : Tendsto B₁ (𝓝[>] 0) (𝓝 B₀) :=
      (continuous_snd.tendsto (x, B₀) |>.comp hcv_lim).comp hτ_gt0
    have hs_inv : IsDefinableMapOn D (Ioo 0 ρ) (fun s : ℝ ↦ s⁻¹) := isDefinableMapOn_inv_Ioo D ρ
    obtain ⟨v, hv_lim⟩ := exists_tendsto_nhdsGT_zero_map hρ_pos
      (isDefinableMapOn_smul_map hs_inv (hγ₁_def.sub (IsDefinableMapOn.const D hIρ x)))
      (M := normUpperFactor E) fun s hs ↦
        (norm_le_normUpperFactor_mul_coordNorm _).trans_eq (by
          rw [coordNorm_smul, abs_of_pos (inv_pos.2 hs.1), hcn_γ₁ s hs, inv_mul_cancel₀ hs.1.ne',
            mul_one])
    have hGγ₁_def : IsDefinableMapOn D (Ioo 0 ρ) (fun s ↦ G (γ₁ s) - G x) :=
      (hG_V.comp hγ₁_def fun s hs ↦ (hS_s s hs).1).sub (IsDefinableMapOn.const D hIρ (G x))
    obtain ⟨w, hw_lim⟩ := exists_tendsto_nhdsGT_zero_map hρ_pos
      (isDefinableMapOn_smul_map hs_inv hGγ₁_def) (M := (K : ℝ) * normUpperFactor E)
      fun s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.1.le), ← dist_eq_norm]
        have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hKL_ball) (γ₁ s)
          (hV_sub_r₀ (hS_s s hs).1) x (Metric.mem_ball_self hr₀)
        have hd : dist (γ₁ s) x ≤ normUpperFactor E * s := by
          rw [dist_eq_norm]
          exact (norm_le_normUpperFactor_mul_coordNorm (γ₁ s - x)).trans_eq (by rw [hcn_γ₁ s hs])
        calc s⁻¹ * dist (G (γ₁ s)) (G x)
            ≤ s⁻¹ * ((K : ℝ) * (normUpperFactor E * s)) := mul_le_mul_of_nonneg_left
              (hlip.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)) (inv_nonneg.2 hs.1.le)
          _ = (K : ℝ) * normUpperFactor E := by field_simp [hs.1.ne']
    have hw_eq : w = B₀ v := by
      have hnorm_le : ∀ η > 0, ‖w - B₀ v‖ ≤ normUpperFactor (E →L[ℝ] F) * η * ‖v‖ := by
        intro η hη
        let Rη : Set (ℝ × E) := {q | q.1 ∈ Ioo 0 ρ ∧ q.2 ∈ V ∧ DifferentiableAt ℝ G q.2 ∧
          coordNorm E (q.2 - γ₁ q.1) < q.1 ^ 2 ∧
          coordNorm (E →L[ℝ] F) (fderiv ℝ G q.2 - B₁ q.1) < η}
        have hRη_def : IsDefinableSet D Rη := by
          have hid_η := IsDefinableMapOn.id D
            (hIρ.prod (isDefinableSet_differentiableAt_on hVo hG_V))
          have hs_η := defFst hid_η; have hz_η := defSnd hid_η
          have hc1 := isDefinableSet_lt_of_mapOn ((isDefinableMapOn_coordNorm D E).comp
            (hz_η.sub (hγ₁_def.comp hs_η fun _ hq ↦ hq.1)) (mapsTo_univ _ _))
            ((isDefinableMapOn_mul hs_η hs_η).of_eq fun _ _ ↦ (sq _).symm)
          have hc2 := isDefinableSet_lt_of_mapOn ((isDefinableMapOn_coordNorm D (E →L[ℝ] F)).comp
            (((isDefinableMapOn_fderiv hVo hG_V).comp hz_η fun _ hq ↦ hq.2).sub
              (hB₁_def.comp hs_η fun _ hq ↦ hq.1)) (mapsTo_univ _ _))
            (IsDefinableMapOn.const D (hIρ.prod (isDefinableSet_differentiableAt_on hVo hG_V)) η)
          exact (hc1.inter hc2).of_eq (by ext q; simp [Rη]; tauto)
        have hRη_ne : ∀ s ∈ Ioo 0 ρ, ∃ z : E, (s, z) ∈ Rη := fun s hs ↦ by
          obtain ⟨u, hu_lim, hu_diff, hfu_lim⟩ :=
            VariationalAnalysis.mem_bouligandJacobian_iff.1 (hS_s s hs).2.2.1
          obtain ⟨m, hm1, hm2, hm3⟩ := ((hu_lim.eventually (hVo.mem_nhds (hS_s s hs).1)).and
            (((tendsto_iff_norm_sub_tendsto_zero.1 hu_lim).eventually
              (Iio_mem_nhds (div_pos (sq_pos_of_pos hs.1) hCE₂))).and
            ((tendsto_iff_norm_sub_tendsto_zero.1 hfu_lim).eventually
              (Iio_mem_nhds (div_pos hη (coordUpperFactor_pos (E →L[ℝ] F))))))).exists
          exact ⟨u m, hs, hm1, hu_diff m, coordNorm_lt_of_norm_lt hm2, coordNorm_lt_of_norm_lt hm3⟩
        obtain ⟨zη, hzη_def, hzη_mem⟩ := exists_definableMapOn_skolem hIρ hRη_def hRη_ne
        have hzη_sec : Tendsto (fun s : ℝ ↦ s⁻¹ • (zη s - x)) (𝓝[>] 0) (𝓝 v) :=
          tendsto_inv_smul_of_dist_sq hρ_pos hCE₁.le (g₀ := zη) (g₁ := γ₁) (y₀ := x)
            hv_lim fun s hs ↦
              (norm_le_normUpperFactor_mul_coordNorm _).trans
                (mul_le_mul_of_nonneg_left (hzη_mem s hs).2.2.2.1.le hCE₁.le)
        have hGzη_sec : Tendsto (fun s : ℝ ↦ s⁻¹ • (G (zη s) - G x)) (𝓝[>] 0) (𝓝 w) :=
          tendsto_inv_smul_of_dist_sq hρ_pos (mul_nonneg K.coe_nonneg hCE₁.le)
            (g₀ := fun s ↦ G (zη s)) (g₁ := fun s ↦ G (γ₁ s)) (y₀ := G x) hw_lim fun s hs ↦ by
              rw [← dist_eq_norm]
              have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hKL_ball) (zη s)
                (hV_sub_r₀ (hzη_mem s hs).2.1) (γ₁ s) (hV_sub_r₀ (hS_s s hs).1)
              have hn : dist (zη s) (γ₁ s) ≤ normUpperFactor E * s ^ 2 := by
                rw [dist_eq_norm]; exact (norm_le_normUpperFactor_mul_coordNorm _).trans
                  (mul_le_mul_of_nonneg_left (hzη_mem s hs).2.2.2.1.le hCE₁.le)
              exact hlip.trans (by
                simpa [mul_assoc] using mul_le_mul_of_nonneg_left hn K.coe_nonneg)
        obtain ⟨ρ₁, hρ₁_mem, hzη_diff, hzη_dlim⟩ :=
          exists_Ioo_differentiableAt_and_tendsto_deriv_map hρ_pos
            (hzη_def.sub (IsDefinableMapOn.const D hIρ x)) hzη_sec
        obtain ⟨ρ₂, hρ₂_mem, _, hGzη_dlim⟩ :=
          exists_Ioo_differentiableAt_and_tendsto_deriv_map hρ_pos
            ((hG_V.comp hzη_def fun s hs ↦ (hzη_mem s hs).2.1).sub
              (IsDefinableMapOn.const D hIρ (G x))) hGzη_sec
        refine le_of_tendsto_of_tendsto
          (hGzη_dlim.sub (tendsto_clm_apply_nhdsGT hB₁_lim hzη_dlim)).norm
          (hzη_dlim.norm.const_mul _) ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min hρ₁_mem.1 hρ₂_mem.1)] with s hs
        have hsρ₁ : s ∈ Ioo 0 ρ₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
        have hsρ : s ∈ Ioo 0 ρ := ⟨hs.1, hsρ₁.2.trans_le hρ₁_mem.2⟩
        have hd_z : HasDerivAt zη (deriv (fun u ↦ zη u - x) s) s := by
          simpa using (hzη_diff s hsρ₁).hasDerivAt.add_const x
        have hchain : deriv (fun x_1 ↦ (G ∘ zη) x_1 - G x) s =
            fderiv ℝ G (zη s) (deriv (fun u ↦ zη u - x) s) :=
          ((((hzη_mem s hsρ).2.2.1.hasFDerivAt).comp_hasDerivAt s hd_z).sub_const (G x)).deriv
        rw [hchain, ← sub_apply]
        calc ‖(fderiv ℝ G (zη s) - B₁ s) (deriv (fun u ↦ zη u - x) s)‖
            ≤ ‖fderiv ℝ G (zη s) - B₁ s‖ * ‖deriv (fun u ↦ zη u - x) s‖ :=
              (fderiv ℝ G (zη s) - B₁ s).le_opNorm _
          _ ≤ (normUpperFactor (E →L[ℝ] F) * η) * ‖deriv (fun u ↦ zη u - x) s‖ :=
              mul_le_mul_of_nonneg_right ((norm_le_normUpperFactor_mul_coordNorm _).trans
                (mul_le_mul_of_nonneg_left (hzη_mem s hsρ).2.2.2.2.le
                  (normUpperFactor_pos (E →L[ℝ] F)).le)) (norm_nonneg _)
      have h0 : ‖w - B₀ v‖ ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hCL_pos := normUpperFactor_pos (E →L[ℝ] F)
        let C := normUpperFactor (E →L[ℝ] F) * (‖v‖ + 1)
        have hη_pos : 0 < ‖w - B₀ v‖ / (2 * C) :=
          div_pos hpos (mul_pos two_pos (mul_pos hCL_pos (by positivity)))
        have hle := hnorm_le (‖w - B₀ v‖ / (2 * C)) hη_pos
        have hlt : normUpperFactor (E →L[ℝ] F) * (‖w - B₀ v‖ / (2 * C)) * ‖v‖ < ‖w - B₀ v‖ :=
          calc normUpperFactor (E →L[ℝ] F) * (‖w - B₀ v‖ / (2 * C)) * ‖v‖
              ≤ normUpperFactor (E →L[ℝ] F) * (‖w - B₀ v‖ / (2 * C)) * (‖v‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCL_pos.le hη_pos.le)
            _ = ‖w - B₀ v‖ / 2 := by
                have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
                dsimp only [C]; field_simp [hCL_pos.ne', hv1]
            _ < ‖w - B₀ v‖ := half_lt_self hpos
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
    have hrem_lim : Tendsto
        (fun s : ℝ ↦ coordNorm F (s⁻¹ • (G (γ₁ s) - G x) - B₁ s (s⁻¹ • (γ₁ s - x))))
        (𝓝[>] 0) (𝓝 (coordNorm F (w - B₀ v))) :=
      ((continuous_norm.comp (euclidCLE F).symm.continuous).tendsto (w - B₀ v)).comp
        (hw_lim.sub (tendsto_clm_apply_nhdsGT hB₁_lim hv_lim))
    rw [hw_eq, sub_self, show coordNorm F 0 = 0 by simp [coordNorm]] at hrem_lim
    have hev_ge : ∀ᶠ s : ℝ in 𝓝[>] 0,
        ε₀ ≤ coordNorm F (s⁻¹ • (G (γ₁ s) - G x) - B₁ s (s⁻¹ • (γ₁ s - x))) := by
      filter_upwards [Ioo_mem_nhdsGT hρ_pos] with s hs
      have hgt := (hS_s s hs).2.2.2; rw [hcn_γ₁ s hs] at hgt
      rw [show s⁻¹ • (G (γ₁ s) - G x) - B₁ s (s⁻¹ • (γ₁ s - x)) =
          s⁻¹ • (G (γ₁ s) - G x - B₁ s (γ₁ s - x)) by rw [map_smul, ← smul_sub],
        coordNorm_smul, abs_of_pos (inv_pos.2 hs.1)]
      calc ε₀ = s⁻¹ * (ε₀ * s) := by field_simp [hs.1.ne']
        _ ≤ s⁻¹ * coordNorm F (G (γ₁ s) - G x - B₁ s (γ₁ s - x)) :=
            mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.2 hs.1.le)
    exact hε₀.not_ge (ge_of_tendsto hrem_lim hev_ge)
  intro ε hε
  let ε₀ : ℝ := ε / (normUpperFactor F * coordUpperFactor E)
  have hadd0 : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  filter_upwards [hadd0.eventually (hBoul_small ε₀ (div_pos hε (mul_pos hCF₁ hCE₂)))] with h hh M hM
  let T : Set (E →L[ℝ] F) := {A | ‖G (x + h) - G x - A h‖ ≤ ε * ‖h‖}
  have hB_bound : VariationalAnalysis.bouligandJacobian G (x + h) ⊆ T := fun B hB ↦ by
    have h1 := hh B hB; rw [add_sub_cancel_left] at h1; exact norm_le_of_coordNorm_le hε.le h1
  have hT_conv : Convex ℝ T := fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ by
    change ‖G (x + h) - G x - (a • A₁ + b • A₂) h‖ ≤ ε * ‖h‖
    have hid : G (x + h) - G x - (a • A₁ + b • A₂) h =
        a • (G (x + h) - G x - A₁ h) + b • (G (x + h) - G x - A₂ h) := by
      simp only [add_apply, smul_apply]
      conv_lhs => rw [← one_smul ℝ (G (x + h) - G x), ← hab, add_smul]
      rw [smul_sub, smul_sub]; module
    rw [hid]
    calc ‖a • (G (x + h) - G x - A₁ h) + b • (G (x + h) - G x - A₂ h)‖
        ≤ ‖a • (G (x + h) - G x - A₁ h)‖ + ‖b • (G (x + h) - G x - A₂ h)‖ := norm_add_le _ _
      _ = a * ‖G (x + h) - G x - A₁ h‖ + b * ‖G (x + h) - G x - A₂ h‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ε * ‖h‖) + b * (ε * ‖h‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hA₁ ha) (mul_le_mul_of_nonneg_left hA₂ hb)
      _ = ε * ‖h‖ := by rw [← add_mul, hab, one_mul]
  exact convexHull_min hB_bound hT_conv (VariationalAnalysis.mem_clarkeJacobian_iff.1 hM)

/-- Global-domain specialization of `isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn`. -/
theorem isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn_univ {D : Real.OMinimalStructure}
    {G : E → F} {x : E} (hG : IsDefinableMapOn D Set.univ G)
    (hLip : VariationalAnalysis.LocallyLipschitzAt G x) :
    IsSemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x :=
  isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn Filter.univ_mem hG hLip

/-- Scalar specialization of Bolte–Daniilidis–Lewis Theorem 1 with respect to
`VariationalAnalysis.clarkeSubdiff`. -/
theorem isSemismoothWrtAt_clarkeSubdiff_of_isDefinableMapOn {D : Real.OMinimalStructure}
    {U : Set E} {f : E → ℝ} {x : E} (hU : U ∈ 𝓝 x) (hf : IsDefinableMapOn D U f)
    (hLip : VariationalAnalysis.LocallyLipschitzAt f x) :
    IsSemismoothWrtAt f (VariationalAnalysis.clarkeSubdiff f) x := by
  obtain ⟨K, UL, hUL, hKL⟩ := hLip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hUL)
  have hss := isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn hU hf ⟨K, UL, hUL, hKL⟩
  have heq_on : ∀ y ∈ Metric.ball x r,
      VariationalAnalysis.clarkeJacobian f y = VariationalAnalysis.clarkeSubdiff f y := fun y hy ↦
    VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff
      (VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.1
        ⟨K, Metric.ball x r, Metric.isOpen_ball.mem_nhds hy, hKL.mono fun _ hz ↦ (hball hz).2⟩)
  have hx_eq := heq_on x (Metric.mem_ball_self hr)
  refine ⟨hss.1, ⟨hx_eq ▸ hss.2.1.1, fun ε hε ↦ ?_⟩, hss.2.2.1, fun ε hε ↦ ?_⟩
  · filter_upwards [Metric.ball_mem_nhds x hr, hss.2.1.2 ε hε] with y hy h1
    rwa [← heq_on y hy, ← hx_eq]
  · have hadd0 : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
    filter_upwards [hadd0.eventually (Metric.ball_mem_nhds x hr), hss.2.2.2 ε hε] with h hh h1 M hM
    exact h1 M (by rwa [heq_on (x + h) hh])

end BDLMain

/-- Coordinate-space specialization of Bolte–Daniilidis–Lewis Theorem 1 on `Fin n → ℝ`. -/
theorem isSemismoothWrtAt_clarkeJacobian_of_isDefinableMap {D : Real.OMinimalStructure}
    {n m : ℕ} {U : Set (Fin n → ℝ)} {G : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hU : U ∈ 𝓝 x) (hG : D.IsDefinableMap U G)
    (hLip : VariationalAnalysis.LocallyLipschitzAt G x) :
    IsSemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x :=
  isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn hU (isDefinableMapOn_pi_iff.2 hG) hLip

/-- Euclidean-space specialization of Bolte–Daniilidis–Lewis Theorem 1 on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isSemismoothWrtAt_clarkeJacobian_euclideanSpace {D : Real.OMinimalStructure}
    {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ 𝓝 x) (hG : IsDefinableMapOn D U G)
    (hLip : VariationalAnalysis.LocallyLipschitzAt G x) :
    IsSemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x :=
  isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn hU hG hLip

end TameSemismoothness

/-! ### Section 2: Semialgebraic Positive Witness and Non-Tame Sharpness Witness -/

section Witnesses

/-- **Semialgebraic Subdifferential and Semismoothness Witness on `EuclideanSpace ℝ (Fin 2)`**:
the `ℓ¹` norm `f(x) = ((|x 0| + |x 1| : ℝ) : EReal)` is definable in
`Real.semialgebraicOMinimalStructure` with definable Hilbert convex subdifferential, Fréchet
subdifferential, and Mordukhovich limiting subdifferential, while the nonsmooth semialgebraic
ReLU-absolute map `G(x) = (max 0 (x 0), |x 1|)` has a definable Clarke generalized Jacobian and is
semismooth everywhere with respect to `VariationalAnalysis.clarkeJacobian G`. -/
theorem exists_semialgebraic_subdifferential_and_semismooth_witness :
    let D := Real.semialgebraicOMinimalStructure
    let E2 := EuclideanSpace ℝ (Fin 2)
    let f : E2 → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let G : E2 → E2 := fun x ↦ WithLp.toLp 2 ![max 0 (x 0), |x 1|]
    IsDefinableERealIn D f ∧
    IsDefinableSetValued D (TauCeti.subdifferential (innerₗ E2) f) ∧
    IsDefinableSetValued D (VariationalAnalysis.frechetSubdiff f) ∧
    IsDefinableSetValued D (VariationalAnalysis.limitingSubdiff f) ∧
    IsDefinableSetValued D (VariationalAnalysis.clarkeJacobian G) ∧
    ¬ DifferentiableAt ℝ G 0 ∧
    ∀ x : E2, IsSemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x := by
  let D := Real.semialgebraicOMinimalStructure; let E2 := EuclideanSpace ℝ (Fin 2)
  let f : E2 → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
  let G : E2 → E2 := fun x ↦ WithLp.toLp 2 ![max 0 (x 0), |x 1|]
  let e2 : (Fin 2 → ℝ) ≃L[ℝ] E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have habs_pi : ∀ j : Fin 2, D.IsDefinableFun Set.univ (fun u : Fin 2 → ℝ ↦ |u j|) := fun j ↦
    (IsDefinableFun.proj (IsDefinable.univ D 2) j).abs
  have hf_real : IsDefinableMapOn D Set.univ (fun x : E2 ↦ |x 0| + |x 1|) :=
    (((isDefinableFunOn_pi_iff.2 ((habs_pi 0).add (habs_pi 1))).comp_continuousLinearEquiv e2.symm
      (ContinuousLinearEquiv.refl ℝ ℝ)).mono (IsDefinableSet.univ D E2) (subset_univ _)).of_eq
      fun _ _ ↦ rfl
  have hf_def : IsDefinableERealIn D f :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, hf_real.2.of_eq (Set.ext fun p ↦ by
      simp only [mem_ofPred_eq, mem_univ, true_and, f, EReal.coe_eq_coe_iff, eq_comm])⟩
  have hG_def : IsDefinableMapOn D Set.univ G := by
    have hpi : D.IsDefinableMap Set.univ (fun u : Fin 2 → ℝ ↦ ![max (0 : ℝ) (u 0), |u 1|]) := by
      refine ⟨IsDefinable.univ D 2, fun i ↦ ?_⟩
      fin_cases i
      · exact ((IsDefinableFun.const (IsDefinable.univ D 2) 0).sup
          (IsDefinableFun.proj (IsDefinable.univ D 2) 0)).congr fun _ _ ↦ rfl
      · exact (habs_pi 1).congr fun _ _ ↦ rfl
    exact ((isDefinableMapOn_pi_iff.2 hpi).comp_continuousLinearEquiv e2.symm e2).mono
      (IsDefinableSet.univ D E2) (subset_univ _) |>.of_eq fun _ _ ↦ rfl
  have hG_lip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · change ‖max 0 (x 0) - max 0 (y 0)‖ ^ 2 ≤ ‖x 0 - y 0‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases le_total 0 (x 0) with hx | hx <;> rcases le_total 0 (y 0) with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
          abs_of_nonneg (sub_nonneg.2 (hy.trans hx))]; linarith
      · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
          abs_of_nonpos (sub_nonpos.2 (hx.trans hy))]; linarith
      · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · change ‖|x 1| - |y 1|‖ ^ 2 ≤ ‖x 1 - y 1‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (x 1) (y 1)) 2
  have hG_ndiff : ¬ DifferentiableAt ℝ G 0 := fun hd ↦ by
    have hdir := hd.hasFDerivAt.hasRightDirDerivAt; let v : E2 := WithLp.toLp 2 ![1, 0]
    have hp : Tendsto (fun t : ℝ ↦ t⁻¹ • (G (0 + t • v) - G 0)) (𝓝[>] 0) (𝓝 v) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        ext i; fin_cases i
        · change 1 = t⁻¹ * (max 0 (0 + t * 1) - max 0 0)
          rw [zero_add, mul_one, max_eq_right ht.le, max_self, sub_zero, inv_mul_cancel₀ ht.ne']
        · change 0 = t⁻¹ * (|0 + t * 0| - |(0 : ℝ)|); simp)
    have hm : Tendsto (fun t : ℝ ↦ t⁻¹ • (G (0 + t • (-v)) - G 0)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        ext i; fin_cases i
        · change 0 = t⁻¹ * (max 0 (0 + t * (-1)) - max 0 0)
          rw [zero_add, mul_neg_one, max_eq_left (neg_nonpos.2 ht.le), max_self, sub_zero, mul_zero]
        · change 0 = t⁻¹ * (|0 + t * (-0)| - |(0 : ℝ)|); simp)
    have hLnv := tendsto_nhds_unique (hdir (-v)) hm
    rw [map_neg, tendsto_nhds_unique (hdir v) hp, neg_eq_zero] at hLnv
    have hv0 := congrArg (fun u : E2 ↦ u 0) hLnv; simp [v] at hv0
  exact ⟨hf_def, isDefinableSetValued_subdifferential_inner hf_def,
    isDefinableSetValued_frechetSubdiff hf_def, isDefinableSetValued_limitingSubdiff hf_def,
    isDefinableSetValued_clarkeJacobian hG_def, hG_ndiff,
    fun x ↦ isSemismoothWrtAt_clarkeJacobian_of_isDefinableMapOn_univ hG_def
      (hG_lip.locallyLipschitzAt x)⟩

/-- **Sharpness of O-Minimal Definability in Bolte–Daniilidis–Lewis Theorem 1**: for the geometric
sequence `S = {0} ∪ {(4 : ℝ)⁻¹ ^ k | k : ℕ}`, the Euclidean distance `g(t) = Metric.infDist t S`
is globally `1`-Lipschitz (`LipschitzWith 1 g`), yet fails to admit a right directional derivative
at `0` and fails to be semismooth at `0` with respect to `VariationalAnalysis.clarkeJacobian g`. -/
theorem lipschitzWith_one_not_semismoothWrtAt_infDist_geometric :
    let S : Set ℝ := {0} ∪ {t : ℝ | ∃ k : ℕ, t = (4 : ℝ)⁻¹ ^ k}
    let g : ℝ → ℝ := fun t ↦ Metric.infDist t S
    LipschitzWith 1 g ∧
    (¬ ∃ D : ℝ → ℝ, HasRightDirDerivAt g D 0) ∧
    ¬ IsSemismoothWrtAt g (VariationalAnalysis.clarkeJacobian g) 0 := by
  let S : Set ℝ := {0} ∪ {t : ℝ | ∃ k : ℕ, t = (4 : ℝ)⁻¹ ^ k}
  let g : ℝ → ℝ := fun t ↦ Metric.infDist t S
  have hg0 : g 0 = 0 := Metric.infDist_zero_of_mem (Or.inl rfl)
  have hndir : ¬ ∃ D : ℝ → ℝ, HasRightDirDerivAt g D 0 := by
    rintro ⟨D, hD⟩; have hD1 := hD 1
    let tk : ℕ → ℝ := fun k ↦ (4 : ℝ)⁻¹ ^ k; let sk : ℕ → ℝ := fun k ↦ (5 / 8 : ℝ) * tk k
    have hpow_pos : ∀ k : ℕ, 0 < tk k := fun k ↦ by dsimp only [tk]; positivity
    have hpow_lim : Tendsto tk atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hD1_eq0 : D 1 = 0 := tendsto_nhds_unique
      ((hD1.comp (tendsto_nhdsWithin_iff.2 ⟨hpow_lim, .of_forall hpow_pos⟩)).congr fun k ↦ by
        simp [g, hg0, Metric.infDist_zero_of_mem (show tk k ∈ S from Or.inr ⟨k, rfl⟩)])
      tendsto_const_nhds
    have hsk_ge : ∀ k : ℕ, (3 / 8 : ℝ) * tk k ≤ g (sk k) := fun k ↦
      (Metric.le_infDist ⟨0, Or.inl rfl⟩).2 fun y hy ↦ by
        rcases hy with rfl | ⟨m, rfl⟩
        · rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) (hpow_pos k))]
          change (3 / 8 : ℝ) * tk k ≤ (5 / 8 : ℝ) * tk k; linarith [hpow_pos k]
        · rw [Real.dist_eq]
          rcases le_or_gt m k with hmk | hkm
          · have h1 : (4 : ℝ)⁻¹ ^ k ≤ (4 : ℝ)⁻¹ ^ m :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk
            have h2 : (3 / 8 : ℝ) * tk k ≤ (4 : ℝ)⁻¹ ^ m - sk k := by dsimp only [sk, tk]; linarith
            exact h2.trans (le_abs.2 (Or.inr (by linarith)))
          · have h1 : (4 : ℝ)⁻¹ ^ m ≤ (4 : ℝ)⁻¹ ^ (k + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
            have h2 : (3 / 8 : ℝ) * tk k ≤ sk k - (4 : ℝ)⁻¹ ^ m := by
              dsimp only [sk, tk]; rw [pow_succ] at h1; linarith
            exact h2.trans (le_abs_self _)
    have hsk_quot : ∀ k : ℕ, (3 / 5 : ℝ) ≤ (sk k)⁻¹ • (g (0 + sk k • (1 : ℝ)) - g 0) := fun k ↦ by
      have hpos := hpow_pos k; have hspos : 0 < sk k := mul_pos (by norm_num) hpos
      simp only [zero_add, smul_eq_mul, mul_one, hg0, sub_zero]
      calc (3 / 5 : ℝ) = (sk k)⁻¹ * ((3 / 8 : ℝ) * tk k) := by
            dsimp only [sk]; field_simp [hpos.ne']
        _ ≤ (sk k)⁻¹ * g (sk k) := mul_le_mul_of_nonneg_left (hsk_ge k) (inv_nonneg.2 hspos.le)
    have hge : (3 / 5 : ℝ) ≤ D 1 := ge_of_tendsto (hD1.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa using hpow_lim.const_mul (5 / 8 : ℝ),
        .of_forall fun k ↦ mul_pos (by norm_num) (hpow_pos k)⟩)) (.of_forall hsk_quot)
    linarith
  exact ⟨Metric.lipschitz_infDist_pt S, hndir, fun hss ↦ hndir hss.2.2.1⟩

end Witnesses

end Optimization
