module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.Optimization.FirstOrder.TameSemismoothNewton
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Definable Subdifferentials and Generalized Jacobians

Establishes finite-dimensional convex-hull definability and Ioffe's (2009) o-minimal
definability theorems for convex, Fréchet, Mordukhovich limiting, Bouligand, and Clarke generalized
subdifferentials and Jacobians on arbitrary finite-dimensional real normed and Hilbert spaces,
proved under standard Lean axioms. Semismoothness of locally Lipschitz definable maps
(Bolte–Daniilidis–Lewis, 2009) is established in
`PaperLib.Optimization.FirstOrder.DefinableSemismoothness`.

## Main declarations

- **Finite-dimensional convex-hull definability**:
  `Optimization.IsDefinableSet.convexHull`,
  `Optimization.IsDefinableSetValued.convexHull`.
- **Definability of subdifferentials and generalized Jacobians (Ioffe)**:
  `Optimization.isDefinableSetValued_subdifferential`,
  `Optimization.isDefinableSetValued_subdifferential_inner`,
  `Optimization.isDefinableSetValued_frechetSubdiff`,
  `Optimization.isDefinableSetValued_limitingSubdiff`,
  `Optimization.isDefinableSet_hasFDerivAt_on`,
  `Optimization.isDefinableSet_differentiableAt_on`,
  `Optimization.isDefinableMapOn_fderiv`,
  `Optimization.isDefinableSet_bouligandJacobian_on`,
  `Optimization.isDefinableSetValued_bouligandJacobian`,
  `Optimization.isDefinableSet_clarkeJacobian_on`,
  `Optimization.isDefinableSetValued_clarkeJacobian`,
  `Optimization.isDefinableSet_clarkeSubdiff_on`,
  `Optimization.isDefinableSetValued_clarkeSubdiff`,
  `Optimization.isDefinableSetValued_clarkeGradSubdiff`.
-/

public section

open Filter Set Real.OMinimalStructure
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Optimization

/-! ### Section 1: Coordinate-Free Bilinear, Algebraic, and Convex-Hull Calculus -/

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

private lemma isDefinableSet_preimage_mapOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Real.OMinimalStructure} {U : Set X} {S : Set Y} {f : X → Y}
    (hf : IsDefinableMapOn D U f) (hS : IsDefinableSet D S) :
    IsDefinableSet D {x : X | x ∈ U ∧ f x ∈ S} :=
  ((hf.2.inter ((IsDefinableSet.univ D X).prod hS)).exists_snd).of_eq (Set.ext fun x ↦
    ⟨fun ⟨_, ⟨hxU, hy⟩, _, hyS⟩ ↦ ⟨hxU, hy ▸ hyS⟩,
     fun ⟨hxU, hfx⟩ ↦ ⟨f x, ⟨hxU, rfl⟩, trivial, hfx⟩⟩)

private lemma isDefinableSet_pos_snd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (D : Real.OMinimalStructure) :
    IsDefinableSet D {w : X × ℝ | 0 < w.2} :=
  (isDefinableSet_lt_of_mapOn (IsDefinableMapOn.const D (IsDefinableSet.univ D (X × ℝ)) 0)
    (IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D (X × ℝ))
      (ContinuousLinearMap.snd ℝ X ℝ))).of_eq (by ext w; simp)

private lemma isDefinableSet_forall_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Real.OMinimalStructure} {S : Set (X × ℝ)}
    (hS : IsDefinableSet D S) : IsDefinableSet D {x : X | ∀ t : ℝ, 0 < t → (x, t) ∈ S} :=
  ((isDefinableSet_pos_snd (X := X) D).compl.union hS).forall_snd.of_eq (Set.ext fun _ ↦ by
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    exact forall_congr' fun _ ↦ imp_iff_not_or.symm)

private lemma isDefinableSet_exists_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Real.OMinimalStructure} {S : Set (X × ℝ)}
    (hS : IsDefinableSet D S) : IsDefinableSet D {x : X | ∃ t : ℝ, 0 < t ∧ (x, t) ∈ S} :=
  ((isDefinableSet_pos_snd (X := X) D).inter hS).exists_snd.of_eq (Set.ext fun _ ↦ by
    simp only [mem_ofPred_eq, mem_inter_iff])

private noncomputable def coordNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : ℝ := ‖(euclidCLE E).symm v‖

private lemma coordNorm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : 0 ≤ coordNorm E v := norm_nonneg _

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

private lemma coordNorm_le_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {w : F} {v : E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖w‖ ≤ (ε / (coordUpperFactor F * normUpperFactor E)) * ‖v‖) :
    coordNorm F w ≤ ε * coordNorm E v := by
  have hCF := coordUpperFactor_pos F; have hCE := normUpperFactor_pos E
  calc coordNorm F w ≤ coordUpperFactor F * ‖w‖ := coordNorm_le_coordUpperFactor_mul_norm w
    _ ≤ coordUpperFactor F * ((ε / (coordUpperFactor F * normUpperFactor E)) *
          (normUpperFactor E * coordNorm E v)) := mul_le_mul_of_nonneg_left
            (h.trans (mul_le_mul_of_nonneg_left (norm_le_normUpperFactor_mul_coordNorm v)
              (div_nonneg hε (mul_pos hCF hCE).le))) hCF.le
    _ = ε * coordNorm E v := by field_simp [hCF.ne', hCE.ne']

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

section ConvexHullDefinability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Fiberwise convex hull preserves `IsDefinableSetValued` between finite-dimensional real normed
spaces. -/
theorem IsDefinableSetValued.convexHull {D : Real.OMinimalStructure} {T : E → Set F}
    (hT : IsDefinableSetValued D T) :
    IsDefinableSetValued D (fun x ↦ _root_.convexHull ℝ (T x)) := by
  classical
  let m := Module.finrank ℝ F + 1; let W := (Fin m → ℝ) × (Fin m → F)
  have hU : IsDefinableSet D (Set.univ : Set ((E × F) × W)) := IsDefinableSet.univ D _
  have hid := IsDefinableMapOn.id D hU
  have hw_i : ∀ i : Fin m, IsDefinableMapOn D Set.univ (fun q : (E × F) × W ↦ q.2.1 i) := fun i ↦
    (IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D (Fin m → ℝ))
      (ContinuousLinearMap.proj i)).comp (defFst (defSnd hid)) (mapsTo_univ _ _)
  have hz_i : ∀ i : Fin m, IsDefinableMapOn D Set.univ (fun q : (E × F) × W ↦ q.2.2 i) := fun i ↦
    (IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D (Fin m → F))
      (ContinuousLinearMap.proj i)).comp (defSnd (defSnd hid)) (mapsTo_univ _ _)
  have hnonneg : IsDefinableSet D {q : (E × F) × W | ∀ i : Fin m, 0 ≤ q.2.1 i} :=
    (IsDefinableSet.iInter_fin fun i ↦
      isDefinableSet_le_of_mapOn (IsDefinableMapOn.const D hU 0) (hw_i i)).of_eq (by ext q; simp)
  have hmem_i : ∀ i : Fin m, IsDefinableSet D {q : (E × F) × W | q.2.2 i ∈ T q.1.1} := fun i ↦
    (isDefinableSet_preimage_mapOn (defPair (defFst (defFst hid)) (hz_i i)) hT).of_eq
      (by ext q; simp)
  have hmemT : IsDefinableSet D {q : (E × F) × W | ∀ i : Fin m, q.2.2 i ∈ T q.1.1} :=
    (IsDefinableSet.iInter_fin hmem_i).of_eq (by ext q; simp)
  have hsum1 : IsDefinableSet D {q : (E × F) × W | ∑ i : Fin m, q.2.1 i = 1} :=
    (isDefinableSet_eq_of_mapOn (isDefinableMapOn_sum_fin hU hw_i)
      (IsDefinableMapOn.const D hU 1)).of_eq (by ext q; simp)
  have hcomb : IsDefinableSet D {q : (E × F) × W | ∑ i : Fin m, q.2.1 i • q.2.2 i = q.1.2} :=
    (isDefinableSet_eq_of_mapOn
      (isDefinableMapOn_sum_fin hU fun i ↦ isDefinableMapOn_smul_map (hw_i i) (hz_i i))
      (defSnd (defFst hid))).of_eq (by ext q; simp)
  refine (((hnonneg.inter hmemT).inter hsum1).inter hcomb).exists_snd.of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨⟨w, z⟩, ⟨⟨⟨hw0, hzT⟩, hw1⟩, hyz⟩⟩ ↦ hyz ▸ (convex_convexHull ℝ (T p.1)).sum_mem
    (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ subset_convexHull ℝ (T p.1) (hzT i)), fun hy ↦ ?_⟩
  obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
  obtain ⟨i₀⟩ : Nonempty ι := by by_contra h; simp [not_nonempty_iff.1 h] at hw₁
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card ι ≤ Fintype.card (Fin m)
    from (Fintype.card_fin m).symm ▸
      hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))
  refine ⟨(Function.extend g w 0, Function.extend g z fun _ ↦ z i₀), ⟨⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    ?_⟩, ?_⟩⟩
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; dsimp only; rw [g.injective.extend_apply]; exact (hw₀ i).le
    · dsimp only; rw [Function.extend_apply' _ _ _ hj]; exact le_rfl
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; dsimp only; rw [g.injective.extend_apply]; exact hzs (mem_range_self i)
    · dsimp only; rw [Function.extend_apply' _ _ _ hj]; exact hzs (mem_range_self i₀)
  · exact hw₁ ▸ (Fintype.sum_of_injective g g.injective w (Function.extend g w 0)
      (fun j hj ↦ Function.extend_apply' w (0 : Fin m → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
  · exact hsum ▸ (Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
      (fun j ↦ Function.extend g w 0 j • Function.extend g z (fun _ ↦ z i₀) j)
      (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin m → ℝ) j hj])
      fun i ↦ by simp [g.injective.extend_apply]).symm

/-- By Carathéodory's theorem, the convex hull of a `D`-definable subset of a finite-dimensional
real normed space is `D`-definable. -/
theorem IsDefinableSet.convexHull {D : Real.OMinimalStructure} {S : Set E}
    (hS : IsDefinableSet D S) : IsDefinableSet D (_root_.convexHull ℝ S) :=
  (IsDefinableSet.preimage_continuousLinearMap (IsDefinableSetValued.const D S hS).convexHull
    ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))).of_eq (by ext x; simp)

end ConvexHullDefinability

/-! ### Section 2: Definability of Subdifferential and Clarke Jacobian Graphs (Ioffe) -/

section IoffeSubdifferentials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Ioffe's Theorem for the Convex Subdifferential**: for any bilinear pairing
`B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` between finite-dimensional real normed spaces and any `D`-definable
extended-real functional `f : E → EReal`, the convex subdifferential `TauCeti.subdifferential B f`
has a `D`-definable graph. -/
theorem isDefinableSetValued_subdifferential {D : Real.OMinimalStructure}
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} (hf : IsDefinableERealIn D f) :
    IsDefinableSetValued D (TauCeti.subdifferential B f) := by
  let Gf : Set (E × ℝ) := {p | f p.1 = (p.2 : EReal)}
  let Z := ((E × F) × ℝ) × (E × ℝ)
  have hidZ := IsDefinableMapOn.id D (IsDefinableSet.univ D Z)
  have hq_in : IsDefinableSet D {z : Z | z.2 ∈ Gf} :=
    (isDefinableSet_preimage_mapOn (defSnd hidZ) hf.2).of_eq (by ext z; simp [Gf])
  have hle_q : IsDefinableSet D {z : Z | z.1.2 + B (z.2.1 - z.1.1.1) z.1.1.2 ≤ z.2.2} :=
    (isDefinableSet_le_of_mapOn ((defSnd (defFst hidZ)).add (isDefinableMapOn_bilinear_comp B
      ((defFst (defSnd hidZ)).sub (defFst (defFst (defFst hidZ))))
      (defSnd (defFst (defFst hidZ))))) (defSnd (defSnd hidZ))).of_eq (by ext z; simp)
  have hall : IsDefinableSet D
      {w : (E × F) × ℝ | ∀ q : E × ℝ, q ∈ Gf → w.2 + B (q.1 - w.1.1) w.1.2 ≤ q.2} :=
    (hq_in.compl.union hle_q).forall_snd.of_eq (Set.ext fun w ↦ by
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      exact forall_congr' fun _ ↦ by tauto)
  have hidW := IsDefinableMapOn.id D (IsDefinableSet.univ D ((E × F) × ℝ))
  have hxr : IsDefinableSet D {w : (E × F) × ℝ | (w.1.1, w.2) ∈ Gf} :=
    (isDefinableSet_preimage_mapOn (defPair (defFst (defFst hidW)) (defSnd hidW)) hf.2).of_eq
      (by ext w; simp [Gf])
  refine (hxr.inter hall).exists_snd.of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, TauCeti.mem_subdifferential_iff, Gf]
  refine ⟨fun ⟨r, hfx, hle⟩ ↦ ⟨hfx ▸ EReal.coe_ne_bot r, hfx ▸ EReal.coe_ne_top r, fun x' ↦ ?_⟩,
    fun ⟨hbot, htop, hle⟩ ↦ ?_⟩
  · rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · exact hx' ▸ le_top
    · lift f x' to ℝ using ⟨hx', hf.1 x'⟩ with s hs
      rw [hfx, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hle (x', s) hs.symm
  · lift f p.1 to ℝ using ⟨htop, hbot⟩ with r hr
    refine ⟨r, rfl, fun q hq ↦ ?_⟩
    have h := hle q.1; rwa [hq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- Hilbert-space specialization of `isDefinableSetValued_subdifferential` for `innerₗ H`. -/
theorem isDefinableSetValued_subdifferential_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Real.OMinimalStructure} {f : H → EReal} (hf : IsDefinableERealIn D f) :
    IsDefinableSetValued D (TauCeti.subdifferential (innerₗ H) f) :=
  isDefinableSetValued_subdifferential (innerₗ H) hf

/-- **Ioffe's Theorem for the Fréchet Subdifferential**: on any finite-dimensional real normed
space `E`, if `f : E → EReal` satisfies `IsDefinableERealIn D f`, then
`VariationalAnalysis.frechetSubdiff f` has a `D`-definable graph. -/
theorem isDefinableSetValued_frechetSubdiff {D : Real.OMinimalStructure} {f : E → EReal}
    (hf : IsDefinableERealIn D f) :
    IsDefinableSetValued D (VariationalAnalysis.frechetSubdiff f) := by
  let Gf : Set (E × ℝ) := {p | f p.1 = (p.2 : EReal)}
  let X₀ := E × (E →L[ℝ] ℝ); let X₁ := X₀ × ℝ; let X₂ := X₁ × ℝ; let X₄ := (X₂ × ℝ) × (E × ℝ)
  have hid := IsDefinableMapOn.id D (IsDefinableSet.univ D X₄)
  have hdiff_map := (defFst (defSnd hid)).sub (defFst (defFst (defFst (defFst (defFst hid)))))
  have hcn_map : IsDefinableMapOn D Set.univ (fun z : X₄ ↦ coordNorm E (z.2.1 - z.1.1.1.1.1)) :=
    (isDefinableMapOn_coordNorm D E).comp hdiff_map (mapsTo_univ _ _)
  have hq_in : IsDefinableSet D {z : X₄ | z.2 ∈ Gf} :=
    (isDefinableSet_preimage_mapOn (defSnd hid) hf.2).of_eq (by ext z; simp [Gf])
  have hcn_lt : IsDefinableSet D {z : X₄ | coordNorm E (z.2.1 - z.1.1.1.1.1) < z.1.2} :=
    (isDefinableSet_lt_of_mapOn hcn_map (defSnd (defFst hid))).of_eq (by ext z; simp)
  have hval_le : IsDefinableSet D
      {z : X₄ | z.1.1.1.2 + z.1.1.1.1.2 (z.2.1 - z.1.1.1.1.1) -
        z.1.1.2 * coordNorm E (z.2.1 - z.1.1.1.1.1) ≤ z.2.2} :=
    (isDefinableSet_le_of_mapOn (((defSnd (defFst (defFst (defFst hid)))).add
      (isDefinableMapOn_clm_apply (defSnd (defFst (defFst (defFst (defFst hid))))) hdiff_map)).sub
      (isDefinableMapOn_mul (defSnd (defFst (defFst hid))) hcn_map))
      (defSnd (defSnd hid))).of_eq (by ext z; simp)
  have hall_q : IsDefinableSet D
      {w : X₂ × ℝ | ∀ q : E × ℝ, q ∈ Gf → coordNorm E (q.1 - w.1.1.1.1) < w.2 →
        w.1.1.2 + w.1.1.1.2 (q.1 - w.1.1.1.1) - w.1.2 * coordNorm E (q.1 - w.1.1.1.1) ≤ q.2} :=
    (hq_in.compl.union (hcn_lt.compl.union hval_le)).forall_snd.of_eq (Set.ext fun w ↦ by
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      exact forall_congr' fun _ ↦ by tauto)
  have hex_δ : IsDefinableSet D
      {u : X₁ × ℝ | ∃ δ : ℝ, 0 < δ ∧ ∀ q : E × ℝ, q ∈ Gf → coordNorm E (q.1 - u.1.1.1) < δ →
        u.1.2 + u.1.1.2 (q.1 - u.1.1.1) - u.2 * coordNorm E (q.1 - u.1.1.1) ≤ q.2} :=
    isDefinableSet_exists_pos hall_q
  have hid₁ := IsDefinableMapOn.id D (IsDefinableSet.univ D X₁)
  have hxr : IsDefinableSet D {v : X₁ | (v.1.1, v.2) ∈ Gf} :=
    (isDefinableSet_preimage_mapOn (defPair (defFst (defFst hid₁)) (defSnd hid₁)) hf.2).of_eq
      (by ext v; simp [Gf])
  refine (hxr.inter (isDefinableSet_forall_pos hex_δ)).exists_snd.of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos,
    Gf]
  have hC₁ := normUpperFactor_pos E; have hC₂ := coordUpperFactor_pos E
  refine ⟨fun ⟨r, hfx, hall⟩ ↦ ⟨hfx ▸ EReal.coe_ne_bot r, hfx ▸ EReal.coe_ne_top r,
      fun ε hε ↦ ?_⟩, fun ⟨hbot, htop, hall⟩ ↦ ?_⟩
  · obtain ⟨δ', hδ', hδ'_le⟩ := hall (ε / coordUpperFactor E) (div_pos hε hC₂)
    refine ⟨δ' / coordUpperFactor E, div_pos hδ' hC₂, fun y hy ↦ ?_⟩
    rcases eq_or_ne (f y) ⊤ with hytop | hytop
    · exact hytop ▸ le_top
    · lift f y to ℝ using ⟨hytop, hf.1 y⟩ with s hs
      rw [hfx, EReal.toReal_coe, EReal.coe_le_coe_iff]
      have hmain := hδ'_le (y, s) hs.symm (coordNorm_lt_of_norm_lt hy)
      have hpen : (ε / coordUpperFactor E) * coordNorm E (y - p.1) ≤ ε * ‖y - p.1‖ :=
        (mul_le_mul_of_nonneg_left (coordNorm_le_coordUpperFactor_mul_norm _)
          (div_pos hε hC₂).le).trans_eq (by field_simp [hC₂.ne'])
      linarith
  · lift f p.1 to ℝ using ⟨htop, hbot⟩ with r hr
    refine ⟨r, hr.symm, fun ε hε ↦ ?_⟩
    obtain ⟨δ', hδ', hδ'_le⟩ := hall (ε / normUpperFactor E) (div_pos hε hC₁)
    refine ⟨δ' / normUpperFactor E, div_pos hδ' hC₁, fun q hq hcn ↦ ?_⟩
    have hmain := hδ'_le q.1 (norm_lt_of_coordNorm_lt hcn)
    rw [hq, EReal.toReal_coe, EReal.coe_le_coe_iff] at hmain
    have hpen : (ε / normUpperFactor E) * ‖q.1 - p.1‖ ≤ ε * coordNorm E (q.1 - p.1) :=
      (mul_le_mul_of_nonneg_left (norm_le_normUpperFactor_mul_coordNorm _)
        (div_pos hε hC₁).le).trans_eq (by field_simp [hC₁.ne'])
    linarith

/-- **Ioffe's Theorem for the Mordukhovich Limiting Subdifferential**: on any finite-dimensional
real normed space `E`, if `f : E → EReal` satisfies `IsDefinableERealIn D f`, then
`VariationalAnalysis.limitingSubdiff f` has a `D`-definable graph. -/
theorem isDefinableSetValued_limitingSubdiff {D : Real.OMinimalStructure} {f : E → EReal}
    (hf : IsDefinableERealIn D f) :
    IsDefinableSetValued D (VariationalAnalysis.limitingSubdiff f) := by
  let W := (E × ℝ) × (E →L[ℝ] ℝ)
  have hidW := IsDefinableMapOn.id D (IsDefinableSet.univ D W)
  have hH : IsDefinableSet D
      {w : W | f w.1.1 = (w.1.2 : EReal) ∧ w.2 ∈ VariationalAnalysis.frechetSubdiff f w.1.1} :=
    ((isDefinableSet_preimage_mapOn (defFst hidW) hf.2).inter
      (isDefinableSet_preimage_mapOn (defPair (defFst (defFst hidW)) (defSnd hidW))
        (isDefinableSetValued_frechetSubdiff hf))).of_eq (by ext w; simp)
  have hidQ := IsDefinableMapOn.id D (IsDefinableSet.univ D ((E × (E →L[ℝ] ℝ)) × ℝ))
  have hcl : IsDefinableSet D {q : (E × (E →L[ℝ] ℝ)) × ℝ | f q.1.1 = (q.2 : EReal) ∧
        ((q.1.1, q.2), q.1.2) ∈ _root_.closure
          {w : W | f w.1.1 = (w.1.2 : EReal) ∧
            w.2 ∈ VariationalAnalysis.frechetSubdiff f w.1.1}} :=
    ((isDefinableSet_preimage_mapOn (defPair (defFst (defFst hidQ)) (defSnd hidQ)) hf.2).inter
      (isDefinableSet_preimage_mapOn
        (defPair (defPair (defFst (defFst hidQ)) (defSnd hidQ)) (defSnd (defFst hidQ)))
        hH.closure)).of_eq (by ext q; simp)
  refine hcl.exists_snd.of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_ofPred_eq, VariationalAnalysis.mem_limitingSubdiff_iff]
  refine ⟨fun ⟨r, hfx, hmem⟩ ↦ ?_, fun ⟨hbot, htop, u, η, hmem, hu, hfu, hη⟩ ↦ ?_⟩
  · obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.1 hmem
    refine ⟨hfx ▸ EReal.coe_ne_bot r, hfx ▸ EReal.coe_ne_top r, fun n ↦ (w n).1.1,
      fun n ↦ (w n).2, fun n ↦ (hw_mem n).2,
      (continuous_fst.comp continuous_fst).tendsto _ |>.comp hw_lim, ?_,
      continuous_snd.tendsto _ |>.comp hw_lim⟩
    have hval : (fun n ↦ (f (w n).1.1).toReal) = fun n ↦ (w n).1.2 :=
      funext fun n ↦ by rw [(hw_mem n).1, EReal.toReal_coe]
    rw [hval, hfx, EReal.toReal_coe]
    exact (continuous_snd.comp continuous_fst).tendsto _ |>.comp hw_lim
  · lift f p.1 to ℝ using ⟨htop, hbot⟩ with r hr; rw [EReal.toReal_coe] at hfu
    exact ⟨r, rfl, mem_closure_iff_seq_limit.2 ⟨fun n ↦ ((u n, (f (u n)).toReal), η n),
      fun n ↦ ⟨(EReal.coe_toReal (hmem n).2.1 (hmem n).1).symm, hmem n⟩,
      (hu.prodMk_nhds hfu).prodMk_nhds hη⟩⟩

/-- On an open `D`-definable domain `U ⊆ E`, the graph of `HasFDerivAt` for a `D`-definable map
`G : E → F` is `D`-definable. -/
theorem isDefinableSet_hasFDerivAt_on {D : Real.OMinimalStructure} {U : Set E} {G : E → F}
    (hUo : IsOpen U) (hG : IsDefinableMapOn D U G) :
    IsDefinableSet D {p : E × (E →L[ℝ] F) | p.1 ∈ U ∧ HasFDerivAt G p.2 p.1} := by
  let X₀ := E × (E →L[ℝ] F); let X₁ := X₀ × ℝ; let X₃ := (X₁ × ℝ) × E
  have hid₃ := IsDefinableMapOn.id D (IsDefinableSet.univ D X₃)
  have hx_all := defFst (defFst (defFst (defFst hid₃))); have hy_all := defSnd hid₃
  let V : Set X₃ := {z : X₃ | z.1.1.1.1 ∈ U} ∩ {z : X₃ | z.2 ∈ U}
  have hV₁ : IsDefinableSet D {z : X₃ | z.1.1.1.1 ∈ U} :=
    (isDefinableSet_preimage_mapOn hx_all hG.1).of_eq (by ext z; simp)
  have hV₂ : IsDefinableSet D {z : X₃ | z.2 ∈ U} :=
    (isDefinableSet_preimage_mapOn hy_all hG.1).of_eq (by ext z; simp)
  have hV : IsDefinableSet D V := hV₁.inter hV₂
  have hidV := IsDefinableMapOn.id D hV
  have hx_map := defFst (defFst (defFst (defFst hidV))); have hy_map := defSnd hidV
  have hdiffV := hy_map.sub hx_map
  have hgood : IsDefinableSet D {z : X₃ | z.1.1.1.1 ∈ U ∧ z.2 ∈ U ∧
      coordNorm F (G z.2 - G z.1.1.1.1 - z.1.1.1.2 (z.2 - z.1.1.1.1)) ≤
        z.1.1.2 * coordNorm E (z.2 - z.1.1.1.1)} :=
    (isDefinableSet_le_of_mapOn ((isDefinableMapOn_coordNorm D F).comp
      (((hG.comp hy_map fun _ hz ↦ hz.2).sub (hG.comp hx_map fun _ hz ↦ hz.1)).sub
      (isDefinableMapOn_clm_apply (defSnd (defFst (defFst (defFst hidV)))) hdiffV))
      (mapsTo_univ _ _)) (isDefinableMapOn_mul (defSnd (defFst (defFst hidV)))
      ((isDefinableMapOn_coordNorm D E).comp hdiffV (mapsTo_univ _ _)))).of_eq
      (by ext z; simp [V]; tauto)
  have hcn_lt : IsDefinableSet D {z : X₃ | coordNorm E (z.2 - z.1.1.1.1) < z.1.2} :=
    (isDefinableSet_lt_of_mapOn ((isDefinableMapOn_coordNorm D E).comp (hy_all.sub hx_all)
      (mapsTo_univ _ _)) (defSnd (defFst hid₃))).of_eq (by ext z; simp)
  have hall_y : IsDefinableSet D
      {w : X₁ × ℝ | ∀ y : E, coordNorm E (y - w.1.1.1) < w.2 →
        w.1.1.1 ∈ U ∧ y ∈ U ∧ coordNorm F (G y - G w.1.1.1 - w.1.1.2 (y - w.1.1.1)) ≤
          w.1.2 * coordNorm E (y - w.1.1.1)} :=
    (hcn_lt.compl.union hgood).forall_snd.of_eq (Set.ext fun w ↦ by
      simp only [mem_union, mem_compl_iff]
      exact forall_congr' fun _ ↦ imp_iff_not_or.symm)
  have hex_δ : IsDefinableSet D
      {u : X₀ × ℝ | ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, coordNorm E (y - u.1.1) < δ →
        u.1.1 ∈ U ∧ y ∈ U ∧
          coordNorm F (G y - G u.1.1 - u.1.2 (y - u.1.1)) ≤ u.2 * coordNorm E (y - u.1.1)} :=
    isDefinableSet_exists_pos hall_y
  have hxU : IsDefinableSet D {p : X₀ | p.1 ∈ U} :=
    hG.1.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E (E →L[ℝ] F))
  refine (hxU.inter (isDefinableSet_forall_pos hex_δ)).of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  have hCE₁ := normUpperFactor_pos E; have hCE₂ := coordUpperFactor_pos E
  have hCF₁ := normUpperFactor_pos F; have hCF₂ := coordUpperFactor_pos F
  refine and_congr_right fun hpU ↦ ⟨fun hall ε hε ↦ ?_, fun hfd ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_le⟩ := hall (ε / (normUpperFactor F * coordUpperFactor E))
      (div_pos hε (mul_pos hCF₁ hCE₂))
    refine Metric.eventually_nhds_iff.2 ⟨δ / coordUpperFactor E, div_pos hδ hCE₂, fun h hh ↦ ?_⟩
    have hcn : coordNorm E ((p.1 + h) - p.1) < δ := by
      rw [add_sub_cancel_left]; exact coordNorm_lt_of_norm_lt (by simpa [dist_zero_right] using hh)
    have hmain := (hδ_le (p.1 + h) hcn).2.2
    rw [add_sub_cancel_left] at hmain; exact norm_le_of_coordNorm_le hε.le hmain
  · obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.1 hUo p.1 hpU
    obtain ⟨rD, hrD, hballD⟩ := Metric.eventually_nhds_iff.1
      (@hfd (ε / (coordUpperFactor F * normUpperFactor E)) (div_pos hε (mul_pos hCF₂ hCE₁)))
    refine ⟨min rU rD / normUpperFactor E, div_pos (lt_min hrU hrD) hCE₁, fun y hy ↦ ?_⟩
    have hnorm := norm_lt_of_coordNorm_lt hy
    have hyU : y ∈ U := hballU (by
      rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_le (min_le_left _ _))
    have hbd := hballD (y := y - p.1) (by
      simpa [dist_zero_right] using hnorm.trans_le (min_le_right _ _))
    rw [add_sub_cancel] at hbd; exact ⟨hpU, hyU, coordNorm_le_of_norm_le hε.le hbd⟩

/-- On an open `D`-definable domain `U ⊆ E`, the Fréchet differentiability locus
`{x ∈ U | DifferentiableAt ℝ G x}` of a `D`-definable map `G : E → F` is `D`-definable. -/
theorem isDefinableSet_differentiableAt_on {D : Real.OMinimalStructure} {U : Set E} {G : E → F}
    (hUo : IsOpen U) (hG : IsDefinableMapOn D U G) :
    IsDefinableSet D {x : E | x ∈ U ∧ DifferentiableAt ℝ G x} :=
  (isDefinableSet_hasFDerivAt_on hUo hG).exists_snd.of_eq (Set.ext fun x ↦
    ⟨fun ⟨_, hxU, hL⟩ ↦ ⟨hxU, hL.differentiableAt⟩,
     fun ⟨hxU, hd⟩ ↦ ⟨fderiv ℝ G x, hxU, hd.hasFDerivAt⟩⟩)

/-- On an open `D`-definable domain `U ⊆ E`, the Fréchet derivative `fderiv ℝ G` is `D`-definable
on `{x ∈ U | DifferentiableAt ℝ G x}`. -/
theorem isDefinableMapOn_fderiv {D : Real.OMinimalStructure} {U : Set E} {G : E → F}
    (hUo : IsOpen U) (hG : IsDefinableMapOn D U G) :
    IsDefinableMapOn D {x : E | x ∈ U ∧ DifferentiableAt ℝ G x} (fderiv ℝ G) :=
  ⟨isDefinableSet_differentiableAt_on hUo hG,
    (isDefinableSet_hasFDerivAt_on hUo hG).of_eq (Set.ext fun _ ↦
      ⟨fun ⟨hxU, hL⟩ ↦ ⟨⟨hxU, hL.differentiableAt⟩, hL.fderiv.symm⟩,
       fun ⟨⟨hxU, hd⟩, heq⟩ ↦ ⟨hxU, heq ▸ hd.hasFDerivAt⟩⟩)⟩

/-- On an open `D`-definable domain `U ⊆ E`, the restricted Bouligand Jacobian graph
`{(x, M) | x ∈ U ∧ M ∈ VariationalAnalysis.bouligandJacobian G x}` is `D`-definable. -/
theorem isDefinableSet_bouligandJacobian_on {D : Real.OMinimalStructure} {U : Set E} {G : E → F}
    (hUo : IsOpen U) (hG : IsDefinableMapOn D U G) :
    IsDefinableSet D {p : E × (E →L[ℝ] F) | p.1 ∈ U ∧
      p.2 ∈ VariationalAnalysis.bouligandJacobian G p.1} := by
  refine ((hG.1.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E _)).inter
    (isDefinableSet_hasFDerivAt_on hUo hG).closure).of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_inter_iff, mem_preimage, ContinuousLinearMap.coe_fst', mem_ofPred_eq,
    VariationalAnalysis.mem_bouligandJacobian_iff, mem_closure_iff_seq_limit]
  refine and_congr_right fun hpU ↦ ⟨fun ⟨q, hq_mem, hq_lim⟩ ↦ ?_, fun ⟨u, hu_lim, hu_d, hfd⟩ ↦ ?_⟩
  · refine ⟨fun k ↦ (q k).1, continuous_fst.tendsto _ |>.comp hq_lim,
      fun k ↦ (hq_mem k).2.differentiableAt, ?_⟩
    rw [show (fun k ↦ fderiv ℝ G (q k).1) = fun k ↦ (q k).2 from
      funext fun k ↦ (hq_mem k).2.fderiv]
    exact continuous_snd.tendsto _ |>.comp hq_lim
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_lim.eventually (hUo.mem_nhds hpU))
    exact ⟨fun k ↦ (u (k + N), fderiv ℝ G (u (k + N))),
      fun k ↦ ⟨hN (k + N) (Nat.le_add_left N k), (hu_d (k + N)).hasFDerivAt⟩,
      (hu_lim.comp (tendsto_add_atTop_nat N)).prodMk_nhds (hfd.comp (tendsto_add_atTop_nat N))⟩

/-- **Ioffe's Theorem for the Bouligand Jacobian**: if `G : E → F` is globally `D`-definable
between finite-dimensional real normed spaces, then `VariationalAnalysis.bouligandJacobian G` has a
`D`-definable graph. -/
theorem isDefinableSetValued_bouligandJacobian {D : Real.OMinimalStructure} {G : E → F}
    (hG : IsDefinableMapOn D Set.univ G) :
    IsDefinableSetValued D (VariationalAnalysis.bouligandJacobian G) :=
  (isDefinableSet_bouligandJacobian_on isOpen_univ hG).of_eq (by ext p; simp)

/-- On an open `D`-definable domain `U ⊆ E`, the restricted Clarke Jacobian graph
`{(x, M) | x ∈ U ∧ M ∈ VariationalAnalysis.clarkeJacobian G x}` is `D`-definable. -/
theorem isDefinableSet_clarkeJacobian_on {D : Real.OMinimalStructure} {U : Set E} {G : E → F}
    (hUo : IsOpen U) (hG : IsDefinableMapOn D U G) :
    IsDefinableSet D {p : E × (E →L[ℝ] F) | p.1 ∈ U ∧
      p.2 ∈ VariationalAnalysis.clarkeJacobian G p.1} := by
  classical
  let TB : E → Set (E →L[ℝ] F) := fun x ↦
    if x ∈ U then VariationalAnalysis.bouligandJacobian G x else ∅
  have hTB : IsDefinableSetValued D TB :=
    (isDefinableSet_bouligandJacobian_on hUo hG).of_eq (Set.ext fun p ↦ by
      simp only [mem_ofPred_eq, TB]; by_cases hp : p.1 ∈ U <;> simp [hp])
  refine ((hG.1.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E _)).inter
    hTB.convexHull).of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_inter_iff, mem_preimage, ContinuousLinearMap.coe_fst', mem_ofPred_eq,
    VariationalAnalysis.mem_clarkeJacobian_iff, TB]
  exact and_congr_right fun hp ↦ by simp [hp]

/-- **Ioffe's Theorem for the Clarke Generalized Jacobian**: if `G : E → F` is globally
`D`-definable between finite-dimensional real normed spaces, then
`VariationalAnalysis.clarkeJacobian G` has a `D`-definable graph. -/
theorem isDefinableSetValued_clarkeJacobian {D : Real.OMinimalStructure} {G : E → F}
    (hG : IsDefinableMapOn D Set.univ G) :
    IsDefinableSetValued D (VariationalAnalysis.clarkeJacobian G) :=
  (isDefinableSetValued_bouligandJacobian hG).convexHull.of_eq
    (by ext p; simp [VariationalAnalysis.clarkeJacobian_def])

/-- On an open `D`-definable domain `U ⊆ E`, the restricted Clarke subdifferential graph
`{(x, ξ) | x ∈ U ∧ ξ ∈ VariationalAnalysis.clarkeSubdiff f x}` of a `D`-definable function
`f : E → ℝ` is `D`-definable (without requiring local Lipschitz continuity). -/
theorem isDefinableSet_clarkeSubdiff_on {D : Real.OMinimalStructure} {U : Set E} {f : E → ℝ}
    (hUo : IsOpen U) (hf : IsDefinableMapOn D U f) :
    IsDefinableSet D {p : E × (E →L[ℝ] ℝ) | p.1 ∈ U ∧
      p.2 ∈ VariationalAnalysis.clarkeSubdiff f p.1} := by
  let X₀ := E × (E →L[ℝ] ℝ); let X₁ := X₀ × E; let X₂ := X₁ × ℝ; let X₄ := (X₂ × ℝ) × (E × ℝ)
  have hU₄ : IsDefinableSet D (Set.univ : Set X₄) := IsDefinableSet.univ D X₄
  have hid := IsDefinableMapOn.id D hU₄
  have hy_map := defFst (defSnd hid); have ht_map := defSnd (defSnd hid)
  have hv_map := defSnd (defFst (defFst (defFst hid)))
  have hx_map := defFst (defFst (defFst (defFst (defFst hid))))
  have hc_map := defSnd (defFst (defFst hid)); have hδ_map := defSnd (defFst hid)
  have hytv_map := hy_map.add (isDefinableMapOn_smul_map ht_map hv_map)
  let V₄ : Set X₄ := {z : X₄ | z.2.1 ∈ U} ∩ {z : X₄ | z.2.1 + z.2.2 • z.1.1.1.2 ∈ U}
  have hV₄₁ : IsDefinableSet D {z : X₄ | z.2.1 ∈ U} :=
    (isDefinableSet_preimage_mapOn hy_map hf.1).of_eq (by ext z; simp)
  have hV₄₂ : IsDefinableSet D {z : X₄ | z.2.1 + z.2.2 • z.1.1.1.2 ∈ U} :=
    (isDefinableSet_preimage_mapOn hytv_map hf.1).of_eq (by ext z; simp)
  have hV₄ : IsDefinableSet D V₄ := hV₄₁.inter hV₄₂
  have hct_lt : IsDefinableSet D {z : X₄ | z.2.1 ∈ U ∧ z.2.1 + z.2.2 • z.1.1.1.2 ∈ U ∧
      (z.1.1.2 * z.2.2 < f (z.2.1 + z.2.2 • z.1.1.1.2) - f z.2.1)} :=
    (isDefinableSet_lt_of_mapOn ((isDefinableMapOn_mul hc_map ht_map).mono hV₄ (subset_univ _))
      ((hf.comp (hytv_map.mono hV₄ (subset_univ _)) fun _ hz ↦ hz.2).sub
        (hf.comp (hy_map.mono hV₄ (subset_univ _)) fun _ hz ↦ hz.1))).of_eq
      (by ext z; simp [V₄]; tauto)
  have hcn_lt : IsDefinableSet D {z : X₄ | coordNorm E (z.2.1 - z.1.1.1.1.1) < z.1.2} :=
    (isDefinableSet_lt_of_mapOn ((isDefinableMapOn_coordNorm D E).comp (hy_map.sub hx_map)
      (mapsTo_univ _ _)) hδ_map).of_eq (by ext z; simp)
  have ht_pos : IsDefinableSet D {z : X₄ | 0 < z.2.2} :=
    (isDefinableSet_lt_of_mapOn (IsDefinableMapOn.const D hU₄ 0) ht_map).of_eq (by ext z; simp)
  have ht_lt : IsDefinableSet D {z : X₄ | z.2.2 < z.1.2} :=
    (isDefinableSet_lt_of_mapOn ht_map hδ_map).of_eq (by ext z; simp)
  have hex_yt : IsDefinableSet D
      {w : X₂ × ℝ | ∃ q : E × ℝ, coordNorm E (q.1 - w.1.1.1.1) < w.2 ∧ 0 < q.2 ∧ q.2 < w.2 ∧
        q.1 ∈ U ∧ q.1 + q.2 • w.1.1.2 ∈ U ∧ w.1.2 * q.2 < f (q.1 + q.2 • w.1.1.2) - f q.1} :=
    (((hcn_lt.inter ht_pos).inter ht_lt).inter hct_lt).exists_snd.of_eq (Set.ext fun w ↦ by
      simp only [mem_ofPred_eq, mem_inter_iff]; tauto)
  have hid₂ := IsDefinableMapOn.id D (IsDefinableSet.univ D X₂)
  have hc_lt : IsDefinableSet D {u : X₂ | u.2 < u.1.1.2 u.1.2} :=
    (isDefinableSet_lt_of_mapOn (defSnd hid₂)
      (isDefinableMapOn_clm_apply (defSnd (defFst (defFst hid₂))) (defSnd (defFst hid₂)))).of_eq
      (by ext u; simp)
  have hall_c : IsDefinableSet D
      {s : X₁ | ∀ c : ℝ, c < s.1.2 s.2 → ∀ δ : ℝ, 0 < δ → ∃ q : E × ℝ,
        coordNorm E (q.1 - s.1.1) < δ ∧ 0 < q.2 ∧ q.2 < δ ∧
        q.1 ∈ U ∧ q.1 + q.2 • s.2 ∈ U ∧ c * q.2 < f (q.1 + q.2 • s.2) - f q.1} :=
    (hc_lt.compl.union (isDefinableSet_forall_pos hex_yt)).forall_snd.of_eq (Set.ext fun s ↦ by
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      exact forall_congr' fun _ ↦ by tauto)
  have hxU : IsDefinableSet D {p : X₀ | p.1 ∈ U} :=
    hf.1.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
  refine (hxU.inter hall_c.forall_snd).of_eq (Set.ext fun p ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq,
    VariationalAnalysis.mem_clarkeSubdiff_iff, VariationalAnalysis.clarkeDirDeriv_def,
    Filter.limsup_eq, le_sInf_iff]
  have hCE₁ := normUpperFactor_pos E; have hCE₂ := coordUpperFactor_pos E
  refine and_congr_right fun hpU ↦ forall_congr' fun v ↦ ⟨fun h a ha ↦ ?_, fun h c hc δ hδ ↦ ?_⟩
  · induction a using EReal.rec with
    | bot =>
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 ha
      obtain ⟨rA, hrA, hballA⟩ := Metric.mem_nhds_iff.1 hA
      obtain ⟨rB, hrB, hIooB⟩ := Metric.mem_nhdsWithin_iff.1 hB
      exact (EReal.coe_ne_bot _ (le_bot_iff.1 (hAB (Set.mk_mem_prod
        (hballA (Metric.mem_ball_self hrA)) (hIooB ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hrB)]; linarith,
          half_pos hrB⟩))))).elim
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 ha
      obtain ⟨rA, hrA, hballA⟩ := Metric.mem_nhds_iff.1 hA
      obtain ⟨rB, hrB, hIooB⟩ := Metric.mem_nhdsWithin_iff.1 hB
      obtain ⟨⟨y, t⟩, hcn, ht0, htδ, _, _, hgt⟩ :=
        h c hlt (min (rA / normUpperFactor E) rB) (lt_min (div_pos hrA hCE₁) hrB)
      have hyA : y ∈ A := hballA (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact norm_lt_of_coordNorm_lt (hcn.trans_le (min_le_left _ _)))
      have htB : t ∈ B := hIooB ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
        exact htδ.trans_le (min_le_right _ _), ht0⟩
      linarith [(div_le_iff₀ ht0).1 (EReal.coe_le_coe_iff.1 (hAB (Set.mk_mem_prod hyA htB)))]
  · by_contra hno; push Not at hno
    obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.1 hUo p.1 hpU
    let r₁ := min (δ / coordUpperFactor E) (rU / 2)
    let t₁ := min δ (rU / (2 * (‖v‖ + 1)))
    have hr₁ : 0 < r₁ := lt_min (div_pos hδ hCE₂) (half_pos hrU)
    have ht₁ : 0 < t₁ := lt_min hδ (div_pos hrU (by positivity))
    have hev : ∀ᶠ q : E × ℝ in 𝓝 p.1 ×ˢ 𝓝[>] (0 : ℝ),
        (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal) ≤ (c : EReal) := by
      refine Filter.eventually_of_mem
        (Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hr₁) (Ioo_mem_nhdsGT ht₁)) ?_
      rintro ⟨y, t⟩ ⟨hy, ht0, htt₁⟩
      have hy_norm : ‖y - p.1‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hyU' : y ∈ U := hballU (Metric.ball_subset_ball
        ((min_le_right _ _).trans (by linarith)) hy)
      have hytvU' : y + t • v ∈ U := hballU (by
        rw [Metric.mem_ball, dist_eq_norm]
        have h2 : ‖t • v‖ < rU / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le]
          calc t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
            _ < (rU / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                mul_lt_mul_of_pos_right (htt₁.trans_le (min_le_right _ _)) (by positivity)
            _ = rU / 2 := by field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
        calc ‖y + t • v - p.1‖ = ‖(y - p.1) + t • v‖ := by congr 1; abel
          _ ≤ ‖y - p.1‖ + ‖t • v‖ := norm_add_le _ _
          _ < rU / 2 + rU / 2 := add_lt_add (hy_norm.trans_le (min_le_right _ _)) h2
          _ = rU := add_halves rU)
      exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ ht0).2 (hno (y, t)
        (coordNorm_lt_of_norm_lt (hy_norm.trans_le (min_le_left _ _)))
        ht0 (htt₁.trans_le (min_le_left _ _)) hyU' hytvU'))
    linarith [EReal.coe_le_coe_iff.1 (h (c : EReal) hev)]

/-- **Ioffe's Theorem for the Clarke Generalized Gradient**: for any globally `D`-definable scalar
function `f : E → ℝ` on a finite-dimensional real normed space `E`,
`VariationalAnalysis.clarkeSubdiff f` has a `D`-definable graph. -/
theorem isDefinableSetValued_clarkeSubdiff {D : Real.OMinimalStructure} {f : E → ℝ}
    (hf : IsDefinableMapOn D Set.univ f) :
    IsDefinableSetValued D (VariationalAnalysis.clarkeSubdiff f) :=
  (isDefinableSet_clarkeSubdiff_on isOpen_univ hf).of_eq (by ext p; simp)

/-- **Ioffe's Theorem for the Hilbert-Space Clarke Gradient Subdifferential**: for any globally
`D`-definable scalar function `f : H → ℝ` on a finite-dimensional real Hilbert space `H`,
`VariationalAnalysis.clarkeGradSubdiff f` has a `D`-definable graph. -/
theorem isDefinableSetValued_clarkeGradSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Real.OMinimalStructure} {f : H → ℝ} (hf : IsDefinableMapOn D Set.univ f) :
    IsDefinableSetValued D (VariationalAnalysis.clarkeGradSubdiff f) := by
  let L : H × H →ₗ[ℝ] H × (H →L[ℝ] ℝ) :=
    (LinearMap.fst ℝ H H).prod ((innerSL ℝ).toLinearMap.comp (LinearMap.snd ℝ H H))
  exact ((isDefinableSetValued_clarkeSubdiff hf).preimage_linearMap L).of_eq
    (by ext p; simp [L, VariationalAnalysis.clarkeGradSubdiff_def])

end IoffeSubdifferentials

end Optimization
