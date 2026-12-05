module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Examples
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Representation
public import PaperLib.Analysis.LocallyCompactQuantumGroups.MultiplicativeUnitary.Comultiplication
public import PaperLib.Analysis.LocallyCompactQuantumGroups.MultiplicativeUnitary.LegAlgebra

import TauCeti.Analysis.StarAlgebra.GNS.Hopf

/-!
# Haar Multiplicative Unitaries, Spatial Coproduct Intertwining, and Reduced $C^*$-Algebras

Following Dijkhuizen--Koornwinder, Van Daele, Woronowicz, and Baaj--Skandalis, this module
constructs the Haar multiplicative unitary $W_\varphi$ of an algebraic compact quantum group on its
completed GNS Hilbert space $\mathcal{H}_\varphi$, proves spatial coproduct intertwining and exact
finite Fourier-slice inversion, and identifies the right-leg norm-closed slice algebra
$A_R(W_\varphi)$ with the reduced $C^*$-algebra $\overline{\pi_\varphi(A)}^{\|\cdot\|}$:

* `TauCeti.StarPositiveFunctional.haarAlgebraicUnitary`,
  `TauCeti.StarPositiveFunctional.haarUnitaryIsometry`, and
  `TauCeti.StarPositiveFunctional.haarUnitary`: for any algebraically positive right-invariant
  integral $\varphi$ on a complex Hopf $*$-algebra $A$, Hopf's right-cancellation equivalence
  $a \otimes b \mapsto \Delta(a)(1 \otimes b)$ descends unconditionally to a surjective linear
  isometric equivalence on $\mathcal{H}_\varphi^0 \otimes_{\mathbb{C}} \mathcal{H}_\varphi^0$ whose
  completion $W_\varphi$ is a multiplicative unitary on $\mathcal{H}_\varphi$ fixing
  $\widehat{\Lambda}_\varphi(1_A) \mathbin{\widehat{\otimes}} \xi$ for all
  $\xi \in \mathcal{H}_\varphi$.
* `TauCeti.StarPositiveFunctional.haarTensorRepresentation` and
  `TauCeti.StarPositiveFunctional.leftSpatialComul_haarUnitary_haarRepresentation`: the unital
  $*$-representation $\pi_\varphi \mathbin{\widehat{\otimes}} \pi_\varphi$ and spatial coproduct
  intertwining $\widehat{\Delta}_{W_\varphi}(\pi_\varphi(a)) =
  (\pi_\varphi \mathbin{\widehat{\otimes}} \pi_\varphi)(\Delta(a))$.
* `TauCeti.StarPositiveFunctional.leftSlice_hilbertClassMap_haarUnitary`,
  `TauCeti.StarPositiveFunctional.IsHaarState.haarRepresentation_eq_sum_leftSlice_haarUnitary`,
  `TauCeti.StarPositiveFunctional.haarReducedCStarAlgebra`, and
  `TauCeti.StarPositiveFunctional.IsHaarState.closure_range_haarRepresentation_eq_rightLegClosure`:
  GNS right-leg slices lie in $\pi_\varphi(A)$, every $\pi_\varphi(a)$ is recovered by an exact
  finite sum of GNS right-leg slices of $W_\varphi$, and $\overline{\pi_\varphi(A)}^{\|\cdot\|} =
  A_R(W_\varphi)$ upgrades $A_R(W_\varphi)$ to `φ.haarReducedCStarAlgebra`.
* Non-abelian witnesses on `MonoidAlgebra ℂ (Equiv.Perm (Fin 3))` ($W_\varphi \neq 1$).

## Main declarations

* `TauCeti.StarPositiveFunctional.hilbertTensorClassMap`,
  `TauCeti.StarPositiveFunctional.haarAlgebraicUnitary`,
  `TauCeti.StarPositiveFunctional.haarUnitaryIsometry`,
  `TauCeti.StarPositiveFunctional.haarUnitary`.
* `TauCeti.StarPositiveFunctional.haarUnitary_tmul_hilbertClassMap`,
  `TauCeti.StarPositiveFunctional.adjoint_haarUnitary_tmul_hilbertClassMap`,
  `TauCeti.StarPositiveFunctional.haarUnitary_tmul_hilbertCyclicVector`,
  `TauCeti.StarPositiveFunctional.isPentagon_haarUnitary`,
  `TauCeti.StarPositiveFunctional.isMultiplicativeUnitary_haarUnitary`,
  `TauCeti.StarPositiveFunctional.IsHaarState.isMultiplicativeUnitary_haarUnitary`.
* `TauCeti.StarPositiveFunctional.haarTensorRepresentation`,
  `TauCeti.StarPositiveFunctional.leftSpatialComul_haarUnitary_haarRepresentation`,
  `TauCeti.StarPositiveFunctional.leftSpatialComul_haarUnitary_haarRepresentation_eq_sum`.
* `TauCeti.StarPositiveFunctional.leftSlice_hilbertClassMap_haarUnitary`,
  `TauCeti.StarPositiveFunctional.leftSlice_hilbertClassMap_haarUnitary_eq_sum`,
  `TauCeti.StarPositiveFunctional.haarReducedCStarAlgebra`,
  `TauCeti.StarPositiveFunctional.instCStarAlgebraHaarReducedCStarAlgebra`,
  `TauCeti.StarPositiveFunctional.IsHaarState.haarRepresentation_eq_sum_leftSlice_haarUnitary`,
  `TauCeti.StarPositiveFunctional.IsHaarState.haarRepresentation_mem_rightLegSpan`,
  `TauCeti.StarPositiveFunctional.IsHaarState.range_haarRepresentation_le_rightLegSpan`,
  `TauCeti.StarPositiveFunctional.IsHaarState.rightLegClosure_eq_haarReducedCStarAlgebra`,
  `TauCeti.StarPositiveFunctional.IsHaarState.closure_range_haarRepresentation_eq_rightLegClosure`.
* `MonoidAlgebra.haarUnitary_ne_one`, `MonoidAlgebra.haarUnitary_permFin3_ne_one`,
  `MonoidAlgebra.isMultiplicativeUnitary_haarUnitary_permFin3`.
-/

public section

open scoped ComplexOrder InnerProductSpace MonoidAlgebra TensorProduct
open Coalgebra HopfAlgebra UniformSpace
/-! ### 1. Hilbert-Tensor Pentagon, Tensor `⋆`-Representation, and Slice Closure Helpers -/
section HilbertTensorHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private lemma leg12_sum_tmul {ι : Type*} (T : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E)
    (x y z : E) (s : Finset ι) (u v : ι → E)
    (hT : T (HilbertTensor.tmul ℂ x y) = ∑ i ∈ s, HilbertTensor.tmul ℂ (u i) (v i)) :
    HilbertTensor.leg12 E T (HilbertTensor.tmul ℂ x (HilbertTensor.tmul ℂ y z)) =
      ∑ i ∈ s, HilbertTensor.tmul ℂ (u i) (HilbertTensor.tmul ℂ (v i) z) := by
  rw [HilbertTensor.leg12_tmul, hT, ← HilbertTensor.tmulLeft_apply z, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma leg13_sum_tmul {ι : Type*} (T : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E)
    (x y z : E) (s : Finset ι) (u v : ι → E)
    (hT : T (HilbertTensor.tmul ℂ x z) = ∑ i ∈ s, HilbertTensor.tmul ℂ (u i) (v i)) :
    HilbertTensor.leg13 E T (HilbertTensor.tmul ℂ x (HilbertTensor.tmul ℂ y z)) =
      ∑ i ∈ s, HilbertTensor.tmul ℂ (u i) (HilbertTensor.tmul ℂ y (v i)) := by
  rw [HilbertTensor.leg13_tmul, leg12_sum_tmul T x z y s u v hT, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma hom_ext_dense₂ {A M : Type*} (c : A → E) (hc : DenseRange c)
    [NormedAddCommGroup M] [NormedSpace ℂ M] {f g : HilbertTensor ℂ E E →L[ℂ] M}
    (h : ∀ a b : A,
      f (HilbertTensor.tmul ℂ (c a) (c b)) = g (HilbertTensor.tmul ℂ (c a) (c b))) : f = g :=
  HilbertTensor.hom_ext fun x y ↦ by
    have hL := hc.equalizer (f.comp (HilbertTensor.tmulLeft ℂ y)).continuous
      (g.comp (HilbertTensor.tmulLeft ℂ y)).continuous <| funext fun a ↦ by
        have hR := hc.equalizer (f.comp (HilbertTensor.tmulRight ℂ (c a))).continuous
          (g.comp (HilbertTensor.tmulRight ℂ (c a))).continuous <| funext fun b ↦ by
            simpa using h a b
        simpa using congrFun hR y
    simpa using congrFun hL x

private lemma hom_ext_dense₃ {A M : Type*} (c : A → E) (hc : DenseRange c)
    [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : HilbertTensor ℂ E (HilbertTensor ℂ E E) →L[ℂ] M}
    (h : ∀ a b d : A, f (HilbertTensor.tmul ℂ (c a) (HilbertTensor.tmul ℂ (c b) (c d))) =
        g (HilbertTensor.tmul ℂ (c a) (HilbertTensor.tmul ℂ (c b) (c d)))) : f = g :=
  HilbertTensor.hom_ext_threefold fun x y z ↦ by
    have hL := hc.equalizer
      (f.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ y z))).continuous
      (g.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ y z))).continuous <|
      funext fun a ↦ by
        have hR := hom_ext_dense₂ c hc (f := f.comp (HilbertTensor.tmulRight ℂ (c a)))
          (g := g.comp (HilbertTensor.tmulRight ℂ (c a))) fun b d ↦ by simpa using h a b d
        simpa using DFunLike.congr_fun hR (HilbertTensor.tmul ℂ y z)
    simpa using congrFun hL x

private lemma isPentagon_of_comulMulRight {A : Type*} [Ring A] [HopfAlgebra ℂ A]
    (c : A →ₗ[ℂ] E) (hc : DenseRange c) (W : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E)
    (hW : ∀ a b : A, W (HilbertTensor.tmul ℂ (c a) (c b)) =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.tmul ℂ (c ((ℛ ℂ a).left i)) (c ((ℛ ℂ a).right i * b))) :
    HilbertTensor.IsPentagon W := by
  let tc : A ⊗[ℂ] A →ₗ[ℂ] HilbertTensor ℂ E E :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x y ↦ HilbertTensor.tmul ℂ (c x) (c y))
      (fun _ _ _ ↦ by simp [HilbertTensor.add_tmul]) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [HilbertTensor.tmul_add]) (fun _ _ _ ↦ by simp)
  have hW_tc (a b : A) : W (HilbertTensor.tmul ℂ (c a) (c b)) =
      tc (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (a ⊗ₜ[ℂ] b)) := by
    rw [hW a b, TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, ← (ℛ ℂ a).eq, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [tc, Algebra.TensorProduct.tmul_mul_tmul]
  rw [HilbertTensor.isPentagon_iff]; refine hom_ext_dense₃ c hc fun a b d ↦ ?_
  have hrhs_expand (i : A × A) : HilbertTensor.leg23 E W
      (HilbertTensor.tmul ℂ (c ((ℛ ℂ a).left i))
        (HilbertTensor.tmul ℂ (c ((ℛ ℂ a).right i * b)) (c d))) =
      ∑ j ∈ (ℛ ℂ ((ℛ ℂ a).right i)).index, ∑ k ∈ (ℛ ℂ b).index,
        HilbertTensor.tmul ℂ (c ((ℛ ℂ a).left i))
          (HilbertTensor.tmul ℂ (c ((ℛ ℂ ((ℛ ℂ a).right i)).left j * (ℛ ℂ b).left k))
            (c (((ℛ ℂ ((ℛ ℂ a).right i)).right j * (ℛ ℂ b).right k) * d))) := by
    rw [HilbertTensor.leg23_tmul, hW_tc, TauCeti.HopfAlgebra.comulMulRightEquiv_tmul,
      Bialgebra.comul_mul, ← (ℛ ℂ ((ℛ ℂ a).right i)).eq, ← (ℛ ℂ b).eq, Finset.sum_mul,
      Finset.sum_mul, map_sum, ← HilbertTensor.tmulRight_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [tc, Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply, HilbertTensor.tmulRight_apply]
  have hlhs : (HilbertTensor.leg12 E W ∘L (HilbertTensor.leg13 E W ∘L HilbertTensor.leg23 E W))
      (HilbertTensor.tmul ℂ (c a) (HilbertTensor.tmul ℂ (c b) (c d))) =
      ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ ((ℛ ℂ a).left i)).index, ∑ k ∈ (ℛ ℂ b).index,
        HilbertTensor.tmul ℂ (c ((ℛ ℂ ((ℛ ℂ a).left i)).left j))
          (HilbertTensor.tmul ℂ (c ((ℛ ℂ ((ℛ ℂ a).left i)).right j * (ℛ ℂ b).left k))
            (c ((ℛ ℂ a).right i * ((ℛ ℂ b).right k * d)))) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, HilbertTensor.leg23_tmul,
      hW b d, ← HilbertTensor.tmulRight_apply, map_sum, map_sum, map_sum]
    simp_rw [HilbertTensor.tmulRight_apply, leg13_sum_tmul W _ _ _ _ _ _ (hW a _), map_sum,
      leg12_sum_tmul W _ _ _ _ _ _ (hW _ _)]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hrhs : (HilbertTensor.leg23 E W ∘L HilbertTensor.leg12 E W)
      (HilbertTensor.tmul ℂ (c a) (HilbertTensor.tmul ℂ (c b) (c d))) =
      ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ ((ℛ ℂ a).right i)).index, ∑ k ∈ (ℛ ℂ b).index,
        HilbertTensor.tmul ℂ (c ((ℛ ℂ a).left i))
          (HilbertTensor.tmul ℂ (c ((ℛ ℂ ((ℛ ℂ a).right i)).left j * (ℛ ℂ b).left k))
            (c (((ℛ ℂ ((ℛ ℂ a).right i)).right j * (ℛ ℂ b).right k) * d))) := by
    rw [ContinuousLinearMap.comp_apply, leg12_sum_tmul W _ _ _ _ _ _ (hW a b), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hrhs_expand i
  rw [hlhs, hrhs]
  let P2 : A ⊗[ℂ] A →ₗ[ℂ] HilbertTensor ℂ E E :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ
      (fun y z ↦ ∑ k ∈ (ℛ ℂ b).index,
        HilbertTensor.tmul ℂ (c (y * (ℛ ℂ b).left k)) (c (z * ((ℛ ℂ b).right k * d))))
      (fun _ _ _ ↦ by simp [add_mul, HilbertTensor.add_tmul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [Finset.smul_sum])
      (fun _ _ _ ↦ by simp [add_mul, HilbertTensor.tmul_add, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [Finset.smul_sum])
  let P3 : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] HilbertTensor ℂ E (HilbertTensor ℂ E E) :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x w ↦ HilbertTensor.tmul ℂ (c x) (P2 w))
      (fun _ _ _ ↦ by simp [HilbertTensor.add_tmul]) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [HilbertTensor.tmul_add]) (fun _ _ _ ↦ by simp)
  have hco := congrArg P3 (Coalgebra.sum_tmul_tmul_eq (ℛ ℂ a)
    (fun i ↦ ℛ ℂ ((ℛ ℂ a).left i)) (fun i ↦ ℛ ℂ ((ℛ ℂ a).right i)))
  have hP3 (x y z : A) : P3 (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
      ∑ k ∈ (ℛ ℂ b).index, HilbertTensor.tmul ℂ (c x)
        (HilbertTensor.tmul ℂ (c (y * (ℛ ℂ b).left k)) (c (z * ((ℛ ℂ b).right k * d)))) := by
    simp only [P3, P2, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      ← HilbertTensor.tmulRight_apply, map_sum]
  simp only [map_sum, hP3] at hco; simpa only [mul_assoc] using hco

private lemma intertwining_of_comulMulRight {A : Type*} [Ring A] [HopfAlgebra ℂ A]
    (c : A →ₗ[ℂ] E) (hc : DenseRange c) (tc : A ⊗[ℂ] A →ₗ[ℂ] HilbertTensor ℂ E E)
    (htc : ∀ a b : A, tc (a ⊗ₜ[ℂ] b) = HilbertTensor.tmul ℂ (c a) (c b))
    (W : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E)
    (hW : ∀ t : A ⊗[ℂ] A, W (tc t) = tc (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) t))
    (π : A →ₗ[ℂ] (E →L[ℂ] E)) (hπ : ∀ a b : A, π a (c b) = c (a * b))
    (π₂ : A ⊗[ℂ] A →ₗ[ℂ] (HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E))
    (hπ₂ : ∀ a b : A, π₂ (a ⊗ₜ[ℂ] b) = HilbertTensor.mapL (π a) (π b)) (x : A) :
    W ∘L HilbertTensor.mapL (π x) (.id ℂ E) = π₂ (Coalgebra.comul (R := ℂ) x) ∘L W := by
  have hact (t w : A ⊗[ℂ] A) : π₂ t (tc w) = tc (t * w) := by
    refine TensorProduct.inductionOn t (fun p q ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
      rw [map_add, add_apply, ih₁, ih₂, add_mul, map_add]
    refine TensorProduct.inductionOn w (fun r s ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
      rw [map_add, map_add, ih₁, ih₂, mul_add, map_add]
    rw [hπ₂, htc, HilbertTensor.mapL_tmul, hπ, hπ, Algebra.TensorProduct.tmul_mul_tmul, htc]
  refine hom_ext_dense₂ c hc fun a b ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, HilbertTensor.mapL_tmul,
    ContinuousLinearMap.id_apply, hπ, ← htc, ← htc, hW, hW, hact,
    TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, TauCeti.HopfAlgebra.comulMulRightEquiv_tmul,
    Bialgebra.comul_mul, mul_assoc]

private lemma tmul_ne_one_of_comul_tmul {A : Type*} [Ring A] [HopfAlgebra ℂ A]
    (c : A →ₗ[ℂ] E) (tc : A ⊗[ℂ] A →ₗ[ℂ] HilbertTensor ℂ E E)
    (htc : ∀ a b : A, tc (a ⊗ₜ[ℂ] b) = HilbertTensor.tmul ℂ (c a) (c b))
    (W : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E)
    (hW : ∀ t : A ⊗[ℂ] A, W (tc t) = tc (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) t))
    {x : A} (hcomul : Coalgebra.comul (R := ℂ) x = x ⊗ₜ[ℂ] x)
    (hxx : ⟪c x, c x⟫_ℂ = 1) (hx1 : ⟪c x, c 1⟫_ℂ = 0) : W ≠ 1 := by
  intro hW1
  have hWx : W (HilbertTensor.tmul ℂ (c x) (c 1)) = HilbertTensor.tmul ℂ (c x) (c x) := by
    rw [← htc, hW, TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, hcomul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, htc]
  have happ := DFunLike.congr_fun hW1 (HilbertTensor.tmul ℂ (c x) (c 1))
  rw [hWx, one_apply_eq_self] at happ
  have hin : ⟪HilbertTensor.tmul ℂ (c x) (c x), HilbertTensor.tmul ℂ (c x) (c x)⟫_ℂ =
      ⟪HilbertTensor.tmul ℂ (c x) (c x), HilbertTensor.tmul ℂ (c x) (c 1)⟫_ℂ :=
    congrArg (fun v ↦ ⟪HilbertTensor.tmul ℂ (c x) (c x), v⟫_ℂ) happ
  rw [HilbertTensor.inner_tmul, HilbertTensor.inner_tmul, hxx, hx1, mul_one, mul_zero] at hin
  exact one_ne_zero hin

section CompleteHelpers
variable [CompleteSpace E]
private noncomputable def tensorStarAlgHom {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (π : A →⋆ₐ[ℂ] (E →L[ℂ] E)) :
    A ⊗[ℂ] A →⋆ₐ[ℂ] (HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E) :=
  let L : A ⊗[ℂ] A →ₗ[ℂ] (HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E) :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x y ↦ HilbertTensor.mapL (π x) (π y))
      (fun _ _ _ ↦ by rw [map_add, HilbertTensor.mapL_add_left])
      (fun _ _ _ ↦ by rw [map_smul, HilbertTensor.mapL_smul_left])
      (fun _ _ _ ↦ by rw [map_add, HilbertTensor.mapL_add_right])
      (fun _ _ _ ↦ by rw [map_smul, HilbertTensor.mapL_smul_right])
  have hmul (x₁ x₂ y₁ y₂ : A) : L ((x₁ * x₂) ⊗ₜ[ℂ] (y₁ * y₂)) =
      L (x₁ ⊗ₜ[ℂ] y₁) * L (x₂ ⊗ₜ[ℂ] y₂) := by
    simp only [L, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_mul, HilbertTensor.mapL_mul]
  have hone : L (1 ⊗ₜ[ℂ] 1) = 1 := by
    simp only [L, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_one, HilbertTensor.mapL_one_one]
  { Algebra.TensorProduct.algHomOfLinearMapTensorProduct L hmul hone with
    map_star' := fun t ↦ TensorProduct.inductionOn t
      (fun x y ↦ by
        change L (star (x ⊗ₜ[ℂ] y)) = star (L (x ⊗ₜ[ℂ] y))
        simp only [L, TensorProduct.star_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_star, HilbertTensor.star_mapL])
      (fun u v (hu : L (star u) = star (L u)) (hv : L (star v) = star (L v)) ↦ by
        change L (star (u + v)) = star (L (u + v))
        rw [star_add, map_add, hu, hv, map_add, star_add]) }

private lemma tensorStarAlgHom_tmul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (π : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (x y : A) :
    tensorStarAlgHom π (x ⊗ₜ[ℂ] y) = HilbertTensor.mapL (π x) (π y) := rfl

private lemma eq_tensorStarAlgHom_of_tmul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (π : A →⋆ₐ[ℂ] (E →L[ℂ] E))
    (ψ : A ⊗[ℂ] A →⋆ₐ[ℂ] (HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E))
    (hψ : ∀ x y : A, ψ (x ⊗ₜ[ℂ] y) = HilbertTensor.mapL (π x) (π y)) :
    ψ = tensorStarAlgHom π := by
  refine StarAlgHom.ext fun t ↦ TensorProduct.inductionOn t
    (fun x y ↦ by rw [hψ, tensorStarAlgHom_tmul])
    fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂]

private lemma closure_range_eq_rightLegClosure_of_dense {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] (c : A → E) (hc : DenseRange c)
    (π : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (W : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E)
    (hslice : ∀ a b : A, HilbertTensor.leftSlice (c a) (c b) W ∈ Set.range π)
    (hinv : ∀ a : A, π a ∈ HilbertTensor.rightLegSpan W) :
    closure (Set.range π) = (HilbertTensor.rightLegClosure W : Set (E →L[ℂ] E)) := by
  have hsub1 : Set.range π ⊆ HilbertTensor.rightLegClosure W := by
    rintro _ ⟨a, rfl⟩; exact HilbertTensor.rightLegSpan_le_rightLegClosure W (hinv a)
  have hle1 : closure (Set.range π) ⊆ HilbertTensor.rightLegClosure W :=
    closure_minimal hsub1 (HilbertTensor.isClosed_rightLegClosure W)
  have hslice_all (ξ η : E) : HilbertTensor.leftSlice ξ η W ∈ closure (Set.range π) := by
    have hcont_r (x : E) : Continuous fun y : E ↦ HilbertTensor.leftSlice x y W :=
      (LipschitzWith.of_dist_le' (K := ‖W‖ * ‖x‖) fun y₁ y₂ ↦ by
        have h1 := HilbertTensor.leftSlice_add_mid x y₁ (-y₂) W
        have h2 : HilbertTensor.leftSlice x (-y₂) W = -HilbertTensor.leftSlice x y₂ W := by
          simpa [neg_one_smul] using HilbertTensor.leftSlice_smul_mid (-1 : ℂ) x y₂ W
        rw [h2, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1; rw [dist_eq_norm, dist_eq_norm, ← h1]
        exact HilbertTensor.norm_leftSlice_le x _ W).continuous
    have hcont_l (y : E) : Continuous fun x : E ↦ HilbertTensor.leftSlice x y W :=
      (LipschitzWith.of_dist_le' (K := ‖W‖ * ‖y‖) fun x₁ x₂ ↦ by
        have h1 := HilbertTensor.leftSlice_add_left x₁ (-x₂) y W
        have h2 : HilbertTensor.leftSlice (-x₂) y W = -HilbertTensor.leftSlice x₂ y W := by
          have := HilbertTensor.leftSlice_smul_left (-1 : ℂ) x₂ y W
          rwa [neg_one_smul, star_neg, star_one, neg_one_smul] at this
        rw [h2, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1; rw [dist_eq_norm, dist_eq_norm, ← h1,
          mul_right_comm]; exact HilbertTensor.norm_leftSlice_le _ y W).continuous
    have hc_all (a : A) : HilbertTensor.leftSlice (c a) η W ∈ closure (Set.range π) :=
      hc.induction_on η (isClosed_closure.preimage (hcont_r (c a))) fun b ↦
        subset_closure (hslice a b)
    exact hc.induction_on ξ (isClosed_closure.preimage (hcont_l η)) hc_all
  let S : StarSubalgebra ℂ (E →L[ℂ] E) := π.range.topologicalClosure
  have hS_coe : (S : Set (E →L[ℂ] E)) = closure (Set.range π) := by
    have hr : (π.range : Set (E →L[ℂ] E)) = Set.range π := by ext T; exact Iff.rfl
    rw [← hr]; rfl
  have hsub2 : (HilbertTensor.rightLegSpan W : Set (E →L[ℂ] E)) ⊆ closure (Set.range π) := by
    rw [← hS_coe]; change HilbertTensor.rightLegSpan W ≤ S.toSubalgebra.toSubmodule
    rw [HilbertTensor.rightLegSpan_def, Submodule.span_le]; rintro _ ⟨ξ, η, rfl⟩
    change HilbertTensor.leftSlice ξ η W ∈ (S : Set (E →L[ℂ] E)); rw [hS_coe]; exact hslice_all ξ η
  have hle2 : (HilbertTensor.rightLegClosure W : Set (E →L[ℂ] E)) ⊆ closure (Set.range π) := by
    rw [HilbertTensor.rightLegClosure_def, Submodule.topologicalClosure_coe]
    exact closure_minimal hsub2 isClosed_closure
  exact Set.Subset.antisymm hle1 hle2
end CompleteHelpers
end HilbertTensorHelpers

/-! ### 2. Algebraic GNS Tensor Unitary and Completed Haar Multiplicative Unitary -/
namespace TauCeti.StarPositiveFunctional
section TensorInclusion
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
/-- The canonical linear map `A ⊗[ℂ] A →ₗ[ℂ] HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS` sending
each pure tensor `a ⊗ₜ b` to `HilbertTensor.tmul ℂ (φ.hilbertClassMap a) (φ.hilbertClassMap b)`. -/
noncomputable def hilbertTensorClassMap (φ : StarPositiveFunctional A) :
    A ⊗[ℂ] A →ₗ[ℂ] HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS :=
  (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry Completion.toComplₗᵢ
    Completion.toComplₗᵢ)).toLinearMap.comp (TensorProduct.map φ.classMap φ.classMap)

private lemma hilbertTensorClassMap_def (φ : StarPositiveFunctional A) :
    φ.hilbertTensorClassMap = (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry
      Completion.toComplₗᵢ Completion.toComplₗᵢ)).toLinearMap.comp
      (TensorProduct.map φ.classMap φ.classMap) := by rw [hilbertTensorClassMap]

/-- Evaluation of `φ.hilbertTensorClassMap` on an algebraic pure tensor `a ⊗ₜ[ℂ] b`. -/
@[simp, grind =] theorem hilbertTensorClassMap_tmul (φ : StarPositiveFunctional A) (a b : A) :
    φ.hilbertTensorClassMap (a ⊗ₜ[ℂ] b) =
      HilbertTensor.tmul ℂ (φ.hilbertClassMap a) (φ.hilbertClassMap b) := by
  simp [hilbertTensorClassMap, φ.hilbertClassMap_apply, HilbertTensor.tmul_def]
end TensorInclusion
section AntipodeSlice
variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
private lemma sum_antipode_coassoc_slice (φ : StarPositiveFunctional A) {a : A} {ι : Type*}
    (r : Coalgebra.Repr ℂ a ι) :
    ∑ i ∈ r.index, TensorProduct.lid ℂ A
      ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ (HopfAlgebra.antipode ℂ (r.left i)))).rTensor A
        (Coalgebra.comul (R := ℂ) (r.right i))) = φ 1 • a := by
  let B2 : A →ₗ[ℂ] A ⊗[ℂ] A →ₗ[ℂ] A := LinearMap.mk₂ ℂ
    (fun y z ↦ TensorProduct.lid ℂ A ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ y)).rTensor A z))
    (fun y₁ y₂ z ↦ by
      have h : φ.toLinearMap.comp (LinearMap.mulLeft ℂ (y₁ + y₂)) =
          φ.toLinearMap.comp (LinearMap.mulLeft ℂ y₁) +
            φ.toLinearMap.comp (LinearMap.mulLeft ℂ y₂) := by ext t; simp [add_mul]
      rw [h, LinearMap.rTensor_add, LinearMap.add_apply, map_add])
    (fun c y z ↦ by
      have h : φ.toLinearMap.comp (LinearMap.mulLeft ℂ (c • y)) =
          c • φ.toLinearMap.comp (LinearMap.mulLeft ℂ y) := by ext t; simp
      rw [h, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let P : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] A := TensorProduct.lift (B2.comp (HopfAlgebra.antipode ℂ))
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq r
    (fun i ↦ ℛ ℂ (r.left i)) (fun i ↦ ℛ ℂ (r.right i))).symm
  have hLHS : ∑ i ∈ r.index, TensorProduct.lid ℂ A
      ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ (HopfAlgebra.antipode ℂ (r.left i)))).rTensor A
        (Coalgebra.comul (R := ℂ) (r.right i))) =
      ∑ i ∈ r.index, ∑ j ∈ (ℛ ℂ (r.right i)).index,
        φ (HopfAlgebra.antipode ℂ (r.left i) * (ℛ ℂ (r.right i)).left j) •
          (ℛ ℂ (r.right i)).right j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← (ℛ ℂ (r.right i)).eq, map_sum, map_sum]; rfl
  simp only [P, B2, map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mk₂_apply,
    LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, toLinearMap_apply,
    TensorProduct.lid_tmul] at hc
  rw [hLHS, hc]
  have hinner (i : ι) : ∑ j ∈ (ℛ ℂ (r.left i)).index,
      φ (HopfAlgebra.antipode ℂ ((ℛ ℂ (r.left i)).left j) * (ℛ ℂ (r.left i)).right j) •
        r.right i = φ 1 • (Coalgebra.counit (R := ℂ) (r.left i) • r.right i) := by
    rw [← Finset.sum_smul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul, map_smul,
      smul_assoc, smul_comm]
  simp_rw [hinner, ← Finset.smul_sum, Coalgebra.sum_counit_smul]
end AntipodeSlice
section HaarUnitary
variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A]
/-- **Algebraic GNS Haar tensor unitary**: for any algebraically positive right-invariant integral
`φ` on a complex Hopf `⋆`-algebra `A`, Hopf's right-cancellation equivalence
`a ⊗ b ↦ Δ(a)(1 ⊗ b)` descends unconditionally to a surjective linear isometric equivalence of
`φ.GNS ⊗[ℂ] φ.GNS`. -/
noncomputable def haarAlgebraicUnitary (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    (φ.GNS ⊗[ℂ] φ.GNS) ≃ₗᵢ[ℂ] (φ.GNS ⊗[ℂ] φ.GNS) := by classical
  exact if h0 : φ.toLinearMap = 0 then LinearIsometryEquiv.refl ℂ (φ.GNS ⊗[ℂ] φ.GNS)
  else
    let eGNS : A ≃ₗ[ℂ] φ.GNS := LinearEquiv.ofBijective φ.classMap
      ⟨φ.classMap_injective_iff.mpr (φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral hR h0),
        φ.classMap_surjective⟩
    let e := (TensorProduct.congr eGNS.symm eGNS.symm).trans
      ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).trans (TensorProduct.congr eGNS eGNS))
    e.isometryOfInner fun u v ↦ by
      refine TensorProduct.inductionOn u (fun x₁ y₁ ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
        rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]
      refine TensorProduct.inductionOn v (fun x₂ y₂ ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
        rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
      obtain ⟨a, rfl⟩ := φ.classMap_surjective x₁; obtain ⟨b, rfl⟩ := φ.classMap_surjective y₁
      obtain ⟨c, rfl⟩ := φ.classMap_surjective x₂; obtain ⟨d, rfl⟩ := φ.classMap_surjective y₂
      have he (p q : A) : e (φ.classMap p ⊗ₜ[ℂ] φ.classMap q) = TensorProduct.map φ.classMap
          φ.classMap (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (p ⊗ₜ[ℂ] q)) := by
        have hs (z : A) : eGNS.symm (φ.classMap z) = z := eGNS.symm_apply_apply z
        have hcongr : (TensorProduct.congr eGNS eGNS).toLinearMap =
            TensorProduct.map φ.classMap φ.classMap := by ext z₁ z₂; rfl
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          hs p, hs q, ← LinearEquiv.coe_toLinearMap (TensorProduct.congr eGNS eGNS), hcongr]
      rw [he a b, he c d]; exact φ.inner_map_classMap_comulMulRightEquiv hR a b c d

/-- Unconditional action of `φ.haarAlgebraicUnitary hR` on pure tensors of GNS classes. -/
@[simp, grind =] theorem haarAlgebraicUnitary_tmul_classMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    φ.haarAlgebraicUnitary hR (φ.classMap a ⊗ₜ[ℂ] φ.classMap b) =
      TensorProduct.map φ.classMap φ.classMap
        (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (a ⊗ₜ[ℂ] b)) := by
  rw [haarAlgebraicUnitary]; split_ifs with h0
  · have hc (x : A) : φ.classMap x = 0 :=
      (φ.classMap_eq_zero_iff x).mpr (LinearMap.congr_fun h0 _)
    have hmap : TensorProduct.map φ.classMap φ.classMap = 0 := by ext x y; simp [hc]
    simp [hc, hmap]
  · let eGNS : A ≃ₗ[ℂ] φ.GNS := LinearEquiv.ofBijective φ.classMap
      ⟨φ.classMap_injective_iff.mpr (φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral hR h0),
        φ.classMap_surjective⟩
    have hs (z : A) : eGNS.symm (φ.classMap z) = z := eGNS.symm_apply_apply z
    have hcongr : (TensorProduct.congr eGNS eGNS).toLinearMap =
        TensorProduct.map φ.classMap φ.classMap := by ext z₁ z₂; rfl
    change ((TensorProduct.congr eGNS.symm eGNS.symm).trans
      ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).trans (TensorProduct.congr eGNS eGNS)))
        (φ.classMap a ⊗ₜ[ℂ] φ.classMap b) = _
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      hs a, hs b, ← LinearEquiv.coe_toLinearMap (TensorProduct.congr eGNS eGNS), hcongr]

/-- Unconditional action of `(φ.haarAlgebraicUnitary hR).symm` on pure tensors of GNS classes. -/
@[simp, grind =] theorem haarAlgebraicUnitary_symm_tmul_classMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    (φ.haarAlgebraicUnitary hR).symm (φ.classMap a ⊗ₜ[ℂ] φ.classMap b) =
      TensorProduct.map φ.classMap φ.classMap
        ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).symm (a ⊗ₜ[ℂ] b)) := by
  apply (φ.haarAlgebraicUnitary hR).injective; rw [LinearIsometryEquiv.apply_symm_apply]
  let t := (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).symm (a ⊗ₜ[ℂ] b)
  have ht : ∀ s : A ⊗[ℂ] A,
      φ.haarAlgebraicUnitary hR (TensorProduct.map φ.classMap φ.classMap s) =
        TensorProduct.map φ.classMap φ.classMap
          (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) s) := fun s ↦
    TensorProduct.inductionOn s (fun x y ↦ φ.haarAlgebraicUnitary_tmul_classMap hR x y)
      fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  rw [ht t, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]

/-- Uniqueness of `φ.haarAlgebraicUnitary hR` from its action on pure tensors of GNS classes. -/
theorem eq_haarAlgebraicUnitary_of_tmul_classMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral)
    (e : (φ.GNS ⊗[ℂ] φ.GNS) ≃ₗᵢ[ℂ] (φ.GNS ⊗[ℂ] φ.GNS))
    (he : ∀ a b : A, e (φ.classMap a ⊗ₜ[ℂ] φ.classMap b) =
      TensorProduct.map φ.classMap φ.classMap
        (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) (a ⊗ₜ[ℂ] b))) :
    e = φ.haarAlgebraicUnitary hR := by
  ext u; refine TensorProduct.inductionOn u (fun x y ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    rw [map_add, map_add, ih₁, ih₂]
  obtain ⟨a, rfl⟩ := φ.classMap_surjective x; obtain ⟨b, rfl⟩ := φ.classMap_surjective y
  rw [he, φ.haarAlgebraicUnitary_tmul_classMap hR]

private noncomputable abbrev complTensorMap (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] : X ⊗[ℂ] X →ₗᵢ[ℂ] HilbertTensor ℂ (Completion X) (Completion X) :=
  Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry Completion.toComplₗᵢ Completion.toComplₗᵢ)

private noncomputable def extendTensorIsometry {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (e : (X ⊗[ℂ] X) ≃ₗᵢ[ℂ] (X ⊗[ℂ] X)) :
    HilbertTensor ℂ (Completion X) (Completion X) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (Completion X) (Completion X) :=
  e.toLinearEquiv.extendOfIsometry (complTensorMap X).toLinearMap (complTensorMap X).toLinearMap
    (HilbertTensor.denseRange_mapIsometry Completion.denseRange_coe Completion.denseRange_coe)
    (HilbertTensor.denseRange_mapIsometry Completion.denseRange_coe Completion.denseRange_coe)
    fun t ↦ by
      rw [LinearIsometry.coe_toLinearMap, (complTensorMap X).norm_map,
        (complTensorMap X).norm_map]; exact e.norm_map t

private lemma extendTensorIsometry_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (e : (X ⊗[ℂ] X) ≃ₗᵢ[ℂ] (X ⊗[ℂ] X)) (s : X ⊗[ℂ] X) :
    extendTensorIsometry e (complTensorMap X s) = complTensorMap X (e s) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ s

private lemma extendTensorIsometry_symm_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (e : (X ⊗[ℂ] X) ≃ₗᵢ[ℂ] (X ⊗[ℂ] X)) (s : X ⊗[ℂ] X) :
    (extendTensorIsometry e).symm (complTensorMap X s) = complTensorMap X (e.symm s) :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ s

/-- **Completed Haar multiplicative unitary equivalence** extending `φ.haarAlgebraicUnitary hR`. -/
noncomputable def haarUnitaryIsometry (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS ≃ₗᵢ[ℂ] HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS :=
  extendTensorIsometry (φ.haarAlgebraicUnitary hR)

/-- **Completed Haar multiplicative unitary operator** $W_\varphi$ on
`HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS`. -/
noncomputable def haarUnitary (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS →L[ℂ] HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS :=
  (φ.haarUnitaryIsometry hR).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `TauCeti.StarPositiveFunctional.haarUnitary`. -/
theorem haarUnitary_def (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    φ.haarUnitary hR = (φ.haarUnitaryIsometry hR).toLinearIsometry.toContinuousLinearMap := by
  rw [haarUnitary]

/-- Pointwise coincidence of `φ.haarUnitaryIsometry hR` with `φ.haarUnitary hR`. -/
@[simp, grind =] theorem haarUnitaryIsometry_apply (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral)
    (w : HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS) :
    φ.haarUnitaryIsometry hR w = φ.haarUnitary hR w := by rw [haarUnitary_def]; rfl

/-- Coordinate-free action of `φ.haarUnitary hR` on `φ.hilbertTensorClassMap`. -/
theorem haarUnitary_hilbertTensorClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (t : A ⊗[ℂ] A) :
    φ.haarUnitary hR (φ.hilbertTensorClassMap t) =
      φ.hilbertTensorClassMap (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) t) := by
  refine TensorProduct.inductionOn t (fun a b ↦ ?_) fun _ _ hu hv ↦ by
    rw [map_add, map_add, hu, hv, map_add, map_add]
  rw [haarUnitary_def, haarUnitaryIsometry, hilbertTensorClassMap_def]
  exact (extendTensorIsometry_eq (φ.haarAlgebraicUnitary hR) _).trans
    (congrArg _ (φ.haarAlgebraicUnitary_tmul_classMap hR a b))

/-- Coordinate-free action of `(φ.haarUnitary hR).adjoint` on `φ.hilbertTensorClassMap`. -/
theorem adjoint_haarUnitary_hilbertTensorClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (t : A ⊗[ℂ] A) :
    (φ.haarUnitary hR).adjoint (φ.hilbertTensorClassMap t) =
      φ.hilbertTensorClassMap ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).symm t) := by
  rw [haarUnitary_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.adjoint_eq_symm]
  refine TensorProduct.inductionOn t (fun a b ↦ ?_) fun _ _ hu hv ↦ by
    rw [map_add, map_add, hu, hv, map_add, map_add]
  rw [haarUnitaryIsometry, hilbertTensorClassMap_def]
  exact (extendTensorIsometry_symm_eq (φ.haarAlgebraicUnitary hR) _).trans
    (congrArg _ (φ.haarAlgebraicUnitary_symm_tmul_classMap hR a b))

/-- Pure-tensor Sweedler evaluation of `φ.haarUnitary hR` on completed GNS classes. -/
theorem haarUnitary_tmul_hilbertClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    φ.haarUnitary hR (HilbertTensor.tmul ℂ (φ.hilbertClassMap a) (φ.hilbertClassMap b)) =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.tmul ℂ (φ.hilbertClassMap ((ℛ ℂ a).left i))
        (φ.hilbertClassMap ((ℛ ℂ a).right i * b)) := by
  rw [← φ.hilbertTensorClassMap_tmul, φ.haarUnitary_hilbertTensorClassMap hR,
    TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, ← (ℛ ℂ a).eq, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Pure-tensor Sweedler evaluation of `φ.haarUnitaryIsometry hR` on completed GNS classes. -/
theorem haarUnitaryIsometry_tmul_hilbertClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    φ.haarUnitaryIsometry hR (HilbertTensor.tmul ℂ (φ.hilbertClassMap a) (φ.hilbertClassMap b)) =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.tmul ℂ (φ.hilbertClassMap ((ℛ ℂ a).left i))
        (φ.hilbertClassMap ((ℛ ℂ a).right i * b)) := by
  rw [haarUnitaryIsometry_apply]; exact φ.haarUnitary_tmul_hilbertClassMap hR a b

/-- Pure-tensor Sweedler evaluation of `(φ.haarUnitary hR).adjoint` via the antipode `S`. -/
theorem adjoint_haarUnitary_tmul_hilbertClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    (φ.haarUnitary hR).adjoint
        (HilbertTensor.tmul ℂ (φ.hilbertClassMap a) (φ.hilbertClassMap b)) =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.tmul ℂ (φ.hilbertClassMap ((ℛ ℂ a).left i))
        (φ.hilbertClassMap (HopfAlgebra.antipode ℂ ((ℛ ℂ a).right i) * b)) := by
  rw [← φ.hilbertTensorClassMap_tmul, φ.adjoint_haarUnitary_hilbertTensorClassMap hR,
    TauCeti.HopfAlgebra.comulMulRightEquiv_symm_tmul, ← (ℛ ℂ a).eq, map_sum, Finset.sum_mul,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Pure-tensor Sweedler evaluation of `(φ.haarUnitaryIsometry hR).symm` on GNS classes. -/
theorem haarUnitaryIsometry_symm_tmul_hilbertClassMap (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a b : A) :
    (φ.haarUnitaryIsometry hR).symm
        (HilbertTensor.tmul ℂ (φ.hilbertClassMap a) (φ.hilbertClassMap b)) =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.tmul ℂ (φ.hilbertClassMap ((ℛ ℂ a).left i))
        (φ.hilbertClassMap (HopfAlgebra.antipode ℂ ((ℛ ℂ a).right i) * b)) := by
  have hadj : ((φ.haarUnitaryIsometry hR).symm : HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS →L[ℂ]
      HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS) = (φ.haarUnitary hR).adjoint := by
    rw [haarUnitary_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
      LinearIsometryEquiv.adjoint_eq_symm]
  exact DFunLike.congr_fun hadj _ |>.trans (φ.adjoint_haarUnitary_tmul_hilbertClassMap hR a b)

/-- `φ.haarUnitary hR` fixes `φ.hilbertCyclicVector ⊗̂ ξ` for every vector `ξ : φ.HilbertGNS`. -/
@[simp, grind =] theorem haarUnitary_tmul_hilbertCyclicVector (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (ξ : φ.HilbertGNS) :
    φ.haarUnitary hR (HilbertTensor.tmul ℂ φ.hilbertCyclicVector ξ) =
      HilbertTensor.tmul ℂ φ.hilbertCyclicVector ξ := by
  have hclm : (φ.haarUnitary hR).comp (HilbertTensor.tmulRight ℂ φ.hilbertCyclicVector) =
      HilbertTensor.tmulRight ℂ φ.hilbertCyclicVector :=
    φ.hilbertClassMap_clm_ext fun b ↦ by
      simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply,
        φ.hilbertCyclicVector_def, ← φ.hilbertTensorClassMap_tmul,
        φ.haarUnitary_hilbertTensorClassMap hR, TauCeti.HopfAlgebra.comulMulRightEquiv_tmul,
        Bialgebra.comul_one, one_mul]
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply] using
    DFunLike.congr_fun hclm ξ

/-- The completed Haar operator `φ.haarUnitary hR` is a unitary bounded operator on
`HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS`. -/
@[simp, grind .] theorem haarUnitary_mem_unitary (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    φ.haarUnitary hR ∈ unitary
      (HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS →L[ℂ]
        HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS) := by
  rw [haarUnitary_def]; exact HilbertTensor.toContinuousLinearMap_mem_unitary _

/-- **Baaj--Skandalis pentagon equation for the Haar unitary**: `W₁₂ W₁₃ W₂₃ = W₂₃ W₁₂`. -/
theorem isPentagon_haarUnitary (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    HilbertTensor.IsPentagon (φ.haarUnitary hR) :=
  isPentagon_of_comulMulRight φ.hilbertClassMap φ.denseRange_hilbertClassMap (φ.haarUnitary hR)
    (φ.haarUnitary_tmul_hilbertClassMap hR)

/-- **Haar multiplicative unitary theorem**: `φ.haarUnitary hR` is a multiplicative unitary on
`φ.HilbertGNS`. -/
theorem isMultiplicativeUnitary_haarUnitary (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    HilbertTensor.IsMultiplicativeUnitary (φ.haarUnitary hR) :=
  (HilbertTensor.isMultiplicativeUnitary_iff _).mpr
    ⟨φ.haarUnitary_mem_unitary hR, φ.isPentagon_haarUnitary hR⟩

/-- Specialization of `isMultiplicativeUnitary_haarUnitary` to any Woronowicz Haar state. -/
theorem IsHaarState.isMultiplicativeUnitary_haarUnitary
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    HilbertTensor.IsMultiplicativeUnitary (φ.haarUnitary hφ.isRightInvariantIntegral) :=
  φ.isMultiplicativeUnitary_haarUnitary hφ.isRightInvariantIntegral

/-! ### 3. Tensor `⋆`-Representation and Spatial Coproduct Intertwining -/
/-- The canonical unital `⋆`-representation `π_φ ⊗̂ π_φ` sending `x ⊗ₜ y` to
`HilbertTensor.mapL (φ.haarRepresentation hR x) (φ.haarRepresentation hR y)`. -/
noncomputable def haarTensorRepresentation (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    A ⊗[ℂ] A →⋆ₐ[ℂ]
      (HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS →L[ℂ]
        HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS) :=
  tensorStarAlgHom (φ.haarRepresentation hR)

/-- Evaluation of `φ.haarTensorRepresentation hR` on an algebraic pure tensor `x ⊗ₜ[ℂ] y`. -/
@[simp, grind =] theorem haarTensorRepresentation_tmul (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (x y : A) :
    φ.haarTensorRepresentation hR (x ⊗ₜ[ℂ] y) =
      HilbertTensor.mapL (φ.haarRepresentation hR x) (φ.haarRepresentation hR y) :=
  tensorStarAlgHom_tmul (φ.haarRepresentation hR) x y

/-- Uniqueness of `φ.haarTensorRepresentation hR` from its values on algebraic pure tensors. -/
theorem eq_haarTensorRepresentation_of_tmul (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral)
    (ψ : A ⊗[ℂ] A →⋆ₐ[ℂ]
      (HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS →L[ℂ]
        HilbertTensor ℂ φ.HilbertGNS φ.HilbertGNS))
    (hψ : ∀ x y : A, ψ (x ⊗ₜ[ℂ] y) =
      HilbertTensor.mapL (φ.haarRepresentation hR x) (φ.haarRepresentation hR y)) :
    ψ = φ.haarTensorRepresentation hR :=
  eq_tensorStarAlgHom_of_tmul (φ.haarRepresentation hR) ψ hψ

/-- Multiplicative intertwining `W_φ (π_φ(x) ⊗̂ id) = (π_φ ⊗̂ π_φ)(Δ(x)) W_φ`. -/
theorem haarUnitary_comp_mapL_haarRepresentation_id (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (x : A) :
    φ.haarUnitary hR ∘L HilbertTensor.mapL (φ.haarRepresentation hR x) (.id ℂ φ.HilbertGNS) =
      φ.haarTensorRepresentation hR (Coalgebra.comul (R := ℂ) x) ∘L φ.haarUnitary hR :=
  intertwining_of_comulMulRight φ.hilbertClassMap φ.denseRange_hilbertClassMap
    φ.hilbertTensorClassMap φ.hilbertTensorClassMap_tmul (φ.haarUnitary hR)
    (φ.haarUnitary_hilbertTensorClassMap hR) (φ.haarRepresentation hR).toAlgHom.toLinearMap
    (φ.haarRepresentation_hilbertClassMap hR)
    (φ.haarTensorRepresentation hR).toAlgHom.toLinearMap (φ.haarTensorRepresentation_tmul hR) x

/-- **Spatial coproduct intertwining (coordinate-free form)**:
`Δ̂_{W_φ}(π_φ(a)) = (π_φ ⊗̂ π_φ)(Δ(a))`. -/
theorem leftSpatialComul_haarUnitary_haarRepresentation (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a : A) :
    HilbertTensor.leftSpatialComul (φ.haarUnitary hR) (φ.haarRepresentation hR a) =
      φ.haarTensorRepresentation hR (Coalgebra.comul (R := ℂ) a) := by
  have hu : φ.haarUnitary hR ∘L (φ.haarUnitary hR).adjoint = .id ℂ _ :=
    (φ.haarUnitary_mem_unitary hR).2
  rw [HilbertTensor.leftSpatialComul_def, ← ContinuousLinearMap.comp_assoc,
    φ.haarUnitary_comp_mapL_haarRepresentation_id hR a, ContinuousLinearMap.comp_assoc, hu,
    ContinuousLinearMap.comp_id]

/-- **Spatial coproduct intertwining (explicit Sweedler sum form)**:
`Δ̂_{W_φ}(π_φ(a)) = ∑ i, π_φ(a_{(1), i}) ⊗̂ π_φ(a_{(2), i})`. -/
theorem leftSpatialComul_haarUnitary_haarRepresentation_eq_sum (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (a : A) :
    HilbertTensor.leftSpatialComul (φ.haarUnitary hR) (φ.haarRepresentation hR a) =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.mapL (φ.haarRepresentation hR ((ℛ ℂ a).left i))
        (φ.haarRepresentation hR ((ℛ ℂ a).right i)) := by
  rw [φ.leftSpatialComul_haarUnitary_haarRepresentation hR a, ← (ℛ ℂ a).eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ φ.haarTensorRepresentation_tmul hR _ _

/-! ### 4. Right-Leg Slices, Exact Finite Fourier-Slice Inversion, and Reduced $C^*$-Algebra -/
/-- **Right-leg GNS slice formula (coordinate-free form)**:
`(ω_{Λ̂_φ(c), Λ̂_φ(d)} ⊗ id)(W_φ) = π_φ((φ(c^* ·) ⊗ id)(Δ(d)))`. -/
theorem leftSlice_hilbertClassMap_haarUnitary (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (c d : A) :
    HilbertTensor.leftSlice (φ.hilbertClassMap c) (φ.hilbertClassMap d) (φ.haarUnitary hR) =
      φ.haarRepresentation hR (TensorProduct.lid ℂ A
        ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ (star c))).rTensor A
          (Coalgebra.comul (R := ℂ) d))) := by
  have hsweedler : TensorProduct.lid ℂ A
      ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ (star c))).rTensor A (Coalgebra.comul (R := ℂ) d)) =
      ∑ j ∈ (ℛ ℂ d).index, φ (star c * (ℛ ℂ d).left j) • (ℛ ℂ d).right j := by
    rw [← (ℛ ℂ d).eq, map_sum, map_sum]; rfl
  rw [hsweedler]; symm; rw [HilbertTensor.eq_leftSlice_iff]; intro u v
  let S := φ.haarRepresentation hR
    (∑ j ∈ (ℛ ℂ d).index, φ (star c * (ℛ ℂ d).left j) • (ℛ ℂ d).right j)
  have hclm : (innerSL ℂ u).comp S =
      (innerSL ℂ (HilbertTensor.tmul ℂ (φ.hilbertClassMap c) u)).comp
        ((φ.haarUnitary hR).comp (HilbertTensor.tmulRight ℂ (φ.hilbertClassMap d))) := by
    refine φ.hilbertClassMap_clm_ext fun b ↦ ?_
    have hconj : (innerSL ℂ (S (φ.hilbertClassMap b))) u =
        ((innerSL ℂ (φ.haarUnitary hR
            (HilbertTensor.tmul ℂ (φ.hilbertClassMap d) (φ.hilbertClassMap b)))).comp
          (HilbertTensor.tmulRight ℂ (φ.hilbertClassMap c))) u := by
      refine DFunLike.congr_fun (φ.hilbertClassMap_clm_ext fun a ↦ ?_) u
      have hLHS : ⟪S (φ.hilbertClassMap b), φ.hilbertClassMap a⟫_ℂ = ∑ j ∈ (ℛ ℂ d).index,
          star (φ (star c * (ℛ ℂ d).left j)) * φ (star ((ℛ ℂ d).right j * b) * a) := by
        simp only [S, map_sum, map_smul, sum_apply, smul_apply,
          φ.haarRepresentation_hilbertClassMap]
        rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsm := inner_smul_left (𝕜 := ℂ) (φ.hilbertClassMap ((ℛ ℂ d).right j * b))
          (φ.hilbertClassMap a) (φ (star c * (ℛ ℂ d).left j))
        rw [φ.inner_hilbertClassMap, ← Complex.star_def] at hsm; exact hsm
      have hRHS : ⟪φ.haarUnitary hR
            (HilbertTensor.tmul ℂ (φ.hilbertClassMap d) (φ.hilbertClassMap b)),
          HilbertTensor.tmul ℂ (φ.hilbertClassMap c) (φ.hilbertClassMap a)⟫_ℂ =
          ∑ j ∈ (ℛ ℂ d).index,
            φ (star ((ℛ ℂ d).left j) * c) * φ (star ((ℛ ℂ d).right j * b) * a) := by
        rw [φ.haarUnitary_tmul_hilbertClassMap hR, sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [HilbertTensor.inner_tmul, φ.inner_hilbertClassMap, φ.inner_hilbertClassMap]
      simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply, innerSL_apply_apply]
      rw [hLHS, hRHS]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← φ.map_star, star_mul, star_star]
    have hconj' := congrArg (starRingEnd ℂ) hconj
    rw [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply, innerSL_apply_apply,
      innerSL_apply_apply, inner_conj_symm, inner_conj_symm] at hconj'
    simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply, innerSL_apply_apply]
    exact hconj'
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply,
    innerSL_apply_apply] using DFunLike.congr_fun hclm v

/-- **Right-leg GNS slice formula (explicit Sweedler sum form)**:
`(ω_{Λ̂_φ(c), Λ̂_φ(d)} ⊗ id)(W_φ) = π_φ(∑ j, φ(c^* d_{(1), j}) d_{(2), j})`. -/
theorem leftSlice_hilbertClassMap_haarUnitary_eq_sum (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) (c d : A) :
    HilbertTensor.leftSlice (φ.hilbertClassMap c) (φ.hilbertClassMap d) (φ.haarUnitary hR) =
      φ.haarRepresentation hR
        (∑ j ∈ (ℛ ℂ d).index, φ (star c * (ℛ ℂ d).left j) • (ℛ ℂ d).right j) := by
  rw [φ.leftSlice_hilbertClassMap_haarUnitary hR c d, ← (ℛ ℂ d).eq, map_sum, map_sum]; rfl

/-- The reduced unital `C⋆`-subalgebra $\overline{\pi_\varphi(A)}^{\|\cdot\|} \subseteq
\mathcal{B}(\mathcal{H}_\varphi)$ of an algebraically positive right-invariant integral `φ`. -/
noncomputable def haarReducedCStarAlgebra (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    StarSubalgebra ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
  let _ : IsTopologicalRing (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
    NonUnitalSeminormedRing.toIsTopologicalRing (α := φ.HilbertGNS →L[ℂ] φ.HilbertGNS)
  let _ : NormedStarGroup (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
    CStarRing.to_normedStarGroup (E := φ.HilbertGNS →L[ℂ] φ.HilbertGNS)
  let _ : ContinuousStar (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
    NormedStarGroup.to_continuousStar (E := φ.HilbertGNS →L[ℂ] φ.HilbertGNS)
  ((φ.haarRepresentation hR).range :
    StarSubalgebra ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)).topologicalClosure

/-- Carrier set of `φ.haarReducedCStarAlgebra hR` as the norm closure of `Set.range π_φ`. -/
@[grind =] theorem coe_haarReducedCStarAlgebra (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    (φ.haarReducedCStarAlgebra hR : Set (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) =
      closure (Set.range (φ.haarRepresentation hR)) := by
  let H := φ.HilbertGNS
  have hr : (((φ.haarRepresentation hR).range : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
      Set.range (φ.haarRepresentation hR) := by ext T; exact Iff.rfl
  rw [haarReducedCStarAlgebra, ← hr]; rfl

/-- Membership characterization for `φ.haarReducedCStarAlgebra hR`. -/
@[grind =] theorem mem_haarReducedCStarAlgebra_iff (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} :
    T ∈ φ.haarReducedCStarAlgebra hR ↔ T ∈ closure (Set.range (φ.haarRepresentation hR)) := by
  rw [← SetLike.mem_coe, φ.coe_haarReducedCStarAlgebra hR]

/-- `φ.haarReducedCStarAlgebra hR` is norm-closed in `φ.HilbertGNS →L[ℂ] φ.HilbertGNS`. -/
theorem isClosed_haarReducedCStarAlgebra (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    IsClosed (φ.haarReducedCStarAlgebra hR : Set (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) := by
  rw [φ.coe_haarReducedCStarAlgebra hR]; exact isClosed_closure

/-- Canonical unital `CStarAlgebra` structure on `φ.haarReducedCStarAlgebra hR`. -/
noncomputable instance instCStarAlgebraHaarReducedCStarAlgebra (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) :
    CStarAlgebra (φ.haarReducedCStarAlgebra hR) :=
  StarSubalgebra.cstarAlgebra (h_closed := φ.isClosed_haarReducedCStarAlgebra hR) _

/-- **Exact finite Fourier-slice inversion formula** in any coproduct representation `r` of
`Δ(a)`. -/
theorem IsHaarState.haarRepresentation_eq_sum_leftSlice_of_repr
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) {a : A} {ι : Type*}
    (r : Coalgebra.Repr ℂ a ι) :
    φ.haarRepresentation hφ.isRightInvariantIntegral a =
      ∑ i ∈ r.index, HilbertTensor.leftSlice
        (φ.hilbertClassMap (star (HopfAlgebra.antipode ℂ (r.left i))))
        (φ.hilbertClassMap (r.right i)) (φ.haarUnitary hφ.isRightInvariantIntegral) := by
  have hterm (i : ι) :
      HilbertTensor.leftSlice (φ.hilbertClassMap (star (HopfAlgebra.antipode ℂ (r.left i))))
        (φ.hilbertClassMap (r.right i)) (φ.haarUnitary hφ.isRightInvariantIntegral) =
      φ.haarRepresentation hφ.isRightInvariantIntegral (TensorProduct.lid ℂ A
        ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ (HopfAlgebra.antipode ℂ (r.left i)))).rTensor A
          (Coalgebra.comul (R := ℂ) (r.right i)))) := by
    rw [φ.leftSlice_hilbertClassMap_haarUnitary hφ.isRightInvariantIntegral, star_star]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum, φ.sum_antipode_coassoc_slice r]
  rw [show φ 1 • a = a by rw [hφ.map_one, one_smul]]

/-- **Exact finite Fourier-slice inversion formula** in the Sweedler representation `ℛ ℂ a`. -/
theorem IsHaarState.haarRepresentation_eq_sum_leftSlice_haarUnitary
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) (a : A) :
    φ.haarRepresentation hφ.isRightInvariantIntegral a =
      ∑ i ∈ (ℛ ℂ a).index, HilbertTensor.leftSlice
        (φ.hilbertClassMap (star (HopfAlgebra.antipode ℂ ((ℛ ℂ a).left i))))
        (φ.hilbertClassMap ((ℛ ℂ a).right i)) (φ.haarUnitary hφ.isRightInvariantIntegral) :=
  hφ.haarRepresentation_eq_sum_leftSlice_of_repr (ℛ ℂ a)

/-- Every operator `π_φ(a)` lies in `HilbertTensor.rightLegSpan` of `W_φ`. -/
theorem IsHaarState.haarRepresentation_mem_rightLegSpan
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) (a : A) :
    φ.haarRepresentation hφ.isRightInvariantIntegral a ∈
      HilbertTensor.rightLegSpan (φ.haarUnitary hφ.isRightInvariantIntegral) := by
  rw [hφ.haarRepresentation_eq_sum_leftSlice_haarUnitary a]
  exact Submodule.sum_mem _ fun i _ ↦ HilbertTensor.leftSlice_mem_rightLegSpan _ _ _

/-- Inclusion `π_φ(A) ≤ S_R(W_φ)` of the GNS coordinate algebra into the right-leg slice span. -/
theorem IsHaarState.range_haarRepresentation_le_rightLegSpan
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    (φ.haarRepresentation hφ.isRightInvariantIntegral).range.toSubalgebra.toSubmodule ≤
      HilbertTensor.rightLegSpan (φ.haarUnitary hφ.isRightInvariantIntegral) := by
  rintro _ ⟨a, rfl⟩; exact hφ.haarRepresentation_mem_rightLegSpan a

/-- Inclusion `π_φ(A) ≤ A_R(W_φ)` into the norm-closed right-leg slice algebra. -/
theorem IsHaarState.range_haarRepresentation_le_rightLegClosure
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    (φ.haarRepresentation hφ.isRightInvariantIntegral).range.toSubalgebra.toSubmodule ≤
      HilbertTensor.rightLegClosure (φ.haarUnitary hφ.isRightInvariantIntegral) :=
  hφ.range_haarRepresentation_le_rightLegSpan.trans
    (HilbertTensor.rightLegSpan_le_rightLegClosure _)

/-- **Reduced $C^*$-algebra identification (set closure form)**:
`closure (Set.range (φ.haarRepresentation hφ.isRightInvariantIntegral)) = A_R(W_φ)`. -/
theorem IsHaarState.closure_range_haarRepresentation_eq_rightLegClosure
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    closure (Set.range (φ.haarRepresentation hφ.isRightInvariantIntegral)) =
      (HilbertTensor.rightLegClosure (φ.haarUnitary hφ.isRightInvariantIntegral) :
        Set (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) :=
  closure_range_eq_rightLegClosure_of_dense φ.hilbertClassMap φ.denseRange_hilbertClassMap
    (φ.haarRepresentation hφ.isRightInvariantIntegral)
    (φ.haarUnitary hφ.isRightInvariantIntegral)
    (fun c d ↦ ⟨_, (φ.leftSlice_hilbertClassMap_haarUnitary _ c d).symm⟩)
    hφ.haarRepresentation_mem_rightLegSpan

/-- **Reduced $C^*$-algebra identification (`StarSubalgebra` bridge)**: `A_R(W_φ)` coincides with
the underlying submodule of `φ.haarReducedCStarAlgebra`. -/
theorem IsHaarState.rightLegClosure_eq_haarReducedCStarAlgebra
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    HilbertTensor.rightLegClosure (φ.haarUnitary hφ.isRightInvariantIntegral) =
      (φ.haarReducedCStarAlgebra hφ.isRightInvariantIntegral).toSubalgebra.toSubmodule :=
  SetLike.coe_injective <| by
    change (HilbertTensor.rightLegClosure (φ.haarUnitary hφ.isRightInvariantIntegral) :
      Set (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) =
      (φ.haarReducedCStarAlgebra hφ.isRightInvariantIntegral :
        Set (φ.HilbertGNS →L[ℂ] φ.HilbertGNS))
    rw [φ.coe_haarReducedCStarAlgebra, hφ.closure_range_haarRepresentation_eq_rightLegClosure]

/-- Whenever `A` contains a group-like element `x` normalized and orthogonal to `1` in `φ`,
`φ.haarUnitary hR ≠ 1`. -/
theorem haarUnitary_ne_one_of_comul_tmul (φ : StarPositiveFunctional A)
    (hR : φ.toLinearMap.IsRightInvariantIntegral) {x : A}
    (hcomul : Coalgebra.comul (R := ℂ) x = x ⊗ₜ[ℂ] x)
    (hxx : φ (star x * x) = 1) (hx1 : φ (star x * 1) = 0) : φ.haarUnitary hR ≠ 1 :=
  tmul_ne_one_of_comul_tmul φ.hilbertClassMap φ.hilbertTensorClassMap φ.hilbertTensorClassMap_tmul
    (φ.haarUnitary hR) (φ.haarUnitary_hilbertTensorClassMap hR) hcomul
    (by rw [φ.inner_hilbertClassMap, hxx]) (by rw [φ.inner_hilbertClassMap, hx1])
end HaarUnitary
end TauCeti.StarPositiveFunctional

/-! ### 5. Non-Abelian Compact Quantum Group Witnesses on `ℂ[Equiv.Perm (Fin 3)]` -/
namespace MonoidAlgebra
private lemma exists_groupLike_ortho_one (G : Type*) [Group G] [Nontrivial G] :
    ∃ x : MonoidAlgebra ℂ G, Coalgebra.comul (R := ℂ) x = x ⊗ₜ[ℂ] x ∧
      haarState G (star x * x) = 1 ∧ haarState G (star x * 1) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_ne (1 : G)
  refine ⟨single σ 1, ?_, ?_, ?_⟩
  · rw [comul_single, CommSemiring.comul_apply]; rfl
  · rw [star_single_group, star_one, single_mul_single, inv_mul_cancel, one_mul,
      haarState_apply, coeff_single]; simp
  · rw [mul_one, star_single_group, star_one, haarState_apply, coeff_single]; simp [hσ]

/-- On any nontrivial discrete group `G`, the Haar multiplicative unitary `W_φ` on `ℂ[G]` is a
genuine non-identity operator (`W_φ ≠ 1`). -/
theorem haarUnitary_ne_one (G : Type*) [Group G] [Nontrivial G] :
    (haarState G).haarUnitary (isHaarState_haarState G).isRightInvariantIntegral ≠ 1 :=
  let ⟨_, hc, h1, h0⟩ := exists_groupLike_ortho_one G
  (haarState G).haarUnitary_ne_one_of_comul_tmul _ hc h1 h0

/-- On `ℂ[Equiv.Perm (Fin 3)]`, the Haar multiplicative unitary is non-identity (`W_φ ≠ 1`). -/
theorem haarUnitary_permFin3_ne_one :
    (haarState (Equiv.Perm (Fin 3))).haarUnitary
        (isHaarState_haarState (Equiv.Perm (Fin 3))).isRightInvariantIntegral ≠ 1 :=
  haarUnitary_ne_one (Equiv.Perm (Fin 3))

/-- Positive non-abelian compact quantum group witness: the Haar unitary on
`ℂ[Equiv.Perm (Fin 3)]` is a non-identity multiplicative unitary. -/
theorem isMultiplicativeUnitary_haarUnitary_permFin3 :
    HilbertTensor.IsMultiplicativeUnitary
      ((haarState (Equiv.Perm (Fin 3))).haarUnitary
        (isHaarState_haarState (Equiv.Perm (Fin 3))).isRightInvariantIntegral) :=
  (isHaarState_haarState (Equiv.Perm (Fin 3))).isMultiplicativeUnitary_haarUnitary

end MonoidAlgebra

end
