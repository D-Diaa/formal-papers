module

public import PaperLib.Algebra.HopfAlgebra.DrinfeldDouble
public import PaperLib.Algebra.HopfAlgebra.GradedDualBiduality
public import PaperLib.Algebra.HopfAlgebra.SmashProduct
public import Mathlib.LinearAlgebra.Dual.Basis

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import all PaperLib.Algebra.HopfAlgebra.DrinfeldTwist

/-!
# Graded Drinfeld Doubles, Canonical Coevaluation, and Smash Realizations

Over a commutative ring $k$, given a locally finite projective $\mathbb{N}$-graded $k$-Hopf
algebra $(H, \mathscr{H})$ with bijective antipode $S_H$, we construct:
1. Bijectivity of the antipode on $H^g$ and the Hopf algebra $(H^g)^{\mathrm{cop}}$.
2. The skew pairing $\tau$ and graded Drinfeld double $D(H) = (H^g)^{\mathrm{cop}} \bowtie_\tau H$.
3. Basis-independent coevaluation tensors $c_n$ and truncated $R$-matrices $R_n$.
4. Left and right smash-product realizations of $D(H)$ when $H$ is cocommutative or commutative.

## Main declarations

- `Bialgebra.GradedDual.bijective_antipode`, `Bialgebra.GradedDual.coopHopfAlgebra`.
- `HopfAlgebra.gradedDualSkewPairing`, `HopfAlgebra.isSkewPairing_gradedDualSkewPairing`,
  `HopfAlgebra.GradedDrinfeldDouble`, `HopfAlgebra.gradedPieceCoev`, `HopfAlgebra.gradedCoev`,
  `HopfAlgebra.gradedDrinfeldPieceR`, `HopfAlgebra.gradedDrinfeldRMatrix`.
- `HopfAlgebra.GradedDrinfeldDouble.counitLeftProjAlgHom`,
  `HopfAlgebra.GradedDrinfeldDouble.leftAdjointAction`,
  `HopfAlgebra.GradedDrinfeldDouble.leftSmashEquiv`,
  `HopfAlgebra.GradedDrinfeldDouble.counitRightProjAlgHom`,
  `HopfAlgebra.GradedDrinfeldDouble.rightAdjointAction`,
  `HopfAlgebra.GradedDrinfeldDouble.rightSmashEquiv`.
-/

public section

open scoped Coalgebra DirectSum TensorProduct

universe u v

/-! ### 1. Bijective antipode on `GradedDual` and `Coop (GradedDual k ℋ)` Hopf structure -/

namespace Bialgebra.GradedDual
section CoopHopf
variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] [HopfAlgebra.IsGraded k ℋ]

private lemma inverseAntipode_mem (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    {n : ℕ} {y : H} (hy : y ∈ ℋ n) : TauCeti.HopfAlgebra.inverseAntipode hS y ∈ ℋ n := by
  classical
  let x := TauCeti.HopfAlgebra.inverseAntipode hS y
  have hSx : HopfAlgebra.antipode k x = y := TauCeti.HopfAlgebra.antipode_inverseAntipode hS y
  have hzero : ∀ m ≠ n, DirectSum.decompose ℋ x m = 0 := fun m hmn ↦ by
    have hm : Bialgebra.gradedProj ℋ m (HopfAlgebra.antipode k x) = 0 := by
      rw [hSx, Bialgebra.gradedProj_of_mem_ne ℋ hmn.symm hy]
    conv_lhs at hm => rw [← DirectSum.sum_support_decompose ℋ x, map_sum, map_sum]
    rw [Finset.sum_eq_single m (fun i _ him ↦ Bialgebra.gradedProj_of_mem_ne ℋ him
          (HopfAlgebra.IsGraded.antipode_mem (DirectSum.decompose ℋ x i).2))
      (fun h ↦ by simp [DFinsupp.notMem_support_iff.mp h]), Bialgebra.gradedProj_self ℋ
        (HopfAlgebra.IsGraded.antipode_mem (DirectSum.decompose ℋ x m).2)] at hm
    exact Subtype.ext (hS.injective (congrArg Subtype.val hm |>.trans (map_zero _).symm))
  change x ∈ ℋ n; rw [← DirectSum.sum_support_decompose ℋ x]
  exact sum_mem fun m _ ↦ by
    by_cases hmn : m = n
    · subst hmn; exact (DirectSum.decompose ℋ x m).2
    · simp [hzero m hmn]

private noncomputable def invPiece
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) (n : ℕ) : ℋ n →ₗ[k] ℋ n where
  toFun y := ⟨TauCeti.HopfAlgebra.inverseAntipode hS y.1, inverseAntipode_mem hS y.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private noncomputable def invGradedAntipode
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    GradedDual k ℋ →ₗ[k] GradedDual k ℋ :=
  (DirectSum.toModule k ℕ (GradedDual k ℋ) fun n ↦
    lof k ℋ n ∘ₗ (invPiece (ℋ := ℋ) hS n).dualMap) ∘ₗ (toDirectSumLinearEquiv k ℋ).toLinearMap

private lemma pairing_invGradedAntipode
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (f : GradedDual k ℋ) (x : H) :
    pairing k ℋ (invGradedAntipode (ℋ := ℋ) hS f) x =
      pairing k ℋ f (TauCeti.HopfAlgebra.inverseAntipode hS x) := by
  classical
  induction f using induction_on with
  | hzero => simp
  | hlof n φ =>
    rw [← DirectSum.sum_support_decompose ℋ x, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := (DirectSum.decompose ℋ x m).2; have hSm := inverseAntipode_mem hS hm
    have hlof : invGradedAntipode (ℋ := ℋ) hS (lof k ℋ n φ) =
        lof k ℋ n ((invPiece (ℋ := ℋ) hS n).dualMap φ) := by
      rw [invGradedAntipode, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        toDirectSumLinearEquiv_apply, toDirectSum_lof, DirectSum.toModule_lof]; rfl
    rw [hlof]; by_cases hmn : m = n
    · subst hmn; rw [pairing_lof_mem m _ hm, pairing_lof_mem m _ hSm]; rfl
    · rw [pairing_lof_mem_ne hmn _ hm, pairing_lof_mem_ne hmn _ hSm]
  | hadd _ _ hf₁ hf₂ => simp only [map_add, LinearMap.add_apply, hf₁, hf₂]

variable [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]

/-- Bijectivity of the antipode on `Bialgebra.GradedDual k ℋ` when $S_H$ is bijective. -/
theorem bijective_antipode (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    Function.Bijective (HopfAlgebra.antipode k : GradedDual k ℋ →ₗ[k] GradedDual k ℋ) :=
  Function.bijective_iff_has_inverse.mpr ⟨invGradedAntipode (ℋ := ℋ) hS,
    fun _ ↦ ext_pairing fun _ ↦ by
      rw [pairing_invGradedAntipode, pairing_antipode,
        TauCeti.HopfAlgebra.antipode_inverseAntipode],
    fun _ ↦ ext_pairing fun _ ↦ by
      rw [pairing_antipode, pairing_invGradedAntipode,
        TauCeti.HopfAlgebra.inverseAntipode_antipode]⟩

/-- Pairing the inverse antipode on `Bialgebra.GradedDual k ℋ` evaluates via `inverseAntipode`. -/
@[simp, grind =] theorem pairing_inverseAntipode
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (f : GradedDual k ℋ) (x : H) :
    pairing k ℋ (TauCeti.HopfAlgebra.inverseAntipode (bijective_antipode (ℋ := ℋ) hS) f) x =
      pairing k ℋ f (TauCeti.HopfAlgebra.inverseAntipode hS x) := by
  conv_rhs => rw [← TauCeti.HopfAlgebra.antipode_inverseAntipode (bijective_antipode hS) f]
  rw [pairing_antipode, TauCeti.HopfAlgebra.antipode_inverseAntipode]

/-- Canonical $k$-Hopf algebra structure on `Coalgebra.Coop (Bialgebra.GradedDual k ℋ)`. -/
@[expose, instance_reducible] noncomputable def coopHopfAlgebra
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    HopfAlgebra k (Coalgebra.Coop (GradedDual k ℋ)) :=
  HopfAlgebra.hopfAlgebraCoop (bijective_antipode (ℋ := ℋ) hS)

/-- Evaluation of the antipode of `coopHopfAlgebra hS` under `pairing`. -/
@[simp] theorem pairing_uncop_antipode_coop
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (a : Coalgebra.Coop (GradedDual k ℋ)) (x : H) :
    pairing k ℋ (@HopfAlgebra.antipode k (Coalgebra.Coop (GradedDual k ℋ)) _ _
        (coopHopfAlgebra (ℋ := ℋ) hS).toHopfAlgebraStruct a).uncop x =
      pairing k ℋ a.uncop (TauCeti.HopfAlgebra.inverseAntipode hS x) := by
  cases a with | cop f => exact pairing_inverseAntipode hS f x

end CoopHopf
end Bialgebra.GradedDual

/-! ### 2. Skew pairing and the graded Drinfeld double -/

namespace HopfAlgebra
section GradedSkewPairing
open Bialgebra (GradedDual)
open Bialgebra.GradedDual

section SkewDef
variable (k : Type u) {H : Type v} [CommSemiring k] [Semiring H] [Algebra k H]
variable (ℋ : ℕ → Submodule k H) [GradedAlgebra ℋ]
/-- Canonical skew bialgebra pairing $\tau \colon H \to_k (H^g)^{\mathrm{cop}} \to_k k$. -/
@[expose] def gradedDualSkewPairing : H →ₗ[k] Coalgebra.Coop (GradedDual k ℋ) →ₗ[k] k :=
  ((pairing k ℋ).flip).compl₂ (Coalgebra.Coop.coopLinearEquiv k).symm.toLinearMap

/-- Unfolding equation for `HopfAlgebra.gradedDualSkewPairing`. -/
theorem gradedDualSkewPairing_def : gradedDualSkewPairing k ℋ =
    ((pairing k ℋ).flip).compl₂ (Coalgebra.Coop.coopLinearEquiv k).symm.toLinearMap := rfl

/-- Evaluating `gradedDualSkewPairing` at `(h, a)` yields `pairing k ℋ a.uncop h`. -/
@[simp, grind =] theorem gradedDualSkewPairing_apply (h : H) (a : Coalgebra.Coop (GradedDual k ℋ)) :
    gradedDualSkewPairing k ℋ h a = pairing k ℋ a.uncop h := rfl
end SkewDef

variable (k : Type u) {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H]
variable (ℋ : ℕ → Submodule k H) [GradedAlgebra ℋ] [Bialgebra.IsGraded k ℋ]
variable [Bialgebra.IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]

/-- `HopfAlgebra.gradedDualSkewPairing k ℋ` is a skew bialgebra pairing. -/
theorem isSkewPairing_gradedDualSkewPairing : Bialgebra.IsSkewPairing (gradedDualSkewPairing k ℋ)
    where
  pair_mul_right h a₁ a₂ := by
    cases a₁ with | cop f₁ => cases a₂ with | cop f₂ =>
    rw [gradedDualSkewPairing_apply, Coalgebra.Coop.uncop_mul, Coalgebra.Coop.uncop_cop,
      Coalgebra.Coop.uncop_cop, pairing_mul_eq_sum f₁ f₂ (ℛ k h), ← (ℛ k h).eq, map_sum,
      LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  pair_mul_left h₁ h₂ a := by
    cases a with | cop f =>
    let copL := (Coalgebra.Coop.coopLinearEquiv k (C := GradedDual k ℋ)).toLinearMap
    let L := Bialgebra.tensorPairing (gradedDualSkewPairing k ℋ) (gradedDualSkewPairing k ℋ)
      (h₁ ⊗ₜ[k] h₂) ∘ₗ _root_.TensorProduct.map copL copL
    have hLR : L = (Bialgebra.tensorPairing (pairing k ℋ) (pairing k ℋ)).flip (h₁ ⊗ₜ[k] h₂) :=
      _root_.TensorProduct.ext' fun _ _ ↦ by simp [L, copL]
    have hswap : ∀ t : GradedDual k ℋ ⊗[k] GradedDual k ℋ, _root_.TensorProduct.comm k _ _
        (_root_.TensorProduct.map copL copL (_root_.TensorProduct.comm k _ _ t)) =
        _root_.TensorProduct.map copL copL t := fun t ↦
      _root_.TensorProduct.inductionOn t (fun _ _ ↦ rfl)
        fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
    have hcop : Coalgebra.comulOp (k := k) (Coalgebra.Coop.cop f) =
        _root_.TensorProduct.map copL copL (Coalgebra.comul (R := k) f) := by
      rw [Coalgebra.comulOp_apply, Coalgebra.Coop.comul_cop]; exact hswap _
    rw [gradedDualSkewPairing_apply, Coalgebra.Coop.uncop_cop, hcop]
    exact ((LinearMap.congr_fun hLR (Coalgebra.comul (R := k) f)).trans
      (tensorPairing_comul_tmul f h₁ h₂)).symm
  pair_one_left a := by cases a with | cop f => simp
  pair_one_right h := by simp
end GradedSkewPairing

section DoubleDef
/-- The **graded Drinfeld double** $D(H) = (H^g)^{\mathrm{cop}} \bowtie_\tau H$. -/
abbrev GradedDrinfeldDouble (k : Type u) {H : Type v} [CommRing k] [Ring H]
    [HopfAlgebra k H] (ℋ : ℕ → Submodule k H) [GradedAlgebra ℋ] [HopfAlgebra.IsGraded k ℋ]
    [Bialgebra.IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) : Type (max u v) :=
  @SkewDrinfeldDouble k (Coalgebra.Coop (Bialgebra.GradedDual k ℋ)) H _ _
    (Bialgebra.GradedDual.coopHopfAlgebra (ℋ := ℋ) hS) _ _
    (gradedDualSkewPairing k ℋ) (isSkewPairing_gradedDualSkewPairing k ℋ)

namespace GradedDrinfeldDouble
open Coalgebra (Coop)
open Bialgebra (GradedDual)
variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
  {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] [HopfAlgebra.IsGraded k ℋ]
  [Bialgebra.IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]
  {hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)}
section ExplicitDefs
variable (k ℋ hS)
/-- Canonical $k$-linear equivalence `D(H) ≃ₗ[k] Coop (GradedDual k ℋ) ⊗[k] H`. -/
noncomputable def toTensorLinearEquiv :
    GradedDrinfeldDouble k ℋ hS ≃ₗ[k] Coop (GradedDual k ℋ) ⊗[k] H :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.toTensorLinearEquiv _ _ _ _ _

/-- Pure double element $a \bowtie h \in D(H)$ corresponding to $a \otimes_k h$. -/
noncomputable def double (a : Coop (GradedDual k ℋ)) (h : H) : GradedDrinfeldDouble k ℋ hS :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double _ _ _ a h

/-- Canonical left bialgebra inclusion $(H^g)^{\mathrm{cop}} \to_{\mathrm{bialg}} D(H)$. -/
noncomputable def includeLeftBialgHom : Coop (GradedDual k ℋ) →ₐc[k] GradedDrinfeldDouble k ℋ hS :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  SkewDrinfeldDouble.includeLeftBialgHom k _ (isSkewPairing_gradedDualSkewPairing k ℋ)

/-- Canonical right bialgebra inclusion $H \to_{\mathrm{bialg}} D(H)$. -/
noncomputable def includeRightBialgHom : H →ₐc[k] GradedDrinfeldDouble k ℋ hS :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  SkewDrinfeldDouble.includeRightBialgHom k _ (isSkewPairing_gradedDualSkewPairing k ℋ)
end ExplicitDefs
/-- Forward evaluation of `toTensorLinearEquiv` on `double`. -/
@[simp, grind =] theorem toTensorLinearEquiv_double (a : Coop (GradedDual k ℋ)) (h : H) :
    toTensorLinearEquiv k ℋ hS (double k ℋ hS a h) = a ⊗ₜ[k] h := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; simp [toTensorLinearEquiv, double]

/-- Inverse evaluation of `toTensorLinearEquiv` on `a ⊗ₜ h`. -/
@[simp, grind =] theorem toTensorLinearEquiv_symm_tmul (a : Coop (GradedDual k ℋ)) (h : H) :
    (toTensorLinearEquiv k ℋ hS).symm (a ⊗ₜ[k] h) = double k ℋ hS a h := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  simp [toTensorLinearEquiv, double, SkewDrinfeldDouble.double_def]

/-- Pure-tensor and additive induction principle on `GradedDrinfeldDouble`. -/
@[elab_as_elim] theorem inductionOn {motive : GradedDrinfeldDouble k ℋ hS → Prop}
    (z : GradedDrinfeldDouble k ℋ hS)
    (hdouble : ∀ (a : Coop (GradedDual k ℋ)) (h : H), motive (double k ℋ hS a h))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.inductionOn z hdouble hadd

/-- Two $k$-linear maps out of `GradedDrinfeldDouble` agree iff they agree on pure doubles. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {F G : GradedDrinfeldDouble k ℋ hS →ₗ[k] M}
    (h : ∀ (a : Coop (GradedDual k ℋ)) (g : H), F (double k ℋ hS a g) = G (double k ℋ hS a g)) :
    F = G := LinearMap.ext fun z ↦ inductionOn z h fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]

/-- Additivity of `double` in its right argument. -/
@[simp, grind =] theorem double_add (a : Coop (GradedDual k ℋ)) (h₁ h₂ : H) :
    double k ℋ hS a (h₁ + h₂) = double k ℋ hS a h₁ + double k ℋ hS a h₂ :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double_add a h₁ h₂

/-- Additivity of `double` in its left argument. -/
@[simp, grind =] theorem add_double (a₁ a₂ : Coop (GradedDual k ℋ)) (h : H) :
    double k ℋ hS (a₁ + a₂) h = double k ℋ hS a₁ h + double k ℋ hS a₂ h :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.add_double a₁ a₂ h

/-- `double` vanishes when its left argument is `0`. -/
@[simp, grind =] theorem zero_double (h : H) : double k ℋ hS 0 h = 0 :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.zero_double h

/-- `double` vanishes when its right argument is `0`. -/
@[simp, grind =] theorem double_zero (a : Coop (GradedDual k ℋ)) : double k ℋ hS a 0 = 0 :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double_zero a

/-- Scalar multiplication pulls into the left argument of `double`. -/
@[simp, grind =] theorem smul_double (c : k) (a : Coop (GradedDual k ℋ)) (h : H) :
    c • double k ℋ hS a h = double k ℋ hS (c • a) h :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.smul_double c a h

/-- Scalar multiplication transfers from the right argument to the left argument of `double`. -/
@[simp, grind =] theorem double_smul (a : Coop (GradedDual k ℋ)) (c : k) (h : H) :
    double k ℋ hS a (c • h) = double k ℋ hS (c • a) h :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double_smul a c h

/-- Finite sums distribute in the left argument of `double`. -/
theorem sum_double {ι : Type*} (s : Finset ι) (f : ι → Coop (GradedDual k ℋ)) (h : H) :
    double k ℋ hS (∑ i ∈ s, f i) h = ∑ i ∈ s, double k ℋ hS (f i) h :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.sum_double s f h

/-- Finite sums distribute in the right argument of `double`. -/
theorem double_sum {ι : Type*} (a : Coop (GradedDual k ℋ)) (s : Finset ι) (f : ι → H) :
    double k ℋ hS a (∑ i ∈ s, f i) = ∑ i ∈ s, double k ℋ hS a (f i) :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double_sum a s f

/-- The multiplicative identity of `GradedDrinfeldDouble` is `double k ℋ hS 1 1`. -/
theorem one_def : (1 : GradedDrinfeldDouble k ℋ hS) = double k ℋ hS 1 1 :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.one_def

/-- Multiplication of two pure double tensors `double k ℋ hS a h * double k ℋ hS b g`. -/
@[simp, grind =] theorem double_mul_double (a b : Coop (GradedDual k ℋ)) (h g : H) :
    double k ℋ hS a h * double k ℋ hS b g = (toTensorLinearEquiv k ℋ hS).symm
      (_root_.TensorProduct.map (LinearMap.mul k (Coop (GradedDual k ℋ)) a)
        ((LinearMap.mul k H).flip g) (let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
          drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h b)) := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  simp [toTensorLinearEquiv, double]

/-- Left multiplication by `double k ℋ hS a 1`. -/
@[grind =] theorem double_mul_left_one (a b : Coop (GradedDual k ℋ)) (g : H) :
    double k ℋ hS a 1 * double k ℋ hS b g = double k ℋ hS (a * b) g :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double_mul_left_one a b g

/-- Right multiplication by `double k ℋ hS 1 g`. -/
@[grind =] theorem double_mul_right_one (a : Coop (GradedDual k ℋ)) (h g : H) :
    double k ℋ hS a h * double k ℋ hS 1 g = double k ℋ hS a (h * g) :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.double_mul_right_one a h g

/-- Factorization of a pure double element: `a ⋈ h = (a ⋈ 1)(1 ⋈ h)`. -/
theorem double_eq_left_mul_right (a : Coop (GradedDual k ℋ)) (h : H) :
    double k ℋ hS a h = double k ℋ hS a 1 * double k ℋ hS 1 h := by
  rw [double_mul_left_one, mul_one]

/-- Evaluation of `Coalgebra.counit` on `double k ℋ hS a h`. -/
@[simp, grind =] theorem counit_double (a : Coop (GradedDual k ℋ)) (h : H) :
    Coalgebra.counit (R := k) (double k ℋ hS a h) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) h :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.counit_double a h

/-- Evaluation of `includeLeftBialgHom` at `a`. -/
@[simp, grind =] theorem includeLeftBialgHom_apply (a : Coop (GradedDual k ℋ)) :
    includeLeftBialgHom k ℋ hS a = double k ℋ hS a 1 := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; simp [includeLeftBialgHom, double]

/-- Evaluation of `includeRightBialgHom` at `h`. -/
@[simp, grind =] theorem includeRightBialgHom_apply (h : H) :
    includeRightBialgHom k ℋ hS h = double k ℋ hS 1 h := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; simp [includeRightBialgHom, double]

/-- Injectivity of `includeLeftBialgHom`. -/
theorem injective_includeLeft : Function.Injective (includeLeftBialgHom k ℋ hS) :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.injective_includeLeft

/-- Injectivity of `includeRightBialgHom`. -/
theorem injective_includeRight : Function.Injective (includeRightBialgHom k ℋ hS) :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.injective_includeRight

/-- Antipode of `double k ℋ hS a h`. -/
@[simp, grind =] theorem antipode_double (a : Coop (GradedDual k ℋ)) (h : H) :
    HopfAlgebra.antipode k (double k ℋ hS a h) = double k ℋ hS 1 (HopfAlgebra.antipode k h) *
      double k ℋ hS (@HopfAlgebra.antipode k _ _ _
        (GradedDual.coopHopfAlgebra (ℋ := ℋ) hS).toHopfAlgebraStruct a) 1 :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS; SkewDrinfeldDouble.antipode_double a h
end GradedDrinfeldDouble
end DoubleDef

/-! ### 3. Basis-independent canonical coevaluation and local R-matrices -/

section Coevaluation
open Bialgebra (GradedDual)
open Bialgebra.GradedDual
section LinearCoev
variable (k : Type u) {H : Type v} [CommSemiring k] [Semiring H] [Algebra k H]
variable (ℋ : ℕ → Submodule k H)
variable [Bialgebra.IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]

/-- Basis-independent degree-$n$ canonical coevaluation element $c_n \in H \otimes_k H^g$. -/
@[expose] noncomputable def gradedPieceCoev (n : ℕ) : H ⊗[k] GradedDual k ℋ :=
  have _ : Module.Finite k (ℋ n) := Bialgebra.IsLocallyFiniteGraded.finite_piece n
  _root_.TensorProduct.map (ℋ n).subtype (lof k ℋ n)
    ((_root_.TensorProduct.comm k (Module.Dual k (ℋ n)) (ℋ n))
      ((_root_.dualTensorHomEquiv k (ℋ n) (ℋ n)).symm LinearMap.id))

/-- Unfolding equation for `HopfAlgebra.gradedPieceCoev`. -/
theorem gradedPieceCoev_def (n : ℕ) :
    gradedPieceCoev k ℋ n =
      have _ : Module.Finite k (ℋ n) := Bialgebra.IsLocallyFiniteGraded.finite_piece n
      _root_.TensorProduct.map (ℋ n).subtype (lof k ℋ n)
        ((_root_.TensorProduct.comm k (Module.Dual k (ℋ n)) (ℋ n))
          ((_root_.dualTensorHomEquiv k (ℋ n) (ℋ n)).symm LinearMap.id)) := rfl

/-- Truncated canonical coevaluation tensor $\sum_{m=0}^n c_m \in H \otimes_k H^g$. -/
@[expose] noncomputable def gradedCoev (n : ℕ) : H ⊗[k] GradedDual k ℋ :=
  ∑ m ∈ Finset.range (n + 1), gradedPieceCoev k ℋ m

/-- Unfolding equation for `HopfAlgebra.gradedCoev`. -/
theorem gradedCoev_def (n : ℕ) :
    gradedCoev k ℋ n = ∑ m ∈ Finset.range (n + 1), gradedPieceCoev k ℋ m := rfl

section CoevContract
variable [GradedAlgebra ℋ]
/-- Contracting the right leg of `gradedPieceCoev k ℋ n` against `x : H`. -/
@[simp] theorem rTensor_pairing_gradedPieceCoev (n : ℕ) (x : H) :
    (_root_.TensorProduct.rid k H) (((pairing k ℋ).flip x).lTensor H (gradedPieceCoev k ℋ n)) =
      (Bialgebra.gradedProj ℋ n x : H) := by
  have _ : Module.Finite k (ℋ n) := Bialgebra.IsLocallyFiniteGraded.finite_piece n
  let Φ : Module.Dual k (ℋ n) ⊗[k] ℋ n →ₗ[k] H :=
    (_root_.TensorProduct.rid k H).toLinearMap ∘ₗ ((pairing k ℋ).flip x).lTensor H ∘ₗ
      _root_.TensorProduct.map (ℋ n).subtype (lof k ℋ n) ∘ₗ
      (_root_.TensorProduct.comm k (Module.Dual k (ℋ n)) (ℋ n)).toLinearMap
  let Ψ : Module.Dual k (ℋ n) ⊗[k] ℋ n →ₗ[k] H := (ℋ n).subtype ∘ₗ
    LinearMap.applyₗ (Bialgebra.gradedProj ℋ n x) ∘ₗ _root_.dualTensorHom k (ℋ n) (ℋ n)
  have hEq : Φ = Ψ := _root_.TensorProduct.ext' fun φ v ↦ by simp [Φ, Ψ, Bialgebra.gradedProj_apply]
  change Φ ((_root_.dualTensorHomEquiv k (ℋ n) (ℋ n)).symm LinearMap.id) = _
  rw [hEq]; simp [Ψ]

/-- Contracting the left leg of `gradedPieceCoev k ℋ n` against `f`. -/
@[simp] theorem lTensor_pairing_gradedPieceCoev (n : ℕ) (f : GradedDual k ℋ) :
    (_root_.TensorProduct.lid k (GradedDual k ℋ))
        ((pairing k ℋ f).rTensor (GradedDual k ℋ) (gradedPieceCoev k ℋ n)) =
      lof k ℋ n (proj k ℋ n f) := by
  have _ : Module.Finite k (ℋ n) := Bialgebra.IsLocallyFiniteGraded.finite_piece n
  let Φ : Module.Dual k (ℋ n) ⊗[k] ℋ n →ₗ[k] GradedDual k ℋ :=
    (_root_.TensorProduct.lid k (GradedDual k ℋ)).toLinearMap ∘ₗ
      (pairing k ℋ f).rTensor (GradedDual k ℋ) ∘ₗ _root_.TensorProduct.map (ℋ n).subtype
      (lof k ℋ n) ∘ₗ (_root_.TensorProduct.comm k (Module.Dual k (ℋ n)) (ℋ n)).toLinearMap
  let Ψ : Module.Dual k (ℋ n) ⊗[k] ℋ n →ₗ[k] GradedDual k ℋ := lof k ℋ n ∘ₗ
    LinearMap.llcomp k (ℋ n) (ℋ n) k (proj k ℋ n f) ∘ₗ _root_.dualTensorHom k (ℋ n) (ℋ n)
  have hEq : Φ = Ψ := _root_.TensorProduct.ext' fun φ v ↦
    ext_pairing fun y ↦ by simp [Φ, Ψ, pairing_mem f v.2, mul_comm]
  change Φ ((_root_.dualTensorHomEquiv k (ℋ n) (ℋ n)).symm LinearMap.id) = _
  rw [hEq]; simp only [Ψ, LinearMap.comp_apply, _root_.dualTensorHom_dualTensorHomEquiv_symm]; rfl
end CoevContract

/-- Expansion of `gradedPieceCoev k ℋ n` in terms of any finite basis `b` and `b.coord`. -/
theorem gradedPieceCoev_eq_sum_coord {ι : Type*} [Fintype ι]
    (n : ℕ) (b : Module.Basis ι k (ℋ n)) :
    gradedPieceCoev k ℋ n = ∑ i : ι, (b i : H) ⊗ₜ[k] lof k ℋ n (b.coord i) := by
  classical
  have _ : Module.Finite k (ℋ n) := Bialgebra.IsLocallyFiniteGraded.finite_piece n
  have hbasis : (_root_.dualTensorHomEquiv k (ℋ n) (ℋ n)).symm LinearMap.id =
      ∑ i : ι, b.dualBasis i ⊗ₜ[k] b i := by
    rw [← _root_.dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv b]
    apply (_root_.dualTensorHomEquivOfBasis b).injective; rw [LinearEquiv.apply_symm_apply]; ext v
    simp only [_root_.dualTensorHomEquivOfBasis_apply, map_sum, LinearMap.sum_apply,
      _root_.dualTensorHom_apply, Module.Basis.coe_dualBasis, LinearMap.id_apply,
      Module.Basis.coord_apply]
    simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr v).symm
  change _root_.TensorProduct.map (ℋ n).subtype (lof k ℋ n) ((_root_.TensorProduct.comm k
    (Module.Dual k (ℋ n)) (ℋ n)) ((_root_.dualTensorHomEquiv k (ℋ n) (ℋ n)).symm LinearMap.id)) = _
  rw [hbasis, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : b.dualBasis i = b.coord i := LinearMap.ext fun v ↦ by simp
  simp [hc]

/-- Expansion of `gradedPieceCoev k ℋ n` in terms of any finite basis `b` and `b.dualBasis`. -/
theorem gradedPieceCoev_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (b : Module.Basis ι k (ℋ n)) :
    gradedPieceCoev k ℋ n = ∑ i : ι, (b i : H) ⊗ₜ[k] lof k ℋ n (b.dualBasis i) := by
  rw [gradedPieceCoev_eq_sum_coord k ℋ n b]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show b.dualBasis i = b.coord i from LinearMap.ext fun v ↦ by simp]
end LinearCoev

section LocalRCoeff
variable (k : Type u) {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
variable (ℋ : ℕ → Submodule k H) [GradedAlgebra ℋ] [HopfAlgebra.IsGraded k ℋ]
variable [Bialgebra.IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]
variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

private noncomputable def toDoublePair :
    H ⊗[k] GradedDual k ℋ →ₗ[k] GradedDrinfeldDouble k ℋ hS ⊗[k] GradedDrinfeldDouble k ℋ hS :=
  _root_.TensorProduct.map (GradedDrinfeldDouble.includeRightBialgHom k ℋ hS).toAlgHom.toLinearMap
    ((GradedDrinfeldDouble.includeLeftBialgHom k ℋ hS).toAlgHom.toLinearMap ∘ₗ
      (Coalgebra.Coop.coopLinearEquiv k).toLinearMap)

/-- Degree-$n$ homogeneous component $R^{(n)} \in D(H) \otimes_k D(H)$ of the local $R$-matrix. -/
noncomputable def gradedDrinfeldPieceR (n : ℕ) :
    GradedDrinfeldDouble k ℋ hS ⊗[k] GradedDrinfeldDouble k ℋ hS :=
  toDoublePair k ℋ hS (gradedPieceCoev k ℋ n)

/-- Unfolding equation for `HopfAlgebra.gradedDrinfeldPieceR`. -/
theorem gradedDrinfeldPieceR_def (n : ℕ) :
    gradedDrinfeldPieceR k ℋ hS n =
      _root_.TensorProduct.map
        (GradedDrinfeldDouble.includeRightBialgHom k ℋ hS).toAlgHom.toLinearMap
        ((GradedDrinfeldDouble.includeLeftBialgHom k ℋ hS).toAlgHom.toLinearMap ∘ₗ
          (Coalgebra.Coop.coopLinearEquiv k).toLinearMap) (gradedPieceCoev k ℋ n) := by
  rw [gradedDrinfeldPieceR, toDoublePair]

/-- Truncated local $R$-matrix $R_n = \sum_{m=0}^n R^{(m)} \in D(H) \otimes_k D(H)$. -/
noncomputable def gradedDrinfeldRMatrix (n : ℕ) :
    GradedDrinfeldDouble k ℋ hS ⊗[k] GradedDrinfeldDouble k ℋ hS :=
  toDoublePair k ℋ hS (gradedCoev k ℋ n)

/-- Unfolding equation for `HopfAlgebra.gradedDrinfeldRMatrix`. -/
theorem gradedDrinfeldRMatrix_def (n : ℕ) :
    gradedDrinfeldRMatrix k ℋ hS n =
      _root_.TensorProduct.map
        (GradedDrinfeldDouble.includeRightBialgHom k ℋ hS).toAlgHom.toLinearMap
        ((GradedDrinfeldDouble.includeLeftBialgHom k ℋ hS).toAlgHom.toLinearMap ∘ₗ
          (Coalgebra.Coop.coopLinearEquiv k).toLinearMap) (gradedCoev k ℋ n) := by
  rw [gradedDrinfeldRMatrix, toDoublePair]

/-- Expansion of `gradedDrinfeldRMatrix` as the partial sum of `gradedDrinfeldPieceR`. -/
theorem gradedDrinfeldRMatrix_eq_sum (n : ℕ) : gradedDrinfeldRMatrix k ℋ hS n =
    ∑ m ∈ Finset.range (n + 1), gradedDrinfeldPieceR k ℋ hS m := by
  simp only [gradedDrinfeldRMatrix, gradedDrinfeldPieceR, gradedCoev_def, map_sum]
end LocalRCoeff
end Coevaluation

/-! ### 4. Left and right smash-product realizations of `GradedDrinfeldDouble` -/

namespace GradedDrinfeldDouble
section SmashRealizations
open Coalgebra (Coop)
open Bialgebra (GradedDual)
variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
  {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] [HopfAlgebra.IsGraded k ℋ]
  [Bialgebra.IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]
  {hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)}

section Projections
variable (k ℋ hS)
/-- Left counit retraction $a \bowtie h \mapsto \varepsilon_H(h) \cdot a$ on
`GradedDrinfeldDouble`. -/
noncomputable def counitRightProj :
    GradedDrinfeldDouble k ℋ hS →ₗ[k] Coop (GradedDual k ℋ) :=
  (_root_.TensorProduct.rid k (Coop (GradedDual k ℋ))).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).lTensor (Coop (GradedDual k ℋ)) ∘ₗ
    (toTensorLinearEquiv k ℋ hS).toLinearMap

/-- Right counit retraction $a \bowtie h \mapsto \varepsilon_A(a) \cdot h$ on
`GradedDrinfeldDouble`. -/
noncomputable def counitLeftProj : GradedDrinfeldDouble k ℋ hS →ₗ[k] H :=
  (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := Coop (GradedDual k ℋ))).rTensor H ∘ₗ
    (toTensorLinearEquiv k ℋ hS).toLinearMap

/-- Left adjoint action $\alpha(h, a) = (\mathrm{id} \otimes \varepsilon_H)(\tau^{\bowtie}(h, a))$
of $H$ on $(H^g)^{\mathrm{cop}}$. -/
noncomputable def leftAdjointAction :
    H →ₗ[k] Coop (GradedDual k ℋ) →ₗ[k] Coop (GradedDual k ℋ) :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  (LinearMap.llcomp k (Coop (GradedDual k ℋ)) (Coop (GradedDual k ℋ) ⊗[k] H)
    (Coop (GradedDual k ℋ))
    ((_root_.TensorProduct.rid k (Coop (GradedDual k ℋ))).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := H)).lTensor (Coop (GradedDual k ℋ)))).comp
    (drinfeldTwistMap k (gradedDualSkewPairing k ℋ))

/-- Right adjoint action $\beta(h, b) = (\varepsilon_A \otimes \mathrm{id})(\tau^{\bowtie}(h, b))$
of $(H^g)^{\mathrm{cop}}$ on $H$. -/
noncomputable def rightAdjointAction :
    H →ₗ[k] Coop (GradedDual k ℋ) →ₗ[k] H :=
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  (LinearMap.llcomp k (Coop (GradedDual k ℋ)) (Coop (GradedDual k ℋ) ⊗[k] H) H
    ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := Coop (GradedDual k ℋ))).rTensor H)).comp
    (drinfeldTwistMap k (gradedDualSkewPairing k ℋ))
end Projections

/-- Evaluation of `counitRightProj` on `double k ℋ hS a h`. -/
@[simp, grind =] theorem counitRightProj_double (a : Coop (GradedDual k ℋ)) (h : H) :
    counitRightProj k ℋ hS (double k ℋ hS a h) = Coalgebra.counit (R := k) h • a := by
  simp [counitRightProj]

/-- Evaluation of `counitLeftProj` on `double k ℋ hS a h`. -/
@[simp, grind =] theorem counitLeftProj_double (a : Coop (GradedDual k ℋ)) (h : H) :
    counitLeftProj k ℋ hS (double k ℋ hS a h) = Coalgebra.counit (R := k) a • h := by
  simp [counitLeftProj]

/-- `leftAdjointAction` by `1` is the identity. -/
@[simp] theorem leftAdjointAction_one_left (a : Coop (GradedDual k ℋ)) :
    leftAdjointAction k ℋ hS 1 a = a := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  change (_root_.TensorProduct.rid k _) ((Coalgebra.counit (R := k)).lTensor _
    (drinfeldTwistMap k (gradedDualSkewPairing k ℋ) 1 a)) = a
  rw [drinfeldTwistMap_one_left (isSkewPairing_gradedDualSkewPairing k ℋ)]; simp

/-- `leftAdjointAction` on `1` scales `1` by `Coalgebra.counit h`. -/
@[simp] theorem leftAdjointAction_one_right (h : H) :
    leftAdjointAction k ℋ hS h 1 = Coalgebra.counit (R := k) h • (1 : Coop (GradedDual k ℋ)) := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  change (_root_.TensorProduct.rid k _) ((Coalgebra.counit (R := k)).lTensor _
    (drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h 1)) = _
  rw [drinfeldTwistMap_one_right (isSkewPairing_gradedDualSkewPairing k ℋ)]; simp

/-- Counit of `leftAdjointAction k ℋ hS h a`. -/
@[simp] theorem counit_leftAdjointAction (h : H) (a : Coop (GradedDual k ℋ)) :
    Coalgebra.counit (R := k) (leftAdjointAction k ℋ hS h a) =
      Coalgebra.counit (R := k) h * Coalgebra.counit (R := k) a := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  have h1 (w : Coop (GradedDual k ℋ) ⊗[k] H) :
      Coalgebra.counit (R := k) ((_root_.TensorProduct.rid k (Coop (GradedDual k ℋ)))
        ((Coalgebra.counit (R := k)).lTensor _ w)) = Coalgebra.counit (R := k) w := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul x y => simp [map_smul, smul_eq_mul]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  change Coalgebra.counit (R := k) ((_root_.TensorProduct.rid k _)
    ((Coalgebra.counit (R := k)).lTensor _
      (drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h a))) = _
  rw [h1, counit_drinfeldTwistMap (isSkewPairing_gradedDualSkewPairing k ℋ)]

/-- `rightAdjointAction` at `1 : H` scales `1` by `Coalgebra.counit b`. -/
@[simp] theorem rightAdjointAction_one_left (b : Coop (GradedDual k ℋ)) :
    rightAdjointAction k ℋ hS 1 b = Coalgebra.counit (R := k) b • (1 : H) := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  change (_root_.TensorProduct.lid k H) ((Coalgebra.counit (R := k)).rTensor H
    (drinfeldTwistMap k (gradedDualSkewPairing k ℋ) 1 b)) = _
  rw [drinfeldTwistMap_one_left (isSkewPairing_gradedDualSkewPairing k ℋ)]; simp

/-- `rightAdjointAction` at `1 : Coop (GradedDual k ℋ)` is the identity on `H`. -/
@[simp] theorem rightAdjointAction_one_right (h : H) :
    rightAdjointAction k ℋ hS h 1 = h := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  change (_root_.TensorProduct.lid k H) ((Coalgebra.counit (R := k)).rTensor H
    (drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h 1)) = _
  rw [drinfeldTwistMap_one_right (isSkewPairing_gradedDualSkewPairing k ℋ)]; simp

/-- Counit of `rightAdjointAction k ℋ hS h b`. -/
@[simp] theorem counit_rightAdjointAction (h : H) (b : Coop (GradedDual k ℋ)) :
    Coalgebra.counit (R := k) (rightAdjointAction k ℋ hS h b) =
      Coalgebra.counit (R := k) h * Coalgebra.counit (R := k) b := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  have h1 (w : Coop (GradedDual k ℋ) ⊗[k] H) :
      Coalgebra.counit (R := k) ((_root_.TensorProduct.lid k H)
        ((Coalgebra.counit (R := k)).rTensor H w)) = Coalgebra.counit (R := k) w := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul x y => simp [map_smul, smul_eq_mul, mul_comm]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  change Coalgebra.counit (R := k) ((_root_.TensorProduct.lid k H)
    ((Coalgebra.counit (R := k)).rTensor H
      (drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h b))) = _
  rw [h1, counit_drinfeldTwistMap (isSkewPairing_gradedDualSkewPairing k ℋ)]

private lemma sum_right_counit_smul {C ι : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    {x : C} (r : Coalgebra.Repr k x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i = x := by
  simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
    congrArg (_root_.TensorProduct.rid k C) (Coalgebra.sum_tmul_counit_eq (R := k) r)

section LeftSmash
private noncomputable def swap₂₃ (C : Type*) [AddCommMonoid C] [Module k C] :
    (C ⊗[k] C) ⊗[k] C →ₗ[k] (C ⊗[k] C) ⊗[k] C :=
  (_root_.TensorProduct.assoc k C C C).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.comm k C C).toLinearMap.lTensor C ∘ₗ
    (_root_.TensorProduct.assoc k C C C).toLinearMap

private lemma swap₂₃_comulTwo {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    [Coalgebra.IsCocomm k C] (c : C) :
    swap₂₃ C (Coalgebra.comulTwo k C c) = Coalgebra.comulTwo k C c := by
  have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := C)) c
  have hc : ((_root_.TensorProduct.comm k C C).toLinearMap.lTensor C) ∘ₗ
      (Coalgebra.comul (R := k)).lTensor C = (Coalgebra.comul (R := k)).lTensor C := by
    rw [← LinearMap.lTensor_comp, Coalgebra.IsCocomm.comm_comp_comul]
  dsimp only [LinearMap.comp_apply] at hco
  simp only [Coalgebra.comulTwo_apply, swap₂₃, LinearMap.comp_apply]
  rw [hco, ← LinearMap.comp_apply (LinearMap.lTensor C _), hc, ← hco,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

private lemma tensor3_ext {C₁ C₂ C₃ M : Type*} [AddCommMonoid C₁] [Module k C₁]
    [AddCommMonoid C₂] [Module k C₂] [AddCommMonoid C₃] [Module k C₃]
    [AddCommMonoid M] [Module k M] {F G : (C₁ ⊗[k] C₂) ⊗[k] C₃ →ₗ[k] M}
    (h : ∀ c₁ c₂ c₃, F ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) = G ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃)) : F = G :=
  _root_.TensorProduct.ext' fun u₁₂ c₃ ↦ _root_.TensorProduct.inductionOn u₁₂ (fun c₁ c₂ ↦
    h c₁ c₂ c₃) fun _ _ h₁ h₂ ↦ by simp only [_root_.TensorProduct.add_tmul, map_add, h₁, h₂]

private lemma tensor3_1_ext {C₁ C₂ C₃ C₄ M : Type*} [AddCommMonoid C₁] [Module k C₁]
    [AddCommMonoid C₂] [Module k C₂] [AddCommMonoid C₃] [Module k C₃] [AddCommMonoid C₄]
    [Module k C₄] [AddCommMonoid M] [Module k M]
    {F G : ((C₁ ⊗[k] C₂) ⊗[k] C₃) ⊗[k] C₄ →ₗ[k] M}
    (h : ∀ c₁ c₂ c₃ c₄,
      F (((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) ⊗ₜ[k] c₄) = G (((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) ⊗ₜ[k] c₄)) : F = G :=
  _root_.TensorProduct.ext' fun u c₄ ↦
    _root_.TensorProduct.inductionOn u (fun u₁₂ c₃ ↦
      _root_.TensorProduct.inductionOn u₁₂ (fun c₁ c₂ ↦ h c₁ c₂ c₃ c₄)
        fun _ _ h₁ h₂ ↦ by simp only [_root_.TensorProduct.add_tmul, map_add, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [_root_.TensorProduct.add_tmul, map_add, h₁, h₂]

private lemma tensor1_3_ext {C₁ C₂ C₃ C₄ M : Type*} [AddCommMonoid C₁] [Module k C₁]
    [AddCommMonoid C₂] [Module k C₂] [AddCommMonoid C₃] [Module k C₃] [AddCommMonoid C₄]
    [Module k C₄] [AddCommMonoid M] [Module k M]
    {F G : C₁ ⊗[k] ((C₂ ⊗[k] C₃) ⊗[k] C₄) →ₗ[k] M}
    (h : ∀ c₁ c₂ c₃ c₄,
      F (c₁ ⊗ₜ[k] ((c₂ ⊗ₜ[k] c₃) ⊗ₜ[k] c₄)) = G (c₁ ⊗ₜ[k] ((c₂ ⊗ₜ[k] c₃) ⊗ₜ[k] c₄))) : F = G :=
  _root_.TensorProduct.ext' fun c₁ v ↦
    _root_.TensorProduct.inductionOn v (fun v₁₂ c₄ ↦
      _root_.TensorProduct.inductionOn v₁₂ (fun c₂ c₃ ↦ h c₁ c₂ c₃ c₄)
        fun _ _ h₁ h₂ ↦ by
          simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by
        simp only [_root_.TensorProduct.tmul_add, map_add, h₁, h₂]

variable [Coalgebra.IsCocomm k H]

private lemma drinfeldTwistMap_eq_sum_leftAdjointAction (h : H) (b : Coop (GradedDual k ℋ)) :
    let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
    drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h b =
      ∑ i ∈ (ℛ k h).index, leftAdjointAction k ℋ hS ((ℛ k h).left i) b ⊗ₜ[k] (ℛ k h).right i := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  let A := Coop (GradedDual k ℋ)
  let Φ₁ : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H →ₗ[k] (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] H :=
    ((tripleTwistContract (gradedDualSkewPairing k ℋ)).flip.compl₂
      (swap₂₃ H ∘ₗ (midCounit k H).rTensor H)).flip
  let Φ₂ : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H →ₗ[k] (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] H :=
    _root_.TensorProduct.lift <| LinearMap.mk₂ k
      (fun uh v ↦ (_root_.TensorProduct.mk k A H).flip v ∘ₗ
        (_root_.TensorProduct.rid k A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ
        tripleTwistContract (gradedDualSkewPairing k ℋ) uh)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
  have hΦ : Φ₁ = Φ₂ := tensor3_1_ext fun u₁ u₂ u₃ v ↦ tensor3_ext fun b₁ b₂ b₃ ↦ by
    simp only [Φ₁, Φ₂, swap₂₃, LinearMap.flip_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, midCounit_tmul, LinearEquiv.coe_coe, _root_.TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, _root_.TensorProduct.comm_tmul, _root_.TensorProduct.assoc_symm_tmul,
      _root_.TensorProduct.smul_tmul', LinearMap.smul_apply, smul_eq_mul, map_smul,
      tripleTwistContract_tmul, _root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      _root_.TensorProduct.mk_apply, _root_.TensorProduct.rid_tmul, smul_smul]
    congr 1; simp only [mul_assoc]
  have hev := LinearMap.congr_fun
    (LinearMap.congr_fun hΦ ((Coalgebra.comulTwo k H).rTensor H (Coalgebra.comul (R := k) h)))
    (Coalgebra.comulTwo k A b)
  have hL : Φ₁ ((Coalgebra.comulTwo k H).rTensor H (Coalgebra.comul (R := k) h))
      (Coalgebra.comulTwo k A b) = drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h b := by
    have hmid : (midCounit k H).rTensor H ((Coalgebra.comulTwo k H).rTensor H
        (Coalgebra.comul (R := k) h)) =
        (Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h) := by
      rw [← LinearMap.rTensor_comp_apply]; exact congrArg
        (fun φ : H →ₗ[k] H ⊗[k] H ↦ φ.rTensor H (Coalgebra.comul (R := k) h))
        (LinearMap.ext midCounit_comulTwo)
    change (tripleTwistContract (gradedDualSkewPairing k ℋ))
        (swap₂₃ H ((midCounit k H).rTensor H ((Coalgebra.comulTwo k H).rTensor H
          (Coalgebra.comul (R := k) h)))) (Coalgebra.comulTwo k A b) = _
    rw [hmid, ← Coalgebra.comulTwo_apply, swap₂₃_comulTwo]; rfl
  have hR : Φ₂ ((Coalgebra.comulTwo k H).rTensor H (Coalgebra.comul (R := k) h))
      (Coalgebra.comulTwo k A b) =
      ∑ i ∈ (ℛ k h).index, leftAdjointAction k ℋ hS ((ℛ k h).left i) b ⊗ₜ[k] (ℛ k h).right i := by
    rw [← (ℛ k h).eq, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.rTensor_tmul]
    rfl
  exact hL.symm.trans (hev.trans hR)

/-- Multiplication formula in `GradedDrinfeldDouble` when `H` is cocommutative. -/
theorem double_mul_double_of_isCocomm (a b : Coop (GradedDual k ℋ)) (h g : H) :
    double k ℋ hS a h * double k ℋ hS b g =
      ∑ i ∈ (ℛ k h).index,
        double k ℋ hS (a * leftAdjointAction k ℋ hS ((ℛ k h).left i) b) ((ℛ k h).right i * g) := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  rw [double_mul_double, drinfeldTwistMap_eq_sum_leftAdjointAction, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [_root_.TensorProduct.map_tmul, LinearMap.mul_apply', LinearMap.flip_apply,
      toTensorLinearEquiv_symm_tmul]

private lemma counitRightProj_left_mul_double (h : H) (z : GradedDrinfeldDouble k ℋ hS) :
    counitRightProj k ℋ hS (double k ℋ hS 1 h * z) =
      leftAdjointAction k ℋ hS h (counitRightProj k ℋ hS z) := by
  induction z using inductionOn with
  | hadd x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
  | hdouble b g =>
    rw [double_mul_double_of_isCocomm, map_sum]
    have hsub : ∀ i ∈ (ℛ k h).index,
        counitRightProj k ℋ hS (double k ℋ hS (1 * leftAdjointAction k ℋ hS ((ℛ k h).left i) b)
          ((ℛ k h).right i * g)) =
        Coalgebra.counit (R := k) g • leftAdjointAction k ℋ hS
          (Coalgebra.counit (R := k) ((ℛ k h).right i) • (ℛ k h).left i) b := fun i _ ↦ by
      rw [counitRightProj_double, one_mul, Bialgebra.counit_mul, mul_comm _ (Coalgebra.counit g),
        mul_smul, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum, ← LinearMap.sum_apply, ← map_sum,
      sum_right_counit_smul (ℛ k h), counitRightProj_double, map_smul]

/-- Scoped left $H$-module structure on `(GradedDual k ℋ)ᶜᵒᵖ` via `leftAdjointAction`. -/
noncomputable scoped instance instModuleLeftAdjoint : Module H (Coop (GradedDual k ℋ)) where
  smul h a := leftAdjointAction k ℋ HopfAlgebra.antipode_bijective_of_isCocomm h a
  one_smul _ := leftAdjointAction_one_left _
  mul_smul h₁ h₂ a := by
    have hS' : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
      HopfAlgebra.antipode_bijective_of_isCocomm
    change leftAdjointAction k ℋ hS' (h₁ * h₂) a =
      leftAdjointAction k ℋ hS' h₁ (leftAdjointAction k ℋ hS' h₂ a)
    have hL : leftAdjointAction k ℋ hS' (h₁ * h₂) a =
        counitRightProj k ℋ hS' (double k ℋ hS' 1 (h₁ * h₂) * double k ℋ hS' a 1) := by
      rw [counitRightProj_left_mul_double, counitRightProj_double, Bialgebra.counit_one, one_smul]
    have hR : leftAdjointAction k ℋ hS' h₁ (leftAdjointAction k ℋ hS' h₂ a) =
        counitRightProj k ℋ hS' (double k ℋ hS' 1 h₁ *
          (double k ℋ hS' 1 h₂ * double k ℋ hS' a 1)) := by
      rw [counitRightProj_left_mul_double, counitRightProj_left_mul_double, counitRightProj_double,
        Bialgebra.counit_one, one_smul]
    rw [hL, hR, ← double_mul_right_one 1 h₁ h₂, mul_assoc]
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul _ _ _ := by
    change leftAdjointAction k ℋ _ (_ + _) _ = _
    rw [map_add, LinearMap.add_apply]; rfl
  zero_smul _ := by
    change leftAdjointAction k ℋ _ 0 _ = 0
    rw [map_zero, LinearMap.zero_apply]

/-- Scalar-tower compatibility for `instModuleLeftAdjoint`. -/
scoped instance instIsScalarTowerLeftAdjoint :
    IsScalarTower k H (Coop (GradedDual k ℋ)) :=
  ⟨fun c h a ↦ by
    change leftAdjointAction k ℋ _ (c • h) a = c • leftAdjointAction k ℋ _ h a
    rw [map_smul, LinearMap.smul_apply]⟩

/-- Left $H$-module algebra structure on `(GradedDual k ℋ)ᶜᵒᵖ` via `leftAdjointAction`. -/
noncomputable scoped instance instLeftModuleAlgebraLeftAdjoint :
    Bialgebra.LeftModuleAlgebra k H (Coop (GradedDual k ℋ)) where
  smul_mul_eq h a b := by
    have hS' : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
      HopfAlgebra.antipode_bijective_of_isCocomm
    change leftAdjointAction k ℋ hS' h (a * b) =
      Bialgebra.actMulLinearMap k H _ (Coalgebra.comul h) a b
    have h1 : leftAdjointAction k ℋ hS' h (a * b) =
        counitRightProj k ℋ hS' ((double k ℋ hS' 1 h * double k ℋ hS' a 1) *
          double k ℋ hS' b 1) := by
      rw [mul_assoc, double_mul_left_one a b 1, counitRightProj_left_mul_double,
        counitRightProj_double, Bialgebra.counit_one, one_smul]
    rw [h1, double_mul_double_of_isCocomm, Finset.sum_mul, map_sum]
    have hstep : ∀ i ∈ (ℛ k h).index,
        counitRightProj k ℋ hS'
            (double k ℋ hS' (1 * leftAdjointAction k ℋ hS' ((ℛ k h).left i) a)
              ((ℛ k h).right i * 1) * double k ℋ hS' b 1) =
          ((ℛ k h).left i • a) * ((ℛ k h).right i • b) := fun i _ ↦ by
      rw [one_mul, mul_one, double_mul_double_of_isCocomm, map_sum]
      have hsub : ∀ j ∈ (ℛ k ((ℛ k h).right i)).index,
          counitRightProj k ℋ hS' (double k ℋ hS'
            (leftAdjointAction k ℋ hS' ((ℛ k h).left i) a *
              leftAdjointAction k ℋ hS' ((ℛ k ((ℛ k h).right i)).left j) b)
            ((ℛ k ((ℛ k h).right i)).right j * 1)) =
          leftAdjointAction k ℋ hS' ((ℛ k h).left i) a *
            leftAdjointAction k ℋ hS' (Coalgebra.counit (R := k)
              ((ℛ k ((ℛ k h).right i)).right j) • (ℛ k ((ℛ k h).right i)).left j) b := by
        intro j _
        rw [counitRightProj_double, mul_one, ← Algebra.mul_smul_comm, map_smul,
          LinearMap.smul_apply]
      rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum,
        sum_right_counit_smul (ℛ k ((ℛ k h).right i))]
      rfl
    rw [Finset.sum_congr rfl hstep, ← (ℛ k h).eq]
    simp only [map_sum, LinearMap.sum_apply, Bialgebra.actMulLinearMap_tmul]
  smul_one_eq h := leftAdjointAction_one_right h

section LeftProjHom
variable (k ℋ hS)
/-- Projection `counitLeftProj` as a $k$-algebra homomorphism `D(H) →ₐ[k] H`. -/
noncomputable def counitLeftProjAlgHom : GradedDrinfeldDouble k ℋ hS →ₐ[k] H :=
  AlgHom.ofLinearMap (counitLeftProj k ℋ hS) (by simp [one_def]) fun x y ↦ by
    induction x using inductionOn with
    | hadd _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
    | hdouble a h =>
      induction y using inductionOn with
      | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | hdouble b g =>
        rw [double_mul_double_of_isCocomm, map_sum]
        have hsub : ∀ i ∈ (ℛ k h).index,
            counitLeftProj k ℋ hS (double k ℋ hS
              (a * leftAdjointAction k ℋ hS ((ℛ k h).left i) b) ((ℛ k h).right i * g)) =
            (Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b) •
              ((Coalgebra.counit (R := k) ((ℛ k h).left i) • (ℛ k h).right i) * g) :=
          fun i _ ↦ by
            rw [counitLeftProj_double, Bialgebra.counit_mul, counit_leftAdjointAction,
              Algebra.smul_mul_assoc, ← mul_assoc, mul_assoc (Coalgebra.counit (R := k) a),
              mul_comm (Coalgebra.counit (R := k) ((ℛ k h).left i)), ← mul_assoc, mul_smul]
        rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum, ← Finset.sum_mul,
          Coalgebra.sum_counit_smul (ℛ k h), counitLeftProj_double, counitLeftProj_double,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
end LeftProjHom

/-- Evaluation of `counitLeftProjAlgHom` as `counitLeftProj`. -/
@[simp, grind =] theorem counitLeftProjAlgHom_apply (z : GradedDrinfeldDouble k ℋ hS) :
    counitLeftProjAlgHom k ℋ hS z = counitLeftProj k ℋ hS z := by
  simp [counitLeftProjAlgHom]

section SmashEquiv
open scoped GradedDrinfeldDouble
variable (k ℋ hS)
/-- Canonical $k$-algebra equivalence $D(H) \simeq_k (H^g)^{\mathrm{cop}} \# H$ when $H$ is
cocommutative. -/
noncomputable def leftSmashEquiv :
    GradedDrinfeldDouble k ℋ hS ≃ₐ[k] Bialgebra.SmashProduct k (Coop (GradedDual k ℋ)) H :=
  AlgEquiv.ofLinearEquiv
    ((toTensorLinearEquiv k ℋ hS).trans
      (Bialgebra.SmashProduct.toTensorLinearEquiv k (Coop (GradedDual k ℋ)) H).symm)
    (by simp [one_def, Bialgebra.SmashProduct.one_def])
    fun x y ↦ by
      induction x using inductionOn with
      | hadd _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
      | hdouble a h =>
        induction y using inductionOn with
        | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
        | hdouble b g =>
          rw [double_mul_double_of_isCocomm, map_sum]
          simp only [LinearEquiv.trans_apply, toTensorLinearEquiv_double,
            Bialgebra.SmashProduct.toTensorLinearEquiv_symm_tmul]
          rw [Bialgebra.SmashProduct.smash_mul_smash a b (ℛ k h) g]
          rfl
end SmashEquiv

/-- Forward evaluation of `leftSmashEquiv` on `double`. -/
@[simp, grind =] theorem leftSmashEquiv_double (a : Coop (GradedDual k ℋ)) (h : H) :
    leftSmashEquiv k ℋ hS (double k ℋ hS a h) = Bialgebra.SmashProduct.smash k a h := by
  simp [leftSmashEquiv]

/-- Inverse evaluation of `leftSmashEquiv` on `smash`. -/
@[simp, grind =] theorem leftSmashEquiv_symm_smash (a : Coop (GradedDual k ℋ)) (h : H) :
    (leftSmashEquiv k ℋ hS).symm (Bialgebra.SmashProduct.smash k a h) = double k ℋ hS a h := by
  simp [leftSmashEquiv]

end LeftSmash

section RightSmash
private noncomputable def swap₁₂ (C : Type*) [AddCommMonoid C] [Module k C] :
    (C ⊗[k] C) ⊗[k] C →ₗ[k] (C ⊗[k] C) ⊗[k] C :=
  (_root_.TensorProduct.comm k C C).toLinearMap.rTensor C

private lemma swap₁₂_comulTwo {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    [Coalgebra.IsCocomm k C] (c : C) :
    swap₁₂ C (Coalgebra.comulTwo k C c) = Coalgebra.comulTwo k C c := by
  have hc : ((_root_.TensorProduct.comm k C C).toLinearMap.rTensor C) ∘ₗ
      (Coalgebra.comul (R := k)).rTensor C = (Coalgebra.comul (R := k)).rTensor C := by
    rw [← LinearMap.rTensor_comp, Coalgebra.IsCocomm.comm_comp_comul]
  rw [Coalgebra.comulTwo_apply, swap₁₂, ← LinearMap.comp_apply, hc, ← Coalgebra.comulTwo_apply]

private lemma drinfeldTwistMap_eq_sum_rightAdjointAction
    (hcomm : ∀ x y : H, x * y = y * x) (h : H) (b : Coop (GradedDual k ℋ)) :
    let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
    drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h b =
      ∑ j ∈ (ℛ k b).index, (ℛ k b).left j ⊗ₜ[k] rightAdjointAction k ℋ hS h ((ℛ k b).right j) := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  have _ : Coalgebra.IsCocomm k (GradedDual k ℋ) := GradedDual.isCocomm_of_commSemiring hcomm
  let A := Coop (GradedDual k ℋ)
  let Ψ₁ : (H ⊗[k] H) ⊗[k] H →ₗ[k] A ⊗[k] ((A ⊗[k] A) ⊗[k] A) →ₗ[k] A ⊗[k] H :=
    ((LinearMap.llcomp k (A ⊗[k] ((A ⊗[k] A) ⊗[k] A)) ((A ⊗[k] A) ⊗[k] A) (A ⊗[k] H)).flip
      (swap₁₂ A ∘ₗ (_root_.TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
        (midCounit k A).lTensor A)).comp (tripleTwistContract (gradedDualSkewPairing k ℋ))
  let liftLeft : (((A ⊗[k] A) ⊗[k] A) →ₗ[k] A ⊗[k] H) →ₗ[k]
      A ⊗[k] ((A ⊗[k] A) ⊗[k] A) →ₗ[k] A ⊗[k] H :=
    { toFun := fun T ↦ (_root_.TensorProduct.map LinearMap.id
        ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).rTensor H)) ∘ₗ T.lTensor A
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
      map_smul' := fun r T ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  let Ψ₂ : (H ⊗[k] H) ⊗[k] H →ₗ[k] A ⊗[k] ((A ⊗[k] A) ⊗[k] A) →ₗ[k] A ⊗[k] H :=
    liftLeft.comp (tripleTwistContract (gradedDualSkewPairing k ℋ))
  have hΨ : Ψ₁ = Ψ₂ := tensor3_ext fun h₁ h₂ h₃ ↦ tensor1_3_ext fun b₁ b₂₁ b₂₂ b₂₃ ↦ by
    simp only [Ψ₁, Ψ₂, liftLeft, swap₁₂, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.llcomp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
      midCounit_tmul, LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, _root_.TensorProduct.comm_tmul, _root_.TensorProduct.smul_tmul',
      _root_.TensorProduct.tmul_smul, map_smul, tripleTwistContract_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.id_apply, _root_.TensorProduct.lid_tmul]
    congr 1; simp only [smul_eq_mul, mul_assoc, mul_comm]
  have hev := LinearMap.congr_fun (LinearMap.congr_fun hΨ (Coalgebra.comulTwo k H h))
    ((Coalgebra.comulTwo k A).lTensor A (Coalgebra.comul (R := k) b))
  have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) b
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  have hL : Ψ₁ (Coalgebra.comulTwo k H h)
      ((Coalgebra.comulTwo k A).lTensor A (Coalgebra.comul (R := k) b)) =
      drinfeldTwistMap k (gradedDualSkewPairing k ℋ) h b := by
    have hmid : (midCounit k A).lTensor A ((Coalgebra.comulTwo k A).lTensor A
        (Coalgebra.comul (R := k) b)) =
        (Coalgebra.comul (R := k)).lTensor A (Coalgebra.comul (R := k) b) := by
      rw [← LinearMap.lTensor_comp_apply]; exact congrArg
        (fun φ : A →ₗ[k] A ⊗[k] A ↦ φ.lTensor A (Coalgebra.comul (R := k) b))
        (LinearMap.ext midCounit_comulTwo)
    change tripleTwistContract (gradedDualSkewPairing k ℋ) (Coalgebra.comulTwo k H h)
      (swap₁₂ A ((_root_.TensorProduct.assoc k A A A).symm
        ((midCounit k A).lTensor A ((Coalgebra.comulTwo k A).lTensor A
          (Coalgebra.comul (R := k) b))))) = _
    rw [hmid, ← hco, LinearEquiv.symm_apply_apply, ← Coalgebra.comulTwo_apply, swap₁₂_comulTwo]
    rfl
  have hR : Ψ₂ (Coalgebra.comulTwo k H h)
      ((Coalgebra.comulTwo k A).lTensor A (Coalgebra.comul (R := k) b)) =
      ∑ j ∈ (ℛ k b).index,
        (ℛ k b).left j ⊗ₜ[k] rightAdjointAction k ℋ hS h ((ℛ k b).right j) := by
    rw [← (ℛ k b).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _root_.TensorProduct.map LinearMap.id _
      ((tripleTwistContract (gradedDualSkewPairing k ℋ) (Coalgebra.comulTwo k H h)).lTensor A
        ((ℛ k b).left j ⊗ₜ[k] Coalgebra.comulTwo k A ((ℛ k b).right j))) = _
    rw [LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  exact hL.symm.trans (hev.trans hR)

/-- Multiplication formula in `GradedDrinfeldDouble` when `H` is commutative. -/
theorem double_mul_double_of_comm (hcomm : ∀ x y : H, x * y = y * x)
    (a b : Coop (GradedDual k ℋ)) (h g : H) :
    double k ℋ hS a h * double k ℋ hS b g =
      ∑ j ∈ (ℛ k b).index,
        double k ℋ hS (a * (ℛ k b).left j) (rightAdjointAction k ℋ hS h ((ℛ k b).right j) * g) := by
  let _ := GradedDual.coopHopfAlgebra (ℋ := ℋ) hS
  rw [double_mul_double, drinfeldTwistMap_eq_sum_rightAdjointAction hcomm, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [_root_.TensorProduct.map_tmul, LinearMap.mul_apply', LinearMap.flip_apply,
      toTensorLinearEquiv_symm_tmul]

private lemma counitLeftProj_mul_double (hcomm : ∀ x y : H, x * y = y * x)
    (z : GradedDrinfeldDouble k ℋ hS) (b : Coop (GradedDual k ℋ)) :
    counitLeftProj k ℋ hS (z * double k ℋ hS b 1) =
      rightAdjointAction k ℋ hS (counitLeftProj k ℋ hS z) b := by
  induction z using inductionOn with
  | hadd x y hx hy => rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, hx, hy]
  | hdouble a h =>
    rw [double_mul_double_of_comm hcomm, map_sum]
    have hsub : ∀ j ∈ (ℛ k b).index,
        counitLeftProj k ℋ hS (double k ℋ hS (a * (ℛ k b).left j)
          (rightAdjointAction k ℋ hS h ((ℛ k b).right j) * 1)) =
        Coalgebra.counit (R := k) a • rightAdjointAction k ℋ hS h
          (Coalgebra.counit (R := k) ((ℛ k b).left j) • (ℛ k b).right j) := fun j _ ↦ by
      rw [counitLeftProj_double, mul_one, Bialgebra.counit_mul, mul_smul, map_smul]
    rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum, ← map_sum, Coalgebra.sum_counit_smul,
      counitLeftProj_double, map_smul, LinearMap.smul_apply]

section RightProjHom
variable (k ℋ hS)
/-- Projection `counitRightProj` as a $k$-algebra homomorphism `D(H) →ₐ[k] (H^g)ᶜᵒᵖ` when `H` is
commutative. -/
noncomputable def counitRightProjAlgHom (hcomm : ∀ x y : H, x * y = y * x) :
    GradedDrinfeldDouble k ℋ hS →ₐ[k] Coop (GradedDual k ℋ) :=
  AlgHom.ofLinearMap (counitRightProj k ℋ hS) (by simp [one_def]) fun x y ↦ by
    induction x using inductionOn with
    | hadd _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
    | hdouble a h =>
      induction y using inductionOn with
      | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | hdouble b g =>
        rw [double_mul_double_of_comm hcomm, map_sum]
        have hsub : ∀ j ∈ (ℛ k b).index,
            counitRightProj k ℋ hS (double k ℋ hS (a * (ℛ k b).left j)
              (rightAdjointAction k ℋ hS h ((ℛ k b).right j) * g)) =
            (Coalgebra.counit (R := k) h * Coalgebra.counit (R := k) g) •
              (a * (Coalgebra.counit (R := k) ((ℛ k b).right j) • (ℛ k b).left j)) :=
          fun j _ ↦ by
            rw [counitRightProj_double, Bialgebra.counit_mul, counit_rightAdjointAction,
              mul_assoc (Coalgebra.counit (R := k) h),
              mul_comm (Coalgebra.counit (R := k) ((ℛ k b).right j)), ← mul_assoc, mul_smul,
              ← Algebra.mul_smul_comm]
        rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum, ← Finset.mul_sum,
          sum_right_counit_smul (ℛ k b), counitRightProj_double, counitRightProj_double,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
end RightProjHom

/-- Evaluation of `counitRightProjAlgHom` as `counitRightProj`. -/
@[simp, grind =] theorem counitRightProjAlgHom_apply (hcomm : ∀ x y : H, x * y = y * x)
    (z : GradedDrinfeldDouble k ℋ hS) :
    counitRightProjAlgHom k ℋ hS hcomm z = counitRightProj k ℋ hS z := by
  simp [counitRightProjAlgHom]

section CommDual
variable [Coalgebra.IsCocomm k (GradedDual k ℋ)]

include ℋ in
/-- If `GradedDual k ℋ` is cocommutative, then `H` is commutative. -/
theorem comm_of_isCocomm_gradedDual (x y : H) : x * y = y * x := by
  apply (GradedDual.doubleDualAlgEquiv k ℋ).injective
  apply GradedDual.toConvDual_injective
  simp only [map_mul, GradedDual.toConvDual_mul]
  exact mul_comm _ _

include ℋ in
/-- If `GradedDual k ℋ` is cocommutative, then the antipode of `H` is bijective. -/
theorem antipode_bijective_of_isCocomm_gradedDual :
    Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) := by
  let _ : CommRing H := { ‹Ring H› with mul_comm := comm_of_isCocomm_gradedDual (ℋ := ℋ) }
  exact HopfAlgebra.antipode_bijective_of_isComm

/-- Scoped left `((GradedDual k ℋ)ᶜᵒᵖ)ᵐᵒᵖ`-module structure on `H` via `rightAdjointAction`. -/
noncomputable scoped instance instModuleRightAdjoint :
    Module (Coop (GradedDual k ℋ))ᵐᵒᵖ H where
  smul b h := rightAdjointAction k ℋ (antipode_bijective_of_isCocomm_gradedDual (ℋ := ℋ)) h b.unop
  one_smul _ := rightAdjointAction_one_right _
  mul_smul b₁ b₂ h := by
    have hS' := antipode_bijective_of_isCocomm_gradedDual (k := k) (ℋ := ℋ)
    change rightAdjointAction k ℋ hS' h (b₂.unop * b₁.unop) =
      rightAdjointAction k ℋ hS' (rightAdjointAction k ℋ hS' h b₂.unop) b₁.unop
    have hL : rightAdjointAction k ℋ hS' h (b₂.unop * b₁.unop) =
        counitLeftProj k ℋ hS' (double k ℋ hS' 1 h * double k ℋ hS' (b₂.unop * b₁.unop) 1) := by
      rw [counitLeftProj_mul_double (comm_of_isCocomm_gradedDual (ℋ := ℋ)),
        counitLeftProj_double, Bialgebra.counit_one, one_smul]
    have hR : rightAdjointAction k ℋ hS' (rightAdjointAction k ℋ hS' h b₂.unop) b₁.unop =
        counitLeftProj k ℋ hS' ((double k ℋ hS' 1 h * double k ℋ hS' b₂.unop 1) *
          double k ℋ hS' b₁.unop 1) := by
      rw [counitLeftProj_mul_double (comm_of_isCocomm_gradedDual (ℋ := ℋ)),
        counitLeftProj_mul_double (comm_of_isCocomm_gradedDual (ℋ := ℋ)),
        counitLeftProj_double, Bialgebra.counit_one, one_smul]
    rw [hL, hR, mul_assoc, double_mul_left_one]
  smul_zero b := by
    change rightAdjointAction k ℋ _ 0 b.unop = 0
    rw [map_zero, LinearMap.zero_apply]
  smul_add _ _ _ := by
    change rightAdjointAction k ℋ _ (_ + _) _ = _
    rw [map_add, LinearMap.add_apply]; rfl
  add_smul _ _ _ := by
    change rightAdjointAction k ℋ _ _ (_ + _) = _
    rw [map_add]; rfl
  zero_smul _ := by
    change rightAdjointAction k ℋ _ _ 0 = 0
    rw [map_zero]

/-- Scalar-tower compatibility for `instModuleRightAdjoint`. -/
scoped instance instIsScalarTowerRightAdjoint :
    IsScalarTower k (Coop (GradedDual k ℋ))ᵐᵒᵖ H :=
  ⟨fun c b h ↦ by
    change rightAdjointAction k ℋ _ h (c • b.unop) = c • rightAdjointAction k ℋ _ h b.unop
    rw [map_smul]⟩

/-- Left `((GradedDual k ℋ)ᶜᵒᵖ)ᵐᵒᵖ`-module algebra structure on `H` via `rightAdjointAction`. -/
noncomputable scoped instance instLeftModuleAlgebraRightAdjoint :
    Bialgebra.LeftModuleAlgebra k (Coop (GradedDual k ℋ))ᵐᵒᵖ H where
  smul_mul_eq b g h := by
    have hS' := antipode_bijective_of_isCocomm_gradedDual (k := k) (ℋ := ℋ)
    cases b using MulOpposite.rec'; rename_i b
    change rightAdjointAction k ℋ hS' (g * h) b =
      Bialgebra.actMulLinearMap k _ H (Coalgebra.comul (MulOpposite.op b)) g h
    have h1 : rightAdjointAction k ℋ hS' (g * h) b =
        counitLeftProj k ℋ hS' (double k ℋ hS' 1 g *
          (double k ℋ hS' 1 h * double k ℋ hS' b 1)) := by
      rw [← mul_assoc, double_mul_right_one,
        counitLeftProj_mul_double (comm_of_isCocomm_gradedDual (ℋ := ℋ)), counitLeftProj_double,
        Bialgebra.counit_one, one_smul]
    rw [h1, double_mul_double_of_comm (comm_of_isCocomm_gradedDual (ℋ := ℋ)), Finset.mul_sum,
      map_sum, MulOpposite.comul_op, ← (ℛ k b).eq]
    have hstep : ∀ j ∈ (ℛ k b).index,
        counitLeftProj k ℋ hS' (double k ℋ hS' 1 g *
            double k ℋ hS' (1 * (ℛ k b).left j)
              (rightAdjointAction k ℋ hS' h ((ℛ k b).right j) * 1)) =
          rightAdjointAction k ℋ hS' g ((ℛ k b).left j) *
            rightAdjointAction k ℋ hS' h ((ℛ k b).right j) := fun j _ ↦ by
      rw [one_mul, mul_one,
        double_eq_left_mul_right ((ℛ k b).left j) (rightAdjointAction k ℋ hS' h ((ℛ k b).right j)),
        ← mul_assoc, double_mul_double_of_comm (comm_of_isCocomm_gradedDual (ℋ := ℋ)),
        Finset.sum_mul, map_sum]
      have hsub : ∀ p ∈ (ℛ k ((ℛ k b).left j)).index,
          counitLeftProj k ℋ hS' (double k ℋ hS' (1 * (ℛ k ((ℛ k b).left j)).left p)
              (rightAdjointAction k ℋ hS' g ((ℛ k ((ℛ k b).left j)).right p) * 1) *
            double k ℋ hS' 1 (rightAdjointAction k ℋ hS' h ((ℛ k b).right j))) =
          rightAdjointAction k ℋ hS' g (Coalgebra.counit (R := k)
            ((ℛ k ((ℛ k b).left j)).left p) • (ℛ k ((ℛ k b).left j)).right p) *
            rightAdjointAction k ℋ hS' h ((ℛ k b).right j) := fun p _ ↦ by
        rw [double_mul_right_one, counitLeftProj_double, one_mul, mul_one, map_smul,
          Algebra.smul_mul_assoc]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_mul, ← map_sum,
        Coalgebra.sum_counit_smul (ℛ k ((ℛ k b).left j))]
    rw [Finset.sum_congr rfl hstep]
    simp only [map_sum, LinearMap.sum_apply, _root_.TensorProduct.map_tmul,
      Bialgebra.actMulLinearMap_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  smul_one_eq b := by
    cases b using MulOpposite.rec'
    exact rightAdjointAction_one_left _

section RightSmashEquiv
open scoped GradedDrinfeldDouble
variable (k ℋ hS)
/-- Canonical $k$-algebra equivalence
$D(H) \simeq_k (H \# ((H^g)^{\mathrm{cop}})^{\mathrm{op}})^{\mathrm{op}}$ when $H$ is
commutative (equivalently $H^g$ is cocommutative). -/
noncomputable def rightSmashEquiv :
    GradedDrinfeldDouble k ℋ hS ≃ₐ[k]
      (Bialgebra.SmashProduct k H (Coop (GradedDual k ℋ))ᵐᵒᵖ)ᵐᵒᵖ :=
  let eL : GradedDrinfeldDouble k ℋ hS ≃ₗ[k]
      (Bialgebra.SmashProduct k H (Coop (GradedDual k ℋ))ᵐᵒᵖ)ᵐᵒᵖ :=
    (toTensorLinearEquiv k ℋ hS).trans
      ((_root_.TensorProduct.congr (MulOpposite.opLinearEquiv k) (LinearEquiv.refl k H)).trans
        ((_root_.TensorProduct.comm k (Coop (GradedDual k ℋ))ᵐᵒᵖ H).trans
          ((Bialgebra.SmashProduct.toTensorLinearEquiv k H
            (Coop (GradedDual k ℋ))ᵐᵒᵖ).symm.trans (MulOpposite.opLinearEquiv k))))
  AlgEquiv.ofLinearEquiv eL
    (by simp [eL, one_def, Bialgebra.SmashProduct.one_def])
    fun x y ↦ by
      induction x using inductionOn with
      | hadd _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
      | hdouble a h =>
        induction y using inductionOn with
        | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
        | hdouble b g =>
          rw [double_mul_double_of_comm (comm_of_isCocomm_gradedDual (ℋ := ℋ)), map_sum]
          have heval : ∀ (c : Coop (GradedDual k ℋ)) (u : H),
              eL (double k ℋ hS c u) =
                MulOpposite.op (Bialgebra.SmashProduct.smash k u (MulOpposite.op c)) :=
            fun _ _ ↦ by simp [eL]
          simp_rw [heval]
          have hco : ∑ j ∈ (ℛ k b).index, MulOpposite.op ((ℛ k b).right j) ⊗ₜ[k]
              MulOpposite.op ((ℛ k b).left j) = Coalgebra.comul (R := k) (MulOpposite.op b) := by
            rw [MulOpposite.comul_op, ← Coalgebra.comm_comul (R := k) b, ← (ℛ k b).eq,
              map_sum, map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ rfl
          let rb : Coalgebra.Repr k (MulOpposite.op b)
              (Coop (GradedDual k ℋ) × Coop (GradedDual k ℋ)) :=
            ⟨(ℛ k b).index, fun j ↦ MulOpposite.op ((ℛ k b).right j),
              fun j ↦ MulOpposite.op ((ℛ k b).left j), hco⟩
          change ∑ j ∈ (ℛ k b).index,
              MulOpposite.op (Bialgebra.SmashProduct.smash k
                (rightAdjointAction k ℋ hS h ((ℛ k b).right j) * g)
                (MulOpposite.op (a * (ℛ k b).left j))) =
            MulOpposite.op (Bialgebra.SmashProduct.smash k h (MulOpposite.op a)) *
              MulOpposite.op (Bialgebra.SmashProduct.smash k g (MulOpposite.op b))
          rw [← MulOpposite.op_mul,
            Bialgebra.SmashProduct.smash_mul_smash g h rb (MulOpposite.op a)]
          refine (map_sum (MulOpposite.opAddEquiv (α := Bialgebra.SmashProduct k H
            (Coop (GradedDual k ℋ))ᵐᵒᵖ)) (fun j ↦ Bialgebra.SmashProduct.smash k
              (rightAdjointAction k ℋ hS h ((ℛ k b).right j) * g)
              (MulOpposite.op (a * (ℛ k b).left j))) (ℛ k b).index).symm.trans
            (congrArg MulOpposite.op (Finset.sum_congr rfl fun j _ ↦ ?_))
          have hsm : (rb.left j • h : H) = rightAdjointAction k ℋ hS h ((ℛ k b).right j) := rfl
          have hmul : g * rightAdjointAction k ℋ hS h ((ℛ k b).right j) =
              rightAdjointAction k ℋ hS h ((ℛ k b).right j) * g :=
            comm_of_isCocomm_gradedDual (ℋ := ℋ) _ _
          have hmulA : rb.right j * MulOpposite.op a = MulOpposite.op (a * (ℛ k b).left j) := rfl
          rw [hsm, hmul, hmulA]
end RightSmashEquiv

/-- Forward evaluation of `rightSmashEquiv` on `double`. -/
@[simp, grind =] theorem rightSmashEquiv_double (a : Coop (GradedDual k ℋ)) (h : H) :
    rightSmashEquiv k ℋ hS (double k ℋ hS a h) =
      MulOpposite.op (Bialgebra.SmashProduct.smash k h (MulOpposite.op a)) := by
  simp [rightSmashEquiv]

/-- Inverse evaluation of `rightSmashEquiv` on `op (smash)`. -/
@[simp, grind =] theorem rightSmashEquiv_symm_op_smash (h : H) (a : Coop (GradedDual k ℋ)) :
    (rightSmashEquiv k ℋ hS).symm
        (MulOpposite.op (Bialgebra.SmashProduct.smash k h (MulOpposite.op a))) =
      double k ℋ hS a h := by
  simp [rightSmashEquiv]

end CommDual
end RightSmash

end SmashRealizations
end GradedDrinfeldDouble
end HopfAlgebra
