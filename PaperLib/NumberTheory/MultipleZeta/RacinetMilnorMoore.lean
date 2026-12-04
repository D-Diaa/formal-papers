module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleDual
public import PaperLib.NumberTheory.MultipleZeta.RacinetEulerianIdempotent

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.Convolution
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Primitive

/-!
# Graded Cartier–Milnor–Moore Isomorphism for $\mathsf{DM}_0$

Assuming universal closure of $\mathsf{DM}_0$ under the Ihara product
`hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)`, this module establishes the
graded Cartier–Milnor–Moore isomorphism between the affine coordinate ring
`FormalMZVZeroAlgebra` $= \mathcal{Z}^f / (\zeta^f(2))$ and the graded dual
`GradedDualUEA L` $= \mathcal{U}(L)^\vee$ of the universal enveloping algebra of any Lie
subalgebra `L : LieSubalgebra ℚ IharaLie` with underlying submodule `dm0Submodule`:

1. **Enveloping pairing** (`ueaDualHom`, `ueaDualHom_injective`, `ueaWeightPairing`,
   `ueaWeightPairing_injective`, `ueaWeightPairing_surjective`): the Lie morphism from `L` to the
   convolution algebra of linear functionals on `FormalMZVZeroAlgebra` lifts to an injective
   `ℚ`-algebra homomorphism $\mathcal{U}(L) \to \mathrm{Hom}_{\mathbb{Q}}(\mathcal{Z}^f_0,
   \mathbb{Q})$, whose restriction to weight $n$ is a linear isomorphism
   $\mathcal{U}(L)_n \xrightarrow{\sim} (\mathcal{Z}^f_{0,n})^*$ via PBW filtration induction and
   the Eulerian idempotent `eulerianIdemp`.
2. **Cartier–Milnor–Moore algebra isomorphism** (`formalMZVZeroAlgEquivGradedDualUEA`): transposing
   the weight-$n$ pairing on finite-dimensional weight pieces yields a graded $\mathbb{Q}$-algebra
   isomorphism `FormalMZVZeroAlgebra ≃ₐ[ℚ] GradedDualUEA L`.

## Main declarations

- `PaperLib.MultipleZeta.formalMZVZeroAlgEquivGradedDualUEA`
- `PaperLib.MultipleZeta.formalMZVZeroAlgEquivGradedDualUEA_apply_word_weight`

## References

- G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*,
  *Publ. Math. IHÉS* **95** (2002), 185–231, DOI: `10.1007/s102400200004`, §3.2–§3.3 and
  Theorem I.
- J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, *Ann. of Math.* (2) **81**
  (1965), 211–264, DOI: `10.2307/1970615`.
- C. Reutenauer, *Free Lie Algebras*, London Math. Soc. Monogr. (N.S.) **7**, Oxford University
  Press, 1993, ISBN: `978-0-19-853679-6`, §3.2.

- `\label{thm:mz_racinet_cmm_pairing}`: `ueaDualHom_injective`, `ueaWeightPairing_surjective`.
- `\label{thm:mz_racinet_cmm_equiv}`: `PaperLib.MultipleZeta.formalMZVZeroAlgEquivGradedDualUEA`,
  `PaperLib.MultipleZeta.formalMZVZeroAlgEquivGradedDualUEA_apply_word_weight`.
-/

open scoped DirectSum TensorProduct
open MultipleZeta

public section

namespace PaperLib.MultipleZeta

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Enveloping Pairing, Injectivity, and Surjectivity -/

section EnvelopingPairing

private lemma mem_dm0_of_mem_L (L : LieSubalgebra ℚ IharaLie)
    (hL : L.toSubmodule = dm0Submodule) (x : L) : (x : IharaLie) ∈ dm0Submodule := by
  rw [← hL]; exact x.2

private lemma formalMZVZero_adjoin_words :
    Algebra.adjoin ℚ (Set.range fun w : List HoffmanLetter ↦
      formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hle : (⊤ : Submodule ℚ FormalMZVZeroAlgebra) ≤
      (Algebra.adjoin ℚ (Set.range fun w : List HoffmanLetter ↦
        formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))).toSubmodule := by
    rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      formalMZVZeroWeight).mp
      (DirectSum.Decomposition.isInternal formalMZVZeroWeight)).2, iSup_le_iff]
    intro n a ha
    rcases mem_formalMZVZeroWeight_iff.mp ha with ⟨y, hy, rfl⟩
    rcases mem_formalMZVWeight_iff.mp hy with ⟨s, _, rfl⟩
    rw [ShuffleAlgebra.eq_sum_support s, map_sum, map_sum]
    exact Submodule.sum_mem _ fun w _ ↦ by
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Algebra.subset_adjoin ⟨w, rfl⟩)
  exact hle Submodule.mem_top

private lemma dm0TangentFunctional_one {f : IharaLie} (hf : f ∈ dm0Submodule) :
    dm0TangentFunctional hf 1 = 0 := by
  have hnil : (1 : FormalMZVZeroAlgebra) =
      formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord [])) := by
    rw [ShuffleAlgebra.ofWord_nil, map_one, map_one]
  rw [hnil, dm0TangentFunctional_apply_quot_ofWord, f.coeff_nil]

private lemma convMul_deriv_mul
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (f g : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ)
    (hf : ∀ u v, f (u * v) = goncharovCounit u * f v + f u * goncharovCounit v)
    (hg : ∀ u v, g (u * v) = goncharovCounit u * g v + g u * goncharovCounit v)
    (z₁ z₂ : FormalMZVZeroAlgebra) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    (WithConv.toConv f * WithConv.toConv g).ofConv (z₁ * z₂) =
      goncharovCounit z₁ * (WithConv.toConv f * WithConv.toConv g).ofConv z₂ +
      (WithConv.toConv f * WithConv.toConv g).ofConv z₁ * goncharovCounit z₂ +
      f z₁ * g z₂ + g z₁ * f z₂ := by
  dsimp only
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  change (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f g) (goncharovComulOfClosed hmul (z₁ * z₂)) = _
  rw [map_mul]
  have hpair : ∀ w₁ w₂ : FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra,
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f g) (w₁ * w₂) =
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map goncharovCounit.toLinearMap
          goncharovCounit.toLinearMap) w₁ *
          (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f g) w₂ +
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f g) w₁ *
          (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map goncharovCounit.toLinearMap
            goncharovCounit.toLinearMap) w₂ +
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f goncharovCounit.toLinearMap) w₁ *
          (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map goncharovCounit.toLinearMap g) w₂ +
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map goncharovCounit.toLinearMap g) w₁ *
          (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f goncharovCounit.toLinearMap) w₂ := by
    intro w₁ w₂
    induction w₁ using TensorProduct.inductionOn with
    | add a₁ a₂ ha₁ ha₂ => simp only [add_mul, map_add, ha₁, ha₂]; ring
    | tmul a₁ a₂ =>
      induction w₂ using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂]; ring
      | tmul b₁ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, hf, hg]
        ring
  have hcounit : ∀ z,
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map goncharovCounit.toLinearMap
        goncharovCounit.toLinearMap) (goncharovComulOfClosed hmul z) =
        goncharovCounit z := fun z ↦ by
    have h1 : (1 * 1 : WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ)) z =
        (Coalgebra.counit (R := ℚ) (A := FormalMZVZeroAlgebra)) z := by
      rw [mul_one]; rfl
    exact h1
  have hleft : ∀ (φ : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) z,
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ goncharovCounit.toLinearMap)
        (goncharovComulOfClosed hmul z) = φ z := fun φ z ↦ by
    have h1 : (WithConv.toConv φ * 1 : WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ)) z = φ z := by
      rw [mul_one]
    exact h1
  have hright : ∀ (φ : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) z,
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map goncharovCounit.toLinearMap φ)
        (goncharovComulOfClosed hmul z) = φ z := fun φ z ↦ by
    have h1 : (1 * WithConv.toConv φ : WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ)) z = φ z := by
      rw [one_mul]
    exact h1
  simp only [hpair, hcounit, hleft, hright]
  rfl

private lemma formalMZVZero_deriv_ext {f g : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ}
    (hf : ∀ u v, f (u * v) = goncharovCounit u * f v + f u * goncharovCounit v)
    (hg : ∀ u v, g (u * v) = goncharovCounit u * g v + g u * goncharovCounit v)
    (h1 : f 1 = g 1)
    (hw : ∀ w : List HoffmanLetter,
      f (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
        g (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) : f = g := by
  refine LinearMap.ext fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin ℚ (Set.range fun w : List HoffmanLetter ↦
      formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) :=
    formalMZVZero_adjoin_words.symm ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, rfl⟩; exact hw w
  · intro q; rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  · intro u v _ _ hu hv; rw [map_add, map_add, hu, hv]
  · intro u v _ _ hu hv; rw [hf, hg, hu, hv]

private noncomputable def tangentLieHom
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    L →ₗ⁅ℚ⁆ WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) :=
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  { toFun := fun x ↦ WithConv.toConv (dm0TangentFunctional (mem_dm0_of_mem_L L hL x))
    map_add' := fun x y ↦ by
      apply WithConv.ofConv_injective
      refine formalMZVZero_deriv_ext (dm0TangentFunctional_mul _)
        (fun u v ↦ by
          change dm0TangentFunctional _ (u * v) + dm0TangentFunctional _ (u * v) =
            goncharovCounit u * (dm0TangentFunctional _ v + dm0TangentFunctional _ v) +
            (dm0TangentFunctional _ u + dm0TangentFunctional _ u) * goncharovCounit v
          rw [dm0TangentFunctional_mul, dm0TangentFunctional_mul]; ring)
        (by
          change dm0TangentFunctional _ 1 = dm0TangentFunctional _ 1 + dm0TangentFunctional _ 1
          simp [dm0TangentFunctional_one])
        (fun w ↦ by
          change dm0TangentFunctional _ _ = dm0TangentFunctional _ _ + dm0TangentFunctional _ _
          simp)
    map_smul' := fun c x ↦ by
      apply WithConv.ofConv_injective
      refine formalMZVZero_deriv_ext (dm0TangentFunctional_mul _)
        (fun u v ↦ by
          change c * dm0TangentFunctional _ (u * v) =
            goncharovCounit u * (c * dm0TangentFunctional _ v) +
            (c * dm0TangentFunctional _ u) * goncharovCounit v
          rw [dm0TangentFunctional_mul]; ring)
        (by
          change dm0TangentFunctional _ 1 = c * dm0TangentFunctional _ 1
          simp [dm0TangentFunctional_one])
        (fun w ↦ by
          change dm0TangentFunctional _ _ = c * dm0TangentFunctional _ _
          simp)
    map_lie' := fun {x y} ↦ by
      apply WithConv.ofConv_injective
      let fx := WithConv.toConv (dm0TangentFunctional (mem_dm0_of_mem_L L hL x))
      let fy := WithConv.toConv (dm0TangentFunctional (mem_dm0_of_mem_L L hL y))
      refine formalMZVZero_deriv_ext (dm0TangentFunctional_mul _)
        (fun u v ↦ by
          change (fx * fy - fy * fx).ofConv (u * v) =
            goncharovCounit u * (fx * fy - fy * fx).ofConv v +
            (fx * fy - fy * fx).ofConv u * goncharovCounit v
          simp only [WithConv.ofConv_sub, LinearMap.sub_apply, fx, fy,
            convMul_deriv_mul hmul _ _ (dm0TangentFunctional_mul _) (dm0TangentFunctional_mul _)]
          ring)
        (by
          have hnil : (1 : FormalMZVZeroAlgebra) =
              formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord [])) := by
            rw [ShuffleAlgebra.ofWord_nil, map_one, map_one]
          change dm0TangentFunctional _ 1 = (fx * fy - fy * fx).ofConv 1
          rw [dm0TangentFunctional_one, hnil]
          simp only [WithConv.ofConv_sub, LinearMap.sub_apply, fx, fy,
            dm0TangentFunctional_convMul hmul]
          simp [(x : IharaLie).coeff_nil, (y : IharaLie).coeff_nil, WordPowerSeries.coeff_mul])
        (fun w ↦ by
          change dm0TangentFunctional (mem_dm0_of_mem_L L hL ⁅x, y⁆) _ = (fx * fy) _ - (fy * fx) _
          rw [dm0TangentFunctional_apply_quot_ofWord, dm0TangentFunctional_convMul hmul,
            dm0TangentFunctional_convMul hmul]
          change (⁅(x : IharaLie), (y : IharaLie)⁆.val).coeff w = _
          rw [IharaLie.val_bracket]
          simp only [WordPowerSeries.coeff_add, WordPowerSeries.coeff_sub]; ring) }

private noncomputable def ueaDualHom
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) :=
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  UniversalEnvelopingAlgebra.lift ℚ (tangentLieHom hmul L hL)

private lemma ueaDualHom_ι
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) (x : L) :
    (ueaDualHom hmul L hL (UniversalEnvelopingAlgebra.ι ℚ x)).ofConv =
      dm0TangentFunctional (mem_dm0_of_mem_L L hL x) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  rw [ueaDualHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private lemma ueaDualHom_apply_one
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    (u : UniversalEnvelopingAlgebra ℚ L) :
    (ueaDualHom hmul L hL u).ofConv 1 = Coalgebra.counit (R := ℚ) u := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι ℚ L with
  | algebraMap q =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      Bialgebra.counit_one, WithConv.ofConv_smul, LinearMap.smul_apply]
    change q * goncharovCounit 1 = q * 1
    rw [map_one]
  | ι x =>
    rw [ueaDualHom_ι, TauCeti.UniversalEnvelopingAlgebra.counit_ι, dm0TangentFunctional_one]
  | mul a b ha hb =>
    rw [map_mul, Bialgebra.counit_mul]
    have h1 : (ueaDualHom hmul L hL a * ueaDualHom hmul L hL b).ofConv 1 =
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ueaDualHom hmul L hL a).ofConv
          (ueaDualHom hmul L hL b).ofConv) (goncharovComulOfClosed hmul 1) := by
      change (ueaDualHom hmul L hL a * ueaDualHom hmul L hL b) 1 = _
      rw [LinearMap.convMul_apply]; rfl
    rw [h1, map_one, Algebra.TensorProduct.one_def, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, WithConv.ofConv_add, LinearMap.add_apply, ha, hb]

private noncomputable def evalTensor
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (a b : FormalMZVZeroAlgebra) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    (WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) ⊗[ℚ] WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ)) →ₗ[ℚ]
      ℚ :=
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  LinearMap.mul' ℚ ℚ ∘ₗ
    TensorProduct.map
      (LinearMap.applyₗ (R := ℚ) a ∘ₗ (WithConv.linearEquiv ℚ _).toLinearMap)
      (LinearMap.applyₗ (R := ℚ) b ∘ₗ (WithConv.linearEquiv ℚ _).toLinearMap)

private lemma ueaDualHom_mul_dual
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    (u : UniversalEnvelopingAlgebra ℚ L)
    (a b : FormalMZVZeroAlgebra) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    (ueaDualHom hmul L hL u).ofConv (a * b) =
      evalTensor hmul a b
        (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap (ueaDualHom hmul L hL).toLinearMap
          (ueaComul L u)) := by
  dsimp only
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι ℚ L generalizing a b with
  | algebraMap q =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one,
      WithConv.ofConv_smul, LinearMap.smul_apply]
    change q * goncharovCounit (a * b) = q * (goncharovCounit a * goncharovCounit b)
    rw [map_mul]
  | ι x =>
    rw [ueaDualHom_ι, ueaComul_ι, map_add, map_add]
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, ueaDualHom_ι, evalTensor,
      LinearMap.comp_apply, LinearEquiv.coe_coe, WithConv.linearEquiv_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.mul'_apply]
    change dm0TangentFunctional _ (a * b) =
      dm0TangentFunctional _ a * goncharovCounit b + goncharovCounit a * dm0TangentFunctional _ b
    rw [dm0TangentFunctional_mul, add_comm]
  | add u v hu hv =>
    rw [map_add, WithConv.ofConv_add, LinearMap.add_apply, map_add, map_add, map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul (ueaDualHom hmul L hL)]
    have hlhs : (ueaDualHom hmul L hL u * ueaDualHom hmul L hL v).ofConv (a * b) =
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ueaDualHom hmul L hL u).ofConv
          (ueaDualHom hmul L hL v).ofConv) (goncharovComulOfClosed hmul (a * b)) := by
      change (ueaDualHom hmul L hL u * ueaDualHom hmul L hL v) (a * b) = _
      rw [LinearMap.convMul_apply]; rfl
    rw [hlhs, map_mul (goncharovComulOfClosed hmul)]
    let U := UniversalEnvelopingAlgebra ℚ L
    let ev (z : FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra) : (U ⊗[ℚ] U) →ₗ[ℚ] ℚ :=
      TensorProduct.lift (LinearMap.mk₂ ℚ
        (fun p q ↦ (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ueaDualHom hmul L hL p).ofConv
          (ueaDualHom hmul L hL q).ofConv) z)
        (fun p₁ p₂ q ↦ by
          rw [map_add, WithConv.ofConv_add, TensorProduct.map_add_left, LinearMap.comp_add,
            LinearMap.add_apply])
        (fun c p q ↦ by
          rw [map_smul, WithConv.ofConv_smul, TensorProduct.map_smul_left, LinearMap.comp_smul,
            LinearMap.smul_apply])
        (fun p q₁ q₂ ↦ by
          rw [map_add, WithConv.ofConv_add, TensorProduct.map_add_right, LinearMap.comp_add,
            LinearMap.add_apply])
        (fun c p q ↦ by
          rw [map_smul, WithConv.ofConv_smul, TensorProduct.map_smul_right, LinearMap.comp_smul,
            LinearMap.smul_apply]))
    have hev_tmul : ∀ z (p q : U), ev z (p ⊗ₜ[ℚ] q) =
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ueaDualHom hmul L hL p).ofConv
          (ueaDualHom hmul L hL q).ofConv) z := fun _ _ _ ↦ rfl
    have heval_tmul : ∀ (x y : FormalMZVZeroAlgebra) (p q : U),
        evalTensor hmul x y (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
          (ueaDualHom hmul L hL).toLinearMap (p ⊗ₜ[ℚ] q)) =
        (ueaDualHom hmul L hL p).ofConv x * (ueaDualHom hmul L hL q).ofConv y := fun _ _ _ _ ↦ rfl
    let Rfun (z₁ z₂ : FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra) (w₁ w₂ : U ⊗[ℚ] U) : ℚ :=
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ev z₁) (ev z₂))
        (TensorProduct.tensorTensorTensorComm ℚ U U U U (w₁ ⊗ₜ[ℚ] w₂))
    have hR_tmul : ∀ z₁ z₂ (u₁ u₂ v₁ v₂ : U),
        Rfun z₁ z₂ (u₁ ⊗ₜ[ℚ] u₂) (v₁ ⊗ₜ[ℚ] v₂) =
          ev z₁ (u₁ ⊗ₜ[ℚ] v₁) * ev z₂ (u₂ ⊗ₜ[ℚ] v₂) := fun _ _ _ _ _ _ ↦ rfl
    have hR_add_w1 : ∀ z₁ z₂ (x₁ x₂ w₂ : U ⊗[ℚ] U),
        Rfun z₁ z₂ (x₁ + x₂) w₂ = Rfun z₁ z₂ x₁ w₂ + Rfun z₁ z₂ x₂ w₂ := fun _ _ _ _ _ ↦ by
      simp only [Rfun, TensorProduct.add_tmul, map_add]
    have hR_add_w2 : ∀ z₁ z₂ (w₁ y₁ y₂ : U ⊗[ℚ] U),
        Rfun z₁ z₂ w₁ (y₁ + y₂) = Rfun z₁ z₂ w₁ y₁ + Rfun z₁ z₂ w₁ y₂ := fun _ _ _ _ _ ↦ by
      simp only [Rfun, TensorProduct.tmul_add, map_add]
    have hR_add_z1 : ∀ z₁ z₁' z₂ (w₁ w₂ : U ⊗[ℚ] U),
        Rfun (z₁ + z₁') z₂ w₁ w₂ = Rfun z₁ z₂ w₁ w₂ + Rfun z₁' z₂ w₁ w₂ := by
      intro z₁ z₁' z₂ w₁ w₂
      induction w₁ using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [hR_add_w1, hR_add_w1, hR_add_w1, hx₁, hx₂]; ring
      | tmul u₁ u₂ =>
        induction w₂ using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [hR_add_w2, hR_add_w2, hR_add_w2, hy₁, hy₂]; ring
        | tmul v₁ v₂ => simp only [hR_tmul, hev_tmul, map_add, add_mul]
    have hR_add_z2 : ∀ z₁ z₂ z₂' (w₁ w₂ : U ⊗[ℚ] U),
        Rfun z₁ (z₂ + z₂') w₁ w₂ = Rfun z₁ z₂ w₁ w₂ + Rfun z₁ z₂' w₁ w₂ := by
      intro z₁ z₂ z₂' w₁ w₂
      induction w₁ using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [hR_add_w1, hR_add_w1, hR_add_w1, hx₁, hx₂]; ring
      | tmul u₁ u₂ =>
        induction w₂ using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [hR_add_w2, hR_add_w2, hR_add_w2, hy₁, hy₂]; ring
        | tmul v₁ v₂ => simp only [hR_tmul, hev_tmul, map_add, mul_add]
    have hR_rhs : ∀ w₁ w₂ : U ⊗[ℚ] U,
        Rfun (goncharovComulOfClosed hmul a) (goncharovComulOfClosed hmul b) w₁ w₂ =
          evalTensor hmul a b
            (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
              (ueaDualHom hmul L hL).toLinearMap (w₁ * w₂)) := by
      intro w₁ w₂
      induction w₁ using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [hR_add_w1, add_mul, map_add, map_add, hx₁, hx₂]
      | tmul u₁ u₂ =>
        induction w₂ using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [hR_add_w2, mul_add, map_add, map_add, hy₁, hy₂]
        | tmul v₁ v₂ =>
          rw [hR_tmul, hev_tmul, hev_tmul, Algebra.TensorProduct.tmul_mul_tmul, heval_tmul,
            map_mul (ueaDualHom hmul L hL), map_mul (ueaDualHom hmul L hL)]
          have hcm : ∀ (p q : U) (z : FormalMZVZeroAlgebra),
              (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ueaDualHom hmul L hL p).ofConv
                (ueaDualHom hmul L hL q).ofConv) (goncharovComulOfClosed hmul z) =
              (ueaDualHom hmul L hL p * ueaDualHom hmul L hL q).ofConv z := fun p q z ↦ by
            change _ = (ueaDualHom hmul L hL p * ueaDualHom hmul L hL q) z
            rw [LinearMap.convMul_apply]; rfl
          rw [hcm, hcm]
    have hR_pure : ∀ (a₁ a₂ b₁ b₂ : FormalMZVZeroAlgebra) (w₁ w₂ : U ⊗[ℚ] U),
        Rfun (a₁ ⊗ₜ[ℚ] a₂) (b₁ ⊗ₜ[ℚ] b₂) w₁ w₂ =
          evalTensor hmul a₁ b₁
            (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
              (ueaDualHom hmul L hL).toLinearMap w₁) *
          evalTensor hmul a₂ b₂
            (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
              (ueaDualHom hmul L hL).toLinearMap w₂) := by
      intro a₁ a₂ b₁ b₂ w₁ w₂
      induction w₁ using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [hR_add_w1, map_add, map_add, add_mul, hx₁, hx₂]
      | tmul u₁ u₂ =>
        induction w₂ using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [hR_add_w2, map_add, map_add, mul_add, hy₁, hy₂]
        | tmul v₁ v₂ =>
          rw [hR_tmul, hev_tmul, hev_tmul, heval_tmul, heval_tmul]
          change ((ueaDualHom hmul L hL u₁).ofConv a₁ * (ueaDualHom hmul L hL v₁).ofConv a₂) *
            ((ueaDualHom hmul L hL u₂).ofConv b₁ * (ueaDualHom hmul L hL v₂).ofConv b₂) = _
          ring
    have hL_eq : ∀ z₁ z₂ : FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra,
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ueaDualHom hmul L hL u).ofConv
          (ueaDualHom hmul L hL v).ofConv) (z₁ * z₂) =
        Rfun z₁ z₂ (ueaComul L u) (ueaComul L v) := by
      intro z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hR_add_z1, hx₁, hx₂]
      | tmul a₁ a₂ =>
        induction z₂ using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hR_add_z2, hy₁, hy₂]
        | tmul b₁ b₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change (ueaDualHom hmul L hL u).ofConv (a₁ * b₁) *
            (ueaDualHom hmul L hL v).ofConv (a₂ * b₂) = _
          rw [hu a₁ b₁, hv a₂ b₂, hR_pure]
    rw [hL_eq, hR_rhs, ← map_mul (ueaComul L)]

private lemma ueaDualHom_weight_vanish
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    {n m : ℕ} (hmn : m ≠ n)
    {u : UniversalEnvelopingAlgebra ℚ L} (hu : u ∈ ueaWeight L n)
    {a : FormalMZVZeroAlgebra} (ha : a ∈ formalMZVZeroWeight m) :
    (ueaDualHom hmul L hL u).ofConv a = 0 := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  have hprod : ∀ l : List (Σ i : ℕ, lieWeight L i),
      ∀ {k : ℕ} {x : FormalMZVZeroAlgebra},
        k ≠ (l.map Sigma.fst).sum → x ∈ formalMZVZeroWeight k →
        (ueaDualHom hmul L hL
          (l.map fun p ↦ UniversalEnvelopingAlgebra.ι ℚ (p.2 : L)).prod).ofConv x = 0 := by
    intro l
    induction l with
    | nil =>
      intro k x hk hx
      simp only [List.map_nil, List.sum_nil] at hk ⊢
      rw [List.prod_nil, map_one]
      change goncharovCounit x = 0
      exact goncharovCounit_eq_zero_of_mem_weight_pos hk hx
    | cons p l ih =>
      intro k x hk hx
      simp only [List.map_cons, List.sum_cons] at hk ⊢
      rw [List.prod_cons, map_mul]
      have hconv : (ueaDualHom hmul L hL (UniversalEnvelopingAlgebra.ι ℚ (p.2 : L)) *
          ueaDualHom hmul L hL (l.map fun q ↦ UniversalEnvelopingAlgebra.ι ℚ (q.2 : L)).prod).ofConv
            x =
          (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
            (dm0TangentFunctional (mem_dm0_of_mem_L L hL (p.2 : L)))
            (ueaDualHom hmul L hL
              (l.map fun q ↦ UniversalEnvelopingAlgebra.ι ℚ (q.2 : L)).prod).ofConv)
            (goncharovComulOfClosed hmul x) := by
        change (ueaDualHom hmul L hL _ * ueaDualHom hmul L hL _) x = _
        rw [LinearMap.convMul_apply, ← ueaDualHom_ι hmul L hL (p.2 : L)]
        rfl
      rw [hconv]
      have hle : formalMZVZeroTensorWeight k ≤
          LinearMap.ker (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
            (dm0TangentFunctional (mem_dm0_of_mem_L L hL (p.2 : L)))
            (ueaDualHom hmul L hL
              (l.map fun q ↦ UniversalEnvelopingAlgebra.ι ℚ (q.2 : L)).prod).ofConv) := by
        rw [formalMZVZeroTensorWeight_le_iff]
        intro q hq x₁ hx₁ x₂ hx₂
        change dm0TangentFunctional (mem_dm0_of_mem_L L hL (p.2 : L)) x₁ *
          (ueaDualHom hmul L hL _).ofConv x₂ = 0
        have hqsum := Finset.mem_antidiagonal.mp hq
        by_cases h1 : q.1 = p.1
        · have h2 : q.2 ≠ (l.map Sigma.fst).sum := by omega
          rw [ih h2 hx₂, mul_zero]
        · have hx1_zero : dm0TangentFunctional (mem_dm0_of_mem_L L hL (p.2 : L)) x₁ = 0 := by
            rcases mem_formalMZVZeroWeight_iff.mp hx₁ with ⟨y, hy, rfl⟩
            rcases mem_formalMZVWeight_iff.mp hy with ⟨s, hs, rfl⟩
            rw [ShuffleAlgebra.eq_sum_support s, map_sum, map_sum, map_sum]
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hwlen : w.length = q.1 := hs w hw
            rw [map_smul, map_smul, map_smul, dm0TangentFunctional_apply_quot_ofWord]
            have hzero : ((p.2 : L) : IharaLie).val.coeff w = 0 := p.2.2 w (by omega)
            rw [hzero, smul_zero]
          rw [hx1_zero, zero_mul]
      exact hle (goncharovComulOfClosed_mem_tensorWeight hmul hx)
  induction hu using Submodule.span_induction with
  | mem a' h =>
    rcases h with ⟨l, rfl, rfl⟩
    exact hprod l hmn ha
  | zero => rw [map_zero]; rfl
  | add u₁ u₂ _ _ h1 h2 =>
    rw [map_add, WithConv.ofConv_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul c u₁ _ h1 =>
    rw [map_smul, WithConv.ofConv_smul, LinearMap.smul_apply, h1, smul_zero]

private lemma comul_sub_prim_mem_map₂_pbwFiltration {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (n : ℕ) {u : UniversalEnvelopingAlgebra ℚ M}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℚ M (n + 1)) :
    Coalgebra.comul (R := ℚ) u - u ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] u ∈
      Submodule.map₂ (TensorProduct.mk ℚ _ _)
        (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℚ M n)
        (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℚ M n) := by
  let P := TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℚ M
  have hmul : ∀ {i₁ j₁ i₂ j₂ : ℕ} {a b : UniversalEnvelopingAlgebra ℚ M}
      {t : UniversalEnvelopingAlgebra ℚ M ⊗[ℚ] UniversalEnvelopingAlgebra ℚ M},
      a ∈ P i₁ → b ∈ P j₁ → t ∈ Submodule.map₂ (TensorProduct.mk ℚ _ _) (P i₂) (P j₂) →
      (a ⊗ₜ[ℚ] b) * t ∈ Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (i₁ + i₂)) (P (j₁ + j₂)) := by
    intro i₁ j₁ i₂ j₂ a b t ha hb ht
    have hle : Submodule.map₂ (TensorProduct.mk ℚ _ _) (P i₂) (P j₂) ≤
        (Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (i₁ + i₂)) (P (j₁ + j₂))).comap
          (LinearMap.mulLeft ℚ (a ⊗ₜ[ℚ] b)) := by
      rw [Submodule.map₂_le]
      intro x hx y hy
      change (a ⊗ₜ[ℚ] b) * (x ⊗ₜ[ℚ] y) ∈
        Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (i₁ + i₂)) (P (j₁ + j₂))
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _)
        (TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration ℚ M ha hx)
        (TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration ℚ M hb hy)
    exact hle ht
  have hlist : ∀ l : List M,
      Coalgebra.comul (R := ℚ) (l.map ⇑(UniversalEnvelopingAlgebra.ι ℚ)).prod -
        (l.map ⇑(UniversalEnvelopingAlgebra.ι ℚ)).prod ⊗ₜ[ℚ] 1 -
        1 ⊗ₜ[ℚ] (l.map ⇑(UniversalEnvelopingAlgebra.ι ℚ)).prod ∈
      Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (l.length - 1)) (P (l.length - 1)) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.zero_sub, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, sub_self, zero_sub]
      exact Submodule.neg_mem _ (Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _)
        (TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration ℚ M 0)
        (TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration ℚ M 0))
    | cons x l ih =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.length_singleton, Nat.sub_self, TauCeti.UniversalEnvelopingAlgebra.comul_ι]
        have hz : UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] (1 : UniversalEnvelopingAlgebra ℚ M) +
            (1 : UniversalEnvelopingAlgebra ℚ M) ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x -
            UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 -
            1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x = 0 := by abel
        rw [hz]
        exact Submodule.zero_mem _
      | cons y l' =>
        set a := ((y :: l').map ⇑(UniversalEnvelopingAlgebra.ι ℚ)).prod
        set r := Coalgebra.comul (R := ℚ) a - a ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] a
        have hlen : (x :: y :: l').length - 1 = (y :: l').length := by simp
        have hcomul_eq : Coalgebra.comul (R := ℚ) (UniversalEnvelopingAlgebra.ι ℚ x * a) -
            (UniversalEnvelopingAlgebra.ι ℚ x * a) ⊗ₜ[ℚ] 1 -
            1 ⊗ₜ[ℚ] (UniversalEnvelopingAlgebra.ι ℚ x * a) =
            UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] a + a ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x +
              (UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] 1) * r +
              (1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x) * r := by
          have ha_comul : Coalgebra.comul (R := ℚ) a = a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] a + r := by
            simp only [r]; abel
          rw [Bialgebra.comul_mul, TauCeti.UniversalEnvelopingAlgebra.comul_ι, ha_comul]
          simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          abel
        simp only [List.map_cons, List.prod_cons, hlen]
        change Coalgebra.comul (R := ℚ) (UniversalEnvelopingAlgebra.ι ℚ x * a) -
            (UniversalEnvelopingAlgebra.ι ℚ x * a) ⊗ₜ[ℚ] 1 -
            1 ⊗ₜ[ℚ] (UniversalEnvelopingAlgebra.ι ℚ x * a) ∈ _
        rw [hcomul_eq]
        have hx1 : UniversalEnvelopingAlgebra.ι ℚ x ∈ P 1 :=
          TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℚ M x
        have hxlen : UniversalEnvelopingAlgebra.ι ℚ x ∈ P (y :: l').length :=
          TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M (by simp : 1 ≤ (y :: l').length)
            hx1
        have ha_mem : a ∈ P (y :: l').length :=
          TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration ℚ M le_rfl
        have h1 : UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] a ∈
            Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (y :: l').length) (P (y :: l').length) :=
          Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _) hxlen ha_mem
        have h2 : a ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x ∈
            Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (y :: l').length) (P (y :: l').length) :=
          Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _) ha_mem hxlen
        have h3 : (UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] 1) * r ∈
            Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (y :: l').length) (P (y :: l').length) := by
          have hm := hmul hx1 (TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration ℚ M 0) ih
          have hle1 : P (1 + ((y :: l').length - 1)) ≤ P (y :: l').length :=
            TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M (by simp; omega)
          have hle2 : P (0 + ((y :: l').length - 1)) ≤ P (y :: l').length :=
            TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M (by simp)
          exact Submodule.map₂_le_map₂ hle1 hle2 hm
        have h4 : (1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x) * r ∈
            Submodule.map₂ (TensorProduct.mk ℚ _ _) (P (y :: l').length) (P (y :: l').length) := by
          have hm := hmul (TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration ℚ M 0) hx1 ih
          have hle1 : P (0 + ((y :: l').length - 1)) ≤ P (y :: l').length :=
            TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M (by simp)
          have hle2 : P (1 + ((y :: l').length - 1)) ≤ P (y :: l').length :=
            TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M (by simp; omega)
          exact Submodule.map₂_le_map₂ hle1 hle2 hm
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  let f : UniversalEnvelopingAlgebra ℚ M →ₗ[ℚ]
      UniversalEnvelopingAlgebra ℚ M ⊗[ℚ] UniversalEnvelopingAlgebra ℚ M :=
    Coalgebra.comul (R := ℚ) -
      (TensorProduct.mk ℚ _ _).flip 1 -
      TensorProduct.mk ℚ _ _ 1
  have hle : P (n + 1) ≤ (Submodule.map₂ (TensorProduct.mk ℚ _ _) (P n) (P n)).comap f := by
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff]
    intro l hl
    have hsub := hlist l
    have hle' : l.length - 1 ≤ n := by omega
    exact Submodule.map₂_le_map₂
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M hle')
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ M hle') hsub
  exact hle hu

private lemma dm0Submodule_homogeneous_proj {f : IharaLie} (hf : f ∈ dm0Submodule) (k : ℕ) :
    (⟨⟨fun w ↦ if w.length = k then f.val.coeff w else 0⟩, by
      by_cases hk : k = 0
      · subst hk; simp [f.coeff_nil]
      · simp [Ne.symm hk]⟩ : IharaLie) ∈ dm0Submodule := by
  let fk : IharaLie :=
    ⟨⟨fun w ↦ if w.length = k then f.val.coeff w else 0⟩, by
      by_cases hk : k = 0
      · subst hk; simp [f.coeff_nil]
      · simp [Ne.symm hk]⟩
  change fk ∈ dm0Submodule
  have h1 : fk.val.coeff [.x] = 0 := by
    change (if ([.x] : List HoffmanLetter).length = k then f.val.coeff [.x] else 0) = 0
    simp [hf.1]
  have h2 : fk.val.coeff [.y] = 0 := by
    change (if ([.y] : List HoffmanLetter).length = k then f.val.coeff [.y] else 0) = 0
    simp [hf.2.1]
  have h3 : fk.val.coeff [.x, .y] = 0 := by
    change (if ([.x, .y] : List HoffmanLetter).length = k then f.val.coeff [.x, .y] else 0) = 0
    simp [hf.2.2.1]
  have hsh : IsShufflePrimitive fk.val := by
    intro u v hu hv
    rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map]
    have hmap_eq : ∀ s : DoubleShuffleSeries ℚ,
        (List.map (shufflePairing s ∘ ShuffleAlgebra.ofWord) (listShuffle u v)) =
          (listShuffle u v).map (fun w ↦ s.coeff w) := fun s ↦
      List.map_congr_left fun w _ ↦ by simp
    rw [hmap_eq]
    by_cases hlen : u.length + v.length = k
    · have hshf := hf.2.2.2.1 u v hu hv
      rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map, hmap_eq] at hshf
      have h1' : (listShuffle u v).map (fun w ↦ fk.val.coeff w) =
          (listShuffle u v).map (fun w ↦ f.val.coeff w) :=
        List.map_congr_left fun w hw ↦ by
          have hwlen : w.length = k := by rw [length_mem_listShuffle hw, hlen]
          simp [fk, hwlen]
      rw [h1']; exact hshf
    · refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      have hwlen : w.length ≠ k := by rw [length_mem_listShuffle hw]; exact hlen
      simp [fk, hwlen]
  have hst : IsStufflePrimitive (projY fk.val + linCorr fk.val) := by
    have hrep_wt : ∀ {u : List ℕ+}, u = List.replicate u.length 1 ∧ 2 ≤ u.length →
        (wordYToX [Nat.toPNat' u.length]).length = wordWeightY u := fun {u} hrep ↦ by
      have h1 : (wordYToX [Nat.toPNat' u.length]).length = u.length := by
        rw [length_wordYToX, wordWeightY_cons, wordWeightY_nil, add_zero]
        simp [Nat.toPNat', show 1 ≤ u.length by omega]
      have hrep_one : ∀ m : ℕ, wordWeightY (List.replicate m (1 : ℕ+)) = m := fun m ↦ by
        induction m with
        | zero => exact wordWeightY_nil
        | succ m ih => rw [List.replicate_succ, wordWeightY_cons, ih]; exact Nat.add_comm 1 m
      have h2 : wordWeightY u = u.length := by conv_lhs => rw [hrep.1]; exact hrep_one u.length
      omega
    have hcoeff : ∀ u : List ℕ+, (projY fk.val + linCorr fk.val).coeff u =
        if wordWeightY u = k then (projY f.val + linCorr f.val).coeff u else 0 := by
      intro u
      change (projY fk.val).coeff u + (corrLogSeries fk.val).coeff u =
        if wordWeightY u = k then (projY f.val).coeff u + (corrLogSeries f.val).coeff u else 0
      simp only [coeff_projY, coeff_corrLogSeries, smul_eq_mul]
      have hlen_y : (wordYToX u).length = wordWeightY u := length_wordYToX u
      by_cases hu : wordWeightY u = k
      · simp only [hu, ite_true, fk, hlen_y]
        by_cases hrep : u = List.replicate u.length 1 ∧ 2 ≤ u.length
        · rw [ite_eq_left hrep, ite_eq_left hrep, ite_eq_left ((hrep_wt hrep).trans hu)]
        · rw [ite_eq_right hrep, ite_eq_right hrep]
      · simp only [hu, ite_false, fk, hlen_y]
        by_cases hrep : u = List.replicate u.length 1 ∧ 2 ≤ u.length
        · have hne : (wordYToX [Nat.toPNat' u.length]).length ≠ k := by
            rw [hrep_wt hrep]; exact hu
          rw [ite_eq_left hrep, ite_eq_right hne, mul_zero, add_zero]
        · rw [ite_eq_right hrep, add_zero]
    intro u v hu hv
    rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map]
    have hmap_eq : ∀ s : WordPowerSeries ℕ+ ℚ,
        (List.map (stufflePairing s ∘ StuffleAlgebra.ofWord) (indexStuffle u v)) =
          (indexStuffle u v).map (fun w ↦ s.coeff w) := fun s ↦
      List.map_congr_left fun w _ ↦ by simp
    rw [hmap_eq]
    by_cases hwt : wordWeightY u + wordWeightY v = k
    · have hstf := hf.2.2.2.2 u v hu hv
      rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map, hmap_eq] at hstf
      have hmap : (indexStuffle u v).map (fun w ↦ (projY fk.val + linCorr fk.val).coeff w) =
          (indexStuffle u v).map (fun w ↦ (projY f.val + linCorr f.val).coeff w) :=
        List.map_congr_left fun w hw ↦ by
          rw [hcoeff w, ite_eq_left (by rw [wordWeightY_mem_indexStuffle hw, hwt])]
      rw [hmap]; exact hstf
    · refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      rw [hcoeff w, ite_eq_right (by rw [wordWeightY_mem_indexStuffle hw]; exact hwt)]
  exact ⟨h1, h2, h3, hsh, hst⟩

private lemma ueaDualHom_injective
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    Function.Injective (ueaDualHom hmul L hL) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  let Φ := ueaDualHom hmul L hL
  let P := TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℚ L
  have hinj_filt : ∀ n ≥ 1, ∀ u ∈ P n, Φ u = 0 → u = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro u hu hΦu
      dsimp only [P] at hu
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_one] at hu
      rcases Submodule.mem_sup.mp hu with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
      rcases Submodule.mem_one.mp hu₀ with ⟨q, rfl⟩
      rcases LinearMap.mem_range.mp hu₁ with ⟨x, rfl⟩
      change Φ (algebraMap ℚ _ q + UniversalEnvelopingAlgebra.ι ℚ x) = 0 at hΦu
      change algebraMap ℚ _ q + UniversalEnvelopingAlgebra.ι ℚ x = 0
      have hq : q = 0 := by
        have h1 := congrArg (fun φ ↦ φ.ofConv 1) hΦu
        rw [ueaDualHom_apply_one, map_add, Algebra.algebraMap_eq_smul_one, map_smul,
          Bialgebra.counit_one, TauCeti.UniversalEnvelopingAlgebra.counit_ι, add_zero,
          smul_eq_mul, mul_one] at h1
        exact h1
      subst hq
      rw [map_zero, zero_add] at hΦu ⊢
      have hx0 : x = 0 := by
        apply Subtype.ext
        apply IharaLie.ext
        ext w
        have hw := congrArg (fun φ ↦
          φ.ofConv (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) hΦu
        change (ueaDualHom hmul L hL (UniversalEnvelopingAlgebra.ι ℚ x)).ofConv _ = 0 at hw
        rw [ueaDualHom_ι, dm0TangentFunctional_apply_quot_ofWord] at hw
        exact hw
      rw [hx0, map_zero]
    | succ n hn ih =>
      intro u hu hΦu
      set r := Coalgebra.comul (R := ℚ) u - u ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] u
      have hr_mem : r ∈ Submodule.map₂ (TensorProduct.mk ℚ _ _) (P n) (P n) :=
        comul_sub_prim_mem_map₂_pbwFiltration n hu
      have hr_zero : r = 0 := by
        have hmap_eval : ∀ a b : FormalMZVZeroAlgebra,
            evalTensor hmul a b
              (TensorProduct.map Φ.toLinearMap Φ.toLinearMap r) = 0 := fun a b ↦ by
          simp only [r, map_sub, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hΦu,
            TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero]
          have hmul_u := ueaDualHom_mul_dual hmul L hL u a b
          change evalTensor hmul a b
              (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
                (ueaDualHom hmul L hL).toLinearMap (ueaComul L u)) = 0
          rw [← hmul_u]
          change (Φ u).ofConv (a * b) = 0
          rw [hΦu]; rfl
        let bP := Module.Basis.ofVectorSpace ℚ (P n)
        have hfin : ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex ℚ (P n)))
            (v : Module.Basis.ofVectorSpaceIndex ℚ (P n) → P n),
            r = ∑ i ∈ s, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
              (v i : UniversalEnvelopingAlgebra ℚ L) := by
          let S : Submodule ℚ
              (UniversalEnvelopingAlgebra ℚ L ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L) :=
            Submodule.span ℚ
              { t | ∃ (i : Module.Basis.ofVectorSpaceIndex ℚ (P n)) (y : P n),
                t = (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                  (y : UniversalEnvelopingAlgebra ℚ L) }
          have hle : Submodule.map₂ (TensorProduct.mk ℚ _ _) (P n) (P n) ≤ S := by
            rw [Submodule.map₂_le]
            intro x hx y hy
            have hx_eq : x = ∑ i ∈ (bP.repr ⟨x, hx⟩).support,
                (bP.repr ⟨x, hx⟩ i) • (bP i : UniversalEnvelopingAlgebra ℚ L) := by
              have h := congrArg Subtype.val (bP.linearCombination_repr ⟨x, hx⟩).symm
              simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
                Submodule.coe_smul] using h
            change x ⊗ₜ[ℚ] y ∈ S
            rw [hx_eq, TensorProduct.sum_tmul]
            refine Submodule.sum_mem _ fun i _ ↦ ?_
            rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨y, hy⟩, rfl⟩)
          have hmem : r ∈ S := hle hr_mem
          classical
          refine Submodule.span_induction
            (p := fun t _ ↦ ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex ℚ (P n)))
              (v : Module.Basis.ofVectorSpaceIndex ℚ (P n) → P n),
              t = ∑ i ∈ s, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                (v i : UniversalEnvelopingAlgebra ℚ L)) ?_ ?_ ?_ ?_ hmem
          · rintro t ⟨i, y, rfl⟩
            exact ⟨{i}, fun j ↦ if j = i then y else 0, by simp⟩
          · exact ⟨∅, fun _ ↦ 0, by simp⟩
          · rintro x y _ _ ⟨s₁, v₁, rfl⟩ ⟨s₂, v₂, rfl⟩
            refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then v₁ i else 0) + (if i ∈ s₂ then v₂ i else 0),
              ?_⟩
            have h1 : ∑ i ∈ s₁ ∪ s₂, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                ((if i ∈ s₁ then v₁ i else 0 : P n) : UniversalEnvelopingAlgebra ℚ L) =
                ∑ i ∈ s₁, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                  (v₁ i : UniversalEnvelopingAlgebra ℚ L) := by
              symm
              calc ∑ i ∈ s₁, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                    (v₁ i : UniversalEnvelopingAlgebra ℚ L)
                  = ∑ i ∈ s₁, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                      ((if i ∈ s₁ then v₁ i else 0 : P n) : UniversalEnvelopingAlgebra ℚ L) :=
                    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
                _ = _ := Finset.sum_subset Finset.subset_union_left fun i _ hnot ↦ by simp [hnot]
            have h2 : ∑ i ∈ s₁ ∪ s₂, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                ((if i ∈ s₂ then v₂ i else 0 : P n) : UniversalEnvelopingAlgebra ℚ L) =
                ∑ i ∈ s₂, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                  (v₂ i : UniversalEnvelopingAlgebra ℚ L) := by
              symm
              calc ∑ i ∈ s₂, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                    (v₂ i : UniversalEnvelopingAlgebra ℚ L)
                  = ∑ i ∈ s₂, (bP i : UniversalEnvelopingAlgebra ℚ L) ⊗ₜ[ℚ]
                      ((if i ∈ s₂ then v₂ i else 0 : P n) : UniversalEnvelopingAlgebra ℚ L) :=
                    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
                _ = _ := Finset.sum_subset Finset.subset_union_right fun i _ hnot ↦ by simp [hnot]
            rw [← h1, ← h2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Submodule.coe_add, TensorProduct.tmul_add]
          · rintro c x _ ⟨s, v, rfl⟩
            refine ⟨s, fun i ↦ c • v i, ?_⟩
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Submodule.coe_smul, TensorProduct.tmul_smul]
        rcases hfin with ⟨s, v, hr_eq⟩
        have hv_zero : ∀ i ∈ s, v i = 0 := by
          intro i hi
          have hlin_ind : LinearIndependent ℚ
              (fun j : s ↦ (Φ (bP j : UniversalEnvelopingAlgebra ℚ L)).ofConv) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hsum_zero : Φ (∑ j : s, g j • (bP j : UniversalEnvelopingAlgebra ℚ L)) = 0 := by
              apply WithConv.ofConv_injective
              rw [map_sum, WithConv.ofConv_sum, WithConv.ofConv_zero]
              refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
              rw [map_smul, WithConv.ofConv_smul]
            have hmemP : (∑ j : s, g j • (bP j : UniversalEnvelopingAlgebra ℚ L)) ∈ P n :=
              Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bP j).2
            have hzero := ih _ hmemP hsum_zero
            have hsub0 : (∑ j : s, g j • bP j) = 0 := by
              apply Subtype.ext
              rw [Submodule.coe_sum, Submodule.coe_zero]
              simpa only [Submodule.coe_smul] using hzero
            exact Fintype.linearIndependent_iff.mp (bP.linearIndependent.comp Subtype.val
              Subtype.val_injective) g hsub0
          have hΦv : (Φ (v i : UniversalEnvelopingAlgebra ℚ L)).ofConv = 0 := by
            refine LinearMap.ext fun b ↦ ?_
            have hsum_a : ∑ j : s,
                ((Φ (v j : UniversalEnvelopingAlgebra ℚ L)).ofConv b) •
                  (Φ (bP j : UniversalEnvelopingAlgebra ℚ L)).ofConv = 0 := by
              refine LinearMap.ext fun a ↦ ?_
              have hev := hmap_eval a b
              rw [hr_eq, map_sum, map_sum] at hev
              simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, evalTensor,
                LinearMap.comp_apply, LinearEquiv.coe_coe, WithConv.linearEquiv_apply,
                LinearMap.applyₗ_apply_apply, LinearMap.mul'_apply] at hev
              simp only [LinearMap.sum_apply, LinearMap.smul_apply,
                smul_eq_mul, LinearMap.zero_apply]
              rw [← Finset.sum_coe_sort s] at hev
              rw [← hev]
              exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            exact Fintype.linearIndependent_iff.mp hlin_ind _ hsum_a ⟨i, hi⟩
          exact Subtype.ext (ih (v i).1 (v i).2 (WithConv.ofConv_injective hΦv))
        rw [hr_eq]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [hv_zero i hi]; simp
      have hprim : Bialgebra.IsPrimitiveElem ℚ u := by
        refine ⟨?_, ?_⟩
        · rw [← ueaDualHom_apply_one hmul L hL, hΦu]; rfl
        · dsimp only [r] at hr_zero
          rw [sub_sub, add_comm (u ⊗ₜ[ℚ] 1)] at hr_zero
          exact sub_eq_zero.mp hr_zero
      rcases (UniversalEnvelopingAlgebra.isPrimitiveElem_iff_mem_range_ι u).mp hprim with ⟨x, rfl⟩
      have hx_mem : UniversalEnvelopingAlgebra.ι ℚ x ∈ P n :=
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ L hn
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℚ L x)
      exact ih _ hx_mem hΦu
  intro u v huv
  have hdiff : Φ (u - v) = 0 := by rw [map_sub, huv, sub_self]
  rcases TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration ℚ L (u - v) with ⟨k, hk⟩
  have hk1 : u - v ∈ P (max k 1) :=
    TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℚ L (le_max_left k 1) hk
  exact sub_eq_zero.mp (hinj_filt (max k 1) (le_max_right k 1) (u - v) hk1 hdiff)

private noncomputable def ueaWeightPairing
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) (n : ℕ) :
    ueaWeight L n →ₗ[ℚ] Module.Dual ℚ (formalMZVZeroWeight n) where
  toFun u := ((ueaDualHom hmul L hL u.1).ofConv).comp (formalMZVZeroWeight n).subtype
  map_add' u v := by
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    refine LinearMap.ext fun a ↦ ?_
    change (ueaDualHom hmul L hL (u.1 + v.1)).ofConv a.1 =
      (ueaDualHom hmul L hL u.1).ofConv a.1 + (ueaDualHom hmul L hL v.1).ofConv a.1
    rw [map_add, WithConv.ofConv_add, LinearMap.add_apply]
  map_smul' c u := by
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    refine LinearMap.ext fun a ↦ ?_
    change (ueaDualHom hmul L hL (c • u.1)).ofConv a.1 =
      c * (ueaDualHom hmul L hL u.1).ofConv a.1
    rw [map_smul, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma ueaWeightPairing_injective
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) (n : ℕ) :
    Function.Injective (ueaWeightPairing hmul L hL n) := by
  intro u v huv
  apply Subtype.ext
  apply ueaDualHom_injective hmul L hL
  apply WithConv.ofConv_injective
  have hle : (⊤ : Submodule ℚ FormalMZVZeroAlgebra) ≤
      LinearMap.eqLocus (ueaDualHom hmul L hL u.1).ofConv (ueaDualHom hmul L hL v.1).ofConv := by
    rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top formalMZVZeroWeight).mp
      (DirectSum.Decomposition.isInternal formalMZVZeroWeight)).2, iSup_le_iff]
    intro m a ha
    change (ueaDualHom hmul L hL u.1).ofConv a = (ueaDualHom hmul L hL v.1).ofConv a
    by_cases hmn : m = n
    · subst hmn
      exact LinearMap.congr_fun huv ⟨a, ha⟩
    · rw [ueaDualHom_weight_vanish hmul L hL hmn u.2 ha,
        ueaDualHom_weight_vanish hmul L hL hmn v.2 ha]
  exact LinearMap.ext fun a ↦ hle Submodule.mem_top

private lemma ueaDualHom_ueaWeightProj_eq_on_weight
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) {n : ℕ}
    (u : ueaGradedSpan L) {a : FormalMZVZeroAlgebra} (ha : a ∈ formalMZVZeroWeight n) :
    (ueaDualHom hmul L hL (ueaWeightProj L n u).1).ofConv a =
      (ueaDualHom hmul L hL u.1).ofConv a := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  have hle : (⊤ : Submodule ℚ (ueaGradedSpan L)) ≤
      LinearMap.eqLocus
        (((LinearMap.applyₗ (R := ℚ) a).comp (WithConv.linearEquiv ℚ _).toLinearMap).comp
          (((ueaDualHom hmul L hL).toLinearMap.comp (ueaWeight L n).subtype).comp
            (ueaWeightProj L n)))
        (((LinearMap.applyₗ (R := ℚ) a).comp (WithConv.linearEquiv ℚ _).toLinearMap).comp
          ((ueaDualHom hmul L hL).toLinearMap.comp (ueaGradedSpan L).subtype)) := by
    rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (ueaGradedPiece L)).mp (isInternal_ueaGradedPiece L)).2, iSup_le_iff]
    intro k z hz
    have hz' : z.1 ∈ ueaWeight L k := hz
    change (ueaDualHom hmul L hL (ueaWeightProj L n z).1).ofConv a =
      (ueaDualHom hmul L hL z.1).ofConv a
    have hproj := ueaWeightProj_apply_of_mem L (n := n) (k := k) ⟨z.1, hz'⟩
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_left rfl] at hproj
      change (ueaDualHom hmul L hL (ueaWeightProj L k ⟨z.1, _⟩).1).ofConv a = _
      rw [hproj]
    · rw [ite_eq_right hkn] at hproj
      change (ueaDualHom hmul L hL (ueaWeightProj L n ⟨z.1, _⟩).1).ofConv a = _
      rw [hproj, map_zero]
      change 0 = (ueaDualHom hmul L hL z.1).ofConv a
      rw [ueaDualHom_weight_vanish hmul L hL (Ne.symm hkn) hz' ha]
  exact hle Submodule.mem_top

private lemma ueaWeightPairing_surjective
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) (n : ℕ) :
    Function.Surjective (ueaWeightPairing hmul L hL n) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  let W : Submodule ℚ FormalMZVZeroAlgebra := ⨆ m ≤ n, formalMZVZeroWeight m
  have hW_mem : ∀ {m : ℕ}, m ≤ n → formalMZVZeroWeight m ≤ W := fun {m} hm ↦
    le_iSup₂ (f := fun m (_ : m ≤ n) ↦ formalMZVZeroWeight m) m hm
  have hW_fin : Module.Finite ℚ W := by
    have hfin_le : ∀ N : ℕ,
        Module.Finite ℚ ↥(⨆ m ≤ N, formalMZVZeroWeight m : Submodule ℚ FormalMZVZeroAlgebra) := by
      intro N
      induction N with
      | zero =>
        have hEq : (⨆ m ≤ 0, formalMZVZeroWeight m) = formalMZVZeroWeight 0 := by
          apply le_antisymm
          · refine iSup₂_le fun m hm ↦ ?_
            have : m = 0 := Nat.eq_zero_of_le_zero hm
            subst this; exact le_rfl
          · exact le_iSup₂ (f := fun m (_ : m ≤ 0) ↦ formalMZVZeroWeight m) 0 le_rfl
        rw [hEq]
        exact finite_formalMZVZeroWeight 0
      | succ N ih =>
        have hEq : (⨆ m ≤ N + 1, formalMZVZeroWeight m) =
            (⨆ m ≤ N, formalMZVZeroWeight m) ⊔ formalMZVZeroWeight (N + 1) := by
          apply le_antisymm
          · refine iSup₂_le fun m hm ↦ ?_
            rcases Nat.le_succ_iff.mp hm with hle | rfl
            · exact le_sup_of_le_left
                (le_iSup₂ (f := fun k (_ : k ≤ N) ↦ formalMZVZeroWeight k) m hle)
            · exact le_sup_right
          · refine sup_le (iSup₂_le fun m hm ↦ ?_)
              (le_iSup₂ (f := fun k (_ : k ≤ N + 1) ↦ formalMZVZeroWeight k) (N + 1) le_rfl)
            exact le_iSup₂ (f := fun k (_ : k ≤ N + 1) ↦ formalMZVZeroWeight k) m
              (Nat.le_succ_of_le hm)
        rw [hEq]
        let A := ⨆ m ≤ N, formalMZVZeroWeight m
        let B := formalMZVZeroWeight (N + 1)
        let _ : Module.Finite ℚ A := ih
        let _ : Module.Finite ℚ B := finite_formalMZVZeroWeight (N + 1)
        let f : A × B →ₗ[ℚ] (A ⊔ B : Submodule ℚ FormalMZVZeroAlgebra) :=
          { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
            map_add' := fun p q ↦ Subtype.ext (by simp [add_add_add_comm])
            map_smul' := fun c p ↦ Subtype.ext (by simp [smul_add]) }
        refine Module.Finite.of_surjective f fun x ↦ ?_
        rcases Submodule.mem_sup.mp x.2 with ⟨a, ha, b, hb, hab⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
    exact hfin_le n
  let projLe : FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra :=
    ∑ m ∈ Finset.range (n + 1), formalMZVZeroWeightProj m
  have hprojLe_mem : ∀ x, projLe x ∈ W := fun x ↦ by
    simp only [projLe, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun m hm ↦
      hW_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (formalMZVZeroWeightProj_mem m x)
  have hprojLe_on_W : ∀ x ∈ W, projLe x = x := by
    intro x hx
    have hle : W ≤ LinearMap.eqLocus projLe LinearMap.id := by
      refine iSup₂_le fun m hm a ha ↦ ?_
      change projLe a = a
      simp only [projLe, LinearMap.sum_apply]
      rw [Finset.sum_eq_single m]
      · exact formalMZVZeroWeightProj_of_mem_same ha
      · intro k _ hkm
        exact formalMZVZeroWeightProj_of_mem_ne (Ne.symm hkm) ha
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    exact hle hx
  have hprojLe_vanish : ∀ {m : ℕ}, n < m → ∀ x ∈ formalMZVZeroWeight m, projLe x = 0 := by
    intro m hm x hx
    simp only [projLe, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : m ≠ k := by have := Finset.mem_range.mp hk; omega
    exact formalMZVZeroWeightProj_of_mem_ne hkm hx
  let projLeW : FormalMZVZeroAlgebra →ₗ[ℚ] W :=
    projLe.codRestrict W hprojLe_mem
  have hderiv_lift : ∀ (η : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ),
      (∀ m, n < m → ∀ x ∈ formalMZVZeroWeight m, η x = 0) →
      ∃ u ∈ ueaGradedSpan L, (ueaDualHom hmul L hL u).ofConv = η.comp (eulerianIdemp hmul) := by
    intro η hη
    let δ : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ := η.comp (eulerianIdemp hmul)
    have hδ_mul : ∀ a b, δ (a * b) = goncharovCounit a * δ b + δ a * goncharovCounit b := by
      intro a b
      simp only [δ, LinearMap.comp_apply, eulerianIdemp_mul, map_add]
      have hsmul : ∀ (x : FormalMZVZeroAlgebra) (q : ℚ),
          x * algebraMap ℚ FormalMZVZeroAlgebra q = q • x := fun x q ↦ by
        rw [Algebra.smul_def, mul_comm]
      have hsmul' : ∀ (q : ℚ) (x : FormalMZVZeroAlgebra),
          algebraMap ℚ FormalMZVZeroAlgebra q * x = q • x := fun q x ↦ by
        rw [Algebra.smul_def]
      rw [hsmul, hsmul', map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hδ_one : δ 1 = 0 := by
      have h := hδ_mul 1 1
      rw [one_mul, map_one goncharovCounit, one_mul, mul_one] at h
      linarith
    let α : FormalMZVZeroAlgebra →ₐ[ℚ] DualPair :=
      { toFun := fun a ↦
          algebraMap ℚ DualPair (goncharovCounit a) + algebraMap ℚ DualPair (δ a) * DualPair.eps1
        map_one' := by
          rw [map_one goncharovCounit, hδ_one, map_one, map_zero, zero_mul, add_zero]
        map_mul' := fun a b ↦ by
          rw [map_mul goncharovCounit, hδ_mul, map_mul, map_add, map_mul, map_mul]
          have hsq : DualPair.eps1 * DualPair.eps1 = 0 := DualPair.eps1_mul_eps1
          calc algebraMap ℚ DualPair (goncharovCounit a) *
                algebraMap ℚ DualPair (goncharovCounit b) +
                (algebraMap ℚ DualPair (goncharovCounit a) * algebraMap ℚ DualPair (δ b) +
                  algebraMap ℚ DualPair (δ a) * algebraMap ℚ DualPair (goncharovCounit b)) *
                  DualPair.eps1
            _ = (algebraMap ℚ DualPair (goncharovCounit a) +
                  algebraMap ℚ DualPair (δ a) * DualPair.eps1) *
                (algebraMap ℚ DualPair (goncharovCounit b) +
                  algebraMap ℚ DualPair (δ b) * DualPair.eps1) -
                algebraMap ℚ DualPair (δ a) * algebraMap ℚ DualPair (δ b) *
                  (DualPair.eps1 * DualPair.eps1) := by ring
            _ = _ := by rw [hsq, mul_zero, sub_zero]
        map_zero' := by simp
        map_add' := fun a b ↦ by simp only [map_add]; ring
        commutes' := fun q ↦ by
          have hq1 : goncharovCounit (algebraMap ℚ FormalMZVZeroAlgebra q) = q := by
            rw [AlgHom.commutes]; rfl
          have hq2 : δ (algebraMap ℚ FormalMZVZeroAlgebra q) = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ_one, smul_zero]
          rw [hq1, hq2, map_zero, zero_mul, add_zero] }
    let fSeries : DoubleShuffleSeries ℚ :=
      ⟨fun w ↦ δ (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))⟩
    have hf0 : fSeries.coeff [] = 0 := by
      change δ (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord []))) = 0
      rw [ShuffleAlgebra.ofWord_nil, map_one, map_one, hδ_one]
    let f : IharaLie := ⟨fSeries, hf0⟩
    have hseries : ((dmZeroEquivAlgHom DualPair).symm α).1 = expEps DualPair.eps1 f.val := by
      ext w
      rw [dmZeroEquivAlgHom_symm_apply_coe, WordPowerSeries.coeff_mapAlgHom,
        coeff_univFormalMZVZeroSeries, coeff_expEps, Algebra.smul_def]
      change algebraMap ℚ DualPair (goncharovCounit _) +
          algebraMap ℚ DualPair (δ _) * DualPair.eps1 =
        (if w = [] then 1 else 0) + algebraMap ℚ DualPair (f.val.coeff w) * DualPair.eps1
      rw [goncharovCounit_apply_quot_ofWord]
      by_cases hw : w = []
      · simp [hw, f, fSeries]
      · simp [hw, f, fSeries]
    have hf_dm0 : f ∈ dm0Submodule := by
      have hdm0 : IsInDMZero (expEps DualPair.eps1 f.val) :=
        hseries ▸ ((dmZeroEquivAlgHom DualPair).symm α).2
      exact (isInDMZero_expEps_iff DualPair.eps1_ne_zero DualPair.eps1_mul_eps1 f).mp hdm0
    have hf_L : f ∈ L := by rw [← LieSubalgebra.mem_toSubmodule, hL]; exact hf_dm0
    have hf_vanish : ∀ w : List HoffmanLetter, n < w.length → f.val.coeff w = 0 := by
      intro w hw
      change η (eulerianIdemp hmul
        (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) = 0
      exact hη w.length hw _ (eulerianIdemp_mem_weight hmul
        (formalMZVZeroQuot_mem_formalMZVZeroWeight
          (zetaShuffleFormal_ofWord_mem_formalMZVWeight w)))
    have hf_sum : (⟨f, hf_L⟩ : L) ∈ ⨆ k : ℕ, lieWeight L k := by
      let fk (k : ℕ) : IharaLie :=
        ⟨⟨fun w ↦ if w.length = k then f.val.coeff w else 0⟩, by
          by_cases hk : k = 0
          · subst hk; simp [f.coeff_nil]
          · simp [Ne.symm hk]⟩
      have hfk_dm0 : ∀ k, fk k ∈ dm0Submodule := fun k ↦
        dm0Submodule_homogeneous_proj hf_dm0 k
      have hfk_L : ∀ k, fk k ∈ L := fun k ↦ by
        rw [← LieSubalgebra.mem_toSubmodule, hL]; exact hfk_dm0 k
      have hfk_wt : ∀ k, (⟨fk k, hfk_L k⟩ : L) ∈ lieWeight L k := fun k w hw ↦ by
        change (if w.length = k then f.val.coeff w else 0) = 0
        rw [ite_eq_right hw]
      have hsum_eq : (⟨f, hf_L⟩ : L) = ∑ k ∈ Finset.range (n + 1), (⟨fk k, hfk_L k⟩ : L) := by
        apply Subtype.ext; apply IharaLie.ext; ext w
        have hcoe : (∑ k ∈ Finset.range (n + 1), (⟨fk k, hfk_L k⟩ : L) : L).1.val.coeff w =
            ∑ k ∈ Finset.range (n + 1), (fk k).val.coeff w := by
          have hsub : ((∑ k ∈ Finset.range (n + 1), (⟨fk k, hfk_L k⟩ : L) : L) : IharaLie) =
              ∑ k ∈ Finset.range (n + 1), fk k :=
            map_sum (L.toSubmodule.subtype) _ _
          rw [hsub]
          induction Finset.range (n + 1) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hcoe]
        by_cases hw : w.length ≤ n
        · rw [Finset.sum_eq_single w.length]
          · simp [fk]
          · intro k _ hkw; simp [fk, Ne.symm hkw]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)) hnot
        · rw [hf_vanish w (not_le.mp hw)]
          symm
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : w.length ≠ k := by have := Finset.mem_range.mp hk; omega
          simp [fk, hne]
      rw [hsum_eq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k (hfk_wt k)
    refine ⟨UniversalEnvelopingAlgebra.ι ℚ ⟨f, hf_L⟩, ?_, ?_⟩
    · refine Submodule.iSup_induction (lieWeight L)
        (motive := fun y ↦ UniversalEnvelopingAlgebra.ι ℚ y ∈ ueaGradedSpan L) hf_sum
        (fun k y hy ↦ Submodule.mem_iSup_of_mem k (ι_mem_ueaWeight L ⟨y, hy⟩))
        (by simp) (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    · rw [ueaDualHom_ι]
      refine LinearMap.ext fun a ↦ ?_
      have ha : a ∈ Algebra.adjoin ℚ (Set.range fun w : List HoffmanLetter ↦
          formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) :=
        formalMZVZero_adjoin_words.symm ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨w, rfl⟩
        rw [dm0TangentFunctional_apply_quot_ofWord]
      · intro q
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, dm0TangentFunctional_one, hδ_one]
      · intro u v _ _ hu hv
        rw [map_add, map_add, hu, hv]
      · intro u v _ _ hu hv
        rw [dm0TangentFunctional_mul, hδ_mul, hu, hv]
  have hpow_lift : ∀ k (ξ : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ),
      ∃ u ∈ ueaGradedSpan L, ∀ x ∈ W,
        (ueaDualHom hmul L hL u).ofConv x =
          ξ (((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv x) := by
    intro k
    induction k with
    | zero =>
      intro ξ
      refine ⟨algebraMap ℚ (UniversalEnvelopingAlgebra ℚ L) (ξ 1), ?_, ?_⟩
      · rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 (one_mem_ueaWeight_zero L))
      · intro x _
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul,
          LinearMap.smul_apply, pow_zero]
        change ξ 1 * goncharovCounit x = ξ (algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x))
        rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
    | succ k ih =>
      intro ξ
      let _ : Module.Finite ℚ W := hW_fin
      let bW := Module.finBasis ℚ W
      let η : Fin (Module.finrank ℚ W) → (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) :=
        fun i ↦ (bW.coord i).comp projLeW
      have hη_vanish : ∀ i m, n < m → ∀ x ∈ formalMZVZeroWeight m, η i x = 0 := by
        intro i m hm x hx
        change bW.coord i ⟨projLe x, _⟩ = 0
        have h0 : (⟨projLe x, hprojLe_mem x⟩ : W) = 0 := Subtype.ext (hprojLe_vanish hm x hx)
        rw [h0, map_zero]
      have h_e1_lift : ∀ i, ∃ u ∈ ueaGradedSpan L,
          (ueaDualHom hmul L hL u).ofConv = (η i).comp (eulerianIdemp hmul) :=
        fun i ↦ hderiv_lift (η i) (hη_vanish i)
      let ξi : Fin (Module.finrank ℚ W) → (FormalMZVZeroAlgebra →ₗ[ℚ] ℚ) :=
        fun i ↦ ξ.comp (LinearMap.mulLeft ℚ (bW i : FormalMZVZeroAlgebra))
      have h_rec : ∀ i, ∃ v ∈ ueaGradedSpan L, ∀ y ∈ W,
          (ueaDualHom hmul L hL v).ofConv y =
            ξi i (((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv y) :=
        fun i ↦ ih (ξi i)
      choose u hu_mem hu_eq using h_e1_lift
      choose v hv_mem hv_eq using h_rec
      have hmul_span : ∀ a b, a ∈ ueaGradedSpan L → b ∈ ueaGradedSpan L →
          a * b ∈ ueaGradedSpan L := by
        intro a b ha hb
        refine Submodule.iSup_induction (ueaWeight L)
          (motive := fun a ↦ a * b ∈ ueaGradedSpan L) ha
          (fun p a' ha' ↦ Submodule.iSup_induction (ueaWeight L)
            (motive := fun b ↦ a' * b ∈ ueaGradedSpan L) hb
            (fun q b' hb' ↦ Submodule.mem_iSup_of_mem (p + q) (mul_mem_ueaWeight L ha' hb'))
            (by simp) (fun b₁ b₂ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2))
          (by simp) (fun a₁ a₂ h1 h2 ↦ by
            rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      refine ⟨∑ i, u i * v i, Submodule.sum_mem _ fun i _ ↦ hmul_span _ _ (hu_mem i) (hv_mem i), ?_⟩
      intro x hx
      rw [map_sum, WithConv.ofConv_sum, LinearMap.sum_apply, pow_succ']
      have hconv_x : ((WithConv.toConv (eulerianIdemp hmul) *
          (WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv x) =
          (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
            TensorProduct.map (eulerianIdemp hmul)
              (((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv))
            (goncharovComulOfClosed hmul x) := by
        rw [LinearMap.convMul_apply]; rfl
      rw [hconv_x]
      have hcomul_W : goncharovComulOfClosed hmul x ∈
          Submodule.map₂ (TensorProduct.mk ℚ _ _) W W :=
        (show W ≤ (Submodule.map₂ (TensorProduct.mk ℚ _ _) W W).comap
            (goncharovComulOfClosed hmul).toLinearMap from iSup₂_le fun m hm a ha ↦
          (formalMZVZeroTensorWeight_le_iff.mpr fun p hp a₁ ha₁ a₂ ha₂ ↦ by
            have hsum := Finset.mem_antidiagonal.mp hp
            exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _)
              (hW_mem (by omega) ha₁) (hW_mem (by omega) ha₂))
            (goncharovComulOfClosed_mem_tensorWeight hmul ha)) hx
      have hmap_sum : ∀ i, (ueaDualHom hmul L hL (u i * v i)).ofConv x =
          (LinearMap.mul' ℚ ℚ ∘ₗ
            TensorProduct.map (ueaDualHom hmul L hL (u i)).ofConv
              (ueaDualHom hmul L hL (v i)).ofConv) (goncharovComulOfClosed hmul x) := fun i ↦ by
        rw [map_mul]
        change (ueaDualHom hmul L hL (u i) * ueaDualHom hmul L hL (v i)) x = _
        rw [LinearMap.convMul_apply]; rfl
      simp_rw [hmap_sum]; rw [← LinearMap.sum_apply]
      have hle_eq : Submodule.map₂ (TensorProduct.mk ℚ _ _) W W ≤
          LinearMap.eqLocus
            (∑ i, LinearMap.mul' ℚ ℚ ∘ₗ
              TensorProduct.map (ueaDualHom hmul L hL (u i)).ofConv
                (ueaDualHom hmul L hL (v i)).ofConv)
            (ξ ∘ₗ LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
              TensorProduct.map (eulerianIdemp hmul)
                (((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv)) := by
        rw [Submodule.map₂_le]; intro a ha b hb
        change (∑ i, LinearMap.mul' ℚ ℚ ∘ₗ
            TensorProduct.map (ueaDualHom hmul L hL (u i)).ofConv
              (ueaDualHom hmul L hL (v i)).ofConv) (a ⊗ₜ[ℚ] b) =
          ξ (eulerianIdemp hmul a * ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv b)
        rw [LinearMap.sum_apply]
        have he1a : eulerianIdemp hmul a ∈ W :=
          (iSup₂_le fun m hm z hz ↦ hW_mem hm (eulerianIdemp_mem_weight hmul hz) :
            W ≤ W.comap (eulerianIdemp hmul)) ha
        have hdecomp : eulerianIdemp hmul a =
            ∑ i, η i (eulerianIdemp hmul a) • (bW i : FormalMZVZeroAlgebra) := by
          have hval := congrArg Subtype.val (bW.sum_repr ⟨eulerianIdemp hmul a, he1a⟩).symm
          rw [Submodule.coe_sum] at hval
          have hp : projLeW (eulerianIdemp hmul a) = ⟨eulerianIdemp hmul a, he1a⟩ :=
            Subtype.ext (hprojLe_on_W _ he1a)
          convert hval using 2 with i
          simp only [η, LinearMap.comp_apply, hp, Module.Basis.coord_apply, Submodule.coe_smul]
        conv_rhs => rw [hdecomp, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
        rw [hu_eq i, hv_eq i _ hb, smul_mul_assoc, map_smul, smul_eq_mul]; rfl
      exact hle_eq hcomul_W
  intro ξ
  let ξExt : FormalMZVZeroAlgebra →ₗ[ℚ] ℚ := ξ.comp (formalMZVZeroWeightProjSub n)
  choose uk huk_mem huk_eq using fun k ↦ hpow_lift k ξExt
  let uTotal : ueaGradedSpan L :=
    ⟨∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ)⁻¹) • uk k,
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (huk_mem k)⟩
  refine ⟨ueaWeightProj L n uTotal, LinearMap.ext fun a ↦ ?_⟩
  change (ueaDualHom hmul L hL (ueaWeightProj L n uTotal).1).ofConv a.1 = ξ a
  rw [ueaDualHom_ueaWeightProj_eq_on_weight hmul L hL uTotal a.2]
  change (ueaDualHom hmul L hL
    (∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ)⁻¹) • uk k)).ofConv a.1 = ξ a
  rw [map_sum, WithConv.ofConv_sum, LinearMap.sum_apply]
  have haW : a.1 ∈ W := hW_mem le_rfl a.2
  have hsum_eq : ∑ k ∈ Finset.range (n + 1),
      (ueaDualHom hmul L hL (((k.factorial : ℚ)⁻¹) • uk k)).ofConv a.1 =
      ξExt (∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℚ)⁻¹) • ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv a.1) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, WithConv.ofConv_smul, LinearMap.smul_apply, map_smul, huk_eq k a.1 haW]
  rw [hsum_eq, exp_eulerianIdemp_eq_id hmul le_rfl a.2]
  change ξ (formalMZVZeroWeightProjSub n a.1) = ξ a; congr 1
  exact Subtype.ext <| by
    rw [coe_formalMZVZeroWeightProjSub, formalMZVZeroWeightProj_of_mem_same a.2]

end EnvelopingPairing

/-! ### Section 2: Graded Cartier–Milnor–Moore Equivalence -/

section CartierMilnorMooreEquiv

private noncomputable def ueaWeightPairingEquiv
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) (L : LieSubalgebra ℚ IharaLie)
    (hL : L.toSubmodule = dm0Submodule) (n : ℕ) :
    ueaWeight L n ≃ₗ[ℚ] Module.Dual ℚ (formalMZVZeroWeight n) :=
  LinearEquiv.ofBijective (ueaWeightPairing hmul L hL n)
    ⟨ueaWeightPairing_injective hmul L hL n, ueaWeightPairing_surjective hmul L hL n⟩

private noncomputable def weightPieceEquiv
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) (L : LieSubalgebra ℚ IharaLie)
    (hL : L.toSubmodule = dm0Submodule) (n : ℕ) :
    formalMZVZeroWeight n ≃ₗ[ℚ] Module.Dual ℚ (ueaWeight L n) :=
  let _ : Module.Finite ℚ (formalMZVZeroWeight n) := finite_formalMZVZeroWeight n
  (Module.evalEquiv ℚ (formalMZVZeroWeight n)).trans (ueaWeightPairingEquiv hmul L hL n).dualMap

private lemma weightPieceEquiv_apply (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) (n : ℕ)
    (a : formalMZVZeroWeight n) (u : ueaWeight L n) :
    weightPieceEquiv hmul L hL n a u = (ueaDualHom hmul L hL u.1).ofConv a.1 := rfl

private noncomputable def directSumWeightEquiv
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) (L : LieSubalgebra ℚ IharaLie)
    (hL : L.toSubmodule = dm0Submodule) : (⨁ n, formalMZVZeroWeight n) ≃ₗ[ℚ] GradedDualUEA L :=
  LinearEquiv.ofLinearMap (DirectSum.lmap fun n ↦ (weightPieceEquiv hmul L hL n).toLinearMap)
    (DirectSum.lmap fun n ↦ (weightPieceEquiv hmul L hL n).symm.toLinearMap)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun φ ↦ by simp)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun a ↦ by simp)

private noncomputable def formalMZVZeroLinearEquivGradedDualUEA
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) (L : LieSubalgebra ℚ IharaLie)
    (hL : L.toSubmodule = dm0Submodule) : FormalMZVZeroAlgebra ≃ₗ[ℚ] GradedDualUEA L :=
  (DirectSum.decomposeLinearEquiv formalMZVZeroWeight).trans (directSumWeightEquiv hmul L hL)

private lemma formalMZVZeroLinearEquivGradedDualUEA_of_mem
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) (L : LieSubalgebra ℚ IharaLie)
    (hL : L.toSubmodule = dm0Submodule) {n : ℕ} {a : FormalMZVZeroAlgebra}
    (ha : a ∈ formalMZVZeroWeight n) : formalMZVZeroLinearEquivGradedDualUEA hmul L hL a =
      DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) n
        (weightPieceEquiv hmul L hL n ⟨a, ha⟩) := by
  change DirectSum.lmap _ (DirectSum.decompose formalMZVZeroWeight a) = _
  rw [DirectSum.decompose_of_mem formalMZVZeroWeight ha, DirectSum.lmap_of]; rfl

private lemma ueaComul_mem_of_tmul (L : LieSubalgebra ℚ IharaLie) {n : ℕ}
    {a : UniversalEnvelopingAlgebra ℚ L} (ha : a ∈ ueaWeight L n)
    {E : Submodule ℚ (UniversalEnvelopingAlgebra ℚ L ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L)}
    (hE : ∀ p₁ p₂ u₁ u₂, u₁ ∈ ueaWeight L p₁ → u₂ ∈ ueaWeight L p₂ → u₁ ⊗ₜ[ℚ] u₂ ∈ E) :
    ueaComul L a ∈ E := by
  let G := ⨆ k, ueaWeight L k; let S := Submodule.map₂ (TensorProduct.mk ℚ _ _) G G
  have h1 : (1 : _) ∈ G := Submodule.mem_iSup_of_mem 0 (one_mem_ueaWeight_zero L)
  have hGmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G := fun x hx y hy ↦
    Submodule.iSup_induction (ueaWeight L) (motive := fun x ↦ x * y ∈ G) hx (fun i x hx ↦
      Submodule.iSup_induction (ueaWeight L) (motive := fun y ↦ x * y ∈ G) hy
        (fun j y hy ↦ Submodule.mem_iSup_of_mem (i + j) (mul_mem_ueaWeight L hx hy)) (by simp)
        (fun _ _ h1 h2 ↦ by rw [mul_add]; exact G.add_mem h1 h2)) (by simp)
      (fun _ _ h1 h2 ↦ by rw [add_mul]; exact G.add_mem h1 h2)
  have hmul : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ * t₂ ∈ S := fun t₁ ht₁ t₂ ht₂ ↦
    (Submodule.map₂_le.mpr fun x₁ hx₁ y₁ hy₁ ↦ (Submodule.map₂_le.mpr fun x₂ hx₂ y₂ hy₂ ↦ by
      change (x₁ ⊗ₜ[ℚ] y₁) * (x₂ ⊗ₜ[ℚ] y₂) ∈ S; rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.apply_mem_map₂ _ (hGmul _ hx₁ _ hx₂) (hGmul _ hy₁ _ hy₂) :
      S ≤ S.comap (LinearMap.mulLeft ℚ (x₁ ⊗ₜ[ℚ] y₁))) ht₂ :
      S ≤ S.comap (LinearMap.mulRight ℚ t₂)) ht₁
  have hS : ueaComul L a ∈ S := by
    induction ha using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨l, hl, rfl⟩; clear hl
      induction l with
      | nil =>
        rw [List.map_nil, List.prod_nil, map_one, Algebra.TensorProduct.one_def]
        exact Submodule.apply_mem_map₂ _ h1 h1
      | cons x l ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, ueaComul_ι]
        exact hmul _ (S.add_mem
          (Submodule.apply_mem_map₂ _ (Submodule.mem_iSup_of_mem x.1 (ι_mem_ueaWeight L x.2)) h1)
          (Submodule.apply_mem_map₂ _ h1 (Submodule.mem_iSup_of_mem x.1 (ι_mem_ueaWeight L x.2))))
          _ ih
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact S.add_mem h1 h2
    | smul _ _ _ h1 => rw [map_smul]; exact S.smul_mem _ h1
  exact (Submodule.map₂_le.mpr fun u₁ hu₁ u₂ hu₂ ↦
    Submodule.iSup_induction (ueaWeight L) (motive := fun u₁ ↦ u₁ ⊗ₜ[ℚ] u₂ ∈ E) hu₁
      (fun p₁ u₁ hu₁ ↦ Submodule.iSup_induction (ueaWeight L) (motive := fun u₂ ↦ u₁ ⊗ₜ[ℚ] u₂ ∈ E)
        hu₂ (fun p₂ u₂ hu₂ ↦ hE p₁ p₂ u₁ u₂ hu₁ hu₂)
        (by simp) (fun _ _ h1 h2 ↦ by rw [TensorProduct.tmul_add]; exact E.add_mem h1 h2))
      (by simp) (fun _ _ h1 h2 ↦ by rw [TensorProduct.add_tmul]; exact E.add_mem h1 h2) : S ≤ E) hS

/-- **Graded Cartier–Milnor–Moore Isomorphism** for $\mathcal{Z}^f_0$: assuming universal
$\mathsf{DM}_0$ group closure `hmul`, `FormalMZVZeroAlgebra` is isomorphic as a graded
$\mathbb{Q}$-algebra to `GradedDualUEA L` for any Lie subalgebra `L : LieSubalgebra ℚ IharaLie`
with `L.toSubmodule = dm0Submodule`. -/
noncomputable def formalMZVZeroAlgEquivGradedDualUEA
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    FormalMZVZeroAlgebra ≃ₐ[ℚ] GradedDualUEA L :=
  let eL := formalMZVZeroLinearEquivGradedDualUEA hmul L hL
  AlgEquiv.ofLinearEquiv eL
    (by
      rw [formalMZVZeroLinearEquivGradedDualUEA_of_mem hmul L hL SetLike.GradedOne.one_mem]
      change DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) 0
          (weightPieceEquiv hmul L hL 0 ⟨1, SetLike.GradedOne.one_mem⟩) =
        DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) 0 (GradedDualUEA.gone L)
      congr 1; refine LinearMap.ext fun u ↦ ?_
      rw [weightPieceEquiv_apply, ueaDualHom_apply_one]; rfl)
    (fun a b ↦ by
      let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
      have hhom : ∀ {m n : ℕ} {x y : FormalMZVZeroAlgebra}, x ∈ formalMZVZeroWeight m →
          y ∈ formalMZVZeroWeight n → eL (x * y) = eL x * eL y := fun {m n x y} hx hy ↦ by
        rw [formalMZVZeroLinearEquivGradedDualUEA_of_mem hmul L hL (SetLike.mul_mem_graded hx hy),
          formalMZVZeroLinearEquivGradedDualUEA_of_mem hmul L hL hx,
          formalMZVZeroLinearEquivGradedDualUEA_of_mem hmul L hL hy, DirectSum.of_mul_of]
        congr 1; refine LinearMap.ext fun u ↦ ?_
        rw [weightPieceEquiv_apply, ueaDualHom_mul_dual]
        change (evalTensor hmul x y)
            (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
              (ueaDualHom hmul L hL).toLinearMap (ueaComul L u.1)) =
          (LinearMap.mul' ℚ ℚ ∘ₗ
            TensorProduct.map (liftDual L (weightPieceEquiv hmul L hL m ⟨x, hx⟩))
              (liftDual L (weightPieceEquiv hmul L hL n ⟨y, hy⟩))) (ueaComul L u.1)
        exact ueaComul_mem_of_tmul L u.2
          (E := LinearMap.eqLocus
            ((evalTensor hmul x y).comp (TensorProduct.map (ueaDualHom hmul L hL).toLinearMap
              (ueaDualHom hmul L hL).toLinearMap))
            (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
              (liftDual L (weightPieceEquiv hmul L hL m ⟨x, hx⟩))
              (liftDual L (weightPieceEquiv hmul L hL n ⟨y, hy⟩))))
          fun p₁ p₂ u₁ u₂ hu₁ hu₂ ↦ by
            change (ueaDualHom hmul L hL u₁).ofConv x * (ueaDualHom hmul L hL u₂).ofConv y =
              liftDual L (weightPieceEquiv hmul L hL m ⟨x, hx⟩) u₁ *
                liftDual L (weightPieceEquiv hmul L hL n ⟨y, hy⟩) u₂
            rw [liftDual_apply_of_mem L _ ⟨u₁, hu₁⟩, liftDual_apply_of_mem L _ ⟨u₂, hu₂⟩]
            by_cases h1 : p₁ = m
            · subst h1; by_cases h2 : p₂ = n
              · subst h2; rw [dite_eq_left rfl, dite_eq_left rfl, weightPieceEquiv_apply,
                  weightPieceEquiv_apply]
              · rw [dite_eq_right h2, mul_zero,
                  ueaDualHom_weight_vanish hmul L hL (Ne.symm h2) hu₂ hy, mul_zero]
            · rw [dite_eq_right h1, zero_mul,
                ueaDualHom_weight_vanish hmul L hL (Ne.symm h1) hu₁ hx, zero_mul]
      have htop : (⨆ k, formalMZVZeroWeight k) = ⊤ :=
        ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top formalMZVZeroWeight).mp
          (DirectSum.Decomposition.isInternal formalMZVZeroWeight)).2
      have hb_step : ∀ {m : ℕ} {x : FormalMZVZeroAlgebra}, x ∈ formalMZVZeroWeight m →
          eL (x * b) = eL x * eL b := fun hx ↦
        (show (⊤ : Submodule ℚ FormalMZVZeroAlgebra) ≤ LinearMap.eqLocus
            (eL.toLinearMap.comp (LinearMap.mulLeft ℚ _))
            ((LinearMap.mulLeft ℚ (eL _)).comp eL.toLinearMap) from
          htop ▸ iSup_le fun _ _ hy ↦ hhom hx hy) Submodule.mem_top
      exact (show (⊤ : Submodule ℚ FormalMZVZeroAlgebra) ≤ LinearMap.eqLocus
          (eL.toLinearMap.comp (LinearMap.mulRight ℚ b))
          ((LinearMap.mulRight ℚ (eL b)).comp eL.toLinearMap) from
        htop ▸ iSup_le fun _ _ hx ↦ hb_step hx) Submodule.mem_top)

/-- On a word generator of length `w.length`, `formalMZVZeroAlgEquivGradedDualUEA` lands in the
homogeneous piece of degree `w.length`, pairing with `ι x` (`x ∈ lieWeight L w.length`) by
extracting the `w`-coefficient of `x`. -/
theorem formalMZVZeroAlgEquivGradedDualUEA_apply_word_weight
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    (w : List HoffmanLetter) :
    ∃ φ : Module.Dual ℚ (ueaWeight L w.length),
      formalMZVZeroAlgEquivGradedDualUEA hmul L hL
          (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
        DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) w.length φ ∧
      ∀ x : lieWeight L w.length,
        φ ⟨UniversalEnvelopingAlgebra.ι ℚ (x : L), ι_mem_ueaWeight L x⟩ =
          ((x : L) : IharaLie).val.coeff w := by
  have hw : formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)) ∈
      formalMZVZeroWeight w.length :=
    formalMZVZeroQuot_mem_formalMZVZeroWeight (zetaShuffleFormal_ofWord_mem_formalMZVWeight w)
  refine ⟨weightPieceEquiv hmul L hL w.length ⟨_, hw⟩,
    formalMZVZeroLinearEquivGradedDualUEA_of_mem hmul L hL hw, fun x ↦ ?_⟩
  rw [weightPieceEquiv_apply, ueaDualHom_ι, dm0TangentFunctional_apply_quot_ofWord]

end CartierMilnorMooreEquiv

end PaperLib.MultipleZeta
