/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.CompactSmooth
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Functions on Elementary Compact Abelian Lie Groups

Classical $C^N$ Fréchet space `SmoothElementary r F` ($C^\infty(\mathbb{T}^r \times F)$) on an
elementary compact abelian Lie group $\mathbb{T}^r \times F$, inverted Fourier isomorphism
`elemInvFourierCLE`, exact Fréchet/pointwise coincidence
`smoothElementaryEquivCompactSmoothSub` with
`CompactSmoothSub (Multiplicative (UnitAddTorus (Fin r)) × F) ⊤`, and a concrete non-vacuity
witness on $\mathbb{T}^1 \times (\mathbb{Z}/2\mathbb{Z})$.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.unitAddTorusDualEquiv`, `pontryaginDualProdEquiv`,
  `elemDualEquivTop`.
* `HarmonicAnalysis.SchwartzBruhat.SmoothElementary`, `SmoothElementary.seminorm`,
  `SmoothElementary.withSeminorms`, `SmoothElementary.instIsFrechetSpace`.
* `HarmonicAnalysis.SchwartzBruhat.elemInvFourierCoeff`,
  `HarmonicAnalysis.SchwartzBruhat.elemFourierSynth`,
  `HarmonicAnalysis.SchwartzBruhat.elemInvFourierCLE`.
* `HarmonicAnalysis.SchwartzBruhat.smoothElementaryEquivCompactSmoothSub`,
  `HarmonicAnalysis.SchwartzBruhat.nonvacuity_smoothElementary_torus_zmod2`.

## Source correspondence

Self-contained elementary compact abelian Lie group Fourier isomorphism for Bruhat's
Schwartz–Bruhat theory.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal Pointwise Real Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Elementary compact abelian Lie group Pontryagin duals -/

section ElementaryGroupHelpers

scoped instance instGroupFGMultiplicativePiInt (r : ℕ) :
    Group.FG (Multiplicative (Fin r → ℤ)) := by
  rw [← AddGroup.fg_iff_mul_fg]; exact inferInstance

private def pontryaginDualEquivAddChar (F : Type*) [CommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] : PontryaginDual F ≃ AddChar (Additive F) ℂ where
  toFun χ :=
    { toFun := fun a ↦ (χ a.toMul : ℂ), map_zero_eq_one' := by simp
      map_add_eq_mul' := fun _ _ ↦ by simp [map_mul, Circle.coe_mul] }
  invFun ψ :=
    { toFun := fun a ↦ ⟨ψ (Additive.ofMul a), mem_sphere_zero_iff_norm.mpr (by simp)⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun a b ↦ Circle.ext (by
        change ψ (Additive.ofMul (a * b)) = ψ (Additive.ofMul a) * ψ (Additive.ofMul b)
        rw [ofMul_mul, AddChar.map_add_eq_mul])
      continuous_toFun := continuous_of_discreteTopology }
  left_inv _ := PontryaginDual.ext fun _ ↦ Circle.ext rfl
  right_inv _ := AddChar.ext _ _ fun _ ↦ rfl

private lemma sum_pontryaginDual_star_mul_eq_ite {F : Type*} [CommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] (χ ψ : PontryaginDual F) :
    ∑ a : F, star (χ a : ℂ) * (ψ a : ℂ) =
      by classical exact if χ = ψ then (Fintype.card F : ℂ) else 0 := by
  classical
  have h := AddChar.sum_star_mul_eq_ite (G := Additive F)
    (χ := pontryaginDualEquivAddChar F χ) (ψ := pontryaginDualEquivAddChar F ψ)
  have hsum : (∑ a : F, star (χ a : ℂ) * (ψ a : ℂ)) =
      ∑ a : Additive F, star ((pontryaginDualEquivAddChar F χ) a) *
        (pontryaginDualEquivAddChar F ψ) a := Fintype.sum_equiv Additive.ofMul _ _ fun _ ↦ rfl
  rw [hsum, h, Fintype.card_congr Additive.ofMul.symm]
  by_cases heq : χ = ψ
  · subst heq; simp
  · simp [heq, show pontryaginDualEquivAddChar F χ ≠ pontryaginDualEquivAddChar F ψ from
      fun h' ↦ heq ((pontryaginDualEquivAddChar F).injective h')]

private lemma sum_char_pontryaginDual_star_mul_eq_ite {F : Type*} [CommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] (a b : F) :
    ∑ χ : PontryaginDual F, star (χ a : ℂ) * (χ b : ℂ) =
      by classical exact if a = b then (Fintype.card F : ℂ) else 0 := by
  classical
  have h := AddChar.sum_char_star_mul_eq_ite (G := Additive F)
    (x := Additive.ofMul a) (y := Additive.ofMul b)
  have hsum : (∑ χ : PontryaginDual F, star (χ a : ℂ) * (χ b : ℂ)) =
      ∑ ψ : AddChar (Additive F) ℂ, star (ψ (Additive.ofMul a)) * ψ (Additive.ofMul b) :=
    Fintype.sum_equiv (pontryaginDualEquivAddChar F) _ _ fun _ ↦ rfl
  rw [hsum, h, Fintype.card_congr Additive.ofMul.symm]
  by_cases hab : a = b <;> simp [hab]

/-- Pontryagin dual of `Multiplicative (UnitAddTorus (Fin r))` via `UnitAddTorus.mFourier`. -/
def unitAddTorusDualEquiv (r : ℕ) :
    Multiplicative (Fin r → ℤ) ≃* PontryaginDual (Multiplicative (UnitAddTorus (Fin r))) :=
  let hCirc := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let fwdHom : Multiplicative (UnitAddTorus (Fin r)) →ₜ* (Fin r → Circle) :=
    { toFun := fun z i ↦ hCirc (z.toAdd i)
      map_one' := funext fun _ ↦ by
        rw [Pi.one_apply, toAdd_one, Pi.zero_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_zero]
      map_mul' := fun z w ↦ funext fun i ↦ by
        rw [Pi.mul_apply, toAdd_mul, Pi.add_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_add]
      continuous_toFun := continuous_pi fun i ↦ hCirc.continuous.comp (continuous_apply i) }
  let invHom : (Fin r → Circle) →ₜ* Multiplicative (UnitAddTorus (Fin r)) :=
    { toFun := fun w ↦ Multiplicative.ofAdd fun i ↦ hCirc.symm (w i)
      map_one' := Multiplicative.toAdd.injective <| funext fun _ ↦
        hCirc.injective (by simp [hCirc, AddCircle.homeomorphCircle_apply])
      map_mul' := fun w₁ w₂ ↦ Multiplicative.toAdd.injective <| funext fun i ↦
        hCirc.injective <| by
          rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply, Pi.mul_apply,
            hCirc.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
            ← AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero,
            ← AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero,
            hCirc.apply_symm_apply, hCirc.apply_symm_apply]
      continuous_toFun := continuous_pi fun i ↦ hCirc.continuous_symm.comp (continuous_apply i) }
  let dualMap : PontryaginDual (Fin r → Circle) ≃*
      PontryaginDual (Multiplicative (UnitAddTorus (Fin r))) :=
    { toFun := fun χ ↦ PontryaginDual.map fwdHom χ
      invFun := fun ψ ↦ PontryaginDual.map invHom ψ
      left_inv := fun χ ↦ PontryaginDual.ext fun w ↦ by
        change χ (fwdHom (invHom w)) = χ w
        congr 1; funext i; exact hCirc.apply_symm_apply (w i)
      right_inv := fun ψ ↦ PontryaginDual.ext fun z ↦ by
        change ψ (invHom (fwdHom z)) = ψ z
        congr 1; apply Multiplicative.toAdd.injective; funext i
        exact hCirc.symm_apply_apply (z.toAdd i)
      map_mul' := fun _ _ ↦ rfl }
  TauCeti.finiteProductCircleCharacters.trans dualMap

@[simp] theorem coe_unitAddTorusDualEquiv_apply (r : ℕ) (m : Multiplicative (Fin r → ℤ))
    (z : Multiplicative (UnitAddTorus (Fin r))) :
    (unitAddTorusDualEquiv r m z : ℂ) = UnitAddTorus.mFourier m.toAdd z.toAdd := by
  have h1 : unitAddTorusDualEquiv r m z =
      TauCeti.finiteProductCircleCharacters m
        (fun i ↦ AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (z.toAdd i)) := rfl
  rw [h1, TauCeti.finiteProductCircleCharacters_apply]
  change Circle.coeHom (∏ i : Fin r,
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (z.toAdd i)) ^ m.toAdd i) =
    ∏ i : Fin r, fourier (m.toAdd i) (z.toAdd i)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (z.toAdd i) ^ m.toAdd i :
    Circle) : ℂ) = fourier (m.toAdd i) (z.toAdd i)
  rw [AddCircle.homeomorphCircle_apply, fourier_apply, ← AddCircle.toCircle_zsmul]

/-- Pontryagin dual of a binary product splits canonically as the product of Pontryagin duals. -/
def pontryaginDualProdEquiv (G H : Type*) [CommGroup G] [TopologicalSpace G]
    [CommGroup H] [TopologicalSpace H] :
    PontryaginDual G × PontryaginDual H ≃* PontryaginDual (G × H) where
  toFun p :=
    { toFun := fun x ↦ p.1 x.1 * p.2 x.2
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_mul]; ac_rfl
      continuous_toFun :=
        ((map_continuous p.1).comp continuous_fst).mul ((map_continuous p.2).comp continuous_snd) }
  invFun ψ :=
    ( { toFun := fun g ↦ ψ (g, 1), map_one' := map_one ψ
        map_mul' := fun _ _ ↦ by rw [← map_mul, Prod.mk_mul_mk, mul_one]
        continuous_toFun := (map_continuous ψ).comp (continuous_id.prodMk continuous_const) },
      { toFun := fun h ↦ ψ (1, h), map_one' := map_one ψ
        map_mul' := fun _ _ ↦ by rw [← map_mul, Prod.mk_mul_mk, mul_one]
        continuous_toFun := (map_continuous ψ).comp (continuous_const.prodMk continuous_id) } )
  left_inv p := Prod.ext
    (PontryaginDual.ext fun g ↦ by change p.1 g * p.2 1 = p.1 g; rw [map_one, mul_one])
    (PontryaginDual.ext fun h ↦ by change p.1 1 * p.2 h = p.2 h; rw [map_one, one_mul])
  right_inv ψ := PontryaginDual.ext fun x ↦ by
    change ψ (x.1, 1) * ψ (1, x.2) = ψ x; rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  map_mul' p q := PontryaginDual.ext fun x ↦ by
    change (p.1 x.1 * q.1 x.1) * (p.2 x.2 * q.2 x.2) =
      (p.1 x.1 * p.2 x.2) * (q.1 x.1 * q.2 x.2); ac_rfl

/-- Canonical identification of `Multiplicative (Fin r → ℤ) × PontryaginDual F` with the full
Pontryagin dual `⊤` of `Multiplicative (UnitAddTorus (Fin r)) × F`. -/
def elemDualEquivTop (r : ℕ) (F : Type*) [CommGroup F] [TopologicalSpace F] :
    Multiplicative (Fin r → ℤ) × PontryaginDual F ≃*
      (⊤ : Subgroup (PontryaginDual (Multiplicative (UnitAddTorus (Fin r)) × F))) :=
  ((unitAddTorusDualEquiv r).prodCongr (MulEquiv.refl (PontryaginDual F))).trans <|
    (pontryaginDualProdEquiv (Multiplicative (UnitAddTorus (Fin r))) F).trans
      Subgroup.topEquiv.symm

@[simp] theorem coe_elemDualEquivTop_apply (r : ℕ) (F : Type*) [CommGroup F]
    [TopologicalSpace F]
    (p : Multiplicative (Fin r → ℤ) × PontryaginDual F)
    (z : Multiplicative (UnitAddTorus (Fin r))) (a : F) :
    ((elemDualEquivTop r F p).1 (z, a) : ℂ) =
      UnitAddTorus.mFourier p.1.toAdd z.toAdd * (p.2 a : ℂ) := by
  change ((unitAddTorusDualEquiv r p.1 z * p.2 a : Circle) : ℂ) = _
  rw [Circle.coe_mul, coe_unitAddTorusDualEquiv_apply]

scoped instance instGroupFGTopDualElementary (r : ℕ) (F : Type*) [CommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] :
    Group.FG (⊤ : Subgroup (PontryaginDual (Multiplicative (UnitAddTorus (Fin r)) × F))) :=
  (isMulFG_congr (elemDualEquivTop r F)).mp inferInstance

end ElementaryGroupHelpers

/-! ### `SmoothElementary r F` and its `C^N` Fréchet structure -/

/-- The **space of smooth functions** $C^\infty(\mathbb{T}^r \times F)$ on a compact elementary
abelian Lie group. -/
@[ext]
structure SmoothElementary (r : ℕ) (F : Type*) [CommGroup F] [Fintype F] where
  /-- The underlying function `UnitAddTorus (Fin r) × F → ℂ`. -/
  toFun : UnitAddTorus (Fin r) × F → ℂ
  /-- Smoothness of each `F`-fiber on `UnitAddTorus (Fin r)`. -/
  smooth' : ∀ a : F, (fun z ↦ toFun (z, a)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin r)

namespace SmoothElementary

variable {r : ℕ} {F : Type*} [CommGroup F] [Fintype F]

instance instFunLike : FunLike (SmoothElementary r F) (UnitAddTorus (Fin r) × F) ℂ where
  coe := SmoothElementary.toFun; coe_injective := fun _ _ h ↦ SmoothElementary.ext h

@[simp] theorem coe_mk (f : UnitAddTorus (Fin r) × F → ℂ)
    (hf : ∀ a : F, (fun z ↦ f (z, a)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin r)) :
    ⇑(SmoothElementary.mk f hf : SmoothElementary r F) = f := rfl

instance instZero : Zero (SmoothElementary r F) where
  zero := ⟨0, fun _ ↦ (TauCeti.UnitAddTorus.smoothFunctions (Fin r)).zero_mem⟩

instance instAdd : Add (SmoothElementary r F) where
  add f g := ⟨f + g, fun a ↦
    (TauCeti.UnitAddTorus.smoothFunctions (Fin r)).add_mem (f.smooth' a) (g.smooth' a)⟩

instance instNeg : Neg (SmoothElementary r F) where
  neg f := ⟨-f, fun a ↦ (TauCeti.UnitAddTorus.smoothFunctions (Fin r)).neg_mem (f.smooth' a)⟩

instance instSub : Sub (SmoothElementary r F) where
  sub f g := ⟨f - g, fun a ↦
    (TauCeti.UnitAddTorus.smoothFunctions (Fin r)).sub_mem (f.smooth' a) (g.smooth' a)⟩

instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (SmoothElementary r F) where
  smul c f := ⟨fun p ↦ c • f p, fun a ↦ by
    have h : (fun z ↦ c • f (z, a)) = (c • (1 : ℂ)) • (fun z ↦ f (z, a)) :=
      funext fun _ ↦ by simp [smul_mul_assoc]
    rw [h]; exact (TauCeti.UnitAddTorus.smoothFunctions (Fin r)).smul_mem _ (f.smooth' a)⟩

instance instSMulInt : SMul ℤ (SmoothElementary r F) where
  smul n f := ⟨fun p ↦ n • f p, fun a ↦ by
    have h : (fun z ↦ n • f (z, a)) = (n : ℂ) • (fun z ↦ f (z, a)) :=
      funext fun _ ↦ by simp [zsmul_eq_mul]
    rw [h]; exact (TauCeti.UnitAddTorus.smoothFunctions (Fin r)).smul_mem _ (f.smooth' a)⟩

@[simp] theorem zero_apply (p : UnitAddTorus (Fin r) × F) :
    (0 : SmoothElementary r F) p = 0 := rfl

@[simp] theorem add_apply (f g : SmoothElementary r F) (p : UnitAddTorus (Fin r) × F) :
    (f + g) p = f p + g p := rfl

@[simp] theorem neg_apply (f : SmoothElementary r F) (p : UnitAddTorus (Fin r) × F) :
    (-f) p = -(f p) := rfl

@[simp] theorem sub_apply (f g : SmoothElementary r F) (p : UnitAddTorus (Fin r) × F) :
    (f - g) p = f p - g p := rfl

@[simp] theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (c : R) (f : SmoothElementary r F) (p : UnitAddTorus (Fin r) × F) :
    (c • f) p = c • f p := rfl

instance instAddCommGroup : AddCommGroup (SmoothElementary r F) :=
  Function.Injective.addCommGroup
    (fun f : SmoothElementary r F ↦ (f : UnitAddTorus (Fin r) × F → ℂ))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (SmoothElementary r F) :=
  Function.Injective.module R
    { toFun := fun f : SmoothElementary r F ↦ (f : UnitAddTorus (Fin r) × F → ℂ),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl } DFunLike.coe_injective (fun _ _ ↦ rfl)

instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] : IsScalarTower R₁ R₂ (SmoothElementary r F) where
  smul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [smul_assoc]

/-- The lifted function `(Fin r → ℝ) → ℂ` of the `a`-fiber of `h`. -/
def liftFiber (h : SmoothElementary r F) (a : F) (x : Fin r → ℝ) : ℂ :=
  h (fun i ↦ (x i : UnitAddCircle), a)

theorem contDiff_liftFiber (h : SmoothElementary r F) (a : F) :
    ContDiff ℝ ∞ (liftFiber h a) := TauCeti.UnitAddTorus.mem_smoothFunctions.mp (h.smooth' a)

private lemma bddAbove_seminorm_range (N : ℕ) (h : SmoothElementary r F) :
    BddAbove (Set.range fun p : F × Fin (N + 1) × (Fin r → ℝ) ↦
      ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber h p.1) p.2.2‖) := by
  choose M hM using fun a : F ↦ TauCeti.UnitAddTorus.exists_derivBound (h.smooth' a) N
  refine ⟨∑ a : F, |M a|, ?_⟩
  rintro _ ⟨⟨a, ⟨j, hj⟩, x⟩, rfl⟩
  exact ((hM a).norm_iteratedFDeriv_le (Nat.lt_succ_iff.mp hj) x |>.trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun b _ ↦ abs_nonneg (M b)) (Finset.mem_univ a))

/-- The **classical `C^N` Fréchet seminorm** on `SmoothElementary r F`. -/
def seminorm (N : ℕ) : Seminorm ℂ (SmoothElementary r F) where
  toFun h := ⨆ p : F × Fin (N + 1) × (Fin r → ℝ),
    ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber h p.1) p.2.2‖
  map_zero' := by
    have h0 : ∀ p : F × Fin (N + 1) × (Fin r → ℝ),
        ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber (0 : SmoothElementary r F) p.1) p.2.2‖ = 0 := by
      rintro ⟨_, ⟨j, _⟩, x⟩; change ‖iteratedFDeriv ℝ j (0 : (Fin r → ℝ) → ℂ) x‖ = 0; simp
    simp only [h0, ciSup_const]
  add_le' f g := by
    have _ : Nonempty (F × Fin (N + 1) × (Fin r → ℝ)) := ⟨(1, ⟨0, Nat.zero_lt_succ N⟩, 0)⟩
    refine ciSup_le fun ⟨a, ⟨j, hj⟩, x⟩ ↦ ?_
    change ‖iteratedFDeriv ℝ j (liftFiber f a + liftFiber g a) x‖ ≤ _
    rw [iteratedFDeriv_add_apply
      ((f.contDiff_liftFiber a).of_le (mod_cast le_top)).contDiffAt
      ((g.contDiff_liftFiber a).of_le (mod_cast le_top)).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add
      (le_ciSup (bddAbove_seminorm_range N f) (a, ⟨j, hj⟩, x))
      (le_ciSup (bddAbove_seminorm_range N g) (a, ⟨j, hj⟩, x)))
  neg' f := iSup_congr fun ⟨a, ⟨j, _⟩, x⟩ ↦ by
    change ‖iteratedFDeriv ℝ j (-liftFiber f a) x‖ = ‖iteratedFDeriv ℝ j (liftFiber f a) x‖
    rw [iteratedFDeriv_neg_apply, norm_neg]
  smul' c f := by
    have _ : Nonempty (F × Fin (N + 1) × (Fin r → ℝ)) := ⟨(1, ⟨0, Nat.zero_lt_succ N⟩, 0)⟩
    change (⨆ p : F × Fin (N + 1) × (Fin r → ℝ),
      ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber (c • f) p.1) p.2.2‖) =
      ‖c‖ * ⨆ p : F × Fin (N + 1) × (Fin r → ℝ),
        ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber f p.1) p.2.2‖
    have hmul : (fun p : F × Fin (N + 1) × (Fin r → ℝ) ↦
        ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber (c • f) p.1) p.2.2‖) =
        fun p : F × Fin (N + 1) × (Fin r → ℝ) ↦
          ‖c‖ * ‖iteratedFDeriv ℝ p.2.1.1 (liftFiber f p.1) p.2.2‖ :=
      funext fun ⟨a, ⟨j, _⟩, x⟩ ↦ by
        change ‖iteratedFDeriv ℝ j (c • liftFiber f a) x‖ =
          ‖c‖ * ‖iteratedFDeriv ℝ j (liftFiber f a) x‖
        rw [iteratedFDeriv_const_smul_apply
          ((f.contDiff_liftFiber a).of_le (mod_cast le_top)).contDiffAt, norm_smul]
    rw [hmul, Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem derivBound_seminorm (N : ℕ) (h : SmoothElementary r F) (a : F) :
    TauCeti.UnitAddTorus.DerivBound N (seminorm N h) (fun z ↦ h (z, a)) :=
  TauCeti.UnitAddTorus.derivBound_iff.mpr fun j hj x ↦
    le_ciSup (bddAbove_seminorm_range N h) (a, ⟨j, Nat.lt_succ_of_le hj⟩, x)

theorem seminorm_le_iff (N : ℕ) (h : SmoothElementary r F) {M : ℝ} :
    seminorm N h ≤ M ↔ ∀ a : F, TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ h (z, a)) := by
  have _ : Nonempty (F × Fin (N + 1) × (Fin r → ℝ)) := ⟨(1, ⟨0, Nat.zero_lt_succ N⟩, 0)⟩
  refine ⟨fun hle a ↦ (derivBound_seminorm N h a).mono hle, fun hdb ↦ ?_⟩
  exact ciSup_le fun ⟨a, ⟨j, hj⟩, x⟩ ↦ (hdb a).norm_iteratedFDeriv_le (Nat.lt_succ_iff.mp hj) x

theorem norm_apply_le_seminorm (N : ℕ) (h : SmoothElementary r F) (z : UnitAddTorus (Fin r))
    (a : F) : ‖h (z, a)‖ ≤ seminorm N h := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  simpa [norm_iteratedFDeriv_zero, liftFiber] using
    (derivBound_seminorm N h a).norm_iteratedFDeriv_le (Nat.zero_le N) x

theorem monotone_seminorm : Monotone (seminorm (r := r) (F := F)) := fun N₁ N₂ hle h ↦
  (seminorm_le_iff N₁ h).mpr fun a ↦ (derivBound_seminorm N₂ h a).of_le hle

instance instTopologicalSpace : TopologicalSpace (SmoothElementary r F) :=
  SeminormFamily.moduleFilterBasis (seminorm (r := r) (F := F)) |>.topology

theorem withSeminorms : WithSeminorms (seminorm (r := r) (F := F)) := ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SmoothElementary r F) :=
  withSeminorms.isTopologicalAddGroup

instance instUniformSpace : UniformSpace (SmoothElementary r F) :=
  IsTopologicalAddGroup.rightUniformSpace (SmoothElementary r F)

instance instIsUniformAddGroup : IsUniformAddGroup (SmoothElementary r F) :=
  isUniformAddGroup_of_addCommGroup

instance instContinuousSMulComplex : ContinuousSMul ℂ (SmoothElementary r F) :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (SmoothElementary r F) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SmoothElementary r F) :=
  withSeminorms.toLocallyConvexSpace

open scoped ComplexOrder in
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (SmoothElementary r F) :=
  LocallyConvexSpace.of_real

instance instT2Space : T2Space (SmoothElementary r F) := by
  have _ : T1Space (SmoothElementary r F) := withSeminorms.T1_of_separating fun h hh ↦ by
    by_contra! hzero
    refine hh (DFunLike.ext _ _ fun ⟨z, a⟩ ↦ ?_)
    have h0 := norm_apply_le_seminorm 0 h z a; rw [hzero 0] at h0
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  infer_instance

end SmoothElementary

/-! ### Exact inverted Fourier isomorphism `elemInvFourierCLE` and Fréchet coincidence -/

section ElementaryFourierWordLen

private lemma wordLen_equiv_supNorm (r : ℕ) (F : Type*) [CommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] :
    ∃ (C₁ C₂ : ℝ), 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      (∀ (m : Multiplicative (Fin r → ℤ)) (χ : PontryaginDual F),
        1 + (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) (m, χ) : ℝ) ≤
          C₁ * (1 + ‖m.toAdd‖)) ∧
      (∀ (m : Multiplicative (Fin r → ℤ)) (χ : PontryaginDual F),
        1 + ‖m.toAdd‖ ≤
          C₂ * (1 + (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) (m, χ) : ℝ))) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  let kF : ℕ := Fintype.card (PontryaginDual F)
  let eF : Fin kF ≃ PontryaginDual F := (Fintype.equivFin (PontryaginDual F)).symm
  let s : Fin (r + kF) → Multiplicative (Fin r → ℤ) × PontryaginDual F := fun idx ↦
    if h : idx.1 < r then (Multiplicative.ofAdd (Pi.single ⟨idx.1, h⟩ (1 : ℤ)), 1)
    else (1, eF ⟨idx.1 - r, by omega⟩)
  have hpi_decomp (m : Multiplicative (Fin r → ℤ)) :
      (∏ i : Fin r, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (m.toAdd i)) = m := by
    apply Multiplicative.toAdd.injective; rw [toAdd_prod]; simp_rw [toAdd_zpow, toAdd_ofAdd]
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hs : Subgroup.closure (Set.range s) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨m, χ⟩ _
    have hm : (m, (1 : PontryaginDual F)) ∈ Subgroup.closure (Set.range s) := by
      have hprod : (m, (1 : PontryaginDual F)) =
          ∏ i : Fin r, (Multiplicative.ofAdd (Pi.single i (1 : ℤ)), (1 : PontryaginDual F)) ^
            (m.toAdd i) := Prod.ext
        (by rw [Prod.fst_prod]; exact (hpi_decomp m).symm) (by rw [Prod.snd_prod]; simp)
      rw [hprod]
      refine Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ ?_ _
      exact Subgroup.subset_closure ⟨Fin.castAdd kF i, by simp [s, i.2]⟩
    have hχ : ((1 : Multiplicative (Fin r → ℤ)), χ) ∈ Subgroup.closure (Set.range s) :=
      Subgroup.subset_closure ⟨Fin.natAdd r (eF.symm χ), by
        have hnot : ¬ r + (eF.symm χ).1 < r := by omega
        simp [s, hnot]⟩
    rw [show (m, χ) = (m, 1) * (1, χ) by simp]; exact Subgroup.mul_mem _ hm hχ
  have hup_s (m : Multiplicative (Fin r → ℤ)) (χ : PontryaginDual F) :
      (abelianWordLen s hs (m, χ) : ℝ) ≤ r * ‖m.toAdd‖ + 1 := by
    let j₀ : Fin kF := eF.symm χ
    let n : Fin (r + kF) → ℤ := fun idx ↦
      if h : idx.1 < r then m.toAdd ⟨idx.1, h⟩ else if idx.1 - r = j₀.1 then 1 else 0
    have hprod : (∏ idx : Fin (r + kF), s idx ^ n idx) = (m, χ) := by
      rw [Fin.prod_univ_add]
      have h1 : (∏ i : Fin r, s (Fin.castAdd kF i) ^ n (Fin.castAdd kF i)) =
          (m, (1 : PontryaginDual F)) := by
        have ht (i : Fin r) : s (Fin.castAdd kF i) ^ n (Fin.castAdd kF i) =
            (Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ m.toAdd i, (1 : PontryaginDual F)) := by
          simp [s, n, i.2]
        simp_rw [ht]
        exact Prod.ext (by rw [Prod.fst_prod]; exact hpi_decomp m) (by rw [Prod.snd_prod]; simp)
      have h2 : (∏ j : Fin kF, s (Fin.natAdd r j) ^ n (Fin.natAdd r j)) =
          ((1 : Multiplicative (Fin r → ℤ)), χ) := by
        rw [Finset.prod_eq_single j₀]
        · have hnot : ¬ r + j₀.1 < r := by omega
          simp [s, n, hnot, j₀]
        · intro j _ hjj₀
          have hnot : ¬ r + j.1 < r := by omega
          simp [s, n, hnot, show j.1 ≠ j₀.1 from fun h ↦ hjj₀ (Fin.ext h)]
        · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
      rw [h1, h2]; simp
    have hsum : (∑ idx : Fin (r + kF), (n idx).natAbs) = (∑ i : Fin r, (m.toAdd i).natAbs) + 1 := by
      rw [Fin.sum_univ_add]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [n, i.2]
      · rw [Finset.sum_eq_single j₀]
        · have hnot : ¬ r + j₀.1 < r := by omega
          simp [n, hnot]
        · intro j _ hjj₀
          have hnot : ¬ r + j.1 < r := by omega
          simp [n, hnot, show j.1 ≠ j₀.1 from fun h ↦ hjj₀ (Fin.ext h)]
        · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    have hle' : (abelianWordLen s hs (m, χ) : ℝ) ≤ (∑ i : Fin r, ((m.toAdd i).natAbs : ℝ)) + 1 := by
      have hle := abelianWordLen_le_of_prod_zpow_eq s hs hprod; rw [hsum] at hle; exact_mod_cast hle
    have hsum_le : ∑ i : Fin r, ((m.toAdd i).natAbs : ℝ) ≤ r * ‖m.toAdd‖ := by
      calc ∑ i : Fin r, ((m.toAdd i).natAbs : ℝ)
          ≤ ∑ _i : Fin r, ‖m.toAdd‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
            exact norm_le_pi_norm m.toAdd i
        _ = r * ‖m.toAdd‖ := by simp
    linarith
  have hlo_s (m : Multiplicative (Fin r → ℤ)) (χ : PontryaginDual F) :
      ‖m.toAdd‖ ≤ (abelianWordLen s hs (m, χ) : ℝ) := by
    obtain ⟨n, hn, hl⟩ := exists_prod_zpow_eq_and_sum_natAbs_eq_abelianWordLen s hs (m, χ)
    have hfst : m = ∏ idx : Fin (r + kF), (s idx).1 ^ n idx := by
      have h := congrArg Prod.fst hn; rw [Prod.fst_prod] at h
      exact h.symm.trans (Finset.prod_congr rfl fun _ _ ↦ rfl)
    have hcoord (j : Fin r) : m.toAdd j = n (Fin.castAdd kF j) := by
      have hadd := congrArg Multiplicative.toAdd hfst
      rw [toAdd_prod] at hadd; simp_rw [toAdd_zpow] at hadd
      have hj := congrFun hadd j
      rw [Finset.sum_apply, Finset.sum_eq_single (Fin.castAdd kF j)] at hj
      · simpa [s, j.2] using hj
      · intro idx _ hne
        by_cases hlt : idx.1 < r
        · have hneq : (⟨idx.1, hlt⟩ : Fin r) ≠ j := fun h ↦
            hne (Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val h))
          simp [s, hlt, Pi.single_eq_of_ne (Ne.symm hneq)]
        · simp [s, hlt]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro j
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hcoord j, ← hl]
    exact_mod_cast (Finset.single_le_sum (f := fun idx : Fin (r + kF) ↦ (n idx).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.castAdd kF j)))
  obtain ⟨B₁, hB₁1, hB₁⟩ := abelianWordLen_le_mul_of_gen s hs
    (fgGenTuple (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (closure_range_fgGenTuple (Multiplicative (Fin r → ℤ) × PontryaginDual F))
  obtain ⟨B₂, hB₂1, hB₂⟩ := abelianWordLen_le_mul_of_gen
    (fgGenTuple (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (closure_range_fgGenTuple (Multiplicative (Fin r → ℤ) × PontryaginDual F)) s hs
  have hB₁' : (1 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB₁1
  have hB₂' : (1 : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast hB₂1
  refine ⟨(B₁ : ℝ) * (r + 2), (B₂ : ℝ), by nlinarith [Nat.cast_nonneg (α := ℝ) r], hB₂',
    fun m χ ↦ ?_, fun m χ ↦ ?_⟩
  · have h1 : (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) (m, χ) : ℝ) ≤
        (B₁ : ℝ) * (abelianWordLen s hs (m, χ) : ℝ) := by exact_mod_cast hB₁ (m, χ)
    nlinarith [hup_s m χ, norm_nonneg m.toAdd, Nat.cast_nonneg (α := ℝ) r]
  · have h1 : (abelianWordLen s hs (m, χ) : ℝ) ≤
        (B₂ : ℝ) * (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) (m, χ) : ℝ) := by
      exact_mod_cast hB₂ (m, χ)
    nlinarith [hlo_s m χ, Nat.cast_nonneg (α := ℝ)
      (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) (m, χ))]

end ElementaryFourierWordLen

section ElementaryFourier

variable (r : ℕ) (F : Type*) [CommGroup F] [Fintype F]
  [TopologicalSpace F] [DiscreteTopology F]

/-- Inverted Fourier coefficient of `h : SmoothElementary r F` at `(m, χ)`. -/
def elemInvFourierCoeff (h : SmoothElementary r F)
    (p : Multiplicative (Fin r → ℤ) × PontryaginDual F) : ℂ :=
  (Fintype.card F : ℂ)⁻¹ *
    ∑ a : F, (p.2 a : ℂ) * ∫ z : UnitAddTorus (Fin r), UnitAddTorus.mFourier p.1.toAdd z * h (z, a)

omit [DiscreteTopology F] in
private lemma elemInvFourierCoeff_eq_sum_mFourierCoeff (h : SmoothElementary r F)
    (m : Multiplicative (Fin r → ℤ)) (χ : PontryaginDual F) :
    elemInvFourierCoeff r F h (m, χ) =
      (Fintype.card F : ℂ)⁻¹ *
        ∑ a : F, (χ a : ℂ) * UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd) := by
  unfold elemInvFourierCoeff; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg]
  simp_rw [smul_eq_mul]

/-- Rapid decay estimate for `elemInvFourierCoeff r F h`. -/
theorem elemInvFourierCoeff_decay_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : SmoothElementary r F)
      (p : Multiplicative (Fin r → ℤ) × PontryaginDual F),
      (1 + (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) p : ℝ)) ^ k *
        ‖elemInvFourierCoeff r F h p‖ ≤ C * SmoothElementary.seminorm k h := by
  obtain ⟨C₁, _, hC₁1, _, hup, _⟩ := wordLen_equiv_supNorm r F
  refine ⟨C₁ ^ k * 2 ^ (k + 1), by positivity, fun h ⟨m, χ⟩ ↦ ?_⟩
  rw [elemInvFourierCoeff_eq_sum_mFourierCoeff]
  have hnorm_sum : ‖(Fintype.card F : ℂ)⁻¹ *
      ∑ a : F, (χ a : ℂ) * UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd)‖ ≤
      (Fintype.card F : ℝ)⁻¹ *
        ∑ a : F, ‖UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd)‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]; gcongr
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul])
  have hdecay_fiber (a : F) :
      (1 + ‖m.toAdd‖) ^ k * ‖UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd)‖ ≤
        2 ^ (k + 1) * SmoothElementary.seminorm k h := by
    simpa only [norm_neg] using TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
      ((h.contDiff_liftFiber a).of_le (mod_cast le_top))
      (SmoothElementary.derivBound_seminorm k h a) (-m.toAdd)
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (1 + ‖m.toAdd‖) ^ k *
      ‖(Fintype.card F : ℂ)⁻¹ *
        ∑ a : F, (χ a : ℂ) * UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd)‖ ≤
      2 ^ (k + 1) * SmoothElementary.seminorm k h := by
    calc (1 + ‖m.toAdd‖) ^ k * ‖_‖
        ≤ (1 + ‖m.toAdd‖) ^ k * ((Fintype.card F : ℝ)⁻¹ *
            ∑ a : F, ‖UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd)‖) := by gcongr
      _ = (Fintype.card F : ℝ)⁻¹ * ∑ a : F, (1 + ‖m.toAdd‖) ^ k *
            ‖UnitAddTorus.mFourierCoeff (fun z ↦ h (z, a)) (-m.toAdd)‖ := by
          rw [mul_left_comm, Finset.mul_sum]
      _ ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _a : F, (2 ^ (k + 1) * SmoothElementary.seminorm k h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hdecay_fiber a) (by positivity)
      _ = 2 ^ (k + 1) * SmoothElementary.seminorm k h := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]
  calc (1 + (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F) (m, χ) : ℝ)) ^ k * ‖_‖
      ≤ (C₁ * (1 + ‖m.toAdd‖)) ^ k * ‖_‖ := by gcongr; exact hup m χ
    _ = C₁ ^ k * ((1 + ‖m.toAdd‖) ^ k * ‖_‖) := by rw [mul_pow, mul_assoc]
    _ ≤ C₁ ^ k * (2 ^ (k + 1) * SmoothElementary.seminorm k h) := by gcongr
    _ = C₁ ^ k * 2 ^ (k + 1) * SmoothElementary.seminorm k h := by ring

/-- Fourier synthesis on `UnitAddTorus (Fin r) × F`. -/
def elemFourierSynth
    (c : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (p : UnitAddTorus (Fin r) × F) : ℂ :=
  ∑' q : Multiplicative (Fin r → ℤ) × PontryaginDual F,
    c q * (UnitAddTorus.mFourier (-q.1.toAdd) p.1 * star (q.2 p.2 : ℂ))

private lemma elemFourierSynth_eq_tsum_mFourier
    (c : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (z : UnitAddTorus (Fin r)) (a : F) :
    elemFourierSynth r F c (z, a) =
      ∑' n : Fin r → ℤ,
        (∑ χ : PontryaginDual F, c (Multiplicative.ofAdd (-n), χ) * star (χ a : ℂ)) •
          UnitAddTorus.mFourier n z := by
  have hsum : Summable (fun q : Multiplicative (Fin r → ℤ) × PontryaginDual F ↦
      c q * (UnitAddTorus.mFourier (-q.1.toAdd) z * star (q.2 a : ℂ))) :=
    Summable.of_norm (c.summable_norm.congr fun q ↦ by
      rw [norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, norm_star, Circle.norm_coe,
        mul_one, mul_one])
  rw [elemFourierSynth, hsum.tsum_prod,
    ← Equiv.tsum_eq ((Equiv.neg (Fin r → ℤ)).trans Multiplicative.ofAdd)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun χ _ ↦ by
    change c (Multiplicative.ofAdd (-n), χ) *
        (UnitAddTorus.mFourier (-(-n)) z * star (χ a : ℂ)) = _
    rw [neg_neg]; ring

/-- Smoothness and `C^N` derivative bounds for `elemFourierSynth`. -/
theorem elemFourierSynth_smooth_and_bound (N : ℕ) :
    ∃ (K : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ c : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F),
        (∀ a : F, (fun z ↦ elemFourierSynth r F c (z, a)) ∈
          TauCeti.UnitAddTorus.smoothFunctions (Fin r)) ∧
        ∀ a : F, TauCeti.UnitAddTorus.DerivBound N (B * RapidDecaySeq.seminorm K c)
          (fun z ↦ elemFourierSynth r F c (z, a)) := by
  obtain ⟨_, C₂, _, hC₂1, _, hlo⟩ := wordLen_equiv_supNorm r F
  let K : ℕ := N + r + 1; let A : ℝ := 1 + 2 * π * r
  let S_lat : ℝ := ∑' n : Fin r → ℤ, ((1 + ‖n‖) ^ (r + 1))⁻¹
  have hsum_lat : Summable (fun n : Fin r → ℤ ↦ ((1 + ‖n‖) ^ (r + 1))⁻¹) := by
    simpa [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin r)
  let B : ℝ := (Fintype.card (PontryaginDual F) : ℝ) * A ^ N * C₂ ^ K * S_lat
  refine ⟨K, B, by positivity, fun c ↦ ?_⟩
  let b (a : F) (n : Fin r → ℤ) : ℂ :=
    ∑ χ : PontryaginDual F, c (Multiplicative.ofAdd (-n), χ) * star (χ a : ℂ)
  have hb_decay (a : F) (k : ℕ) (n : Fin r → ℤ) :
      (1 + ‖n‖) ^ k * ‖b a n‖ ≤
        (Fintype.card (PontryaginDual F) : ℝ) * C₂ ^ k * RapidDecaySeq.seminorm k c := by
    have h1 : ‖b a n‖ ≤ ∑ χ : PontryaginDual F, ‖c (Multiplicative.ofAdd (-n), χ)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [norm_mul, norm_star, Circle.norm_coe, mul_one])
    have hterm (χ : PontryaginDual F) :
        (1 + ‖n‖) ^ k * ‖c (Multiplicative.ofAdd (-n), χ)‖ ≤
          C₂ ^ k * RapidDecaySeq.seminorm k c := by
      have hlen : 1 + ‖n‖ ≤ C₂ * (1 + (fgWordLen
          (Multiplicative (Fin r → ℤ) × PontryaginDual F) (Multiplicative.ofAdd (-n), χ) : ℝ)) := by
        simpa only [toAdd_ofAdd, norm_neg] using hlo (Multiplicative.ofAdd (-n)) χ
      calc (1 + ‖n‖) ^ k * ‖c (Multiplicative.ofAdd (-n), χ)‖
          ≤ (C₂ * (1 + (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F)
              (Multiplicative.ofAdd (-n), χ) : ℝ))) ^ k * _ := by gcongr
        _ = C₂ ^ k * ((1 + (fgWordLen (Multiplicative (Fin r → ℤ) × PontryaginDual F)
              (Multiplicative.ofAdd (-n), χ) : ℝ)) ^ k * _) := by rw [mul_pow, mul_assoc]
        _ ≤ C₂ ^ k * RapidDecaySeq.seminorm k c := by
            gcongr; exact RapidDecaySeq.weight_mul_norm_le_seminorm k c _
    calc (1 + ‖n‖) ^ k * ‖b a n‖
        ≤ (1 + ‖n‖) ^ k * ∑ χ : PontryaginDual F, ‖c (Multiplicative.ofAdd (-n), χ)‖ := by gcongr
      _ = ∑ χ : PontryaginDual F, (1 + ‖n‖) ^ k * ‖c (Multiplicative.ofAdd (-n), χ)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _χ : PontryaginDual F, (C₂ ^ k * RapidDecaySeq.seminorm k c) :=
          Finset.sum_le_sum fun χ _ ↦ hterm χ
      _ = (Fintype.card (PontryaginDual F) : ℝ) * C₂ ^ k * RapidDecaySeq.seminorm k c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hsmooth : ∀ a : F, (fun z ↦ elemFourierSynth r F c (z, a)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin r) := fun a ↦ by
    rw [show (fun z ↦ elemFourierSynth r F c (z, a)) =
        fun z ↦ ∑' n : Fin r → ℤ, b a n • UnitAddTorus.mFourier n z from
      funext fun z ↦ elemFourierSynth_eq_tsum_mFourier r F c z a]
    refine TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded fun k ↦
      ⟨(Fintype.card (PontryaginDual F) : ℝ) * C₂ ^ k * RapidDecaySeq.seminorm k c, fun n ↦
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k)
          (norm_nonneg _)).trans (hb_decay a k n)⟩
  refine ⟨hsmooth, fun a ↦ TauCeti.UnitAddTorus.derivBound_iff.mpr fun j hj x ↦ ?_⟩
  have hlift : (fun y : Fin r → ℝ ↦ elemFourierSynth r F c (fun i ↦ (y i : UnitAddCircle), a)) =
      fun y : Fin r → ℝ ↦
        ∑' n : Fin r → ℤ, b a n • UnitAddTorus.mFourier n (fun i ↦ (y i : UnitAddCircle)) :=
    funext fun y ↦ elemFourierSynth_eq_tsum_mFourier r F c _ a
  have hterm (k : ℕ) (n : Fin r → ℤ) (y : Fin r → ℝ) :
      ‖iteratedFDeriv ℝ k (fun y : Fin r → ℝ ↦
          b a n • UnitAddTorus.mFourier n (fun i ↦ (y i : UnitAddCircle))) y‖ ≤
        ‖b a n‖ * (2 * π * r * ‖n‖) ^ k := by
    rw [iteratedFDeriv_const_smul_apply'
      (((TauCeti.UnitAddTorus.mem_smoothFunctions.mp
        (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n)).of_le (mod_cast le_top)).contDiffAt),
      norm_smul]
    exact mul_le_mul_of_nonneg_left (by simpa [Fintype.card_fin] using
      TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_le n k y) (norm_nonneg _)
  have hdom (k : ℕ) (hk : k ≤ N) (n : Fin r → ℤ) :
      ‖b a n‖ * (2 * π * r * ‖n‖) ^ k ≤
        (Fintype.card (PontryaginDual F) : ℝ) * A ^ N * C₂ ^ K * RapidDecaySeq.seminorm K c *
          ((1 + ‖n‖) ^ (r + 1))⁻¹ := by
    have hpow1 : (2 * π * r * ‖n‖) ^ k ≤ A ^ N * (1 + ‖n‖) ^ N := by
      have hA_ge : 1 ≤ A := by
        dsimp only [A]; linarith [mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
          (Nat.cast_nonneg (α := ℝ) r)]
      have hbase : 2 * π * r * ‖n‖ ≤ A * (1 + ‖n‖) := by
        dsimp only [A]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) r, norm_nonneg n]
      have hA1 : 1 ≤ A * (1 + ‖n‖) :=
        one_le_mul_of_one_le_of_one_le hA_ge (by linarith [norm_nonneg n])
      calc (2 * π * r * ‖n‖) ^ k
          ≤ (A * (1 + ‖n‖)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ ≤ (A * (1 + ‖n‖)) ^ N := pow_le_pow_right₀ hA1 hk
        _ = A ^ N * (1 + ‖n‖) ^ N := mul_pow _ _ _
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖b a n‖ * (2 * π * r * ‖n‖) ^ k * (1 + ‖n‖) ^ (r + 1)
        ≤ ‖b a n‖ * (A ^ N * (1 + ‖n‖) ^ N) * (1 + ‖n‖) ^ (r + 1) := by gcongr
      _ = A ^ N * ((1 + ‖n‖) ^ K * ‖b a n‖) := by dsimp only [K]; rw [pow_add]; ring
      _ ≤ A ^ N * ((Fintype.card (PontryaginDual F) : ℝ) * C₂ ^ K * RapidDecaySeq.seminorm K c) :=
          mul_le_mul_of_nonneg_left (hb_decay a K n) (by positivity)
      _ = _ := by ring
  have hv (k : ℕ) (hk : (k : ℕ∞) ≤ N) :
      Summable (fun n : Fin r → ℤ ↦ ‖b a n‖ * (2 * π * r * ‖n‖) ^ k) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ hdom k (by exact_mod_cast hk) n)
      (hsum_lat.mul_left _)
  have hcd (n : Fin r → ℤ) : ContDiff ℝ ((N : ℕ∞) : WithTop ℕ∞) (fun y : Fin r → ℝ ↦
      b a n • UnitAddTorus.mFourier n (fun i ↦ (y i : UnitAddCircle))) :=
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.mp
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n)).const_smul (b a n)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [hlift, iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := N) hcd hv (fun k n y _ ↦ hterm k n y)
    (k := j) (by exact_mod_cast hj) x]
  refine (tsum_of_norm_bounded (hsum_lat.mul_left _).hasSum fun n ↦
    (hterm j n x).trans (hdom j hj n)).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [B, S_lat]; ring

/-- Left inverse identity: `elemFourierSynth` recovers `h` from `elemInvFourierCoeff r F h`. -/
theorem elemFourierSynth_elemInvFourierCoeff (h : SmoothElementary r F)
    (c : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (hc : ∀ p, c p = elemInvFourierCoeff r F h p) (z : UnitAddTorus (Fin r)) (a : F) :
    elemFourierSynth r F c (z, a) = h (z, a) := by
  classical
  rw [elemFourierSynth_eq_tsum_mFourier]
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoeff (n : Fin r → ℤ) :
      (∑ χ : PontryaginDual F, c (Multiplicative.ofAdd (-n), χ) * star (χ a : ℂ)) =
        UnitAddTorus.mFourierCoeff (fun w ↦ h (w, a)) n := by
    simp_rw [hc, elemInvFourierCoeff_eq_sum_mFourierCoeff, toAdd_ofAdd, neg_neg,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (b : F) :
        (∑ χ : PontryaginDual F,
          (Fintype.card F : ℂ)⁻¹ * ((χ b : ℂ) *
            UnitAddTorus.mFourierCoeff (fun w ↦ h (w, b)) n) * star (χ a : ℂ)) =
          ((Fintype.card F : ℂ)⁻¹ * if a = b then (Fintype.card F : ℂ) else 0) *
            UnitAddTorus.mFourierCoeff (fun w ↦ h (w, b)) n := by
      have hpull : (∑ χ : PontryaginDual F,
          (Fintype.card F : ℂ)⁻¹ * ((χ b : ℂ) *
            UnitAddTorus.mFourierCoeff (fun w ↦ h (w, b)) n) * star (χ a : ℂ)) =
          ((Fintype.card F : ℂ)⁻¹ * ∑ χ : PontryaginDual F, star (χ a : ℂ) * (χ b : ℂ)) *
            UnitAddTorus.mFourierCoeff (fun w ↦ h (w, b)) n := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, sum_char_pontryaginDual_star_mul_eq_ite a b]
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · simp [hcard]
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hcoeff]
  exact (Pi.hasSum.mp
    (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier (h.smooth' a)) z).tsum_eq

/-- Right inverse identity: `elemInvFourierCoeff` recovers `c` from `elemFourierSynth r F c`. -/
theorem elemInvFourierCoeff_elemFourierSynth
    (c : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (hs : ∀ a : F, (fun z ↦ elemFourierSynth r F c (z, a)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin r))
    (p : Multiplicative (Fin r → ℤ) × PontryaginDual F) :
    elemInvFourierCoeff r F ⟨elemFourierSynth r F c, hs⟩ p = c p := by
  classical
  rcases p with ⟨m, χ⟩
  rw [elemInvFourierCoeff_eq_sum_mFourierCoeff]
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfiber (a : F) :
      UnitAddTorus.mFourierCoeff (fun z ↦ elemFourierSynth r F c (z, a)) (-m.toAdd) =
        ∑ ψ : PontryaginDual F, c (m, ψ) * star (ψ a : ℂ) := by
    rw [show (fun z ↦ elemFourierSynth r F c (z, a)) = fun z ↦ ∑' n : Fin r → ℤ,
        (∑ ψ : PontryaginDual F, c (Multiplicative.ofAdd (-n), ψ) * star (ψ a : ℂ)) •
          UnitAddTorus.mFourier n z from funext fun z ↦ elemFourierSynth_eq_tsum_mFourier r F c z a]
    have hsum_b : Summable (fun n : Fin r → ℤ ↦
        ‖∑ ψ : PontryaginDual F, c (Multiplicative.ofAdd (-n), ψ) * star (ψ a : ℂ)‖) := by
      have h1 : Summable (fun n : Fin r → ℤ ↦
          ∑ ψ : PontryaginDual F, ‖c (Multiplicative.ofAdd (-n), ψ)‖) := by
        refine summable_sum fun ψ _ ↦ ?_
        have hinj : Function.Injective
            (fun n : Fin r → ℤ ↦ (Multiplicative.ofAdd (-n), ψ)) := fun _ _ h ↦
          neg_injective (by simpa using congrArg (fun q : Multiplicative (Fin r → ℤ) ×
            PontryaginDual F ↦ q.1.toAdd) h)
        exact c.summable_norm.comp_injective hinj
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [norm_mul, norm_star, Circle.norm_coe, mul_one])
    rw [TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum_b (-m.toAdd)]
    simp only [neg_neg, ofAdd_toAdd]
  have hrew : (∑ a : F, (χ a : ℂ) *
      UnitAddTorus.mFourierCoeff
        (fun z ↦ (SmoothElementary.mk (elemFourierSynth r F c) hs) (z, a)) (-m.toAdd)) =
      ∑ a : F, ∑ ψ : PontryaginDual F, (χ a : ℂ) * (c (m, ψ) * star (ψ a : ℂ)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [show (fun z ↦
      (SmoothElementary.mk (elemFourierSynth r F c) hs) (z, a)) =
        fun z ↦ elemFourierSynth r F c (z, a) from rfl, hfiber a, Finset.mul_sum]
  rw [hrew, Finset.sum_comm]
  have hinner (ψ : PontryaginDual F) :
      (∑ a : F, (χ a : ℂ) * (c (m, ψ) * star (ψ a : ℂ))) =
        (if ψ = χ then (Fintype.card F : ℂ) else 0) * c (m, ψ) := by
    have hpull : (∑ a : F, (χ a : ℂ) * (c (m, ψ) * star (ψ a : ℂ))) =
        (∑ a : F, star (ψ a : ℂ) * (χ a : ℂ)) * c (m, ψ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_pontryaginDual_star_mul_eq_ite ψ χ]
  simp_rw [hinner]
  rw [Finset.sum_eq_single χ]
  · simp [hcard]
  · intro ψ _ hψχ; simp [hψχ]
  · intro hmem; exact absurd (Finset.mem_univ χ) hmem

/-- **Inverted Fourier isomorphism on compact elementary abelian Lie groups**. -/
def elemInvFourierCLE :
    SmoothElementary r F ≃L[ℂ]
      RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F) :=
  let fwd : SmoothElementary r F →ₗ[ℂ]
      RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F) :=
    { toFun := fun h ↦
        ⟨elemInvFourierCoeff r F h, fun k ↦ by
          obtain ⟨C, _, hC⟩ := elemInvFourierCoeff_decay_bound r F k
          exact ⟨C * SmoothElementary.seminorm k h, fun p ↦ hC h p⟩⟩
      map_add' := fun f g ↦ DFunLike.ext _ _ fun ⟨m, χ⟩ ↦ by
        change elemInvFourierCoeff r F (f + g) (m, χ) =
          elemInvFourierCoeff r F f (m, χ) + elemInvFourierCoeff r F g (m, χ)
        rw [elemInvFourierCoeff_eq_sum_mFourierCoeff, elemInvFourierCoeff_eq_sum_mFourierCoeff,
          elemInvFourierCoeff_eq_sum_mFourierCoeff, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hfib : UnitAddTorus.mFourierCoeff (fun z ↦ (f + g) (z, a)) (-m.toAdd) =
            UnitAddTorus.mFourierCoeff (fun z ↦ f (z, a)) (-m.toAdd) +
              UnitAddTorus.mFourierCoeff (fun z ↦ g (z, a)) (-m.toAdd) :=
          UnitAddTorus.mFourierCoeff_add
            (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (f.smooth' a))
            (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (g.smooth' a)) (-m.toAdd)
        rw [hfib, mul_add]
      map_smul' := fun c f ↦ DFunLike.ext _ _ fun ⟨m, χ⟩ ↦ by
        change elemInvFourierCoeff r F (c • f) (m, χ) = c * elemInvFourierCoeff r F f (m, χ)
        rw [elemInvFourierCoeff_eq_sum_mFourierCoeff, elemInvFourierCoeff_eq_sum_mFourierCoeff,
          mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hfib : UnitAddTorus.mFourierCoeff (fun z ↦ (c • f) (z, a)) (-m.toAdd) =
            c * UnitAddTorus.mFourierCoeff (fun z ↦ f (z, a)) (-m.toAdd) :=
          UnitAddTorus.mFourierCoeff_smul c (fun z ↦ f (z, a)) (-m.toAdd)
        rw [hfib]; ring }
  let inv : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F) →ₗ[ℂ]
      SmoothElementary r F :=
    { toFun := fun c ↦
        ⟨elemFourierSynth r F c,
          ((elemFourierSynth_smooth_and_bound r F 0).choose_spec.choose_spec.2 c).1⟩
      map_add' := fun a b ↦ DFunLike.ext _ _ fun ⟨z, x⟩ ↦ by
        change elemFourierSynth r F (a + b) (z, x) =
          elemFourierSynth r F a (z, x) + elemFourierSynth r F b (z, x)
        have hsum (u : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F)) :
            Summable (fun q : Multiplicative (Fin r → ℤ) × PontryaginDual F ↦
              u q * (UnitAddTorus.mFourier (-q.1.toAdd) z * star (q.2 x : ℂ))) :=
          Summable.of_norm (u.summable_norm.congr fun q ↦ by
            rw [norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, norm_star,
              Circle.norm_coe, mul_one, mul_one])
        simp only [elemFourierSynth, RapidDecaySeq.add_apply, add_mul]
        exact (hsum a).tsum_add (hsum b)
      map_smul' := fun z a ↦ DFunLike.ext _ _ fun ⟨w, x⟩ ↦ by
        change elemFourierSynth r F (z • a) (w, x) = z * elemFourierSynth r F a (w, x)
        simp only [elemFourierSynth, RapidDecaySeq.smul_apply, smul_eq_mul, mul_assoc]
        exact tsum_mul_left }
  { toLinearEquiv :=
      { toLinearMap := fwd, invFun := inv
        left_inv := fun h ↦ DFunLike.ext _ _ fun ⟨z, a⟩ ↦
          elemFourierSynth_elemInvFourierCoeff r F h (fwd h) (fun _ ↦ rfl) z a
        right_inv := fun c ↦ DFunLike.ext _ _ fun p ↦
          elemInvFourierCoeff_elemFourierSynth r F c _ p }
    continuous_toFun := WithSeminorms.continuous_of_isBounded SmoothElementary.withSeminorms
      RapidDecaySeq.withSeminorms fwd fun k ↦ by
        obtain ⟨C, hC0, hC⟩ := elemInvFourierCoeff_decay_bound r F k
        refine ⟨{k}, C.toNNReal, fun h ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
          Real.coe_toNNReal C hC0]
        exact (RapidDecaySeq.seminorm_le_iff k (fwd h)).mpr fun p ↦ hC h p
    continuous_invFun := WithSeminorms.continuous_of_isBounded RapidDecaySeq.withSeminorms
      SmoothElementary.withSeminorms inv fun N ↦ by
        obtain ⟨K, B, hB0, hB⟩ := elemFourierSynth_smooth_and_bound r F N
        refine ⟨{K}, B.toNNReal, fun c ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
          Real.coe_toNNReal B hB0]
        exact (SmoothElementary.seminorm_le_iff N (inv c)).mpr (hB c).2 }

@[simp] theorem elemInvFourierCLE_apply (h : SmoothElementary r F)
    (m : Multiplicative (Fin r → ℤ)) (χ : PontryaginDual F) :
    (elemInvFourierCLE r F h) (m, χ) =
      (Fintype.card F : ℂ)⁻¹ * ∑ a : F, (χ a : ℂ) *
        ∫ z : UnitAddTorus (Fin r), UnitAddTorus.mFourier m.toAdd z * h (z, a) := rfl

@[simp] theorem elemInvFourierCLE_symm_apply
    (c : RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F))
    (z : UnitAddTorus (Fin r)) (a : F) :
    (elemInvFourierCLE r F).symm c (z, a) =
      ∑' q : Multiplicative (Fin r → ℤ) × PontryaginDual F,
        c q * (UnitAddTorus.mFourier (-q.1.toAdd) z * star (q.2 a : ℂ)) := rfl

end ElementaryFourier

namespace SmoothElementary

variable {r : ℕ} {F : Type*} [CommGroup F] [Fintype F]

instance instCompleteSpace : CompleteSpace (SmoothElementary r F) := by
  let _ : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  let e := elemInvFourierCLE r F
  let ue : SmoothElementary r F ≃ᵤ
      RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun :=
        uniformContinuous_of_continuousAt_zero e.toLinearMap.toAddMonoidHom
          e.continuous.continuousAt
      uniformContinuous_invFun :=
        uniformContinuous_of_continuousAt_zero e.symm.toLinearMap.toAddMonoidHom
          e.symm.continuous.continuousAt }
  exact ue.completeSpace_iff.mpr inferInstance

instance instIsFrechetSpace : IsFrechetSpace ℂ (SmoothElementary r F) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

end SmoothElementary

section SmoothElementaryBridge

variable (r : ℕ) (F : Type*) [CommGroup F] [Fintype F]
  [TopologicalSpace F] [DiscreteTopology F]

/-- **Exact Fréchet and pointwise coincidence** between classical smoothness `SmoothElementary r F`
and Bruhat's spectral space `CompactSmoothSub (Multiplicative (UnitAddTorus (Fin r)) × F) ⊤`. -/
def smoothElementaryEquivCompactSmoothSub :
    SmoothElementary r F ≃L[ℂ]
      CompactSmoothSub (Multiplicative (UnitAddTorus (Fin r)) × F) ⊤ :=
  (elemInvFourierCLE r F).trans <|
    (RapidDecaySeq.congrMulEquiv (elemDualEquivTop r F)).trans
      (compactInvFourierCLE (Multiplicative (UnitAddTorus (Fin r)) × F) ⊤).symm

@[simp] theorem smoothElementaryEquivCompactSmoothSub_apply (h : SmoothElementary r F)
    (z : Multiplicative (UnitAddTorus (Fin r))) (a : F) :
    smoothElementaryEquivCompactSmoothSub r F h (z, a) = h (z.toAdd, a) := by
  have h1 : smoothElementaryEquivCompactSmoothSub r F h (z, a) =
      fourierSynth (Multiplicative (UnitAddTorus (Fin r)) × F) ⊤
        (RapidDecaySeq.congrMulEquiv (elemDualEquivTop r F) (elemInvFourierCLE r F h)) (z, a) :=
    rfl
  rw [h1, fourierSynth_def, ← Equiv.tsum_eq (elemDualEquivTop r F).toEquiv]
  have hterm (p : Multiplicative (Fin r → ℤ) × PontryaginDual F) :
      RapidDecaySeq.congrMulEquiv (elemDualEquivTop r F) (elemInvFourierCLE r F h)
          ((elemDualEquivTop r F).toEquiv p) *
            star ((((elemDualEquivTop r F).toEquiv p).1 (z, a) : Circle) : ℂ) =
        (elemInvFourierCLE r F h) p *
          (UnitAddTorus.mFourier (-p.1.toAdd) z.toAdd * star (p.2 a : ℂ)) := by
    change RapidDecaySeq.congrMulEquiv (elemDualEquivTop r F) (elemInvFourierCLE r F h)
        (elemDualEquivTop r F p) * star (((elemDualEquivTop r F p).1 (z, a) : Circle) : ℂ) = _
    rw [RapidDecaySeq.congrMulEquiv_apply, MulEquiv.symm_apply_apply,
      coe_elemDualEquivTop_apply, star_mul', UnitAddTorus.mFourier_neg, RCLike.star_def]
  rw [tsum_congr hterm]
  simpa only [elemInvFourierCLE_symm_apply] using
    congrArg (fun f : SmoothElementary r F ↦ f (z.toAdd, a))
      ((elemInvFourierCLE r F).symm_apply_apply h)

@[simp] theorem smoothElementaryEquivCompactSmoothSub_symm_apply
    (f : CompactSmoothSub (Multiplicative (UnitAddTorus (Fin r)) × F) ⊤)
    (z : UnitAddTorus (Fin r)) (a : F) :
    (smoothElementaryEquivCompactSmoothSub r F).symm f (z, a) =
      f (Multiplicative.ofAdd z, a) := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply, toAdd_ofAdd] using
    (smoothElementaryEquivCompactSmoothSub_apply r F
      ((smoothElementaryEquivCompactSmoothSub r F).symm f) (Multiplicative.ofAdd z) a).symm

end SmoothElementaryBridge

/-! ### Concrete non-vacuity witness on `T^1 × (ℤ / 2ℤ)` -/

/-- Concrete nontrivial witness on `r = 1, F = Multiplicative (ZMod 2)`: the constant function `1`
is nonzero, has trivial Fourier coefficient `1`, and maps to `1` under
`smoothElementaryEquivCompactSmoothSub`. -/
theorem nonvacuity_smoothElementary_torus_zmod2 :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    ∃ h : SmoothElementary 1 (Multiplicative (ZMod 2)),
      h ≠ 0 ∧
      (elemInvFourierCLE 1 (Multiplicative (ZMod 2)) h) (1, 1) = 1 ∧
      smoothElementaryEquivCompactSmoothSub 1 (Multiplicative (ZMod 2)) h
        (Multiplicative.ofAdd 0, 1) = 1 := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let h : SmoothElementary 1 (Multiplicative (ZMod 2)) :=
    ⟨fun _ ↦ 1, fun _ ↦ TauCeti.UnitAddTorus.mem_smoothFunctions.mpr contDiff_const⟩
  refine ⟨h, fun h0 ↦ ?_, ?_, by rw [smoothElementaryEquivCompactSmoothSub_apply]; rfl⟩
  · have := congrArg (fun f : SmoothElementary 1 (Multiplicative (ZMod 2)) ↦ f (0, 1)) h0
    simp [h] at this
  · rw [elemInvFourierCLE_apply]
    have hint : (∫ z : UnitAddTorus (Fin 1),
        UnitAddTorus.mFourier (1 : Multiplicative (Fin 1 → ℤ)).toAdd z * (1 : ℂ)) = 1 := by
      simp [UnitAddTorus.mFourier_zero, integral_const]
    have hcard : (Fintype.card (Multiplicative (ZMod 2)) : ℂ) ≠ 0 := by simp
    calc (Fintype.card (Multiplicative (ZMod 2)) : ℂ)⁻¹ *
          ∑ a : Multiplicative (ZMod 2), ((1 : PontryaginDual (Multiplicative (ZMod 2))) a : ℂ) *
            ∫ z : UnitAddTorus (Fin 1),
              UnitAddTorus.mFourier (1 : Multiplicative (Fin 1 → ℤ)).toAdd z * h (z, a)
        = (Fintype.card (Multiplicative (ZMod 2)) : ℂ)⁻¹ *
            ∑ _a : Multiplicative (ZMod 2), (1 : ℂ) := by
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [PontryaginDual.one_apply, Circle.coe_one, one_mul]
          exact hint
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]

end HarmonicAnalysis.SchwartzBruhat
