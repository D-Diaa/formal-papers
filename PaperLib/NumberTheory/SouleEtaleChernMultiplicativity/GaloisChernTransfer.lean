module

public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.TateTwistCohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula

/-!
# Galois Restriction, Norm Corestriction, and Projection Formulas on Mod-$m$ Tate Twists

This module develops functorial Galois transfer operations and projection formulas for
`ModMTateTwist` and Kummer / $\mathrm{GL}_n$ first Chern classes under standard Lean axioms,
building on `PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.TateTwistCohomology`:

1. **Tate-twist coefficient equivalence across field embeddings**:
   `modMTateTwistCoeffEquiv` identifying $\mu_m(F^{\mathrm{s}})^{\otimes n} \simeq_+
   \mu_m(L^{\mathrm{s}})^{\otimes n}$ equivariantly along $G_L \simeq \mathrm{Gal}(F^{\mathrm{s}} /
   \sigma(L))$ and preserving `modMTateTwistMulPairing`.
2. **Degree-$1$ Kummer restriction, norm corestriction, and $\mathrm{GL}_n$ transfer**:
   `modMTateTwistH1AddEquiv`, `modMTateTwistKummerRes`, `modMTateTwistKummerCor`,
   `kummerFirstChern_res`, `glFirstChern_res`, `kummerFirstChern_cor_norm`, and
   `glFirstChern_cor_norm`.
3. **General-twist transfer, coefficient naturality, and $(a, b)$ projection formula**:
   `modMTateTwistRes1`, `modMTateTwistCor1`, `modMTateTwistCor2`, their naturality laws
   (`modMTateTwistRes1_coeffMap`, `modMTateTwistCor1_coeffMap`, `modMTateTwistCor2_coeffMap`),
   the $(a, b)$ projection formula `modMTateTwistCup_projection11`, and the $(1, 1)$ Kummer
   projection laws `kummerCup_projection11` and `kummerCup_projection11_kummerFirstChern`.
4. **Non-vacuity witnesses** over $\mathbb{Q}$ and the quadratic cyclotomic field
   $\mathbb{Q}(\zeta_4)$.
-/

public section

open CategoryTheory
open TauCeti (AbsoluteGaloisGroup)

universe u v

namespace NumberTheory.SouleEtaleChernMultiplicativity

section GaloisTransfer

open TauCeti.ContCohomology

local instance instLocallyCompactAbsoluteGaloisGroup (K : Type*) [Field K] :
    LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  locallyCompact_absoluteGaloisGroup K

section CoeffEquiv

variable (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
  (σ : L →ₐ[F] SeparableClosure F)

/-- Equivariant additive equivalence $\mu_m(F^{\mathrm{s}})^{\otimes n} \simeq_+
\mu_m(L^{\mathrm{s}})^{\otimes n}$ induced componentwise by `TauCeti.kummerCoeffMap`. -/
noncomputable def modMTateTwistCoeffEquiv (m n : ℕ) :
    ModMTateTwist F m n ≃+ ModMTateTwist L m n where
  toFun x := ⟨PiTensorProduct.map
    (fun _ : Fin n ↦ (TauCeti.kummerCoeffMap F m L σ).toZModLinearMap (n := m)) x.toTensor⟩
  invFun y := ⟨PiTensorProduct.map
    (fun _ : Fin n ↦ (TauCeti.kummerCoeffMapSymm F m L σ).toZModLinearMap (n := m)) y.toTensor⟩
  map_add' _ _ := by ext; simp [ModMTateTwist.toTensor_add]
  left_inv x := by
    apply ModMTateTwist.ext
    induction x using ModMTateTwist.induction_on with
    | smul_tprod r f =>
      change PiTensorProduct.map _ (PiTensorProduct.map _
        (r • PiTensorProduct.tprod (ZMod m) f)) = r • PiTensorProduct.tprod (ZMod m) f
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      congr 2; funext i; exact TauCeti.kummerCoeffMapSymm_kummerCoeffMap F m L σ (f i)
    | add _ _ hx hy =>
      simp only [ModMTateTwist.toTensor_add, map_add] at hx hy ⊢
      rw [hx, hy]
  right_inv y := by
    apply ModMTateTwist.ext
    induction y using ModMTateTwist.induction_on with
    | smul_tprod r g =>
      change PiTensorProduct.map _ (PiTensorProduct.map _
        (r • PiTensorProduct.tprod (ZMod m) g)) = r • PiTensorProduct.tprod (ZMod m) g
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      congr 2; funext i; exact TauCeti.kummerCoeffMap_kummerCoeffMapSymm F m L σ (g i)
    | add _ _ hx hy =>
      simp only [ModMTateTwist.toTensor_add, map_add] at hx hy ⊢
      rw [hx, hy]

@[simp, grind =] theorem modMTateTwistCoeffEquiv_smul_tprod (m n : ℕ) (r : ZMod m)
    (f : Fin n → TauCeti.KummerCoeff F m) :
    modMTateTwistCoeffEquiv F L σ m n (r • ModMTateTwist.tprod F f) =
      r • ModMTateTwist.tprod L (fun i ↦ TauCeti.kummerCoeffMap F m L σ (f i)) := by
  ext; change PiTensorProduct.map _ (r • PiTensorProduct.tprod (ZMod m) f) =
    r • PiTensorProduct.tprod (ZMod m) _
  rw [map_smul, PiTensorProduct.map_tprod]; rfl

@[simp, grind =] theorem modMTateTwistCoeffEquiv_symm_smul_tprod (m n : ℕ) (r : ZMod m)
    (g : Fin n → TauCeti.KummerCoeff L m) :
    (modMTateTwistCoeffEquiv F L σ m n).symm (r • ModMTateTwist.tprod L g) =
      r • ModMTateTwist.tprod F (fun i ↦ TauCeti.kummerCoeffMapSymm F m L σ (g i)) := by
  ext; change PiTensorProduct.map _ (r • PiTensorProduct.tprod (ZMod m) g) =
    r • PiTensorProduct.tprod (ZMod m) _
  rw [map_smul, PiTensorProduct.map_tprod]; rfl

/-- Equivariance of `modMTateTwistCoeffEquiv` along `G_L ≃ₜ* Gal(Fˢ/σ(L))`. -/
theorem modMTateTwistCoeffEquiv_galois_smul (m n : ℕ) (g : AbsoluteGaloisGroup L)
    (x : ModMTateTwist F m n) :
    modMTateTwistCoeffEquiv F L σ m n
        ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ :
          AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g • x) =
      g • modMTateTwistCoeffEquiv F L σ m n x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r f =>
    rw [Subgroup.smul_def, smul_comm, modMTateTwist_smul_tprod, modMTateTwistCoeffEquiv_smul_tprod,
      modMTateTwistCoeffEquiv_smul_tprod, smul_comm g r, modMTateTwist_smul_tprod]
    congr 3; funext i; rw [← Subgroup.smul_def]; exact TauCeti.kummerCoeffMap_smul F m L σ g (f i)
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Equivariance of `(modMTateTwistCoeffEquiv).symm` along `Gal(Fˢ/σ(L)) ≃ₜ* G_L`. -/
theorem modMTateTwistCoeffEquiv_symm_galois_smul (m n : ℕ) (h : ↥σ.fieldRange.fixingSubgroup)
    (y : ModMTateTwist L m n) :
    (modMTateTwistCoeffEquiv F L σ m n).symm
        (((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L) h • y) =
      h • (modMTateTwistCoeffEquiv F L σ m n).symm y := by
  induction y using ModMTateTwist.induction_on with
  | smul_tprod r f =>
    rw [smul_comm, modMTateTwist_smul_tprod, modMTateTwistCoeffEquiv_symm_smul_tprod,
      modMTateTwistCoeffEquiv_symm_smul_tprod, smul_comm h r, Subgroup.smul_def,
      modMTateTwist_smul_tprod]
    congr 3; funext i
    exact (TauCeti.kummerCoeffMapSymm_smul F m L σ h (f i)).trans (Subgroup.smul_def h _)
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Compatibility of `modMTateTwistCoeffEquiv` with the twist-addition pairing. -/
theorem modMTateTwistCoeffEquiv_mulPairing (m a b : ℕ)
    (x : ModMTateTwist F m a) (y : ModMTateTwist F m b) :
    modMTateTwistCoeffEquiv F L σ m (a + b) ((modMTateTwistMulPairing F m a b).bil x y) =
      (modMTateTwistMulPairing L m a b).bil
        (modMTateTwistCoeffEquiv F L σ m a x) (modMTateTwistCoeffEquiv F L σ m b y) := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r p =>
    induction y using ModMTateTwist.induction_on with
    | smul_tprod s q =>
      rw [modMTateTwistMulPairing_bil_smul_tprod, modMTateTwistCoeffEquiv_smul_tprod,
        modMTateTwistCoeffEquiv_smul_tprod, modMTateTwistCoeffEquiv_smul_tprod,
        modMTateTwistMulPairing_bil_smul_tprod]
      congr 2; funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [← modMTateTwistMulBiadd_apply] at hy₁ hy₂ ⊢
      simp only [map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [← modMTateTwistMulBiadd_apply] at hx₁ hx₂ ⊢
    simp only [map_add, AddMonoidHom.add_apply, hx₁, hx₂]

/-- Compatibility of `(modMTateTwistCoeffEquiv).symm` with the twist-addition pairing. -/
theorem modMTateTwistCoeffEquiv_symm_mulPairing (m a b : ℕ)
    (x : ModMTateTwist L m a) (y : ModMTateTwist L m b) :
    (modMTateTwistCoeffEquiv F L σ m (a + b)).symm ((modMTateTwistMulPairing L m a b).bil x y) =
      (modMTateTwistMulPairing F m a b).bil
        ((modMTateTwistCoeffEquiv F L σ m a).symm x)
        ((modMTateTwistCoeffEquiv F L σ m b).symm y) := by
  rw [← modMTateTwistMulBiadd_apply, ← modMTateTwistMulBiadd_apply]
  apply (modMTateTwistCoeffEquiv F L σ m (a + b)).injective
  rw [AddEquiv.apply_symm_apply]
  have hm := modMTateTwistCoeffEquiv_mulPairing F L σ m a b
    ((modMTateTwistCoeffEquiv F L σ m a).symm x) ((modMTateTwistCoeffEquiv F L σ m b).symm y)
  rw [← modMTateTwistMulBiadd_apply, ← modMTateTwistMulBiadd_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hm
  exact hm.symm

/-- In twist $n = 1$, `modMTateTwistCoeffEquiv` corresponds to `TauCeti.kummerCoeffMap` under
`modMTateTwistOneAddEquiv`. -/
theorem modMTateTwistCoeffEquiv_one_eq (m : ℕ) (x : ModMTateTwist F m 1) :
    modMTateTwistCoeffEquiv F L σ m 1 x =
      (modMTateTwistOneAddEquiv L m).symm
        (TauCeti.kummerCoeffMap F m L σ (modMTateTwistOneAddEquiv F m x)) := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r f =>
    rw [modMTateTwistCoeffEquiv_smul_tprod, modMTateTwistOneAddEquiv_smul_zmod,
      modMTateTwistOneAddEquiv_tprod]
    have hsm : TauCeti.kummerCoeffMap F m L σ (r • f 0) =
        r • TauCeti.kummerCoeffMap F m L σ (f 0) :=
      ((TauCeti.kummerCoeffMap F m L σ).toZModLinearMap (n := m)).map_smul r (f 0)
    rw [hsm, modMTateTwistOneAddEquiv_symm_smul_zmod, modMTateTwistOneAddEquiv_symm_apply]
    congr 2; funext i; rw [Fin.eq_zero i]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- In twist $n = 1$, `(modMTateTwistCoeffEquiv ...).symm` corresponds to
`TauCeti.kummerCoeffMapSymm` under `modMTateTwistOneAddEquiv`. -/
theorem modMTateTwistCoeffEquiv_symm_one_eq (m : ℕ) (y : ModMTateTwist L m 1) :
    (modMTateTwistCoeffEquiv F L σ m 1).symm y =
      (modMTateTwistOneAddEquiv F m).symm
        (TauCeti.kummerCoeffMapSymm F m L σ (modMTateTwistOneAddEquiv L m y)) := by
  apply (modMTateTwistCoeffEquiv F L σ m 1).injective
  rw [AddEquiv.apply_symm_apply, modMTateTwistCoeffEquiv_one_eq, AddEquiv.apply_symm_apply,
    TauCeti.kummerCoeffMap_kummerCoeffMapSymm, AddEquiv.symm_apply_apply]

section H1Transport

variable {L σ}

private theorem modMTateTwistOneAddEquiv_symm_smul (m : ℕ) (g : AbsoluteGaloisGroup F)
    (x : TauCeti.KummerCoeff F m) :
    (modMTateTwistOneAddEquiv F m).symm (g • x) =
      g • (modMTateTwistOneAddEquiv F m).symm x :=
  (modMTateTwistOneAddEquiv F m).injective (by
    rw [AddEquiv.apply_symm_apply, modMTateTwistOneAddEquiv_smul, AddEquiv.apply_symm_apply])

private noncomputable def modMTateTwistOneAddEquivHom (m : ℕ) :
    ModMTateTwist F m 1 →+[AbsoluteGaloisGroup F] TauCeti.KummerCoeff F m where
  toAddMonoidHom := (modMTateTwistOneAddEquiv F m).toAddMonoidHom
  map_smul' := modMTateTwistOneAddEquiv_smul F m

private noncomputable def modMTateTwistOneAddEquivSymmHom (m : ℕ) :
    TauCeti.KummerCoeff F m →+[AbsoluteGaloisGroup F] ModMTateTwist F m 1 where
  toAddMonoidHom := (modMTateTwistOneAddEquiv F m).symm.toAddMonoidHom
  map_smul' := modMTateTwistOneAddEquiv_symm_smul F m

/-- Additive equivalence transporting `H¹(G_F, μ_m)` to `H¹_cont(G_F, μ_m^{⊗ 1})` via
`explicitCoeff1Equiv` and `explicitH1AddEquivContinuousCohomology`. -/
noncomputable def modMTateTwistH1AddEquiv (m : ℕ) :
    H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) ≃+
      continuousCohomology 1 (modMTateTwistRep F m 1) :=
  (explicitCoeff1Equiv (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
    (modMTateTwistOneAddEquiv F m).symm continuous_of_discreteTopology
    continuous_of_discreteTopology (modMTateTwistOneAddEquiv_symm_smul F m)).trans
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m 1))

private theorem modMTateTwistH1AddEquiv_eq_explicitCoeff1 (m : ℕ)
    (x : H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    modMTateTwistH1AddEquiv F m x =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
        (explicitCoeff1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
          (modMTateTwistOneAddEquivSymmHom F m) continuous_of_discreteTopology x) := by
  rw [modMTateTwistH1AddEquiv, AddEquiv.trans_apply, explicitCoeff1Equiv_apply]
  congr 2

private theorem modMTateTwistH1AddEquiv_symm_eq_explicitCoeff1 (m : ℕ)
    (x : continuousCohomology 1 (modMTateTwistRep F m 1)) :
    (modMTateTwistH1AddEquiv F m).symm x =
      explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
        (modMTateTwistOneAddEquivHom F m) continuous_of_discreteTopology
        ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (ModMTateTwist F m 1)).symm x) := by
  rw [modMTateTwistH1AddEquiv, AddEquiv.symm_trans_apply, explicitCoeff1Equiv_symm_apply]
  congr 1

/-- Transporting `TauCeti.kummerMap` along `modMTateTwistH1AddEquiv` recovers
`kummerFirstChern`. -/
@[grind =] theorem modMTateTwistH1AddEquiv_kummerMap (m : ℕ) (hm : IsUnit (m : F))
    (u : Fˣ) :
    modMTateTwistH1AddEquiv F m (Multiplicative.toAdd (TauCeti.kummerMap F m hm u)) =
      Multiplicative.toAdd (kummerFirstChern F m hm u) := by
  have hinv : (modMTateTwistOneIso F m).inv =
      TauCeti.ofDiscreteModuleMap
        (modMTateTwistOneAddEquivSymmHom F m).toAddMonoidHom.toIntLinearMap
        (fun g n ↦ map_smul (modMTateTwistOneAddEquivSymmHom F m) g n) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (v : TauCeti.KummerCoeff F m) ↦ ?_)
    have h1 := modMTateTwistOneIso_inv_hom_apply F m v
    have h2 := TauCeti.ofDiscreteModuleMap_hom_apply
      (modMTateTwistOneAddEquivSymmHom F m).toAddMonoidHom.toIntLinearMap
      (fun g n ↦ map_smul (modMTateTwistOneAddEquivSymmHom F m) g n) v
    exact h1.trans h2.symm
  rw [modMTateTwistH1AddEquiv_eq_explicitCoeff1,
    ← explicitH1AddEquivContinuousCohomology_coeffMap, ← hinv,
    ← TauCeti.explicitIso_kummerMap, kummerFirstChern_def]

end H1Transport

end CoeffEquiv

/-- Restriction on $H_{\mathrm{cont}}^1(-, \mu_m^{\otimes 1})$ along a field embedding
$\sigma : L \hookrightarrow_F F^{\mathrm{s}}$, transported from `TauCeti.kummerRes`. -/
noncomputable def modMTateTwistKummerRes (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m : ℕ) :
    Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) →*
      Multiplicative (continuousCohomology 1 (modMTateTwistRep L m 1)) :=
  (modMTateTwistH1AddEquiv L m).toMultiplicative.toMonoidHom.comp
    ((TauCeti.kummerRes F m L σ).comp
      (modMTateTwistH1AddEquiv F m).symm.toMultiplicative.toMonoidHom)

/-- Corestriction on $H_{\mathrm{cont}}^1(-, \mu_m^{\otimes 1})$ along a finite field extension
$L/F$ with embedding $\sigma : L \hookrightarrow_F F^{\mathrm{s}}$, transported from
`TauCeti.kummerCor`. -/
noncomputable def modMTateTwistKummerCor (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ) :
    Multiplicative (continuousCohomology 1 (modMTateTwistRep L m 1)) →*
      Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  (modMTateTwistH1AddEquiv F m).toMultiplicative.toMonoidHom.comp
    ((TauCeti.kummerCor F m L σ).comp
      (modMTateTwistH1AddEquiv L m).symm.toMultiplicative.toMonoidHom)

theorem modMTateTwistKummerRes_apply (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m : ℕ)
    (x : Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1))) :
    Multiplicative.toAdd (modMTateTwistKummerRes F L σ m x) =
      modMTateTwistH1AddEquiv L m
        (Multiplicative.toAdd (TauCeti.kummerRes F m L σ
          (Multiplicative.ofAdd ((modMTateTwistH1AddEquiv F m).symm (Multiplicative.toAdd x))))) :=
  by rfl

theorem modMTateTwistKummerCor_apply (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ)
    (y : Multiplicative (continuousCohomology 1 (modMTateTwistRep L m 1))) :
    Multiplicative.toAdd (modMTateTwistKummerCor F L σ m y) =
      modMTateTwistH1AddEquiv F m
        (Multiplicative.toAdd (TauCeti.kummerCor F m L σ
          (Multiplicative.ofAdd ((modMTateTwistH1AddEquiv L m).symm (Multiplicative.toAdd y))))) :=
  by rfl

/-- Restriction of the Kummer first Chern class sends `u` to the Kummer first Chern class of
`algebraMap F L u`. -/
theorem kummerFirstChern_res (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    modMTateTwistKummerRes F L σ m (kummerFirstChern F m hm u) =
      kummerFirstChern L m (by simpa using hm.map (algebraMap F L))
        (Units.map (algebraMap F L).toMonoidHom u) := by
  apply Multiplicative.toAdd.injective
  rw [modMTateTwistKummerRes_apply, ← modMTateTwistH1AddEquiv_kummerMap F m hm u,
    AddEquiv.symm_apply_apply]
  change modMTateTwistH1AddEquiv L m
      (Multiplicative.toAdd (TauCeti.kummerRes F m L σ (TauCeti.kummerMap F m hm u))) = _
  rw [TauCeti.kummerRes_kummerMap, modMTateTwistH1AddEquiv_kummerMap]

/-- Restriction of the general-linear first Chern class sends `A` to the general-linear first
Chern class of `(algebraMap F L).mapMatrix A`. -/
theorem glFirstChern_res (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ) (hm : IsUnit (m : F)) (A : GL (Fin n) F) :
    modMTateTwistKummerRes F L σ m (glFirstChern F m n hm A) =
      glFirstChern L m n (by simpa using hm.map (algebraMap F L))
        (Units.map (algebraMap F L).mapMatrix.toMonoidHom A) := by
  rw [glFirstChern_def, glFirstChern_def, kummerFirstChern_res]
  congr 1; ext; simp [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]

/-- Corestriction of the Kummer first Chern class along a finite extension equals the Kummer first
Chern class of the field norm `TauCeti.Algebra.normUnits F v`. -/
theorem kummerFirstChern_cor_norm (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ) (hmL : IsUnit (m : L))
    (v : Lˣ) :
    modMTateTwistKummerCor F L σ m (kummerFirstChern L m hmL v) =
      kummerFirstChern F m (TauCeti.isUnit_natCast_of_isUnit_natCast (algebraMap F L) hmL)
        (TauCeti.Algebra.normUnits F v) := by
  apply Multiplicative.toAdd.injective
  rw [modMTateTwistKummerCor_apply, ← modMTateTwistH1AddEquiv_kummerMap L m hmL v,
    AddEquiv.symm_apply_apply]
  change modMTateTwistH1AddEquiv F m
      (Multiplicative.toAdd (TauCeti.kummerCor F m L σ (TauCeti.kummerMap L m hmL v))) = _
  rw [TauCeti.kummerCor_kummerMap, modMTateTwistH1AddEquiv_kummerMap]

/-- Corestriction of the general-linear first Chern class along a finite extension equals the
Kummer first Chern class of `TauCeti.Algebra.normUnits F (det A)`. -/
theorem glFirstChern_cor_norm (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m n : ℕ) (hmL : IsUnit (m : L))
    (A : GL (Fin n) L) :
    modMTateTwistKummerCor F L σ m (glFirstChern L m n hmL A) =
      kummerFirstChern F m (TauCeti.isUnit_natCast_of_isUnit_natCast (algebraMap F L) hmL)
        (TauCeti.Algebra.normUnits F (Matrix.GeneralLinearGroup.det A)) := by
  rw [glFirstChern_def, kummerFirstChern_cor_norm]

private theorem modMTateTwistCoeffEquiv_galois_smul_hom (F : Type u) [Field F] (L : Type v)
    [Field L] [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ)
    (g : AbsoluteGaloisGroup L) (x : ModMTateTwist F m n) :
    (modMTateTwistCoeffEquiv F L σ m n).toAddMonoidHom
        ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ :
          AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g • x) =
      g • (modMTateTwistCoeffEquiv F L σ m n).toAddMonoidHom x :=
  modMTateTwistCoeffEquiv_galois_smul F L σ m n g x

private theorem modMTateTwistCoeffEquiv_symm_galois_smul_hom (F : Type u) [Field F] (L : Type v)
    [Field L] [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ)
    (h : ↥σ.fieldRange.fixingSubgroup) (y : ModMTateTwist L m n) :
    (modMTateTwistCoeffEquiv F L σ m n).symm.toAddMonoidHom
        (((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L) h • y) =
      h • (modMTateTwistCoeffEquiv F L σ m n).symm.toAddMonoidHom y :=
  modMTateTwistCoeffEquiv_symm_galois_smul F L σ m n h y

private theorem explicitMap1_comp_apply
    {G : Type*} [Monoid G] [TopologicalSpace G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : Type*} [Monoid H] [TopologicalSpace H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    {K : Type*} [Monoid K] [TopologicalSpace K]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction K P] [ContinuousSMul K P]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    (x : H1 G M) :
    explicitMap1 H N K P ψ q hq hequivq (explicitMap1 G M H N φ f hf hequiv x) =
      explicitMap1 G M K P (φ.comp ψ) (q.comp f) (hq.comp hf)
        (φ.comp_map_smul ψ f q hequiv hequivq) x :=
  (DFunLike.congr_fun
    (explicitMap1_comp G M H N φ f hf hequiv K P ψ q hq hequivq) x).symm

private theorem explicitMap1_pair_eq
    {G : Type*} [Monoid G] [TopologicalSpace G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : Type*} [Monoid H] [TopologicalSpace H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    {φ ψ : H →ₜ* G} {f q : M →+ N} {hf : Continuous f} {hq : Continuous q}
    {hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m}
    {hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m}
    (hφeq : φ = ψ) (hfeq : f = q) (x : H1 G M) :
    explicitMap1 G M H N φ f hf hφ x = explicitMap1 G M H N ψ q hq hψ x :=
  DFunLike.congr_fun (explicitMap1_congr_of_eq G M H N φ ψ f q hφeq hfeq) x

private theorem explicitMap2_comp_apply
    {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : Type*} [Monoid H] [TopologicalSpace H] [ContinuousMul H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    {K : Type*} [Monoid K] [TopologicalSpace K] [ContinuousMul K]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction K P] [ContinuousSMul K P]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (ψ : K →ₜ* H) (q : N →+ P) (hq : Continuous q)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n)
    (x : H2 G M) :
    explicitMap2 H N K P ψ q hq hequivq (explicitMap2 G M H N φ f hf hequiv x) =
      explicitMap2 G M K P (φ.comp ψ) (q.comp f) (hq.comp hf)
        (φ.comp_map_smul ψ f q hequiv hequivq) x :=
  (DFunLike.congr_fun
    (explicitMap2_comp G M H N φ f hf hequiv K P ψ q hq hequivq) x).symm

private theorem explicitMap2_pair_eq
    {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : Type*} [Monoid H] [TopologicalSpace H] [ContinuousMul H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    {φ ψ : H →ₜ* G} {f q : M →+ N} {hf : Continuous f} {hq : Continuous q}
    {hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m}
    {hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m}
    (hφeq : φ = ψ) (hfeq : f = q) (x : H2 G M) :
    explicitMap2 G M H N φ f hf hφ x = explicitMap2 G M H N ψ q hq hψ x :=
  DFunLike.congr_fun (explicitMap2_congr_of_eq G M H N φ ψ f q hφeq hfeq) x

private theorem explicitCoeff1_comp_explicitMap1
    {G : Type*} [Monoid G] [TopologicalSpace G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : Type*} [Monoid H] [TopologicalSpace H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction H P] [ContinuousSMul H P]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (q : N →+[H] P) (hq : Continuous q) (x : H1 G M) :
    explicitCoeff1 H N q hq (explicitMap1 G M H N φ f hf hequiv x) =
      explicitMap1 G M H P φ (q.toAddMonoidHom.comp f) (hq.comp hf)
        (fun h m ↦ by
          change q (f (φ h • m)) = h • q (f m)
          exact (congrArg q (hequiv h m)).trans (q.map_smul h (f m))) x := by
  rw [explicitCoeff1_eq_explicitMap1]
  refine (DFunLike.congr_fun (explicitMap1_comp G M H N φ f hf hequiv H P
    (ContinuousMonoidHom.id H) q hq (fun h n ↦ q.map_smul h n)) x).symm.trans ?_
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq G M H P _ φ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) rfl) x

private theorem explicitMap1_comp_explicitCoeff1
    {G : Type*} [Monoid G] [TopologicalSpace G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    {H : Type*} [Monoid H] [TopologicalSpace H]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction H P] [ContinuousSMul H P]
    (f : M →+[G] N) (hf : Continuous f)
    (φ : H →ₜ* G) (q : N →+ P) (hq : Continuous q)
    (hequiv : ∀ (h : H) (n : N), q (φ h • n) = h • q n) (x : H1 G M) :
    explicitMap1 G N H P φ q hq hequiv (explicitCoeff1 G M f hf x) =
      explicitMap1 G M H P φ (q.comp f.toAddMonoidHom) (hq.comp hf)
        (fun h m ↦ by
          change q (f (φ h • m)) = h • q (f m)
          exact (congrArg q (f.map_smul (φ h) m)).trans (hequiv h (f m))) x := by
  rw [explicitCoeff1_eq_explicitMap1]
  refine (DFunLike.congr_fun (explicitMap1_comp G M G N (ContinuousMonoidHom.id G) f hf
    (fun g m ↦ f.map_smul g m) H P φ q hq hequiv) x).symm.trans ?_
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq G M H P _ φ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) rfl) x

private theorem explicitMap2_comp_explicitCoeff2
    {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    {H : Type*} [Monoid H] [TopologicalSpace H] [ContinuousMul H]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction H P] [ContinuousSMul H P]
    (f : M →+[G] N) (hf : Continuous f)
    (φ : H →ₜ* G) (q : N →+ P) (hq : Continuous q)
    (hequiv : ∀ (h : H) (n : N), q (φ h • n) = h • q n) (x : H2 G M) :
    explicitMap2 G N H P φ q hq hequiv (explicitCoeff2 G M f hf x) =
      explicitMap2 G M H P φ (q.comp f.toAddMonoidHom) (hq.comp hf)
        (fun h m ↦ by
          change q (f (φ h • m)) = h • q (f m)
          exact (congrArg q (f.map_smul (φ h) m)).trans (hequiv h (f m))) x := by
  rw [explicitCoeff2_eq_explicitMap2]
  refine (DFunLike.congr_fun (explicitMap2_comp G M G N (ContinuousMonoidHom.id G) f hf
    (fun g m ↦ f.map_smul g m) H P φ q hq hequiv) x).symm.trans ?_
  exact DFunLike.congr_fun (explicitMap2_congr_of_eq G M H P _ φ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) rfl) x

private noncomputable def twistMap1Fwd (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ) :
    H1 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m n) →+
      H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m n) :=
  explicitMap1 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m n) (AbsoluteGaloisGroup L)
    (ModMTateTwist L m n) (TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ :
      AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup)
    (modMTateTwistCoeffEquiv F L σ m n).toAddMonoidHom continuous_of_discreteTopology
    (modMTateTwistCoeffEquiv_galois_smul_hom F L σ m n)

private noncomputable def twistMap1Bwd (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ) :
    H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m n) →+
      H1 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m n) :=
  explicitMap1 (AbsoluteGaloisGroup L) (ModMTateTwist L m n) ↥σ.fieldRange.fixingSubgroup
    (ModMTateTwist F m n) ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
      ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
    (modMTateTwistCoeffEquiv F L σ m n).symm.toAddMonoidHom continuous_of_discreteTopology
    (modMTateTwistCoeffEquiv_symm_galois_smul_hom F L σ m n)

private noncomputable def twistMap2Bwd (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ) :
    H2 (AbsoluteGaloisGroup L) (ModMTateTwist L m n) →+
      H2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m n) :=
  explicitMap2 (AbsoluteGaloisGroup L) (ModMTateTwist L m n) ↥σ.fieldRange.fixingSubgroup
    (ModMTateTwist F m n) ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
      ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
    (modMTateTwistCoeffEquiv F L σ m n).symm.toAddMonoidHom continuous_of_discreteTopology
    (modMTateTwistCoeffEquiv_symm_galois_smul_hom F L σ m n)

/-- General-twist restriction on $H_{\mathrm{cont}}^1(-, \mu_m^{\otimes n})$ along
$\sigma : L \hookrightarrow_F F^{\mathrm{s}}$. -/
noncomputable def modMTateTwistRes1 (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ) :
    continuousCohomology 1 (modMTateTwistRep F m n) →+
      continuousCohomology 1 (modMTateTwistRep L m n) :=
  (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
    (ModMTateTwist L m n)).toAddMonoidHom.comp
    ((twistMap1Fwd F L σ m n).comp
      ((explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
          σ.fieldRange.fixingSubgroup).comp
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (ModMTateTwist F m n)).symm.toAddMonoidHom))

/-- General-twist corestriction on $H_{\mathrm{cont}}^1(-, \mu_m^{\otimes n})$ along a finite
extension $L/F$ with embedding $\sigma : L \hookrightarrow_F F^{\mathrm{s}}$. -/
noncomputable def modMTateTwistCor1 (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m n : ℕ) :
    continuousCohomology 1 (modMTateTwistRep L m n) →+
      continuousCohomology 1 (modMTateTwistRep F m n) :=
  (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
    (ModMTateTwist F m n)).toAddMonoidHom.comp
    ((explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
        σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)).comp
      ((twistMap1Bwd F L σ m n).comp
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
          (ModMTateTwist L m n)).symm.toAddMonoidHom))

/-- Corestriction on $H_{\mathrm{cont}}^2(-, \mu_m^{\otimes n})$ along a finite extension
$L/F$ with embedding $\sigma : L \hookrightarrow_F F^{\mathrm{s}}$. -/
noncomputable def modMTateTwistCor2 (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m n : ℕ) :
    continuousCohomology 2 (modMTateTwistRep L m n) →+
      continuousCohomology 2 (modMTateTwistRep F m n) :=
  (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
    (ModMTateTwist F m n)).toAddMonoidHom.comp
    ((explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
        σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)).comp
      ((twistMap2Bwd F L σ m n).comp
        (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
          (ModMTateTwist L m n)).symm.toAddMonoidHom))

private theorem modMTateTwistRes1_apply (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ)
    (c : continuousCohomology 1 (modMTateTwistRep F m n)) :
    modMTateTwistRes1 F L σ m n c =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m n)
        (twistMap1Fwd F L σ m n
          (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
            σ.fieldRange.fixingSubgroup
            ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
              (ModMTateTwist F m n)).symm c))) :=
  rfl

private theorem modMTateTwistCor1_apply (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m n : ℕ)
    (c : continuousCohomology 1 (modMTateTwistRep L m n)) :
    modMTateTwistCor1 F L σ m n c =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
        (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap1Bwd F L σ m n
            ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
              (ModMTateTwist L m n)).symm c))) :=
  rfl

private theorem modMTateTwistCor2_apply (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m n : ℕ)
    (c : continuousCohomology 2 (modMTateTwistRep L m n)) :
    modMTateTwistCor2 F L σ m n c =
      explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
        (explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m n)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap2Bwd F L σ m n
            ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
              (ModMTateTwist L m n)).symm c))) :=
  rfl

private theorem explicit_kummerRes_eq_twistMap1Fwd (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m : ℕ)
    (z : H1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)) :
    explicitCoeff1 (AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m)
        (modMTateTwistOneAddEquivSymmHom L m) continuous_of_discreteTopology
        (explicitMap1 (↥σ.fieldRange.fixingSubgroup) (TauCeti.KummerCoeff F m)
          (AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m)
          (TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ :
            AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup)
          (TauCeti.kummerCoeffMap F m L σ) continuous_of_discreteTopology
          (TauCeti.kummerCoeffMap_smul F m L σ)
          (explicitRes1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
            σ.fieldRange.fixingSubgroup
            (explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
              (modMTateTwistOneAddEquivHom F m) continuous_of_discreteTopology z))) =
      twistMap1Fwd F L σ m 1
        (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
          σ.fieldRange.fixingSubgroup z) := by
  rw [explicitRes1_eq_explicitMap1, explicitRes1_eq_explicitMap1]
  dsimp only [twistMap1Fwd]
  rw [explicitMap1_comp_explicitCoeff1, explicitMap1_comp_apply,
    explicitCoeff1_comp_explicitMap1, explicitMap1_comp_apply]
  refine explicitMap1_pair_eq (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun x ↦ ?_) z
  exact (modMTateTwistCoeffEquiv_one_eq F L σ m x).symm

private theorem modMTateTwistKummerRes_toAdd_eq_explicit (F : Type u) [Field F] (L : Type v)
    [Field L] [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m : ℕ)
    (x : continuousCohomology 1 (modMTateTwistRep F m 1)) :
    Multiplicative.toAdd (modMTateTwistKummerRes F L σ m (Multiplicative.ofAdd x)) =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m 1)
        (twistMap1Fwd F L σ m 1 (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
          σ.fieldRange.fixingSubgroup
          ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
            (ModMTateTwist F m 1)).symm x))) := by
  have h1 :
      Multiplicative.toAdd (modMTateTwistKummerRes F L σ m (Multiplicative.ofAdd x)) =
        modMTateTwistH1AddEquiv L m
          (Multiplicative.toAdd (TauCeti.kummerRes F m L σ
            (Multiplicative.ofAdd ((modMTateTwistH1AddEquiv F m).symm x)))) := by
    rw [modMTateTwistKummerRes_apply, toAdd_ofAdd]
  refine h1.trans ((modMTateTwistH1AddEquiv_eq_explicitCoeff1 L m _).trans (congrArg _ ?_))
  rw [modMTateTwistH1AddEquiv_symm_eq_explicitCoeff1, TauCeti.toAdd_kummerRes, toAdd_ofAdd]
  exact explicit_kummerRes_eq_twistMap1Fwd F L σ m _

private theorem repHom_subgroup_smul {F : Type u} [Field F] {L : Type v} [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) {M N : Type*}
    [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup F) M]
    [AddCommGroup N] [DistribMulAction (AbsoluteGaloisGroup F) N]
    (fF : M →+[AbsoluteGaloisGroup F] N)
    (h : ↥σ.fieldRange.fixingSubgroup) (a : M) :
    fF.toAddMonoidHom ((ContinuousMonoidHom.id (↥σ.fieldRange.fixingSubgroup)) h • a) =
      h • fF.toAddMonoidHom a :=
  fF.map_smul (h : AbsoluteGaloisGroup F) a

private theorem explicit_kummerCor_eq_twistMap1Bwd (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m : ℕ)
    (z : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m 1)) :
    explicitMap1 (AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m)
        (↥σ.fieldRange.fixingSubgroup) (TauCeti.KummerCoeff F m)
        ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
        (TauCeti.kummerCoeffMapSymm F m L σ) continuous_of_discreteTopology
        (TauCeti.kummerCoeffMapSymm_smul F m L σ)
        (explicitCoeff1 (AbsoluteGaloisGroup L) (ModMTateTwist L m 1)
          (modMTateTwistOneAddEquivHom L m) continuous_of_discreteTopology z) =
      explicitMap1 (↥σ.fieldRange.fixingSubgroup) (ModMTateTwist F m 1)
        (↥σ.fieldRange.fixingSubgroup) (TauCeti.KummerCoeff F m)
        (ContinuousMonoidHom.id (↥σ.fieldRange.fixingSubgroup))
        (modMTateTwistOneAddEquivHom F m).toAddMonoidHom continuous_of_discreteTopology
        (repHom_subgroup_smul σ (modMTateTwistOneAddEquivHom F m))
        (twistMap1Bwd F L σ m 1 z) := by
  dsimp only [twistMap1Bwd]
  rw [explicitMap1_comp_explicitCoeff1, explicitMap1_comp_apply]
  refine explicitMap1_pair_eq (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun y ↦ ?_) z
  change TauCeti.kummerCoeffMapSymm F m L σ (modMTateTwistOneAddEquiv L m y) =
    modMTateTwistOneAddEquiv F m ((modMTateTwistCoeffEquiv F L σ m 1).symm y)
  rw [modMTateTwistCoeffEquiv_symm_one_eq, AddEquiv.apply_symm_apply]

private theorem modMTateTwistKummerCor_toAdd_eq_explicit (F : Type u) [Field F] (L : Type v)
    [Field L] [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ)
    (y : continuousCohomology 1 (modMTateTwistRep L m 1)) :
    Multiplicative.toAdd (modMTateTwistKummerCor F L σ m (Multiplicative.ofAdd y)) =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
        (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap1Bwd F L σ m 1
            ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
              (ModMTateTwist L m 1)).symm y))) := by
  have h1 :
      Multiplicative.toAdd (modMTateTwistKummerCor F L σ m (Multiplicative.ofAdd y)) =
        modMTateTwistH1AddEquiv F m
          (Multiplicative.toAdd (TauCeti.kummerCor F m L σ
            (Multiplicative.ofAdd ((modMTateTwistH1AddEquiv L m).symm y)))) := by
    rw [modMTateTwistKummerCor_apply, toAdd_ofAdd]
  refine h1.trans ((modMTateTwistH1AddEquiv_eq_explicitCoeff1 F m _).trans (congrArg _ ?_))
  rw [modMTateTwistH1AddEquiv_symm_eq_explicitCoeff1, TauCeti.toAdd_kummerCor, toAdd_ofAdd]
  rw [explicit_kummerCor_eq_twistMap1Bwd F L σ m _]
  have hnat := explicitCor1_explicitMap1_id (G := AbsoluteGaloisGroup F)
    (M := ModMTateTwist F m 1) (N := TauCeti.KummerCoeff F m) (U := σ.fieldRange.fixingSubgroup)
    (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
    (modMTateTwistOneAddEquivHom F m).toAddMonoidHom continuous_of_discreteTopology
    (modMTateTwistOneAddEquivHom F m).map_smul'
    (twistMap1Bwd F L σ m 1
      ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
        (ModMTateTwist L m 1)).symm y))
  have hexp :
      explicitCor1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (explicitMap1 (↥σ.fieldRange.fixingSubgroup) (ModMTateTwist F m 1)
            (↥σ.fieldRange.fixingSubgroup) (TauCeti.KummerCoeff F m)
            (ContinuousMonoidHom.id (↥σ.fieldRange.fixingSubgroup))
            (modMTateTwistOneAddEquivHom F m).toAddMonoidHom continuous_of_discreteTopology
            (repHom_subgroup_smul σ (modMTateTwistOneAddEquivHom F m))
            (twistMap1Bwd F L σ m 1
              ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
                (ModMTateTwist L m 1)).symm y))) =
        explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
          (modMTateTwistOneAddEquivHom F m) continuous_of_discreteTopology
          (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
            σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
            (twistMap1Bwd F L σ m 1
              ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
                (ModMTateTwist L m 1)).symm y))) := by
    rw [explicitCoeff1_eq_explicitMap1]
    exact hnat
  have hid :
      ∀ w : H1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1),
        explicitCoeff1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
            (modMTateTwistOneAddEquivSymmHom F m) continuous_of_discreteTopology
            (explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
              (modMTateTwistOneAddEquivHom F m) continuous_of_discreteTopology w) = w := by
    intro w
    have hcomp := DFunLike.congr_fun
      (explicitCoeff1_comp (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
        (modMTateTwistOneAddEquivHom F m) (modMTateTwistOneAddEquivSymmHom F m)
        continuous_of_discreteTopology continuous_of_discreteTopology) w
    have hns := explicitCoeff1_eq_nsmul (AbsoluteGaloisGroup F) (ModMTateTwist F m 1)
      ((modMTateTwistOneAddEquivSymmHom F m).comp (modMTateTwistOneAddEquivHom F m))
      (Continuous.comp continuous_of_discreteTopology continuous_of_discreteTopology) (k := 1)
      (fun x ↦ by
        change (modMTateTwistOneAddEquiv F m).symm (modMTateTwistOneAddEquiv F m x) = 1 • x
        rw [AddEquiv.symm_apply_apply, one_smul]) w
    exact hcomp.symm.trans (hns.trans (one_smul ℕ w))
  exact (congrArg _ hexp).trans (hid _)

/-- In twist $n = 1$, `modMTateTwistRes1` agrees with `modMTateTwistKummerRes`. -/
@[simp, grind =] theorem modMTateTwistRes1_one_eq (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m : ℕ)
    (x : continuousCohomology 1 (modMTateTwistRep F m 1)) :
    modMTateTwistRes1 F L σ m 1 x =
      Multiplicative.toAdd (modMTateTwistKummerRes F L σ m (Multiplicative.ofAdd x)) :=
  (modMTateTwistKummerRes_toAdd_eq_explicit F L σ m x).symm

/-- In twist $n = 1$, `modMTateTwistCor1` agrees with `modMTateTwistKummerCor`. -/
@[simp, grind =] theorem modMTateTwistCor1_one_eq (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ)
    (y : continuousCohomology 1 (modMTateTwistRep L m 1)) :
    modMTateTwistCor1 F L σ m 1 y =
      Multiplicative.toAdd (modMTateTwistKummerCor F L σ m (Multiplicative.ofAdd y)) :=
  (modMTateTwistKummerCor_toAdd_eq_explicit F L σ m y).symm

private noncomputable def repHomToDistribMul {K : Type*} [Field K] {m₁ n₁ m₂ n₂ : ℕ}
    (f : modMTateTwistRep K m₁ n₁ ⟶ modMTateTwistRep K m₂ n₂) :
    ModMTateTwist K m₁ n₁ →+[AbsoluteGaloisGroup K] ModMTateTwist K m₂ n₂ where
  toAddMonoidHom := f.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  map_smul' g x := f.hom.isIntertwining g x

private theorem repHom_eq_ofDiscreteModuleMap {K : Type*} [Field K] {m₁ n₁ m₂ n₂ : ℕ}
    (f : modMTateTwistRep K m₁ n₁ ⟶ modMTateTwistRep K m₂ n₂) :
    f = TauCeti.ofDiscreteModuleMap (repHomToDistribMul f).toAddMonoidHom.toIntLinearMap
      (repHomToDistribMul f).map_smul' := by
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (x : ModMTateTwist K m₁ n₁) ↦ ?_)
  exact (TauCeti.ofDiscreteModuleMap_hom_apply
    (repHomToDistribMul f).toAddMonoidHom.toIntLinearMap
    (repHomToDistribMul f).map_smul' x).symm

private theorem explicit_modMTateTwistRes1_coeffMap (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) {m₁ n₁ m₂ n₂ : ℕ}
    (fF : ModMTateTwist F m₁ n₁ →+[AbsoluteGaloisGroup F] ModMTateTwist F m₂ n₂)
    (fL : ModMTateTwist L m₁ n₁ →+[AbsoluteGaloisGroup L] ModMTateTwist L m₂ n₂)
    (hcompat : ∀ x : ModMTateTwist F m₁ n₁,
      modMTateTwistCoeffEquiv F L σ m₂ n₂ (fF x) =
        fL (modMTateTwistCoeffEquiv F L σ m₁ n₁ x))
    (z : H1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)) :
    explicitCoeff1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)
        fL continuous_of_discreteTopology
        (twistMap1Fwd F L σ m₁ n₁
          (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
            σ.fieldRange.fixingSubgroup z)) =
      twistMap1Fwd F L σ m₂ n₂
        (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          σ.fieldRange.fixingSubgroup
          (explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
            fF continuous_of_discreteTopology z)) := by
  rw [explicitRes1_eq_explicitMap1, explicitRes1_eq_explicitMap1]
  dsimp only [twistMap1Fwd]
  rw [explicitMap1_comp_apply, explicitCoeff1_comp_explicitMap1,
    explicitMap1_comp_explicitCoeff1, explicitMap1_comp_apply]
  refine explicitMap1_pair_eq (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun x ↦ ?_) z
  exact (hcompat x).symm

/-- Naturality of `modMTateTwistRes1` with respect to coefficient morphisms compatible with
`modMTateTwistCoeffEquiv`. -/
theorem modMTateTwistRes1_coeffMap (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) {m₁ n₁ m₂ n₂ : ℕ}
    (fF : modMTateTwistRep F m₁ n₁ ⟶ modMTateTwistRep F m₂ n₂)
    (fL : modMTateTwistRep L m₁ n₁ ⟶ modMTateTwistRep L m₂ n₂)
    (hcompat : ∀ x : ModMTateTwist F m₁ n₁,
      modMTateTwistCoeffEquiv F L σ m₂ n₂ (fF.hom x) =
        fL.hom (modMTateTwistCoeffEquiv F L σ m₁ n₁ x))
    (c : continuousCohomology 1 (modMTateTwistRep F m₁ n₁)) :
    TauCeti.ContinuousCohomology.coeffMap fL 1 (modMTateTwistRes1 F L σ m₁ n₁ c) =
      modMTateTwistRes1 F L σ m₂ n₂ (TauCeti.ContinuousCohomology.coeffMap fF 1 c) := by
  let z : H1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁) :=
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)).symm c
  have hc : c = explicitH1AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁) z :=
    ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
      (ModMTateTwist F m₁ n₁)).apply_symm_apply c).symm
  have hL :
      TauCeti.ContinuousCohomology.coeffMap fL 1 (modMTateTwistRes1 F L σ m₁ n₁ c) =
        explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m₂ n₂)
          (explicitCoeff1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)
            (repHomToDistribMul fL) continuous_of_discreteTopology
            (twistMap1Fwd F L σ m₁ n₁
              (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
                σ.fieldRange.fixingSubgroup z))) := by
    rw [modMTateTwistRes1_apply, repHom_eq_ofDiscreteModuleMap fL]
    exact explicitH1AddEquivContinuousCohomology_coeffMap (AbsoluteGaloisGroup L)
      (ModMTateTwist L m₁ n₁) (ModMTateTwist L m₂ n₂) (repHomToDistribMul fL) _
  have hR :
      modMTateTwistRes1 F L σ m₂ n₂ (TauCeti.ContinuousCohomology.coeffMap fF 1 c) =
        explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m₂ n₂)
          (twistMap1Fwd F L σ m₂ n₂
            (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
              σ.fieldRange.fixingSubgroup
              (explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
                (repHomToDistribMul fF) continuous_of_discreteTopology z))) := by
    conv_lhs => rw [hc, repHom_eq_ofDiscreteModuleMap fF]
    rw [explicitH1AddEquivContinuousCohomology_coeffMap (AbsoluteGaloisGroup F)
      (ModMTateTwist F m₁ n₁) (ModMTateTwist F m₂ n₂) (repHomToDistribMul fF) z,
      modMTateTwistRes1_apply, AddEquiv.symm_apply_apply]
  exact hL.trans ((congrArg
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m₂ n₂))
    (explicit_modMTateTwistRes1_coeffMap F L σ (repHomToDistribMul fF) (repHomToDistribMul fL)
      hcompat z)).trans hR.symm)

private theorem explicit_twistMap1Bwd_coeffMap (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) {m₁ n₁ m₂ n₂ : ℕ}
    (fF : ModMTateTwist F m₁ n₁ →+[AbsoluteGaloisGroup F] ModMTateTwist F m₂ n₂)
    (fL : ModMTateTwist L m₁ n₁ →+[AbsoluteGaloisGroup L] ModMTateTwist L m₂ n₂)
    (hcompat : ∀ x : ModMTateTwist F m₁ n₁,
      modMTateTwistCoeffEquiv F L σ m₂ n₂ (fF x) =
        fL (modMTateTwistCoeffEquiv F L σ m₁ n₁ x))
    (z : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)) :
    explicitMap1 (↥σ.fieldRange.fixingSubgroup) (ModMTateTwist F m₁ n₁)
        (↥σ.fieldRange.fixingSubgroup) (ModMTateTwist F m₂ n₂)
        (ContinuousMonoidHom.id (↥σ.fieldRange.fixingSubgroup)) fF.toAddMonoidHom
        continuous_of_discreteTopology (repHom_subgroup_smul σ fF)
        (twistMap1Bwd F L σ m₁ n₁ z) =
      twistMap1Bwd F L σ m₂ n₂
        (explicitCoeff1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁) fL
          continuous_of_discreteTopology z) := by
  dsimp only [twistMap1Bwd]
  rw [explicitMap1_comp_apply, explicitMap1_comp_explicitCoeff1]
  refine explicitMap1_pair_eq (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun y ↦ ?_) z
  apply (modMTateTwistCoeffEquiv F L σ m₂ n₂).injective
  change (modMTateTwistCoeffEquiv F L σ m₂ n₂)
      (fF ((modMTateTwistCoeffEquiv F L σ m₁ n₁).symm y)) =
    (modMTateTwistCoeffEquiv F L σ m₂ n₂)
      ((modMTateTwistCoeffEquiv F L σ m₂ n₂).symm (fL y))
  rw [hcompat, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Naturality of `modMTateTwistCor1` with respect to coefficient morphisms compatible with
`modMTateTwistCoeffEquiv`. -/
theorem modMTateTwistCor1_coeffMap (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] {m₁ n₁ m₂ n₂ : ℕ}
    (fF : modMTateTwistRep F m₁ n₁ ⟶ modMTateTwistRep F m₂ n₂)
    (fL : modMTateTwistRep L m₁ n₁ ⟶ modMTateTwistRep L m₂ n₂)
    (hcompat : ∀ x : ModMTateTwist F m₁ n₁,
      modMTateTwistCoeffEquiv F L σ m₂ n₂ (fF.hom x) =
        fL.hom (modMTateTwistCoeffEquiv F L σ m₁ n₁ x))
    (c : continuousCohomology 1 (modMTateTwistRep L m₁ n₁)) :
    TauCeti.ContinuousCohomology.coeffMap fF 1 (modMTateTwistCor1 F L σ m₁ n₁ c) =
      modMTateTwistCor1 F L σ m₂ n₂ (TauCeti.ContinuousCohomology.coeffMap fL 1 c) := by
  let z : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁) :=
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)).symm c
  have hc : c = explicitH1AddEquivContinuousCohomology
      (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁) z :=
    ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (ModMTateTwist L m₁ n₁)).apply_symm_apply c).symm
  have hL :
      TauCeti.ContinuousCohomology.coeffMap fF 1 (modMTateTwistCor1 F L σ m₁ n₁ c) =
        explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          (explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
            (repHomToDistribMul fF) continuous_of_discreteTopology
            (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
              σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
              (twistMap1Bwd F L σ m₁ n₁ z))) := by
    rw [modMTateTwistCor1_apply, repHom_eq_ofDiscreteModuleMap fF]
    exact explicitH1AddEquivContinuousCohomology_coeffMap (AbsoluteGaloisGroup F)
      (ModMTateTwist F m₁ n₁) (ModMTateTwist F m₂ n₂) (repHomToDistribMul fF) _
  have hR :
      modMTateTwistCor1 F L σ m₂ n₂ (TauCeti.ContinuousCohomology.coeffMap fL 1 c) =
        explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
            σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
            (twistMap1Bwd F L σ m₂ n₂
              (explicitCoeff1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)
                (repHomToDistribMul fL) continuous_of_discreteTopology z))) := by
    conv_lhs => rw [hc, repHom_eq_ofDiscreteModuleMap fL]
    rw [explicitH1AddEquivContinuousCohomology_coeffMap (AbsoluteGaloisGroup L)
      (ModMTateTwist L m₁ n₁) (ModMTateTwist L m₂ n₂) (repHomToDistribMul fL) z,
      modMTateTwistCor1_apply, AddEquiv.symm_apply_apply]
  have h1 := explicit_twistMap1Bwd_coeffMap F L σ (repHomToDistribMul fF)
    (repHomToDistribMul fL) hcompat z
  have h2 := explicitCor1_explicitMap1_id (G := AbsoluteGaloisGroup F) (M := ModMTateTwist F m₁ n₁)
    (N := ModMTateTwist F m₂ n₂) (U := σ.fieldRange.fixingSubgroup)
    (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
    (repHomToDistribMul fF).toAddMonoidHom continuous_of_discreteTopology
    (repHomToDistribMul fF).map_smul' (twistMap1Bwd F L σ m₁ n₁ z)
  have hmid :
      explicitCoeff1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
          (repHomToDistribMul fF) continuous_of_discreteTopology
          (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
            σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
            (twistMap1Bwd F L σ m₁ n₁ z)) =
        explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap1Bwd F L σ m₂ n₂
            (explicitCoeff1 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)
              (repHomToDistribMul fL) continuous_of_discreteTopology z)) := by
    rw [explicitCoeff1_eq_explicitMap1]
    exact h2.symm.trans (congrArg _ h1)
  exact hL.trans ((congrArg
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂))
    hmid).trans hR.symm)

private theorem explicit_twistMap2Bwd_coeffMap (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) {m₁ n₁ m₂ n₂ : ℕ}
    (fF : ModMTateTwist F m₁ n₁ →+[AbsoluteGaloisGroup F] ModMTateTwist F m₂ n₂)
    (fL : ModMTateTwist L m₁ n₁ →+[AbsoluteGaloisGroup L] ModMTateTwist L m₂ n₂)
    (hcompat : ∀ x : ModMTateTwist F m₁ n₁,
      modMTateTwistCoeffEquiv F L σ m₂ n₂ (fF x) =
        fL (modMTateTwistCoeffEquiv F L σ m₁ n₁ x))
    (z : H2 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)) :
    explicitMap2 (↥σ.fieldRange.fixingSubgroup) (ModMTateTwist F m₁ n₁)
        (↥σ.fieldRange.fixingSubgroup) (ModMTateTwist F m₂ n₂)
        (ContinuousMonoidHom.id (↥σ.fieldRange.fixingSubgroup)) fF.toAddMonoidHom
        continuous_of_discreteTopology (repHom_subgroup_smul σ fF)
        (twistMap2Bwd F L σ m₁ n₁ z) =
      twistMap2Bwd F L σ m₂ n₂
        (explicitCoeff2 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁) fL
          continuous_of_discreteTopology z) := by
  dsimp only [twistMap2Bwd]
  rw [explicitMap2_comp_apply, explicitMap2_comp_explicitCoeff2]
  refine explicitMap2_pair_eq (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext fun y ↦ ?_) z
  apply (modMTateTwistCoeffEquiv F L σ m₂ n₂).injective
  change (modMTateTwistCoeffEquiv F L σ m₂ n₂)
      (fF ((modMTateTwistCoeffEquiv F L σ m₁ n₁).symm y)) =
    (modMTateTwistCoeffEquiv F L σ m₂ n₂)
      ((modMTateTwistCoeffEquiv F L σ m₂ n₂).symm (fL y))
  rw [hcompat, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Naturality of `modMTateTwistCor2` with respect to coefficient morphisms compatible with
`modMTateTwistCoeffEquiv`. -/
theorem modMTateTwistCor2_coeffMap (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] {m₁ n₁ m₂ n₂ : ℕ}
    (fF : modMTateTwistRep F m₁ n₁ ⟶ modMTateTwistRep F m₂ n₂)
    (fL : modMTateTwistRep L m₁ n₁ ⟶ modMTateTwistRep L m₂ n₂)
    (hcompat : ∀ x : ModMTateTwist F m₁ n₁,
      modMTateTwistCoeffEquiv F L σ m₂ n₂ (fF.hom x) =
        fL.hom (modMTateTwistCoeffEquiv F L σ m₁ n₁ x))
    (c : continuousCohomology 2 (modMTateTwistRep L m₁ n₁)) :
    TauCeti.ContinuousCohomology.coeffMap fF 2 (modMTateTwistCor2 F L σ m₁ n₁ c) =
      modMTateTwistCor2 F L σ m₂ n₂ (TauCeti.ContinuousCohomology.coeffMap fL 2 c) := by
  let z : H2 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁) :=
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)).symm c
  have hc : c = explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁) z :=
    ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (ModMTateTwist L m₁ n₁)).apply_symm_apply c).symm
  have hL :
      TauCeti.ContinuousCohomology.coeffMap fF 2 (modMTateTwistCor2 F L σ m₁ n₁ c) =
        explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          (explicitCoeff2 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
            (repHomToDistribMul fF) continuous_of_discreteTopology
            (explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
              σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
              (twistMap2Bwd F L σ m₁ n₁ z))) := by
    rw [modMTateTwistCor2_apply, repHom_eq_ofDiscreteModuleMap fF]
    exact explicitH2AddEquivContinuousCohomology_coeffMap (AbsoluteGaloisGroup F)
      (ModMTateTwist F m₁ n₁) (ModMTateTwist F m₂ n₂) (repHomToDistribMul fF) _
  have hR :
      modMTateTwistCor2 F L σ m₂ n₂ (TauCeti.ContinuousCohomology.coeffMap fL 2 c) =
        explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          (explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
            σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
            (twistMap2Bwd F L σ m₂ n₂
              (explicitCoeff2 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)
                (repHomToDistribMul fL) continuous_of_discreteTopology z))) := by
    conv_lhs => rw [hc, repHom_eq_ofDiscreteModuleMap fL]
    rw [explicitH2AddEquivContinuousCohomology_coeffMap (AbsoluteGaloisGroup L)
      (ModMTateTwist L m₁ n₁) (ModMTateTwist L m₂ n₂) (repHomToDistribMul fL) z,
      modMTateTwistCor2_apply, AddEquiv.symm_apply_apply]
  have h1 := explicit_twistMap2Bwd_coeffMap F L σ (repHomToDistribMul fF)
    (repHomToDistribMul fL) hcompat z
  have h2 := explicitCor2_explicitMap2_id (G := AbsoluteGaloisGroup F) (M := ModMTateTwist F m₁ n₁)
    (N := ModMTateTwist F m₂ n₂) (U := σ.fieldRange.fixingSubgroup)
    (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
    (repHomToDistribMul fF).toAddMonoidHom continuous_of_discreteTopology
    (repHomToDistribMul fF).map_smul' (twistMap2Bwd F L σ m₁ n₁ z)
  have hmid :
      explicitCoeff2 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
          (repHomToDistribMul fF) continuous_of_discreteTopology
          (explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m₁ n₁)
            σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
            (twistMap2Bwd F L σ m₁ n₁ z)) =
        explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap2Bwd F L σ m₂ n₂
            (explicitCoeff2 (AbsoluteGaloisGroup L) (ModMTateTwist L m₁ n₁)
              (repHomToDistribMul fL) continuous_of_discreteTopology z)) := by
    rw [explicitCoeff2_eq_explicitMap2]
    exact h2.symm.trans (congrArg _ h1)
  exact hL.trans ((congrArg
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m₂ n₂))
    hmid).trans hR.symm)

private theorem twistMap1Bwd_twistMap1Fwd (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m n : ℕ)
    (w : H1 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m n)) :
    twistMap1Bwd F L σ m n (twistMap1Fwd F L σ m n w) = w := by
  dsimp only [twistMap1Bwd, twistMap1Fwd]
  rw [explicitMap1_comp_apply]
  rw [explicitMap1_pair_eq (ψ := ContinuousMonoidHom.id _) (q := AddMonoidHom.id _)
    (hq := continuous_id) (hψ := fun _ _ ↦ rfl)
    (ContinuousMonoidHom.ext fun h ↦
      (TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).apply_symm_apply h)
    (AddMonoidHom.ext fun x ↦ (modMTateTwistCoeffEquiv F L σ m n).symm_apply_apply x),
    explicitMap1_id ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m n), AddMonoidHom.id_apply]

private theorem modMTateTwistMulBiadd_smul_subgroup (F : Type u) [Field F] {L : Type v} [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m a b : ℕ)
    (g : ↥σ.fieldRange.fixingSubgroup) (p : ModMTateTwist F m a) (q : ModMTateTwist F m b) :
    modMTateTwistMulBiadd F m a b (g • p) (g • q) = g • modMTateTwistMulBiadd F m a b p q :=
  modMTateTwistMulBiadd_smul F m a b (g : AbsoluteGaloisGroup F) p q

private theorem twistMap2Bwd_explicitCup11 (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (m a b : ℕ)
    (x : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m a))
    (y : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m b)) :
    twistMap2Bwd F L σ m (a + b)
        (explicitCup11 (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
          (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
          continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b) x y) =
      explicitCup11 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a) (ModMTateTwist F m b)
        (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
        continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b)
        (twistMap1Bwd F L σ m a x) (twistMap1Bwd F L σ m b y) := by
  induction x using QuotientAddGroup.induction_on with
  | H α =>
    induction y using QuotientAddGroup.induction_on with
    | H β =>
      have hc₀ : ∃ c₀ : Z2 (AbsoluteGaloisGroup L) (ModMTateTwist L m (a + b)),
          explicitCup11 (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
              (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
              continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b)
              (α : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m a))
              (β : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m b)) =
            (c₀ : H2 (AbsoluteGaloisGroup L) (ModMTateTwist L m (a + b))) ∧
          ∀ q, (c₀ : AbsoluteGaloisGroup L × AbsoluteGaloisGroup L →
              ModMTateTwist L m (a + b)) q =
            modMTateTwistMulBiadd L m a b ((α : _ → _) q.1) (q.1 • (β : _ → _) q.2) :=
        ⟨⟨fun q ↦ modMTateTwistMulBiadd L m a b ((α : _ → _) q.1) (q.1 • (β : _ → _) q.2),
            cup11_mem_Z2 (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
              (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
              continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b) α.2 β.2⟩,
          explicitCup11_mk (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
            (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
            continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b) α β,
          fun _ ↦ rfl⟩
      obtain ⟨c₀, hc₀_eq, hc₀_val⟩ := hc₀
      dsimp only [twistMap2Bwd, twistMap1Bwd]
      have hα' : ∃ α' : Z1 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a),
          explicitMap1 (AbsoluteGaloisGroup L) (ModMTateTwist L m a)
              ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a)
              ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
                ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
              (modMTateTwistCoeffEquiv F L σ m a).symm.toAddMonoidHom
              continuous_of_discreteTopology
              (modMTateTwistCoeffEquiv_symm_galois_smul_hom F L σ m a) (α : H1 _ _) =
            (α' : H1 _ _) ∧
          ∀ g, (α' : ↥σ.fieldRange.fixingSubgroup → ModMTateTwist F m a) g =
            (modMTateTwistCoeffEquiv F L σ m a).symm ((α : _ → _)
              ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm g)) :=
        ⟨_, explicitMap1_mk _ _ _ _ _ _ _ _ α,
          fun g ↦ by rw [coe_cocyclesMap1, cochainsMap1_apply]; rfl⟩
      obtain ⟨α', hα'_eq, hα'_val⟩ := hα'
      have hβ' : ∃ β' : Z1 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m b),
          explicitMap1 (AbsoluteGaloisGroup L) (ModMTateTwist L m b)
              ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m b)
              ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
                ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
              (modMTateTwistCoeffEquiv F L σ m b).symm.toAddMonoidHom
              continuous_of_discreteTopology
              (modMTateTwistCoeffEquiv_symm_galois_smul_hom F L σ m b) (β : H1 _ _) =
            (β' : H1 _ _) ∧
          ∀ h, (β' : ↥σ.fieldRange.fixingSubgroup → ModMTateTwist F m b) h =
            (modMTateTwistCoeffEquiv F L σ m b).symm ((β : _ → _)
              ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm h)) :=
        ⟨_, explicitMap1_mk _ _ _ _ _ _ _ _ β,
          fun h ↦ by rw [coe_cocyclesMap1, cochainsMap1_apply]; rfl⟩
      obtain ⟨β', hβ'_eq, hβ'_val⟩ := hβ'
      have hc₁ : ∃ c₁ : Z2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b)),
          explicitCup11 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a) (ModMTateTwist F m b)
              (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
              continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b)
              (α' : H1 _ _) (β' : H1 _ _) =
            (c₁ : H2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b))) ∧
          ∀ q, (c₁ : ↥σ.fieldRange.fixingSubgroup × ↥σ.fieldRange.fixingSubgroup →
              ModMTateTwist F m (a + b)) q =
            modMTateTwistMulBiadd F m a b ((α' : _ → _) q.1) (q.1 • (β' : _ → _) q.2) :=
        ⟨⟨fun (q : ↥σ.fieldRange.fixingSubgroup × ↥σ.fieldRange.fixingSubgroup) ↦
            modMTateTwistMulBiadd F m a b ((α' : _ → _) q.1) (q.1 • (β' : _ → _) q.2),
            cup11_mem_Z2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a)
              (ModMTateTwist F m b) (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
              continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b)
              α'.2 β'.2⟩,
          explicitCup11_mk ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a)
            (ModMTateTwist F m b) (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
            continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b) α' β',
          fun _ ↦ rfl⟩
      obtain ⟨c₁, hc₁_eq, hc₁_val⟩ := hc₁
      have hLHS :
          twistMap2Bwd F L σ m (a + b)
              (explicitCup11 (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
                (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
                continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b)
                (α : H1 _ _) (β : H1 _ _)) =
            (cocyclesMap2 (AbsoluteGaloisGroup L) (ModMTateTwist L m (a + b))
                ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b))
                ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
                  ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
                (modMTateTwistCoeffEquiv F L σ m (a + b)).symm.toAddMonoidHom
                continuous_of_discreteTopology
                (modMTateTwistCoeffEquiv_symm_galois_smul_hom F L σ m (a + b)) c₀ :
              H2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b))) := by
        dsimp only [twistMap2Bwd]
        exact (congrArg _ hc₀_eq).trans
          (explicitMap2_mk (AbsoluteGaloisGroup L) (ModMTateTwist L m (a + b))
            ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b)) _ _ _ _ c₀)
      have hRHS :
          explicitCup11 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a) (ModMTateTwist F m b)
              (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
              continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b)
              (twistMap1Bwd F L σ m a (α : H1 _ _)) (twistMap1Bwd F L σ m b (β : H1 _ _)) =
            (c₁ : H2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b))) := by
        dsimp only [twistMap1Bwd]
        exact (congrArg₂ (fun u v ↦
          explicitCup11 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a)
            (ModMTateTwist F m b) (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
            continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b) u v)
          hα'_eq hβ'_eq).trans hc₁_eq
      refine hLHS.trans ((congrArg
        (fun z : Z2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b)) ↦
          (z : H2 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m (a + b))))
        (Subtype.ext ?_)).trans hRHS.symm)
      refine funext fun ⟨g, h⟩ ↦ ?_
      rw [coe_cocyclesMap2, cochainsMap2_apply, hc₀_val, hc₁_val, hα'_val, hβ'_val]
      simp only [AddEquiv.coe_toAddMonoidHom]
      have hbil : ∀ (p : ModMTateTwist L m a) (q : ModMTateTwist L m b),
          (modMTateTwistCoeffEquiv F L σ m (a + b)).symm (modMTateTwistMulBiadd L m a b p q) =
            modMTateTwistMulBiadd F m a b ((modMTateTwistCoeffEquiv F L σ m a).symm p)
              ((modMTateTwistCoeffEquiv F L σ m b).symm q) := fun p q ↦ by
        simpa only [modMTateTwistMulBiadd_apply] using
          modMTateTwistCoeffEquiv_symm_mulPairing F L σ m a b p q
      rw [hbil]
      have hsm := modMTateTwistCoeffEquiv_symm_galois_smul F L σ m b g
        ((β : AbsoluteGaloisGroup L → ModMTateTwist L m b)
          ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm h))
      exact congrArg (modMTateTwistMulBiadd F m a b
        ((modMTateTwistCoeffEquiv F L σ m a).symm
          ((α : AbsoluteGaloisGroup L → ModMTateTwist L m a)
            ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup F L σ).symm g)))) hsm

private theorem explicit_cup_projection11_twisted (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m a b : ℕ)
    (x' : H1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a))
    (y' : H1 (AbsoluteGaloisGroup L) (ModMTateTwist L m b)) :
    explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b))
        σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
        (twistMap2Bwd F L σ m (a + b)
          (explicitCup11 (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
            (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
            continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b)
            (twistMap1Fwd F L σ m a
              (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
                σ.fieldRange.fixingSubgroup x')) y')) =
      explicitCup11 (AbsoluteGaloisGroup F) (ModMTateTwist F m a) (ModMTateTwist F m b)
        (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
        continuous_of_discreteTopology (modMTateTwistMulBiadd_smul F m a b) x'
        (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m b)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap1Bwd F L σ m b y')) := by
  have h1 := congrArg
    (explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b))
      σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ))
    (twistMap2Bwd_explicitCup11 F L σ m a b
      (twistMap1Fwd F L σ m a
        (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
          σ.fieldRange.fixingSubgroup x')) y')
  have h2 := congrArg
    (fun w ↦ explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b))
      σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
      (explicitCup11 ↥σ.fieldRange.fixingSubgroup (ModMTateTwist F m a) (ModMTateTwist F m b)
        (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
        continuous_of_discreteTopology (modMTateTwistMulBiadd_smul_subgroup F σ m a b)
        w (twistMap1Bwd F L σ m b y')))
    (twistMap1Bwd_twistMap1Fwd F L σ m a
      (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
        σ.fieldRange.fixingSubgroup x'))
  have h3 := explicitCup_projection11 (AbsoluteGaloisGroup F)
    (ModMTateTwist F m a) (ModMTateTwist F m b) (ModMTateTwist F m (a + b))
    σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
    (modMTateTwistMulBiadd F m a b) continuous_of_discreteTopology
    (modMTateTwistMulBiadd_smul F m a b) x' (twistMap1Bwd F L σ m b y')
  exact h1.trans (h2.trans h3)

/-- **General $(a, b)$ cup-product projection formula on mod-$m$ Tate twists**: for any finite
extension $L/F$ with embedding $\sigma : L \hookrightarrow_F F^{\mathrm{s}}$ and classes
$x \in H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes a})$,
$y \in H_{\mathrm{cont}}^1(G_L, \mu_m^{\otimes b})$,
$$\mathrm{Cor}_{L/F}\!\left(\mathrm{Res}_{L/F}(x) \smile y\right) =
x \smile \mathrm{Cor}_{L/F}(y).$$ -/
theorem modMTateTwistCup_projection11 (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m a b : ℕ)
    (x : continuousCohomology 1 (modMTateTwistRep F m a))
    (y : continuousCohomology 1 (modMTateTwistRep L m b)) :
    modMTateTwistCor2 F L σ m (a + b)
        ((modMTateTwistMulPairing L m a b).cup 1 1 (modMTateTwistRes1 F L σ m a x) y) =
      (modMTateTwistMulPairing F m a b).cup 1 1 x (modMTateTwistCor1 F L σ m b y) := by
  let x' :=
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m a)).symm x
  let y' :=
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m b)).symm y
  have hx :
      x = explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m a) x' :=
    ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
      (ModMTateTwist F m a)).apply_symm_apply x).symm
  have hy :
      y = explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m b) y' :=
    ((explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (ModMTateTwist L m b)).apply_symm_apply y).symm
  have hres : modMTateTwistRes1 F L σ m a x =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m a)
        (twistMap1Fwd F L σ m a
          (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
            σ.fieldRange.fixingSubgroup x')) := rfl
  have hcor : modMTateTwistCor1 F L σ m b y =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m b)
        (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m b)
          σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
          (twistMap1Bwd F L σ m b y')) := rfl
  have hLcup :
      (modMTateTwistMulPairing L m a b).cup 1 1 (modMTateTwistRes1 F L σ m a x) y =
        explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L) (ModMTateTwist L m (a + b))
          (explicitCup11 (AbsoluteGaloisGroup L) (ModMTateTwist L m a) (ModMTateTwist L m b)
            (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
            continuous_of_discreteTopology (modMTateTwistMulBiadd_smul L m a b)
            (twistMap1Fwd F L σ m a
              (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
                σ.fieldRange.fixingSubgroup x')) y') := by
    conv_lhs => rw [hres, hy, modMTateTwistMulPairing_eq]
    exact explicitAddEquiv_cup11 (AbsoluteGaloisGroup L) (ModMTateTwist L m a)
      (ModMTateTwist L m b) (ModMTateTwist L m (a + b)) (modMTateTwistMulBiadd L m a b)
      (modMTateTwistMulBiadd_smul L m a b)
      (twistMap1Fwd F L σ m a
        (explicitRes1 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
          σ.fieldRange.fixingSubgroup x')) y'
  have hRcup :
      (modMTateTwistMulPairing F m a b).cup 1 1 x (modMTateTwistCor1 F L σ m b y) =
        explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b))
          (explicitCup11 (AbsoluteGaloisGroup F) (ModMTateTwist F m a) (ModMTateTwist F m b)
            (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
            continuous_of_discreteTopology (modMTateTwistMulBiadd_smul F m a b) x'
            (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m b)
              σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
              (twistMap1Bwd F L σ m b y'))) := by
    conv_lhs => rw [hx, hcor, modMTateTwistMulPairing_eq]
    exact explicitAddEquiv_cup11 (AbsoluteGaloisGroup F) (ModMTateTwist F m a)
      (ModMTateTwist F m b) (ModMTateTwist F m (a + b)) (modMTateTwistMulBiadd F m a b)
      (modMTateTwistMulBiadd_smul F m a b) x'
      (explicitCor1 (AbsoluteGaloisGroup F) (ModMTateTwist F m b)
        σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
        (twistMap1Bwd F L σ m b y'))
  have hcor2 : ∀ w : H2 (AbsoluteGaloisGroup L) (ModMTateTwist L m (a + b)),
      modMTateTwistCor2 F L σ m (a + b)
          (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
            (ModMTateTwist L m (a + b)) w) =
        explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b))
          (explicitCor2 (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b))
            σ.fieldRange.fixingSubgroup (TauCeti.isOpen_fixingSubgroup_fieldRange F L σ)
            (twistMap2Bwd F L σ m (a + b) w)) := fun w ↦ by
    rw [modMTateTwistCor2_apply, AddEquiv.symm_apply_apply]
  exact (congrArg (modMTateTwistCor2 F L σ m (a + b)) hLcup).trans
    ((hcor2 _).trans ((congrArg
      (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (ModMTateTwist F m (a + b)))
      (explicit_cup_projection11_twisted F L σ m a b x' y')).trans hRcup.symm))

/-- **$(1,1)$ Kummer cup-product projection formula**: for any finite extension $L/F$ with
embedding $\sigma : L \hookrightarrow_F F^{\mathrm{s}}$ and classes
$x \in H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1})$,
$y \in H_{\mathrm{cont}}^1(G_L, \mu_m^{\otimes 1})$,
$$\mathrm{Cor}_{L/F}\!\left(\mathrm{Res}_{L/F}(x) \smile y\right) =
x \smile \mathrm{Cor}_{L/F}(y).$$ -/
theorem kummerCup_projection11 (F : Type u) [Field F] (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ)
    (x : continuousCohomology 1 (modMTateTwistRep F m 1))
    (y : continuousCohomology 1 (modMTateTwistRep L m 1)) :
    modMTateTwistCor2 F L σ m 2
        ((modMTateTwistMulPairing L m 1 1).cup 1 1
          (Multiplicative.toAdd (modMTateTwistKummerRes F L σ m (Multiplicative.ofAdd x))) y) =
      (modMTateTwistMulPairing F m 1 1).cup 1 1 x
        (Multiplicative.toAdd (modMTateTwistKummerCor F L σ m (Multiplicative.ofAdd y))) := by
  rw [← modMTateTwistRes1_one_eq, ← modMTateTwistCor1_one_eq]
  exact modMTateTwistCup_projection11 F L σ m 1 1 x y

/-- **$(1,1)$ Kummer cup-product projection formula on units**: for $u \in F^\times$ and
$v \in L^\times$, $\mathrm{Cor}_{L/F}(c_1^{\mathrm{ét}}(\mathrm{res}(u)) \smile
c_1^{\mathrm{ét}}(v)) = c_1^{\mathrm{ét}}(u) \smile c_1^{\mathrm{ét}}(N_{L/F}(v))$. -/
theorem kummerCup_projection11_kummerFirstChern (F : Type u) [Field F] (L : Type v) [Field L]
    [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) [FiniteDimensional F L] (m : ℕ)
    (hm : IsUnit (m : F)) (hmL : IsUnit (m : L)) (u : Fˣ) (v : Lˣ) :
    modMTateTwistCor2 F L σ m 2
        ((modMTateTwistMulPairing L m 1 1).cup 1 1
          (Multiplicative.toAdd
            (kummerFirstChern L m hmL (Units.map (algebraMap F L).toMonoidHom u)))
          (Multiplicative.toAdd (kummerFirstChern L m hmL v))) =
      (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern F m hm u))
        (Multiplicative.toAdd (kummerFirstChern F m hm (TauCeti.Algebra.normUnits F v))) := by
  rw [← kummerFirstChern_res F L σ m hm u, ← kummerFirstChern_cor_norm F L σ m hmL v]
  exact kummerCup_projection11 F L σ m (Multiplicative.toAdd (kummerFirstChern F m hm u))
    (Multiplicative.toAdd (kummerFirstChern L m hmL v))

end GaloisTransfer

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for Galois restriction and norm corestriction over $\mathbb{Q}$ and
$\mathbb{Q}(\zeta_4)$:
1. Over $\mathbb{Q}$ itself, `modMTateTwistKummerCor` of `kummerFirstChern ℚ 2 _ (-1)` is
   nontrivial.
2. Over $\mathbb{Q}(\zeta_4) / \mathbb{Q}$, $c_1^{\mathrm{ét}}(-1) \ne 1$ over $\mathbb{Q}$, yet
   restricting along any embedding $\sigma : \mathbb{Q}(\zeta_4) \hookrightarrow_{\mathbb{Q}}
   \mathbb{Q}^{\mathrm{s}}$ annihilates it (`modMTateTwistKummerRes` sends it to $1$ since
   $-1 = \zeta_4^2$ in $\mathbb{Q}(\zeta_4)$). -/
theorem kummerFirstChern_transfer_cyclotomic4_witness :
    let hm : IsUnit ((2 : ℕ) : ℚ) := by norm_num
    let σ₀ : ℚ →ₐ[ℚ] SeparableClosure ℚ := Algebra.ofId ℚ (SeparableClosure ℚ)
    let σ₄ : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
    modMTateTwistKummerCor ℚ ℚ σ₀ 2 (kummerFirstChern ℚ 2 hm (-1 : ℚˣ)) ≠ 1 ∧
      kummerFirstChern ℚ 2 hm (-1 : ℚˣ) ≠ 1 ∧
      modMTateTwistKummerRes ℚ (CyclotomicField 4 ℚ) σ₄ 2
        (kummerFirstChern ℚ 2 hm (-1 : ℚˣ)) = 1 := by
  intro hm σ₀ σ₄
  refine ⟨?_, ?_, ?_⟩
  · have hnorm : TauCeti.Algebra.normUnits ℚ (-1 : ℚˣ) = (-1 : ℚˣ) := by
      ext; simp [TauCeti.Algebra.coe_normUnits]
    rw [kummerFirstChern_cor_norm, hnorm]
    simpa [glFirstChern_scalar] using glFirstChern_spec_rat_nontrivial
  · simpa [glFirstChern_scalar] using glFirstChern_spec_rat_nontrivial
  · have hm4 : IsUnit ((2 : ℕ) : CyclotomicField 4 ℚ) := by simp
    rw [kummerFirstChern_res, ← MonoidHom.map_one (kummerFirstChern (CyclotomicField 4 ℚ) 2 hm4)]
    have : NeZero ((4 : ℕ) : ℚ) := ⟨by decide⟩
    have : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let ζ : CyclotomicField 4 ℚ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
    have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
    have hsq : ζ ^ 2 = -1 := by
      have h4 : (ζ ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hζ.pow_eq_one
      have hne : ζ ^ 2 ≠ 1 := fun h1 ↦ by
        have h4d : 4 ∣ 2 := hζ.dvd_of_pow_eq_one 2 h1
        omega
      have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
        calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = (ζ ^ 2) ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr h4
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact (hne (sub_eq_zero.mp hsub)).elim
      · exact eq_neg_of_add_eq_zero_left hadd
    let uζ : (CyclotomicField 4 ℚ)ˣ := Units.mk0 ζ (hζ.ne_zero (by decide))
    have hu2 : Units.map (algebraMap ℚ (CyclotomicField 4 ℚ)).toMonoidHom (-1 : ℚˣ) = uζ ^ 2 := by
      ext; simp [uζ, hsq]
    rw [hu2]
    apply Multiplicative.toAdd.injective
    rw [kummerFirstChern_pow_eq_zero, map_one, toAdd_one]

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
