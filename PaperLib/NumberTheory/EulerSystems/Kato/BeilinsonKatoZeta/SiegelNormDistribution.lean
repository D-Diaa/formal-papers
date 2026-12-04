/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.ModularSiegelNorm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula

import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Modular Milnor $K_2$ Transfers, $p$-Adic Corestriction, and Beilinson--Kato Norm Distributions

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module completes the
unconditional norm-distribution engine of Kato's Euler system (*Astérisque* **295**, 2004, §§2--3)
by transporting the Siegel-unit and Vélu Hecke norm laws of `ModularSiegelNorm` into Milnor $K_2$
and $p$-adic continuous Galois cohomology $\varprojlim_r H^2(G_K, \mu_{p^r}^{\otimes 2})$:

1. **Modular Milnor $K_2$ Transfers and Right-Slot Dual Hecke Euler-Factor Annihilation**:
   constructs `milnorK2GaloisTrace` with left/right invariant contraction formulas, proves the
   diamond-kernel transfer on `beilinsonKatoZetaField`, constructs the finite Vélu Hecke splitting
   extension `y1VeluHeckeSplittingField` (`FiniteDimensional`) with finite-level quotient
   evaluations `y1VeluHeckeEvalFinite`, and proves right-slot dual Hecke Euler-factor annihilation
   `beilinsonKatoZetaField_veluHecke_eulerFactor_finite` (in $K_2^{\mathrm{M}}(M)$) and
   `beilinsonKatoZetaField_veluHecke_eulerFactor` (in $K_2^{\mathrm{M}}(\Omega)$).
2. **$p$-Adic Tate-Twist Corestriction and Beilinson--Kato Vertical/Horizontal Norm Laws**:
   constructs `tateTwistTwoCor` and `padicH2TateTwistTwoCor`, proves the exact cup-product
   projection formulas `tateTwistTwoCor_galoisChernTateTwist_{left,right}` and
   `padicH2TateTwistTwoCor_galoisChernPadic_{left,right}`, and deduces Kato's vertical wild
   (`beilinsonKatoChernPadic_norm_wild_{right,left}`), $p$-power tower
   (`beilinsonKatoChernPadic_pPower_tower_norm`), horizontal tame $(1 - \langle \ell \rangle^{-1})$
   (`beilinsonKatoChernPadic_norm_tame_{right,left}`), non-vacuous finite-extension and
   corestricted right-slot dual Hecke Euler-factor (`beilinsonKatoChernPadic_hecke_eulerFactor`,
   `beilinsonKatoChernPadic_hecke_eulerFactor_cor`), and smoothing-removal commutation
   (`beilinsonKatoChernPadic_cor_smoothing_{left,right}`) identities.
3. **Closed Concrete Ground Witnesses and Drop-One-Hypothesis Sharpness**:
   verifies explicit small-level ground witnesses ($L \in \{4, 5, 7, 8, 12\}$,
   $\ell \in \{2, 3, 5, 7\}$) and three drop-one-hypothesis sharpness theorems.
-/

public section

noncomputable section

open MilnorKTheory TauCeti TauCeti.ContCohomology WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

universe u v

/-! ### 1. Modular Milnor $K_2$ Transfers and Dual Hecke Euler-Factor Annihilation -/

section MilnorK2Transfers

/-- **Finite Galois / Endomorphism Trace on `MilnorKGroup A 2`**: sends `z ↦ ∑_{i ∈ s} σ_i,*(z)`. -/
@[expose] def milnorK2GaloisTrace {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (σ : ι → A →+* A) : MilnorKGroup A 2 →+ MilnorKGroup A 2 where
  toFun z := ∑ i ∈ s, MilnorKGroup.map 2 (σ i) z
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Left-invariant projection formula for `milnorK2GaloisTrace`. -/
theorem milnorK2GaloisTrace_symbol₂_of_invariant_left {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (σ : ι → A →+* A) (u v : Aˣ)
    (hu : ∀ i ∈ s, Units.map (σ i : A →* A) u = u) :
    milnorK2GaloisTrace s σ (symbol₂ u v) = symbol₂ u (∏ i ∈ s, Units.map (σ i : A →* A) v) :=
  sum_map_symbol₂_of_invariant_left s σ u v hu

/-- Right-invariant projection formula for `milnorK2GaloisTrace`. -/
theorem milnorK2GaloisTrace_symbol₂_of_invariant_right {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (σ : ι → A →+* A) (u v : Aˣ)
    (hv : ∀ i ∈ s, Units.map (σ i : A →* A) v = v) :
    milnorK2GaloisTrace s σ (symbol₂ u v) = symbol₂ (∏ i ∈ s, Units.map (σ i : A →* A) u) v :=
  sum_map_symbol₂_of_invariant_right s σ u v hv

private lemma y1FunctionFieldDiamondAut_algebraMap' {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (x : Y1CoordRing K L) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    y1FunctionFieldDiamondAut φ L h4 u (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) x) =
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1CoordRingDiamondAut K L h4 u x) :=
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (y1CoordRingDiamondAut K L h4 u).toRingEquiv x

/-- **Diamond-Kernel Transfer on `beilinsonKatoZetaField`**: summing `⟨u⟩_*` over
`diamondKernelFinset M N` on `Y1FunctionField K N` contracts the right factor into the
diamond-kernel norm product while fixing `π^*({}_c g_{M, a})`. -/
theorem milnorK2GaloisTrace_diamondKernel_beilinsonKatoZetaField {K : Type} [Field K]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero N] (h4N : 4 ≤ N) (hMN : M ∣ N)
    (c d : ℕ) (hc : Nat.Coprime c (6 * N)) (hd : Nat.Coprime d (6 * N))
    (a b : ℤ) (haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a)) (hb : ¬((N : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    milnorK2GaloisTrace (diamondKernelFinset M N)
        (fun u ↦ (y1FunctionFieldDiamondAut φ N h4N u).toRingHom)
        (beilinsonKatoZetaField φ N h4N c d hc hd (((N / M : ℕ) : ℤ) * a) b haN hb) =
      symbol₂ (y1SiegelUnitField φ N h4N c hc (((N / M : ℕ) : ℤ) * a) haN)
        (∏ u ∈ diamondKernelFinset M N,
          Units.map ((y1FunctionFieldDiamondAut φ N h4N u).toRingHom :
            Y1FunctionField K N →* Y1FunctionField K N)
            (y1SiegelUnitField φ N h4N d hd b hb)) := by
  let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  rw [beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField]
  refine milnorK2GaloisTrace_symbol₂_of_invariant_left _ _ _ _ fun u hu ↦ ?_
  apply Units.ext
  rw [y1SiegelUnitField_def]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
  rw [y1FunctionFieldDiamondAut_algebraMap']
  have h1 := congrArg Units.val (y1SiegelUnit_diamond_invariant_of_mod_eq_one K h4N hMN
    (isUnit_natCast_of_ringHom_complex φ N) u (mem_diamondKernelFinset.mp hu) c hc a haN)
  exact congrArg (algebraMap (Y1CoordRing K N) (Y1FunctionField K N))
    (by simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv] using h1)

private lemma symbol₂_finset_prod_right {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (u : Aˣ) (v : ι → Aˣ) :
    symbol₂ u (∏ i ∈ s, v i) = ∑ i ∈ s, symbol₂ u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, symbol₂_mul_right, ih]

private lemma symbol₂_pow_right {A : Type*} [CommRing A] (u v : Aˣ) (n : ℕ) :
    symbol₂ u (v ^ n) = n • symbol₂ u v := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, symbol₂_mul_right, ih, succ_nsmul]

private lemma symbol₂_veluHecke_euler_aux {Ω : Type} [Field Ω] {ι : Type*} [Fintype ι] (ℓ : ℕ)
    (u v w : Ωˣ) (z₀ : MilnorKGroup Ω 2) (hz₀ : z₀ = symbol₂ u v) (f : ι → Ωˣ)
    (hprod : ∏ i : ι, f i = w ^ ℓ * v) :
    z₀ - ∑ i : ι, symbol₂ u (f i) + ℓ • symbol₂ u w = 0 := by
  rw [hz₀, ← symbol₂_finset_prod_right, hprod, symbol₂_mul_right, symbol₂_pow_right]; abel

private lemma mem_tateNormalFormExactOrder_of_injective {M Ω : Type} [Field M] [Field Ω]
    [DecidableEq M] [DecidableEq Ω] (ι : M →+* Ω) {L : ℕ} {a b : M}
    (h : (ι a, ι b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder Ω L) :
    (a, b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder M L := by
  obtain ⟨hbΩ, hexactΩ⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp h
  obtain ⟨hEllΩ, hordΩ⟩ := (PointedWeierstrassCurve.mem_exactOrder_iff _).mp hexactΩ
  rw [PointedWeierstrassCurve.tateNormalForm_def] at hEllΩ hordΩ
  have hbM : b ≠ 0 := fun h0 ↦ hbΩ (by rw [h0, map_zero])
  have hW_map : (WeierstrassCurve.tateNormalForm a b).map ι =
      WeierstrassCurve.tateNormalForm (ι a) (ι b) := WeierstrassCurve.map_tateNormalForm a b ι
  have hEllM : (WeierstrassCurve.tateNormalForm a b).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hEllΩ.isUnit.ne_zero (by
      have hΔ := congrArg WeierstrassCurve.Δ hW_map
      rw [WeierstrassCurve.map_Δ, h0, map_zero] at hΔ; exact hΔ.symm)⟩
  have hordM : addOrderOf (Affine.Point.some
      (W' := (WeierstrassCurve.tateNormalForm a b).toAffine) 0 0
      (WeierstrassCurve.nonsingular_tateNormalForm_zero a hbM)) = L := by
    let fpt : (WeierstrassCurve.tateNormalForm a b).toAffine.Point →+
        ((WeierstrassCurve.tateNormalForm a b).map ι).toAffine.Point :=
      AddMonoidHom.mk' (Affine.Point.mapAlong ι ι.injective)
        (Affine.Point.mapAlong_add ι ι.injective)
    have hm := addOrderOf_injective fpt (Affine.Point.mapAlong_injective ι ι.injective)
      (.some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hbM))
    have hcast : ∀ {E₁ E₂ : WeierstrassCurve Ω}, E₁ = E₂ →
        ∀ (h₁ : E₁.toAffine.Nonsingular 0 0) (h₂ : E₂.toAffine.Nonsingular 0 0),
        addOrderOf (Affine.Point.some (W' := E₁.toAffine) 0 0 h₁) =
          addOrderOf (Affine.Point.some (W' := E₂.toAffine) 0 0 h₂) := by
      intro E₁ E₂ h h₁ h₂; subst h; rfl
    have hpt : fpt (.some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hbM)) =
        .some 0 0 (hW_map.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (ι a) hbΩ) := by
      change (Affine.Point.some 0 0 _).mapAlong ι ι.injective = _
      rw [Affine.Point.mapAlong_some]; simp only [map_zero]
    rw [← hm, hpt, hcast hW_map _ (WeierstrassCurve.nonsingular_tateNormalForm_zero (ι a) hbΩ),
      hordΩ]
  rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]
  refine ⟨hbM, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ?_⟩
  rw [PointedWeierstrassCurve.tateNormalForm_def]; exact ⟨hEllM, hordM⟩

/-- **Finite Vélu Hecke Splitting Subextension** `M : IntermediateField (Y1FunctionField K L) Ω`:
the finite intermediate field inside `Ω = AlgebraicClosure (Y1FunctionField K L)` generated over
`Y1FunctionField K L` by the Tate normal form coordinates `(ev_H(A_L), ev_H(B_L))` of all `ℓ + 1`
cyclic-`ℓ`-isogeny Vélu quotient curves `(W / H, φ_H(P))`. -/
@[expose] def y1VeluHeckeSplittingField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    IntermediateField (Y1FunctionField K L) (AlgebraicClosure (Y1FunctionField K L)) :=
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  let FL := Y1FunctionField K L
  let Ω := AlgebraicClosure FL
  let _ : DecidableEq Ω := Classical.decEq Ω
  IntermediateField.adjoin FL
    (((y1VeluHeckeSubgroups φ L h4L hℓ).attach.biUnion fun H ↦
      ({y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordA Ω L h4L),
        y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordB Ω L h4L)} : Finset Ω)) : Set Ω)

/-- **Finiteness of `y1VeluHeckeSplittingField`**: the splitting extension
`y1VeluHeckeSplittingField φ L h4L hℓ hnd / Y1FunctionField K L` is finite-dimensional, so its
continuous Galois cohomology is non-degenerate and admits `padicH2TateTwistTwoCor`. -/
theorem finiteDimensional_y1VeluHeckeSplittingField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    FiniteDimensional (Y1FunctionField K L) (y1VeluHeckeSplittingField φ L h4L hℓ hnd) := by
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  exact IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z

private lemma y1VeluHeckeEvalFinite_mem_tateNormalFormExactOrder {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let FL := Y1FunctionField K L
    let Ω := AlgebraicClosure FL
    let _ : DecidableEq Ω := Classical.decEq Ω
    let Mfld := y1VeluHeckeSplittingField φ L h4L hℓ hnd
    let _ : DecidableEq Mfld := Classical.decEq Mfld
    ∀ H : y1VeluHeckeSubgroups φ L h4L hℓ,
      let aM : Mfld := ⟨y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordA Ω L h4L),
        IntermediateField.subset_adjoin FL _ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨H, Finset.mem_attach _ H, Finset.mem_insert_self _ _⟩))⟩
      let bM : Mfld := ⟨y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordB Ω L h4L),
        IntermediateField.subset_adjoin FL _ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨H, Finset.mem_attach _ H, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))⟩
      (aM, bM) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder Mfld L := by
  intro _ FL Ω _ Mfld _ H
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  exact mem_tateNormalFormExactOrder_of_injective Mfld.val.toRingHom
    (eval_y1Coord_mem_tateNormalFormExactOrder Ω L h4L hLΩ (y1VeluHeckeEval φ L h4L hℓ hnd H))

/-- **Finite-Extension Vélu Hecke Evaluation** `Y1CoordRing M L →ₐ[M] M`: descends
`y1VeluHeckeEval ... H` from `Ω = AlgebraicClosure (Y1FunctionField K L)` to the finite splitting
extension `M = y1VeluHeckeSplittingField φ L h4L hℓ hnd`. -/
def y1VeluHeckeEvalFinite {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let M := ↥(y1VeluHeckeSplittingField φ L h4L hℓ hnd)
    y1VeluHeckeSubgroups φ L h4L hℓ → (Y1CoordRing M L →ₐ[M] M) :=
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  let FL := Y1FunctionField K L
  let _ : CharZero FL := charZero_y1FunctionField φ L h4L
  let Mfld := y1VeluHeckeSplittingField φ L h4L hℓ hnd
  let _ : CharZero Mfld := charZero_of_injective_algebraMap (algebraMap FL Mfld).injective
  let _ : DecidableEq Mfld := Classical.decEq Mfld
  have hLM : IsUnit (L : Mfld) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  fun H ↦ (existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder Mfld L h4L hLM
    (y1VeluHeckeEvalFinite_mem_tateNormalFormExactOrder φ L h4L hℓ hnd H)).choose

private lemma eval_map_val_eq_of_tateCoeffs {M Ω : Type} [Field M] [Field Ω] (ι : M →+* Ω)
    (L : ℕ) [NeZero L] (h4L : 4 ≤ L) (hLM : IsUnit (L : M))
    (ψM : Y1CoordRing M L →ₐ[M] M) (ψΩ : Y1CoordRing Ω L →ₐ[Ω] Ω)
    (hA : ι (ψM (y1CoordA M L h4L)) = ψΩ (y1CoordA Ω L h4L))
    (hB : ι (ψM (y1CoordB M L h4L)) = ψΩ (y1CoordB Ω L h4L)) (x : Y1CoordRing M L) :
    ι (ψM x) = ψΩ (y1CoordRingMap ι L h4L x) := by
  let _ : Algebra M Ω := ι.toAlgebra
  let f : Y1CoordRing M L →ₐ[M] Ω :=
    { toRingHom := ι.comp ψM.toRingHom
      commutes' r := by
        change ι (ψM (algebraMap M _ r)) = ι r; rw [ψM.commutes, Algebra.algebraMap_self]; rfl }
  let g : Y1CoordRing M L →ₐ[M] Ω :=
    { toRingHom := ψΩ.toRingHom.comp (y1CoordRingMap ι L h4L)
      commutes' r := by
        change ψΩ (y1CoordRingMap ι L h4L (algebraMap M _ r)) = ι r
        rw [y1CoordRingMap_algebraMap, ψΩ.commutes]; rfl }
  have hfA : f (y1CoordA M L h4L) = g (y1CoordA M L h4L) := by
    change ι (ψM (y1CoordA M L h4L)) = ψΩ (y1CoordRingMap ι L h4L (y1CoordA M L h4L))
    rw [y1CoordRingMap_y1CoordA, hA]
  have hfB : f (y1CoordB M L h4L) = g (y1CoordB M L h4L) := by
    change ι (ψM (y1CoordB M L h4L)) = ψΩ (y1CoordRingMap ι L h4L (y1CoordB M L h4L))
    rw [y1CoordRingMap_y1CoordB, hB]
  exact AlgHom.congr_fun (y1CoordRing_algHom_ext L h4L hLM hfA hfB) x

/-- **Compatibility of `y1VeluHeckeEvalFinite` with `y1VeluHeckeEval`**: pushing
`y1VeluHeckeEvalFinite ... H` forward along the inclusion `M ↪ Ω` agrees with
`y1VeluHeckeEval ... H` on all of `Y1CoordRing M L`. -/
theorem y1VeluHeckeEvalFinite_map_val {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Mfld := y1VeluHeckeSplittingField φ L h4L hℓ hnd
    ∀ (H : y1VeluHeckeSubgroups φ L h4L hℓ) (x : Y1CoordRing Mfld L),
      Mfld.val (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H x) =
        y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordRingMap Mfld.val.toRingHom L h4L x) := by
  intro _ Mfld H x
  let FL := Y1FunctionField K L
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have _ : CharZero Mfld := charZero_of_injective_algebraMap (algebraMap FL Mfld).injective
  let _ : DecidableEq Mfld := Classical.decEq Mfld
  have hLM : IsUnit (L : Mfld) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hspec := (existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder Mfld L h4L hLM
    (y1VeluHeckeEvalFinite_mem_tateNormalFormExactOrder φ L h4L hℓ hnd H)).choose_spec.1
  exact eval_map_val_eq_of_tateCoeffs Mfld.val.toRingHom L h4L hLM
    (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H) (y1VeluHeckeEval φ L h4L hℓ hnd H)
    (congrArg Mfld.val hspec.1) (congrArg Mfld.val hspec.2) x

private lemma veluHecke_prod_of_subextension {FL Ω : Type} [Field FL] [Field Ω] [Algebra FL Ω]
    {M : IntermediateField FL Ω} {ι : Type*} [Fintype ι] (ℓ : ℕ)
    (u w : FLˣ) (fM : ι → Mˣ) (fΩ : ι → Ωˣ)
    (hf : ∀ i, Units.map (M.val.toRingHom : M →* Ω) (fM i) = fΩ i)
    (hΩ : ∏ i : ι, fΩ i =
      (Units.map (algebraMap FL Ω : FL →* Ω) w) ^ ℓ * Units.map (algebraMap FL Ω : FL →* Ω) u) :
    ∏ i : ι, fM i =
      (Units.map (algebraMap FL M : FL →* M) w) ^ ℓ * Units.map (algebraMap FL M : FL →* M) u := by
  apply Units.ext; apply M.val.injective
  have hval := congrArg (Units.coeHom Ω) hΩ
  have hcomm : ∀ x : FL, M.val.toRingHom (algebraMap FL M x) = algebraMap FL Ω x := M.val.commutes
  have hprod : M.val.toRingHom (Units.coeHom M (∏ i : ι, fM i)) =
      Units.coeHom Ω (∏ i : ι, fΩ i) := by
    simp only [map_prod, Units.coeHom_apply]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg Units.val (hf i)
  calc M.val.toRingHom ((∏ i : ι, fM i : Mˣ) : M) = Units.coeHom Ω (∏ i : ι, fΩ i) := hprod
    _ = (algebraMap FL Ω (w : FL)) ^ ℓ * algebraMap FL Ω (u : FL) := by
      simpa only [map_mul, map_pow, Units.coeHom_apply, Units.coe_map, MonoidHom.coe_ofClass]
        using hval
    _ = M.val.toRingHom (((Units.map (algebraMap FL M : FL →* M) w) ^ ℓ *
          Units.map (algebraMap FL M : FL →* M) u : Mˣ) : M) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
        map_mul, map_pow, hcomm]

private lemma veluHecke_k2_map_of_subextension {FL Ω : Type} [Field FL] [Field Ω] [Algebra FL Ω]
    {M : IntermediateField FL Ω} {ι : Type*} [Fintype ι] (ℓ : ℕ)
    (u v w : FLˣ) (z₀ : MilnorKGroup FL 2) (hz₀ : z₀ = symbol₂ u v) (fM : ι → Mˣ) (fΩ : ι → Ωˣ)
    (hf : ∀ i, Units.map (M.val.toRingHom : M →* Ω) (fM i) = fΩ i)
    (hM : MilnorKGroup.map 2 (algebraMap FL M) z₀ -
        (∑ i : ι, symbol₂ (Units.map (algebraMap FL M : FL →* M) u) (fM i)) +
        ℓ • symbol₂ (Units.map (algebraMap FL M : FL →* M) u)
          (Units.map (algebraMap FL M : FL →* M) w) = 0) :
    MilnorKGroup.map 2 (algebraMap FL Ω) z₀ -
      (∑ i : ι, symbol₂ (Units.map (algebraMap FL Ω : FL →* Ω) u) (fΩ i)) +
      ℓ • symbol₂ (Units.map (algebraMap FL Ω : FL →* Ω) u)
        (Units.map (algebraMap FL Ω : FL →* Ω) w) = 0 := by
  subst hz₀
  rw [MilnorKGroup.map_symbol₂] at hM ⊢
  have h' := congrArg (MilnorKGroup.map 2 M.val.toRingHom) hM
  have hcomp : ∀ x : FLˣ, Units.map (M.val.toRingHom : M →* Ω)
      (Units.map (algebraMap FL M : FL →* M) x) = Units.map (algebraMap FL Ω : FL →* Ω) x :=
    fun x ↦ Units.ext (M.val.commutes (x : FL))
  simpa only [map_add, map_sub, map_sum, map_nsmul, map_zero, MilnorKGroup.map_symbol₂, hcomp,
    hf] using h'

/-- **Right-Slot Dual Hecke Euler-Factor Annihilation in Milnor $K_2$ Over the Finite Splitting
Extension** (Kato, Prop. 2.4 & §3): holding the left Siegel unit fixed at `ι({}_c g_{L, a})` and
applying `ev_H^M` to the right Siegel unit over the finite extension
`M = y1VeluHeckeSplittingField φ L h4L hℓ hnd`, the dual Hecke polynomial `1 - T'_ℓ + ℓ ⟨ℓ⟩⁻¹`
annihilates `beilinsonKatoZetaField` in `MilnorKGroup M 2`. -/
theorem beilinsonKatoZetaField_veluHecke_eulerFactor_finite {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L))
    (c d : ℕ) (hcL : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haL : ¬((L : ℤ) ∣ a)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let FL := Y1FunctionField K L
    let _ : CharZero FL := charZero_y1FunctionField φ L h4L
    let M := ↥(y1VeluHeckeSplittingField φ L h4L hℓ hnd)
    let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap FL M).injective
    have hLM : IsUnit (L : M) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hdL : d.Coprime (6 * L) := hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have hbuL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * b) := fun h ↦ hbL
      ((Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime uℓ)).symm.dvd_of_dvd_mul_left h)
    MilnorKGroup.map 2 (algebraMap FL M) (beilinsonKatoZetaField φ L h4L c d hcL hdL a b haL hbL) -
      (∑ H : y1VeluHeckeSubgroups φ L h4L hℓ,
        symbol₂ (Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L c hcL a haL))
          (Units.map (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H : Y1CoordRing M L →* M)
            (y1SiegelUnit M L h4L hLM d hdL ((uℓ.val.val : ℤ) * b) hbuL))) +
      ℓ • symbol₂ (Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L c hcL a haL))
        (Units.map (algebraMap FL M : FL →* M)
          (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom : FL →* FL)
            (y1SiegelUnitField φ L h4L d hdL b hbL))) = 0 := by
  intro _ FL _ M _ hLM hdL uℓ hbuL
  let Ω := AlgebraicClosure FL
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let Mfld := y1VeluHeckeSplittingField φ L h4L hℓ hnd
  let vℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd)
  have hdp : Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom : FL →* FL)
      (y1SiegelUnitField φ L h4L d hdL b hbL) =
      y1SiegelUnitField φ L h4L d hdL ((uℓ.val.val : ℤ) * b) hbuL :=
    y1SiegelUnitField_diamond_pullback φ L h4L uℓ d hdL b hbL
  have hinv_u : Units.map ((y1FunctionFieldDiamondAut φ L h4L vℓ).toRingHom : FL →* FL)
      (y1SiegelUnitField φ L h4L d hdL ((uℓ.val.val : ℤ) * b) hbuL) =
      y1SiegelUnitField φ L h4L d hdL b hbL := by
    rw [← hdp]; apply Units.ext; rw [y1SiegelUnitField_def]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
    rw [y1FunctionFieldDiamondAut_algebraMap', y1FunctionFieldDiamondAut_algebraMap',
      ← y1CoordRingDiamondAut_mul, show vℓ * uℓ = 1 from mul_inv_cancel vℓ,
      y1CoordRingDiamondAut_one]; rfl
  have hprodΩ : (∏ H : y1VeluHeckeSubgroups φ L h4L hℓ,
        Units.map (y1VeluHeckeEval φ L h4L hℓ hnd H : Y1CoordRing Ω L →* Ω)
          (y1SiegelUnit Ω L h4L hLΩ d hdL ((uℓ.val.val : ℤ) * b) hbuL)) =
      (Units.map (algebraMap FL Ω : FL →* Ω)
        (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom : FL →* FL)
          (y1SiegelUnitField φ L h4L d hdL b hbL))) ^ ℓ *
        Units.map (algebraMap FL Ω : FL →* Ω) (y1SiegelUnitField φ L h4L d hdL b hbL) := by
    have h0 := y1VeluHeckeEval_siegelUnit_prod φ L h4L hℓ hnd d hd ((uℓ.val.val : ℤ) * b) hbuL
    dsimp only at h0
    rwa [hinv_u, ← hdp] at h0
  have hprodM : (∏ H : y1VeluHeckeSubgroups φ L h4L hℓ,
        Units.map (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H : Y1CoordRing M L →* M)
          (y1SiegelUnit M L h4L hLM d hdL ((uℓ.val.val : ℤ) * b) hbuL)) =
      (Units.map (algebraMap FL M : FL →* M)
        (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom : FL →* FL)
          (y1SiegelUnitField φ L h4L d hdL b hbL))) ^ ℓ *
        Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L d hdL b hbL) :=
    veluHecke_prod_of_subextension (M := Mfld) ℓ _ _ _ _ (fun H ↦ by
      apply Units.ext; change Mfld.val (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H _) = _
      rw [y1VeluHeckeEvalFinite_map_val φ L h4L hℓ hnd H]
      have hm := congrArg Units.val (y1SiegelUnit_map Mfld.val.toRingHom L h4L hLM d hdL
        ((uℓ.val.val : ℤ) * b) hbuL)
      exact congrArg (y1VeluHeckeEval φ L h4L hℓ hnd H)
        (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using hm)) hprodΩ
  have hmap : MilnorKGroup.map 2 (algebraMap FL M)
      (beilinsonKatoZetaField φ L h4L c d hcL hdL a b haL hbL) =
      symbol₂ (Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L c hcL a haL))
        (Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L d hdL b hbL)) := by
    rw [beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField, MilnorKGroup.map_symbol₂]
  exact symbol₂_veluHecke_euler_aux ℓ _ _ _ _ hmap _ hprodM

/-- **Right-Slot Dual Hecke Euler-Factor Annihilation in Milnor $K_2$ Over `AlgebraicClosure`**
(Kato, Prop. 2.4 & §3): holding the left Siegel unit fixed at `ι({}_c g_{L, a})` and applying
`ev_H` to the right Siegel unit, the dual Hecke polynomial `1 - T'_ℓ + ℓ ⟨ℓ⟩⁻¹` annihilates
`beilinsonKatoZetaField` in `MilnorKGroup (AlgebraicClosure (Y1FunctionField K L)) 2`. -/
theorem beilinsonKatoZetaField_veluHecke_eulerFactor {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L))
    (c d : ℕ) (hcL : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haL : ¬((L : ℤ) ∣ a)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let FL := Y1FunctionField K L
    let _ : CharZero FL := charZero_y1FunctionField φ L h4L
    let Ω := AlgebraicClosure FL
    let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
    have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hdL : d.Coprime (6 * L) := hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have hbuL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * b) := fun h ↦ hbL
      ((Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime uℓ)).symm.dvd_of_dvd_mul_left h)
    MilnorKGroup.map 2 (algebraMap FL Ω) (beilinsonKatoZetaField φ L h4L c d hcL hdL a b haL hbL) -
      (∑ H : y1VeluHeckeSubgroups φ L h4L hℓ,
        symbol₂ (Units.map (algebraMap FL Ω : FL →* Ω) (y1SiegelUnitField φ L h4L c hcL a haL))
          (Units.map (y1VeluHeckeEval φ L h4L hℓ hnd H : Y1CoordRing Ω L →* Ω)
            (y1SiegelUnit Ω L h4L hLΩ d hdL ((uℓ.val.val : ℤ) * b) hbuL))) +
      ℓ • symbol₂ (Units.map (algebraMap FL Ω : FL →* Ω) (y1SiegelUnitField φ L h4L c hcL a haL))
        (Units.map (algebraMap FL Ω : FL →* Ω)
          (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom : FL →* FL)
            (y1SiegelUnitField φ L h4L d hdL b hbL))) = 0 := by
  intro _ FL _ Ω _ hLΩ hdL uℓ hbuL
  let Mfld := y1VeluHeckeSplittingField φ L h4L hℓ hnd
  let _ : CharZero Mfld := charZero_of_injective_algebraMap (algebraMap FL Mfld).injective
  have hLM : IsUnit (L : Mfld) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hM0 := beilinsonKatoZetaField_veluHecke_eulerFactor_finite φ L h4L hℓ hnd c d hcL hd a b
    haL hbL
  dsimp only at hM0
  exact veluHecke_k2_map_of_subextension (M := Mfld) ℓ _ _ _ _
    (beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField φ L h4L c d hcL hdL a b haL hbL) _ _
    (fun H ↦ by
      apply Units.ext; change Mfld.val (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H _) = _
      rw [y1VeluHeckeEvalFinite_map_val φ L h4L hℓ hnd H]
      have hm := congrArg Units.val (y1SiegelUnit_map Mfld.val.toRingHom L h4L hLM d hdL
        ((uℓ.val.val : ℤ) * b) hbuL)
      exact congrArg (y1VeluHeckeEval φ L h4L hℓ hnd H)
        (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using hm)) hM0

end MilnorK2Transfers

/-! ### 2. $p$-Adic Tate-Twist Corestriction and Beilinson--Kato Norm Relations -/

section PadicCorestrictionAndNorms

/-- **Corestriction Coefficient Identification `μ_n(L^s)^{⊗ 2} →+ μ_n(K^s)^{⊗ 2}`** along an
embedding `σ : L →ₐ[K] SeparableClosure K`, induced by `kummerCoeffMapSymm ⊗ kummerCoeffMapSymm`. -/
@[expose] def tateTwistTwoCoeffMapSymm (K : Type u) (n : ℕ) (L : Type v) [Field K] [Field L]
    [Algebra K L] (σ : L →ₐ[K] SeparableClosure K) :
    TateTwistTwo L n →+ TateTwistTwo K n :=
  let mapL : TensorProduct ℤ (KummerCoeff L n) (KummerCoeff L n) →ₗ[ℤ]
      TensorProduct ℤ (KummerCoeff K n) (KummerCoeff K n) :=
    TensorProduct.map (kummerCoeffMapSymm K n L σ).toIntLinearMap
      (kummerCoeffMapSymm K n L σ).toIntLinearMap
  { toFun := fun t ↦ ⟨mapL t.val⟩
    map_zero' := by ext; exact map_zero mapL
    map_add' := fun x y ↦ by ext; exact map_add mapL x.val y.val }

/-- Action of `tateTwistTwoCoeffMapSymm` on pure tensors. -/
@[simp]
theorem tateTwistTwoCoeffMapSymm_pairing (K : Type u) (n : ℕ) (L : Type v) [Field K] [Field L]
    [Algebra K L] (σ : L →ₐ[K] SeparableClosure K) (x y : KummerCoeff L n) :
    tateTwistTwoCoeffMapSymm K n L σ (tateTwistTwoPairing L n x y) =
      tateTwistTwoPairing K n (kummerCoeffMapSymm K n L σ x) (kummerCoeffMapSymm K n L σ y) := by
  ext; exact TensorProduct.map_tmul _ _ x y

/-- Equivariance of `tateTwistTwoCoeffMapSymm` along the Galois fixing-subgroup identification. -/
theorem tateTwistTwoCoeffMapSymm_smul (K : Type u) (n : ℕ) (L : Type v) [Field K] [Field L]
    [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)
    (h : ↥σ.fieldRange.fixingSubgroup) (t : TateTwistTwo L n) :
    tateTwistTwoCoeffMapSymm K n L σ
        (((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L) h • t) =
      h • tateTwistTwoCoeffMapSymm K n L σ t := by
  rcases t with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TateTwistTwo.smul_tmul]
    change tateTwistTwoCoeffMapSymm K n L σ (tateTwistTwoPairing L n _ _) =
      (h : AbsoluteGaloisGroup K) • tateTwistTwoCoeffMapSymm K n L σ (tateTwistTwoPairing L n a b)
    rw [tateTwistTwoCoeffMapSymm_pairing, tateTwistTwoCoeffMapSymm_pairing,
      kummerCoeffMapSymm_smul, kummerCoeffMapSymm_smul, Subgroup.smul_def, Subgroup.smul_def,
      tateTwistTwoPairing_smul]
  | add y z ihy ihz =>
    change tateTwistTwoCoeffMapSymm K n L σ
        (((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L) h •
          ((⟨y⟩ : TateTwistTwo L n) + ⟨z⟩)) =
      h • tateTwistTwoCoeffMapSymm K n L σ ((⟨y⟩ : TateTwistTwo L n) + ⟨z⟩)
    rw [smul_add, map_add, map_add, smul_add, ihy, ihz]

/-- Level-change compatibility of `tateTwistTwoCoeffMapSymm` with `tateTwistTwoPow` (`m ∣ n`). -/
theorem tateTwistTwoCoeffMapSymm_pow (K : Type u) {m n : ℕ} (h : m ∣ n) (L : Type v)
    [Field K] [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K) (t : TateTwistTwo L n) :
    tateTwistTwoPow K h (tateTwistTwoCoeffMapSymm K n L σ t) =
      tateTwistTwoCoeffMapSymm K m L σ (tateTwistTwoPow L h t) := by
  have hk : ∀ x : KummerCoeff L n, kummerCoeffPow K h (kummerCoeffMapSymm K n L σ x) =
      kummerCoeffMapSymm K m L σ (kummerCoeffPow L h x) := fun x ↦
    Additive.toMul.injective <| Subtype.ext <| by simp [map_pow]
  rcases t with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change tateTwistTwoPow K h (tateTwistTwoCoeffMapSymm K n L σ (tateTwistTwoPairing L n a b)) =
      tateTwistTwoCoeffMapSymm K m L σ (tateTwistTwoPow L h (tateTwistTwoPairing L n a b))
    rw [tateTwistTwoCoeffMapSymm_pairing, tateTwistTwoPow_pairing, tateTwistTwoPow_pairing,
      tateTwistTwoCoeffMapSymm_pairing, hk, hk]
  | add y z ihy ihz =>
    change tateTwistTwoPow K h (tateTwistTwoCoeffMapSymm K n L σ ((⟨y⟩ : TateTwistTwo L n) + ⟨z⟩)) =
      tateTwistTwoCoeffMapSymm K m L σ (tateTwistTwoPow L h ((⟨y⟩ : TateTwistTwo L n) + ⟨z⟩))
    rw [map_add, map_add, map_add, map_add, ihy, ihz]

/-- **Degree-$2$ Corestriction on Mod-$n$ Tate Twists**
`cor_{L/K} : H²(G_L, μ_n^{⊗ 2}) →+ H²(G_K, μ_n^{⊗ 2})` along `σ : L →ₐ[K] SeparableClosure K`
for any finite extension `L / K`. -/
@[expose] def tateTwistTwoCor (K : Type u) (n : ℕ) (L : Type v) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) :
    H2 (AbsoluteGaloisGroup L) (TateTwistTwo L n) →+
      H2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) :=
  (explicitCor2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) σ.fieldRange.fixingSubgroup
      (isOpen_fixingSubgroup_fieldRange K L σ)).comp
    (explicitMap2 (AbsoluteGaloisGroup L) (TateTwistTwo L n) ↥σ.fieldRange.fixingSubgroup
      (TateTwistTwo K n)
      ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
      (tateTwistTwoCoeffMapSymm K n L σ) continuous_of_discreteTopology
      (tateTwistTwoCoeffMapSymm_smul K n L σ))

/-- **Level-Change Compatibility of `tateTwistTwoCor`** (`m ∣ n`): `tateTwistTwoPow` commutes
with degree-$2$ corestriction. -/
theorem tateTwistTwoCor_levelChange (K : Type u) {m n : ℕ} (h : m ∣ n) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (x : H2 (AbsoluteGaloisGroup L) (TateTwistTwo L n)) :
    explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) (tateTwistTwoPow K h)
        continuous_of_discreteTopology (tateTwistTwoCor K n L σ x) =
      tateTwistTwoCor K m L σ
        (explicitCoeff2 (AbsoluteGaloisGroup L) (TateTwistTwo L n) (tateTwistTwoPow L h)
          continuous_of_discreteTopology x) := by
  let U := σ.fieldRange.fixingSubgroup
  let e := absoluteGaloisGroupEquivFixingSubgroup K L σ
  simp only [tateTwistTwoCor, AddMonoidHom.comp_apply, explicitCoeff2_eq_explicitMap2]
  rw [← explicitCor2_explicitMap2_id (AbsoluteGaloisGroup K) (TateTwistTwo K n)
    U (isOpen_fixingSubgroup_fieldRange K L σ)
    (tateTwistTwoPow K h : TateTwistTwo K n →+ TateTwistTwo K m) continuous_of_discreteTopology
    (tateTwistTwoPow K h).map_smul']
  congr 1
  rw [← AddMonoidHom.comp_apply,
    ← explicitMap2_comp (AbsoluteGaloisGroup L) (TateTwistTwo L n) ↥U (TateTwistTwo K n)
      (e.symm : ↥U →ₜ* AbsoluteGaloisGroup L) (tateTwistTwoCoeffMapSymm K n L σ)
      continuous_of_discreteTopology (tateTwistTwoCoeffMapSymm_smul K n L σ)
      ↥U (TateTwistTwo K m) (ContinuousMonoidHom.id ↥U)
      (tateTwistTwoPow K h : TateTwistTwo K n →+ TateTwistTwo K m)
      continuous_of_discreteTopology
      (fun u z ↦ by simp [Subgroup.smul_def]),
    ← AddMonoidHom.comp_apply,
    ← explicitMap2_comp (AbsoluteGaloisGroup L) (TateTwistTwo L n)
      (AbsoluteGaloisGroup L) (TateTwistTwo L m)
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup L))
      (tateTwistTwoPow L h : TateTwistTwo L n →+ TateTwistTwo L m)
      continuous_of_discreteTopology (fun g z ↦ (tateTwistTwoPow L h).map_smul' g z)
      ↥U (TateTwistTwo K m) (e.symm : ↥U →ₜ* AbsoluteGaloisGroup L)
      (tateTwistTwoCoeffMapSymm K m L σ) continuous_of_discreteTopology
      (tateTwistTwoCoeffMapSymm_smul K m L σ)]
  exact DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (AddMonoidHom.ext (tateTwistTwoCoeffMapSymm_pow K h L σ))) x

/-- **$p$-Adic Projective Corestriction**
`cor_{L/K} : PadicH2TateTwistTwo L p →+ PadicH2TateTwistTwo K p` for any finite extension `L / K`
and `K`-embedding `σ : L →ₐ[K] SeparableClosure K`. -/
@[expose] def padicH2TateTwistTwoCor (K : Type u) (p : ℕ) (L : Type v) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) :
    PadicH2TateTwistTwo L p →+ PadicH2TateTwistTwo K p where
  toFun c := ⟨fun r ↦ tateTwistTwoCor K (p ^ r) L σ (c.1 r), fun r ↦ by
    rw [tateTwistTwoCor_levelChange K (pow_dvd_pow p (Nat.le_succ r)) L σ (c.1 (r + 1)), c.2 r]⟩
  map_zero' := by ext r; exact map_zero (tateTwistTwoCor K (p ^ r) L σ)
  map_add' x y := by ext r; exact map_add (tateTwistTwoCor K (p ^ r) L σ) (x.1 r) (y.1 r)

/-- Level-$r$ component formula for `padicH2TateTwistTwoCor`. -/
@[simp]
theorem padicH2TateTwistTwoCor_apply_level (K : Type u) (p : ℕ) (L : Type v) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (c : PadicH2TateTwistTwo L p) (r : ℕ) :
    (padicH2TateTwistTwoCor K p L σ c).1 r = tateTwistTwoCor K (p ^ r) L σ (c.1 r) := rfl

private lemma galoisChernTateTwist_eq (K : Type u) (n : ℕ) [Field K] (hn : IsUnit (n : K)) :
    galoisChernTateTwist K n hn =
      galoisChernSymbol K n hn (TateTwistTwo K n) (tateTwistTwoPairing K n)
        (tateTwistTwoPairing_smul K n) := rfl

private lemma explicitMap1_kummerMap_algebraMap (K : Type u) (n : ℕ) (L : Type v)
    [Field K] [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)
    (hn : IsUnit (n : K)) (u : Kˣ) :
    let U := σ.fieldRange.fixingSubgroup
    let φes : ↥U →ₜ* AbsoluteGaloisGroup L := (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm
    explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥U (KummerCoeff K n)
      φes (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul K n L σ)
      (kummerMap L n (by simpa using hn.map (algebraMap K L))
        (Units.map (algebraMap K L : K →* L) u)).toAdd =
      explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) U (kummerMap K n hn u).toAdd := by
  let U := σ.fieldRange.fixingSubgroup
  let e := absoluteGaloisGroupEquivFixingSubgroup K L σ
  let φe : AbsoluteGaloisGroup L →ₜ* ↥U := e
  let φes : ↥U →ₜ* AbsoluteGaloisGroup L := e.symm
  have hkres := kummerRes_kummerMap K n L σ hn u
  change explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥U (KummerCoeff K n)
    φes (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
    (kummerCoeffMapSymm_smul K n L σ)
    (kummerMap L n (by simpa using hn.map (algebraMap K L))
      (Units.map (algebraMap K L).toMonoidHom u)).toAdd = _
  rw [← hkres, toAdd_kummerRes, ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp ↥U (KummerCoeff K n) (AbsoluteGaloisGroup L) (KummerCoeff L n)
      φe (kummerCoeffMap K n L σ) continuous_of_discreteTopology (kummerCoeffMap_smul K n L σ)
      ↥U (KummerCoeff K n) φes (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul K n L σ)]
  have hid := explicitMap1_congr_of_eq ↥U (KummerCoeff K n) ↥U (KummerCoeff K n)
    (φe.comp φes) (ContinuousMonoidHom.id ↥U)
    ((kummerCoeffMapSymm K n L σ).comp (kummerCoeffMap K n L σ))
    (AddMonoidHom.id (KummerCoeff K n))
    (hf := continuous_of_discreteTopology) (hq := continuous_id)
    (hφ := ContinuousMonoidHom.comp_map_smul φe φes (kummerCoeffMap K n L σ)
      (kummerCoeffMapSymm K n L σ) (kummerCoeffMap_smul K n L σ)
      (kummerCoeffMapSymm_smul K n L σ))
    (hψ := fun _ _ ↦ rfl)
    (ContinuousMonoidHom.ext e.apply_symm_apply)
    (AddMonoidHom.ext (kummerCoeffMapSymm_kummerCoeffMap K n L σ))
  exact (DFunLike.congr_fun (hid.trans (explicitMap1_id ↥U (KummerCoeff K n))) _).trans rfl

/-- **Exact Cup-Product Projection Formula for `galoisChernTateTwist` (Left Base Unit)**:
`cor_{L/K}(c_{2, L, n}({ι(u), v})) = c_{2, K, n}({u, N_{L/K}(v)})` in `H²(G_K, μ_n^{⊗ 2})`. -/
theorem tateTwistTwoCor_galoisChernTateTwist_left (K : Type u) (n : ℕ) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (hn : IsUnit (n : K)) (u : Kˣ) (v : Lˣ) :
    tateTwistTwoCor K n L σ
        (galoisChernTateTwist L n (by simpa using hn.map (algebraMap K L))
          (symbol₂ (Units.map (algebraMap K L : K →* L) u) v)) =
      galoisChernTateTwist K n hn (symbol₂ u (Algebra.normUnits K v)) := by
  let U := σ.fieldRange.fixingSubgroup
  let φes : ↥U →ₜ* AbsoluteGaloisGroup L := (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap K L)
  simp only [tateTwistTwoCor, AddMonoidHom.comp_apply, galoisChernTateTwist_eq,
    galoisChernSymbol_symbol₂]
  have hcup := explicitMap2_explicitCup11 (AbsoluteGaloisGroup L) (KummerCoeff L n)
    (KummerCoeff L n) (TateTwistTwo L n) (tateTwistTwoPairing L n) continuous_of_discreteTopology
    (tateTwistTwoPairing_smul L n) ↥U (KummerCoeff K n) (KummerCoeff K n) (TateTwistTwo K n)
    (tateTwistTwoPairing K n) continuous_of_discreteTopology
    (fun g x y ↦ tateTwistTwoPairing_smul K n g x y) φes
    (kummerCoeffMapSymm K n L σ) (kummerCoeffMapSymm K n L σ) (tateTwistTwoCoeffMapSymm K n L σ)
    continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
    (kummerCoeffMapSymm_smul K n L σ) (kummerCoeffMapSymm_smul K n L σ)
    (tateTwistTwoCoeffMapSymm_smul K n L σ) (tateTwistTwoCoeffMapSymm_pairing K n L σ)
    (kummerMap L n hnL (Units.map (algebraMap K L : K →* L) u)).toAdd (kummerMap L n hnL v).toAdd
  have hleft := explicitMap1_kummerMap_algebraMap K n L σ hn u
  have hproj := explicitCup_projection11 (AbsoluteGaloisGroup K) (KummerCoeff K n)
    (KummerCoeff K n) (TateTwistTwo K n) U (isOpen_fixingSubgroup_fieldRange K L σ)
    (tateTwistTwoPairing K n) continuous_of_discreteTopology (tateTwistTwoPairing_smul K n)
    (kummerMap K n hn u).toAdd
    (explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥U (KummerCoeff K n) φes
      (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul K n L σ) (kummerMap L n hnL v).toAdd)
  have hright : explicitCor1 (AbsoluteGaloisGroup K) (KummerCoeff K n) U
      (isOpen_fixingSubgroup_fieldRange K L σ)
      (explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥U (KummerCoeff K n) φes
        (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
        (kummerCoeffMapSymm_smul K n L σ) (kummerMap L n hnL v).toAdd) =
      (kummerMap K n hn (Algebra.normUnits K v)).toAdd :=
    (toAdd_kummerCor K n L σ (kummerMap L n hnL v)).symm.trans
      (congrArg Multiplicative.toAdd (kummerCor_kummerMap K n L σ hnL v))
  exact (congrArg _ hcup).trans
    ((congrArg (fun x ↦ explicitCor2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) U
      (isOpen_fixingSubgroup_fieldRange K L σ)
      (explicitCup11 ↥U (KummerCoeff K n) (KummerCoeff K n) (TateTwistTwo K n)
        (tateTwistTwoPairing K n) continuous_of_discreteTopology
        (fun g x y ↦ tateTwistTwoPairing_smul K n g x y) x _)) hleft).trans
      (hproj.trans (congrArg _ hright)))

/-- **Exact Cup-Product Projection Formula for `galoisChernTateTwist` (Right Base Unit)**:
`cor_{L/K}(c_{2, L, n}({u, ι(v)})) = c_{2, K, n}({N_{L/K}(u), v})` in `H²(G_K, μ_n^{⊗ 2})`. -/
theorem tateTwistTwoCor_galoisChernTateTwist_right (K : Type u) (n : ℕ) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (hn : IsUnit (n : K)) (u : Lˣ) (v : Kˣ) :
    tateTwistTwoCor K n L σ
        (galoisChernTateTwist L n (by simpa using hn.map (algebraMap K L))
          (symbol₂ u (Units.map (algebraMap K L : K →* L) v))) =
      galoisChernTateTwist K n hn (symbol₂ (Algebra.normUnits K u) v) := by
  rw [symbol₂_symm u _, map_neg, map_neg, tateTwistTwoCor_galoisChernTateTwist_left,
    symbol₂_symm (Algebra.normUnits K u) v, map_neg]

/-- **$p$-Adic Projective Cup-Product Projection Formula (Left Base Unit)**:
`cor_{L/K}(c_{2, L, p^\infty}({ι(u), v})) = c_{2, K, p^\infty}({u, N_{L/K}(v)})`. -/
theorem padicH2TateTwistTwoCor_galoisChernPadic_left (K : Type u) (p : ℕ) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (hp : IsUnit (p : K)) (u : Kˣ) (v : Lˣ) :
    padicH2TateTwistTwoCor K p L σ
        (galoisChernPadic L p (by simpa using hp.map (algebraMap K L))
          (symbol₂ (Units.map (algebraMap K L : K →* L) u) v)) =
      galoisChernPadic K p hp (symbol₂ u (Algebra.normUnits K v)) := by
  ext r
  exact tateTwistTwoCor_galoisChernTateTwist_left K (p ^ r) L σ (by simpa using hp.pow r) u v

/-- **$p$-Adic Projective Cup-Product Projection Formula (Right Base Unit)**:
`cor_{L/K}(c_{2, L, p^\infty}({u, ι(v)})) = c_{2, K, p^\infty}({N_{L/K}(u), v})`. -/
theorem padicH2TateTwistTwoCor_galoisChernPadic_right (K : Type u) (p : ℕ) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (hp : IsUnit (p : K)) (u : Lˣ) (v : Kˣ) :
    padicH2TateTwistTwoCor K p L σ
        (galoisChernPadic L p (by simpa using hp.map (algebraMap K L))
          (symbol₂ u (Units.map (algebraMap K L : K →* L) v))) =
      galoisChernPadic K p hp (symbol₂ (Algebra.normUnits K u) v) := by
  ext r
  exact tateTwistTwoCor_galoisChernTateTwist_right K (p ^ r) L σ (by simpa using hp.pow r) u v

private lemma padicH2TateTwistTwoCor_galoisChernPadic_eq_of_norm {FL FN : Type}
    [Field FL] [Field FN] [Algebra FL FN] [FiniteDimensional FL FN]
    (p : ℕ) (hpL : IsUnit (p : FL)) (hpN : IsUnit (p : FN))
    (σ : FN →ₐ[FL] SeparableClosure FL) (uL vL : FLˣ) (uN vN : FNˣ)
    (hpull : Units.map (algebraMap FL FN : FL →* FN) uL = uN)
    (hnorm : Algebra.normUnits FL vN = vL) :
    padicH2TateTwistTwoCor FL p FN σ (galoisChernPadic FN p hpN (symbol₂ uN vN)) =
      galoisChernPadic FL p hpL (symbol₂ uL vL) := by
  subst hpull; subst hnorm
  exact padicH2TateTwistTwoCor_galoisChernPadic_left FL p FN σ hpL uL vN

private lemma padicH2TateTwistTwoCor_galoisChernPadic_eq_of_norm_mul_inv {FL FN : Type}
    [Field FL] [Field FN] [Algebra FL FN] [FiniteDimensional FL FN]
    (p : ℕ) (hpL : IsUnit (p : FL)) (hpN : IsUnit (p : FN))
    (σ : FN →ₐ[FL] SeparableClosure FL) (uL vL wL : FLˣ) (uN vN : FNˣ)
    (hpull : Units.map (algebraMap FL FN : FL →* FN) uL = uN)
    (hnorm : Algebra.normUnits FL vN = vL * wL⁻¹) :
    padicH2TateTwistTwoCor FL p FN σ (galoisChernPadic FN p hpN (symbol₂ uN vN)) =
      galoisChernPadic FL p hpL (symbol₂ uL vL) - galoisChernPadic FL p hpL (symbol₂ uL wL) := by
  subst hpull
  rw [padicH2TateTwistTwoCor_galoisChernPadic_left FL p FN σ hpL uL vN, hnorm,
    symbol₂_mul_right, symbol₂_inv_right, map_add, map_neg, sub_eq_add_neg]

private lemma galoisChernPadic_hecke_euler_aux {Ω : Type} [Field Ω] (p : ℕ)
    (hpΩ : IsUnit (p : Ω)) {ι : Type*} [Fintype ι] (ℓ : ℕ)
    (z₀ z₂ : MilnorKGroup Ω 2) (z₁ : ι → MilnorKGroup Ω 2)
    (h : z₀ - ∑ i : ι, z₁ i + ℓ • z₂ = 0) :
    galoisChernPadic Ω p hpΩ z₀ - ∑ i : ι, galoisChernPadic Ω p hpΩ (z₁ i) +
      ℓ • galoisChernPadic Ω p hpΩ z₂ = 0 := by
  have h' := congrArg (galoisChernPadic Ω p hpΩ) h
  simpa only [map_add, map_sub, map_sum, map_nsmul, map_zero] using h'

private lemma map_eq_of_skew {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {x x' : A} {y y' : B} (hx : x = -x') (hfx : f x' = y') (hy : y = -y') : f x = y := by
  rw [hx, map_neg, hfx, hy]

private lemma map_sub_eq_of_skew {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {x x' : A} {y₁ y₁' y₂ y₂' : B} (hx : x = -x') (hfx : f x' = y₁' - y₂')
    (hy₁ : y₁ = -y₁') (hy₂ : y₂ = -y₂') : f x = y₁ - y₂ := by
  rw [hx, map_neg, hfx, hy₁, hy₂]; abel

private lemma beilinsonKatoChernPadic_eq_symbol₂ {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb =
      galoisChernPadic (Y1FunctionField K L) p (isUnit_natCast_y1FunctionField φ L h4 p)
        (symbol₂ (y1SiegelUnitField φ L h4 c hc a ha) (y1SiegelUnitField φ L h4 d hd b hb)) := by
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  have h := beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField φ L h4 c d hc hd a b ha hb
  exact congrArg (galoisChernPadic (Y1FunctionField K L) p
    (isUnit_natCast_y1FunctionField φ L h4 p)) h

/-- **Vertical Wild Norm Relation for `beilinsonKatoChernPadic` (Right Factor, `ℓ ∣ L`)**
(Kato, Prop. 2.4 & §3): along `Y₁(L ℓ) → Y₁(L)`,
`cor(c_{Lℓ}(ℓ a, b)) = c_L(a, b)` in `PadicH2TateTwistTwo (Y1FunctionField K L) p`. -/
theorem beilinsonKatoChernPadic_norm_wild_right {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ L) (p : ℕ) [NeZero p]
    (c d : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haL : ¬((L : ℤ) ∣ a)) (hbℓ : ¬((ℓ : ℤ) ∣ b)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    let _ := finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have hdL : Nat.Coprime d (6 * L) :=
      hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ (ℓ : ℤ) * a) := fun ⟨q, hq⟩ ↦ haL ⟨q, mul_left_cancel₀
      (by exact_mod_cast hℓ.ne_zero : (ℓ : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
    have hbN : ¬(((L * ℓ : ℕ) : ℤ) ∣ b) :=
      fun h ↦ hbL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
    ∀ (σ : Y1FunctionField K (L * ℓ) →ₐ[Y1FunctionField K L]
        SeparableClosure (Y1FunctionField K L)),
      padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ
          (beilinsonKatoChernPadic φ (L * ℓ) h4N p c d hc hd ((ℓ : ℤ) * a) b haN hbN) =
        beilinsonKatoChernPadic φ L h4L p c d hcL hdL a b haL hbL := by
  intro _ _ h4N _ _ _ _ hcL hdL haN hbN σ
  have hdiv : L * ℓ / L = ℓ := Nat.mul_div_cancel_left ℓ (Nat.pos_of_ne_zero (NeZero.ne L))
  have hpull : Units.map (algebraMap (Y1FunctionField K L) (Y1FunctionField K (L * ℓ)) :
        Y1FunctionField K L →* Y1FunctionField K (L * ℓ))
      (y1SiegelUnitField φ L h4L c hcL a haL) =
      y1SiegelUnitField φ (L * ℓ) h4N c hc ((ℓ : ℤ) * a) haN := by
    have h1 := y1SiegelUnitField_degeneracy_pullback φ h4L (dvd_mul_right L ℓ) c hc a haL
    dsimp only at h1; simp only [hdiv] at h1
    exact (Units.ext rfl).trans h1
  have hnorm : Algebra.normUnits (Y1FunctionField K L)
      (y1SiegelUnitField φ (L * ℓ) h4N d hd b hbN) =
      y1SiegelUnitField φ L h4L d hdL b hbL :=
    y1SiegelUnitField_degeneracy_norm_wild φ h4L hℓ hdvd d hd b hbℓ hbL
  have hN := beilinsonKatoChernPadic_eq_symbol₂ φ (L * ℓ) h4N p c d hc hd ((ℓ : ℤ) * a) b haN hbN
  have hL := beilinsonKatoChernPadic_eq_symbol₂ φ L h4L p c d hcL hdL a b haL hbL
  exact (congrArg (padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ)
      hN).trans
    ((padicH2TateTwistTwoCor_galoisChernPadic_eq_of_norm p
      (isUnit_natCast_y1FunctionField φ L h4L p)
      (isUnit_natCast_y1FunctionField φ (L * ℓ) h4N p) σ _ _ _ _ hpull hnorm).trans hL.symm)

/-- **Vertical Wild Norm Relation for `beilinsonKatoChernPadic` (Left Factor, `ℓ ∣ L`)**:
`cor(c_{Lℓ}(a, ℓ b)) = c_L(a, b)` in `PadicH2TateTwistTwo (Y1FunctionField K L) p`. -/
theorem beilinsonKatoChernPadic_norm_wild_left {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ L) (p : ℕ) [NeZero p]
    (c d : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haℓ : ¬((ℓ : ℤ) ∣ a)) (haL : ¬((L : ℤ) ∣ a)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    let _ := finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have hdL : Nat.Coprime d (6 * L) :=
      hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ a) :=
      fun h ↦ haL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
    have hbN : ¬(((L * ℓ : ℕ) : ℤ) ∣ (ℓ : ℤ) * b) := fun ⟨q, hq⟩ ↦ hbL ⟨q, mul_left_cancel₀
      (by exact_mod_cast hℓ.ne_zero : (ℓ : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
    ∀ (σ : Y1FunctionField K (L * ℓ) →ₐ[Y1FunctionField K L]
        SeparableClosure (Y1FunctionField K L)),
      padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ
          (beilinsonKatoChernPadic φ (L * ℓ) h4N p c d hc hd a ((ℓ : ℤ) * b) haN hbN) =
        beilinsonKatoChernPadic φ L h4L p c d hcL hdL a b haL hbL := by
  intro _ _ h4N _ _ _ _ hcL hdL haN hbN σ
  exact map_eq_of_skew
    (padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ)
    (beilinsonKatoChernPadic_skew φ (L * ℓ) h4N p c d hc hd a ((ℓ : ℤ) * b) haN hbN)
    (beilinsonKatoChernPadic_norm_wild_right φ h4L hℓ hdvd p d c hd hc b a hbL haℓ haL σ)
    (beilinsonKatoChernPadic_skew φ L h4L p c d hcL hdL a b haL hbL)

/-- **Vertical $p$-Power Tower Norm Compatibility Along $Y_1(L p^{r+1}) \to Y_1(L p^r)$**
(Kato, §3): for a prime `p` with `p ∣ L` or `1 ≤ r`, corestriction preserves
`beilinsonKatoChernPadic` across every step of the $p$-adic modular tower. -/
theorem beilinsonKatoChernPadic_pPower_tower_norm {K : Type} [Field K] (φ : K →+* ℂ)
    {L p : ℕ} [NeZero L] (h4L : 4 ≤ L) (hp : p.Prime) (r : ℕ) (hpr : p ∣ L ∨ 1 ≤ r)
    (c d : ℕ) (hc : Nat.Coprime c (6 * (L * p ^ r * p))) (hd : Nat.Coprime d (6 * (L * p ^ r * p)))
    (a b : ℤ) (ha : ¬(((L * p ^ r : ℕ) : ℤ) ∣ a)) (hbp : ¬((p : ℤ) ∣ b))
    (hb : ¬(((L * p ^ r : ℕ) : ℤ) ∣ b)) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero (L * p ^ r) := ⟨mul_ne_zero (NeZero.ne L) (pow_ne_zero r hp.ne_zero)⟩
    let _ : NeZero (L * p ^ r * p) := ⟨mul_ne_zero (NeZero.ne (L * p ^ r)) hp.ne_zero⟩
    let h4r : 4 ≤ L * p ^ r := le_trans h4L (Nat.le_mul_of_pos_right L (pow_pos hp.pos r))
    let h4r1 : 4 ≤ L * p ^ r * p := le_trans h4r (Nat.le_mul_of_pos_right _ hp.pos)
    let _ : IsDomain (Y1CoordRing K (L * p ^ r)) :=
      isDomain_y1CoordRing_of_ringHom_complex φ (L * p ^ r) h4r
    let _ : IsDomain (Y1CoordRing K (L * p ^ r * p)) :=
      isDomain_y1CoordRing_of_ringHom_complex φ (L * p ^ r * p) h4r1
    let _ : Algebra (Y1FunctionField K (L * p ^ r)) (Y1FunctionField K (L * p ^ r * p)) :=
      (y1FunctionFieldDegeneracyHom φ h4r (dvd_mul_right (L * p ^ r) p)).toRingHom.toAlgebra
    let _ : FiniteDimensional (Y1FunctionField K (L * p ^ r))
        (Y1FunctionField K (L * p ^ r * p)) :=
      finiteDimensional_y1FunctionField_degeneracy φ h4r (dvd_mul_right (L * p ^ r) p)
    have hc' : Nat.Coprime c (6 * (L * p ^ r)) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right _ p))
    have hd' : Nat.Coprime d (6 * (L * p ^ r)) :=
      hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right _ p))
    have ha1 : ¬(((L * p ^ r * p : ℕ) : ℤ) ∣ (p : ℤ) * a) := fun ⟨q, hq⟩ ↦ ha ⟨q, mul_left_cancel₀
      (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
      (by push_cast at hq ⊢; linear_combination hq)⟩
    have hb1 : ¬(((L * p ^ r * p : ℕ) : ℤ) ∣ b) :=
      fun h ↦ hb (dvd_trans (by exact_mod_cast dvd_mul_right (L * p ^ r) p) h)
    ∀ (σ : Y1FunctionField K (L * p ^ r * p) →ₐ[Y1FunctionField K (L * p ^ r)]
        SeparableClosure (Y1FunctionField K (L * p ^ r))),
      padicH2TateTwistTwoCor (Y1FunctionField K (L * p ^ r)) p
          (Y1FunctionField K (L * p ^ r * p)) σ
          (beilinsonKatoChernPadic φ (L * p ^ r * p) h4r1 p c d hc hd ((p : ℤ) * a) b ha1 hb1) =
        beilinsonKatoChernPadic φ (L * p ^ r) h4r p c d hc' hd' a b ha hb := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (L * p ^ r) := ⟨mul_ne_zero (NeZero.ne L) (pow_ne_zero r hp.ne_zero)⟩
  let h4r : 4 ≤ L * p ^ r := le_trans h4L (Nat.le_mul_of_pos_right L (pow_pos hp.pos r))
  have hdvd : p ∣ L * p ^ r := by
    rcases hpr with hpL | hr1
    · exact dvd_mul_of_dvd_left hpL _
    · exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) L
  dsimp only
  exact beilinsonKatoChernPadic_norm_wild_right φ h4r hp hdvd p c d hc hd a b ha hbp hb

/-- **Horizontal Tame Norm Relation for `beilinsonKatoChernPadic` (Right Factor, `ℓ ∤ L`)**
(Kato, Prop. 2.4 & §3): along `Y₁(L ℓ) → Y₁(L)` with `u_ℓ = ℓ⁻¹ ∈ (ZMod L)ˣ`,
`cor(c_{Lℓ}(ℓ a, b)) = c_L(a, b) - c_L(a, u_ℓ b)` (the exact `(1 - ⟨ℓ⟩⁻¹)` Euler factor). -/
theorem beilinsonKatoChernPadic_norm_tame_right {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) (p : ℕ) [NeZero p]
    (c d : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haL : ¬((L : ℤ) ∣ a)) (hbℓ : ¬((ℓ : ℤ) ∣ b)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    let _ := finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have hdL : Nat.Coprime d (6 * L) :=
      hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ (ℓ : ℤ) * a) := fun ⟨q, hq⟩ ↦ haL ⟨q, mul_left_cancel₀
      (by exact_mod_cast hℓ.ne_zero : (ℓ : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
    have hbN : ¬(((L * ℓ : ℕ) : ℤ) ∣ b) :=
      fun h ↦ hbL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
    have hbuL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * b) := fun h ↦ hbL
      (((Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime uℓ.val.val L).mp
        (by simp))).symm).dvd_of_dvd_mul_left h)
    ∀ (σ : Y1FunctionField K (L * ℓ) →ₐ[Y1FunctionField K L]
        SeparableClosure (Y1FunctionField K L)),
      padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ
          (beilinsonKatoChernPadic φ (L * ℓ) h4N p c d hc hd ((ℓ : ℤ) * a) b haN hbN) =
        beilinsonKatoChernPadic φ L h4L p c d hcL hdL a b haL hbL -
          beilinsonKatoChernPadic φ L h4L p c d hcL hdL a ((uℓ.val.val : ℤ) * b) haL hbuL := by
  intro _ _ h4N _ _ _ _ uℓ hcL hdL haN hbN hbuL σ
  have hdiv : L * ℓ / L = ℓ := Nat.mul_div_cancel_left ℓ (Nat.pos_of_ne_zero (NeZero.ne L))
  have hpull : Units.map (algebraMap (Y1FunctionField K L) (Y1FunctionField K (L * ℓ)) :
        Y1FunctionField K L →* Y1FunctionField K (L * ℓ))
      (y1SiegelUnitField φ L h4L c hcL a haL) =
      y1SiegelUnitField φ (L * ℓ) h4N c hc ((ℓ : ℤ) * a) haN := by
    have h1 := y1SiegelUnitField_degeneracy_pullback φ h4L (dvd_mul_right L ℓ) c hc a haL
    dsimp only at h1; simp only [hdiv] at h1
    exact (Units.ext rfl).trans h1
  have hnorm0 : Algebra.normUnits (Y1FunctionField K L)
      (y1SiegelUnitField φ (L * ℓ) h4N d hd b hbN) =
      y1SiegelUnitField φ L h4L d hdL b hbL *
        (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom :
          Y1FunctionField K L →* Y1FunctionField K L)
          (y1SiegelUnitField φ L h4L d hdL b hbL))⁻¹ :=
    y1SiegelUnitField_degeneracy_norm_tame φ h4L hℓ hnd d hd b hbℓ hbL
  have hdiam : Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom :
        Y1FunctionField K L →* Y1FunctionField K L)
      (y1SiegelUnitField φ L h4L d hdL b hbL) =
      y1SiegelUnitField φ L h4L d hdL ((uℓ.val.val : ℤ) * b) hbuL :=
    y1SiegelUnitField_diamond_pullback φ L h4L uℓ d hdL b hbL
  have hnorm : Algebra.normUnits (Y1FunctionField K L)
      (y1SiegelUnitField φ (L * ℓ) h4N d hd b hbN) =
      y1SiegelUnitField φ L h4L d hdL b hbL *
        (y1SiegelUnitField φ L h4L d hdL ((uℓ.val.val : ℤ) * b) hbuL)⁻¹ := by
    rwa [hdiam] at hnorm0
  have hN := beilinsonKatoChernPadic_eq_symbol₂ φ (L * ℓ) h4N p c d hc hd ((ℓ : ℤ) * a) b haN hbN
  have hL₁ := beilinsonKatoChernPadic_eq_symbol₂ φ L h4L p c d hcL hdL a b haL hbL
  have hL₂ := beilinsonKatoChernPadic_eq_symbol₂ φ L h4L p c d hcL hdL a ((uℓ.val.val : ℤ) * b)
    haL hbuL
  exact (congrArg (padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ)
      hN).trans
    ((padicH2TateTwistTwoCor_galoisChernPadic_eq_of_norm_mul_inv p
      (isUnit_natCast_y1FunctionField φ L h4L p)
      (isUnit_natCast_y1FunctionField φ (L * ℓ) h4N p) σ _ _ _ _ _ hpull hnorm).trans
      (congrArg₂ (· - ·) hL₁.symm hL₂.symm))

/-- **Horizontal Tame Norm Relation for `beilinsonKatoChernPadic` (Left Factor, `ℓ ∤ L`)**:
`cor(c_{Lℓ}(a, ℓ b)) = c_L(a, b) - c_L(u_ℓ a, b)`. -/
theorem beilinsonKatoChernPadic_norm_tame_left {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) (p : ℕ) [NeZero p]
    (c d : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haℓ : ¬((ℓ : ℤ) ∣ a)) (haL : ¬((L : ℤ) ∣ a)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    let _ := finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have hdL : Nat.Coprime d (6 * L) :=
      hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ a) :=
      fun h ↦ haL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
    have hbN : ¬(((L * ℓ : ℕ) : ℤ) ∣ (ℓ : ℤ) * b) := fun ⟨q, hq⟩ ↦ hbL ⟨q, mul_left_cancel₀
      (by exact_mod_cast hℓ.ne_zero : (ℓ : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
    have hauL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * a) := fun h ↦ haL
      (((Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime uℓ.val.val L).mp
        (by simp))).symm).dvd_of_dvd_mul_left h)
    ∀ (σ : Y1FunctionField K (L * ℓ) →ₐ[Y1FunctionField K L]
        SeparableClosure (Y1FunctionField K L)),
      padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ
          (beilinsonKatoChernPadic φ (L * ℓ) h4N p c d hc hd a ((ℓ : ℤ) * b) haN hbN) =
        beilinsonKatoChernPadic φ L h4L p c d hcL hdL a b haL hbL -
          beilinsonKatoChernPadic φ L h4L p c d hcL hdL ((uℓ.val.val : ℤ) * a) b hauL hbL := by
  intro _ _ h4N _ _ _ _ uℓ hcL hdL haN hbN hauL σ
  exact map_sub_eq_of_skew
    (padicH2TateTwistTwoCor (Y1FunctionField K L) p (Y1FunctionField K (L * ℓ)) σ)
    (beilinsonKatoChernPadic_skew φ (L * ℓ) h4N p c d hc hd a ((ℓ : ℤ) * b) haN hbN)
    (beilinsonKatoChernPadic_norm_tame_right φ h4L hℓ hnd p d c hd hc b a hbL haℓ haL σ)
    (beilinsonKatoChernPadic_skew φ L h4L p c d hcL hdL a b haL hbL)
    (beilinsonKatoChernPadic_skew φ L h4L p c d hcL hdL ((uℓ.val.val : ℤ) * a) b hauL hbL)

private lemma padicH2TateTwistTwoCor_galoisChernPadic_algebraMap {FL M : Type}
    [Field FL] [Field M] [Algebra FL M] [FiniteDimensional FL M]
    (p : ℕ) (hpFL : IsUnit (p : FL)) (hpM : IsUnit (p : M))
    (σ : M →ₐ[FL] SeparableClosure FL) (u v : FLˣ) :
    padicH2TateTwistTwoCor FL p M σ
        (galoisChernPadic M p hpM
          (symbol₂ (Units.map (algebraMap FL M : FL →* M) u)
            (Units.map (algebraMap FL M : FL →* M) v))) =
      Module.finrank FL M • galoisChernPadic FL p hpFL (symbol₂ u v) := by
  rw [padicH2TateTwistTwoCor_galoisChernPadic_left FL p M σ hpFL u]
  have hnorm : Algebra.normUnits FL (Units.map (algebraMap FL M : FL →* M) v) =
      v ^ Module.finrank FL M := by
    apply Units.ext
    rw [Algebra.coe_normUnits, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
      Algebra.norm_algebraMap]
  rw [hnorm, symbol₂_pow_right, map_nsmul]

private lemma padicH2TateTwistTwoCor_hecke_euler_aux {FL M : Type} [Field FL] [Field M]
    [Algebra FL M] [FiniteDimensional FL M] (p : ℕ) (hpFL : IsUnit (p : FL))
    (hpM : IsUnit (p : M)) (σ : M →ₐ[FL] SeparableClosure FL) {ι : Type*} [Fintype ι] (ℓ : ℕ)
    (u v w w' : FLˣ) (hw : w' = w) (z₀ : MilnorKGroup FL 2) (hz₀ : z₀ = symbol₂ u v)
    (c₀ c₂ : PadicH2TateTwistTwo FL p)
    (hc₀ : c₀ = galoisChernPadic FL p hpFL (symbol₂ u v))
    (hc₂ : c₂ = galoisChernPadic FL p hpFL (symbol₂ u w)) (z₁ : ι → MilnorKGroup M 2)
    (h : galoisChernPadic M p hpM (MilnorKGroup.map 2 (algebraMap FL M) z₀) -
        (∑ i : ι, galoisChernPadic M p hpM (z₁ i)) +
        ℓ • galoisChernPadic M p hpM
          (symbol₂ (Units.map (algebraMap FL M : FL →* M) u)
            (Units.map (algebraMap FL M : FL →* M) w')) = 0) :
    Module.finrank FL M • c₀ -
      (∑ i : ι, padicH2TateTwistTwoCor FL p M σ (galoisChernPadic M p hpM (z₁ i))) +
      (ℓ * Module.finrank FL M) • c₂ = 0 := by
  subst hw; subst hz₀; subst hc₀; subst hc₂
  rw [MilnorKGroup.map_symbol₂] at h
  have h' := congrArg (padicH2TateTwistTwoCor FL p M σ) h
  simp only [map_add, map_sub, map_sum, map_nsmul, map_zero,
    padicH2TateTwistTwoCor_galoisChernPadic_algebraMap p hpFL hpM σ, ← mul_nsmul,
    mul_comm (Module.finrank FL M) ℓ] at h'
  exact h'

/-- **Non-Vacuous Right-Slot Dual Hecke Euler-Factor Annihilation on `PadicH2TateTwistTwo`**
(Kato, Prop. 2.4 & §3): holding the left Siegel unit fixed at `ι({}_c g_{L, a})` and applying the
finite-level Vélu Hecke evaluations `ev_H^M` to the right Siegel unit, the dual Hecke polynomial
`1 - T'_ℓ + ℓ ⟨ℓ⟩⁻¹` annihilates the base-changed `p`-adic Beilinson--Kato class inside
`PadicH2TateTwistTwo M p` over the finite splitting extension
`M = y1VeluHeckeSplittingField φ L h4L hℓ hnd` of `Y1FunctionField K L`. -/
theorem beilinsonKatoChernPadic_hecke_eulerFactor {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) (p : ℕ) [NeZero p]
    (c d : ℕ) (hcL : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haL : ¬((L : ℤ) ∣ a)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let FL := Y1FunctionField K L
    let _ : CharZero FL := charZero_y1FunctionField φ L h4L
    let M := ↥(y1VeluHeckeSplittingField φ L h4L hℓ hnd)
    let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap FL M).injective
    have hLM : IsUnit (L : M) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hpM : IsUnit (p : M) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))
    have hdL : d.Coprime (6 * L) := hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have hbuL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * b) := fun h ↦ hbL
      ((Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime uℓ)).symm.dvd_of_dvd_mul_left h)
    galoisChernPadic M p hpM
        (MilnorKGroup.map 2 (algebraMap FL M)
          (beilinsonKatoZetaField φ L h4L c d hcL hdL a b haL hbL)) -
      (∑ H : y1VeluHeckeSubgroups φ L h4L hℓ,
        galoisChernPadic M p hpM
          (symbol₂ (Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L c hcL a haL))
            (Units.map (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H : Y1CoordRing M L →* M)
              (y1SiegelUnit M L h4L hLM d hdL ((uℓ.val.val : ℤ) * b) hbuL)))) +
      ℓ • galoisChernPadic M p hpM
        (symbol₂ (Units.map (algebraMap FL M : FL →* M) (y1SiegelUnitField φ L h4L c hcL a haL))
          (Units.map (algebraMap FL M : FL →* M)
            (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom : FL →* FL)
              (y1SiegelUnitField φ L h4L d hdL b hbL)))) = 0 := by
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  let FL := Y1FunctionField K L
  let _ : CharZero FL := charZero_y1FunctionField φ L h4L
  let M := ↥(y1VeluHeckeSplittingField φ L h4L hℓ hnd)
  let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap FL M).injective
  have hpM : IsUnit (p : M) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))
  dsimp only
  have hK2 := beilinsonKatoZetaField_veluHecke_eulerFactor_finite φ L h4L hℓ hnd c d hcL hd a b
    haL hbL
  dsimp only at hK2
  exact galoisChernPadic_hecke_euler_aux p hpM ℓ _ _ _ hK2

/-- **Corestricted Right-Slot Dual Hecke Euler-Factor Identity in
`PadicH2TateTwistTwo (Y1FunctionField K L) p`**: applying `padicH2TateTwistTwoCor FL p M σ` along
the finite splitting extension `M = y1VeluHeckeSplittingField φ L h4L hℓ hnd` descends
`beilinsonKatoChernPadic_hecke_eulerFactor` directly into
`PadicH2TateTwistTwo (Y1FunctionField K L) p`. -/
theorem beilinsonKatoChernPadic_hecke_eulerFactor_cor {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) (p : ℕ) [NeZero p]
    (c d : ℕ) (hcL : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * (L * ℓ)))
    (a b : ℤ) (haL : ¬((L : ℤ) ∣ a)) (hbL : ¬((L : ℤ) ∣ b)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let FL := Y1FunctionField K L
    let _ : CharZero FL := charZero_y1FunctionField φ L h4L
    let M := ↥(y1VeluHeckeSplittingField φ L h4L hℓ hnd)
    let _ : FiniteDimensional FL M := finiteDimensional_y1VeluHeckeSplittingField φ L h4L hℓ hnd
    let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap FL M).injective
    have hLM : IsUnit (L : M) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hpM : IsUnit (p : M) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))
    have hdL : d.Coprime (6 * L) := hd.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have hbuL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * b) := fun h ↦ hbL
      ((Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime uℓ)).symm.dvd_of_dvd_mul_left h)
    ∀ (σ : M →ₐ[FL] SeparableClosure FL),
      Module.finrank FL M • beilinsonKatoChernPadic φ L h4L p c d hcL hdL a b haL hbL -
        (∑ H : y1VeluHeckeSubgroups φ L h4L hℓ,
          padicH2TateTwistTwoCor FL p M σ
            (galoisChernPadic M p hpM
              (symbol₂ (Units.map (algebraMap FL M : FL →* M)
                  (y1SiegelUnitField φ L h4L c hcL a haL))
                (Units.map (y1VeluHeckeEvalFinite φ L h4L hℓ hnd H : Y1CoordRing M L →* M)
                  (y1SiegelUnit M L h4L hLM d hdL ((uℓ.val.val : ℤ) * b) hbuL))))) +
        (ℓ * Module.finrank FL M) •
          beilinsonKatoChernPadic φ L h4L p c d hcL hdL a ((uℓ.val.val : ℤ) * b) haL hbuL = 0 := by
  intro _ FL _ M _ _ hLM hpM hdL uℓ hbuL σ
  have hM0 := beilinsonKatoChernPadic_hecke_eulerFactor φ L h4L hℓ hnd p c d hcL hd a b haL hbL
  dsimp only at hM0
  exact padicH2TateTwistTwoCor_hecke_euler_aux p (isUnit_natCast_y1FunctionField φ L h4L p) hpM σ ℓ
    _ _ _ _ (y1SiegelUnitField_diamond_pullback φ L h4L uℓ d hdL b hbL) _
    (beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField φ L h4L c d hcL hdL a b haL hbL) _ _
    (beilinsonKatoChernPadic_eq_symbol₂ φ L h4L p c d hcL hdL a b haL hbL)
    (beilinsonKatoChernPadic_eq_symbol₂ φ L h4L p c d hcL hdL a ((uℓ.val.val : ℤ) * b) haL hbuL)
    _ hM0

/-- **Smoothing-Removal Compatibility Under Corestriction** (left smoothing factor `c₁, c₂`):
corestriction along `Y₁(N) → Y₁(M)` commutes with Kato's `(c₁, c₂)`-smoothing relation. -/
theorem beilinsonKatoChernPadic_cor_smoothing_left {K : Type} [Field K] (φ : K →+* ℂ)
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (p : ℕ) [NeZero p]
    (c₁ c₂ d : ℕ) (hc₁ : Nat.Coprime c₁ (6 * N)) (hc₂ : Nat.Coprime c₂ (6 * N))
    (hd : Nat.Coprime d (6 * N)) (a b : ℤ) (ha : ¬((N : ℤ) ∣ a)) (hb : ¬((N : ℤ) ∣ b)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ : Algebra (Y1FunctionField K M) (Y1FunctionField K N) :=
      (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    let _ : FiniteDimensional (Y1FunctionField K M) (Y1FunctionField K N) :=
      finiteDimensional_y1FunctionField_degeneracy φ h4M hMN
    ∀ (σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] SeparableClosure (Y1FunctionField K M)),
      let cor := padicH2TateTwistTwoCor (Y1FunctionField K M) p (Y1FunctionField K N) σ
      c₂ ^ 2 • cor (beilinsonKatoChernPadic φ N h4N p c₁ d hc₁ hd a b ha hb) -
          cor (beilinsonKatoChernPadic φ N h4N p c₁ d hc₁ hd ((c₂ : ℤ) * a) b
            (not_dvd_mul_of_coprime hc₂ ha) hb) =
        c₁ ^ 2 • cor (beilinsonKatoChernPadic φ N h4N p c₂ d hc₂ hd a b ha hb) -
          cor (beilinsonKatoChernPadic φ N h4N p c₂ d hc₂ hd ((c₁ : ℤ) * a) b
            (not_dvd_mul_of_coprime hc₁ ha) hb) := by
  intro h4N _ _ _ _ σ
  have h := congrArg (padicH2TateTwistTwoCor (Y1FunctionField K M) p (Y1FunctionField K N) σ)
    (beilinsonKatoChernPadic_smoothing_left φ N h4N p c₁ c₂ d hc₁ hc₂ hd a b ha hb)
  simpa only [map_sub, map_nsmul] using h

/-- **Smoothing-Removal Compatibility Under Corestriction** (right smoothing factor `d₁, d₂`):
corestriction along `Y₁(N) → Y₁(M)` commutes with Kato's `(d₁, d₂)`-smoothing relation. -/
theorem beilinsonKatoChernPadic_cor_smoothing_right {K : Type} [Field K] (φ : K →+* ℂ)
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (p : ℕ) [NeZero p]
    (c d₁ d₂ : ℕ) (hc : Nat.Coprime c (6 * N)) (hd₁ : Nat.Coprime d₁ (6 * N))
    (hd₂ : Nat.Coprime d₂ (6 * N)) (a b : ℤ) (ha : ¬((N : ℤ) ∣ a)) (hb : ¬((N : ℤ) ∣ b)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ : Algebra (Y1FunctionField K M) (Y1FunctionField K N) :=
      (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    let _ : FiniteDimensional (Y1FunctionField K M) (Y1FunctionField K N) :=
      finiteDimensional_y1FunctionField_degeneracy φ h4M hMN
    ∀ (σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] SeparableClosure (Y1FunctionField K M)),
      let cor := padicH2TateTwistTwoCor (Y1FunctionField K M) p (Y1FunctionField K N) σ
      d₂ ^ 2 • cor (beilinsonKatoChernPadic φ N h4N p c d₁ hc hd₁ a b ha hb) -
          cor (beilinsonKatoChernPadic φ N h4N p c d₁ hc hd₁ a ((d₂ : ℤ) * b) ha
            (not_dvd_mul_of_coprime hd₂ hb)) =
        d₁ ^ 2 • cor (beilinsonKatoChernPadic φ N h4N p c d₂ hc hd₂ a b ha hb) -
          cor (beilinsonKatoChernPadic φ N h4N p c d₂ hc hd₂ a ((d₁ : ℤ) * b) ha
            (not_dvd_mul_of_coprime hd₁ hb)) := by
  intro h4N _ _ _ _ σ
  have h := congrArg (padicH2TateTwistTwoCor (Y1FunctionField K M) p (Y1FunctionField K N) σ)
    (beilinsonKatoChernPadic_smoothing_right φ N h4N p c d₁ d₂ hc hd₁ hd₂ a b ha hb)
  simpa only [map_sub, map_nsmul] using h

end PadicCorestrictionAndNorms

/-! ### 3. Closed Concrete Ground Witnesses and Drop-One-Hypothesis Sharpness -/

section GroundExamplesAndSharpness

private lemma smoothedCuspOrder_eq' (L c : ℕ) (a : ℤ) :
    smoothedCuspOrder L c a =
      (L : ℝ) * (((c : ℝ) ^ 2 * periodicBernoulliQuad ((a : ℝ) / (L : ℝ)) -
        periodicBernoulliQuad (((c : ℤ) * a : ℤ) / (L : ℝ))) / 2) := rfl

private lemma smoothedCuspOrderInt_eq' (L c : ℕ) (a : ℤ) :
    smoothedCuspOrderInt L c a =
      (((c : ℤ) ^ 2 - 1) / 12) * (L : ℤ) +
        (c : ℤ) * (a % (L : ℤ)) * (((c : ℤ) * (a % (L : ℤ))) / (L : ℤ)) -
        ((((c : ℤ) * (a % (L : ℤ))) / (L : ℤ)) *
          ((((c : ℤ) * (a % (L : ℤ))) / (L : ℤ)) + 1) / 2) * (L : ℤ) -
        (((c : ℤ) * ((c : ℤ) - 1)) / 2) * (a % (L : ℤ)) := rfl

private lemma periodicBernoulliQuad_eq' (x : ℝ) :
    periodicBernoulliQuad x = Int.fract x ^ 2 - Int.fract x + (1 : ℝ) / 6 := rfl

/-- **Concrete Small-Level Modular-Tower Degrees** over `ℚ` across
`L ∈ {4, 5, 7, 8, 12}` and `ℓ ∈ {2, 3, 5, 7}` (both wild `ℓ²` and tame `ℓ² - 1` cases). -/
theorem finrank_y1FunctionField_small_levels :
    (let _ : IsDomain (Y1CoordRing ℚ 4) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) 4 (by omega)
     let _ : IsDomain (Y1CoordRing ℚ (4 * 2)) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) (4 * 2) (by omega)
     let _ : Algebra (Y1FunctionField ℚ 4) (Y1FunctionField ℚ (4 * 2)) :=
        (y1FunctionFieldDegeneracyHom (Rat.castHom ℂ) (M := 4) (N := 4 * 2)
          (by omega) (dvd_mul_right 4 2)).toRingHom.toAlgebra
     Module.finrank (Y1FunctionField ℚ 4) (Y1FunctionField ℚ (4 * 2)) = 4) ∧
    (let _ : IsDomain (Y1CoordRing ℚ 4) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) 4 (by omega)
     let _ : IsDomain (Y1CoordRing ℚ (4 * 3)) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) (4 * 3) (by omega)
     let _ : Algebra (Y1FunctionField ℚ 4) (Y1FunctionField ℚ (4 * 3)) :=
        (y1FunctionFieldDegeneracyHom (Rat.castHom ℂ) (M := 4) (N := 4 * 3)
          (by omega) (dvd_mul_right 4 3)).toRingHom.toAlgebra
     Module.finrank (Y1FunctionField ℚ 4) (Y1FunctionField ℚ (4 * 3)) = 8) ∧
    (let _ : IsDomain (Y1CoordRing ℚ 5) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) 5 (by omega)
     let _ : IsDomain (Y1CoordRing ℚ (5 * 5)) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) (5 * 5) (by omega)
     let _ : Algebra (Y1FunctionField ℚ 5) (Y1FunctionField ℚ (5 * 5)) :=
        (y1FunctionFieldDegeneracyHom (Rat.castHom ℂ) (M := 5) (N := 5 * 5)
          (by omega) (dvd_mul_right 5 5)).toRingHom.toAlgebra
     Module.finrank (Y1FunctionField ℚ 5) (Y1FunctionField ℚ (5 * 5)) = 25) ∧
    (let _ : IsDomain (Y1CoordRing ℚ 7) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) 7 (by omega)
     let _ : IsDomain (Y1CoordRing ℚ (7 * 2)) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) (7 * 2) (by omega)
     let _ : Algebra (Y1FunctionField ℚ 7) (Y1FunctionField ℚ (7 * 2)) :=
        (y1FunctionFieldDegeneracyHom (Rat.castHom ℂ) (M := 7) (N := 7 * 2)
          (by omega) (dvd_mul_right 7 2)).toRingHom.toAlgebra
     Module.finrank (Y1FunctionField ℚ 7) (Y1FunctionField ℚ (7 * 2)) = 3) ∧
    (let _ : IsDomain (Y1CoordRing ℚ 8) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) 8 (by omega)
     let _ : IsDomain (Y1CoordRing ℚ (8 * 5)) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) (8 * 5) (by omega)
     let _ : Algebra (Y1FunctionField ℚ 8) (Y1FunctionField ℚ (8 * 5)) :=
        (y1FunctionFieldDegeneracyHom (Rat.castHom ℂ) (M := 8) (N := 8 * 5)
          (by omega) (dvd_mul_right 8 5)).toRingHom.toAlgebra
     Module.finrank (Y1FunctionField ℚ 8) (Y1FunctionField ℚ (8 * 5)) = 24) ∧
    (let _ : IsDomain (Y1CoordRing ℚ 12) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) 12 (by omega)
     let _ : IsDomain (Y1CoordRing ℚ (12 * 7)) :=
        isDomain_y1CoordRing_of_ringHom_complex (Rat.castHom ℂ) (12 * 7) (by omega)
     let _ : Algebra (Y1FunctionField ℚ 12) (Y1FunctionField ℚ (12 * 7)) :=
        (y1FunctionFieldDegeneracyHom (Rat.castHom ℂ) (M := 12) (N := 12 * 7)
          (by omega) (dvd_mul_right 12 7)).toRingHom.toAlgebra
     Module.finrank (Y1FunctionField ℚ 12) (Y1FunctionField ℚ (12 * 7)) = 48) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_y1FunctionField_degeneracy_wild (Rat.castHom ℂ) (L := 4) (ℓ := 2) (by omega)
      (by norm_num) (by norm_num)
  · simpa using finrank_y1FunctionField_degeneracy_tame (Rat.castHom ℂ) (L := 4) (ℓ := 3) (by omega)
      (by norm_num) (by norm_num)
  · simpa using finrank_y1FunctionField_degeneracy_wild (Rat.castHom ℂ) (L := 5) (ℓ := 5) (by omega)
      (by norm_num) (by norm_num)
  · simpa using finrank_y1FunctionField_degeneracy_tame (Rat.castHom ℂ) (L := 7) (ℓ := 2) (by omega)
      (by norm_num) (by norm_num)
  · simpa using finrank_y1FunctionField_degeneracy_tame (Rat.castHom ℂ) (L := 8) (ℓ := 5) (by omega)
      (by norm_num) (by norm_num)
  · simpa using finrank_y1FunctionField_degeneracy_tame (Rat.castHom ℂ) (L := 12) (ℓ := 7)
      (by omega) (by norm_num) (by norm_num)

/-- **Concrete Small-Level Cusp-Order and Raabe Norm Values** across
`L ∈ {4, 5, 7, 8, 12}` and `ℓ ∈ {2, 3, 5, 7}`. -/
theorem smoothedCuspOrder_raabe_small_levels :
    (∑ r ∈ Finset.range 2, smoothedCuspOrder (4 * 2) 5 (1 + (r : ℤ) * 4) = (-1 : ℝ)) ∧
    (∑ r ∈ Finset.range 3, smoothedCuspOrder (5 * 3) 7 (1 + (r : ℤ) * 5) = (1 : ℝ)) ∧
    (∑ r ∈ Finset.range 2, smoothedCuspOrder (7 * 2) 5 (1 + (r : ℤ) * 7) = (4 : ℝ)) ∧
    (∑ r ∈ Finset.range 5, smoothedCuspOrder (8 * 5) 7 (1 + (r : ℤ) * 8) = (11 : ℝ)) ∧
    (∑ r ∈ Finset.range 7, smoothedCuspOrder (12 * 7) 5 (1 + (r : ℤ) * 12) = (14 : ℝ)) := by
  have hstep : ∀ (L m c : ℕ), (hL : 1 ≤ L) → (hm : 1 ≤ m) → Nat.Coprime c m → Nat.Coprime c 6 →
      ∑ r ∈ Finset.range m, smoothedCuspOrder (L * m) c (1 + (r : ℤ) * (L : ℤ)) =
        (smoothedCuspOrderInt L c 1 : ℝ) := fun L m c hL hm hcm hc6 ↦ by
    rw [smoothedCuspOrder_raabe_wild hL hm hcm 1, smoothedCuspOrder_eq_intCast 1 hL hc6]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (4 : ℤ) = (4 : ℕ) from rfl, hstep 4 2 5 (by omega) (by omega) (by norm_num)
      (by norm_num), smoothedCuspOrderInt_eq']; norm_num
  · rw [show (5 : ℤ) = (5 : ℕ) from rfl, hstep 5 3 7 (by omega) (by omega) (by norm_num)
      (by norm_num), smoothedCuspOrderInt_eq']; norm_num
  · rw [show (7 : ℤ) = (7 : ℕ) from rfl, hstep 7 2 5 (by omega) (by omega) (by norm_num)
      (by norm_num), smoothedCuspOrderInt_eq']; norm_num
  · rw [show (8 : ℤ) = (8 : ℕ) from rfl, hstep 8 5 7 (by omega) (by omega) (by norm_num)
      (by norm_num), smoothedCuspOrderInt_eq']; norm_num
  · rw [show (12 : ℤ) = (12 : ℕ) from rfl, hstep 12 7 5 (by omega) (by omega) (by norm_num)
      (by norm_num), smoothedCuspOrderInt_eq']; norm_num

/-- **Combined Level-`4` Non-Triviality**: simultaneously establishes non-triviality of the
universal Siegel unit `${}_5 g_{4, 1} ≠ 1`, the level-`4` Beilinson--Kato symbol in
$K_2^{\mathrm{M}}$ (non-$2$-torsion via the $31$-adic tame symbol), and `galoisChernPadic ℚ 2` on
`{-1, -1}`. -/
theorem beilinsonKatoNorm_nontrivial_levelFour :
    (have h4Q : IsUnit (4 : ℚ) := by norm_num
     have hc : Nat.Coprime 5 (6 * 4) := by norm_num
     have h1 : ¬((4 : ℤ) ∣ (1 : ℤ)) := by omega
     y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 ≠ 1) ∧
    (have h4Q : IsUnit (4 : ℚ) := by norm_num
     have hc : Nat.Coprime 5 (6 * 4) := by norm_num
     have h1 : ¬((4 : ℤ) ∣ (1 : ℤ)) := by omega
     have h2 : ¬((4 : ℤ) ∣ (2 : ℤ)) := by omega
     2 • beilinsonKatoZeta ℚ 4 (by omega) h4Q 5 5 hc hc 1 2 h1 h2 ≠ 0) ∧
    galoisChernPadic ℚ 2 (isUnit_of_invertible (2 : ℚ)) (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) ≠ 0 :=
  ⟨y1SiegelUnit_nontrivial_levelFour, beilinsonKatoZeta_levelFour_tame31_nonTwoTorsion.2,
    galoisChernPadic_rat_two_neg_one_ne_zero⟩

/-- **Drop-One-Hypothesis Sharpness (Coprimality `gcd(c, 6 L) = 1`)**: dropping `gcd(c, 6) = 1`
breaks integrality of the smoothed cusp order even when `gcd(c, L) = 1`:
`smoothedCuspOrder 4 3 1 = -1/3 ∉ ℤ` and `smoothedCuspOrder 5 2 1 = 1/4 ∉ ℤ`. -/
theorem sharpness_drop_coprime_c :
    smoothedCuspOrder 4 3 1 = -(1 : ℝ) / 3 ∧ (∀ n : ℤ, smoothedCuspOrder 4 3 1 ≠ (n : ℝ)) ∧
    smoothedCuspOrder 5 2 1 = (1 : ℝ) / 4 ∧ (∀ n : ℤ, smoothedCuspOrder 5 2 1 ≠ (n : ℝ)) := by
  have hfr : ∀ (L : ℕ) (b : ℕ), 0 < L → b < L → Int.fract ((b : ℝ) / (L : ℝ)) = (b : ℝ) / (L : ℝ) :=
    fun L b hL hb ↦ Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_lt_one (by exact_mod_cast hL)).mpr (by exact_mod_cast hb)⟩
  have h43 : smoothedCuspOrder 4 3 1 = -(1 : ℝ) / 3 := by
    rw [smoothedCuspOrder_eq', periodicBernoulliQuad_eq', periodicBernoulliQuad_eq',
      (show Int.fract (((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 / 4 by
        simpa using hfr 4 1 (by omega) (by omega)),
      (show Int.fract ((((3 : ℕ) : ℤ) * 1 : ℤ) / ((4 : ℕ) : ℝ)) = 3 / 4 by
        simpa using hfr 4 3 (by omega) (by omega))]; norm_num
  have h52 : smoothedCuspOrder 5 2 1 = (1 : ℝ) / 4 := by
    rw [smoothedCuspOrder_eq', periodicBernoulliQuad_eq', periodicBernoulliQuad_eq',
      (show Int.fract (((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) = 1 / 5 by
        simpa using hfr 5 1 (by omega) (by omega)),
      (show Int.fract ((((2 : ℕ) : ℤ) * 1 : ℤ) / ((5 : ℕ) : ℝ)) = 2 / 5 by
        simpa using hfr 5 2 (by omega) (by omega))]; norm_num
  refine ⟨h43, fun n hn ↦ ?_, h52, fun n hn ↦ ?_⟩
  · rw [h43] at hn
    have hZ : (3 * n : ℤ) = -1 :=
      by exact_mod_cast (show ((3 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linarith)
    omega
  · rw [h52] at hn
    have hZ : (4 * n : ℤ) = 1 :=
      by exact_mod_cast (show ((4 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith)
    omega

/-- **Drop-One-Hypothesis Sharpness (Wild `ℓ ∣ L` vs Tame `ℓ ∤ L` Euler-Factor Distinction)**:
for every prime `ℓ`, the wild degree `ℓ²` strictly differs from the tame degree `ℓ² - 1`, and at
`(L, ℓ, c, a) = (4, 3, 5, 1)` the omitted tame Euler-factor cusp term equals `-3 ≠ 0`, so the
uncorrected wild sum disagrees with the tame sum. -/
theorem sharpness_wild_vs_tame_eulerFactor :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ^ 2 ≠ ℓ ^ 2 - 1) ∧
    (∑ r ∈ (Finset.range 3).erase 2, smoothedCuspOrder (4 * 3) 5 (1 + (r : ℤ) * 4) ≠
      smoothedCuspOrder 4 5 1) := by
  refine ⟨fun ℓ hℓ ↦ by have := hℓ.one_lt; have h1 : 1 ≤ ℓ ^ 2 := (by nlinarith); omega, ?_⟩
  obtain ⟨r₀, hr₀, hdvd, hsum⟩ := smoothedCuspOrder_raabe_tame (L := 4) (ℓ := 3) (c := 5)
    (by omega) (by norm_num) (by norm_num) (by norm_num) 1
  have hr₀_eq : r₀ = 2 := by
    have hlt := Finset.mem_range.mp hr₀
    rcases (by omega : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2) with rfl | rfl | rfl <;>
      first | rfl | norm_num at hdvd
  rw [hr₀_eq] at hsum
  have hval : smoothedCuspOrder 4 5 ((1 + (2 : ℤ) * (4 : ℕ)) / (3 : ℤ)) = (-1 : ℝ) := by
    rw [show ((1 + (2 : ℤ) * (4 : ℕ)) / (3 : ℤ)) = 3 by norm_num,
      smoothedCuspOrder_eq_intCast 3 (by omega) (by norm_num), smoothedCuspOrderInt_eq']; norm_num
  have hsum' : ∑ r ∈ (Finset.range 3).erase 2, smoothedCuspOrder (4 * 3) 5 (1 + (r : ℤ) * 4) =
      smoothedCuspOrder 4 5 1 -
        (3 : ℝ) * smoothedCuspOrder 4 5 ((1 + (2 : ℤ) * (4 : ℕ)) / (3 : ℤ)) := by
    simpa only [Nat.cast_ofNat] using hsum
  rw [hsum', hval]; intro heq; linarith

/-- **Drop-One-Hypothesis Sharpness (Invariance in `milnorK2GaloisTrace`)**: dropping the
invariance hypothesis `∀ i ∈ s, σ_i(u) = u` causes the trace contraction identity
`∑_i σ_{i,*}{u, v} = {u, ∏_i σ_i(v)}` to fail even on the 2-element swap action on `ℚ × ℚ`. -/
theorem sharpness_drop_diamond_invariance :
    let swap : ℚ × ℚ →+* ℚ × ℚ :=
      { toFun := fun p ↦ (p.2, p.1)
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let σ : Bool → (ℚ × ℚ →+* ℚ × ℚ) := fun b ↦ if b then swap else RingHom.id (ℚ × ℚ)
    let u : (ℚ × ℚ)ˣ := ⟨(-1, 1), (-1, 1), by ext <;> norm_num, by ext <;> norm_num⟩
    milnorK2GaloisTrace (Finset.univ : Finset Bool) σ (symbol₂ u u) ≠
      symbol₂ u (∏ b ∈ (Finset.univ : Finset Bool), Units.map (σ b : ℚ × ℚ →* ℚ × ℚ) u) := by
  intro swap σ u heq
  have hmap := congrArg (fun z ↦ realHilbertSymbolHom
    (Multiplicative.ofAdd (MilnorKGroup.map 2 (RingHom.snd ℚ ℚ) z))) heq
  have hlhs : realHilbertSymbolHom (Multiplicative.ofAdd (MilnorKGroup.map 2 (RingHom.snd ℚ ℚ)
      (milnorK2GaloisTrace (Finset.univ : Finset Bool) σ (symbol₂ u u)))) = -1 := by
    simp only [milnorK2GaloisTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.sum_bool,
      σ, ↓reduceIte, Bool.false_eq_true, map_add, MilnorKGroup.map_symbol₂, ofAdd_add, map_mul,
      realHilbertSymbolHom_ofAdd_symbol₂]
    have h1 : Units.map (Rat.castHom ℝ : ℚ →* ℝ) (Units.map (RingHom.snd ℚ ℚ : ℚ × ℚ →* ℚ)
        (Units.map (RingHom.id (ℚ × ℚ) : ℚ × ℚ →* ℚ × ℚ) u)) = 1 := by ext; simp [u]
    have h2 : Units.map (Rat.castHom ℝ : ℚ →* ℝ) (Units.map (RingHom.snd ℚ ℚ : ℚ × ℚ →* ℚ)
        (Units.map (swap : ℚ × ℚ →* ℚ × ℚ) u)) = -1 := by ext; simp [u, swap]
    rw [h1, h2, TauCeti.hilbertSymbol_one_left, mul_one]
    exact (TauCeti.hilbertSymbol_eq_neg_one_iff (-1 : ℝˣ) (-1)).mpr fun ⟨x, y, h⟩ ↦ by
      simp only [Units.val_neg, Units.val_one] at h; nlinarith [sq_nonneg x, sq_nonneg y]
  have hrhs : realHilbertSymbolHom (Multiplicative.ofAdd (MilnorKGroup.map 2 (RingHom.snd ℚ ℚ)
      (symbol₂ u (∏ b ∈ (Finset.univ : Finset Bool),
        Units.map (σ b : ℚ × ℚ →* ℚ × ℚ) u)))) = 1 := by
    rw [MilnorKGroup.map_symbol₂, realHilbertSymbolHom_ofAdd_symbol₂]
    have h1 : Units.map (Rat.castHom ℝ : ℚ →* ℝ) (Units.map (RingHom.snd ℚ ℚ : ℚ × ℚ →* ℚ) u) =
        1 := by ext; simp [u]
    rw [h1, TauCeti.hilbertSymbol_one_left]
  rw [hlhs, hrhs] at hmap
  have hval := congrArg Units.val hmap
  norm_num at hval

end GroundExamplesAndSharpness

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
