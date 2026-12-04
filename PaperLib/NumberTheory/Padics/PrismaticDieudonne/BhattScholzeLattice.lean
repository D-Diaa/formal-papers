/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.PrismaticDieudonne.PrismaticDieudonneHodge
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Prismatic F-Crystals, Etale `(φ, G)`-Modules, and Bhatt--Scholze Comparison
Under standard Lean axioms: prismatic `F`-crystals (`locFrobEquiv`, `toBreuilKisinModule`,
`nygaardModDFil`, `kisin_lattice_height_bound`), coupled `PrismPeriodComparison` etale
`(φ, G)`-modules (`bhattScholze_crystalline_lattice_equiv`), Katz--Fontaine--Lang, and `p = 5`.
-/
public section
noncomputable section
open RingTheory.PrismNygaardReesSen RingTheory.PrismNygaardReesSen.OrientedBoundedPrism
open Module (Basis finrank)
open Function (Bijective Injective Surjective)
open TensorProduct (inductionOn tmul_add add_tmul smul_tmul' tmul_smul smul_tmul)
open scoped nonZeroDivisors TensorProduct
namespace PaperLib.PrismaticDieudonne
universe u v w
/-! ### 1. Effective and General Prismatic `F`-Crystals, Filtrations, and Kisin Bounds -/
section PrismaticFCrystals
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
/-- Effective prismatic `F`-crystal of height `≤ h` over `P = (A, (d))` on `M`. -/
structure EffectivePrismaticFCrystal (P : OrientedBoundedPrism p A) (h : ℕ)
    (M : Type v) [AddCommGroup M] [Module A M] where
  /-- `φ`-semilinear Frobenius. -/ frob : M →ₛₗ[P.deltaStruct.frobeniusLift] M
  /-- `A`-linear height-`h` Verschiebung. -/ verschiebung : M →ₗ[A] FrobPullback P M
  /-- `φ_lin (ψ_M x) = d^h • x`. -/
  frob_comp_verschiebung : ∀ x : M, frobLinearize P frob (verschiebung x) = P.d ^ h • x
  /-- `ψ_M (φ_lin y) = d^h • y`. -/
  verschiebung_comp_frob : ∀ y, verschiebung (frobLinearize P frob y) = P.d ^ h • y
namespace EffectivePrismaticFCrystal
variable {P : OrientedBoundedPrism p A} {h : ℕ} {M : Type v} [AddCommGroup M] [Module A M]
  (E : EffectivePrismaticFCrystal P h M)
/-- `A`-linearized Frobenius `φ_lin : φ^* M →ₗ[A] M`. -/
@[expose] def frobLin : FrobPullback P M →ₗ[A] M := frobLinearize P E.frob
@[simp] theorem frobLin_tmul (a : A) (m : M) : E.frobLin (a ⊗ₜ[FrobeniusSource P]
    (⟨m⟩ : PrismaticSourceMod P M)) = a • E.frob m := frobLinearize_tmul P E.frob a m
@[simp] theorem frobLin_verschiebung (x : M) :
    E.frobLin (E.verschiebung x) = P.d ^ h • x := E.frob_comp_verschiebung x
@[simp] theorem verschiebung_frobLin (y : FrobPullback P M) :
    E.verschiebung (E.frobLin y) = P.d ^ h • y := E.verschiebung_comp_frob y
/-- If `φ^* M` is `P.d`-torsion-free, then `E.frobLin` is injective. -/
theorem injective_frobLin (hreg : IsSMulRegular (FrobPullback P M) P.d) : Injective E.frobLin :=
  fun _ _ hy ↦ (hreg.pow h) (show P.d ^ h • _ = P.d ^ h • _ by
    rw [← E.verschiebung_frobLin, ← E.verschiebung_frobLin, hy])
/-- Rank-one effective crystal on `A` attached to `c * v = P.d ^ h`. -/
@[expose] def rankOne (P : OrientedBoundedPrism p A) (h : ℕ) (c v : A) (hcv : c * v = P.d ^ h) :
    EffectivePrismaticFCrystal P h A where
  frob := ⟨⟨fun x ↦ c * P.deltaStruct.frobeniusLift x, fun _ _ ↦ by rw [map_add, mul_add]⟩,
    fun r x ↦ by change c * P.deltaStruct.frobeniusLift (r * x) =
      P.deltaStruct.frobeniusLift r * (c * P.deltaStruct.frobeniusLift x); rw [map_mul]; ring⟩
  verschiebung := v • (frobPullbackSelfEquiv P).symm.toLinearMap
  frob_comp_verschiebung x := by
    change frobLinearize P _ (v • (frobPullbackSelfEquiv P).symm x) = P.d ^ h • x
    rw [map_smul, frobPullbackSelfEquiv_symm_apply, frobLinearize_tmul]
    change v * (x * (c * P.deltaStruct.frobeniusLift 1)) = P.d ^ h * x
    rw [map_one, mul_one]; linear_combination x * hcv
  verschiebung_comp_frob y := frobPullback_inductionOn y (fun a b ↦ by
      change v • (frobPullbackSelfEquiv P).symm (frobLinearize P _ (a ⊗ₜ ⟨b⟩)) = _
      rw [frobLinearize_tmul, frobPullbackSelfEquiv_symm_apply, smul_tmul', smul_eq_mul]
      change (v * (a * (c * P.deltaStruct.frobeniusLift b))) ⊗ₜ (⟨1⟩ : PrismaticSourceMod P A) = _
      rw [show v * (a * (c * P.deltaStruct.frobeniusLift b)) =
          (P.d ^ h * a) * P.deltaStruct.frobeniusLift b by
            linear_combination a * P.deltaStruct.frobeniusLift b * hcv,
        ← frobPullback_tmul_smul, smul_eq_mul, mul_one, smul_tmul', smul_eq_mul])
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, smul_add, h₁, h₂])
section RankOneSimp
variable (P : OrientedBoundedPrism p A) (h : ℕ)
@[simp] theorem rankOne_frob_apply (c v : A) (hcv : c * v = P.d ^ h) (x : A) :
    (rankOne P h c v hcv).frob x = c * P.deltaStruct.frobeniusLift x := rfl
@[simp] theorem rankOne_verschiebung_apply (c v : A) (hcv : c * v = P.d ^ h) (x : A) :
    (rankOne P h c v hcv).verschiebung x = v • (frobPullbackSelfEquiv P).symm x := rfl
/-- Rank-one Tate twist `A{w}` of height `h` (`w ≤ h`): `φ_M(x) = d^w φ(x)`. -/
@[expose] def tateTwist (w : ℕ) (hw : w ≤ h) : EffectivePrismaticFCrystal P h A :=
  rankOne P h (P.d ^ w) (P.d ^ (h - w)) (by rw [← pow_add, Nat.add_sub_cancel' hw])
@[simp] theorem tateTwist_frob_apply (w : ℕ) (hw : w ≤ h) (x : A) :
    (tateTwist P h w hw).frob x = P.d ^ w * P.deltaStruct.frobeniusLift x := rfl
@[simp] theorem tateTwist_verschiebung_apply (w : ℕ) (hw : w ≤ h) (x : A) :
    (tateTwist P h w hw).verschiebung x = P.d ^ (h - w) • (frobPullbackSelfEquiv P).symm x := rfl
end RankOneSimp
/-- Inverting `P.d` turns `E.frobLin` into an `A[1/d]`-linear isomorphism. -/
def locFrobEquiv : (Localization.Away P.d ⊗[A] FrobPullback P M) ≃ₗ[Localization.Away P.d]
    (Localization.Away P.d ⊗[A] M) :=
  let S := Localization.Away P.d; let invD : S := IsLocalization.Away.invSelf P.d
  have hmul : algebraMap A S P.d ^ h * invD ^ h = 1 := by
    rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  LinearEquiv.ofLinearMap (E.frobLin.baseChange S) (invD ^ h • (E.verschiebung.baseChange S))
    (LinearMap.ext fun z ↦ inductionOn z (fun s _ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
        LinearMap.id_apply, E.frobLin_verschiebung, tmul_smul, smul_tmul', Algebra.smul_def,
        map_pow]; congr 1; linear_combination s * hmul) (by simp +contextual))
    (LinearMap.ext fun z ↦ inductionOn z (fun s _ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
        LinearMap.id_apply, E.verschiebung_frobLin, tmul_smul, smul_tmul', Algebra.smul_def,
        map_pow]; congr 1; linear_combination s * hmul) (by simp +contextual))
theorem locFrobEquiv_toLinearMap : E.locFrobEquiv.toLinearMap =
    E.frobLin.baseChange (Localization.Away P.d) := by unfold locFrobEquiv; rfl
@[simp] theorem locFrobEquiv_tmul (s : Localization.Away P.d) (y : FrobPullback P M) :
    E.locFrobEquiv (s ⊗ₜ[A] y) = s ⊗ₜ[A] E.frobLin y := by unfold locFrobEquiv; rfl
@[simp] theorem locFrobEquiv_symm_tmul (s : Localization.Away P.d) (x : M) : E.locFrobEquiv.symm
    (s ⊗ₜ[A] x) = (IsLocalization.Away.invSelf P.d ^ h * s) ⊗ₜ[A] E.verschiebung x := by
  unfold locFrobEquiv; simp [LinearMap.baseChange_tmul, smul_tmul']
/-- Explicit bijectivity of `E.frobLin.baseChange (Localization.Away P.d)`. -/
theorem bijective_locFrob : Bijective (E.frobLin.baseChange (Localization.Away P.d)) :=
  E.locFrobEquiv.bijective
end EffectivePrismaticFCrystal
section HeightOneEquiv
variable (P : OrientedBoundedPrism p A) (M : Type v) [AddCommGroup M] [Module A M]
/-- Exact equivalence between height-`1` effective crystals and `PrismaticDieudonneModule`s. -/
@[expose] def EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne :
    EffectivePrismaticFCrystal P 1 M ≃ PrismaticDieudonneModule P M :=
  { toFun E := ⟨E.frob, E.verschiebung, fun x ↦ by simpa using E.frob_comp_verschiebung x,
      fun y ↦ by simpa using E.verschiebung_comp_frob y⟩,
    invFun D := ⟨D.frob, D.verschiebung, fun x ↦ by simpa using D.frob_comp_verschiebung x,
      fun y ↦ by simpa using D.verschiebung_comp_frob y⟩,
    left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
variable {P M}
@[simp] theorem EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne_frob (E) :
    (heightOneEquivPrismaticDieudonne P M E).frob = E.frob := rfl
@[simp] theorem EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne_verschiebung (E) :
    (heightOneEquivPrismaticDieudonne P M E).verschiebung = E.verschiebung := rfl
@[simp] theorem EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne_symm_frob (D) :
    ((heightOneEquivPrismaticDieudonne P M).symm D).frob = D.frob := rfl
@[simp] theorem EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne_symm_verschiebung (D) :
    ((heightOneEquivPrismaticDieudonne P M).symm D).verschiebung = D.verschiebung := rfl
end HeightOneEquiv
end PrismaticFCrystals
section BreuilKisinBridge
/-- Frobenius lift of `padicPowerSeriesDeltaStruct p` equals `breuilKisinFrobenius`. -/
theorem padicPowerSeries_frobeniusLift_eq_breuilKisin (p : ℕ) [hp : Fact p.Prime] :
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    (padicPowerSeriesDeltaStruct p).frobeniusLift =
      PadicHodge.breuilKisinFrobenius (RingHom.id ℤ_[p]) p := by
  intro _; exact RingHom.ext fun f ↦ PowerSeries.ext fun n ↦ by
    rw [coeff_padicPowerSeries_frobeniusLift]
    change _ = (PowerSeries.expand p hp.out.ne_zero (PowerSeries.map (RingHom.id ℤ_[p]) f)).coeff n
    rw [PowerSeries.map_id, PowerSeries.coeff_expand]; rfl
variable (p : ℕ) [hp : Fact p.Prime] (E : Polynomial ℤ_[p])
  (P : OrientedBoundedPrism p (PowerSeries ℤ_[p]))
  (hδ : P.deltaStruct = padicPowerSeriesDeltaStruct p) (hd : P.d = (E : PowerSeries ℤ_[p]))
  {h : ℕ} {M : Type v} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
/-- Any height-`≤ h` crystal over `(ℤ_[p]⟦X⟧, (E))` yields a `BreuilKisinModule` of height `≤ h`. -/
def EffectivePrismaticFCrystal.toBreuilKisinModule (F : EffectivePrismaticFCrystal P h M) :
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    PadicHodge.BreuilKisinModule ℤ_[p] (RingHom.id ℤ_[p]) p E h M :=
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hφ := hδ ▸ padicPowerSeries_frobeniusLift_eq_breuilKisin p
  let fBK : M →ₛₗ[PadicHodge.breuilKisinFrobenius (RingHom.id ℤ_[p]) p] M :=
    ⟨⟨F.frob, map_add F.frob⟩, fun r m ↦ by rw [← hφ]; exact map_smulₛₗ F.frob r m⟩
  ⟨fBK, fun m ↦ by
    rw [show (E.toPowerSeries ^ h) • m = F.frobLin (F.verschiebung m) by
      rw [F.frobLin_verschiebung, hd]]
    exact frobPullback_inductionOn (F.verschiebung m) (fun a x ↦ by
      rw [F.frobLin_tmul]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨x, rfl⟩))
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)⟩
/-- Pointwise Frobenius agreement of `toBreuilKisinModule`. -/
@[simp] theorem EffectivePrismaticFCrystal.toBreuilKisinModule_frobenius_apply
    (F : EffectivePrismaticFCrystal P h M) (x : M) :
    (F.toBreuilKisinModule p E P hδ hd).frobenius x = F.frob x := by
  unfold EffectivePrismaticFCrystal.toBreuilKisinModule; rfl
end BreuilKisinBridge
section GeneralCrystals
open Submodule (mkQ_apply mkQ_surjective map_top mem_bot)
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
/-- Prismatic `F`-crystal with Hodge--Tate weights in `[a, b]` (`a ≤ b`). -/
structure PrismaticFCrystal (P : OrientedBoundedPrism p A) (a b : ℤ)
    (M : Type v) [AddCommGroup M] [Module A M] where
  /-- Weight ordering `a ≤ b`. -/ le_weights : a ≤ b
  /-- Underlying effective crystal. -/ effective : EffectivePrismaticFCrystal P (b - a).toNat M
namespace PrismaticFCrystal
/-- The `n`-th `d`-power submodule `d^n • M ⊆ M`. -/
@[expose] def powDSubmodule (P : OrientedBoundedPrism p A) (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module A M] : Submodule A M :=
  (LinearMap.range (P.d ^ n • (LinearMap.id : M →ₗ[A] M))).copy {x | ∃ y, P.d ^ n • y = x}
    (by ext x; simp)
variable {P : OrientedBoundedPrism p A} {a b : ℤ} {M : Type v} [AddCommGroup M] [Module A M]
  (F : PrismaticFCrystal P a b M)
/-- Decreasing `ℤ`-indexed prismatic Nygaard--Hodge filtration on `φ^* M`. -/
@[expose] def nygaardHodgeFil (i : ℤ) : Submodule A (FrobPullback P M) :=
  if i ≤ a then ⊤ else Submodule.comap F.effective.frobLin (powDSubmodule P (i - a).toNat M)
@[simp] theorem nygaardHodgeFil_of_le_left {i : ℤ} (hi : i ≤ a) :
    F.nygaardHodgeFil i = ⊤ := by simp [nygaardHodgeFil, hi]
theorem nygaardHodgeFil_of_gt_left {i : ℤ} (hi : a < i) : F.nygaardHodgeFil i =
    Submodule.comap F.effective.frobLin (powDSubmodule P (i - a).toNat M) := by
  simp [nygaardHodgeFil, show ¬ i ≤ a by omega]
theorem mem_nygaardHodgeFil (i : ℤ) (y : FrobPullback P M) :
    y ∈ F.nygaardHodgeFil i ↔ i ≤ a ∨ ∃ x : M, P.d ^ (i - a).toNat • x = F.effective.frobLin y := by
  by_cases hi : i ≤ a; · simp [nygaardHodgeFil, hi]
  simp only [nygaardHodgeFil, hi, ↓reduceIte, false_or]; exact Iff.rfl
/-- Decreasing `ℤ`-indexed mod-`d` Nygaard--Hodge filtration on `φ^* M / d φ^* M`. -/
@[expose] def nygaardModDFil (i : ℤ) : Submodule A (ModD P (FrobPullback P M)) :=
  (F.nygaardHodgeFil i).map (modDSubmodule P (FrobPullback P M)).mkQ
theorem nygaardModDFil_eq_map (i : ℤ) : F.nygaardModDFil i =
    (F.nygaardHodgeFil i).map (modDSubmodule P (FrobPullback P M)).mkQ := rfl
theorem mem_nygaardModDFil_of_gt_left {i : ℤ} (hi : a < i) {q : ModD P (FrobPullback P M)} :
    q ∈ F.nygaardModDFil i ↔ ∃ (y : FrobPullback P M) (x : M),
      P.d ^ (i - a).toNat • x = F.effective.frobLin y ∧ Submodule.Quotient.mk y = q := by
  simp only [nygaardModDFil, Submodule.mem_map, mem_nygaardHodgeFil, show ¬ i ≤ a by omega,
    false_or, mkQ_apply]
  exact ⟨fun ⟨y, ⟨x, hx⟩, hq⟩ ↦ ⟨y, x, hx, hq⟩, fun ⟨y, x, hx, hq⟩ ↦ ⟨y, ⟨x, hx⟩, hq⟩⟩
/-- For `i ≤ a`, `F.nygaardModDFil i = ⊤`. -/
theorem nygaardModDFil_of_le_left {i : ℤ} (hi : i ≤ a) : F.nygaardModDFil i = ⊤ := by
  rw [nygaardModDFil, F.nygaardHodgeFil_of_le_left hi, Submodule.map_top,
    LinearMap.range_eq_top.mpr (mkQ_surjective _)]
/-- `F.nygaardHodgeFil` is decreasing (`Antitone`). -/
theorem nygaardHodgeFil_antitone : Antitone F.nygaardHodgeFil := fun i j hij ↦ by
  unfold nygaardHodgeFil; by_cases hi : i ≤ a; · simp [hi]
  have hj : ¬ j ≤ a := by omega
  simp only [hi, hj, ↓reduceIte]; rintro y ⟨x, hx⟩
  exact ⟨P.d ^ ((j - a).toNat - (i - a).toNat) • x, by
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (Int.toNat_le_toNat (by omega)), hx]⟩
/-- Upper weight bound: when `φ^* M` is `P.d`-torsion-free, `F.nygaardModDFil i = ⊥` for `i > b`. -/
theorem nygaardModDFil_of_gt_right (hregPB : IsSMulRegular (FrobPullback P M) P.d)
    {i : ℤ} (hi : b < i) : F.nygaardModDFil i = ⊥ := by
  have hle_a : ¬ i ≤ a := by have := F.le_weights; omega
  apply bot_unique; rintro _ ⟨y, hy, rfl⟩
  rcases ((F.mem_nygaardHodgeFil i y).mp hy).resolve_left hle_a with ⟨x, hx⟩
  let k : ℕ := (i - a).toNat - (b - a).toNat
  have hy_eq : y = F.effective.verschiebung (P.d ^ k • x) := F.effective.injective_frobLin hregPB <|
    by rw [F.effective.frobLin_verschiebung, smul_smul, ← pow_add,
      Nat.add_sub_cancel' (by have := F.le_weights; omega), hx]
  rw [mem_bot, mkQ_apply, Submodule.Quotient.mk_eq_zero, hy_eq, map_smul]
  exact ⟨P.d ^ (k - 1) • F.effective.verschiebung x, by
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (by have := F.le_weights; omega : 1 ≤ k)]⟩
/-- `F.nygaardModDFil` is exhaustive, separated, and decreasing when `φ^* M` is `d`-torsion-free. -/
theorem isExhaustiveSeparatedDecreasing_nygaardModDFil
    (hregPB : IsSMulRegular (FrobPullback P M) P.d) :
    Submodule.IsExhaustiveSeparatedDecreasing F.nygaardModDFil :=
  ⟨fun _ _ hij ↦ Submodule.map_mono (F.nygaardHodgeFil_antitone hij),
   top_unique <| (F.nygaardModDFil_of_le_left le_rfl).symm.trans_le (le_iSup F.nygaardModDFil a),
   bot_unique <| (iInf_le F.nygaardModDFil (b + 1)).trans_eq
     (F.nygaardModDFil_of_gt_right hregPB (by omega))⟩
/-- Cross-module identification: on `[0, 1]` crystals, `nygaardModDFil = nygaardModDZFil`. -/
theorem nygaardModDFil_eq_heightOne (F : PrismaticFCrystal P 0 1 M)
    (hregPB : IsSMulRegular (FrobPullback P M) P.d) (i : ℤ) : F.nygaardModDFil i =
      (EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne P M F.effective).nygaardModDZFil
        i := by
  let D := EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne P M F.effective
  by_cases hi0 : i ≤ 0; · rw [D.nygaardModDZFil_of_le_zero hi0, F.nygaardModDFil_of_le_left hi0]
  by_cases hi1 : i = 1
  · subst hi1; have hfil : F.nygaardHodgeFil 1 = D.nygaardOneSubmodule := by
      ext y; rw [D.mem_nygaardOneSubmodule, nygaardHodgeFil,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      change (∃ x : M, P.d ^ 1 • x = D.frobLin y) ↔ ∃ x : M, P.d • x = D.frobLin y; simp
    rw [D.nygaardModDZFil_one, nygaardModDFil, hfil,
      D.nygaardOneSubmodule_eq_range_verschiebung hregPB]
    ext q; refine ⟨fun ⟨_, ⟨x, hx⟩, hq⟩ ↦ ⟨Submodule.Quotient.mk x, by
      change (modDSubmodule P (FrobPullback P M)).mkQ (D.verschiebung x) = q; rw [hx, hq]⟩,
      fun ⟨q₀, hq⟩ ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀; exact ⟨_, ⟨x, rfl⟩, hq⟩⟩
  · rw [D.nygaardModDZFil_of_one_lt (by omega), F.nygaardModDFil_of_gt_right hregPB (by omega)]
/-- Rank-one prismatic `F`-crystal `A{w}` of exact weight `w ∈ [a, b]`. -/
@[expose] def twistRankOne (P : OrientedBoundedPrism p A) (a b w : ℤ) (haw : a ≤ w) (hwb : w ≤ b) :
    PrismaticFCrystal P a b A :=
  ⟨haw.trans hwb, EffectivePrismaticFCrystal.tateTwist P (b - a).toNat (w - a).toNat (by omega)⟩
@[simp] theorem twistRankOne_effective (P : OrientedBoundedPrism p A) (a b w : ℤ) (haw : a ≤ w)
    (hwb : w ≤ b) : (twistRankOne P a b w haw hwb).effective =
      EffectivePrismaticFCrystal.tateTwist P (b - a).toNat (w - a).toNat (by omega) := rfl
/-- Exact Nygaard--Hodge weight matching on `twistRankOne P a b w` (via `P.d ∈ A⁰`). -/
theorem nygaardModDFil_twistRankOne (P : OrientedBoundedPrism p A) (a b w : ℤ)
    (haw : a ≤ w) (hwb : w ≤ b) :
    (∀ i : ℤ, i ≤ w → (twistRankOne P a b w haw hwb).nygaardModDFil i = ⊤) ∧
    (∀ i : ℤ, w < i → (twistRankOne P a b w haw hwb).nygaardModDFil i = ⊥) := by
  let F := twistRankOne P a b w haw hwb
  have hregA : IsSMulRegular A P.d := fun _ _ hxy ↦ sub_eq_zero.mp <|
    (mul_left_mem_nonZeroDivisors_eq_zero_iff P.d_mem_nonZeroDivisors).mp <| by
      rw [mul_sub, sub_eq_zero]; exact hxy
  have hlin (y : FrobPullback P A) :
      F.effective.frobLin y = P.d ^ (w - a).toNat * frobPullbackSelfEquiv P y :=
    frobPullback_inductionOn y (fun c r ↦ by
      rw [EffectivePrismaticFCrystal.frobLin_tmul, frobPullbackSelfEquiv_tmul]
      change c * (P.d ^ (w - a).toNat * P.deltaStruct.frobeniusLift r) = _; ring)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, mul_add, h₁, h₂])
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hia : i ≤ a; · exact F.nygaardModDFil_of_le_left hia
    rw [nygaardModDFil, show F.nygaardHodgeFil i = ⊤ from top_unique fun y _ ↦
      (F.mem_nygaardHodgeFil i y).mpr <| Or.inr ⟨P.d ^ ((w - a).toNat - (i - a).toNat) *
        frobPullbackSelfEquiv P y, by
          change P.d ^ (i - a).toNat * _ = F.effective.frobLin y
          rw [hlin, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]⟩, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (mkQ_surjective _)
  · apply bot_unique; rintro _ ⟨y, hy, rfl⟩
    rcases ((F.mem_nygaardHodgeFil i y).mp hy).resolve_left (by omega) with ⟨x, hx⟩
    rw [hlin] at hx; let k : ℕ := (i - a).toNat - (w - a).toNat
    have hdiv : frobPullbackSelfEquiv P y = P.d ^ k * x := (hregA.pow (w - a).toNat) <| by
      change P.d ^ (w - a).toNat * _ = P.d ^ (w - a).toNat * (P.d ^ k * x)
      rw [← hx, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]; rfl
    rw [mem_bot, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨(frobPullbackSelfEquiv P).symm (P.d ^ (k - 1) * x), (frobPullbackSelfEquiv P).injective
      (by rw [map_smul, LinearEquiv.apply_symm_apply, hdiv, smul_eq_mul, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ k)])⟩
end PrismaticFCrystal
/-- **Kisin Lattice Height Sandwich Bound**. -/
theorem kisin_lattice_height_bound {P : OrientedBoundedPrism p A} {M : Type v}
    [AddCommGroup M] [Module A M] (φ : M →ₛₗ[P.deltaStruct.frobeniusLift] M)
    {L₁ L₂ : Submodule A M} (hle : L₁ ≤ L₂) {h k : ℕ} (hsandwich : ∀ x ∈ L₂, P.d ^ k • x ∈ L₁)
    (hheight : ∀ y ∈ L₁, P.d ^ h • y ∈ Submodule.span A (φ '' (L₁ : Set M))) :
    ∀ x ∈ L₂, P.d ^ (h + k) • x ∈ Submodule.span A (φ '' (L₂ : Set M)) := fun x hx ↦
  (pow_add P.d h k ▸ mul_smul (P.d ^ h) (P.d ^ k) x ▸
    Submodule.span_mono (Set.image_mono hle) (hheight (P.d ^ k • x) (hsandwich x hx)))
end GeneralCrystals
/-! ### 2. Etale Period Rings, Genuinely Etale `(φ, G)`-Modules, and Prism-Period Comparison -/
/-- Source ring wrapper for scalar extension `S ⊗_{R, f} M`, avoiding `Algebra R S` diamonds. -/
structure ExtRing {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S) where
  /-- Underlying element of `R`. -/ val : R
/-- Module wrapper equipping an `R`-module `M` with an `ExtRing f`-module structure. -/
structure ExtMod {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S) (M : Type*) where
  /-- Underlying element of `M`. -/ val : M
section RHM
variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {T : Type*}
private def RHM (_ : R →+* S) (T : Type*) := T
private abbrev rhmIn (x : T) : RHM f T := x
private abbrev rhmOut (x : RHM f T) : T := x
variable [AddCommGroup T]
private instance : AddCommGroup (RHM f T) := inferInstanceAs (AddCommGroup T)
private instance [Module S T] : Module R (RHM f T) := Module.compHom T f
private lemma rhm_add (x y : RHM f T) : rhmOut (x + y) = rhmOut x + rhmOut y := rfl
private lemma rhm_smul [Module S T] (r : R) (x : RHM f T) : rhmOut (r • x) = f r • rhmOut x := rfl
end RHM
section ExtInstances
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
/-- Underlying equivalence `ExtRing f ≃ R`. -/
@[expose] def extRingEquiv : ExtRing f ≃ R := ⟨ExtRing.val, ExtRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instCommRingExtRing : CommRing (ExtRing f) := (extRingEquiv f).commRing
instance instAlgebraExtRing : Algebra (ExtRing f) S :=
  (f.comp (extRingEquiv f).ringEquiv.toRingHom).toAlgebra
instance instSMulCommClassExtRing {R₀ : Type*} [CommRing R₀] [Algebra R₀ S] :
    SMulCommClass (ExtRing f) R₀ S := ⟨fun _ _ _ ↦ by simp only [Algebra.smul_def]; ring⟩
/-- Underlying equivalence `ExtMod f M ≃ M`. -/
@[expose] def extModEquiv (M : Type*) : ExtMod f M ≃ M :=
  ⟨ExtMod.val, ExtMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroupExtMod (M : Type*) [AddCommGroup M] :
    AddCommGroup (ExtMod f M) := (extModEquiv f M).addCommGroup
instance instModuleExtMod (M : Type*) [AddCommGroup M] [Module R M] :
    Module (ExtRing f) (ExtMod f M) :=
  { smul r x := ⟨r.val • x.val⟩, one_smul x := congrArg ExtMod.mk (one_smul R x.val),
    mul_smul r s x := congrArg ExtMod.mk (mul_smul r.val s.val x.val),
    smul_zero r := congrArg ExtMod.mk (smul_zero r.val), smul_add r x y := congrArg ExtMod.mk
      (smul_add r.val x.val y.val), add_smul r s x := congrArg ExtMod.mk
      (add_smul r.val s.val x.val), zero_smul x := congrArg ExtMod.mk (zero_smul R x.val) }
/-- Scalar extension `S ⊗_{R, f} M` along any ring homomorphism `f : R →+* S`. -/
abbrev RingExt (M : Type*) [AddCommGroup M] [Module R M] := TensorProduct (ExtRing f) S (ExtMod f M)
@[elab_as_elim] theorem ringExt_inductionOn {f : R →+* S} {M : Type*} [AddCommGroup M] [Module R M]
    {motive : RingExt f M → Prop} (z : RingExt f M)
    (tmul : ∀ (s : S) (m : M), motive (s ⊗ₜ[ExtRing f] (⟨m⟩ : ExtMod f M)))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z (fun s ⟨m⟩ ↦ tmul s m) add
theorem ringExt_tmul_smul {M : Type*} [AddCommGroup M] [Module R M] (s : S) (r : R) (m : M) :
    s ⊗ₜ[ExtRing f] (⟨r • m⟩ : ExtMod f M) = (s * f r) ⊗ₜ[ExtRing f] (⟨m⟩ : ExtMod f M) := by
  change s ⊗ₜ[ExtRing f] ((⟨r⟩ : ExtRing f) • (⟨m⟩ : ExtMod f M)) = _
  rw [← smul_tmul, Algebra.smul_def, mul_comm]; rfl
private def ringExtExtend {M T : Type*} [AddCommGroup M] [Module R M] [AddCommGroup T] [Module S T]
    (g : M →ₛₗ[f] T) : RingExt f M →ₗ[S] T :=
  let _ : Module (ExtRing f) T := Module.compHom T (algebraMap (ExtRing f) S)
  let _ : IsScalarTower (ExtRing f) S T := ⟨fun r s x ↦ mul_smul (f r.val) s x⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun s := ⟨⟨fun x ↦ s • g x.val, fun x y ↦ by
          change s • g (x.val + y.val) = s • g x.val + s • g y.val; rw [map_add, smul_add]⟩,
        fun r x ↦ by change s • g (r.val • x.val) = f r.val • (s • g x.val)
                     rw [map_smulₛₗ, smul_comm]⟩
      map_add' s₁ s₂ := LinearMap.ext fun x ↦ add_smul s₁ s₂ (g x.val)
      map_smul' s₁ s₂ := LinearMap.ext fun x ↦ mul_smul s₁ s₂ (g x.val) }
private lemma ringExtExtend_tmul {M T : Type*} [AddCommGroup M] [Module R M] [AddCommGroup T]
    [Module S T] (g : M →ₛₗ[f] T) (s : S) (m : M) :
    ringExtExtend f g (s ⊗ₜ[ExtRing f] (⟨m⟩ : ExtMod f M)) = s • g m := by unfold ringExtExtend; rfl
/-- Canonical `S`-linear isomorphism `S ⊗_{R, f} R ≃ₗ[S] S`. -/
def ringExtSelfEquiv : RingExt f R ≃ₗ[S] S := LinearEquiv.ofLinearMap
  (ringExtExtend f (⟨⟨f, map_add f⟩, map_mul f⟩ : R →ₛₗ[f] S))
  ⟨⟨fun c ↦ c ⊗ₜ[ExtRing f] (⟨1⟩ : ExtMod f R), fun _ _ ↦ add_tmul _ _ _⟩,
    fun r c ↦ by change (r * c) ⊗ₜ[ExtRing f] _ = r • _; rw [smul_tmul']; rfl⟩
  (LinearMap.ext fun c ↦ by change ringExtExtend f _ (c ⊗ₜ ⟨1⟩) = c; rw [ringExtExtend_tmul]; simp)
  (LinearMap.ext fun z ↦ ringExt_inductionOn z (fun c r ↦ by
      change ringExtExtend f _ (c ⊗ₜ ⟨r⟩) ⊗ₜ[ExtRing f] (⟨1⟩ : ExtMod f R) = _
      rw [ringExtExtend_tmul]; change (c * f r) ⊗ₜ[ExtRing f] (⟨1⟩ : ExtMod f R) = _
      rw [← ringExt_tmul_smul]; simp [smul_eq_mul])
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]))
@[simp] theorem ringExtSelfEquiv_tmul (s : S) (r : R) : ringExtSelfEquiv f
    (s ⊗ₜ[ExtRing f] (⟨r⟩ : ExtMod f R)) = s * f r := by
  unfold ringExtSelfEquiv; change ringExtExtend f _ _ = _; rw [ringExtExtend_tmul]; rfl
@[simp] theorem ringExtSelfEquiv_symm_apply (s : S) : (ringExtSelfEquiv f).symm s =
    s ⊗ₜ[ExtRing f] (⟨1⟩ : ExtMod f R) := by unfold ringExtSelfEquiv; rfl
end ExtInstances
section BhattScholzeEquivalence
/-- Etale period ring `(B, φ_B, G)` over `R₀` with commuting `G`/`φ_B` and `B^{φ = 1} = R₀`. -/
structure EtalePeriodRing (R₀ : Type u) [CommRing R₀] (G : Type v) [Group G]
    (B : Type w) [CommRing B] [Algebra R₀ B] [MulSemiringAction G B] [SMulCommClass G R₀ B] where
  /-- Period ring Frobenius. -/ frob : B →+* B
  /-- Fixes `R₀`. -/ frob_algebraMap : ∀ r : R₀, frob (algebraMap R₀ B r) = algebraMap R₀ B r
  /-- Commutes with `G`. -/ frob_smul : ∀ (g : G) (b : B), frob (g • b) = g • frob b
  /-- Injectivity of `R₀ → B`. -/ injective_algebraMap : Function.Injective (algebraMap R₀ B)
  /-- `B^{φ = 1} = R₀`. -/ frob_fixed_iff : ∀ b : B, frob b = b ↔ b ∈ Set.range (algebraMap R₀ B)
variable {R₀ : Type u} [CommRing R₀] {G : Type v} [Group G]
  {B : Type w} [CommRing B] [Algebra R₀ B] [MulSemiringAction G B] [SMulCommClass G R₀ B]
/-- Period-ring Frobenius pullback `φ_B^* N = B ⊗_{B, φ_B} N`. -/
abbrev PeriodFrobPullback (E : EtalePeriodRing R₀ G B) (N : Type*) [AddCommGroup N] [Module B N] :=
  RingExt E.frob N
/-- Linearization `φ_B^* N →ₗ[B] N` of a `φ_B`-semilinear map `f : N →ₛₗ[E.frob] N`. -/
def periodFrobLinearize (E : EtalePeriodRing R₀ G B) {N : Type*} [AddCommGroup N] [Module B N]
    (f : N →ₛₗ[E.frob] N) : PeriodFrobPullback E N →ₗ[B] N := ringExtExtend E.frob f
@[simp] theorem periodFrobLinearize_tmul (E : EtalePeriodRing R₀ G B) {N : Type*} [AddCommGroup N]
    [Module B N] (f : N →ₛₗ[E.frob] N) (b : B) (x : N) : periodFrobLinearize E f
      (b ⊗ₜ[ExtRing E.frob] (⟨x⟩ : ExtMod E.frob N)) = b • f x := ringExtExtend_tmul E.frob f b x
/-- General `(φ, G)`-module over `E` (without imposing etaleness). -/
structure PhiGModule (E : EtalePeriodRing R₀ G B) (N : Type*) [AddCommGroup N] [Module B N] where
  /-- `φ_B`-semilinear Frobenius. -/ frob : N →ₛₗ[E.frob] N
  /-- Semilinear group action. -/ action : G → (N ≃+ N)
  /-- Identity acts trivially. -/ action_one : ∀ x : N, action 1 x = x
  /-- `G`-mul. -/ action_mul : ∀ (g h : G) (x : N), action (g * h) x = action g (action h x)
  /-- Semilinearity over `B`. -/
  action_smul : ∀ (g : G) (b : B) (x : N), action g (b • x) = (g • b) • action g x
  /-- `φ`-comm. -/ action_frob : ∀ (g : G) (x : N), action g (frob x) = frob (action g x)
/-- Linearized Frobenius `φ_B^* N →ₗ[B] N` of a `PhiGModule`. -/
@[expose] def PhiGModule.frobLin {E : EtalePeriodRing R₀ G B} {N : Type*} [AddCommGroup N]
    [Module B N] (M : PhiGModule E N) : PeriodFrobPullback E N →ₗ[B] N :=
  periodFrobLinearize E M.frob
/-- **Genuinely etale `(φ, G)`-module** over `E`: `φ_B^* N →ₗ[B] N` admits a two-sided inverse. -/
structure EtalePhiGModule (E : EtalePeriodRing R₀ G B) (N : Type*) [AddCommGroup N] [Module B N]
    extends PhiGModule E N where
  /-- Inverse `N →ₗ[B] φ_B^* N`. -/ frobInv : N →ₗ[B] PeriodFrobPullback E N
  /-- Right inverse law. -/ frobLin_frobInv : ∀ x : N, periodFrobLinearize E frob (frobInv x) = x
  /-- Left inverse law. -/
  frobInv_frobLin : ∀ y : PeriodFrobPullback E N, frobInv (periodFrobLinearize E frob y) = y
namespace EtalePhiGModule
variable {E : EtalePeriodRing R₀ G B} {N : Type*} [AddCommGroup N] [Module B N]
  (M : EtalePhiGModule E N)
/-- Linearized Frobenius isomorphism `φ_B^* N ≃ₗ[B] N`. -/
def frobLinEquiv : PeriodFrobPullback E N ≃ₗ[B] N := LinearEquiv.ofLinearMap M.toPhiGModule.frobLin
  M.frobInv (LinearMap.ext M.frobLin_frobInv) (LinearMap.ext M.frobInv_frobLin)
@[simp] theorem frobLinEquiv_apply (y : PeriodFrobPullback E N) :
    M.frobLinEquiv y = M.toPhiGModule.frobLin y := by unfold frobLinEquiv; rfl
@[simp] theorem frobLinEquiv_symm_apply (x : N) :
    M.frobLinEquiv.symm x = M.frobInv x := by unfold frobLinEquiv; rfl
/-- Genuine etaleness: `M.frobLin` is bijective. -/
theorem bijective_frobLin : Bijective M.toPhiGModule.frobLin := M.frobLinEquiv.bijective
/-- Zero Frobenius cannot be etale on any nontrivial module. -/
theorem not_frob_zero [Nontrivial N] : M.frob ≠ 0 := fun h0 ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  have hlin0 (y : PeriodFrobPullback E N) : M.toPhiGModule.frobLin y = 0 :=
    ringExt_inductionOn y (fun _ _ ↦ by rw [PhiGModule.frobLin, periodFrobLinearize_tmul, h0]; simp)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
  exact hx ((M.frobLin_frobInv x).symm.trans (hlin0 (M.frobInv x)))
end EtalePhiGModule
section RankOnePhiG
variable (E : EtalePeriodRing R₀ G B)
/-- Rank-one `(φ, G)`-module on `B` with Frobenius `x ↦ c * φ_B(x)` (`G`-fixed `c`). -/
@[expose] def rankOnePhiGModule (c : B) (hc : ∀ g : G, g • c = c) : PhiGModule E B where
  frob := ⟨⟨fun x ↦ c * E.frob x, fun _ _ ↦ by rw [map_add, mul_add]⟩, fun r x ↦ by
    change c * E.frob (r * x) = E.frob r * (c * E.frob x); rw [map_mul]; ring⟩
  action g := ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩, smul_add g⟩
  action_one := one_smul G; action_mul := mul_smul; action_smul := smul_mul'
  action_frob g x := by
    change g • (c * E.frob x) = c * E.frob (g • x); rw [smul_mul', hc g, E.frob_smul]
@[simp] theorem rankOnePhiGModule_frob_apply (c : B) (hc : ∀ g : G, g • c = c) (x : B) :
    (rankOnePhiGModule E c hc).frob x = c * E.frob x := rfl
@[simp] theorem rankOnePhiGModule_action_apply (c : B) (hc : ∀ g : G, g • c = c) (g : G) (x : B) :
    (rankOnePhiGModule E c hc).action g x = g • x := rfl
/-- Rank-one genuinely etale `(φ, G)`-module on `B` with `φ_N(x) = u * φ_B(x)` (`u ∈ Bˣ`). -/
@[expose] def rankOneEtalePhiGModule (u : Bˣ) (hu : ∀ g : G, g • (u : B) = u) :
    EtalePhiGModule E B :=
  let ui : B := ((u⁻¹ : Bˣ) : B)
  have hu1 : ui * (u : B) = 1 := by change ((u⁻¹ : Bˣ) : B) * u = 1; rw [← Units.val_mul]; simp
  { toPhiGModule := rankOnePhiGModule E u hu
    frobInv := ⟨⟨fun x ↦ (ui * x) ⊗ₜ[ExtRing E.frob] (⟨1⟩ : ExtMod E.frob B),
        fun _ _ ↦ by rw [mul_add, add_tmul]⟩, fun r x ↦ by
        change (ui * (r * x)) ⊗ₜ[ExtRing E.frob] _ = r • _
        rw [smul_tmul', smul_eq_mul, mul_left_comm]⟩
    frobLin_frobInv x := by
      change periodFrobLinearize E _ ((ui * x) ⊗ₜ[ExtRing E.frob] ⟨1⟩) = x
      rw [periodFrobLinearize_tmul]; change (ui * x) * ((u : B) * E.frob 1) = x
      rw [map_one, mul_one]; linear_combination x * hu1
    frobInv_frobLin y := ringExt_inductionOn y (fun c x ↦ by
        rw [periodFrobLinearize_tmul]
        change (ui * (c * ((u : B) * E.frob x))) ⊗ₜ[ExtRing E.frob] (⟨1⟩ : ExtMod E.frob B) = _
        rw [show ui * (c * ((u : B) * E.frob x)) = c * E.frob x by
          linear_combination c * E.frob x * hu1, ← ringExt_tmul_smul, smul_eq_mul, mul_one])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]) }
@[simp] theorem rankOneEtalePhiGModule_frob_apply (u : Bˣ) (hu : ∀ g : G, g • (u : B) = u) (x : B) :
    (rankOneEtalePhiGModule E u hu).frob x = (u : B) * E.frob x := rfl
@[simp] theorem rankOneEtalePhiGModule_action_apply (u : Bˣ) (hu : ∀ g : G, g • (u : B) = u)
    (g : G) (x : B) : (rankOneEtalePhiGModule E u hu).action g x = g • x := rfl
end RankOnePhiG
/-- Morphism of `(φ, G)`-modules: `B`-linear map commuting with `φ` and `G`. -/
structure EtalePhiGHom {E : EtalePeriodRing R₀ G B} {N₁ N₂ : Type*} [AddCommGroup N₁] [Module B N₁]
    [AddCommGroup N₂] [Module B N₂] (M₁ : PhiGModule E N₁) (M₂ : PhiGModule E N₂) where
  /-- Underlying `B`-linear map. -/ toLinearMap : N₁ →ₗ[B] N₂
  /-- `φ`-comm. -/ map_frob : ∀ x : N₁, toLinearMap (M₁.frob x) = M₂.frob (toLinearMap x)
  /-- Commutation with `G`. -/
  map_action : ∀ (g : G) (x : N₁), toLinearMap (M₁.action g x) = M₂.action g (toLinearMap x)
namespace EtalePhiGHom
variable {E : EtalePeriodRing R₀ G B} {N₁ N₂ : Type*} [AddCommGroup N₁] [Module B N₁]
  [AddCommGroup N₂] [Module B N₂] {M₁ : PhiGModule E N₁} {M₂ : PhiGModule E N₂}
instance instFunLike : FunLike (EtalePhiGHom M₁ M₂) N₁ N₂ :=
  ⟨fun f ↦ f.toLinearMap, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by congr; exact DFunLike.coe_injective h⟩
@[ext] theorem ext {f g : EtalePhiGHom M₁ M₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem coe_toLinearMap (f : EtalePhiGHom M₁ M₂) : ⇑f.toLinearMap = f := rfl
end EtalePhiGHom
section RealizationSingle
variable (E : EtalePeriodRing R₀ G B) {N : Type*} [AddCommGroup N] [Module B N]
  [Module R₀ N] [IsScalarTower R₀ B N]
/-- **Etale Realization Functor `T(M) = M^{φ = 1}`**: `R₀`-submodule of `φ`-fixed elements. -/
@[expose] def etaleRealization (M : PhiGModule E N) : Submodule R₀ N where
  carrier := { x : N | M.frob x = x }; zero_mem' := map_zero M.frob
  add_mem' {x y} hx hy := by change M.frob (x + y) = x + y; rw [map_add, hx, hy]
  smul_mem' r {x} hx := by
    change M.frob (r • x) = r • x; rw [← algebraMap_smul B r x, map_smulₛₗ, E.frob_algebraMap, hx]
@[simp] theorem mem_etaleRealization (M : PhiGModule E N) (x : N) :
    x ∈ etaleRealization E M ↔ M.frob x = x := Iff.rfl
/-- Induced `R₀`-linear `G`-representation on `etaleRealization E M = M^{φ = 1}`. -/
@[expose] def etaleRealizationRep (M : PhiGModule E N) :
    Representation R₀ G (etaleRealization E M) where
  toFun g := ⟨⟨fun x ↦ ⟨M.action g x.1, by change M.frob _ = _; rw [← M.action_frob, x.2]⟩,
    fun x y ↦ Subtype.ext (map_add (M.action g) x.1 y.1)⟩, fun r x ↦ Subtype.ext <| by
      change M.action g (r • x.1) = r • M.action g x.1
      rw [← algebraMap_smul B r x.1, M.action_smul, ← algebraMap_smul B r (M.action g x.1),
        Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]⟩
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (M.action_one x.1)
  map_mul' g h := LinearMap.ext fun x ↦ Subtype.ext (M.action_mul g h x.1)
@[simp] theorem etaleRealizationRep_apply_val (M : PhiGModule E N) (g : G)
    (x : etaleRealization E M) : (etaleRealizationRep E M g x).1 = M.action g x.1 := rfl
end RealizationSingle
section RealizationMaps
variable (E : EtalePeriodRing R₀ G B) {N₁ N₂ : Type*} [AddCommGroup N₁] [Module B N₁]
  [Module R₀ N₁] [IsScalarTower R₀ B N₁] [AddCommGroup N₂] [Module B N₂] [Module R₀ N₂]
  [IsScalarTower R₀ B N₂] {M₁ : PhiGModule E N₁} {M₂ : PhiGModule E N₂}
/-- Functorial action of an `EtalePhiGHom` on `etaleRealization`. -/
@[expose] def etaleRealizationMap (f : EtalePhiGHom M₁ M₂) :
    etaleRealization E M₁ →ₗ[R₀] etaleRealization E M₂ where
  toFun x := ⟨f.toLinearMap x.1, by change M₂.frob _ = _; rw [← f.map_frob, x.2]⟩
  map_add' x y := Subtype.ext (map_add f.toLinearMap x.1 y.1)
  map_smul' r x := Subtype.ext <| by
    change f.toLinearMap (r • x.1) = r • f.toLinearMap x.1
    rw [← algebraMap_smul B r x.1, map_smul, algebraMap_smul]
@[simp] theorem etaleRealizationMap_apply_val (f : EtalePhiGHom M₁ M₂)
    (x : etaleRealization E M₁) : (etaleRealizationMap E f x).1 = f x.1 := rfl
/-- `etaleRealizationMap` intertwines `etaleRealizationRep`. -/
theorem etaleRealizationMap_intertwining (f : EtalePhiGHom M₁ M₂) (g : G)
    (x : etaleRealization E M₁) : etaleRealizationMap E f (etaleRealizationRep E M₁ g x) =
      etaleRealizationRep E M₂ g (etaleRealizationMap E f x) := Subtype.ext (f.map_action g x.1)
end RealizationMaps
section BaseChangeSingle
variable (E : EtalePeriodRing R₀ G B) {L : Type*} [AddCommGroup L] [Module R₀ L]
private def lbcFrob : (B ⊗[R₀] L) →ₛₗ[E.frob] (B ⊗[R₀] L) :=
  let fm : (B ⊗[R₀] L) →ₗ[R₀] (B ⊗[R₀] L) := TensorProduct.map ⟨⟨E.frob, map_add E.frob⟩,
    fun _ _ ↦ by simp only [RingHom.id_apply, Algebra.smul_def, map_mul, E.frob_algebraMap]⟩ .id
  ⟨⟨fm, map_add fm⟩, fun c z ↦ inductionOn z (fun b x ↦ by
      change E.frob (c * b) ⊗ₜ[R₀] x = (E.frob c * E.frob b) ⊗ₜ[R₀] x; rw [map_mul])
    (fun _ _ h₁ h₂ ↦ by change fm (c • (_ + _)) = E.frob c • fm (_ + _)
                        rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂)⟩
private def lbcInv : (B ⊗[R₀] L) →ₗ[B] PeriodFrobPullback E (B ⊗[R₀] L) :=
  let e (x : L) : ExtMod E.frob (B ⊗[R₀] L) := ⟨(1 : B) ⊗ₜ[R₀] x⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun b := ⟨⟨fun x ↦ b ⊗ₜ[ExtRing E.frob] e x, fun x y ↦ by
        change b ⊗ₜ[ExtRing E.frob] (⟨(1 : B) ⊗ₜ[R₀] (x + y)⟩ : ExtMod _ _) = _
        rw [tmul_add]; exact tmul_add _ _ _⟩, fun r x ↦ by
        change b ⊗ₜ[ExtRing E.frob] (⟨(1 : B) ⊗ₜ[R₀] (r • x)⟩ : ExtMod _ _) = _
        rw [tmul_smul, ← algebraMap_smul B r ((1 : B) ⊗ₜ[R₀] x), ringExt_tmul_smul,
          E.frob_algebraMap, mul_comm, ← Algebra.smul_def, smul_tmul']; rfl⟩
      map_add' b₁ b₂ := LinearMap.ext fun _ ↦ add_tmul b₁ b₂ _
      map_smul' c b := LinearMap.ext fun x ↦ by
        change (c * b) ⊗ₜ[ExtRing E.frob] e x = c • (b ⊗ₜ[ExtRing E.frob] e x)
        rw [smul_tmul', smul_eq_mul] }
/-- **Base-Change Functor `B ⊗_{R₀} L`**: genuinely etale `(φ, G)`-module on `B ⊗_{R₀} L`. -/
def latticeBaseChange (ρ : Representation R₀ G L) : EtalePhiGModule E (B ⊗[R₀] L) where
  frob := lbcFrob E; frobInv := lbcInv E
  action g := (TensorProduct.congr
    { toFun := (g • ·), invFun := (g⁻¹ • ·), left_inv := inv_smul_smul g,
      right_inv := smul_inv_smul g, map_add' := smul_add g
      map_smul' := fun _ _ ↦ by simp [smul_comm] }
    { toFun := ρ g, invFun := ρ g⁻¹, map_add' := map_add (ρ g), map_smul' := map_smul (ρ g),
      left_inv := fun _ ↦ by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun _ ↦ by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl }
    : (B ⊗[R₀] L) ≃ₗ[R₀] (B ⊗[R₀] L)).toAddEquiv
  action_one z := inductionOn z (fun b x ↦ by
      change ((1 : G) • b) ⊗ₜ[R₀] ρ 1 x = b ⊗ₜ[R₀] x; rw [one_smul, map_one]; rfl)
    (by simp +contextual)
  action_mul g h z := inductionOn z (fun b x ↦ by
      change ((g * h) • b) ⊗ₜ[R₀] ρ (g * h) x = (g • (h • b)) ⊗ₜ[R₀] ρ g (ρ h x)
      rw [mul_smul, map_mul, mul_apply_eq_comp]) (by simp +contextual)
  action_smul g c z := inductionOn z (fun b x ↦ by
      change (g • (c * b)) ⊗ₜ[R₀] ρ g x = ((g • c) * (g • b)) ⊗ₜ[R₀] ρ g x; rw [smul_mul'])
    (fun _ _ h₁ h₂ ↦ by rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
  action_frob g z := inductionOn z (fun b x ↦ by
      change (g • E.frob b) ⊗ₜ[R₀] ρ g x = E.frob (g • b) ⊗ₜ[R₀] ρ g x; rw [E.frob_smul])
    (by simp +contextual)
  frobLin_frobInv z := inductionOn z (fun b x ↦ by
      change periodFrobLinearize E (lbcFrob E) (b ⊗ₜ[ExtRing E.frob] ⟨(1 : B) ⊗ₜ[R₀] x⟩) = _
      rw [periodFrobLinearize_tmul]; change b • (E.frob 1 ⊗ₜ[R₀] x) = b ⊗ₜ[R₀] x
      rw [map_one, smul_tmul', smul_eq_mul, mul_one]) (by simp +contextual)
  frobInv_frobLin y := ringExt_inductionOn y (fun c z ↦ by
      rw [periodFrobLinearize_tmul]; exact inductionOn z (fun b x ↦ by
          change (c * E.frob b) ⊗ₜ[ExtRing E.frob] (⟨(1 : B) ⊗ₜ[R₀] x⟩ : ExtMod _ _) =
            c ⊗ₜ[ExtRing E.frob] (⟨b ⊗ₜ[R₀] x⟩ : ExtMod _ _)
          rw [← ringExt_tmul_smul, smul_tmul', smul_eq_mul, mul_one])
        (fun _ _ h₁ h₂ ↦ by rw [map_add, smul_add, map_add, h₁, h₂]; exact (tmul_add _ _ _).symm))
    (by simp +contextual)
@[simp] theorem latticeBaseChange_frob_tmul (ρ : Representation R₀ G L) (b : B) (x : L) :
    (latticeBaseChange E ρ).frob (b ⊗ₜ[R₀] x) = E.frob b ⊗ₜ[R₀] x := by
  unfold latticeBaseChange lbcFrob; rfl
@[simp] theorem latticeBaseChange_action_tmul (ρ : Representation R₀ G L) (g : G) (b : B) (x : L) :
    (latticeBaseChange E ρ).action g (b ⊗ₜ[R₀] x) = (g • b) ⊗ₜ[R₀] (ρ g x) := by
  unfold latticeBaseChange; rfl
/-- Canonical unit map `L →ₗ[R₀] T(B ⊗_{R₀} L)` sending `x ↦ 1 ⊗ₜ x`. -/
@[expose] def unitHom (ρ : Representation R₀ G L) :
    L →ₗ[R₀] etaleRealization E (latticeBaseChange E ρ).toPhiGModule where
  toFun x := ⟨(1 : B) ⊗ₜ[R₀] x, by
    change (latticeBaseChange E ρ).frob _ = _; rw [latticeBaseChange_frob_tmul, map_one]⟩
  map_add' x y := Subtype.ext (tmul_add (1 : B) x y)
  map_smul' r x := Subtype.ext (by change (1 : B) ⊗ₜ[R₀] (r • x) = r • _; rw [tmul_smul])
@[simp] theorem unitHom_apply_val (ρ : Representation R₀ G L) (x : L) :
    (unitHom E ρ x).1 = (1 : B) ⊗ₜ[R₀] x := rfl
/-- `G`-equivariance of `unitHom`. -/
theorem unitHom_intertwining (ρ : Representation R₀ G L) (g : G) (x : L) : unitHom E ρ (ρ g x) =
    etaleRealizationRep E (latticeBaseChange E ρ).toPhiGModule g (unitHom E ρ x) :=
  Subtype.ext <| by change (1 : B) ⊗ₜ[R₀] ρ g x = (g • (1 : B)) ⊗ₜ[R₀] ρ g x; rw [smul_one]
end BaseChangeSingle
section CounitAndBases
variable (E : EtalePeriodRing R₀ G B) {N : Type*} [AddCommGroup N] [Module B N]
  [Module R₀ N] [IsScalarTower R₀ B N]
/-- Canonical `(φ, G)`-equivariant counit `B ⊗_{R₀} T(M) → M` sending `b ⊗ x ↦ b • x`. -/
@[expose] def counitMap (M : PhiGModule E N) :
    EtalePhiGHom (latticeBaseChange E (etaleRealizationRep E M)).toPhiGModule M where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    { toFun b := ⟨⟨fun x ↦ b • x.1, fun x y ↦ smul_add b x.1 y.1⟩, fun r x ↦ by
        change b • (r • x.1) = r • (b • x.1)
        rw [← algebraMap_smul B r x.1, ← algebraMap_smul B r (b • x.1), smul_smul, smul_smul,
          mul_comm]⟩
      map_add' b₁ b₂ := LinearMap.ext fun x ↦ add_smul b₁ b₂ x.1
      map_smul' b₁ b₂ := LinearMap.ext fun x ↦ mul_smul b₁ b₂ x.1 }
  map_frob z := inductionOn z (fun b x ↦ by
      change E.frob b • x.1 = M.frob (b • x.1); rw [map_smulₛₗ, x.2]) (by simp +contextual)
  map_action g z := inductionOn z (fun b x ↦ by
      change (g • b) • M.action g x.1 = M.action g (b • x.1); rw [M.action_smul])
    (by simp +contextual)
@[simp] theorem counitMap_tmul (M : PhiGModule E N) (b : B) (x : etaleRealization E M) :
    counitMap E M (b ⊗ₜ[R₀] x) = b • x.1 := rfl
/-- Explicit `R₀`-basis of `etaleRealization E M` induced by a `φ`-invariant `B`-basis `v`. -/
def etaleRealizationBasisOfEtaleBasis (M : PhiGModule E N) {n : ℕ} (v : Basis (Fin n) B N)
    (hv : ∀ i : Fin n, M.frob (v i) = v i) : Basis (Fin n) R₀ (etaleRealization E M) :=
  have hcoord (f : Fin n → B) (i : Fin n) : v.coord i (∑ j, f j • v j) = f i := by
    rw [map_sum]; simp [v.coord_apply, Finsupp.single_apply]
  have hfix (x : etaleRealization E M) (i : Fin n) : E.frob (v.repr x.1 i) = v.repr x.1 i := by
    have h1 : M.frob x.1 = ∑ j, E.frob (v.repr x.1 j) • v j := by
      conv_lhs => rw [← v.sum_repr x.1]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smulₛₗ, hv j]
    have h3 := congrArg (v.coord i) (h1.symm.trans (x.2.trans (v.sum_repr x.1).symm))
    rwa [hcoord, hcoord] at h3
  let c (x : etaleRealization E M) (i : Fin n) : R₀ := ((E.frob_fixed_iff _).mp (hfix x i)).choose
  have hc (x : etaleRealization E M) (i : Fin n) : algebraMap R₀ B (c x i) = v.repr x.1 i :=
    ((E.frob_fixed_iff _).mp (hfix x i)).choose_spec
  Basis.ofEquivFun
    { toFun := c
      invFun f := ⟨∑ i, f i • v i, by
        change M.frob (∑ i, f i • v i) = _; rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← algebraMap_smul B (f i) (v i), map_smulₛₗ, E.frob_algebraMap, hv i]⟩
      left_inv x := Subtype.ext <| by
        change ∑ i, c x i • v i = x.1; conv_rhs => rw [← v.sum_repr x.1]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← algebraMap_smul B _ (v i), hc x i]
      right_inv f := funext fun i ↦ E.injective_algebraMap <| by
        rw [hc]; change v.coord i (∑ j, f j • v j) = algebraMap R₀ B (f i)
        rw [show (∑ j, f j • v j) = ∑ j, algebraMap R₀ B (f j) • v j from
          Finset.sum_congr rfl fun _ _ ↦ (algebraMap_smul B _ _).symm, hcoord]
      map_add' x y := funext fun i ↦ E.injective_algebraMap <| by
        rw [Pi.add_apply, map_add, hc, hc, hc]; exact map_add (v.coord i) x.1 y.1
      map_smul' r x := funext fun i ↦ E.injective_algebraMap <| by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, hc, hc]
        have hsm := map_smul (v.coord i) (algebraMap R₀ B r) x.1; rwa [algebraMap_smul] at hsm }
@[simp] theorem etaleRealizationBasisOfEtaleBasis_apply_val (M : PhiGModule E N) {n : ℕ}
    (v : Basis (Fin n) B N) (hv : ∀ i, M.frob (v i) = v i) (i : Fin n) :
    (etaleRealizationBasisOfEtaleBasis E M v hv i).1 = v i := by
  rw [etaleRealizationBasisOfEtaleBasis, Basis.coe_ofEquivFun]
  change ∑ j, (Pi.single i (1 : R₀) : Fin n → R₀) j • v j = v i; simp [Pi.single_apply]
/-- **Counit Isomorphism on Etale-Split Modules**: `B ⊗_{R₀} T(M) ≃ₗ[B] N` given `φ`-fixed `v`. -/
@[expose] def counitEquivOfEtaleBasis (M : PhiGModule E N) {n : ℕ} (v : Basis (Fin n) B N)
    (hv : ∀ i : Fin n, M.frob (v i) = v i) : (B ⊗[R₀] etaleRealization E M) ≃ₗ[B] N :=
  let bR := etaleRealizationBasisOfEtaleBasis E M v hv; let e := (bR.baseChange B).equiv v (.refl _)
  LinearEquiv.ofBijective (counitMap E M).toLinearMap <|
    (show (counitMap E M).toLinearMap = e.toLinearMap from (bR.baseChange B).ext fun i ↦ by
      rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, Basis.baseChange_apply]
      change (1 : B) • (bR i).1 = v i
      rw [one_smul, etaleRealizationBasisOfEtaleBasis_apply_val]) ▸ e.bijective
@[simp] theorem counitEquivOfEtaleBasis_apply (M : PhiGModule E N) {n : ℕ} (v : Basis (Fin n) B N)
    (hv : ∀ i : Fin n, M.frob (v i) = v i) (z : B ⊗[R₀] etaleRealization E M) :
    counitEquivOfEtaleBasis E M v hv z = counitMap E M z := rfl
/-- General counit bijectivity for any etale-split `(φ, G)`-module. -/
theorem bijective_counitMap_of_etaleBasis (M : PhiGModule E N) {n : ℕ} (v : Basis (Fin n) B N)
    (hv : ∀ i : Fin n, M.frob (v i) = v i) : Bijective (counitMap E M).toLinearMap :=
  (counitEquivOfEtaleBasis E M v hv).bijective
/-- Converse: bijective `counitMap E M` and finite `R₀`-basis of `T(M)` yield a `φ`-fixed basis. -/
theorem exists_etaleBasis_of_bijective_counit (M : PhiGModule E N) {n : ℕ}
    (b : Basis (Fin n) R₀ (etaleRealization E M)) (hbij : Bijective (counitMap E M).toLinearMap) :
    ∃ v : Basis (Fin n) B N, ∀ i : Fin n, M.frob (v i) = v i :=
  ⟨(b.baseChange B).map (LinearEquiv.ofBijective (counitMap E M).toLinearMap hbij), fun i ↦ by
    rw [Basis.map_apply, Basis.baseChange_apply]
    change M.frob ((1 : B) • (b i).1) = (1 : B) • (b i).1; rw [one_smul, (b i).2]⟩
/-- Full etale-split equivalence: bijective counit with rank-`n` free `T(M)` iff `φ`-fixed basis. -/
theorem bijective_counitMap_iff_exists_etaleBasis (M : PhiGModule E N) (n : ℕ) :
    (Bijective (counitMap E M).toLinearMap ∧
      Nonempty (Basis (Fin n) R₀ (etaleRealization E M))) ↔
      ∃ v : Basis (Fin n) B N, ∀ i : Fin n, M.frob (v i) = v i :=
  ⟨fun ⟨hbij, ⟨b⟩⟩ ↦ exists_etaleBasis_of_bijective_counit E M b hbij,
   fun ⟨v, hv⟩ ↦ ⟨bijective_counitMap_of_etaleBasis E M v hv,
     ⟨etaleRealizationBasisOfEtaleBasis E M v hv⟩⟩⟩
/-- Bijective counit on any nontrivial module rules out trivial `M.frob = 0`. -/
theorem not_frob_zero_of_bijective_counit [Nontrivial N] (M : PhiGModule E N)
    (hbij : Bijective (counitMap E M).toLinearMap) : M.frob ≠ 0 := fun h0 ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : N); obtain ⟨z, hz⟩ := hbij.2 x
  have hzero (w : B ⊗[R₀] etaleRealization E M) : (counitMap E M).toLinearMap w = 0 :=
    inductionOn w (fun b y ↦ by
      have hy0 : y.1 = 0 := by simpa [h0] using y.2.symm
      rw [EtalePhiGHom.coe_toLinearMap, counitMap_tmul, hy0, smul_zero])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
  exact hx (hz.symm.trans (hzero z))
end CounitAndBases
section UnitEquiv
variable (E : EtalePeriodRing R₀ G B) {L : Type*} [AddCommGroup L] [Module R₀ L]
  (ρ : Representation R₀ G L) {n : ℕ} (b : Basis (Fin n) R₀ L)
/-- **Integral Unit Isomorphism**: `unitHom E ρ` is an `R₀[G]`-isomorphism on finite free `L`. -/
@[expose] def unitEquivOfFree : L ≃ₗ[R₀] etaleRealization E (latticeBaseChange E ρ).toPhiGModule :=
  let hv (i : Fin n) : (latticeBaseChange E ρ).frob ((b.baseChange B) i) = (b.baseChange B) i := by
    rw [Basis.baseChange_apply, latticeBaseChange_frob_tmul, map_one]
  let bT := etaleRealizationBasisOfEtaleBasis E _ (b.baseChange B) hv; let e := b.equiv bT (.refl _)
  LinearEquiv.ofBijective (unitHom E ρ) <| (show unitHom E ρ = e.toLinearMap from b.ext fun i ↦
    Subtype.ext <| by rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply,
      etaleRealizationBasisOfEtaleBasis_apply_val, Basis.baseChange_apply]; rfl) ▸ e.bijective
@[simp] theorem unitEquivOfFree_apply (x : L) : unitEquivOfFree E ρ b x = unitHom E ρ x := rfl
include b in
/-- Explicit bijectivity of `unitHom E ρ` on any finite free `R₀[G]`-lattice. -/
theorem bijective_unitHom : Bijective (unitHom E ρ) := (unitEquivOfFree E ρ b).bijective
end UnitEquiv
section LatticeMaps
variable (E : EtalePeriodRing R₀ G B) {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R₀ L₁]
  [AddCommGroup L₂] [Module R₀ L₂] {ρ₁ : Representation R₀ G L₁} {ρ₂ : Representation R₀ G L₂}
/-- Functorial action of an `R₀[G]`-intertwining map on `latticeBaseChange`. -/
@[expose] def latticeBaseChangeMap (f : L₁ →ₗ[R₀] L₂)
    (hf : ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x)) :
    EtalePhiGHom (latticeBaseChange E ρ₁).toPhiGModule (latticeBaseChange E ρ₂).toPhiGModule where
  toLinearMap := f.baseChange B
  map_frob z := inductionOn z (fun _ _ ↦ by simp [LinearMap.baseChange_tmul]) (by simp +contextual)
  map_action g z := inductionOn z (fun _ _ ↦ by simp [LinearMap.baseChange_tmul, hf])
    (by simp +contextual)
theorem latticeBaseChangeMap_toLinearMap (f : L₁ →ₗ[R₀] L₂)
    (hf : ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x)) :
    (latticeBaseChangeMap E f hf).toLinearMap = f.baseChange B := rfl
@[simp] theorem latticeBaseChangeMap_tmul (f : L₁ →ₗ[R₀] L₂)
    (hf : ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x)) (b : B) (x : L₁) :
    latticeBaseChangeMap E f hf (b ⊗ₜ[R₀] x) = b ⊗ₜ[R₀] f x := LinearMap.baseChange_tmul f b x
section HomEquiv
variable (ρ₁ : Representation R₀ G L₁) (ρ₂ : Representation R₀ G L₂) {n₂ : ℕ}
  (b₂ : Basis (Fin n₂) R₀ L₂)
/-- **Full Faithfulness of Base Change**: `latticeBaseChangeMap` is bijective when `L₂` is free. -/
def homEquivOfFree : { f : L₁ →ₗ[R₀] L₂ // ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x) } ≃
      EtalePhiGHom (latticeBaseChange E ρ₁).toPhiGModule (latticeBaseChange E ρ₂).toPhiGModule :=
  let e₂ := unitEquivOfFree E ρ₂ b₂
  { toFun f := latticeBaseChangeMap E f.1 f.2
    invFun F := ⟨e₂.symm.toLinearMap.comp ((etaleRealizationMap E F).comp (unitHom E ρ₁)),
      fun g x ↦ e₂.injective <| by
        change e₂ (e₂.symm _) = e₂ (ρ₂ g (e₂.symm _))
        rw [e₂.apply_symm_apply, show e₂ (ρ₂ g _) = unitHom E ρ₂ (ρ₂ g _) from rfl,
          unitHom_intertwining, show unitHom E ρ₂ (e₂.symm _) = e₂ (e₂.symm _) from rfl,
          e₂.apply_symm_apply]
        change etaleRealizationMap E F (unitHom E ρ₁ (ρ₁ g x)) = _
        rw [unitHom_intertwining, etaleRealizationMap_intertwining]; rfl⟩
    left_inv f := Subtype.ext <| LinearMap.ext fun x ↦ e₂.injective <| by
      change e₂ (e₂.symm _) = _; rw [e₂.apply_symm_apply]
      exact Subtype.ext (LinearMap.baseChange_tmul f.1 1 x)
    right_inv F := EtalePhiGHom.ext fun z ↦ inductionOn z (fun c x ↦ by
        have h1 : (1 : B) ⊗ₜ[R₀] (e₂.symm (etaleRealizationMap E F (unitHom E ρ₁ x))) =
            F.toLinearMap ((1 : B) ⊗ₜ[R₀] x) := congrArg Subtype.val (e₂.apply_symm_apply _)
        change (LinearMap.baseChange B _) (c ⊗ₜ[R₀] x) = F.toLinearMap (c ⊗ₜ[R₀] x)
        rw [show (c ⊗ₜ[R₀] x : B ⊗[R₀] L₁) = c • ((1 : B) ⊗ₜ[R₀] x) from by
          rw [smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, LinearMap.baseChange_tmul]
        exact congrArg (c • ·) h1) (fun _ _ h₁ h₂ ↦ by
          change (latticeBaseChangeMap E _ _).toLinearMap (_ + _) = F.toLinearMap (_ + _)
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂) }
@[simp] theorem homEquivOfFree_apply
    (f : { f : L₁ →ₗ[R₀] L₂ // ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x) }) :
    homEquivOfFree E ρ₁ ρ₂ b₂ f = latticeBaseChangeMap E f.1 f.2 := by unfold homEquivOfFree; rfl
include b₂ in
/-- Explicit bijectivity of `latticeBaseChangeMap` on `R₀[G]`-equivariant maps. -/
theorem bijective_latticeBaseChangeMap : Bijective
    (fun f : { f : L₁ →ₗ[R₀] L₂ // ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x) } ↦
      latticeBaseChangeMap E f.1 f.2) := (homEquivOfFree E ρ₁ ρ₂ b₂).bijective
end HomEquiv
end LatticeMaps
/-! #### Prism-to-Period-Ring Comparison Bridge (`A[1/d] →+* B`) -/
section PrismPeriodBridge
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
/-- Frobenius-equivariant prism-to-period-ring comparison `ι : A →+* B` inverting `P.d`. -/
structure PrismPeriodComparison (P : OrientedBoundedPrism p A) (E : EtalePeriodRing R₀ G B) where
  /-- Underlying ring homomorphism `ι : A →+* B`. -/ toRingHom : A →+* B
  /-- `φ`-equiv. -/ map_frob : ∀ a, toRingHom (P.deltaStruct.frobeniusLift a) = E.frob (toRingHom a)
  /-- `G`-inv. -/ smul_toRingHom : ∀ (g : G) (a : A), g • toRingHom a = toRingHom a
  /-- Unit witness for `ι(P.d)`. -/ dUnit : Bˣ
  /-- `(dUnit : B) = ι(P.d)`. -/ dUnit_eq : (dUnit : B) = toRingHom P.d
namespace PrismPeriodComparison
variable {P : OrientedBoundedPrism p A} {E : EtalePeriodRing R₀ G B}
/-- Canonical factorization `A[1/d] →+* B` of `ι` through `Localization.Away P.d`. -/
def localizedHom (ι : PrismPeriodComparison P E) : Localization.Away P.d →+* B :=
  IsLocalization.Away.lift P.d (show IsUnit (ι.toRingHom P.d) from ι.dUnit_eq ▸ ι.dUnit.isUnit)
theorem localizedHom_comp_algebraMap (ι : PrismPeriodComparison P E) :
    ι.localizedHom.comp (algebraMap A (Localization.Away P.d)) = ι.toRingHom :=
  IsLocalization.Away.lift_comp P.d _
/-- Base-changed period module `B ⊗_{A, ι} M_P` along `ι : PrismPeriodComparison P E`. -/
abbrev PeriodBaseChange (ι : PrismPeriodComparison P E) (M_P : Type*) [AddCommGroup M_P]
    [Module A M_P] := RingExt ι.toRingHom M_P
section PBCDefs
variable (ι : PrismPeriodComparison P E) {h : ℕ} {M_P : Type*} [AddCommGroup M_P] [Module A M_P]
private def pbcFrob (F : EffectivePrismaticFCrystal P h M_P) :
    ι.PeriodBaseChange M_P →ₛₗ[E.frob] ι.PeriodBaseChange M_P :=
  let g : M_P →ₛₗ[ι.toRingHom] RHM E.frob (ι.PeriodBaseChange M_P) :=
    ⟨⟨fun m ↦ rhmIn ((1 : B) ⊗ₜ[ExtRing ι.toRingHom] (⟨F.frob m⟩ : ExtMod _ _)), fun _ _ ↦ by
        rw [map_add]; exact tmul_add (1 : B) (⟨F.frob _⟩ : ExtMod ι.toRingHom M_P) ⟨F.frob _⟩⟩,
      fun a m ↦ by
      change rhmIn ((1 : B) ⊗ₜ[ExtRing ι.toRingHom] (⟨F.frob (a • m)⟩ : ExtMod _ _)) =
        rhmIn (E.frob (ι.toRingHom a) • ((1 : B) ⊗ₜ[ExtRing ι.toRingHom] ⟨F.frob m⟩))
      rw [map_smulₛₗ, ringExt_tmul_smul, ι.map_frob, one_mul, smul_tmul', smul_eq_mul, mul_one]⟩
  let lift := ringExtExtend ι.toRingHom g
  ⟨⟨fun z ↦ rhmOut (lift z), fun _ _ ↦ by rw [map_add, rhm_add]⟩, fun c z ↦ by
    change rhmOut (lift (c • z)) = E.frob c • rhmOut (lift z); rw [map_smul, rhm_smul]⟩
private lemma pbcFrob_tmul (F : EffectivePrismaticFCrystal P h M_P) (b : B) (m : M_P) :
    pbcFrob ι F (b ⊗ₜ[ExtRing ι.toRingHom] (⟨m⟩ : ExtMod ι.toRingHom M_P)) =
      E.frob b ⊗ₜ[ExtRing ι.toRingHom] (⟨F.frob m⟩ : ExtMod ι.toRingHom M_P) := by
  dsimp only [pbcFrob, LinearMap.coe_mk, AddHom.coe_mk]; rw [ringExtExtend_tmul, rhm_smul]
  change E.frob b • ((1 : B) ⊗ₜ[ExtRing ι.toRingHom] (⟨F.frob m⟩ : ExtMod ι.toRingHom M_P)) = _
  rw [smul_tmul', smul_eq_mul, mul_one]
private def pbcAct (g : G) : ι.PeriodBaseChange M_P ≃+ ι.PeriodBaseChange M_P :=
  (TensorProduct.congr
    { toFun := (g • ·), invFun := (g⁻¹ • ·), left_inv := inv_smul_smul g,
      right_inv := smul_inv_smul g, map_add' := smul_add g
      map_smul' := fun a b ↦ by
        change g • (ι.toRingHom a.val * b) = ι.toRingHom a.val * (g • b)
        rw [smul_mul', ι.smul_toRingHom] }
    (LinearEquiv.refl (ExtRing ι.toRingHom) (ExtMod ι.toRingHom M_P))).toAddEquiv
private lemma pbcAct_tmul (g : G) (b : B) (x : ExtMod ι.toRingHom M_P) :
    pbcAct ι g (b ⊗ₜ[ExtRing ι.toRingHom] x) = (g • b) ⊗ₜ[ExtRing ι.toRingHom] x := by
  unfold pbcAct; change (TensorProduct.congr _ _) (b ⊗ₜ x) = _; rw [TensorProduct.congr_tmul]; rfl
private def pbcPullback : FrobPullback P M_P →ₗ[FrobeniusSource P]
    RHM (ι.toRingHom.comp (algebraMap (FrobeniusSource P) A))
      (PeriodFrobPullback E (ι.PeriodBaseChange M_P)) :=
  let e (m : M_P) : ExtMod E.frob (ι.PeriodBaseChange M_P) := ⟨(1 : B) ⊗ₜ[ExtRing ι.toRingHom] ⟨m⟩⟩
  TensorProduct.lift
    { toFun a := ⟨⟨fun x ↦ ι.toRingHom a ⊗ₜ[ExtRing E.frob] e x.val, fun x y ↦ by
        change ι.toRingHom a ⊗ₜ[ExtRing E.frob] (⟨(1 : B) ⊗ₜ[ExtRing ι.toRingHom]
          (⟨x.val⟩ + ⟨y.val⟩ : ExtMod ι.toRingHom M_P)⟩ : ExtMod E.frob _) = _
        rw [tmul_add]; exact tmul_add _ _ _⟩,
      fun r x ↦ by
        change ι.toRingHom a ⊗ₜ[ExtRing E.frob] (⟨(1 : B) ⊗ₜ[ExtRing ι.toRingHom]
          (⟨r.val • x.val⟩ : ExtMod _ _)⟩ : ExtMod _ _) =
          ι.toRingHom (P.deltaStruct.frobeniusLift r.val) • _
        rw [ringExt_tmul_smul, one_mul,
          show (ι.toRingHom r.val ⊗ₜ[ExtRing ι.toRingHom] (⟨x.val⟩ : ExtMod _ _) : _) =
            ι.toRingHom r.val • ((1 : B) ⊗ₜ[ExtRing ι.toRingHom] ⟨x.val⟩) from by
            rw [smul_tmul', smul_eq_mul, mul_one]]
        have htmp := ringExt_tmul_smul E.frob (ι.toRingHom a) (ι.toRingHom r.val)
          ((1 : B) ⊗ₜ[ExtRing ι.toRingHom] (⟨x.val⟩ : ExtMod ι.toRingHom M_P))
        change ι.toRingHom a ⊗ₜ[ExtRing E.frob] (⟨ι.toRingHom r.val • _⟩ : ExtMod E.frob _) = _
        rw [htmp, ← ι.map_frob, smul_tmul', smul_eq_mul, mul_comm]⟩
      map_add' a₁ a₂ := LinearMap.ext fun x ↦ by
        change ι.toRingHom (a₁ + a₂) ⊗ₜ[ExtRing E.frob] e x.val =
          ι.toRingHom a₁ ⊗ₜ[ExtRing E.frob] e x.val + ι.toRingHom a₂ ⊗ₜ[ExtRing E.frob] e x.val
        rw [map_add, add_tmul]
      map_smul' r a := LinearMap.ext fun x ↦ by
        change ι.toRingHom (P.deltaStruct.frobeniusLift r.val * a) ⊗ₜ[ExtRing E.frob] e x.val =
          ι.toRingHom (P.deltaStruct.frobeniusLift r.val) • (ι.toRingHom a ⊗ₜ[ExtRing E.frob] _)
        rw [map_mul, smul_tmul', smul_eq_mul] }
private lemma pbcPullback_tmul (a : A) (m : M_P) :
    rhmOut (pbcPullback ι (a ⊗ₜ[FrobeniusSource P] ⟨m⟩)) = ι.toRingHom a ⊗ₜ[ExtRing E.frob]
      (⟨(1 : B) ⊗ₜ[ExtRing ι.toRingHom] (⟨m⟩ : ExtMod _ _)⟩ : ExtMod E.frob _) := by
  unfold pbcPullback; rfl
private lemma pbcPullback_smul (a : A) (y : FrobPullback P M_P) :
    rhmOut (pbcPullback ι (a • y)) = ι.toRingHom a • rhmOut (pbcPullback ι y) :=
  frobPullback_inductionOn y (fun _ _ ↦ by
      rw [smul_tmul', smul_eq_mul, pbcPullback_tmul, pbcPullback_tmul, map_mul, smul_tmul',
        smul_eq_mul])
    (fun _ _ h₁ h₂ ↦ by rw [smul_add, map_add, map_add, rhm_add, rhm_add, smul_add, h₁, h₂])
private lemma pbcPullback_frob (F : EffectivePrismaticFCrystal P h M_P) (y : FrobPullback P M_P) :
    periodFrobLinearize E (pbcFrob ι F) (rhmOut (pbcPullback ι y)) =
      (1 : B) ⊗ₜ[ExtRing ι.toRingHom] (⟨F.frobLin y⟩ : ExtMod ι.toRingHom M_P) :=
  frobPullback_inductionOn y (fun _ _ ↦ by
      rw [pbcPullback_tmul, periodFrobLinearize_tmul, pbcFrob_tmul, F.frobLin_tmul, map_one,
        smul_tmul', smul_eq_mul, mul_one, ringExt_tmul_smul, one_mul])
    (fun _ _ h₁ h₂ ↦ by
      rw [map_add, rhm_add, map_add, h₁, h₂, map_add]; exact (tmul_add _ _ _).symm)
private def pbcFrobInv (F : EffectivePrismaticFCrystal P h M_P) :
    ι.PeriodBaseChange M_P →ₗ[B] PeriodFrobPullback E (ι.PeriodBaseChange M_P) :=
  ringExtExtend ι.toRingHom
    ⟨⟨fun m ↦ ((ι.dUnit⁻¹ : Bˣ) : B) ^ h • rhmOut (pbcPullback ι (F.verschiebung m)),
      fun _ _ ↦ by rw [map_add, map_add, rhm_add, smul_add]⟩, fun a m ↦ by
        change ((ι.dUnit⁻¹ : Bˣ) : B) ^ h • rhmOut (pbcPullback ι (F.verschiebung (a • m))) = _
        rw [map_smul, pbcPullback_smul, smul_comm]⟩
private lemma pbcFrobInv_tmul (F : EffectivePrismaticFCrystal P h M_P) (b : B) (m : M_P) :
    pbcFrobInv ι F (b ⊗ₜ[ExtRing ι.toRingHom] (⟨m⟩ : ExtMod ι.toRingHom M_P)) =
      (b * ((ι.dUnit⁻¹ : Bˣ) : B) ^ h) • rhmOut (pbcPullback ι (F.verschiebung m)) := by
  unfold pbcFrobInv; simp only [ringExtExtend_tmul, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
/-- **Coupled Prism-to-Period Base-Change Functor** along `ι : A[1/d] →+* B`. -/
def toEtalePhiGModule (F : EffectivePrismaticFCrystal P h M_P) :
    EtalePhiGModule E (PeriodBaseChange ι M_P) :=
  have hmulD : (((ι.dUnit⁻¹ : Bˣ) : B) ^ h) * ι.toRingHom P.d ^ h = 1 := by
    rw [← mul_pow, ← ι.dUnit_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  { frob := pbcFrob ι F, action := pbcAct ι, frobInv := pbcFrobInv ι F
    action_one z := inductionOn z (fun _ _ ↦ by rw [pbcAct_tmul, one_smul]) (by simp +contextual)
    action_mul _ _ z := inductionOn z (fun _ _ ↦ by simp [pbcAct_tmul, mul_smul])
      (by simp +contextual)
    action_smul _ _ z := inductionOn z (fun _ _ ↦ by
        rw [smul_tmul', smul_eq_mul, pbcAct_tmul, pbcAct_tmul, smul_mul', smul_tmul', smul_eq_mul])
      (fun _ _ h₁ h₂ ↦ by rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
    action_frob _ z := inductionOn z (fun _ ⟨_⟩ ↦ by
        rw [pbcFrob_tmul, pbcAct_tmul, pbcAct_tmul, pbcFrob_tmul, E.frob_smul])
      (by simp +contextual)
    frobLin_frobInv z := inductionOn z (fun _ ⟨_⟩ ↦ by
        rw [pbcFrobInv_tmul, map_smul, pbcPullback_frob, F.frobLin_verschiebung, ringExt_tmul_smul,
          one_mul, map_pow, smul_tmul', smul_eq_mul, mul_assoc, hmulD, mul_one])
      (by simp +contextual)
    frobInv_frobLin y := ringExt_inductionOn y (fun c z ↦ by
        rw [periodFrobLinearize_tmul]; exact inductionOn z (fun b ⟨m⟩ ↦ by
            rw [pbcFrob_tmul, smul_tmul', smul_eq_mul, pbcFrobInv_tmul]
            have hvf : F.verschiebung (F.frob m) = P.d ^ h • toFrobPullback P M_P m := by
              simpa only [EffectivePrismaticFCrystal.frobLin, frobLinearize_toFrobPullback] using
                F.verschiebung_frobLin (toFrobPullback P M_P m)
            rw [hvf, pbcPullback_smul, smul_smul, map_pow, mul_assoc, hmulD, mul_one,
              show rhmOut (pbcPullback ι (toFrobPullback P M_P m)) = (1 : B) ⊗ₜ[ExtRing E.frob]
                (⟨(1 : B) ⊗ₜ[ExtRing ι.toRingHom] ⟨m⟩⟩ : ExtMod E.frob _) from by
                change rhmOut (pbcPullback ι ((1 : A) ⊗ₜ ⟨m⟩)) = _; rw [pbcPullback_tmul, map_one],
              smul_tmul', smul_eq_mul, mul_one, ← ringExt_tmul_smul, smul_tmul', smul_eq_mul,
              mul_one])
          (fun _ _ h₁ h₂ ↦ by rw [map_add, smul_add, map_add, h₁, h₂]; exact (tmul_add _ _ _).symm))
      (by simp +contextual) }
/-- Evaluation of `(ι.toEtalePhiGModule F).frob` on `b ⊗ₜ ⟨m⟩`. -/
@[simp] theorem toEtalePhiGModule_frob_tmul (F : EffectivePrismaticFCrystal P h M_P) (b : B)
    (m : M_P) : (ι.toEtalePhiGModule F).frob (b ⊗ₜ[ExtRing ι.toRingHom]
      (⟨m⟩ : ExtMod ι.toRingHom M_P)) = E.frob b ⊗ₜ[ExtRing ι.toRingHom]
        (⟨F.frob m⟩ : ExtMod ι.toRingHom M_P) := pbcFrob_tmul ι F b m
@[simp] theorem toEtalePhiGModule_action_tmul (F : EffectivePrismaticFCrystal P h M_P) (g : G)
    (b : B) (m : M_P) : (ι.toEtalePhiGModule F).action g (b ⊗ₜ[ExtRing ι.toRingHom]
      (⟨m⟩ : ExtMod ι.toRingHom M_P)) = (g • b) ⊗ₜ[ExtRing ι.toRingHom]
        (⟨m⟩ : ExtMod ι.toRingHom M_P) := pbcAct_tmul ι g b ⟨m⟩
end PBCDefs
end PrismPeriodComparison
/-- **Coupled Bhatt--Scholze Algebraic Lattice and Prismatic `F`-Crystal Equivalence**. -/
theorem bhattScholze_crystalline_lattice_equiv {P : OrientedBoundedPrism p A}
    (E : EtalePeriodRing R₀ G B) (ι : PrismPeriodComparison P E)
    {a b : ℤ} {M_P : Type*} [AddCommGroup M_P] [Module A M_P]
    (F : PrismaticFCrystal P a b M_P) (hregPB : IsSMulRegular (FrobPullback P M_P) P.d)
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R₀ L₁] [AddCommGroup L₂] [Module R₀ L₂]
    (ρ₁ : Representation R₀ G L₁) (ρ₂ : Representation R₀ G L₂) {n₁ n₂ : ℕ}
    (b₁ : Basis (Fin n₁) R₀ L₁) (b₂ : Basis (Fin n₂) R₀ L₂)
    {n : ℕ} (v : Basis (Fin n) B (ι.PeriodBaseChange M_P))
    (hv : ∀ i : Fin n, (ι.toEtalePhiGModule F.effective).frob (v i) = v i) :
    let M_F := ι.toEtalePhiGModule F.effective
    ι.localizedHom.comp (algebraMap A (Localization.Away P.d)) = ι.toRingHom ∧
    Bijective (F.effective.frobLin.baseChange (Localization.Away P.d)) ∧
    Bijective M_F.toPhiGModule.frobLin ∧
    Submodule.IsExhaustiveSeparatedDecreasing F.nygaardModDFil ∧
    (∀ i : ℤ, i ≤ a → F.nygaardModDFil i = ⊤) ∧ (∀ i : ℤ, b < i → F.nygaardModDFil i = ⊥) ∧
    Bijective (unitHom E ρ₁) ∧ (∀ (g : G) (x : L₁), unitHom E ρ₁ (ρ₁ g x) =
      etaleRealizationRep E (latticeBaseChange E ρ₁).toPhiGModule g (unitHom E ρ₁ x)) ∧
    Bijective (fun f : { f : L₁ →ₗ[R₀] L₂ // ∀ (g : G) (x : L₁), f (ρ₁ g x) = ρ₂ g (f x) } ↦
      latticeBaseChangeMap E f.1 f.2) ∧ Bijective (counitMap E M_F.toPhiGModule).toLinearMap :=
  ⟨ι.localizedHom_comp_algebraMap, F.effective.bijective_locFrob,
   (ι.toEtalePhiGModule F.effective).bijective_frobLin,
   F.isExhaustiveSeparatedDecreasing_nygaardModDFil hregPB,
   fun _ hi ↦ F.nygaardModDFil_of_le_left hi, fun _ hi ↦ F.nygaardModDFil_of_gt_right hregPB hi,
   bijective_unitHom E ρ₁ b₁, unitHom_intertwining E ρ₁, bijective_latticeBaseChangeMap E ρ₁ ρ₂ b₂,
   (counitEquivOfEtaleBasis E (ι.toEtalePhiGModule F.effective).toPhiGModule v hv).bijective⟩
end PrismPeriodBridge
end BhattScholzeEquivalence
/-! ### 3. Non-Circular Katz--Fontaine--Lang Equivalence over Algebraically Closed Fields -/
section AlgClosedLangEquiv
open Polynomial
open Submodule (mkQ_apply mem_span_singleton subset_span smul_mem)
open Fintype (linearIndependent_iff)
open Finset (sum_congr)
section AlgClosedLang
variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [Algebra (ZMod p) k]
/-- Algebraically closed char-`p` field `k` forms an `EtalePeriodRing (ZMod p) G k`. -/
@[expose] def algClosedCharPPeriodRing (G : Type*) [Group G] [MulSemiringAction G k]
    [SMulCommClass G (ZMod p) k] : EtalePeriodRing (ZMod p) G k where
  frob := frobenius k p; injective_algebraMap := RingHom.injective (algebraMap (ZMod p) k)
  frob_algebraMap r := by change (algebraMap (ZMod p) k r) ^ p = _; rw [← map_pow, ZMod.pow_card]
  frob_smul g b := (map_pow (MulSemiringAction.toRingHom G k g) b p).symm
  frob_fixed_iff b := ⟨fun hb ↦ by
      classical
      let P : k[X] := X ^ p - X; let S : Finset k := Finset.univ.image (algebraMap (ZMod p) k)
      have hP_ne : P ≠ 0 := fun h0 ↦ one_ne_zero <| by
        simpa only [P, coeff_sub, coeff_X_pow, coeff_X_one, coeff_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hp.out.one_lt.ne, zero_sub, neg_eq_zero] using
          congrArg (fun q : k[X] ↦ q.coeff 1) h0
      have hSc : S.card = p := by
        rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
      have hSsub : S ⊆ P.roots.toFinset := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]; simp [P, ← map_pow, ZMod.pow_card]
      have hle : P.roots.toFinset.card ≤ p := (Multiset.toFinset_card_le _).trans <|
        (card_roots' P).trans <| (natDegree_sub_le _ _).trans <|
          max_le (by simp) (by simpa using hp.out.one_lt.le)
      rcases Finset.mem_image.mp (show b ∈ S by
        rw [Finset.eq_of_subset_of_card_le hSsub (by omega), Multiset.mem_toFinset, mem_roots hP_ne,
          IsRoot.def]; simp only [P, eval_sub, eval_pow, eval_X]
        exact sub_eq_zero.mpr (by simpa [frobenius_def] using hb)) with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ by change (algebraMap (ZMod p) k r) ^ p = _; rw [← map_pow, ZMod.pow_card]⟩
@[simp] theorem algClosedCharPPeriodRing_frob (G : Type*) [Group G] [MulSemiringAction G k]
    [SMulCommClass G (ZMod p) k] : (algClosedCharPPeriodRing p k G).frob = frobenius k p := rfl
end AlgClosedLang
variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
private theorem frobenius_bijective_algClosed : Bijective (frobenius k p) :=
  ⟨frobenius_inj k p, fun x ↦ IsAlgClosed.exists_pow_nat_eq x hp.out.pos⟩
private theorem exists_nonzero_frob_fixed {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (F : V →ₛₗ[frobenius k p] V) (hFinj : Injective F) :
    ∃ w : V, w ≠ 0 ∧ F w = w := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V); let it (j : ℕ) : V := F^[j] v₀
  have hstep (j : ℕ) : F (it j) = it (j + 1) := (Function.iterate_succ_apply' F j v₀).symm
  have hS : ∃ m : ℕ, 1 ≤ m ∧ ¬ LinearIndependent k (fun i : Fin m ↦ it i) := ⟨finrank k V + 1,
    by omega, fun h ↦ by have := h.fintype_card_le_finrank; simp at this⟩
  have hm₁ := Nat.find_spec hS; have hm₁_gt1 : 1 < Nat.find hS := by
    by_contra hle; rw [show Nat.find hS = 1 by omega] at hm₁
    exact hm₁.2 (linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i; exact (smul_eq_zero.mp (by simpa [it] using hg)).resolve_right hv₀)
  let m : ℕ := Nat.find hS - 2; have hv_li : LinearIndependent k (fun i : Fin (m + 1) ↦ it i) :=
    not_not.mp fun hnot ↦ Nat.find_min hS (by omega : m + 1 < Nat.find hS) ⟨by omega, hnot⟩
  obtain ⟨g, hgsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp
    ((by omega : (m + 1) + 1 = Nat.find hS) ▸ hm₁.2)
  rw [Fin.sum_univ_castSucc] at hgsum; have hlast : g (Fin.last (m + 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, add_zero] at hgsum
    have hall := linearIndependent_iff.mp hv_li (fun j ↦ g j.castSucc) hgsum
    revert hi₀; exact Fin.lastCases (fun h ↦ h h0) (fun j h ↦ h (hall j)) i₀
  let c (j : Fin (m + 1)) : k := -(g (Fin.last (m + 1)))⁻¹ * g j.castSucc
  have hc : ∑ j : Fin (m + 1), c j • it j = it (m + 1) := by
    simp only [Fin.val_last] at hgsum; rw [← inv_smul_smul₀ hlast (it (m + 1)),
      eq_neg_of_add_eq_zero_right hgsum, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by dsimp only [c]; rw [neg_mul, neg_smul, smul_smul]; rfl
  have hc0 : c 0 ≠ 0 := fun hc0 ↦ by
    choose d hd using fun i : Fin (m + 1) ↦ (frobenius_bijective_algClosed p k).2 (c i)
    have hF0 : F (it m - ∑ j : Fin m, d j.succ • it j) = 0 := by
      rw [map_sub, map_sum, hstep m, ← hc, sub_eq_zero, Fin.sum_univ_succ, hc0, zero_smul, zero_add]
      exact sum_congr rfl fun j _ ↦ by rw [map_smulₛₗ, hd, hstep j.1]; rfl
    have heq := sub_eq_zero.mp (hFinj (hF0.trans (map_zero F).symm))
    have h1 := linearIndependent_iff.mp hv_li (Fin.snoc (fun j : Fin m ↦ -d j.succ) 1) (by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last,
        Fin.val_castSucc, one_smul, heq, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [neg_smul, neg_add_cancel]) (Fin.last m)
    simp only [Fin.snoc_last] at h1; exact one_ne_zero h1
  let c' (j : ℕ) : k := if h : j < m + 1 then c ⟨j, h⟩ else 0
  let Q : ℕ → k[X] :=
    Nat.rec (C (c' 0) * X ^ (p - 1)) fun j q ↦ X ^ (p - 1) * (q ^ p + C (c' (j + 1)))
  have hQ0 (j : ℕ) : eval 0 (Q j) = 0 := by
    have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
    cases j <;> simp [Q, zero_pow hp1]
  have hQdeg (j : ℕ) : (Q j).natDegree = p ^ (j + 1) - 1 := by
    induction j with
    | zero => simp [Q, natDegree_C_mul_X_pow _ _ (by simpa [c'] using hc0 : c' 0 ≠ 0)]
    | succ j ih =>
      have h2 : 2 ≤ p ^ (j + 1) := hp.out.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)
      have hpos : 0 < p * (p ^ (j + 1) - 1) := Nat.mul_pos hp.out.pos (by omega)
      have hadd : (Q j ^ p + C (c' (j + 1))).natDegree = p * (p ^ (j + 1) - 1) := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_pow, ih] using hpos),
          natDegree_pow, ih]
      change (X ^ (p - 1) * (Q j ^ p + C (c' (j + 1)))).natDegree = _
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (fun hz ↦ hpos.ne (by rwa [hz, natDegree_zero] at
        hadd)), natDegree_X_pow, hadd]
      have : p * (p ^ (j + 1) - 1) = p ^ (j + 1 + 1) - p := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
      have : p ≤ p ^ (j + 1 + 1) := Nat.le_self_pow (by omega) p; have := hp.out.two_le; omega
  have hge : 2 ≤ p ^ (m + 1) := hp.out.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero m) p)
  have hRdeg : (Q m - 1).natDegree = p ^ (m + 1) - 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hQdeg, natDegree_one]; omega), hQdeg]
  obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root (Q m - 1) (fun h0 ↦ by
    rw [degree_eq_natDegree (fun hz ↦ by rw [hz, natDegree_zero] at hRdeg; omega), hRdeg] at h0
    exact (by omega : p ^ (m + 1) - 1 ≠ 0) (WithBot.coe_eq_zero.mp h0))
  have hx1 : eval x (Q m) = 1 := sub_eq_zero.mp (by simpa [IsRoot.def] using hxroot)
  have hx_ne : x ≠ 0 := fun hx0 ↦ zero_ne_one <| by rw [hx0, hQ0] at hx1; exact hx1
  let a (j : Fin (m + 1)) : k := x * eval x (Q j.1)
  have hxp : x * x ^ (p - 1) = x ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
  have ha0 : a 0 = c 0 * x ^ p := by
    have hc0' : c' 0 = c 0 := by simp only [c', Nat.zero_lt_succ, ↓reduceDIte]; rfl
    change x * eval x (C (c' 0) * X ^ (p - 1)) = _
    rw [eval_mul, eval_C, eval_pow, eval_X, hc0']; linear_combination c 0 * hxp
  have ha_step (j : Fin m) : a j.castSucc ^ p + c j.succ * x ^ p = a j.succ := by
    have hlt : j.1 + 1 < m + 1 := j.succ.2
    have hcs : c' (j.1 + 1) = c j.succ := by simp only [c', hlt, ↓reduceDIte]; rfl
    change (x * eval x (Q j.1)) ^ p + c j.succ * x ^ p =
      x * eval x (X ^ (p - 1) * (Q j.1 ^ p + C (c' (j.1 + 1))))
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, mul_pow, hcs]
    linear_combination -(eval x (Q j.1) ^ p + c j.succ) * hxp
  refine ⟨∑ j : Fin (m + 1), a j • it j, fun hw0 ↦ hx_ne (by
    simpa [a, hx1] using Fintype.linearIndependent_iff.mp hv_li a hw0 (Fin.last m)), ?_⟩
  rw [map_sum, sum_congr rfl (fun j _ ↦ by rw [map_smulₛₗ, hstep j.1]; rfl :
      ∀ j ∈ Finset.univ, F (a j • it j) = a j ^ p • it (j.1 + 1)), Fin.sum_univ_castSucc,
    Fin.val_last, show a (Fin.last m) = x by simp [a, hx1], ← hc, Finset.smul_sum]
  change (∑ j : Fin m, a j.castSucc ^ p • it j.succ) + _ = ∑ j : Fin (m + 1), a j • it j
  rw [Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦ x ^ p • (c i • it i)),
    Fin.sum_univ_succ (f := fun j : Fin (m + 1) ↦ a j • it j), ha0, smul_smul,
    mul_comm (x ^ p) (c 0), ← add_assoc, add_comm (∑ j : Fin m, a j.castSucc ^ p • it j.succ),
    add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm (x ^ p), ← add_smul, ha_step]
private theorem exists_frob_fixed_basis_of_injective :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V = n → ∀ (F : V →ₛₗ[frobenius k p] V), Injective F →
      ∃ v : Basis (Fin n) k V, ∀ i : Fin n, F (v i) = v i := by
  intro n; induction n with
  | zero => intro V _ _ _ hn _ _; exact ⟨basisOfLinearIndependentOfCardEqFinrank' (K := k)
      Fin.elim0 linearIndependent_empty_type (by simp [hn]), fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hn F hFinj
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨w, hw0, hFw⟩ := exists_nonzero_frob_fixed p k F hFinj; let W := Submodule.span k {w}
    have hQdim : finrank k (V ⧸ W) = n := by
      have := W.finrank_quotient_add_finrank; have : finrank k W = 1 := finrank_span_singleton hw0
      omega
    let Fq : (V ⧸ W) →ₛₗ[frobenius k p] (V ⧸ W) := W.liftQ (W.mkQ.comp F) fun x hx ↦ by
      rcases mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero,
        map_smulₛₗ, hFw]; exact smul_mem W _ (subset_span rfl)
    have hFq_inj : Injective Fq := fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rcases mem_span_singleton.mp (show F (x₁ - x₂) ∈ W by
        rwa [map_sub, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          sub_eq_zero]) with ⟨c, hc⟩
      obtain ⟨d, hd⟩ := (frobenius_bijective_algClosed p k).2 c
      have hF0 : F (x₁ - x₂ - d • w) = 0 := by
        rw [map_sub, map_smulₛₗ, hFw, show frobenius k p d = c from hd, ← hc, sub_self]
      rw [Submodule.Quotient.eq, sub_eq_zero.mp (hFinj (hF0.trans (map_zero F).symm))]
      exact smul_mem W d (subset_span rfl)
    obtain ⟨ubar, hubar⟩ := ih hQdim Fq hFq_inj
    choose u hu using fun i : Fin n ↦ Submodule.Quotient.mk_surjective W (ubar i)
    choose b hb using fun i : Fin n ↦ show ∃ b : k, F (u i) - u i = b • w from by
      rcases mem_span_singleton.mp (show F (u i) - u i ∈ W by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact show Fq (W.mkQ (u i)) = W.mkQ (u i) by rw [mkQ_apply, hu i, hubar i]) with ⟨b, hb⟩
      exact ⟨b, hb.symm⟩
    choose lam hlam using fun i : Fin n ↦ show ∃ lam : k, lam ^ p - lam + b i = 0 from by
      let P : k[X] := X ^ p - X + C (b i); have h1 : (X ^ p - X : k[X]).natDegree = p := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.out.one_lt]), natDegree_X_pow]
      have hnd : P.natDegree = p := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; exact hp.out.pos), h1]
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root P (fun h0 ↦ hp.out.ne_zero <|
        WithBot.coe_eq_zero.mp (by rw [degree_eq_natDegree (fun hz ↦ hp.out.ne_zero
          (hz ▸ hnd).symm), hnd] at h0; exact h0))
      exact ⟨lam, by simpa [P, IsRoot.def] using hlam⟩
    let fam : Fin (n + 1) → V := Fin.cons w (fun i ↦ u i + lam i • w)
    have hfam_fix (i : Fin (n + 1)) : F (fam i) = fam i := Fin.cases hFw (fun j ↦ by
      change F (u j + lam j • w) = u j + lam j • w; rw [map_add, map_smulₛₗ, hFw]
      change F (u j) + lam j ^ p • w = u j + lam j • w
      rw [eq_add_of_sub_eq' (hb j), add_assoc, ← add_smul, add_comm (b j),
        show lam j ^ p + b j = lam j by linear_combination hlam j]) i
    have hfam_li : LinearIndependent k fam := linearIndependent_iff.mpr fun g hsum ↦ by
      have hq := congrArg W.mkQ hsum; rw [map_zero, map_sum, Fin.sum_univ_succ] at hq
      have hq' : ∑ j : Fin n, g j.succ • ubar j = 0 := by
        rw [mkQ_apply, show fam 0 = w from rfl, (Submodule.Quotient.mk_eq_zero W).mpr
          (smul_mem W _ (subset_span rfl)), zero_add] at hq
        rw [← hq]; refine sum_congr rfl fun j _ ↦ ?_; rw [map_smul]; congr 1
        change ubar j = W.mkQ (u j + lam j • w); rw [map_add, map_smul]; simp only [mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero W).mpr (subset_span rfl), smul_zero, add_zero, hu j]
      have hsucc := linearIndependent_iff.mp ubar.linearIndependent (fun j ↦ g j.succ) hq'
      intro i; refine Fin.cases ?_ hsucc i
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by rw [hsucc j, zero_smul],
        add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hw0
    exact ⟨basisOfLinearIndependentOfCardEqFinrank' fam hfam_li (by simp [hn]),
      fun i ↦ by simpa using hfam_fix i⟩
/-- **Non-Circular Katz--Fontaine--Lang Equivalence** over algebraically closed char-`p` fields. -/
theorem fontaine_katz_etale_equiv_algClosed [Algebra (ZMod p) k] {G : Type*} [Group G]
    [MulSemiringAction G k] [SMulCommClass G (ZMod p) k] {N : Type*} [AddCommGroup N] [Module k N]
    [Module (ZMod p) N] [IsScalarTower (ZMod p) k N] [FiniteDimensional k N]
    (M : EtalePhiGModule (algClosedCharPPeriodRing p k G) N) :
    let E := algClosedCharPPeriodRing p k G
    (∃ v : Basis (Fin (finrank k N)) k N, ∀ i, M.frob (v i) = v i) ∧
    Bijective (counitMap E M.toPhiGModule).toLinearMap ∧
    finrank (ZMod p) (etaleRealization E M.toPhiGModule) = finrank k N := by
  let E := algClosedCharPPeriodRing p k G
  let eφ : k ≃+* k := RingEquiv.ofBijective (frobenius k p) (frobenius_bijective_algClosed p k)
  have hFinj : Injective M.frob := fun x₁ x₂ hx ↦ by
    let invPB : PeriodFrobPullback E N →ₗ[k] RHM eφ.symm.toRingHom N := ringExtExtend E.frob
      ⟨⟨fun x ↦ rhmIn x, fun _ _ ↦ rfl⟩, fun r x ↦ by
        change r • x = eφ.symm (eφ r) • x; rw [eφ.symm_apply_apply]⟩
    have h2 := congrArg (fun y ↦ rhmOut (invPB y)) <| M.bijective_frobLin.1
      (show M.toPhiGModule.frobLin ((1 : k) ⊗ₜ[ExtRing E.frob] ⟨x₁⟩) =
        M.toPhiGModule.frobLin ((1 : k) ⊗ₜ[ExtRing E.frob] ⟨x₂⟩) by
        rw [PhiGModule.frobLin, periodFrobLinearize_tmul, periodFrobLinearize_tmul, hx])
    rwa [ringExtExtend_tmul, ringExtExtend_tmul, rhm_smul, rhm_smul, map_one, one_smul,
      one_smul] at h2
  obtain ⟨v, hv⟩ := exists_frob_fixed_basis_of_injective p k (finrank k N) rfl M.frob hFinj
  exact ⟨⟨v, hv⟩, (counitEquivOfEtaleBasis E M.toPhiGModule v hv).bijective,
    (Module.finrank_eq_card_basis (etaleRealizationBasisOfEtaleBasis E M.toPhiGModule v hv)).trans
      (Fintype.card_fin _)⟩
end AlgClosedLangEquiv
/-! ### 4. Concrete `p = 5` Ground Realizations and Sharpness Obstructions -/
section GroundAndSharpness
open PowerSeries (coeff expand rescale constantCoeff coeff_rescale coeff_expand coeff_C_mul
  coeff_zero_one C_injective C)
/-- Isolated two-element parity group `{+1, -1}` acting on `PowerSeries R` by `X ↦ ± X`. -/
structure ParityGroup where
  /-- `false` is `+1`; `true` is `-1`. -/ neg : Bool
deriving DecidableEq
namespace ParityGroup
instance instCommGroup : CommGroup ParityGroup :=
  { one := ⟨false⟩, mul g h := ⟨xor g.neg h.neg⟩, inv g := g, mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ by
      cases a <;> cases b <;> cases c <;> rfl, one_mul := fun ⟨a⟩ ↦ by cases a <;> rfl,
    mul_one := fun ⟨a⟩ ↦ by cases a <;> rfl, inv_mul_cancel := fun ⟨a⟩ ↦ by cases a <;> rfl,
    mul_comm := fun ⟨a⟩ ⟨b⟩ ↦ by cases a <;> cases b <;> rfl }
/-- Sign character `ParityGroup → R` sending `false ↦ 1`, `true ↦ -1`. -/
@[expose] def sign (R : Type*) [Ring R] (g : ParityGroup) : R := if g.neg then -1 else 1
@[simp] theorem sign_one (R : Type*) [Ring R] : sign R 1 = 1 := rfl
@[simp] theorem sign_mul (R : Type*) [Ring R] (g h : ParityGroup) :
    sign R (g * h) = sign R g * sign R h := by
  change sign R ⟨xor g.neg h.neg⟩ = _; rcases g with ⟨_|_⟩ <;> rcases h with ⟨_|_⟩ <;> simp [sign]
theorem sign_odd_pow (R : Type*) [Ring R] (g : ParityGroup) {k : ℕ} (hk : Odd k) :
    sign R g ^ k = sign R g := by rcases g with ⟨_ | _⟩ <;> simp [sign, hk.neg_one_pow]
instance instMulSemiringAction (R : Type*) [CommRing R] :
    MulSemiringAction ParityGroup (PowerSeries R) :=
  { smul g := rescale (sign R g), one_smul f := by change rescale (1 : R) f = f; simp,
    mul_smul g h f := by
      change rescale (sign R (g * h)) f = rescale (sign R g) (rescale (sign R h) f)
      rw [sign_mul, mul_comm, PowerSeries.rescale_rescale],
    smul_zero g := map_zero _, smul_add g := map_add _, smul_one g := map_one _,
    smul_mul g := map_mul _ }
instance instSMulCommClass (R : Type*) [CommRing R] : SMulCommClass ParityGroup R (PowerSeries R) :=
  ⟨fun g r f ↦ PowerSeries.ext fun n ↦ by
    change (rescale (sign R g) (r • f)).coeff n = (r • rescale (sign R g) f).coeff n
    simp [coeff_rescale, smul_eq_mul]; ring⟩
end ParityGroup
/-- Isolated trivial group acting trivially on any commutative ring. -/
structure TrivialActionGroup : Type where
namespace TrivialActionGroup
instance instCommGroup : CommGroup TrivialActionGroup :=
  { one := ⟨⟩, mul _ _ := ⟨⟩, inv _ := ⟨⟩, mul_assoc _ _ _ := rfl, one_mul _ := rfl,
    mul_one _ := rfl, inv_mul_cancel _ := rfl, mul_comm _ _ := rfl }
instance instMulSemiringAction (R : Type*) [CommRing R] : MulSemiringAction TrivialActionGroup R :=
  { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl, smul_zero _ := rfl,
    smul_add _ _ _ := rfl, smul_one _ := rfl, smul_mul _ _ _ := rfl }
instance instSMulCommClass (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    SMulCommClass TrivialActionGroup R S := ⟨fun _ _ _ ↦ rfl⟩
end TrivialActionGroup
/-- Power-series etale period ring over `R` for odd prime `p` (`X ↦ X^p`, `X ↦ ± X`). -/
@[expose] def powerSeriesPeriodRing (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    (hodd : Odd p) : EtalePeriodRing R ParityGroup (PowerSeries R) where
  frob := (expand p hp.out.ne_zero (R := R)).toRingHom; injective_algebraMap := C_injective
  frob_algebraMap r := (expand p hp.out.ne_zero (R := R)).commutes r
  frob_smul g f := PowerSeries.ext fun n ↦ by
    change coeff n (expand p hp.out.ne_zero (rescale (ParityGroup.sign R g) f)) =
      coeff n (rescale (ParityGroup.sign R g) (expand p hp.out.ne_zero f))
    rw [coeff_rescale, coeff_expand, coeff_expand]; split_ifs with hdvd
    · rw [coeff_rescale]; rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q hp.out.pos, pow_mul, ParityGroup.sign_odd_pow _ g hodd]
    · simp
  frob_fixed_iff f := ⟨fun hfix ↦ by
      have hzero (n : ℕ) : 1 ≤ n → f.coeff n = 0 := by
        induction n using Nat.strong_induction_on with | ind n ih =>
        intro hn; have hc := congrArg (coeff n) hfix
        change (expand p hp.out.ne_zero f).coeff n = f.coeff n at hc
        rw [coeff_expand] at hc; split_ifs at hc with hdvd
        · exact hc.symm.trans (ih (n / p) (Nat.div_lt_self (by omega) hp.out.one_lt)
            (Nat.one_le_iff_ne_zero.mpr (Nat.div_ne_zero_iff.mpr
              ⟨hp.out.ne_zero, Nat.le_of_dvd (by omega) hdvd⟩)))
        · exact hc.symm
      exact ⟨f.coeff 0, PowerSeries.ext fun n ↦ by cases n <;> simp [hzero _ (Nat.succ_pos _)]⟩,
    fun ⟨_, hr⟩ ↦ hr ▸ (expand p hp.out.ne_zero (R := R)).commutes _⟩
@[simp] theorem powerSeriesPeriodRing_frob (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    (hodd : Odd p) :
    (powerSeriesPeriodRing R p hodd).frob = (expand p hp.out.ne_zero (R := R)).toRingHom := rfl
section PadicPeriodRings
variable (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
/-- Integral `p`-adic power-series etale period ring `ℤ_[p]⟦X⟧`. -/
@[expose] def padicPowerSeriesPeriodRing : EtalePeriodRing ℤ_[p] ParityGroup (PowerSeries ℤ_[p]) :=
  powerSeriesPeriodRing ℤ_[p] p hodd
@[simp] theorem padicPowerSeriesPeriodRing_frob : (padicPowerSeriesPeriodRing p hodd).frob =
    (expand p hp.out.ne_zero (R := ℤ_[p])).toRingHom := rfl
/-- Rational `p`-adic power-series etale period ring `ℚ_[p]⟦X⟧`. -/
@[expose] def padicRatPowerSeriesPeriodRing :
    EtalePeriodRing ℚ_[p] ParityGroup (PowerSeries ℚ_[p]) := powerSeriesPeriodRing ℚ_[p] p hodd
@[simp] theorem padicRatPowerSeriesPeriodRing_frob : (padicRatPowerSeriesPeriodRing p hodd).frob =
    (expand p hp.out.ne_zero (R := ℚ_[p])).toRingHom := rfl
/-- Concrete `PrismPeriodComparison` from `(ℤ_[p]⟦X⟧, (X - p))` into `ℚ_[p]⟦X⟧`. -/
@[expose] def eisensteinToRatPowerSeriesComparison :
    PrismPeriodComparison (eisensteinLinearPrism p) (padicRatPowerSeriesPeriodRing p hodd) where
  toRingHom := (C.comp (algebraMap ℤ_[p] ℚ_[p])).comp constantCoeff
  map_frob f := by
    rw [eisensteinLinearPrism_deltaStruct]
    change C (algebraMap ℤ_[p] ℚ_[p] (constantCoeff ((padicPowerSeriesDeltaStruct p).frobeniusLift
      f))) = (expand p hp.out.ne_zero) (C _)
    rw [constantCoeff_padicPowerSeries_frobeniusLift]
    exact ((expand p hp.out.ne_zero (R := ℚ_[p])).commutes _).symm
  smul_toRingHom g f := PowerSeries.ext fun n ↦ by
    change (rescale (ParityGroup.sign ℚ_[p] g) (C _)).coeff n = _; rw [coeff_rescale]
    cases n <;> simp
  dUnit := Units.map C.toMonoidHom <|
    Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  dUnit_eq := by
    rw [eisensteinLinearPrism_d]
    change C (-(p : ℚ_[p])) = C (algebraMap ℤ_[p] ℚ_[p] (constantCoeff (PowerSeries.X - C _))); simp
@[simp] theorem eisensteinToRatPowerSeriesComparison_toRingHom :
    (eisensteinToRatPowerSeriesComparison p hodd).toRingHom =
      (C.comp (algebraMap ℤ_[p] ℚ_[p])).comp constantCoeff := rfl
@[simp] theorem eisensteinToRatPowerSeriesComparison_dUnit :
    ((eisensteinToRatPowerSeriesComparison p hodd).dUnit : PowerSeries ℚ_[p]) = C (-(p : ℚ_[p])) :=
  rfl
end PadicPeriodRings
/-- **Concrete `0`-Binder Ground Realization (`p = 5`, Integral + Coupled Prismatic Bridge)**. -/
theorem ground_bhattScholze_rankTwo_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ : NeZero 5 := ⟨by decide⟩
    let h5odd : Odd 5 := ⟨2, by norm_num⟩; let s := ParityGroup.sign ℤ_[5]
    let E₅ := padicPowerSeriesPeriodRing 5 h5odd; let E₅q := padicRatPowerSeriesPeriodRing 5 h5odd
    let ρ : Representation ℤ_[5] ParityGroup (ℤ_[5] × ℤ_[5]) :=
      { toFun g := ⟨⟨fun v ↦ (v.1, s g * v.2), fun _ _ ↦ Prod.ext rfl (mul_add _ _ _)⟩,
          fun r v ↦ Prod.ext rfl (by change s g * (r * v.2) = r * (s g * v.2); ring)⟩
        map_one' := LinearMap.ext fun ⟨_, b⟩ ↦ Prod.ext rfl (by
          change ParityGroup.sign ℤ_[5] 1 * b = b; rw [ParityGroup.sign_one, one_mul])
        map_mul' g h := LinearMap.ext fun ⟨_, b⟩ ↦ Prod.ext rfl (by
          change ParityGroup.sign ℤ_[5] (g * h) * b = s g * (s h * b)
          rw [ParityGroup.sign_mul, mul_assoc]) }
    let P₅ := eisensteinLinearPrism 5; let ι := eisensteinToRatPowerSeriesComparison 5 h5odd
    let F₂ := PrismaticFCrystal.twistRankOne P₅ 0 2 2 (by omega) (by omega)
    let F₀ := PrismaticFCrystal.twistRankOne P₅ 0 2 0 (by omega) (by omega)
    Bijective (unitHom E₅ ρ) ∧ (∀ g x, unitHom E₅ ρ (ρ g x) =
      etaleRealizationRep E₅ (latticeBaseChange E₅ ρ).toPhiGModule g (unitHom E₅ ρ x)) ∧
    Bijective (fun f : { f : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5]) //
        ∀ (g : ParityGroup) (x : ℤ_[5] × ℤ_[5]), f (ρ g x) = ρ g (f x) } ↦
      latticeBaseChangeMap E₅ f.1 f.2) ∧ F₂.nygaardModDFil 2 = ⊤ ∧ F₂.nygaardModDFil 3 = ⊥ ∧
    (∃ BKM : PadicHodge.BreuilKisinModule ℤ_[5] (RingHom.id ℤ_[5]) 5
        (Polynomial.X - Polynomial.C (5 : ℤ_[5])) 2 (PowerSeries ℤ_[5]),
      ∀ x, BKM.frobenius x = F₂.effective.frob x) ∧
    Bijective (ι.toEtalePhiGModule F₂.effective).toPhiGModule.frobLin ∧
    Bijective (counitMap E₅q (ι.toEtalePhiGModule F₀.effective).toPhiGModule).toLinearMap := by
  intro _ _ h5odd s E₅ E₅q ρ P₅ ι F₂ F₀
  let b₂ : Basis (Fin 2) ℤ_[5] (ℤ_[5] × ℤ_[5]) := Basis.ofEquivFun
    { toFun v := ![v.1, v.2], invFun f := (f 0, f 1), left_inv _ := rfl,
      right_inv _ := funext fun i ↦ by fin_cases i <;> rfl,
      map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl,
      map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl }
  have htw := PrismaticFCrystal.nygaardModDFil_twistRankOne P₅ 0 2 2 (by omega) (by omega)
  have hd : P₅.d = ((Polynomial.X - Polynomial.C (5 : ℤ_[5]) : Polynomial _) : PowerSeries _) := by
    rw [eisensteinLinearPrism_d, sub_eq_add_neg, ← Polynomial.coe_X, ← Polynomial.coe_C,
      ← Polynomial.coe_neg, ← Polynomial.coe_add, ← sub_eq_add_neg]; rfl
  let v₀ : Basis (Fin 1) (PowerSeries ℚ_[5]) (ι.PeriodBaseChange (PowerSeries ℤ_[5])) :=
    (Basis.singleton (Fin 1) (PowerSeries ℚ_[5])).map (ringExtSelfEquiv ι.toRingHom).symm
  exact ⟨bijective_unitHom E₅ ρ b₂, unitHom_intertwining E₅ ρ,
    bijective_latticeBaseChangeMap E₅ ρ ρ b₂, htw.1 2 le_rfl, htw.2 3 (by omega),
    ⟨F₂.effective.toBreuilKisinModule 5 (Polynomial.X - Polynomial.C (5 : ℤ_[5])) P₅
      (eisensteinLinearPrism_deltaStruct 5) hd, fun _ ↦ rfl⟩,
    (ι.toEtalePhiGModule F₂.effective).bijective_frobLin, bijective_counitMap_of_etaleBasis E₅q
      (ι.toEtalePhiGModule F₀.effective).toPhiGModule v₀ fun i ↦ by
        fin_cases i; rw [Basis.map_apply, Basis.singleton_apply, ringExtSelfEquiv_symm_apply,
          ι.toEtalePhiGModule_frob_tmul, map_one]; congr 1
        exact congrArg ExtMod.mk (by rw [PrismaticFCrystal.twistRankOne_effective,
          EffectivePrismaticFCrystal.tateTwist_frob_apply, sub_self, Int.toNat_zero, pow_zero,
          map_one, one_mul])⟩
/-- **Concrete `0`-Binder Non-Circular Katz--Fontaine--Lang Witness (`p = 5`)**. -/
theorem ground_algClosed_charFive_etale_equiv :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let k := AlgebraicClosure (ZMod 5)
    let _ : CharP k 5 := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 5) k)) 5
    let E := algClosedCharPPeriodRing 5 k TrivialActionGroup
    have h2 : (2 : k) ≠ 0 := fun h0 ↦ (by decide : (2 : ZMod 5) ≠ 0)
      (RingHom.injective (algebraMap (ZMod 5) k) (by rw [map_ofNat, map_zero]; exact h0))
    let M₂ := rankOneEtalePhiGModule E (Units.mk0 (2 : k) h2) (fun _ ↦ rfl)
    Bijective M₂.toPhiGModule.frobLin ∧ Bijective (counitMap E M₂.toPhiGModule).toLinearMap ∧
    finrank (ZMod 5) (etaleRealization E M₂.toPhiGModule) = 1 := by
  intro _ k _ E h2 M₂; have h := fontaine_katz_etale_equiv_algClosed 5 k M₂
  exact ⟨M₂.bijective_frobLin, h.2.1, by simpa using h.2.2⟩
/-- **Drop-One Sharpness (Dropping `B^{φ = 1} = R₀`)**: unit map fails surjectivity on `ℤ_[5]^2`. -/
theorem sharpness_drop_frobFixed_breaks_bhattScholze_unit :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ Surjective (fun r : ℤ_[5] ↦ (1 : ℤ_[5] × ℤ_[5]) ⊗ₜ[ℤ_[5]] r) := by
  intro _ hsurj; obtain ⟨r, hr⟩ := hsurj (((1, 0) : ℤ_[5] × ℤ_[5]) ⊗ₜ[ℤ_[5]] (1 : ℤ_[5]))
  have heq := congrArg (TensorProduct.rid ℤ_[5] (ℤ_[5] × ℤ_[5])) hr
  simp only [TensorProduct.rid_tmul, one_smul] at heq
  exact one_ne_zero ((by simpa using congrArg Prod.fst heq : r = 1).symm.trans
    (by simpa using congrArg Prod.snd heq))
private lemma counit_not_surj_of_bot {p : ℕ} [Fact p.Prime]
    {E : EtalePeriodRing ℤ_[p] ParityGroup (PowerSeries ℤ_[p])}
    (M : PhiGModule E (PowerSeries ℤ_[p])) (hbot : etaleRealization E M = ⊥) :
    ¬ Surjective (counitMap E M).toLinearMap := fun hsurj ↦ by
  have hzero (w) : (counitMap E M).toLinearMap w = 0 := inductionOn w (fun b x ↦ by
      have hx0 : x.1 = 0 := by rw [← Submodule.mem_bot (R := ℤ_[p]), ← hbot]; exact x.2
      change b • x.1 = 0; rw [hx0, smul_zero]) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
  obtain ⟨z, hz⟩ := hsurj 1; exact one_ne_zero (hz.symm.trans (hzero z))
private lemma scaled_frob_fixed_bot {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (c : ℤ_[p])
    (hc1 : c - 1 ≠ 0) (f : PowerSeries ℤ_[p])
    (hfix : C c * (padicPowerSeriesPeriodRing p hodd).frob f = f) : f = 0 := by
  apply PowerSeries.ext; intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  have hc := congrArg (coeff n) hfix; change (C c * expand p hp.out.ne_zero f).coeff n = _ at hc
  rw [coeff_C_mul, coeff_expand] at hc; cases n with
  | zero => simp only [dvd_zero, ↓reduceIte, Nat.zero_div] at hc; exact (mul_eq_zero.mp
      (show (c - 1) * f.coeff 0 = 0 by linear_combination hc)).resolve_left hc1
  | succ k =>
    split_ifs at hc with hdvd
    · rw [ih _ (Nat.div_lt_self (Nat.succ_pos k) hp.out.one_lt), map_zero (coeff _), mul_zero] at hc
      exact hc.symm
    · rw [mul_zero] at hc; exact hc.symm
/-- Concrete non-etale `(φ, G)`-module on `ℤ_[5]⟦X⟧` with `φ_N(f) = 5 · φ(f)`. -/
@[expose] def scaledFivePhiGMod : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    PhiGModule (padicPowerSeriesPeriodRing 5 ⟨2, by norm_num⟩) (PowerSeries ℤ_[5]) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rankOnePhiGModule (padicPowerSeriesPeriodRing 5 ⟨2, by norm_num⟩) (C 5) fun g ↦ by
    rw [show C (5 : ℤ_[5]) = (5 : ℤ_[5]) • (1 : PowerSeries _) from by simp [Algebra.smul_def],
      smul_comm, smul_one]
@[simp] theorem scaledFivePhiGMod_frob_apply : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ f : PowerSeries ℤ_[5], scaledFivePhiGMod.frob f =
      C (5 : ℤ_[5]) * (padicPowerSeriesPeriodRing 5 ⟨2, by norm_num⟩).frob f := fun _ ↦ rfl
@[simp] theorem scaledFivePhiGMod_action_apply : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ (g : ParityGroup) (f : PowerSeries ℤ_[5]), scaledFivePhiGMod.action g f = g • f :=
  fun _ _ ↦ rfl
/-- **Drop-One Sharpness (Dropping Etaleness)**: `5 · φ` fails `frobLin` & counit surjectivity. -/
theorem sharpness_drop_etale_scaledFive_breaks_counit :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let E₅ := padicPowerSeriesPeriodRing 5 ⟨2, by decide⟩
    scaledFivePhiGMod.frob ≠ 0 ∧ ¬ Surjective scaledFivePhiGMod.frobLin ∧
    etaleRealization E₅ scaledFivePhiGMod = ⊥ ∧
    ¬ Surjective (counitMap E₅ scaledFivePhiGMod).toLinearMap := by
  intro _ E₅
  have hfne : scaledFivePhiGMod.frob ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero.mpr (by decide) :
    (5 : ℤ_[5]) ≠ 0) <| by have h1 := congrArg (fun φ ↦ coeff 0 (φ 1)) h0; simp at h1
  have hnsurj_lin : ¬ Surjective scaledFivePhiGMod.frobLin := fun hs ↦ by
    obtain ⟨y, hy⟩ := hs 1
    have hdiv (z : PeriodFrobPullback E₅ (PowerSeries ℤ_[5])) :
        (5 : ℤ_[5]) ∣ (scaledFivePhiGMod.frobLin z).coeff 0 := ringExt_inductionOn z (fun b f ↦ by
      rw [PhiGModule.frobLin, periodFrobLinearize_tmul, scaledFivePhiGMod_frob_apply]
      change (5 : ℤ_[5]) ∣ (b * (C (5 : ℤ_[5]) * E₅.frob f)).coeff 0
      rw [mul_left_comm, coeff_C_mul]; exact dvd_mul_right _ _)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact dvd_add h₁ h₂)
    exact PadicInt.p_nonunit (p := 5) <| isUnit_of_dvd_one <| by
      have := hdiv y; rwa [hy, coeff_zero_one] at this
  have hbot : etaleRealization E₅ scaledFivePhiGMod = ⊥ := bot_unique fun f hf ↦ by
    rw [mem_etaleRealization, scaledFivePhiGMod_frob_apply] at hf
    exact scaled_frob_fixed_bot ⟨2, by decide⟩ 5 (by
      rw [show (5 : ℤ_[5]) - 1 = ((4 : ℕ) : ℤ_[5]) by norm_num]; exact Nat.cast_ne_zero.mpr (by
        decide)) f hf
  exact ⟨hfne, hnsurj_lin, hbot, counit_not_surj_of_bot scaledFivePhiGMod hbot⟩
/-- Concrete genuinely etale `(φ, G)`-module on `ℤ_[5]⟦X⟧` with `φ_N(f) = 2 · φ(f)`. -/
@[expose] def etaleUnitTwoPhiGMod : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    EtalePhiGModule (padicPowerSeriesPeriodRing 5 ⟨2, by norm_num⟩) (PowerSeries ℤ_[5]) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2u : IsUnit (2 : ℤ_[5]) := by
    by_contra hnu; obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp <|
      PadicInt.maximalIdeal_eq_span_p (p := 5) ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hz := congrArg (PadicInt.toZMod (p := 5)) hk
    rw [map_mul, show PadicInt.toZMod ((5 : ℕ) : ℤ_[5]) = 0 from by rw [map_natCast]; decide,
      zero_mul] at hz
    exact absurd hz (by change PadicInt.toZMod ((2 : ℕ) : ℤ_[5]) ≠ 0; rw [map_natCast]; decide)
  rankOneEtalePhiGModule (padicPowerSeriesPeriodRing 5 ⟨2, by norm_num⟩)
    (Units.map C.toMonoidHom h2u.unit) fun g ↦ by
      rw [show (Units.map C.toMonoidHom h2u.unit : PowerSeries ℤ_[5]) =
        (h2u.unit : ℤ_[5]) • (1 : PowerSeries _) from by simp [Algebra.smul_def], smul_comm,
        smul_one]
@[simp] theorem etaleUnitTwoPhiGMod_frob_apply : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ f : PowerSeries ℤ_[5], etaleUnitTwoPhiGMod.frob f =
      C (2 : ℤ_[5]) * (padicPowerSeriesPeriodRing 5 ⟨2, by norm_num⟩).frob f := fun f ↦ by
  unfold etaleUnitTwoPhiGMod; simp [IsUnit.unit_spec]
@[simp] theorem etaleUnitTwoPhiGMod_action_apply : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ (g : ParityGroup) (f : PowerSeries ℤ_[5]), etaleUnitTwoPhiGMod.action g f = g • f :=
  fun _ _ ↦ rfl
/-- **Drop-One Sharpness (Dropping Lang-Closure / Etale-Split Hypothesis)**: genuinely etale
`2 · φ` on `ℤ_[5]⟦X⟧` has `T(M) = ⊥`, non-surjective counit, and no `φ`-invariant basis. -/
theorem sharpness_drop_langClosed_etaleTwo_breaks_counit :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let E₅ := padicPowerSeriesPeriodRing 5 ⟨2, by decide⟩
    Bijective etaleUnitTwoPhiGMod.toPhiGModule.frobLin ∧
    etaleRealization E₅ etaleUnitTwoPhiGMod.toPhiGModule = ⊥ ∧
    ¬ Surjective (counitMap E₅ etaleUnitTwoPhiGMod.toPhiGModule).toLinearMap ∧
    ¬ ∃ (n : ℕ) (v : Basis (Fin n) (PowerSeries ℤ_[5]) (PowerSeries ℤ_[5])),
        ∀ i, etaleUnitTwoPhiGMod.frob (v i) = v i := by
  intro _ E₅
  have hbot : etaleRealization E₅ etaleUnitTwoPhiGMod.toPhiGModule = ⊥ := bot_unique fun f hf ↦ by
    rw [mem_etaleRealization, etaleUnitTwoPhiGMod_frob_apply] at hf
    exact scaled_frob_fixed_bot ⟨2, by decide⟩ 2 (by rw [show (2 : ℤ_[5]) - 1 = 1 by ring]; exact
      one_ne_zero) f hf
  have hnsurj := counit_not_surj_of_bot etaleUnitTwoPhiGMod.toPhiGModule hbot
  exact ⟨etaleUnitTwoPhiGMod.bijective_frobLin, hbot, hnsurj, fun ⟨_, v, hv⟩ ↦
    hnsurj (counitEquivOfEtaleBasis E₅ etaleUnitTwoPhiGMod.toPhiGModule v hv).surjective⟩
/-- **Drop-One Sharpness (Dropping Kisin Height Bound)**: `A{2}` admits no height-`1` crystal. -/
theorem sharpness_drop_kisinHeight_obstruction :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let P₅ := eisensteinLinearPrism 5
    ¬ ∃ E₁ : EffectivePrismaticFCrystal P₅ 1 (PowerSeries ℤ_[5]),
        E₁.frob = (EffectivePrismaticFCrystal.tateTwist P₅ 2 2 le_rfl).frob := by
  intro _ P₅; rintro ⟨E₁, hEq⟩; exact sharpness_drop_heightOne_no_prismaticDieudonne
    ⟨EffectivePrismaticFCrystal.heightOneEquivPrismaticDieudonne P₅ _ E₁,
     LinearMap.ext fun g ↦ LinearMap.congr_fun hEq g⟩
end GroundAndSharpness
end PaperLib.PrismaticDieudonne
