/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddWeyl
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddHighest
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.Basis
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.Killing
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeB.LastFundamentalWeight
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Submodule Theory and Classical Type-$B_r$ Lie Bridge for `SoOddQMod`

This file introduces submodules, weight subspaces, formal characters, and irreducibility for
`SoOddQMod r K s ι` over an arbitrary field `K`, and constructs the explicit Lie-module
identification between the classical $s = 1$ spinor tensor power `SoOddQMod.spinorPow (m + 1) ℂ 1 n`
and the `n`-fold tensor power of `TauCeti`'s exterior spinor module over `so_{2m+3}(ℂ)`.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix

/-! ### 1. Submodules, Weight Spaces, and Formal Characters -/

section Submodules

variable {r : ℕ} {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Weight-space projection onto doubled weight `w` for a `SoOddQMod`. -/
def soOddWeightProj (M : SoOddQMod r K s ι) (w : Fin r → ℤ) :
    (ι → K) →ₗ[K] (ι → K) where
  toFun v x := if M.wt x = w then v x else 0
  map_add' u v := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

@[simp]
lemma soOddWeightProj_apply (M : SoOddQMod r K s ι) (w : Fin r → ℤ) (v : ι → K) (x : ι) :
    soOddWeightProj M w v x = if M.wt x = w then v x else 0 := rfl

lemma sum_soOddWeightProj (M : SoOddQMod r K s ι) (v : ι → K) :
    ∑ w ∈ Finset.univ.image M.wt, soOddWeightProj M w v = v := by
  ext x
  rw [Finset.sum_apply]
  simp only [soOddWeightProj_apply]
  rw [Finset.sum_eq_single (M.wt x)]
  · simp
  · intro w _ hw; simp [hw.symm]
  · intro h; exact (h (Finset.mem_image_of_mem M.wt (Finset.mem_univ x))).elim

/-- Predicate that a `K`-subspace `W` of `ι → K` is a $U_q(\mathfrak{so}_{2r+1})$-submodule of `M`:
closed under weight projections and under `eOp i`, `fOp i` for all `i : Fin r`. -/
def IsSoOddSubmod (M : SoOddQMod r K s ι) (W : Submodule K (ι → K)) : Prop :=
  (∀ v ∈ W, ∀ w : Fin r → ℤ, soOddWeightProj M w v ∈ W) ∧
    (∀ i : Fin r, ∀ v ∈ W, M.eOp i *ᵥ v ∈ W) ∧
    (∀ i : Fin r, ∀ v ∈ W, M.fOp i *ᵥ v ∈ W)

/-- Weight subspace of `W` of doubled weight `w`. -/
def soOddWeightSubspace (M : SoOddQMod r K s ι) (W : Submodule K (ι → K)) (w : Fin r → ℤ) :
    Submodule K (ι → K) where
  carrier := {v | v ∈ W ∧ ∀ x, M.wt x ≠ w → v x = 0}
  add_mem' {u v} hu hv := ⟨W.add_mem hu.1 hv.1, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩
  zero_mem' := ⟨W.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c {v} hv := ⟨W.smul_mem c hv.1, fun x hx ↦ by simp [hv.2 x hx]⟩

@[simp]
lemma mem_soOddWeightSubspace (M : SoOddQMod r K s ι) (W : Submodule K (ι → K))
    (w : Fin r → ℤ) (v : ι → K) :
    v ∈ soOddWeightSubspace M W w ↔ v ∈ W ∧ ∀ x, M.wt x ≠ w → v x = 0 := Iff.rfl

lemma soOddWeightProj_mem_weightSubspace {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddSubmod M W) {v : ι → K} (hv : v ∈ W) (w : Fin r → ℤ) :
    soOddWeightProj M w v ∈ soOddWeightSubspace M W w :=
  ⟨hW.1 v hv w, fun x hx ↦ by simp [hx]⟩

/-- Formal character of a subspace `W` of `M` in doubled coordinates $\mathbb{Z}[\mathbb{Z}^r]$. -/
noncomputable def soOddSubmodChar (M : SoOddQMod r K s ι) (W : Submodule K (ι → K)) :
    AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  ∑ w ∈ Finset.univ.image M.wt,
    AddMonoidAlgebra.single w (Module.finrank K (soOddWeightSubspace M W w) : ℤ)

lemma coeff_soOddSubmodChar (M : SoOddQMod r K s ι) (W : Submodule K (ι → K)) (w : Fin r → ℤ) :
    (soOddSubmodChar M W).coeff w = (Module.finrank K (soOddWeightSubspace M W w) : ℤ) := by
  classical
  rw [soOddSubmodChar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : w ∈ Finset.univ.image M.wt
  · rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact (h hw).elim
  · rw [Finset.sum_eq_zero]
    · symm
      have hbot : soOddWeightSubspace M W w = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        ext x
        apply hv.2 x
        intro hwx
        exact hw (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hwx⟩)
      rw [hbot, finrank_bot, Nat.cast_zero]
    · intro u hu
      have hne : u ≠ w := fun h ↦ hw (h ▸ hu)
      simp [hne]

/-- Predicate that `W` is an irreducible $U_q(\mathfrak{so}_{2r+1})$-submodule of `M`. -/
def IsSoOddIrredSubmod (M : SoOddQMod r K s ι) (W : Submodule K (ι → K)) : Prop :=
  IsSoOddSubmod M W ∧ W ≠ ⊥ ∧
    ∀ U : Submodule K (ι → K), IsSoOddSubmod M U → U ≤ W → U = ⊥ ∨ U = W

end Submodules

lemma soOddSubmodChar_top_spinor (r : ℕ) (K : Type*) [Field K] (s : Kˣ) :
    soOddSubmodChar (SoOddQMod.spinor r K s) ⊤ = soOddSpinorChar r := by
  ext w
  rw [coeff_soOddSubmodChar, soOddSpinorChar_def, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : ∃ δ : Fin r → Bool, (fun a ↦ if δ a then (-1 : ℤ) else 1) = w
  · obtain ⟨δ, rfl⟩ := hw
    have huniq : ∀ δ' : Fin r → Bool,
        (fun a ↦ if δ' a then (-1 : ℤ) else 1) = (fun a ↦ if δ a then (-1 : ℤ) else 1) →
          δ' = δ := fun δ' h ↦ by
      funext a
      have ha := congrFun h a
      cases h1 : δ' a <;> cases h2 : δ a <;> simp [h1, h2] at ha ⊢
    rw [Finset.sum_eq_single δ]
    · simp only [↓reduceIte]
      let b0 : Fin r → Bool := fun a ↦ !(δ a)
      have hb0_wt : (SoOddQMod.spinor r K s).wt b0 = fun a ↦ if δ a then (-1 : ℤ) else 1 := by
        funext a; simp only [SoOddQMod.spinor_wt, spinorWt_apply, b0]; cases δ a <;> simp
      have hspan : soOddWeightSubspace (SoOddQMod.spinor r K s) ⊤
          (fun a ↦ if δ a then (-1 : ℤ) else 1) = Submodule.span K {Pi.single b0 (1 : K)} := by
        apply le_antisymm
        · intro v hv
          rw [Submodule.mem_span_singleton]
          refine ⟨v b0, ?_⟩
          ext x
          by_cases hx : x = b0
          · subst hx; simp
          · have hne : (SoOddQMod.spinor r K s).wt x ≠ fun a ↦ if δ a then (-1 : ℤ) else 1 := by
              intro hwt
              apply hx
              funext a
              have ha := congrFun hwt a
              simp only [SoOddQMod.spinor_wt, spinorWt_apply] at ha
              simp only [b0]
              cases h1 : x a <;> cases h2 : δ a <;> simp [h1, h2] at ha ⊢
            simp [hx, hv.2 x hne]
        · rw [Submodule.span_singleton_le_iff_mem, mem_soOddWeightSubspace]
          refine ⟨Submodule.mem_top, fun x hx ↦ ?_⟩
          have hne : x ≠ b0 := fun h ↦ hx (h ▸ hb0_wt)
          simp [hne]
      rw [hspan, finrank_span_singleton]
      · simp
      · intro h
        have h1 : (Pi.single b0 (1 : K) : (Fin r → Bool) → K) b0 = 0 := congrFun h b0
        simp at h1
    · intro δ' _ hne
      have hne' : (fun a ↦ if δ' a then (-1 : ℤ) else 1) ≠
          (fun a ↦ if δ a then (-1 : ℤ) else 1) := fun h ↦ hne (huniq δ' h)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ δ)).elim
  · push Not at hw
    rw [Finset.sum_eq_zero]
    · have hbot : soOddWeightSubspace (SoOddQMod.spinor r K s) ⊤ w = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        ext x
        apply hv.2 x
        intro hwt
        refine hw (fun a ↦ !(x a)) ?_
        funext a
        have ha := congrFun hwt a
        simp only [SoOddQMod.spinor_wt, spinorWt_apply] at ha
        cases h1 : x a
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at ha ⊢
          exact ha
        · simp only [h1, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at ha ⊢
          exact ha
      rw [hbot, finrank_bot, Nat.cast_zero]
    · intro δ _
      simp [hw δ]

/-! ### 2. Classical Type-$B_{m+1}$ Spinor Tensor Power Lie-Module Bridge -/

section ClassicalBridge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Split complex odd orthogonal Lie algebra $\mathfrak{so}_{2m+3}(\mathbb{C})$. -/
abbrev SoOddTypeBLie (m : ℕ) := LieAlgebra.Orthogonal.typeB (Fin (m + 1)) ℂ

/-- Standard diagonal Cartan subalgebra of `SoOddTypeBLie m`. -/
abbrev SoOddTypeBCartan (m : ℕ) := TauCeti.typeBDiagonalCartan ℂ (Fin (m + 1))

/-- Standard split exterior spinor carrier for `SoOddTypeBLie m`. -/
abbrev SoOddTypeBExt (m : ℕ) :=
  ExteriorAlgebra ℂ (TauCeti.splitOddPolarization ℂ (m + 1)).W

/-- Standard Chevalley basis of `SoOddTypeBLie m`. -/
noncomputable abbrev soOddTypeBBasis (m : ℕ) :
    LieAlgebra.Basis (Fin (m + 1)) (SoOddTypeBCartan m) :=
  TauCeti.typeBLieBasis (K := ℂ) m

/-- Spin Lie-algebra representation of `SoOddTypeBLie m` on `SoOddTypeBExt m`. -/
noncomputable def soOddTypeBSpinRep (m : ℕ) :
    SoOddTypeBLie m →ₗ⁅ℂ⁆ Module.End ℂ (SoOddTypeBExt m) :=
  (TauCeti.splitOddPolarization ℂ (m + 1)).typeBSpinLieRep
    (TauCeti.splitOddBasis ℂ (m + 1))
    (TauCeti.splitOddRemainderOne ℂ (m + 1))
    (TauCeti.splitOddForm_remainderOne ℂ (m + 1))

/-- Convert `Fin r → Bool` to `Finset (Fin r)` via `a ∈ s ↔ x a = true`. -/
def soOddBoolToFinset {r : ℕ} (x : Fin r → Bool) : Finset (Fin r) :=
  Finset.univ.filter fun a ↦ x a = true

/-- Convert `Finset (Fin r)` to `Fin r → Bool` via indicator. -/
def soOddFinsetToBool {r : ℕ} (s : Finset (Fin r)) : Fin r → Bool :=
  fun a ↦ decide (a ∈ s)

/-- Equivalence between `Fin r → Bool` and `Finset (Fin r)`. -/
def soOddBoolEquivFinset (r : ℕ) : (Fin r → Bool) ≃ Finset (Fin r) where
  toFun := soOddBoolToFinset
  invFun := soOddFinsetToBool
  left_inv x := by funext a; simp [soOddBoolToFinset, soOddFinsetToBool]
  right_inv s := by ext a; simp [soOddBoolToFinset, soOddFinsetToBool]

private lemma mem_boolToFinset {r : ℕ} (x : Fin r → Bool) (a : Fin r) :
    a ∈ soOddBoolToFinset x ↔ x a = true := by
  simp [soOddBoolToFinset]

private lemma boolToFinset_spinorSwap {r : ℕ} (i : Fin r) (hi : i.1 + 1 < r)
    (x : Fin r → Bool) (h0 : x i = false) (h1 : x ⟨i.1 + 1, hi⟩ = true) :
    soOddBoolToFinset (spinorSwap r i hi x) =
      insert i ((soOddBoolToFinset x).erase ⟨i.1 + 1, hi⟩) := by
  ext a
  simp only [mem_boolToFinset, Finset.mem_insert, Finset.mem_erase, spinorSwap_apply]
  by_cases ha0 : a = i
  · subst ha0; simp [h0]
  · by_cases ha1 : a = ⟨i.1 + 1, hi⟩
    · have hne : (⟨i.1 + 1, hi⟩ : Fin r) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      subst ha1
      simp [hne, h1]
    · have hne0 : a.1 ≠ i.1 := fun h ↦ ha0 (Fin.ext h)
      have hne1 : a.1 ≠ i.1 + 1 := fun h ↦ ha1 (Fin.ext h)
      simp [ha0, ha1, hne0, hne1]

private lemma boolToFinset_spinorSwap_rev {r : ℕ} (i : Fin r) (hi : i.1 + 1 < r)
    (x : Fin r → Bool) (h0 : x i = true) (h1 : x ⟨i.1 + 1, hi⟩ = false) :
    soOddBoolToFinset (spinorSwap r i hi x) =
      insert ⟨i.1 + 1, hi⟩ ((soOddBoolToFinset x).erase i) := by
  ext a
  simp only [mem_boolToFinset, Finset.mem_insert, Finset.mem_erase, spinorSwap_apply]
  by_cases ha0 : a = i
  · have hne : i ≠ ⟨i.1 + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [ha0]
    simp [hne, h0]
  · by_cases ha1 : a = ⟨i.1 + 1, hi⟩
    · subst ha1; simp [h1]
    · have hne0 : a.1 ≠ i.1 := fun h ↦ ha0 (Fin.ext h)
      have hne1 : a.1 ≠ i.1 + 1 := fun h ↦ ha1 (Fin.ext h)
      simp [ha0, ha1, hne0, hne1]

private lemma boolToFinset_spinorFlip_false {r : ℕ} (i : Fin r) (x : Fin r → Bool)
    (h0 : x i = false) :
    soOddBoolToFinset (spinorFlip r i x) = insert i (soOddBoolToFinset x) := by
  ext a
  simp only [mem_boolToFinset, Finset.mem_insert, spinorFlip_apply]
  by_cases ha : a = i
  · subst ha; simp [h0]
  · simp [ha]

private lemma boolToFinset_spinorFlip_true {r : ℕ} (i : Fin r) (x : Fin r → Bool)
    (h1 : x i = true) :
    soOddBoolToFinset (spinorFlip r i x) = (soOddBoolToFinset x).erase i := by
  ext a
  simp only [mem_boolToFinset, Finset.mem_erase, spinorFlip_apply]
  by_cases ha : a = i
  · subst ha; simp [h1]
  · simp [ha]

/-- Doubled weight `w : Fin (m + 1) → ℤ` mapped to `Module.Dual ℂ (SoOddTypeBCartan m)` via
`w / 2`. -/
noncomputable def soOddDoubledWeightToDual (m : ℕ) :
    (Fin (m + 1) → ℤ) →+ Module.Dual ℂ (SoOddTypeBCartan m) where
  toFun w := TauCeti.typeBWeightEquiv (fun a ↦ (w a : ℂ) / 2)
  map_zero' := by
    have h : (fun a : Fin (m + 1) ↦ ((0 : Fin (m + 1) → ℤ) a : ℂ) / 2) = 0 := by
      funext a; simp
    rw [h, map_zero]
  map_add' u v := by
    have h : (fun a : Fin (m + 1) ↦ ((u + v) a : ℂ) / 2) =
        (fun a ↦ (u a : ℂ) / 2) + (fun a ↦ (v a : ℂ) / 2) := by
      funext a; simp [add_div]
    rw [h, map_add]

@[simp]
lemma soOddDoubledWeightToDual_apply (m : ℕ) (w : Fin (m + 1) → ℤ) :
    soOddDoubledWeightToDual m w = TauCeti.typeBWeightEquiv (fun a ↦ (w a : ℂ) / 2) := rfl

lemma soOddDoubledWeightToDual_injective (m : ℕ) :
    Function.Injective (soOddDoubledWeightToDual m) := by
  intro u v huv
  have h1 := TauCeti.typeBWeightEquiv.injective huv
  funext a
  have ha := congrFun h1 a
  have ha2 : (u a : ℂ) = (v a : ℂ) := by
    have := congrArg (· * (2 : ℂ)) ha
    simpa [div_mul_cancel₀] using this
  exact_mod_cast ha2

private lemma soOddDoubledWeightToDual_spinorWt (m : ℕ) (x : Fin (m + 1) → Bool) :
    soOddDoubledWeightToDual m (spinorWt (m + 1) x) =
      TauCeti.typeBWeightEquiv (TauCeti.spinWeight ℂ (soOddBoolToFinset x)) := by
  rw [soOddDoubledWeightToDual_apply]
  congr 1
  funext a
  simp only [spinorWt_apply, TauCeti.spinWeight_apply, mem_boolToFinset]
  cases x a <;> simp [invOf_eq_inv, div_eq_mul_inv]

/-- One-dimensional trivial `SoOddTypeBLie m`-module structure on `ℂ`. -/
def SoOddTrivialLieMod : Type := ℂ

instance instOddU1 : AddCommGroup SoOddTrivialLieMod := inferInstanceAs (AddCommGroup ℂ)

instance instOddU2 : Module ℂ SoOddTrivialLieMod := inferInstanceAs (Module ℂ ℂ)

instance instOddU3 :
    FiniteDimensional ℂ SoOddTrivialLieMod := inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- Linear equivalence identifying `SoOddTrivialLieMod` with `ℂ`. -/
def soOddTrivialLieModEquiv : SoOddTrivialLieMod ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ

instance instOddU4 (m : ℕ) : LieRingModule (SoOddTypeBLie m) SoOddTrivialLieMod where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := by simp

instance instOddU5 (m : ℕ) : LieModule ℂ (SoOddTypeBLie m) SoOddTrivialLieMod where
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

@[simp]
lemma soOddTrivialLieMod_bracket (m : ℕ) (g : SoOddTypeBLie m) (x : SoOddTrivialLieMod) :
    ⁅g, x⁆ = 0 := rfl

/-- Wrapper type carrying the exterior spin `LieModule ℂ (SoOddTypeBLie m)` structure. -/
def SoOddSpinExtMod (m : ℕ) : Type := SoOddTypeBExt m

noncomputable instance instOddU6 (m : ℕ) : AddCommGroup (SoOddSpinExtMod m) :=
  inferInstanceAs (AddCommGroup (SoOddTypeBExt m))

noncomputable instance instOddU7 (m : ℕ) : Module ℂ (SoOddSpinExtMod m) :=
  inferInstanceAs (Module ℂ (SoOddTypeBExt m))

noncomputable instance instOddU8 (m : ℕ) : FiniteDimensional ℂ (SoOddSpinExtMod m) := by
  change FiniteDimensional ℂ (SoOddTypeBExt m)
  exact Module.Finite.of_basis (TauCeti.splitOddBasis ℂ (m + 1)).ExteriorAlgebra

noncomputable instance instOddU9 (m : ℕ) : LieRingModule (SoOddTypeBLie m) (SoOddSpinExtMod m) :=
  LieRingModule.compLieHom (SoOddTypeBExt m) (soOddTypeBSpinRep m)

noncomputable instance instOddU10 (m : ℕ) : LieModule ℂ (SoOddTypeBLie m) (SoOddSpinExtMod m) :=
  LieModule.compLieHom (SoOddTypeBExt m) (soOddTypeBSpinRep m)

/-- Linear equivalence identifying `SoOddTypeBExt m` with `SoOddSpinExtMod m`. -/
noncomputable def soOddSpinExtEquiv (m : ℕ) : SoOddTypeBExt m ≃ₗ[ℂ] SoOddSpinExtMod m :=
  LinearEquiv.refl ℂ (SoOddTypeBExt m)

private lemma soOddSpinExtEquiv_bracket (m : ℕ) (g : SoOddTypeBLie m) (v : SoOddTypeBExt m) :
    ⁅g, soOddSpinExtEquiv m v⁆ = soOddSpinExtEquiv m (soOddTypeBSpinRep m g v) := rfl

/-- Bundled finite-dimensional `SoOddTypeBLie m`-module used to build inductive tensor powers
without mutual instance recursion. -/
structure SoOddLieModBundle (m : ℕ) where
  /-- Underlying carrier type. -/
  Carrier : Type
  /-- Additive group instance. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- Complex vector space instance. -/
  [module : Module ℂ Carrier]
  /-- Lie ring module instance. -/
  [lieRingModule : LieRingModule (SoOddTypeBLie m) Carrier]
  /-- Lie module instance. -/
  [lieModule : LieModule ℂ (SoOddTypeBLie m) Carrier]
  /-- Finite-dimensionality instance. -/
  [finiteDimensional : FiniteDimensional ℂ Carrier]

/-- Recursive bundle for the `n`-fold Lie-module tensor power of `SoOddSpinExtMod m`. -/
noncomputable def soOddSpinPowBundle (m : ℕ) : ℕ → SoOddLieModBundle m
  | 0 => { Carrier := SoOddTrivialLieMod }
  | n + 1 =>
      let d := soOddSpinPowBundle m n
      let _ := d.addCommGroup
      let _ := d.module
      let _ := d.lieRingModule
      let _ := d.lieModule
      let _ := d.finiteDimensional
      { Carrier := TensorProduct ℂ d.Carrier (SoOddSpinExtMod m) }

/-- Inductive `n`-fold Lie-module tensor power of `SoOddSpinExtMod m`. -/
abbrev SoOddSpinPowCarrier (m n : ℕ) : Type :=
  (soOddSpinPowBundle m n).Carrier

noncomputable instance instOddU11 (m n : ℕ) : AddCommGroup (SoOddSpinPowCarrier m n) :=
  (soOddSpinPowBundle m n).addCommGroup

noncomputable instance instOddU12 (m n : ℕ) : Module ℂ (SoOddSpinPowCarrier m n) :=
  (soOddSpinPowBundle m n).module

noncomputable instance instOddU13 (m n :
    ℕ) : LieRingModule (SoOddTypeBLie m) (SoOddSpinPowCarrier m n) :=
  (soOddSpinPowBundle m n).lieRingModule

noncomputable instance instOddU14 (m n :
    ℕ) : LieModule ℂ (SoOddTypeBLie m) (SoOddSpinPowCarrier m n) :=
  (soOddSpinPowBundle m n).lieModule

noncomputable instance instOddU15 (m n : ℕ) : FiniteDimensional ℂ (SoOddSpinPowCarrier m n) :=
  (soOddSpinPowBundle m n).finiteDimensional

/-- Linear equivalence from `((Fin (m + 1) → Bool) → ℂ)` to `SoOddTypeBExt m`. -/
noncomputable def soOddSpinorToExtRaw (m : ℕ) :
    ((Fin (m + 1) → Bool) → ℂ) ≃ₗ[ℂ] SoOddTypeBExt m :=
  (Pi.basisFun ℂ (Fin (m + 1) → Bool)).equiv
    ((TauCeti.splitOddBasis ℂ (m + 1)).ExteriorAlgebra) (soOddBoolEquivFinset (m + 1))

/-- Linear equivalence from `((Fin (m + 1) → Bool) → ℂ)` to `SoOddSpinExtMod m`. -/
noncomputable def soOddSpinorToExtEquiv (m : ℕ) :
    ((Fin (m + 1) → Bool) → ℂ) ≃ₗ[ℂ] SoOddSpinExtMod m :=
  (soOddSpinorToExtRaw m).trans (soOddSpinExtEquiv m)

private lemma soOddSpinorToExtRaw_single (m : ℕ) (x : Fin (m + 1) → Bool) :
    soOddSpinorToExtRaw m (Pi.single x (1 : ℂ)) =
      (TauCeti.splitOddBasis ℂ (m + 1)).ExteriorAlgebra (soOddBoolToFinset x) := by
  have hsingle : Pi.single x (1 : ℂ) = Pi.basisFun ℂ (Fin (m + 1) → Bool) x := by
    ext y; simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [hsingle, soOddSpinorToExtRaw, Module.Basis.equiv_apply]
  rfl

private lemma soOddSpinRep_e_last (m : ℕ) (v : SoOddTypeBExt m) :
    soOddTypeBSpinRep m ((soOddTypeBBasis m).e (Fin.last m)) v =
      ExteriorAlgebra.ι ℂ (TauCeti.splitOddBasis ℂ (m + 1) (Fin.last m)) *
        CliffordAlgebra.involute v := by
  have hrep : soOddTypeBSpinRep m ((soOddTypeBBasis m).e (Fin.last m)) v =
      (TauCeti.splitOddPolarization ℂ (m + 1)).typeBSpinRep
        (TauCeti.splitOddBasis ℂ (m + 1)) (TauCeti.splitOddRemainderOne ℂ (m + 1))
        (TauCeti.splitOddForm_remainderOne ℂ (m + 1))
        (UniversalEnvelopingAlgebra.ι ℂ ((soOddTypeBBasis m).e (Fin.last m))) v := by
    rw [UniversalEnvelopingAlgebra.ι_apply,
      TauCeti.SpinPolarizationData.typeBSpinRep_ι,
      ← TauCeti.SpinPolarizationData.typeBSpinLieRep_apply]
    rfl
  rw [hrep]
  simp only [TauCeti.typeBLieBasis_e, TauCeti.typeBSimpleRootGenerator_last]
  have h := TauCeti.SpinPolarizationData.typeBSpinRep_shortRootGenerator_apply
    (TauCeti.splitOddPolarization ℂ (m + 1)) (TauCeti.splitOddBasis ℂ (m + 1))
    (TauCeti.splitOddRemainderOne ℂ (m + 1)) (TauCeti.splitOddForm_remainderOne ℂ (m + 1))
    (Fin.last m) v
  simpa only [TauCeti.splitOddPolarization_lineCoordinate_remainderOne, one_smul] using h

private lemma soOddSpinRep_e_castSucc (m : ℕ) (j : Fin m) (v : SoOddTypeBExt m) :
    soOddTypeBSpinRep m ((soOddTypeBBasis m).e j.castSucc) v =
      ExteriorAlgebra.ι ℂ (TauCeti.splitOddBasis ℂ (m + 1) j.castSucc) *
        CliffordAlgebra.contractLeft ((TauCeti.splitOddBasis ℂ (m + 1)).coord j.succ) v := by
  have hrep : soOddTypeBSpinRep m ((soOddTypeBBasis m).e j.castSucc) v =
      (TauCeti.splitOddPolarization ℂ (m + 1)).typeBSpinRep
        (TauCeti.splitOddBasis ℂ (m + 1)) (TauCeti.splitOddRemainderOne ℂ (m + 1))
        (TauCeti.splitOddForm_remainderOne ℂ (m + 1))
        (UniversalEnvelopingAlgebra.ι ℂ ((soOddTypeBBasis m).e j.castSucc)) v := by
    rw [UniversalEnvelopingAlgebra.ι_apply,
      TauCeti.SpinPolarizationData.typeBSpinRep_ι,
      ← TauCeti.SpinPolarizationData.typeBSpinLieRep_apply]
    rfl
  rw [hrep]
  simp only [TauCeti.typeBLieBasis_e, TauCeti.typeBSimpleRootGenerator_castSucc]
  exact TauCeti.SpinPolarizationData.typeBSpinRep_differenceRootGenerator_apply _ _ _ _ _ _ _ v

private lemma soOddSpinRep_f_last (m : ℕ) (v : SoOddTypeBExt m) :
    soOddTypeBSpinRep m ((soOddTypeBBasis m).f (Fin.last m)) v =
      CliffordAlgebra.involute
        (CliffordAlgebra.contractLeft
          ((TauCeti.splitOddBasis ℂ (m + 1)).coord (Fin.last m)) v) := by
  have hrep : soOddTypeBSpinRep m ((soOddTypeBBasis m).f (Fin.last m)) v =
      (TauCeti.splitOddPolarization ℂ (m + 1)).typeBSpinRep
        (TauCeti.splitOddBasis ℂ (m + 1)) (TauCeti.splitOddRemainderOne ℂ (m + 1))
        (TauCeti.splitOddForm_remainderOne ℂ (m + 1))
        (UniversalEnvelopingAlgebra.ι ℂ ((soOddTypeBBasis m).f (Fin.last m))) v := by
    rw [UniversalEnvelopingAlgebra.ι_apply,
      TauCeti.SpinPolarizationData.typeBSpinRep_ι,
      ← TauCeti.SpinPolarizationData.typeBSpinLieRep_apply]
    rfl
  rw [hrep]
  simp only [TauCeti.typeBLieBasis_f, TauCeti.typeBSimpleNegativeRootGenerator_last]
  have h := TauCeti.SpinPolarizationData.typeBSpinRep_shortNegativeRootGenerator_apply
    (TauCeti.splitOddPolarization ℂ (m + 1)) (TauCeti.splitOddBasis ℂ (m + 1))
    (TauCeti.splitOddRemainderOne ℂ (m + 1)) (TauCeti.splitOddForm_remainderOne ℂ (m + 1))
    (Fin.last m) v
  simpa only [TauCeti.splitOddPolarization_lineCoordinate_remainderOne, one_smul] using h

private lemma soOddSpinRep_f_castSucc (m : ℕ) (j : Fin m) (v : SoOddTypeBExt m) :
    soOddTypeBSpinRep m ((soOddTypeBBasis m).f j.castSucc) v =
      ExteriorAlgebra.ι ℂ (TauCeti.splitOddBasis ℂ (m + 1) j.succ) *
        CliffordAlgebra.contractLeft ((TauCeti.splitOddBasis ℂ (m + 1)).coord j.castSucc) v := by
  have hrep : soOddTypeBSpinRep m ((soOddTypeBBasis m).f j.castSucc) v =
      (TauCeti.splitOddPolarization ℂ (m + 1)).typeBSpinRep
        (TauCeti.splitOddBasis ℂ (m + 1)) (TauCeti.splitOddRemainderOne ℂ (m + 1))
        (TauCeti.splitOddForm_remainderOne ℂ (m + 1))
        (UniversalEnvelopingAlgebra.ι ℂ ((soOddTypeBBasis m).f j.castSucc)) v := by
    rw [UniversalEnvelopingAlgebra.ι_apply,
      TauCeti.SpinPolarizationData.typeBSpinRep_ι,
      ← TauCeti.SpinPolarizationData.typeBSpinLieRep_apply]
    rfl
  rw [hrep]
  simp only [TauCeti.typeBLieBasis_f, TauCeti.typeBSimpleNegativeRootGenerator_castSucc]
  exact TauCeti.SpinPolarizationData.typeBSpinRep_differenceRootGenerator_apply _ _ _ _ _ _ _ v

private lemma ext_create_contract_up {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (bas : Module.Basis (Fin (m + 1)) ℂ W) (j : Fin m) (s : Finset (Fin (m + 1))) :
    ExteriorAlgebra.ι ℂ (bas j.castSucc) *
        CliffordAlgebra.contractLeft (bas.coord j.succ) (bas.ExteriorAlgebra s) =
      if j.succ ∈ s ∧ j.castSucc ∉ s then
        bas.ExteriorAlgebra (insert j.castSucc (s.erase j.succ))
      else 0 := by
  rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  by_cases hm1 : j.succ ∈ s
  · simp only [hm1, true_and, ↓reduceIte, mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
    by_cases hm0 : j.castSucc ∈ s
    · have hme : j.castSucc ∈ s.erase j.succ :=
        Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne, hm0⟩
      simp [hme, hm0]
    · have hme : j.castSucc ∉ s.erase j.succ := fun h ↦ hm0 (Finset.mem_of_mem_erase h)
      simp only [hme, hm0, not_false_eq_true, ↓reduceIte,
        TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hfilt : (insert j.castSucc (s.erase j.succ)).filter (fun a ↦ a < j.castSucc) =
          s.filter (fun a ↦ a < j.succ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, ha⟩, hlt'⟩
          · exact (lt_irrefl _ hlt').elim
          · exact ⟨ha, lt_trans hlt' Fin.castSucc_lt_succ⟩
        · rintro ⟨ha, hlt'⟩
          have hne1 : a ≠ j.succ := ne_of_lt hlt'
          have hne0 : a ≠ j.castSucc := fun heq ↦ hm0 (heq ▸ ha)
          have hlt0 : a < j.castSucc := by
            rw [Fin.lt_def] at hlt' ⊢
            have hne0' : a.1 ≠ j.1 := fun h ↦ hne0 (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_castSucc] at hlt' ⊢
            omega
          exact ⟨Or.inr ⟨hne1, ha⟩, hlt0⟩
      have hsq : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := rfl
      rw [hfilt, smul_smul, ← mul_pow, hsq, one_pow, one_smul]
  · simp [hm1]

private lemma ext_create_contract_down {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (bas : Module.Basis (Fin (m + 1)) ℂ W) (j : Fin m) (s : Finset (Fin (m + 1))) :
    ExteriorAlgebra.ι ℂ (bas j.succ) *
        CliffordAlgebra.contractLeft (bas.coord j.castSucc) (bas.ExteriorAlgebra s) =
      if j.castSucc ∈ s ∧ j.succ ∉ s then
        bas.ExteriorAlgebra (insert j.succ (s.erase j.castSucc))
      else 0 := by
  rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  by_cases hm0 : j.castSucc ∈ s
  · simp only [hm0, true_and, ↓reduceIte, mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
    by_cases hm1 : j.succ ∈ s
    · have hme : j.succ ∈ s.erase j.castSucc :=
        Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne', hm1⟩
      simp [hme, hm1]
    · have hme : j.succ ∉ s.erase j.castSucc := fun h ↦ hm1 (Finset.mem_of_mem_erase h)
      simp only [hme, hm1, not_false_eq_true, ↓reduceIte,
        TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hfilt : (insert j.succ (s.erase j.castSucc)).filter (fun a ↦ a < j.succ) =
          s.filter (fun a ↦ a < j.castSucc) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne0, ha⟩, hlt'⟩
          · exact (lt_irrefl _ hlt').elim
          · refine ⟨ha, ?_⟩
            rw [Fin.lt_def] at hlt' ⊢
            have hne0' : a.1 ≠ j.1 := fun h ↦ hne0 (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_castSucc] at hlt' ⊢
            omega
        · rintro ⟨ha, hlt'⟩
          exact ⟨Or.inr ⟨ne_of_lt hlt', ha⟩, lt_trans hlt' Fin.castSucc_lt_succ⟩
      have hsq : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := rfl
      rw [hfilt, smul_smul, ← mul_pow, hsq, one_pow, one_smul]
  · simp [hm0]

private lemma soOddSpinorToExtRaw_e_single (m : ℕ) (i : Fin (m + 1)) (x : Fin (m + 1) → Bool) :
    soOddTypeBSpinRep m ((soOddTypeBBasis m).e i) (soOddSpinorToExtRaw m (Pi.single x 1)) =
      soOddSpinorToExtRaw m (spinorE (m + 1) ℂ i *ᵥ Pi.single x 1) := by
  rw [soOddSpinorToExtRaw_single]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hnotlt : ¬ (Fin.last m).1 + 1 < m + 1 := by simp
    rw [soOddSpinRep_e_last, TauCeti.ExteriorAlgebra.involute_basis, mul_smul_comm,
      TauCeti.ExteriorAlgebra.ι_mul_basis]
    have hmv : spinorE (m + 1) ℂ (Fin.last m) *ᵥ Pi.single x (1 : ℂ) =
        if x (Fin.last m) = false then Pi.single (spinorFlip (m + 1) (Fin.last m) x) 1 else 0 := by
      ext y
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        MulOpposite.op_one, one_smul, spinorE_apply_last _ _ _ hnotlt]
      by_cases hx : x (Fin.last m) = false <;>
        by_cases hy : y = spinorFlip (m + 1) (Fin.last m) x <;>
        simp [hx, hy]
    rw [hmv]
    by_cases hx : x (Fin.last m) = false
    · have hmem : Fin.last m ∉ soOddBoolToFinset x := by simp [mem_boolToFinset, hx]
      simp only [hmem, ↓reduceIte, hx]
      rw [soOddSpinorToExtRaw_single, boolToFinset_spinorFlip_false _ _ hx,
        TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hfilt : (insert (Fin.last m) (soOddBoolToFinset x)).filter (fun a ↦ a < Fin.last m) =
          soOddBoolToFinset x := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | ha, hlt⟩
          · exact (lt_irrefl _ hlt).elim
          · exact ha
        · intro ha
          refine ⟨Or.inr ha, ?_⟩
          have hne : a ≠ Fin.last m := fun h ↦ hmem (h ▸ ha)
          exact Fin.lt_last_iff_ne_last.mpr hne
      rw [hfilt, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, Units.val_pow_eq_pow_val]
      have hsign : (-1 : ℂ) ^ (soOddBoolToFinset x).card *
          ((((-1 : ℤˣ) : ℤ) ^ (soOddBoolToFinset x).card : ℤ) : ℂ) = 1 := by
        push_cast
        rw [← mul_pow]
        norm_num
      rw [hsign, one_smul]
    · have hmem : Fin.last m ∈ soOddBoolToFinset x := by
        rw [mem_boolToFinset]; cases h : x (Fin.last m) <;> simp [h] at hx ⊢
      simp [hmem, hx]
  · have hlt : j.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    have hsucc : (⟨j.castSucc.1 + 1, hlt⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
    rw [soOddSpinRep_e_castSucc, ext_create_contract_up]
    have hmv : spinorE (m + 1) ℂ j.castSucc *ᵥ Pi.single x (1 : ℂ) =
        if x j.castSucc = false ∧ x j.succ = true then
          Pi.single (spinorSwap (m + 1) j.castSucc hlt x) 1 else 0 := by
      ext y
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        MulOpposite.op_one, one_smul, spinorE_apply_lt _ _ _ hlt, hsucc]
      by_cases h1 : x j.castSucc = false ∧ x j.succ = true <;>
        by_cases hy : y = spinorSwap (m + 1) j.castSucc hlt x <;>
        simp [h1, hy]
    rw [hmv]
    by_cases h : x j.castSucc = false ∧ x j.succ = true
    · have hcond : j.succ ∈ soOddBoolToFinset x ∧ j.castSucc ∉ soOddBoolToFinset x := by
        simp [mem_boolToFinset, h.1, h.2]
      simp only [hcond.1, hcond.2, h.1, h.2, and_self, not_false_eq_true, ↓reduceIte,
        soOddSpinorToExtRaw_single]
      rw [boolToFinset_spinorSwap _ hlt x h.1 (hsucc.symm ▸ h.2), hsucc]
    · have hcond : ¬(j.succ ∈ soOddBoolToFinset x ∧ j.castSucc ∉ soOddBoolToFinset x) := by
        simp only [mem_boolToFinset, Bool.not_eq_true]
        exact fun ⟨h1, h0⟩ ↦ h ⟨h0, h1⟩
      simp [hcond, h]

private lemma soOddSpinorToExtRaw_f_single (m : ℕ) (i : Fin (m + 1)) (x : Fin (m + 1) → Bool) :
    soOddTypeBSpinRep m ((soOddTypeBBasis m).f i) (soOddSpinorToExtRaw m (Pi.single x 1)) =
      soOddSpinorToExtRaw m (spinorF (m + 1) ℂ i *ᵥ Pi.single x 1) := by
  rw [soOddSpinorToExtRaw_single]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hnotlt : ¬ (Fin.last m).1 + 1 < m + 1 := by simp
    rw [soOddSpinRep_f_last, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
    have hmv : spinorF (m + 1) ℂ (Fin.last m) *ᵥ Pi.single x (1 : ℂ) =
        if x (Fin.last m) = true then Pi.single (spinorFlip (m + 1) (Fin.last m) x) 1 else 0 := by
      ext y
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        MulOpposite.op_one, one_smul, spinorF_apply_last _ _ _ hnotlt]
      by_cases hx : x (Fin.last m) = true <;>
        by_cases hy : y = spinorFlip (m + 1) (Fin.last m) x <;>
        simp [hx, hy]
    rw [hmv]
    by_cases hx : x (Fin.last m) = true
    · have hmem : Fin.last m ∈ soOddBoolToFinset x := (mem_boolToFinset x (Fin.last m)).mpr hx
      simp only [hmem, ↓reduceIte, hx]
      rw [Units.smul_def, map_zsmul, TauCeti.ExteriorAlgebra.involute_basis,
        soOddSpinorToExtRaw_single, boolToFinset_spinorFlip_true _ _ hx,
        TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hfilt : (soOddBoolToFinset x).filter (fun a ↦ a < Fin.last m) =
          (soOddBoolToFinset x).erase (Fin.last m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨ha, hlt⟩; exact ⟨ne_of_lt hlt, ha⟩
        · rintro ⟨hne, ha⟩; exact ⟨ha, Fin.lt_last_iff_ne_last.mpr hne⟩
      rw [hfilt, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, Units.val_pow_eq_pow_val]
      have hsign : ((((-1 : ℤˣ) : ℤ) ^ ((soOddBoolToFinset x).erase (Fin.last m)).card : ℤ) : ℂ) *
          (-1 : ℂ) ^ ((soOddBoolToFinset x).erase (Fin.last m)).card = 1 := by
        push_cast
        rw [← mul_pow]
        norm_num
      rw [hsign, one_smul]
    · have hmem : Fin.last m ∉ soOddBoolToFinset x := by simp [mem_boolToFinset, hx]
      simp [hmem, hx]
  · have hlt : j.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    have hsucc : (⟨j.castSucc.1 + 1, hlt⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
    rw [soOddSpinRep_f_castSucc, ext_create_contract_down]
    have hmv : spinorF (m + 1) ℂ j.castSucc *ᵥ Pi.single x (1 : ℂ) =
        if x j.castSucc = true ∧ x j.succ = false then
          Pi.single (spinorSwap (m + 1) j.castSucc hlt x) 1 else 0 := by
      ext y
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        MulOpposite.op_one, one_smul, spinorF_apply_lt _ _ _ hlt, hsucc]
      by_cases h1 : x j.castSucc = true ∧ x j.succ = false <;>
        by_cases hy : y = spinorSwap (m + 1) j.castSucc hlt x <;>
        simp [h1, hy]
    rw [hmv]
    by_cases h : x j.castSucc = true ∧ x j.succ = false
    · have hcond : j.castSucc ∈ soOddBoolToFinset x ∧ j.succ ∉ soOddBoolToFinset x := by
        simp [mem_boolToFinset, h.1, h.2]
      simp only [hcond.1, hcond.2, h.1, h.2, and_self, not_false_eq_true, ↓reduceIte,
        soOddSpinorToExtRaw_single]
      rw [boolToFinset_spinorSwap_rev _ hlt x h.1 (hsucc.symm ▸ h.2), hsucc]
    · have hcond : ¬(j.castSucc ∈ soOddBoolToFinset x ∧ j.succ ∉ soOddBoolToFinset x) := by
        simp only [mem_boolToFinset, Bool.not_eq_true]
        exact fun ⟨h0, h1⟩ ↦ h ⟨h0, h1⟩
      simp [hcond, h]

/-- Basis-level linear equivalence identifying `((Fin n → Fin (m + 1) → Bool) → ℂ)` with
`SoOddSpinPowCarrier m n`. -/
noncomputable def soOddSpinPowToCarrier (m : ℕ) :
    ∀ n, ((Fin n → Fin (m + 1) → Bool) → ℂ) ≃ₗ[ℂ] SoOddSpinPowCarrier m n
  | 0 =>
      { toFun := fun v ↦ soOddTrivialLieModEquiv.symm (v Fin.elim0)
        invFun := fun c _ ↦ soOddTrivialLieModEquiv c
        left_inv := fun v ↦ by ext f; exact congrArg v (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | n + 1 =>
      let eSnoc : ((Fin (n + 1) → Fin (m + 1) → Bool) → ℂ) ≃ₗ[ℂ]
          (((Fin n → Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) → ℂ) :=
        LinearEquiv.funCongrLeft ℂ ℂ (finSnocEquiv n (Fin (m + 1) → Bool)).symm
      let eProd : (((Fin n → Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) → ℂ) ≃ₗ[ℂ]
          TensorProduct ℂ ((Fin n → Fin (m + 1) → Bool) → ℂ) ((Fin (m + 1) → Bool) → ℂ) :=
        (Pi.basisFun ℂ _).equiv
          ((Pi.basisFun ℂ (Fin n → Fin (m + 1) → Bool)).tensorProduct
            (Pi.basisFun ℂ (Fin (m + 1) → Bool))) (Equiv.refl _)
      eSnoc.trans <| eProd.trans <|
        TensorProduct.congr (soOddSpinPowToCarrier m n) (soOddSpinorToExtEquiv m)

private lemma soOddSpinPowToCarrier_succ_single (m n : ℕ)
    (xv : Fin n → Fin (m + 1) → Bool) (xb : Fin (m + 1) → Bool) :
    soOddSpinPowToCarrier m (n + 1) (Pi.single (Fin.snoc xv xb) (1 : ℂ)) =
      (soOddSpinPowToCarrier m n (Pi.single xv 1)) ⊗ₜ[ℂ]
        (soOddSpinorToExtEquiv m (Pi.single xb 1)) := by
  let eSnoc := LinearEquiv.funCongrLeft ℂ ℂ (finSnocEquiv n (Fin (m + 1) → Bool)).symm
  let eProd := (Pi.basisFun ℂ ((Fin n → Fin (m + 1) → Bool) × (Fin (m + 1) → Bool))).equiv
    ((Pi.basisFun ℂ (Fin n → Fin (m + 1) → Bool)).tensorProduct
      (Pi.basisFun ℂ (Fin (m + 1) → Bool))) (Equiv.refl _)
  have hsnoc : eSnoc (Pi.single (Fin.snoc xv xb) (1 : ℂ)) = Pi.single (xv, xb) (1 : ℂ) := by
    ext ⟨yv, yb⟩
    change (Pi.single (M := fun _ ↦ ℂ) (Fin.snoc xv xb) 1)
      (Fin.snoc (α := fun _ ↦ Fin (m + 1) → Bool) yv yb) = _
    simp only [Pi.single_apply]
    have hiff : (Fin.snoc (α := fun _ ↦ Fin (m + 1) → Bool) yv yb) = Fin.snoc xv xb ↔
        (yv, yb) = (xv, xb) := by
      simp
    simp [hiff]
  have hsingle : Pi.single (xv, xb) (1 : ℂ) =
      Pi.basisFun ℂ ((Fin n → Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) (xv, xb) := by
    ext y; simp [Pi.basisFun_apply, Pi.single_apply]
  have hxv : Pi.basisFun ℂ (Fin n → Fin (m + 1) → Bool) xv = Pi.single xv (1 : ℂ) := by
    ext y; simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hxb : Pi.basisFun ℂ (Fin (m + 1) → Bool) xb = Pi.single xb (1 : ℂ) := by
    ext y; simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have heq : soOddSpinPowToCarrier m (n + 1) (Pi.single (Fin.snoc xv xb) (1 : ℂ)) =
      TensorProduct.congr (soOddSpinPowToCarrier m n) (soOddSpinorToExtEquiv m)
        (eProd (eSnoc (Pi.single (Fin.snoc xv xb) (1 : ℂ)))) := rfl
  rw [heq, hsnoc, hsingle]
  simp only [eProd, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.tensorProduct_apply',
    TensorProduct.congr_tmul, hxv, hxb]
  rfl

private lemma soOddSpinPowToCarrier_succ_lie {m n : ℕ} (g : SoOddTypeBLie m)
    (xv : Fin n → Fin (m + 1) → Bool) (xb : Fin (m + 1) → Bool) :
    ⁅g, soOddSpinPowToCarrier m (n + 1) (Pi.single (Fin.snoc xv xb) 1)⁆ =
      (⁅g, soOddSpinPowToCarrier m n (Pi.single xv 1)⁆ ⊗ₜ[ℂ]
          soOddSpinorToExtEquiv m (Pi.single xb 1) +
        soOddSpinPowToCarrier m n (Pi.single xv 1) ⊗ₜ[ℂ]
          ⁅g, soOddSpinorToExtEquiv m (Pi.single xb 1)⁆ :
        TensorProduct ℂ (SoOddSpinPowCarrier m n) (SoOddSpinExtMod m)) := by
  have h1 := soOddSpinPowToCarrier_succ_single m n xv xb
  change ⁅g, (soOddSpinPowToCarrier m (n + 1) (Pi.single (Fin.snoc xv xb) 1) :
    TensorProduct ℂ (SoOddSpinPowCarrier m n) (SoOddSpinExtMod m))⁆ = _
  rw [h1]
  exact TensorProduct.LieModule.lie_tmul_right g _ _

private lemma tmul_smul_add_smul {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (c₁ c₂ : ℂ) (a : M) (b : N) :
    (c₁ • a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] (c₂ • b) = (c₁ + c₂) • (a ⊗ₜ[ℂ] b) := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]

lemma soOddSpinPowToCarrier_cartan_single (m : ℕ) :
    ∀ (n : ℕ) (A : SoOddTypeBCartan m) (x : Fin n → Fin (m + 1) → Bool),
      ⁅(A : SoOddTypeBLie m), soOddSpinPowToCarrier m n (Pi.single x 1)⁆ =
        soOddDoubledWeightToDual m ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).wt x) A •
          soOddSpinPowToCarrier m n (Pi.single x 1)
  | 0, A, x => by
      have hwt : (SoOddQMod.spinorPow (m + 1) ℂ 1 0).wt x = 0 := by
        funext a; simp [SoOddQMod.spinorPow_wt]
      rw [hwt, map_zero, LinearMap.zero_apply, zero_smul]
      exact soOddTrivialLieMod_bracket m (A : SoOddTypeBLie m) _
  | n + 1, A, x => by
      obtain ⟨xv, xb, rfl⟩ : ∃ xv xb, x = Fin.snoc xv xb :=
        ⟨fun j ↦ x j.castSucc, x (Fin.last n), ((finSnocEquiv n _).left_inv x).symm⟩
      rw [soOddSpinPowToCarrier_succ_lie, soOddSpinPowToCarrier_succ_single,
        soOddSpinPowToCarrier_cartan_single m n A xv]
      have hxb : ⁅(A : SoOddTypeBLie m), soOddSpinorToExtEquiv m (Pi.single xb 1)⁆ =
          soOddDoubledWeightToDual m (spinorWt (m + 1) xb) A •
            soOddSpinorToExtEquiv m (Pi.single xb 1) := by
        rw [soOddSpinorToExtEquiv, LinearEquiv.trans_apply, soOddSpinExtEquiv_bracket,
          ← map_smul]
        congr 1
        rw [soOddSpinorToExtRaw_single, soOddDoubledWeightToDual_spinorWt]
        exact (TauCeti.splitOddPolarization ℂ (m + 1)).typeBSpinLieRep_apply_cartan_exteriorBasis
          (TauCeti.splitOddBasis ℂ (m + 1)) (TauCeti.splitOddRemainderOne ℂ (m + 1))
          (TauCeti.splitOddForm_remainderOne ℂ (m + 1)) A (soOddBoolToFinset xb)
      rw [hxb]
      have hwt : (SoOddQMod.spinorPow (m + 1) ℂ 1 (n + 1)).wt (Fin.snoc xv xb) =
          (SoOddQMod.spinorPow (m + 1) ℂ 1 n).wt xv + spinorWt (m + 1) xb := by
        funext a
        rw [SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc]
        simp [SoOddQMod.spinorPow_wt]
      have hwt' : soOddDoubledWeightToDual m
            ((SoOddQMod.spinorPow (m + 1) ℂ 1 (n + 1)).wt (Fin.snoc xv xb)) A =
          soOddDoubledWeightToDual m ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).wt xv) A +
            soOddDoubledWeightToDual m (spinorWt (m + 1) xb) A := by
        rw [hwt]
        exact congrArg (fun f : Module.Dual ℂ (SoOddTypeBCartan m) ↦ f A)
          ((soOddDoubledWeightToDual m).map_add _ _)
      exact (tmul_smul_add_smul _ _ _ _).trans
        (congrArg (· • (soOddSpinPowToCarrier m n (Pi.single xv 1) ⊗ₜ[ℂ]
          soOddSpinorToExtEquiv m (Pi.single xb 1))) hwt'.symm)

private lemma soOddSpinPowToCarrier_ef_step {m n : ℕ}
    (g : SoOddTypeBLie m)
    (opN : Matrix (Fin n → Fin (m + 1) → Bool) (Fin n → Fin (m + 1) → Bool) ℂ)
    (op1 : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ)
    (opS : Matrix (Fin (n + 1) → Fin (m + 1) → Bool) (Fin (n + 1) → Fin (m + 1) → Bool) ℂ)
    (hN : ∀ v, ⁅g, soOddSpinPowToCarrier m n v⁆ = soOddSpinPowToCarrier m n (opN *ᵥ v))
    (h1 : ∀ xb, ⁅g, soOddSpinorToExtEquiv m (Pi.single xb 1)⁆ =
      soOddSpinorToExtEquiv m (op1 *ᵥ Pi.single xb 1))
    (hcop : ∀ xv xb yv yb,
      opS (Fin.snoc yv yb) (Fin.snoc xv xb) =
        opN yv xv * (if yb = xb then 1 else 0) + (if yv = xv then 1 else 0) * op1 yb xb)
    (v : (Fin (n + 1) → Fin (m + 1) → Bool) → ℂ) :
    ⁅g, soOddSpinPowToCarrier m (n + 1) v⁆ = soOddSpinPowToCarrier m (n + 1) (opS *ᵥ v) := by
  have hv_eq : v = ∑ x, v x • Pi.single x (1 : ℂ) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv_eq, map_sum, lie_sum, Matrix.mulVec_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, LieModule.lie_smul, Matrix.mulVec_smul, map_smul]
  congr 1
  obtain ⟨xv, xb, rfl⟩ : ∃ xv xb, x = Fin.snoc xv xb :=
    ⟨fun j ↦ x j.castSucc, x (Fin.last n), ((finSnocEquiv n _).left_inv x).symm⟩
  rw [soOddSpinPowToCarrier_succ_lie, hN, h1]
  have hmv1 : opN *ᵥ Pi.single xv (1 : ℂ) = ∑ yv, opN yv xv • Pi.single yv 1 := by
    ext yv; simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
  have hmv2 : op1 *ᵥ Pi.single xb (1 : ℂ) = ∑ yb, op1 yb xb • Pi.single yb 1 := by
    ext yb; simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
  have hmv3 : opS *ᵥ Pi.single (Fin.snoc xv xb) (1 : ℂ) =
      ∑ yv, opN yv xv • Pi.single (Fin.snoc yv xb) 1 +
      ∑ yb, op1 yb xb • Pi.single (Fin.snoc xv yb) 1 := by
    ext y
    obtain ⟨yv, yb, rfl⟩ : ∃ yv yb, y = Fin.snoc yv yb :=
      ⟨fun j ↦ y j.castSucc, y (Fin.last n), ((finSnocEquiv n _).left_inv y).symm⟩
    simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
      MulOpposite.op_one, one_smul, hcop]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have ha : (∑ yv' : Fin n → Fin (m + 1) → Bool, opN yv' xv *
        if Fin.snoc yv yb = Fin.snoc (α := fun _ ↦ Fin (m + 1) → Bool) yv' xb
        then (1 : ℂ) else 0) =
        opN yv xv * if yb = xb then 1 else 0 := by
      rw [Finset.sum_eq_single yv]
      · simp
      · intro yv' _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ yv)).elim
    have hb : (∑ yb' : Fin (m + 1) → Bool, op1 yb' xb *
        if Fin.snoc yv yb = Fin.snoc (α := fun _ ↦ Fin (m + 1) → Bool) xv yb'
        then (1 : ℂ) else 0) =
        (if yv = xv then 1 else 0) * op1 yb xb := by
      rw [Finset.sum_eq_single yb]
      · by_cases h : yv = xv <;> simp [h]
      · intro yb' _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ yb)).elim
    rw [ha, hb]
  rw [hmv1, hmv2, hmv3, map_add, map_sum, map_sum, map_sum, map_sum,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun yv _ ↦ ?_
    rw [map_smul, map_smul, ← TensorProduct.smul_tmul', soOddSpinPowToCarrier_succ_single]
    rfl
  · refine Finset.sum_congr rfl fun yb _ ↦ ?_
    rw [map_smul, map_smul, TensorProduct.tmul_smul, soOddSpinPowToCarrier_succ_single]
    rfl

lemma soOddSpinPowToCarrier_e (m : ℕ) :
    ∀ (n : ℕ) (i : Fin (m + 1)) (v : (Fin n → Fin (m + 1) → Bool) → ℂ),
      ⁅(soOddTypeBBasis m).e i, soOddSpinPowToCarrier m n v⁆ =
        soOddSpinPowToCarrier m n ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).eOp i *ᵥ v)
  | 0, i, v => by
      have hz : (SoOddQMod.spinorPow (m + 1) ℂ 1 0).eOp i *ᵥ v = 0 := by
        ext x; simp [Matrix.mulVec, dotProduct, SoOddQMod.spinorPow_zero_eOp]
      rw [hz, map_zero]
      exact soOddTrivialLieMod_bracket m _ _
  | n + 1, i, v =>
      soOddSpinPowToCarrier_ef_step
        ((soOddTypeBBasis m).e i)
        ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).eOp i)
        (spinorE (m + 1) ℂ i)
        ((SoOddQMod.spinorPow (m + 1) ℂ 1 (n + 1)).eOp i)
        (soOddSpinPowToCarrier_e m n i)
        (fun xb ↦ by
          rw [soOddSpinorToExtEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
            soOddSpinExtEquiv_bracket, soOddSpinorToExtRaw_e_single])
        (fun xv xb yv yb ↦ by
          rw [SoOddQMod.spinorPow_succ_eOp]
          simp [SoOddQMod.kOp_apply])
        v

lemma soOddSpinPowToCarrier_f (m : ℕ) :
    ∀ (n : ℕ) (i : Fin (m + 1)) (v : (Fin n → Fin (m + 1) → Bool) → ℂ),
      ⁅(soOddTypeBBasis m).f i, soOddSpinPowToCarrier m n v⁆ =
        soOddSpinPowToCarrier m n ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).fOp i *ᵥ v)
  | 0, i, v => by
      have hz : (SoOddQMod.spinorPow (m + 1) ℂ 1 0).fOp i *ᵥ v = 0 := by
        ext x; simp [Matrix.mulVec, dotProduct, SoOddQMod.spinorPow_zero_fOp]
      rw [hz, map_zero]
      exact soOddTrivialLieMod_bracket m _ _
  | n + 1, i, v =>
      soOddSpinPowToCarrier_ef_step
        ((soOddTypeBBasis m).f i)
        ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).fOp i)
        (spinorF (m + 1) ℂ i)
        ((SoOddQMod.spinorPow (m + 1) ℂ 1 (n + 1)).fOp i)
        (soOddSpinPowToCarrier_f m n i)
        (fun xb ↦ by
          rw [soOddSpinorToExtEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
            soOddSpinExtEquiv_bracket, soOddSpinorToExtRaw_f_single])
        (fun xv xb yv yb ↦ by
          rw [SoOddQMod.spinorPow_succ_fOp]
          simp [SoOddQMod.kInvOp_apply])
        v

end ClassicalBridge

end CategoryTheory
