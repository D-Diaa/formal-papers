/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCyclic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathPow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis-Complex Projective Resolutions and Cyclic-Resolution Tensor Products

This module builds the generic projective-resolution infrastructure for `BasisComplex k` and the
cyclic-resolution tensor product `R ⊗ C`:

1. **Generic `BasisComplex` Resolution Builder (`basisProjectiveResolution`,
   `projective_of_signedOrbitEquiv`)**: lifts any `G`-equivariant `BasisComplex` with a
   `BasisContraction` and signed free-orbit basis to a `ProjectiveResolution (Rep.trivial k G k)`.
2. **Cyclic-Resolution Tensor Product (`CyclicTensorBasis`, `cyclicTensorContraction`)**:
   explicit `R ⊗ C` basis complex and contracting homotopy, ready to instantiate the projective
   resolutions of `W = G ≀ C_ℓ` and `D = G × C_ℓ`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators MonoidAlgebra

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Generic `BasisComplex` Resolutions and Signed Free Orbits -/

section GenericBasisResolution

variable {k G : Type} [CommRing k] [Group G]

/-- Chain complex in `Rep k G` built from a `BasisComplex k` with equivariant differentials. -/
@[expose] def basisChainComplex (C : BasisComplex k) (ρ : ∀ n, Representation k G (C.B n →₀ k))
    (hdiff : ∀ n g z, C.diffLin n (ρ (n + 1) g z) = ρ n g (C.diffLin n z)) :
    ChainComplex (Rep k G) ℕ :=
  ChainComplex.of (fun n ↦ Rep.of (ρ n))
    (fun n ↦ Rep.ofHom ⟨C.diffLin n, fun g ↦ LinearMap.ext fun z ↦ hdiff n g z⟩)
    (fun n ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      LinearMap.ext fun z ↦ C.diffLin_comp n z)

@[simp]
theorem basisChainComplex_d (C : BasisComplex k) (ρ : ∀ n, Representation k G (C.B n →₀ k))
    (hdiff : ∀ n g z, C.diffLin n (ρ (n + 1) g z) = ρ n g (C.diffLin n z)) (n : ℕ) :
    (basisChainComplex C ρ hdiff).d (n + 1) n =
      Rep.ofHom ⟨C.diffLin n, fun g ↦ LinearMap.ext fun z ↦ hdiff n g z⟩ := by
  dsimp only [basisChainComplex]; rw [ChainComplex.of_d]

/-- A `G`-representation on `B →₀ k` equipped with a signed free-orbit bijection `G × R ≃ B`
is isomorphic to `Rep.free k G R`, hence projective in `Rep k G`. -/
def freeIsoOfSignedOrbitEquiv {B R : Type} (ρ : Representation k G (B →₀ k))
    (e : G × R ≃ B) (σ : G → R → ℤ) (hσ_sq : ∀ g r, σ g r * σ g r = 1)
    (hact : ∀ g₁ g₂ r,
      ρ g₁ (σ g₂ r • Finsupp.single (e (g₂, r)) (1 : k)) =
        σ (g₁ * g₂) r • Finsupp.single (e (g₁ * g₂, r)) (1 : k)) :
    Rep.free k G R ≅ Rep.of ρ := by
  let toFun : Rep.free k G R ⟶ Rep.of ρ :=
    Rep.freeLift k G (Rep.of ρ) fun r ↦ σ 1 r • Finsupp.single (e (1, r)) (1 : k)
  have hto_single : ∀ r g (c : k),
      toFun.hom (Finsupp.single r (MonoidAlgebra.single g c)) =
        c • (σ g r • Finsupp.single (e (g, r)) (1 : k)) := fun r g c ↦ by
    change Representation.freeLift ρ (fun r ↦ σ 1 r • Finsupp.single (e (1, r)) (1 : k))
      (Finsupp.single r (MonoidAlgebra.single g c)) = _
    rw [Representation.freeLift_single_single]
    have h1 := hact g 1 r
    rw [mul_one] at h1
    rw [h1]
  let invLin : (B →₀ k) →ₗ[k] (R →₀ k[G]) :=
    Finsupp.linearCombination k fun b ↦
      σ (e.symm b).1 (e.symm b).2 •
        Finsupp.single (e.symm b).2 (MonoidAlgebra.single (e.symm b).1 (1 : k))
  have hinv_single : ∀ b (c : k),
      invLin (Finsupp.single b c) =
        c • (σ (e.symm b).1 (e.symm b).2 •
          Finsupp.single (e.symm b).2 (MonoidAlgebra.single (e.symm b).1 (1 : k))) :=
    fun b c ↦ Finsupp.linearCombination_single k c b
  have hlr : toFun.hom.toLinearMap.comp invLin = LinearMap.id := by
    refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, hinv_single,
      one_smul, Representation.IntertwiningMap.toLinearMap_apply, map_zsmul, hto_single,
      Prod.mk.eta, Equiv.apply_symm_apply, ← mul_zsmul, hσ_sq]
  have hrl : invLin.comp toFun.hom.toLinearMap = LinearMap.id := by
    refine Finsupp.lhom_ext' fun r ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
      MonoidAlgebra.lsingle_apply, Representation.IntertwiningMap.toLinearMap_apply, hto_single,
      one_smul, map_zsmul, hinv_single, Equiv.symm_apply_apply, ← mul_zsmul, hσ_sq]
  let invHom : Rep.of ρ ⟶ Rep.free k G R :=
    Rep.ofHom ⟨invLin, fun g ↦ by
      refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
      have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
      rcases he : e.symm b with ⟨h, r⟩
      have hb' : b = e (h, r) := by rw [hb, he]
      subst hb'
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hinv_single, Equiv.symm_apply_apply,
        one_smul]
      have hρ_b : ρ g (Finsupp.single (e (h, r)) (1 : k)) =
          (σ h r * σ (g * h) r) • Finsupp.single (e (g * h, r)) (1 : k) := by
        have h1 := congrArg (σ h r • ·) (hact g h r)
        rw [← map_zsmul, ← mul_zsmul, hσ_sq, one_zsmul, ← mul_zsmul] at h1
        exact h1
      rw [hρ_b, map_zsmul, hinv_single, Equiv.symm_apply_apply, one_smul, ← mul_zsmul, mul_assoc,
        hσ_sq, mul_one, map_zsmul]
      congr 1
      change Finsupp.single r (MonoidAlgebra.single (g * h) (1 : k)) =
        (Representation.free k G R) g (Finsupp.single r (MonoidAlgebra.single h (1 : k)))
      simp⟩
  exact
    { hom := toFun
      inv := invHom
      hom_inv_id := Rep.hom_ext <| Representation.IntertwiningMap.ext hrl
      inv_hom_id := Rep.hom_ext <| Representation.IntertwiningMap.ext hlr }

theorem projective_of_signedOrbitEquiv {B R : Type} (ρ : Representation k G (B →₀ k))
    (e : G × R ≃ B) (σ : G → R → ℤ) (hσ_sq : ∀ g r, σ g r * σ g r = 1)
    (hact : ∀ g₁ g₂ r,
      ρ g₁ (σ g₂ r • Finsupp.single (e (g₂, r)) (1 : k)) =
        σ (g₁ * g₂) r • Finsupp.single (e (g₁ * g₂, r)) (1 : k)) :
    Projective (Rep.of ρ) :=
  Projective.of_iso (freeIsoOfSignedOrbitEquiv ρ e σ hσ_sq hact) inferInstance

/-- Lift a `G`-equivariant `BasisComplex` with a `BasisContraction` and projective degrees to a
`ProjectiveResolution (Rep.trivial k G k)`. -/
@[expose] def basisProjectiveResolution (C : BasisComplex k) (s : BasisContraction C)
    (ρ : ∀ n, Representation k G (C.B n →₀ k))
    (hdiff : ∀ n g z, C.diffLin n (ρ (n + 1) g z) = ρ n g (C.diffLin n z))
    (haug : ∀ g z, s.augLin (ρ 0 g z) = s.augLin z)
    (hproj : ∀ n, Projective (Rep.of (ρ n))) :
    ProjectiveResolution (Rep.trivial k G k) := by
  let K : ChainComplex (Rep k G) ℕ := basisChainComplex C ρ hdiff
  let ε : K.X 0 ⟶ Rep.trivial k G k :=
    Rep.ofHom ⟨s.augLin, fun g ↦ LinearMap.ext fun z ↦ haug g z⟩
  have hdε : K.d 1 0 ≫ ε = 0 := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    change s.augLin (C.diffLin 0 (Finsupp.single x (1 : k))) = 0
    rw [BasisComplex.diffLin_single, one_smul]
    exact s.aug_diff x
  let π : K ⟶ (ChainComplex.single₀ (Rep k G)).obj (Rep.trivial k G k) :=
    (K.toSingle₀Equiv _).symm ⟨ε, hdε⟩
  let F := forget₂ (Rep k G) (ModuleCat.{0} k)
  let KM : ChainComplex (ModuleCat.{0} k) ℕ := (F.mapHomologicalComplex _).obj K
  let SM : ChainComplex (ModuleCat.{0} k) ℕ :=
    (ChainComplex.single₀ (ModuleCat.{0} k)).obj (ModuleCat.of k k)
  let toS : KM ⟶ SM :=
    (KM.toSingle₀Equiv _).symm ⟨F.map ε, by
      change F.map (K.d 1 0) ≫ F.map ε = 0
      rw [← F.map_comp, hdε, F.map_zero]⟩
  let fromS : SM ⟶ KM :=
    (ChainComplex.fromSingle₀Equiv KM (ModuleCat.of k k)).symm
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k (C.B 0 →₀ k) (Finsupp.single s.unit (1 : k))))
  have hcomp_id : fromS ≫ toS = 𝟙 SM := by
    refine HomologicalComplex.from_single_hom_ext ?_
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, fromS, toS,
      ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    refine ModuleCat.hom_ext <| LinearMap.ext fun (c : k) ↦ ?_
    change s.augLin (c • Finsupp.single s.unit (1 : k)) = c
    rw [map_smul, BasisContraction.augLin_single, smul_eq_mul, s.aug_unit, mul_one, mul_one]
  let sMor (i : ℕ) : KM.X i ⟶ KM.X (i + 1) :=
    ModuleCat.ofHom (s.homLin i : (KM.X i : Type) →ₗ[k] (KM.X (i + 1) : Type))
  let hmap : ∀ i j, KM.X i ⟶ KM.X j := fun i j ↦
    if h : i + 1 = j then sMor i ≫ eqToHom (by subst h; rfl) else 0
  have hhomotopy : Homotopy (𝟙 KM) (toS ≫ fromS) :=
    { hom := hmap
      zero := fun i j hrel ↦ by
        have hne : i + 1 ≠ j := fun h ↦ hrel h
        dsimp only [hmap]
        rw [dite_eq_right hne]
      comm := fun i ↦ by
        cases i with
        | zero =>
          have hd0 : dNext 0 hmap = 0 := dNext_eq_zero hmap 0 (by simp)
          have hp0 : prevD 0 hmap = sMor 0 ≫ KM.d 1 0 := by
            rw [prevD_eq hmap (j' := 1) (by simp)]
            dsimp only [hmap]
            rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
          rw [hd0, hp0, zero_add]
          refine ModuleCat.hom_ext <| Finsupp.lhom_ext fun x c ↦ ?_
          change Finsupp.single x c =
            C.diffLin 0 (s.homLin 0 (Finsupp.single x c)) +
              s.augLin (Finsupp.single x c) • Finsupp.single s.unit (1 : k)
          rw [BasisContraction.homLin_single, map_smul, BasisContraction.augLin_single,
            s.contract_zero, smul_sub, Finsupp.smul_single, Finsupp.smul_single,
            Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
            sub_add_cancel]
        | succ m =>
          have hdm : dNext (m + 1) hmap = KM.d (m + 1) m ≫ sMor m := by
            rw [dNext_eq hmap (i' := m) (by simp)]
            dsimp only [hmap]
            rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
          have hpm : prevD (m + 1) hmap = sMor (m + 1) ≫ KM.d (m + 2) (m + 1) := by
            rw [prevD_eq hmap (j' := m + 2) (by simp)]
            dsimp only [hmap]
            rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
          rw [hdm, hpm]
          have hzero : (toS ≫ fromS).f (m + 1) = 0 := by
            simp only [HomologicalComplex.comp_f, fromS,
              ChainComplex.fromSingle₀Equiv_symm_apply_f_succ, comp_zero]
          rw [hzero, add_zero]
          have hd1 : KM.d (m + 1) m = F.map (Rep.ofHom ⟨C.diffLin m, fun g ↦
              LinearMap.ext fun z ↦ hdiff m g z⟩) := by
            rw [Functor.mapHomologicalComplex_obj_d]
            dsimp only [K, basisChainComplex]
            exact congrArg F.map (ChainComplex.of_d _ _ m)
          have hd2 : KM.d (m + 2) (m + 1) = F.map (Rep.ofHom ⟨C.diffLin (m + 1), fun g ↦
              LinearMap.ext fun z ↦ hdiff (m + 1) g z⟩) := by
            change ((F.mapHomologicalComplex _).obj K).d ((m + 1) + 1) (m + 1) = _
            rw [Functor.mapHomologicalComplex_obj_d]
            dsimp only [K, basisChainComplex]
            exact congrArg F.map (ChainComplex.of_d _ _ (m + 1))
          rw [HomologicalComplex.id_f, hd1, hd2]
          refine ModuleCat.hom_ext <| Finsupp.lhom_ext fun x c ↦ ?_
          change Finsupp.single x c =
            s.homLin m (C.diffLin m (Finsupp.single x c)) +
              C.diffLin (m + 1) (s.homLin (m + 1) (Finsupp.single x c))
          rw [BasisComplex.diffLin_single, BasisContraction.homLin_single, map_smul, map_smul,
            ← smul_add, add_comm (s.homLin m (C.diff m x)), BasisContraction.homLin_eq,
            s.contract_succ, Finsupp.smul_single, smul_eq_mul, mul_one] }
  let he : HomotopyEquiv KM SM :=
    { hom := toS
      inv := fromS
      homotopyHomInvId := hhomotopy.symm
      homotopyInvHomId := Homotopy.ofEq hcomp_id }
  have hq_toS : QuasiIso toS := he.quasiIso_hom
  have hcomp_eq : (F.mapHomologicalComplex _).map π ≫
      (HomologicalComplex.singleMapHomologicalComplex F _ 0).hom.app (Rep.trivial k G k) = toS := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, toS, π,
      ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    dsimp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  have hq_Fπ : QuasiIso ((F.mapHomologicalComplex _).map π) := by
    rw [← hcomp_eq] at hq_toS
    exact quasiIso_of_comp_right (hφφ' := hq_toS)
  have hq_π : QuasiIso π := by
    rwa [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology π F]
  exact
    { complex := K
      π := π
      projective := fun n ↦ hproj n
      quasiIso := hq_π }

@[simp]
theorem basisProjectiveResolution_complex (C : BasisComplex k) (s : BasisContraction C)
    (ρ : ∀ n, Representation k G (C.B n →₀ k))
    (hdiff : ∀ n g z, C.diffLin n (ρ (n + 1) g z) = ρ n g (C.diffLin n z))
    (haug : ∀ g z, s.augLin (ρ 0 g z) = s.augLin z)
    (hproj : ∀ n, Projective (Rep.of (ρ n))) :
    (basisProjectiveResolution C s ρ hdiff haug hproj).complex =
      basisChainComplex C ρ hdiff := rfl

theorem basisProjectiveResolution_complex_d (C : BasisComplex k) (s : BasisContraction C)
    (ρ : ∀ n, Representation k G (C.B n →₀ k))
    (hdiff : ∀ n g z, C.diffLin n (ρ (n + 1) g z) = ρ n g (C.diffLin n z))
    (haug : ∀ g z, s.augLin (ρ 0 g z) = s.augLin z)
    (hproj : ∀ n, Projective (Rep.of (ρ n))) (n : ℕ) :
    (basisProjectiveResolution C s ρ hdiff haug hproj).complex.d (n + 1) n =
      Rep.ofHom ⟨C.diffLin n, fun g ↦ LinearMap.ext fun z ↦ hdiff n g z⟩ :=
  basisChainComplex_d C ρ hdiff n

end GenericBasisResolution

/-! ### 2. Cyclic-Resolution Tensor Product `CyclicTensorBasis C ℓ` -/

section CyclicTensor

variable {k : Type} [CommRing k]

/-- Basis elements of `R ⊗ C` in total degree `n`: pairs `(s, q', x)` with `s ≤ n`, `q' ∈ C_ℓ`,
and `x ∈ C.B (n - s)`. -/
abbrev CyclicTensorB (C : BasisComplex k) (ℓ : ℕ) (n : ℕ) : Type :=
  Σ s : Fin (n + 1), CyclicGrp ℓ × C.B (n - s.val)

/-- Horizontal (`R`-factor) differential on `CyclicTensorB C ℓ (n + 1)`:
`g q' - q'` when `Even (s - 1)` (`s` odd), and `∑_{j < ℓ} g^j q'` when `¬ Even (s - 1)`. -/
@[expose] def cyclicTensorHoriz (C : BasisComplex k) (ℓ : ℕ) (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 1)) : CyclicTensorB C ℓ n →₀ k :=
  if hs : 0 < b.1.val then
    let s' : Fin (n + 1) := ⟨b.1.val - 1, by have := b.1.isLt; omega⟩
    let x' : C.B (n - s'.val) := (by dsimp [s']; omega : n + 1 - b.1.val = n - s'.val) ▸ b.2.2
    if Even (b.1.val - 1) then
      Finsupp.single ⟨s', (cyclicGrpGen ℓ * b.2.1, x')⟩ (1 : k) -
        Finsupp.single ⟨s', (b.2.1, x')⟩ (1 : k)
    else
      ∑ j ∈ Finset.range ℓ, Finsupp.single ⟨s', (cyclicGrpGen ℓ ^ j * b.2.1, x')⟩ (1 : k)
  else 0

theorem cyclicTensorHoriz_eq (C : BasisComplex k) (ℓ : ℕ) (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 1)) :
    cyclicTensorHoriz C ℓ n b =
      if hs : 0 < b.1.val then
        let s' : Fin (n + 1) := ⟨b.1.val - 1, by have := b.1.isLt; omega⟩
        let x' : C.B (n - s'.val) :=
          (by dsimp [s']; omega : n + 1 - b.1.val = n - s'.val) ▸ b.2.2
        if Even (b.1.val - 1) then
          Finsupp.single ⟨s', (cyclicGrpGen ℓ * b.2.1, x')⟩ (1 : k) -
            Finsupp.single ⟨s', (b.2.1, x')⟩ (1 : k)
        else
          ∑ j ∈ Finset.range ℓ, Finsupp.single ⟨s', (cyclicGrpGen ℓ ^ j * b.2.1, x')⟩ (1 : k)
      else 0 := rfl

/-- Vertical (`C`-factor) differential on `CyclicTensorB C ℓ (n + 1)`:
`(-1)^s • (q' ⊗ ∂_C x)`. -/
@[expose] def cyclicTensorVert (C : BasisComplex k) (ℓ : ℕ) (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 1)) : CyclicTensorB C ℓ n →₀ k :=
  if ht : 0 < n + 1 - b.1.val then
    let s' : Fin (n + 1) := ⟨b.1.val, by omega⟩
    ((-1 : ℤ) ^ b.1.val) •
      (C.diff (n + 1 - b.1.val - 1)
        ((by omega : n + 1 - b.1.val = (n + 1 - b.1.val - 1) + 1) ▸ b.2.2)).sum fun y c ↦
        Finsupp.single ⟨s', (b.2.1, (by dsimp [s']; omega :
          n + 1 - b.1.val - 1 = n - s'.val) ▸ y)⟩ c
  else 0

theorem cyclicTensorVert_eq (C : BasisComplex k) (ℓ : ℕ) (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 1)) :
    cyclicTensorVert C ℓ n b =
      if ht : 0 < n + 1 - b.1.val then
        let s' : Fin (n + 1) := ⟨b.1.val, by omega⟩
        ((-1 : ℤ) ^ b.1.val) •
          (C.diff (n + 1 - b.1.val - 1)
            ((by omega : n + 1 - b.1.val = (n + 1 - b.1.val - 1) + 1) ▸ b.2.2)).sum fun y c ↦
            Finsupp.single ⟨s', (b.2.1, (by dsimp [s']; omega :
              n + 1 - b.1.val - 1 = n - s'.val) ▸ y)⟩ c
      else 0 := rfl

private lemma cyclicTensorHoriz_lin_single {C : BasisComplex k} {ℓ : ℕ} {n : ℕ}
    (s : Fin (n + 2)) (q : CyclicGrp ℓ) (x : C.B (n + 1 - s.val)) :
    Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n)
        (Finsupp.single ⟨s, (q, x)⟩ (1 : k)) =
      cyclicTensorHoriz C ℓ n ⟨s, (q, x)⟩ := by
  rw [Finsupp.linearCombination_single, one_smul]

private lemma cyclicTensorVert_lin_single {C : BasisComplex k} {ℓ : ℕ} {n : ℕ}
    (s : Fin (n + 2)) (q : CyclicGrp ℓ) (x : C.B (n + 1 - s.val)) :
    Finsupp.linearCombination k (cyclicTensorVert C ℓ n)
        (Finsupp.single ⟨s, (q, x)⟩ (1 : k)) =
      cyclicTensorVert C ℓ n ⟨s, (q, x)⟩ := by
  rw [Finsupp.linearCombination_single, one_smul]

private lemma cyclicTensorHoriz_comp (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 2)) :
    Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n)
      (cyclicTensorHoriz C ℓ (n + 1) b) = 0 := by
  rcases b with ⟨s, q, x⟩
  conv_lhs => arg 2; unfold cyclicTensorHoriz
  dsimp only
  by_cases hs : 0 < s.val
  · rw [dite_eq_left hs]
    by_cases hs2 : 0 < s.val - 1
    · have hpow_ℓ : cyclicGrpGen ℓ ^ ℓ = 1 := by
        apply Multiplicative.toAdd.injective; simp [toAdd_cyclicGrpGen]
      by_cases he : Even (s.val - 1)
      · have he2 : ¬ Even (s.val - 1 - 1) := by
          rcases he with ⟨m, hm⟩
          have _hm1 : 1 ≤ m := by omega
          exact Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
        rw [ite_eq_left he, map_sub, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        unfold cyclicTensorHoriz
        dsimp only
        rw [dite_eq_left hs2, ite_eq_right he2, dite_eq_left hs2, ite_eq_right he2]
        have hshift : (∑ j ∈ Finset.range ℓ,
            Finsupp.single (⟨⟨s.val - 1 - 1, by have := s.isLt; omega⟩,
              (cyclicGrpGen ℓ ^ j * (cyclicGrpGen ℓ * q),
                (by omega : n + 1 - (s.val - 1) = n - (s.val - 1 - 1)) ▸
                  ((by omega : n + 2 - s.val = n + 1 - (s.val - 1)) ▸ x))⟩ :
              CyclicTensorB C ℓ n) (1 : k)) =
            ∑ j ∈ Finset.range ℓ,
              Finsupp.single (⟨⟨s.val - 1 - 1, by have := s.isLt; omega⟩,
                (cyclicGrpGen ℓ ^ j * q,
                  (by omega : n + 1 - (s.val - 1) = n - (s.val - 1 - 1)) ▸
                    ((by omega : n + 2 - s.val = n + 1 - (s.val - 1)) ▸ x))⟩ :
                CyclicTensorB C ℓ n) (1 : k) := by
          have hℓ : 0 < ℓ := NeZero.pos ℓ
          have hmul : ∀ j : ℕ, cyclicGrpGen ℓ ^ j * (cyclicGrpGen ℓ * q) =
              cyclicGrpGen ℓ ^ (j + 1) * q := fun j ↦ by
            rw [← mul_assoc, ← pow_succ]
          simp_rw [hmul]
          have hrange : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) :=
            congrArg Finset.range (by omega)
          rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero,
            show (ℓ - 1) + 1 = ℓ by omega, hpow_ℓ]
        rw [hshift, sub_self]
      · have he2 : Even (s.val - 1 - 1) := by
          obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
          exact ⟨m, by omega⟩
        rw [ite_eq_right he, map_sum]
        let x'' : C.B (n - (s.val - 1 - 1)) :=
          (by omega : n + 1 - (s.val - 1) = n - (s.val - 1 - 1)) ▸
            ((by omega : n + 2 - s.val = n + 1 - (s.val - 1)) ▸ x)
        have hterm : ∀ j : ℕ,
            Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n)
              (Finsupp.single (⟨⟨s.val - 1, by have := s.isLt; omega⟩,
                (cyclicGrpGen ℓ ^ j * q,
                  (by omega : n + 2 - s.val = n + 1 - (s.val - 1)) ▸ x)⟩ :
                CyclicTensorB C ℓ (n + 1)) (1 : k)) =
              Finsupp.single (⟨⟨s.val - 1 - 1, by have := s.isLt; omega⟩,
                (cyclicGrpGen ℓ ^ (j + 1) * q, x'')⟩ : CyclicTensorB C ℓ n) (1 : k) -
              Finsupp.single (⟨⟨s.val - 1 - 1, by have := s.isLt; omega⟩,
                (cyclicGrpGen ℓ ^ j * q, x'')⟩ : CyclicTensorB C ℓ n) (1 : k) := fun j ↦ by
          rw [Finsupp.linearCombination_single, one_smul]
          unfold cyclicTensorHoriz
          dsimp only
          rw [dite_eq_left hs2, ite_eq_left he2, ← mul_assoc, ← pow_succ']
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun j ↦ Finsupp.single
          (⟨⟨s.val - 1 - 1, by have := s.isLt; omega⟩,
            (cyclicGrpGen ℓ ^ j * q, x'')⟩ : CyclicTensorB C ℓ n) (1 : k)),
          hpow_ℓ, pow_zero, sub_self]
    · split_ifs with he
      · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul]
        unfold cyclicTensorHoriz; simp [hs2]
      · rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ by
          rw [Finsupp.linearCombination_single, one_smul]
          unfold cyclicTensorHoriz; simp [hs2]
  · rw [dite_eq_right hs, map_zero]

private lemma cyclicTensorVert_comp (C : BasisComplex k) (ℓ : ℕ) (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 2)) :
    Finsupp.linearCombination k (cyclicTensorVert C ℓ n)
      (cyclicTensorVert C ℓ (n + 1) b) = 0 := by
  rcases b with ⟨s, q, x⟩
  conv_lhs => arg 2; unfold cyclicTensorVert
  dsimp only
  by_cases ht1 : 0 < n + 2 - s.val
  · rw [dite_eq_left ht1, map_zsmul]
    by_cases ht2 : 0 < n + 1 - s.val
    · have ht_eq : n + 2 - s.val = (n + 1 - s.val - 1) + 2 := by omega
      set m := n + 1 - s.val - 1
      have hsub1 : n + 2 - s.val - 1 = m + 1 := by omega
      have hsub2 : n + 1 - s.val = m + 1 := by omega
      have hsub3 : n - s.val = m := by omega
      have hsum : ∀ (u : C.B (m + 1) →₀ k),
          Finsupp.linearCombination k (cyclicTensorVert C ℓ n)
            (u.sum fun y c ↦ Finsupp.single
              (⟨⟨s.val, by omega⟩, (q, hsub2.symm ▸ y)⟩ : CyclicTensorB C ℓ (n + 1)) c) =
          ((-1 : ℤ) ^ s.val) •
            (C.diffLin m u).sum fun z c ↦ Finsupp.single
              (⟨⟨s.val, by omega⟩, (q, hsub3.symm ▸ z)⟩ : CyclicTensorB C ℓ n) c := fun u ↦ by
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
            map_add, hu₁, hu₂, map_add,
            Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]), smul_add]
        | single y c =>
          rw [Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single,
            BasisComplex.diffLin_single, Finsupp.sum_smul_index' (by simp)]
          unfold cyclicTensorVert
          dsimp only
          rw [dite_eq_left ht2, smul_comm]
          congr 1
          have hcast : ∀ (d : ℕ) (hd : d = m + 1) (_hd0 : 0 < d) (v : C.B d)
              (hpf : d - 1 = n - s.val),
              (C.diff (d - 1) ((by omega : d = (d - 1) + 1) ▸ v)).sum (fun z c' ↦
                Finsupp.single (⟨⟨s.val, by omega⟩, (q, hpf ▸ z)⟩ : CyclicTensorB C ℓ n) c') =
              (C.diff m (hd ▸ v)).sum fun z c' ↦
                Finsupp.single (⟨⟨s.val, by omega⟩, (q, hsub3.symm ▸ z)⟩ :
                  CyclicTensorB C ℓ n) c' := by
            rintro _ rfl _ v _
            rfl
          rw [hcast (n + 1 - s.val) hsub2 ht2 (hsub2.symm ▸ y) _]
          have htrans : hsub2 ▸ hsub2.symm ▸ y = y :=
            eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
          rw [htrans, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun z _ ↦ by rw [Finsupp.smul_single]
      have hdiff_eq : (C.diff (n + 2 - s.val - 1)
          ((by omega : n + 2 - s.val = (n + 2 - s.val - 1) + 1) ▸ x)).sum (fun y c ↦
            Finsupp.single (⟨⟨s.val, by omega⟩,
              (q, (by omega : n + 2 - s.val - 1 = n + 1 - s.val) ▸ y)⟩ :
              CyclicTensorB C ℓ (n + 1)) c) =
          (C.diff (m + 1) (ht_eq ▸ x)).sum fun y c ↦
            Finsupp.single (⟨⟨s.val, by omega⟩, (q, hsub2.symm ▸ y)⟩ :
              CyclicTensorB C ℓ (n + 1)) c := by
        have hstep : ∀ (d : ℕ) (hd : d = m + 2) (_hd0 : 0 < d) (v : C.B d)
            (hpf : d - 1 = n + 1 - s.val),
            (C.diff (d - 1) ((by omega : d = (d - 1) + 1) ▸ v)).sum (fun y c ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q, hpf ▸ y)⟩ : CyclicTensorB C ℓ (n + 1)) c) =
            (C.diff (m + 1) (hd ▸ v)).sum fun y c ↦
              Finsupp.single (⟨⟨s.val, by omega⟩, (q, hsub2.symm ▸ y)⟩ :
                CyclicTensorB C ℓ (n + 1)) c := by
          rintro _ rfl _ v _
          rfl
        exact hstep (n + 2 - s.val) ht_eq ht1 x _
      rw [hdiff_eq, hsum, C.diffLin_diff, Finsupp.sum_zero_index, smul_zero, smul_zero]
    · rw [map_finsuppSum]
      suffices h0 : (C.diff (n + 2 - s.val - 1)
          ((by omega : n + 2 - s.val = (n + 2 - s.val - 1) + 1) ▸ x)).sum (fun y c ↦
            Finsupp.linearCombination k (cyclicTensorVert C ℓ n)
              (Finsupp.single (⟨⟨s.val, by omega⟩,
                (q, (by omega : n + 2 - s.val - 1 = n + 1 - s.val) ▸ y)⟩ :
                CyclicTensorB C ℓ (n + 1)) c)) = 0 by rw [h0, smul_zero]
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [Finsupp.linearCombination_single]
      unfold cyclicTensorVert
      simp [ht2]
  · rw [dite_eq_right ht1, map_zero]

private lemma cyclicTensor_cross (C : BasisComplex k) (ℓ : ℕ) (n : ℕ)
    (b : CyclicTensorB C ℓ (n + 2)) :
    Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n) (cyclicTensorVert C ℓ (n + 1) b) +
      Finsupp.linearCombination k (cyclicTensorVert C ℓ n) (cyclicTensorHoriz C ℓ (n + 1) b) =
      0 := by
  rcases b with ⟨s, q, x⟩
  by_cases hs : 0 < s.val
  · by_cases ht : 0 < n + 2 - s.val
    · have hs_le : s.val ≤ n + 1 := by omega
      have ht' : 0 < n + 1 - (s.val - 1) := by omega
      have hterm1 : Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n)
          (cyclicTensorVert C ℓ (n + 1) ⟨s, (q, x)⟩) =
          ((-1 : ℤ) ^ s.val) •
            (C.diff (n + 2 - s.val - 1)
              ((by omega : n + 2 - s.val = (n + 2 - s.val - 1) + 1) ▸ x)).sum fun y c ↦
              if Even (s.val - 1) then
                Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                  (cyclicGrpGen ℓ * q,
                    (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                  CyclicTensorB C ℓ n) c -
                Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                  (q, (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                  CyclicTensorB C ℓ n) c
              else
                ∑ j ∈ Finset.range ℓ, Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                  (cyclicGrpGen ℓ ^ j * q,
                    (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                  CyclicTensorB C ℓ n) c := by
        unfold cyclicTensorVert
        dsimp only
        rw [dite_eq_left ht, map_zsmul, map_finsuppSum]
        congr 1
        refine Finsupp.sum_congr fun y _c ↦ ?_
        rw [Finsupp.linearCombination_single]
        unfold cyclicTensorHoriz
        dsimp only
        rw [dite_eq_left hs]
        have heq_y : (by omega : n + 1 - s.val = n - (s.val - 1)) ▸
            ((by omega : n + 2 - s.val - 1 = n + 1 - s.val) ▸ y) =
            (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y :=
          eq_of_heq ((eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))
        split_ifs
        · rw [heq_y, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        · rw [heq_y, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hvert_at : ∀ q' : CyclicGrp ℓ,
          Finsupp.linearCombination k (cyclicTensorVert C ℓ n)
            (Finsupp.single (⟨⟨s.val - 1, by omega⟩,
              (q', (by omega : n + 2 - s.val = n + 1 - (s.val - 1)) ▸ x)⟩ :
              CyclicTensorB C ℓ (n + 1)) (1 : k)) =
          ((-1 : ℤ) ^ (s.val - 1)) •
            (C.diff (n + 2 - s.val - 1)
              ((by omega : n + 2 - s.val = (n + 2 - s.val - 1) + 1) ▸ x)).sum fun y c ↦
              Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                (q', (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                CyclicTensorB C ℓ n) c := fun q' ↦ by
        rw [Finsupp.linearCombination_single, one_smul]
        unfold cyclicTensorVert
        dsimp only
        rw [dite_eq_left ht']
        congr 1
        have hstep : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (h1 : 0 < d₁) (_h2 : 0 < d₂)
            (v₁ : C.B d₁) (v₂ : C.B d₂) (_hv : HEq v₁ v₂)
            (hp1 : d₁ - 1 = n - (s.val - 1)) (hp2 : d₂ - 1 = n - (s.val - 1)),
            (C.diff (d₁ - 1) ((by omega : d₁ = (d₁ - 1) + 1) ▸ v₁)).sum (fun y c ↦
              Finsupp.single (⟨⟨s.val - 1, by omega⟩, (q', hp1 ▸ y)⟩ :
                CyclicTensorB C ℓ n) c) =
            (C.diff (d₂ - 1) ((by omega : d₂ = (d₂ - 1) + 1) ▸ v₂)).sum fun y c ↦
              Finsupp.single (⟨⟨s.val - 1, by omega⟩, (q', hp2 ▸ y)⟩ :
                CyclicTensorB C ℓ n) c := by
          rintro _ _ rfl _ _ v _ rfl _ _
          rfl
        exact hstep (n + 1 - (s.val - 1)) (n + 2 - s.val) (by omega) ht' ht _ x (eqRec_heq _ _) _ _
      have hterm2 : Finsupp.linearCombination k (cyclicTensorVert C ℓ n)
          (cyclicTensorHoriz C ℓ (n + 1) ⟨s, (q, x)⟩) =
          ((-1 : ℤ) ^ (s.val - 1)) •
            (C.diff (n + 2 - s.val - 1)
              ((by omega : n + 2 - s.val = (n + 2 - s.val - 1) + 1) ▸ x)).sum fun y c ↦
              if Even (s.val - 1) then
                Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                  (cyclicGrpGen ℓ * q,
                    (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                  CyclicTensorB C ℓ n) c -
                Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                  (q, (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                  CyclicTensorB C ℓ n) c
              else
                ∑ j ∈ Finset.range ℓ, Finsupp.single (⟨⟨s.val - 1, by omega⟩,
                  (cyclicGrpGen ℓ ^ j * q,
                    (by omega : n + 2 - s.val - 1 = n - (s.val - 1)) ▸ y)⟩ :
                  CyclicTensorB C ℓ n) c := by
        unfold cyclicTensorHoriz
        dsimp only
        rw [dite_eq_left hs]
        split_ifs with he
        · rw [map_sub, hvert_at (cyclicGrpGen ℓ * q), hvert_at q, ← zsmul_sub]
          congr 1
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
        · rw [map_sum]
          simp_rw [hvert_at, ← Finset.smul_sum]
          congr 1
          rw [Finsupp.sum]
          simp_rw [Finsupp.sum]
          exact Finset.sum_comm
      rw [hterm1, hterm2, ← add_zsmul]
      have hsign : (-1 : ℤ) ^ s.val + (-1 : ℤ) ^ (s.val - 1) = 0 := by
        have hs1 : s.val = (s.val - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hs1, pow_succ]
        ring
      rw [hsign, zero_zsmul]
    · have ht' : ¬ 0 < n + 1 - (s.val - 1) := by omega
      conv_lhs => arg 1; arg 2; unfold cyclicTensorVert
      conv_lhs => arg 2; arg 2; unfold cyclicTensorHoriz
      dsimp only
      rw [dite_eq_right ht, map_zero, zero_add, dite_eq_left hs]
      split_ifs
      · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul]
        unfold cyclicTensorVert; simp [ht']
      · rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ by
          rw [Finsupp.linearCombination_single, one_smul]
          unfold cyclicTensorVert; simp [ht']
  · have hzero_h : cyclicTensorHoriz C ℓ (n + 1) ⟨s, (q, x)⟩ = 0 := by
      unfold cyclicTensorHoriz; simp [hs]
    rw [hzero_h, map_zero, add_zero]
    conv_lhs => arg 2; unfold cyclicTensorVert
    dsimp only
    by_cases ht : 0 < n + 2 - s.val
    · rw [dite_eq_left ht, map_zsmul, map_finsuppSum]
      suffices h0 : (C.diff (n + 2 - s.val - 1)
          ((by omega : n + 2 - s.val = (n + 2 - s.val - 1) + 1) ▸ x)).sum (fun y c ↦
            Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n)
              (Finsupp.single (⟨⟨s.val, by omega⟩,
                (q, (by omega : n + 2 - s.val - 1 = n + 1 - s.val) ▸ y)⟩ :
                CyclicTensorB C ℓ (n + 1)) c)) = 0 by rw [h0, smul_zero]
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [Finsupp.linearCombination_single]
      unfold cyclicTensorHoriz; simp [hs]
    · rw [dite_eq_right ht, map_zero]

private theorem sub_succ_eq (m s : ℕ) : m - s = m + 1 - (s + 1) := by omega

/-- Cast a basis element of a `BasisComplex` along an equality of degrees. -/
@[expose] def castCB {C : BasisComplex k} {a b : ℕ} (h : a = b) (x : C.B a) : C.B b :=
  h ▸ x

/-- Tensor product `R ⊗ C` of the 2-periodic `C_ℓ`-resolution `R` with any `BasisComplex k` `C`. -/
abbrev CyclicTensorBasis (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] : BasisComplex k where
  B n := CyclicTensorB C ℓ n
  diff n b := cyclicTensorHoriz C ℓ n b + cyclicTensorVert C ℓ n b
  diff_diff n b := by
    change Finsupp.linearCombination k
      (fun y ↦ cyclicTensorHoriz C ℓ n y + cyclicTensorVert C ℓ n y)
      (cyclicTensorHoriz C ℓ (n + 1) b + cyclicTensorVert C ℓ (n + 1) b) = 0
    have hsplit : Finsupp.linearCombination k
        (fun y ↦ cyclicTensorHoriz C ℓ n y + cyclicTensorVert C ℓ n y) =
        Finsupp.linearCombination k (cyclicTensorHoriz C ℓ n) +
        Finsupp.linearCombination k (cyclicTensorVert C ℓ n) := by
      refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
      simp [Finsupp.linearCombination_single]
    rw [hsplit, LinearMap.add_apply, map_add, map_add,
      cyclicTensorHoriz_comp, cyclicTensorVert_comp, zero_add, add_zero]
    exact cyclicTensor_cross C ℓ n b

/-- Explicit contracting homotopy map on `CyclicTensorBasis C ℓ = R ⊗ C`. -/
@[expose] def cyclicTensorHomotopy {C : BasisComplex k} (sC : BasisContraction C) (ℓ : ℕ)
    (n : ℕ) (b : CyclicTensorB C ℓ n) : CyclicTensorB C ℓ (n + 1) →₀ k :=
  let horiz : CyclicTensorB C ℓ (n + 1) →₀ k :=
    if Even b.1.val then
      ∑ j ∈ Finset.range (Multiplicative.toAdd b.2.1).val,
        Finsupp.single ⟨b.1.succ,
          (cyclicGrpGen ℓ ^ j, castCB (Nat.succ_sub_succ_eq_sub n b.1.val).symm b.2.2)⟩ (1 : k)
    else if (Multiplicative.toAdd b.2.1).val = ℓ - 1 then
      Finsupp.single ⟨b.1.succ,
        (1, castCB (Nat.succ_sub_succ_eq_sub n b.1.val).symm b.2.2)⟩ (1 : k)
    else 0
  let vert : CyclicTensorB C ℓ (n + 1) →₀ k :=
    if hs0 : b.1.val = 0 then
      (sC.homotopy n (castCB (by omega : n - b.1.val = n) b.2.2)).sum fun y c ↦
        Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (1, y)⟩ c
    else 0
  horiz + vert

variable (k) in
private def cycSR (ℓ : ℕ) (m : ℕ) (q' : CyclicGrp ℓ) :
    CyclicGrp ℓ →₀ k :=
  if Even m then
    ∑ j ∈ Finset.range (Multiplicative.toAdd q').val, Finsupp.single (cyclicGrpGen ℓ ^ j) 1
  else if (Multiplicative.toAdd q').val = ℓ - 1 then Finsupp.single 1 1
  else 0

variable (k) in
private def cycDR (ℓ : ℕ) (m : ℕ) (q' : CyclicGrp ℓ) :
    CyclicGrp ℓ →₀ k :=
  if Even m then Finsupp.single (cyclicGrpGen ℓ * q') 1 - Finsupp.single q' 1
  else ∑ j ∈ Finset.range ℓ, Finsupp.single (cyclicGrpGen ℓ ^ j * q') 1

variable (k) in
private theorem cycDR_sR_zero (ℓ : ℕ) [NeZero ℓ] (q' : CyclicGrp ℓ) :
    Finsupp.linearCombination k (cycDR k ℓ 0) (cycSR k ℓ 0 q') =
      Finsupp.single q' (1 : k) - Finsupp.single 1 (1 : k) := by
  unfold cycSR cycDR
  rw [ite_eq_left Even.zero, map_sum]
  have ht : ∀ j : ℕ, Finsupp.linearCombination k (fun r ↦
        if Even 0 then Finsupp.single (cyclicGrpGen ℓ * r) (1 : k) - Finsupp.single r 1
        else ∑ i ∈ Finset.range ℓ, Finsupp.single (cyclicGrpGen ℓ ^ i * r) 1)
      (Finsupp.single (cyclicGrpGen ℓ ^ j) (1 : k)) =
      Finsupp.single (cyclicGrpGen ℓ ^ (j + 1)) (1 : k) -
        Finsupp.single (cyclicGrpGen ℓ ^ j) 1 := fun j ↦ by
    rw [Finsupp.linearCombination_single, one_smul, ite_eq_left Even.zero, ← pow_succ']
  simp_rw [ht]
  rw [Finset.sum_range_sub (fun j ↦ Finsupp.single (cyclicGrpGen ℓ ^ j) (1 : k)),
    pow_zero, show cyclicGrpGen ℓ ^ (Multiplicative.toAdd q').val = q' by
      apply Multiplicative.toAdd.injective; simp]

variable (k) in
private theorem cycDR_sR_succ (ℓ : ℕ) [NeZero ℓ] (m : ℕ)
    (q' : CyclicGrp ℓ) :
    Finsupp.linearCombination k (cycDR k ℓ (m + 1)) (cycSR k ℓ (m + 1) q') +
      Finsupp.linearCombination k (cycSR k ℓ m) (cycDR k ℓ m q') = Finsupp.single q' (1 : k) := by
  have hℓ_pos : 0 < ℓ := NeZero.pos ℓ
  have hq_lt : (Multiplicative.toAdd q').val < ℓ := ZMod.val_lt _
  have hpow_q' : cyclicGrpGen ℓ ^ (Multiplicative.toAdd q').val = q' := by
    apply Multiplicative.toAdd.injective; simp
  by_cases hm : Even m
  · have hm1 : ¬ Even (m + 1) := Nat.even_add_one.not_left.mpr hm
    unfold cycSR cycDR
    rw [ite_eq_right hm1, ite_eq_left hm, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, ite_eq_left hm, ite_eq_left hm]
    by_cases htop : (Multiplicative.toAdd q').val = ℓ - 1
    · rw [ite_eq_left htop, Finsupp.linearCombination_single, one_smul, ite_eq_right hm1]
      have hmul1 : cyclicGrpGen ℓ * q' = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_one]
        have hadd : (1 : ZMod ℓ) + Multiplicative.toAdd q' =
            ((1 + (Multiplicative.toAdd q').val : ℕ) : ZMod ℓ) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl, hadd, htop,
          show 1 + (ℓ - 1) = ℓ by omega, ZMod.natCast_self]
      rw [hmul1, toAdd_one, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, zero_sub, htop]
      have hrange : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) :=
        congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_succ]
      simp only [mul_one]
      rw [← htop, hpow_q']
      abel
    · rw [ite_eq_right htop, map_zero, zero_add]
      have hlt1 : (Multiplicative.toAdd q').val + 1 < ℓ := by omega
      have hval_mul : (Multiplicative.toAdd (cyclicGrpGen ℓ * q')).val =
          (Multiplicative.toAdd q').val + 1 := by
        rw [toAdd_mul, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
          show (1 : ZMod ℓ) + Multiplicative.toAdd q' =
            (((Multiplicative.toAdd q').val + 1 : ℕ) : ZMod ℓ) by
              rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, add_comm],
          ZMod.val_natCast_of_lt hlt1]
      rw [hval_mul, Finset.sum_range_succ, add_sub_cancel_left, hpow_q']
  · have hm1 : Even (m + 1) := Nat.even_add_one.mpr hm
    unfold cycSR cycDR
    rw [ite_eq_left hm1, ite_eq_right hm, map_sum, map_sum]
    have h1 : ∑ j ∈ Finset.range (Multiplicative.toAdd q').val,
        Finsupp.linearCombination k (fun r ↦
          if Even (m + 1) then Finsupp.single (cyclicGrpGen ℓ * r) (1 : k) - Finsupp.single r 1
          else ∑ i ∈ Finset.range ℓ, Finsupp.single (cyclicGrpGen ℓ ^ i * r) 1)
          (Finsupp.single (cyclicGrpGen ℓ ^ j) (1 : k)) =
        Finsupp.single q' (1 : k) - Finsupp.single 1 (1 : k) := by
      have ht : ∀ j : ℕ,
          Finsupp.linearCombination k (fun r ↦
            if Even (m + 1) then
              Finsupp.single (cyclicGrpGen ℓ * r) (1 : k) - Finsupp.single r 1
            else ∑ i ∈ Finset.range ℓ, Finsupp.single (cyclicGrpGen ℓ ^ i * r) 1)
            (Finsupp.single (cyclicGrpGen ℓ ^ j) (1 : k)) =
          Finsupp.single (cyclicGrpGen ℓ ^ (j + 1)) (1 : k) -
            Finsupp.single (cyclicGrpGen ℓ ^ j) 1 := fun j ↦ by
        rw [Finsupp.linearCombination_single, one_smul, ite_eq_left hm1, ← pow_succ']
      simp_rw [ht]
      rw [Finset.sum_range_sub (fun j ↦ Finsupp.single (cyclicGrpGen ℓ ^ j) (1 : k)),
        pow_zero, hpow_q']
    have h2 : ∑ j ∈ Finset.range ℓ,
        Finsupp.linearCombination k (fun r ↦
          if Even m then ∑ i ∈ Finset.range (Multiplicative.toAdd r).val,
            Finsupp.single (cyclicGrpGen ℓ ^ i) (1 : k)
          else if (Multiplicative.toAdd r).val = ℓ - 1 then Finsupp.single 1 1 else 0)
          (Finsupp.single (cyclicGrpGen ℓ ^ j * q') (1 : k)) =
        Finsupp.single 1 (1 : k) := by
      let j₀ : ℕ := (ℓ - 1 + (ℓ - (Multiplicative.toAdd q').val)) % ℓ
      have hj₀_lt : j₀ < ℓ := Nat.mod_lt _ hℓ_pos
      have hj₀_eq : (Multiplicative.toAdd (cyclicGrpGen ℓ ^ j₀ * q')).val = ℓ - 1 := by
        have hadd : Multiplicative.toAdd (cyclicGrpGen ℓ ^ j₀ * q') =
            (((ℓ - 1 : ℕ) : ZMod ℓ)) := by
          rw [toAdd_mul, toAdd_pow, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
            nsmul_eq_mul, mul_one]
          dsimp only [j₀]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt hq_lt),
            ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, add_assoc, neg_add_cancel,
            add_zero]
        rw [hadd, ZMod.val_natCast_of_lt (by omega)]
      rw [Finset.sum_eq_single j₀]
      · rw [Finsupp.linearCombination_single, one_smul, ite_eq_right hm, ite_eq_left hj₀_eq]
      · intro j hj hne
        rw [Finsupp.linearCombination_single, one_smul, ite_eq_right hm, ite_eq_right]
        intro heq
        apply hne
        have hj_lt : j < ℓ := Finset.mem_range.mp hj
        have h1' : Multiplicative.toAdd (cyclicGrpGen ℓ ^ j * q') =
            Multiplicative.toAdd (cyclicGrpGen ℓ ^ j₀ * q') :=
          ZMod.val_injective ℓ (heq.trans hj₀_eq.symm)
        have h2' : (j : ZMod ℓ) = (j₀ : ZMod ℓ) := by
          simpa [toAdd_mul, toAdd_pow] using add_right_cancel h1'
        have h3' := congrArg ZMod.val h2'
        rwa [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hj₀_lt] at h3'
      · intro h; exact absurd (Finset.mem_range.mpr hj₀_lt) h
    rw [h1, h2, sub_add_cancel]

variable (k) in
private theorem cycDR_aug_zero (ℓ : ℕ) (q' : CyclicGrp ℓ) :
    (cycDR k ℓ 0 q').sum (fun _ c ↦ c) = 0 := by
  dsimp only [cycDR]; rw [ite_eq_left Even.zero]
  rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl, sub_self]

private def cycEmb (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (u : CyclicGrp ℓ →₀ k) (v : C.B (m - t.val) →₀ k) : CyclicTensorB C ℓ m →₀ k :=
  u.sum fun q' c₁ ↦ v.sum fun y c₂ ↦ Finsupp.single ⟨t, (q', y)⟩ (c₁ * c₂)

private theorem cycEmb_single (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (q' : CyclicGrp ℓ) (y : C.B (m - t.val)) :
    cycEmb C ℓ t (Finsupp.single q' 1) (Finsupp.single y 1) = Finsupp.single ⟨t, (q', y)⟩ 1 := by
  simp [cycEmb]

private theorem cycEmb_add_left (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (u₁ u₂ : CyclicGrp ℓ →₀ k) (v : C.B (m - t.val) →₀ k) :
    cycEmb C ℓ t (u₁ + u₂) v = cycEmb C ℓ t u₁ v + cycEmb C ℓ t u₂ v := by
  dsimp only [cycEmb]
  refine Finsupp.sum_add_index' (by simp) fun q' c₁ c₂ ↦ ?_
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by rw [add_mul, Finsupp.single_add]

private theorem cycEmb_add_right (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (u : CyclicGrp ℓ →₀ k) (v₁ v₂ : C.B (m - t.val) →₀ k) :
    cycEmb C ℓ t u (v₁ + v₂) = cycEmb C ℓ t u v₁ + cycEmb C ℓ t u v₂ := by
  dsimp only [cycEmb]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q' _ ↦
    Finsupp.sum_add_index' (by simp) fun y c₂ c₃ ↦ by rw [mul_add, Finsupp.single_add]

private theorem cycEmb_zero_left (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (v : C.B (m - t.val) →₀ k) : cycEmb C ℓ t 0 v = 0 := by simp [cycEmb]

private theorem cycEmb_zero_right (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (u : CyclicGrp ℓ →₀ k) : cycEmb C ℓ t u 0 = 0 := by simp [cycEmb]

private theorem cycEmb_smul_left (C : BasisComplex k) (ℓ : ℕ) {m : ℕ} (t : Fin (m + 1))
    (c : k) (u : CyclicGrp ℓ →₀ k) (v : C.B (m - t.val) →₀ k) :
    cycEmb C ℓ t (c • u) v = c • cycEmb C ℓ t u v := by
  dsimp only [cycEmb]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun q' _c₁ ↦ ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun y _c₂ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem cycEmb_finset_sum_left (C : BasisComplex k) (ℓ : ℕ) {m : ℕ}
    (t : Fin (m + 1)) (s : Finset ℕ) (f : ℕ → CyclicGrp ℓ →₀ k) (v : C.B (m - t.val) →₀ k) :
    cycEmb C ℓ t (s.sum f) v = s.sum (fun j ↦ cycEmb C ℓ t (f j) v) :=
  Finset.induction_on s (by simp [cycEmb_zero_left]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, cycEmb_add_left, ih, Finset.sum_insert ha]

private theorem cycDiff_emb (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] {m : ℕ} (t : Fin (m + 2))
    (u : CyclicGrp ℓ →₀ k) (v : C.B (m + 1 - t.val) →₀ k) :
    (CyclicTensorBasis C ℓ).diffLin m (cycEmb C ℓ t u v) =
    (if ht : 0 < t.val then
      cycEmb C ℓ ⟨t.val - 1, by have := t.isLt; omega⟩
        (Finsupp.linearCombination k (cycDR k ℓ (t.val - 1)) u)
        ((by omega : m + 1 - t.val = m - (t.val - 1)) ▸ v)
    else 0) +
    (if hu : 0 < m + 1 - t.val then
      ((-1 : ℤ) ^ t.val) • cycEmb C ℓ ⟨t.val, by omega⟩ u
        ((by omega : m + 1 - t.val - 1 = m - t.val) ▸
          C.diffLin (m + 1 - t.val - 1)
            ((by omega : m + 1 - t.val = (m + 1 - t.val - 1) + 1) ▸ v))
    else 0) := by
  have hcast_zero : ∀ {a b : ℕ} (h : a = b), (h ▸ (0 : C.B a →₀ k) : C.B b →₀ k) = 0 := by
    rintro _ _ rfl; rfl
  have hcast_add : ∀ {a b : ℕ} (h : a = b) (w₁ w₂ : C.B a →₀ k),
      (h ▸ (w₁ + w₂) : C.B b →₀ k) = (h ▸ w₁) + (h ▸ w₂) := by rintro _ _ rfl _ _; rfl
  have hcast_single : ∀ {a b : ℕ} (h : a = b) (u : C.B a) (c : k),
      (h ▸ Finsupp.single u c : C.B b →₀ k) = Finsupp.single (h ▸ u) c := by
    rintro _ _ rfl _ _; rfl
  induction u using Finsupp.induction_linear with
  | zero => simp [cycEmb_zero_left]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [cycEmb_add_left, map_add, hu₁, hu₂, map_add]
    split_ifs <;> simp [cycEmb_add_left, smul_add] ; abel
  | single q' c₁ =>
    induction v using Finsupp.induction_linear with
    | zero => simp [cycEmb_zero_right, hcast_zero]
    | add v₁ v₂ hv₁ hv₂ =>
      rw [cycEmb_add_right, map_add, hv₁, hv₂]
      split_ifs
      · simp only [hcast_add, map_add]
        rw [cycEmb_add_right C ℓ ⟨t.val - 1, _⟩, cycEmb_add_right C ℓ ⟨t.val, _⟩, smul_add]; abel
      · simp only [hcast_add]
        rw [cycEmb_add_right C ℓ ⟨t.val - 1, _⟩]; abel
      · simp only [hcast_add, map_add]
        rw [cycEmb_add_right C ℓ ⟨t.val, _⟩, smul_add]; abel
      · simp
    | single y c₂ =>
      have hsingle_emb : cycEmb C ℓ t (Finsupp.single q' c₁) (Finsupp.single y c₂) =
          (c₁ * c₂) • Finsupp.single ⟨t, (q', y)⟩ (1 : k) := by
        simp [cycEmb, Finsupp.smul_single]
      rw [hsingle_emb, map_smul, BasisComplex.diffLin_single, one_smul]
      change (c₁ * c₂) • (cyclicTensorHoriz C ℓ m ⟨t, (q', y)⟩ +
        cyclicTensorVert C ℓ m ⟨t, (q', y)⟩) = _
      rw [smul_add]
      congr 1
      · unfold cyclicTensorHoriz; dsimp only
        by_cases ht : 0 < t.val
        · rw [dite_eq_left ht, dite_eq_left ht, Finsupp.linearCombination_single]
          rw [cycEmb_smul_left C ℓ ⟨t.val - 1, by have := t.isLt; omega⟩ c₁, hcast_single]
          by_cases he : Even (t.val - 1)
          · rw [ite_eq_left he]
            dsimp only [cycDR, cycEmb]
            rw [ite_eq_left he,
              Finsupp.sum_sub_index (fun _ _ _ ↦ by
                rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), sub_mul, Finsupp.single_sub]),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              smul_sub, smul_sub, Finsupp.smul_single, Finsupp.smul_single,
              Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
              mul_one, one_mul]
          · rw [ite_eq_right he]
            dsimp only [cycDR]
            rw [ite_eq_right he, cycEmb_finset_sum_left C ℓ ⟨t.val - 1, _⟩ (Finset.range ℓ)
              (fun j ↦ Finsupp.single (cyclicGrpGen ℓ ^ j * q') 1),
              Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [cycEmb]
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
                mul_one, one_mul]
        · rw [dite_eq_right ht, dite_eq_right ht, smul_zero]
      · unfold cyclicTensorVert; dsimp only
        by_cases hu : 0 < m + 1 - t.val
        · rw [dite_eq_left hu, dite_eq_left hu, hcast_single, BasisComplex.diffLin_single]
          have hcast_d : ∀ (a : ℕ) (h : a = m - t.val) (w : C.B a →₀ k),
              cycEmb C ℓ ⟨t.val, by omega⟩ (Finsupp.single q' c₁) (h ▸ w) =
              c₁ • w.sum fun z c₃ ↦
                Finsupp.single (⟨⟨t.val, by omega⟩, (q', h ▸ z)⟩ :
                  CyclicTensorB C ℓ m) c₃ := by
            rintro _ rfl w
            dsimp only [cycEmb]
            rw [Finsupp.sum_single_index (by simp), Finsupp.smul_sum]
            refine Finsupp.sum_congr fun z _c₃ ↦ by rw [Finsupp.smul_single, smul_eq_mul]
          rw [hcast_d (m + 1 - t.val - 1) (by omega), Finsupp.sum_smul_index' (by simp),
            Finsupp.smul_sum, Finsupp.smul_sum, Finsupp.smul_sum, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun z _c₃ ↦ by
            rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
              Finsupp.smul_single, zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul,
              smul_eq_mul, smul_eq_mul]
            congr 1; ring
        · rw [dite_eq_right hu, dite_eq_right hu, smul_zero]

private theorem cycH_emb {C : BasisComplex k} (sC : BasisContraction C) (ℓ : ℕ)
    {m : ℕ} (t : Fin (m + 1)) (u : CyclicGrp ℓ →₀ k) (v : C.B (m - t.val) →₀ k) :
    Finsupp.linearCombination k (cyclicTensorHomotopy sC ℓ m) (cycEmb C ℓ t u v) =
    cycEmb C ℓ t.succ (Finsupp.linearCombination k (cycSR k ℓ t.val) u)
      ((sub_succ_eq m t.val) ▸ v) +
    if ht0 : t.val = 0 then
      (u.sum fun _ c ↦ c) • cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
        (sC.homLin m ((by omega : m - t.val = m) ▸ v))
    else 0 := by
  have hcast_zero : ∀ {a b : ℕ} (h : a = b), (h ▸ (0 : C.B a →₀ k) : C.B b →₀ k) = 0 := by
    rintro _ _ rfl; rfl
  have hcast_add : ∀ {a b : ℕ} (h : a = b) (w₁ w₂ : C.B a →₀ k),
      (h ▸ (w₁ + w₂) : C.B b →₀ k) = (h ▸ w₁) + (h ▸ w₂) := by rintro _ _ rfl _ _; rfl
  have hcast_single : ∀ {a b : ℕ} (h : a = b) (u : C.B a) (c : k),
      (h ▸ Finsupp.single u c : C.B b →₀ k) = Finsupp.single (h ▸ u) c := by
    rintro _ _ rfl _ _; rfl
  induction u using Finsupp.induction_linear with
  | zero => simp [cycEmb_zero_left]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [cycEmb_add_left, map_add, hu₁, hu₂, map_add, cycEmb_add_left C ℓ t.succ]
    split_ifs
    · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), add_smul]; abel
    · abel
  | single q' c₁ =>
    induction v using Finsupp.induction_linear with
    | zero =>
      rw [cycEmb_zero_right, map_zero, hcast_zero, cycEmb_zero_right C ℓ t.succ, zero_add]
      split_ifs with ht0
      · rw [hcast_zero, map_zero, cycEmb_zero_right C ℓ ⟨0, Nat.zero_lt_succ _⟩, smul_zero]
      · rfl
    | add v₁ v₂ hv₁ hv₂ =>
      rw [cycEmb_add_right, map_add, hv₁, hv₂]
      simp only [hcast_add, map_add]
      rw [cycEmb_add_right C ℓ t.succ]
      split_ifs
      · rw [cycEmb_add_right C ℓ ⟨0, Nat.zero_lt_succ _⟩, smul_add]; abel
      · abel
    | single y c₂ =>
      have hsingle_emb : cycEmb C ℓ t (Finsupp.single q' c₁) (Finsupp.single y c₂) =
          (c₁ * c₂) • Finsupp.single ⟨t, (q', y)⟩ (1 : k) := by
        simp [cycEmb, Finsupp.smul_single]
      rw [hsingle_emb, map_smul, Finsupp.linearCombination_single, one_smul]
      dsimp only [cyclicTensorHomotopy]
      rw [smul_add]
      congr 1
      · rw [Finsupp.linearCombination_single, cycEmb_smul_left C ℓ t.succ c₁, hcast_single]
        dsimp only [cycSR]
        split_ifs
        · rw [cycEmb_finset_sum_left C ℓ t.succ (Finset.range (Multiplicative.toAdd q').val)
            (fun j ↦ Finsupp.single (cyclicGrpGen ℓ ^ j) 1),
            Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [cycEmb, castCB]
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
              mul_one, one_mul]
        · dsimp only [cycEmb, castCB]
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
            mul_one, one_mul]
        · simp [cycEmb_zero_left]
      · by_cases ht0 : t.val = 0
        · rw [dite_eq_left ht0, dite_eq_left ht0, hcast_single,
            BasisContraction.homLin_single, Finsupp.sum_single_index rfl]
          dsimp only [cycEmb, castCB]
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_smul_index' (by simp),
            Finsupp.smul_sum, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun z _c₃ ↦ by
            rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
              smul_eq_mul, one_mul, mul_assoc]
        · rw [dite_eq_right ht0, dite_eq_right ht0, smul_zero]

theorem cyclicTensor_contract_succ {C : BasisComplex k} (sC : BasisContraction C) (ℓ : ℕ)
    [NeZero ℓ] (n : ℕ) (b : CyclicTensorB C ℓ (n + 1)) :
    (CyclicTensorBasis C ℓ).diffLin (n + 1) (cyclicTensorHomotopy sC ℓ (n + 1) b) +
      Finsupp.linearCombination k (cyclicTensorHomotopy sC ℓ n)
        ((CyclicTensorBasis C ℓ).diff n b) = Finsupp.single b 1 := by
  rcases b with ⟨s, q, x⟩
  have hcast_heq : ∀ {a b : ℕ} (h : a = b) (w : C.B a →₀ k),
      HEq (h ▸ w : C.B b →₀ k) w := by rintro _ _ rfl _; rfl
  let Hlin (m : ℕ) := Finsupp.linearCombination k (cyclicTensorHomotopy sC ℓ m)
  have hgoal_eq : (CyclicTensorBasis C ℓ).diffLin (n + 1)
        (Hlin (n + 1) (Finsupp.single ⟨s, (q, x)⟩ 1)) +
      Hlin n ((CyclicTensorBasis C ℓ).diffLin n (Finsupp.single ⟨s, (q, x)⟩ 1)) =
      Finsupp.single ⟨s, (q, x)⟩ 1 := by
    rw [← cycEmb_single C ℓ s q x, cycH_emb, cycDiff_emb]
    rw [map_add, cycDiff_emb C ℓ (m := n + 1) s.succ, map_add,
      Finsupp.linearCombination_single, one_smul]
    by_cases hs0 : s.val = 0
    · have hs_fin : s = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hs0
      subst hs_fin
      have hpos1 : 0 < (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 1 + 1)).succ.val := by simp
      have hpos2 : 0 < n + 1 + 1 - (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 1 + 1)).succ.val := by simp
      have hpos3 : 0 < n + 1 - (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 1 + 1)).val := by simp
      rw [dite_eq_left rfl, dite_eq_right (Nat.lt_irrefl 0),
        dite_eq_left hpos1, dite_eq_left hpos2, dite_eq_left hpos3,
        Finsupp.sum_single_index rfl, one_smul, map_zero, zero_add (Hlin n _)]
      dsimp only [Fin.succ]
      rw [pow_one, neg_one_zsmul, pow_zero, one_zsmul,
        cycDiff_emb C ℓ (m := n + 1) ⟨0, Nat.zero_lt_succ _⟩,
        cycH_emb sC ℓ (m := n) ⟨0, Nat.zero_lt_succ _⟩,
        dite_eq_right (Nat.lt_irrefl 0),
        dite_eq_left (by simp : 0 < n + 1 + 1 - (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2 + 1)).val),
        dite_eq_left rfl, Finsupp.sum_single_index rfl, one_smul,
        pow_zero, one_zsmul, zero_add (cycEmb C ℓ _ _ _),
        Finsupp.linearCombination_single, one_smul]
      dsimp only [Fin.succ]
      rw [cycDR_sR_zero k ℓ q]
      have hcancel : -cycEmb C ℓ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (cycSR k ℓ 0 q)
          (C.diffLin n (Finsupp.single x (1 : k))) +
          cycEmb C ℓ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (cycSR k ℓ 0 q)
            (C.diffLin n (Finsupp.single x (1 : k))) = 0 := neg_add_cancel _
      have hcs : C.diffLin (n + 1) (sC.homLin (n + 1) (Finsupp.single x (1 : k))) +
          sC.homLin n (C.diffLin n (Finsupp.single x (1 : k))) = Finsupp.single x (1 : k) := by
        rw [BasisContraction.homLin_single, BasisComplex.diffLin_single, one_smul, one_smul]
        exact sC.contract_succ n x
      have hdiff_sR : cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩
          (Finsupp.single q (1 : k) - Finsupp.single 1 1) (Finsupp.single x 1) =
          Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (q, x)⟩ 1 -
            Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (1, x)⟩ 1 := by
        rw [sub_eq_add_neg, cycEmb_add_left, ← neg_one_smul k (Finsupp.single 1 1),
          cycEmb_smul_left, cycEmb_single, cycEmb_single, neg_one_smul, ← sub_eq_add_neg]
      have hunit_x : cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
          (C.diffLin (n + 1) (sC.homLin (n + 1) (Finsupp.single x 1))) +
          cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
            (sC.homLin n (C.diffLin n (Finsupp.single x 1))) =
          Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (1, x)⟩ 1 := by
        rw [← cycEmb_add_right, hcs, cycEmb_single]
      rw [cycEmb_single, hdiff_sR]
      calc (Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (q, x)⟩ 1 -
            Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (1, x)⟩ 1 +
            -cycEmb C ℓ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (cycSR k ℓ 0 q)
              (C.diffLin n (Finsupp.single x 1))) +
            cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
              (C.diffLin (n + 1) (sC.homLin (n + 1) (Finsupp.single x 1))) +
            (cycEmb C ℓ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (cycSR k ℓ 0 q)
              (C.diffLin n (Finsupp.single x 1)) +
              cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
                (sC.homLin n (C.diffLin n (Finsupp.single x 1))))
          = Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (q, x)⟩ 1 -
              Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (1, x)⟩ 1 +
              (-cycEmb C ℓ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (cycSR k ℓ 0 q)
                (C.diffLin n (Finsupp.single x 1)) +
                cycEmb C ℓ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (cycSR k ℓ 0 q)
                  (C.diffLin n (Finsupp.single x 1))) +
              (cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
                (C.diffLin (n + 1) (sC.homLin (n + 1) (Finsupp.single x 1))) +
                cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
                  (sC.homLin n (C.diffLin n (Finsupp.single x 1)))) := by abel
        _ = Finsupp.single ⟨⟨0, Nat.zero_lt_succ _⟩, (q, x)⟩ 1 := by
            rw [hcancel, hunit_x]; abel
    · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
      have hs_succ_pos : 0 < s.succ.val := by simp
      rw [dite_eq_right hs0, map_zero, add_zero, dite_eq_left hs_pos,
        dite_eq_left hs_succ_pos,
        cycH_emb sC ℓ (m := n) ⟨s.val - 1, by have := s.isLt; omega⟩]
      have hterm_s0 : (if ht0 : (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (n + 1)).val = 0 then
          ((Finsupp.linearCombination k (cycDR k ℓ (s.val - 1))
            (Finsupp.single q 1)).sum fun _ c ↦ c) •
            cycEmb C ℓ ⟨0, Nat.zero_lt_succ _⟩ (Finsupp.single 1 1)
              (sC.homLin n ((by change s.val - 1 = 0 at ht0; omega : n - (s.val - 1) = n) ▸
                ((by omega : n + 1 - s.val = n - (s.val - 1)) ▸ Finsupp.single x 1)))
        else 0) = 0 := by
        split_ifs with h1
        · change s.val - 1 = 0 at h1
          have hsc : ((Finsupp.linearCombination k (cycDR k ℓ (s.val - 1))
              (Finsupp.single q 1)).sum fun _ c ↦ c) = 0 := by
            rw [h1, Finsupp.linearCombination_single, one_smul, cycDR_aug_zero]
          rw [hsc, zero_smul]
        · rfl
      rw [hterm_s0, add_zero, Finsupp.linearCombination_single, one_smul]
      have hs_eq1 :
          (⟨s.succ.val - 1, by have := s.isLt; simp only [Fin.val_succ]; omega⟩ : Fin (n + 2)) =
          s := Fin.ext (by simp)
      have hs_eq2 : (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (n + 1)).succ = s :=
        Fin.ext (by simp; omega)
      have hhs_comb : cycEmb C ℓ
            ⟨s.succ.val - 1, by have := s.isLt; simp only [Fin.val_succ]; omega⟩
            (Finsupp.linearCombination k (cycDR k ℓ (s.succ.val - 1)) (cycSR k ℓ s.val q))
            ((by simp only [Fin.val_succ]; omega :
                n + 2 - s.succ.val = n + 1 - (s.succ.val - 1)) ▸
              (sub_succ_eq (n + 1) s.val ▸ Finsupp.single x (1 : k))) +
          cycEmb C ℓ (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (n + 1)).succ
            (Finsupp.linearCombination k (cycSR k ℓ (s.val - 1)) (cycDR k ℓ (s.val - 1) q))
            (sub_succ_eq n (s.val - 1) ▸
              ((by omega : n + 1 - s.val = n - (s.val - 1)) ▸ Finsupp.single x (1 : k))) =
          cycEmb C ℓ s (Finsupp.single q (1 : k)) (Finsupp.single x (1 : k)) := by
        have hstep : ∀ (a b : Fin (n + 2)) (_ha : a = s) (_hb : b = s)
            (u₁ u₂ : CyclicGrp ℓ →₀ k)
            (v₁ : C.B (n + 1 - a.val) →₀ k) (v₂ : C.B (n + 1 - b.val) →₀ k),
            HEq v₁ (Finsupp.single x (1 : k)) → HEq v₂ (Finsupp.single x (1 : k)) →
            u₁ + u₂ = Finsupp.single q (1 : k) →
            cycEmb C ℓ a u₁ v₁ + cycEmb C ℓ b u₂ v₂ =
              cycEmb C ℓ s (Finsupp.single q (1 : k)) (Finsupp.single x (1 : k)) := by
          rintro _ _ rfl rfl u₁ u₂ v₁ v₂ hv₁ hv₂ hu
          cases hv₁; cases hv₂
          rw [← cycEmb_add_left, hu]
        refine hstep _ _ hs_eq1 hs_eq2 _ _ _ _
          ((hcast_heq _ _).trans (hcast_heq _ _))
          ((hcast_heq _ _).trans (hcast_heq _ _)) ?_
        have h := cycDR_sR_succ k ℓ (s.val - 1) q
        have hss1 : s.succ.val - 1 = s.val := by simp
        have hss2 : s.val - 1 + 1 = s.val := by omega
        rw [hss1, ← hss2]
        exact h
      by_cases hu : 0 < n + 1 - s.val
      · have hu' : 0 < n + 1 + 1 - s.succ.val := by simp; omega
        rw [dite_eq_left hu', dite_eq_left hu, map_zsmul,
          cycH_emb sC ℓ (m := n) ⟨s.val, by omega⟩, dite_eq_right hs0, add_zero]
        have hcancel : ((-1 : ℤ) ^ (s.val + 1)) •
            cycEmb C ℓ ⟨s.val + 1, by have := s.isLt; omega⟩ (cycSR k ℓ s.val q)
              ((by omega : n + 1 + 1 - (s.val + 1) - 1 = n + 1 - (s.val + 1)) ▸
                C.diffLin (n + 1 + 1 - (s.val + 1) - 1)
                  ((by omega : n + 1 + 1 - (s.val + 1) = n + 1 + 1 - (s.val + 1) - 1 + 1) ▸
                    (sub_succ_eq (n + 1) s.val ▸ Finsupp.single x (1 : k)))) +
          ((-1 : ℤ) ^ s.val) •
            cycEmb C ℓ (⟨s.val, by omega⟩ : Fin (n + 1)).succ
              (Finsupp.linearCombination k (cycSR k ℓ s.val) (Finsupp.single q (1 : k)))
              (sub_succ_eq n s.val ▸
                ((by omega : n + 1 - s.val - 1 = n - s.val) ▸
                  C.diffLin (n + 1 - s.val - 1)
                    ((by omega : n + 1 - s.val = n + 1 - s.val - 1 + 1) ▸
                      Finsupp.single x (1 : k)))) = 0 := by
          rw [Finsupp.linearCombination_single, one_smul]
          have hv_eq : ((by omega : n + 1 + 1 - (s.val + 1) - 1 = n + 1 - (s.val + 1)) ▸
              C.diffLin (n + 1 + 1 - (s.val + 1) - 1)
                ((by omega : n + 1 + 1 - (s.val + 1) = n + 1 + 1 - (s.val + 1) - 1 + 1) ▸
                  (sub_succ_eq (n + 1) s.val ▸ Finsupp.single x (1 : k)))) =
            (sub_succ_eq n s.val ▸
              ((by omega : n + 1 - s.val - 1 = n - s.val) ▸
                C.diffLin (n + 1 - s.val - 1)
                  ((by omega : n + 1 - s.val = n + 1 - s.val - 1 + 1) ▸
                    Finsupp.single x (1 : k)))) := by
            have hstep : ∀ (a b : ℕ) (hab : a = b) (ha : 0 < a) (hb : 0 < b)
                (v₁ : C.B a →₀ k) (v₂ : C.B b →₀ k) (hv : HEq v₁ v₂)
                (hp1 : a - 1 = n + 1 - (s.val + 1)) (hp2 : b - 1 = n - s.val),
                (hp1 ▸ C.diffLin (a - 1) ((by omega : a = a - 1 + 1) ▸ v₁)) =
                (sub_succ_eq n s.val ▸
                  (hp2 ▸ C.diffLin (b - 1) ((by omega : b = b - 1 + 1) ▸ v₂))) := by
              rintro _ _ rfl _ _ v _ rfl _ _
              exact eq_of_heq ((hcast_heq _ _).trans
                ((hcast_heq _ _).symm.trans (hcast_heq _ _).symm))
            exact hstep (n + 1 + 1 - (s.val + 1)) (n + 1 - s.val) (by omega) hu' hu _ _
              (hcast_heq _ _) _ _
          rw [hv_eq]
          dsimp only [Fin.succ]
          rw [← add_zsmul, pow_succ, mul_neg_one, neg_add_cancel, zero_zsmul]
        rw [add_add_add_comm, hhs_comb]
        dsimp only [Fin.succ] at hcancel ⊢
        rw [hcancel, add_zero]
      · have hu' : ¬ 0 < n + 1 + 1 - s.succ.val := by simp; omega
        rw [dite_eq_right hu', dite_eq_right hu, add_zero, map_zero, add_zero]
        exact hhs_comb
  rw [BasisComplex.diffLin_single, one_smul] at hgoal_eq
  dsimp only [Hlin] at hgoal_eq
  rw [Finsupp.linearCombination_single, one_smul] at hgoal_eq
  exact hgoal_eq

/-- Explicit contracting homotopy on `CyclicTensorBasis C ℓ = R ⊗ C`. -/
@[expose] def cyclicTensorContraction {C : BasisComplex k} (sC : BasisContraction C) (ℓ : ℕ)
    [NeZero ℓ] :
    BasisContraction (CyclicTensorBasis C ℓ) where
  aug b := sC.aug (castCB (by have := b.1.isLt; omega : 0 - b.1.val = 0) b.2.2)
  unit := ⟨0, (1, sC.unit)⟩
  aug_unit := sC.aug_unit
  aug_diff b := by
    rcases b with ⟨s, q, x⟩
    change Finsupp.linearCombination k
      (fun y : CyclicTensorB C ℓ 0 ↦
        sC.aug (castCB (by have := y.1.isLt; omega : 0 - y.1.val = 0) y.2.2))
      (cyclicTensorHoriz C ℓ 0 ⟨s, (q, x)⟩ + cyclicTensorVert C ℓ 0 ⟨s, (q, x)⟩) = 0
    rw [map_add]
    have h1 : Finsupp.linearCombination k
        (fun y : CyclicTensorB C ℓ 0 ↦
          sC.aug (castCB (by have := y.1.isLt; omega : 0 - y.1.val = 0) y.2.2))
        (cyclicTensorHoriz C ℓ 0 ⟨s, (q, x)⟩) = 0 := by
      unfold cyclicTensorHoriz
      dsimp only
      by_cases hs : 0 < s.val
      · have hs1 : s.val = 1 := by have := s.isLt; omega
        rw [dite_eq_left hs, ite_eq_left (by simp [hs1])]
        rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, sub_self]
      · rw [dite_eq_right hs, map_zero]
    have h2 : Finsupp.linearCombination k
        (fun y : CyclicTensorB C ℓ 0 ↦
          sC.aug (castCB (by have := y.1.isLt; omega : 0 - y.1.val = 0) y.2.2))
        (cyclicTensorVert C ℓ 0 ⟨s, (q, x)⟩) = 0 := by
      unfold cyclicTensorVert
      dsimp only
      by_cases ht : 0 < 1 - s.val
      · have hs0 : s.val = 0 := by omega
        rw [dite_eq_left ht, map_zsmul, map_finsuppSum]
        have hsum : (C.diff (1 - s.val - 1)
            ((by omega : 1 - s.val = (1 - s.val - 1) + 1) ▸ x)).sum (fun y c ↦
              Finsupp.linearCombination k (fun z : CyclicTensorB C ℓ 0 ↦
                sC.aug (castCB (by have := z.1.isLt; omega : 0 - z.1.val = 0) z.2.2))
                (Finsupp.single (⟨⟨s.val, by omega⟩,
                  (q, (by omega : 1 - s.val - 1 = 0 - s.val) ▸ y)⟩ :
                  CyclicTensorB C ℓ 0) c)) =
            sC.augLin (C.diff 0 ((by omega : 1 - s.val = 0 + 1) ▸ x)) := by
          have hstep : ∀ (d : ℕ) (hd : d = 0 + 1) (_hd0 : 0 < d) (v : C.B d),
              (C.diff (d - 1) ((by omega : d = (d - 1) + 1) ▸ v)).sum (fun y c ↦
                Finsupp.linearCombination k (fun z : CyclicTensorB C ℓ 0 ↦
                  sC.aug (castCB (by have := z.1.isLt; omega : 0 - z.1.val = 0) z.2.2))
                  (Finsupp.single (⟨⟨s.val, by omega⟩,
                    (q, (by omega : d - 1 = 0 - s.val) ▸ y)⟩ :
                    CyclicTensorB C ℓ 0) c)) =
              sC.augLin (C.diff 0 (hd ▸ v)) := by
            rintro _ rfl _ v
            rw [BasisContraction.augLin_eq, Finsupp.linearCombination_apply]
            refine Finsupp.sum_congr fun y _c ↦ ?_
            rw [Finsupp.linearCombination_single]
            congr 2
            dsimp only [castCB]
            exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
          exact hstep (1 - s.val) (by omega) ht x
        rw [hsum]
        let x1 : C.B (0 + 1) := (by omega : 1 - s.val = 0 + 1) ▸ x
        have haug0 : sC.augLin (C.diff 0 x1) = 0 := by
          rw [BasisContraction.augLin_eq, Finsupp.linearCombination_apply]
          exact sC.aug_diff x1
        rw [haug0, smul_zero]
      · rw [dite_eq_right ht, map_zero]
    rw [h1, h2, add_zero]
  homotopy := cyclicTensorHomotopy sC ℓ
  contract_zero b := by
    rcases b with ⟨s, q, x⟩
    have hs0 : s.val = 0 := by have := s.isLt; omega
    have hpow_q : cyclicGrpGen ℓ ^ (Multiplicative.toAdd q).val = q := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_cyclicGrpGen]
    change (CyclicTensorBasis C ℓ).diffLin 0
      ((if Even s.val then ∑ j ∈ Finset.range (Multiplicative.toAdd q).val,
          Finsupp.single (⟨s.succ, (cyclicGrpGen ℓ ^ j, castCB (sub_succ_eq 0 s.val) x)⟩ :
            CyclicTensorB C ℓ 1) (1 : k)
        else if (Multiplicative.toAdd q).val = ℓ - 1 then
          Finsupp.single (⟨s.succ, (1, castCB (sub_succ_eq 0 s.val) x)⟩ :
            CyclicTensorB C ℓ 1) (1 : k)
        else 0) +
       if _hs : s.val = 0 then
         (sC.homotopy 0 (castCB (by omega : 0 - s.val = 0) x)).sum fun y c ↦
           Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB C ℓ 1) c
       else 0) = _
    rw [ite_eq_left (by rw [hs0]; exact Even.zero), dite_eq_left hs0, map_add, map_sum]
    have h1 : ∑ j ∈ Finset.range (Multiplicative.toAdd q).val,
        (CyclicTensorBasis C ℓ).diffLin 0
          (Finsupp.single (⟨s.succ, (cyclicGrpGen ℓ ^ j, castCB (sub_succ_eq 0 s.val) x)⟩ :
            CyclicTensorB C ℓ 1) (1 : k)) =
        Finsupp.single (⟨s, (q, x)⟩ : CyclicTensorB C ℓ 0) (1 : k) -
          Finsupp.single (⟨0, (1, castCB (by omega : 0 - s.val = 0) x)⟩ :
            CyclicTensorB C ℓ 0) (1 : k) := by
      have hterm : ∀ j : ℕ,
          (CyclicTensorBasis C ℓ).diffLin 0
            (Finsupp.single (⟨s.succ, (cyclicGrpGen ℓ ^ j, castCB (sub_succ_eq 0 s.val) x)⟩ :
              CyclicTensorB C ℓ 1) (1 : k)) =
          Finsupp.single (⟨s, (cyclicGrpGen ℓ ^ (j + 1), x)⟩ : CyclicTensorB C ℓ 0) (1 : k) -
            Finsupp.single (⟨s, (cyclicGrpGen ℓ ^ j, x)⟩ : CyclicTensorB C ℓ 0) (1 : k) :=
        fun j ↦ by
        rw [BasisComplex.diffLin_single, one_smul]
        change cyclicTensorHoriz C ℓ 0 _ + cyclicTensorVert C ℓ 0 _ = _
        have hv0 : cyclicTensorVert C ℓ 0
            ⟨s.succ, (cyclicGrpGen ℓ ^ j, castCB (sub_succ_eq 0 s.val) x)⟩ = 0 := by
          unfold cyclicTensorVert; simp
        rw [hv0, add_zero]
        unfold cyclicTensorHoriz; dsimp only
        rw [dite_eq_left (by simp), ite_eq_left (by simp), ← pow_succ']
        have hs_eq : (⟨s.succ.val - 1, by have := s.isLt; omega⟩ : Fin 1) = s :=
          Fin.ext (by simp)
        have hpair : ∀ q'' : CyclicGrp ℓ,
            (⟨⟨s.succ.val - 1, by have := s.isLt; simp only [Fin.val_succ]; omega⟩, (q'',
              (by simp : 1 - s.succ.val = 0 - (s.succ.val - 1)) ▸
                castCB (sub_succ_eq 0 s.val) x)⟩ : CyclicTensorB C ℓ 0) =
            ⟨s, (q'', x)⟩ := fun q'' ↦ by
          refine Sigma.ext hs_eq ?_
          have hstep : ∀ (a : Fin 1) (ha : a = s) (y : C.B (0 - a.val)),
              HEq y x → HEq (q'', y) (q'', x) := by
            rintro _ rfl _ h; cases h; rfl
          exact hstep _ hs_eq _ ((eqRec_heq _ _).trans (eqRec_heq _ _))
        rw [hpair, hpair]
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun j ↦ Finsupp.single
        (⟨s, (cyclicGrpGen ℓ ^ j, x)⟩ : CyclicTensorB C ℓ 0) (1 : k)), hpow_q, pow_zero]
      congr 1; congr 1
      have hs_fin : s = 0 := Fin.ext hs0
      subst hs_fin; rfl
    have h2 : (CyclicTensorBasis C ℓ).diffLin 0
        ((sC.homotopy 0 (castCB (by omega : 0 - s.val = 0) x)).sum fun y c ↦
          Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB C ℓ 1) c) =
        Finsupp.single (⟨0, (1, castCB (by omega : 0 - s.val = 0) x)⟩ :
          CyclicTensorB C ℓ 0) (1 : k) -
          Finsupp.single (⟨0, (1, sC.unit)⟩ : CyclicTensorB C ℓ 0)
            (sC.aug (castCB (by omega : 0 - s.val = 0) x)) := by
      have hlin : ∀ u : C.B 1 →₀ k,
          (CyclicTensorBasis C ℓ).diffLin 0 (u.sum fun y c ↦
            Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB C ℓ 1) c) =
          (C.diffLin 0 u).sum fun z c ↦
            Finsupp.single (⟨0, (1, z)⟩ : CyclicTensorB C ℓ 0) c := fun u ↦ by
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
            map_add, hu₁, hu₂, map_add,
            Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add])]
        | single y c =>
          rw [Finsupp.sum_single_index (by simp), BasisComplex.diffLin_single,
            BasisComplex.diffLin_single, Finsupp.sum_smul_index' (by simp)]
          have hdiff0 : (CyclicTensorBasis C ℓ).diff 0 ⟨0, (1, y)⟩ =
              (C.diff 0 y).sum fun z c' ↦ Finsupp.single ⟨0, (1, z)⟩ c' := by
            change cyclicTensorHoriz C ℓ 0 ⟨0, (1, y)⟩ + cyclicTensorVert C ℓ 0 ⟨0, (1, y)⟩ = _
            have hh0 : cyclicTensorHoriz C ℓ 0 ⟨0, (1, y)⟩ = 0 := by
              unfold cyclicTensorHoriz; simp
            rw [hh0, zero_add]
            unfold cyclicTensorVert; simp
          rw [hdiff0, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun z _c' ↦ by rw [Finsupp.smul_single]
      rw [hlin, sC.contract_zero,
        Finsupp.sum_sub_index (fun _ _ _ ↦ by simp [Finsupp.single_sub]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    rw [h1, h2, sub_add_sub_cancel]
  contract_succ := cyclicTensor_contract_succ sC ℓ

@[simp]
theorem cyclicTensorContraction_aug {C : BasisComplex k} (sC : BasisContraction C) (ℓ : ℕ)
    [NeZero ℓ] (b : CyclicTensorB C ℓ 0) :
    (cyclicTensorContraction sC ℓ).aug b =
      sC.aug (castCB (by have := b.1.isLt; omega : 0 - b.1.val = 0) b.2.2) := rfl

end CyclicTensor

end PaperLib.Algebra.KTheory.QuillenFiniteField
