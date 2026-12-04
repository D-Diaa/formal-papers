module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2PowCategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

import Mathlib.Tactic.Ring

/-!
# Self-Dual Rigid, Pivotal, Spherical, and Ribbon Structure on `G2PowCat`

Equips the braided monoidal category `G2PowCat v hv hv2` with:
- self-dual `ExactPairing X X`, `RigidCategory`, and strict `PivotalCategory`;
- `SphericalCategory` via `powLeftTrace_eq_powRightTrace_of_lusModHom`;
- `RibbonCategory` for `balancedOfBraidedPivotal (G2PowCat v hv hv2)` proved universally by
  induction on tensor length using `g2FundEv_comp_braiding`, `rightDualTensorIso_hom_naturality`,
  and `TauCeti.whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation`;
- `twist_singular`: the ribbon twist acts on any singular vector of weight `μ` by
  `v ^ g2WeightForm3 μ (μ + (2, 2))`;
- `hopfLinkPow` and `partialTraceDoubleBraidPow`, proving Hopf link symmetry (`hopfLinkPow_symm`)
  and the exact weighted character action on singular vectors
  (`partialTraceDoubleBraidPow_singular`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing TauCeti

namespace CategoryTheory

namespace G2Quantum

namespace G2PowCat

variable {F : Type} [Field F] {v : Fˣ} {hv : ValidParam v} {hv2 : (v : F) ^ 2 + 1 ≠ 0}

private lemma snake_left_comp {n : ℕ}
    (ev : (g2FundPowIdx n × g2FundPowIdx n → F) →ₗ[F] g2FundPowIdx 0 → F)
    (coev : (g2FundPowIdx 0 → F) →ₗ[F] g2FundPowIdx n × g2FundPowIdx n → F) :
    (permLin (g2SplitEquiv 0 n).symm ∘ₗ
        kronMap (ev ∘ₗ permLin (g2SplitEquiv n n)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (n + n) n)) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc n n n).symm) ∘ₗ
      (permLin (g2SplitEquiv n (n + n)).symm ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm ∘ₗ coev) ∘ₗ
        permLin (g2SplitEquiv n 0)) =
      permLin (g2SplitEquiv 0 n).symm ∘ₗ
        kronMap ev LinearMap.id ∘ₗ
        assocLinInv ∘ₗ
        kronMap LinearMap.id coev ∘ₗ
        permLin (g2SplitEquiv n 0) := by
  have h1 : kronMap (ev ∘ₗ permLin (g2SplitEquiv n n))
      (LinearMap.id : Module.End F (g2FundPowIdx n → F)) =
      kronMap ev LinearMap.id ∘ₗ kronMap (permLin (g2SplitEquiv n n)) LinearMap.id := by
    rw [kronMap_comp, LinearMap.id_comp]
  have h2 : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
      (permLin (g2SplitEquiv n n).symm ∘ₗ coev) =
      kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm) ∘ₗ kronMap LinearMap.id coev := by
    rw [kronMap_comp, LinearMap.id_comp]
  rw [h1, h2]
  have hkc : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
        (permLin (g2SplitEquiv n n)) ∘ₗ
      kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm) = LinearMap.id := by
    rw [kronMap_comp, LinearMap.id_comp, permLin_comp_symm, kronMap_id]
  calc _ = permLin (g2SplitEquiv 0 n).symm ∘ₗ
        kronMap ev LinearMap.id ∘ₗ
        (kronMap (permLin (g2SplitEquiv n n)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (n + n) n) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc n n n).symm)) ∘ₗ
        permLin (g2SplitEquiv n (n + n)).symm ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm) ∘ₗ
        kronMap LinearMap.id coev ∘ₗ
        permLin (g2SplitEquiv n 0) := by simp only [LinearMap.comp_assoc]
    _ = permLin (g2SplitEquiv 0 n).symm ∘ₗ
        kronMap ev LinearMap.id ∘ₗ
        assocLinInv ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n)) ∘ₗ
        (permLin (g2SplitEquiv n (n + n)) ∘ₗ
          permLin (g2SplitEquiv n (n + n)).symm) ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm) ∘ₗ
        kronMap LinearMap.id coev ∘ₗ
        permLin (g2SplitEquiv n 0) := by
        rw [permLin_split_assoc_inv]; simp only [LinearMap.comp_assoc]
    _ = permLin (g2SplitEquiv 0 n).symm ∘ₗ
        kronMap ev LinearMap.id ∘ₗ
        assocLinInv ∘ₗ
        (kronMap LinearMap.id (permLin (g2SplitEquiv n n)) ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm)) ∘ₗ
        kronMap LinearMap.id coev ∘ₗ
        permLin (g2SplitEquiv n 0) := by
        rw [permLin_comp_symm, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
    _ = _ := by rw [hkc, LinearMap.id_comp]

private lemma snake_right_comp {n : ℕ}
    (ev : (g2FundPowIdx n × g2FundPowIdx n → F) →ₗ[F] g2FundPowIdx 0 → F)
    (coev : (g2FundPowIdx 0 → F) →ₗ[F] g2FundPowIdx n × g2FundPowIdx n → F) :
    (permLin (g2SplitEquiv n 0).symm ∘ₗ
        kronMap LinearMap.id (ev ∘ₗ permLin (g2SplitEquiv n n)) ∘ₗ
        permLin (g2SplitEquiv n (n + n))) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc n n n)) ∘ₗ
      (permLin (g2SplitEquiv (n + n) n).symm ∘ₗ
        kronMap (permLin (g2SplitEquiv n n).symm ∘ₗ coev) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv 0 n)) =
      permLin (g2SplitEquiv n 0).symm ∘ₗ
        kronMap LinearMap.id ev ∘ₗ
        assocLin ∘ₗ
        kronMap coev LinearMap.id ∘ₗ
        permLin (g2SplitEquiv 0 n) := by
  have h1 : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
      (ev ∘ₗ permLin (g2SplitEquiv n n)) =
      kronMap LinearMap.id ev ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv n n)) := by
    rw [kronMap_comp, LinearMap.id_comp]
  have h2 : kronMap (permLin (g2SplitEquiv n n).symm ∘ₗ coev)
      (LinearMap.id : Module.End F (g2FundPowIdx n → F)) =
      kronMap (permLin (g2SplitEquiv n n).symm) LinearMap.id ∘ₗ kronMap coev LinearMap.id := by
    rw [kronMap_comp, LinearMap.id_comp]
  rw [h1, h2]
  have hkc : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
        (permLin (g2SplitEquiv n n)) ∘ₗ
      kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm) = LinearMap.id := by
    rw [kronMap_comp, LinearMap.id_comp, permLin_comp_symm, kronMap_id]
  calc _ = permLin (g2SplitEquiv n 0).symm ∘ₗ
        kronMap LinearMap.id ev ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n)) ∘ₗ
        permLin (g2SplitEquiv n (n + n)) ∘ₗ
        (permLin (g2CastIdx (Nat.add_assoc n n n)) ∘ₗ
          permLin (g2SplitEquiv (n + n) n).symm ∘ₗ
          kronMap (permLin (g2SplitEquiv n n).symm) LinearMap.id) ∘ₗ
        kronMap coev LinearMap.id ∘ₗ
        permLin (g2SplitEquiv 0 n) := by simp only [LinearMap.comp_assoc]
    _ = permLin (g2SplitEquiv n 0).symm ∘ₗ
        kronMap LinearMap.id ev ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n)) ∘ₗ
        (permLin (g2SplitEquiv n (n + n)) ∘ₗ
          permLin (g2SplitEquiv n (n + n)).symm) ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm) ∘ₗ
        assocLin ∘ₗ kronMap coev LinearMap.id ∘ₗ
        permLin (g2SplitEquiv 0 n) := by
        rw [permLin_assoc_split_symm]; simp only [LinearMap.comp_assoc]
    _ = permLin (g2SplitEquiv n 0).symm ∘ₗ
        kronMap LinearMap.id ev ∘ₗ
        (kronMap LinearMap.id (permLin (g2SplitEquiv n n)) ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv n n).symm)) ∘ₗ
        assocLin ∘ₗ kronMap coev LinearMap.id ∘ₗ
        permLin (g2SplitEquiv 0 n) := by
        rw [permLin_comp_symm, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
    _ = _ := by rw [hkc, LinearMap.id_comp]

instance instExactPairingSelf (X : G2PowCat v hv hv2) : ExactPairing X X where
  coevaluation' := coevLusHom hv2 X.len
  evaluation' := evLusHom v X.len
  coevaluation_evaluation' := by
    apply G2LusModHom.ext
    refine linMap_ext_single fun a c ↦ ?_
    have hL : ((X ◁ coevLusHom hv2 X.len ≫ (α_ X X X).inv ≫
        evLusHom v X.len ▷ X) : X ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ X).toFun (Pi.single a 1) c =
        ∑ b : g2FundPowIdx X.len,
          evPowLin v X.len (Pi.single (a, b) 1) () *
            coevPowLin v X.len (Pi.single () 1) (b, (g2CastIdx (Nat.zero_add X.len)) c) := by
      have hLHS_comp := snake_left_comp (ev := (evPowLin v X.len :
          (g2FundPowIdx X.len × g2FundPowIdx X.len → F) →ₗ[F] g2FundPowIdx 0 → F))
        (coev := (coevPowLin v X.len :
          (g2FundPowIdx 0 → F) →ₗ[F] g2FundPowIdx X.len × g2FundPowIdx X.len → F))
      have hstep : ((X ◁ coevLusHom hv2 X.len ≫ (α_ X X X).inv ≫
          evLusHom v X.len ▷ X) : X ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ X).toFun (Pi.single a 1) c =
          kronMap (evPowLin v X.len) LinearMap.id
            (assocLinInv (kronMap LinearMap.id (coevPowLin v X.len) (Pi.single (a, ()) 1)))
            ((), g2CastIdx (Nat.zero_add X.len) c) := by
        have happ := congrFun (LinearMap.congr_fun hLHS_comp (Pi.single a 1)) c
        have hc : g2SplitEquiv 0 X.len c = ((), g2CastIdx (Nat.zero_add X.len) c) := by
          ext
          · rfl
          · exact (g2SplitEquiv_leftUnitor X.len c).trans
              (by rw [g2LeftUnitorIdx_eq_castIdx])
        have hps : permLin (F := F) (g2SplitEquiv X.len 0) (Pi.single a 1) =
            Pi.single (g2SplitEquiv X.len 0 a) 1 := permLin_single _ _
        refine happ.trans ?_
        change (kronMap (evPowLin v X.len) LinearMap.id
            (assocLinInv (kronMap LinearMap.id (coevPowLin v X.len)
              (permLin (g2SplitEquiv X.len 0) (Pi.single a 1))))) (g2SplitEquiv 0 X.len c) = _
        have ha : (g2SplitEquiv X.len 0 a : g2FundPowIdx X.len × Unit) = (a, ()) := rfl
        have h1 := congrArg (fun f ↦ kronMap (evPowLin v X.len) LinearMap.id
            (assocLinInv (kronMap LinearMap.id (coevPowLin v X.len) f))
            (g2SplitEquiv 0 X.len c)) hps
        have h2 := congrArg (fun q ↦ kronMap (evPowLin v X.len) LinearMap.id
            (assocLinInv (kronMap LinearMap.id (coevPowLin v X.len)
              (Pi.single (a, ()) 1))) q) hc
        exact h1.trans (ha ▸ h2)
      rw [hstep]
      have hk : kronMap (LinearMap.id : Module.End F (g2FundPowIdx X.len → F))
          (coevPowLin v X.len) (Pi.single (a, ()) 1) =
          ∑ p : g2FundPowIdx X.len,
            coevPowCoeff v p • Pi.single (a, (p, revPow X.len p)) (1 : F) := by
        funext ⟨x, ⟨p, q⟩⟩
        rw [kronMap_single, LinearMap.id_apply, coevPowLin_single]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single p]
        · by_cases hx : x = a <;> by_cases hq : q = revPow X.len p <;> simp [hx, hq]
        · intro p' _ hp'; simp [Ne.symm hp']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hk, map_sum, map_sum, Finset.sum_apply]
      simp_rw [map_smul, assocLinInv_single, Pi.smul_apply, smul_eq_mul, kronMap_single,
        LinearMap.id_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [coevPowLin_single]
      by_cases hcb : g2CastIdx (Nat.zero_add X.len) c = revPow X.len b
      · simp only [hcb, Pi.single_eq_same, one_mul, ↓reduceIte, mul_comm]
      · simp only [Pi.single_eq_of_ne hcb, hcb, ↓reduceIte, mul_zero]
    rw [hL, g2Pow_snake_left hv2 X.len a (g2CastIdx (Nat.zero_add X.len) c)]
    change (if g2CastIdx (Nat.zero_add X.len) c = a then 1 else 0) =
      (permLin (g2CastIdx (Nat.zero_add X.len).symm) ∘ₗ
        permLin (g2CastIdx (Nat.add_zero X.len))) (Pi.single a 1) c
    simp only [LinearMap.comp_apply, permLin_single, permLin_apply, Pi.single_apply]
    rfl
  evaluation_coevaluation' := by
    apply G2LusModHom.ext
    refine linMap_ext_single (ι := g2FundPowIdx (0 + X.len)) (κ := g2FundPowIdx X.len)
      fun a c ↦ ?_
    have hL : ((coevLusHom hv2 X.len ▷ X ≫ (α_ X X X).hom ≫
        X ◁ evLusHom v X.len) : 𝟙_ _ ⊗ X ⟶ X ⊗ 𝟙_ _).toFun (Pi.single a 1) c =
        ∑ b : g2FundPowIdx X.len,
          coevPowLin v X.len (Pi.single () 1) (c, b) *
            evPowLin v X.len (Pi.single (b, g2CastIdx (Nat.zero_add X.len) a) 1) () := by
      have hLHS_comp := snake_right_comp (ev := (evPowLin v X.len :
          (g2FundPowIdx X.len × g2FundPowIdx X.len → F) →ₗ[F] g2FundPowIdx 0 → F))
        (coev := (coevPowLin v X.len :
          (g2FundPowIdx 0 → F) →ₗ[F] g2FundPowIdx X.len × g2FundPowIdx X.len → F))
      have hstep : ((coevLusHom hv2 X.len ▷ X ≫ (α_ X X X).hom ≫
          X ◁ evLusHom v X.len) : 𝟙_ _ ⊗ X ⟶ X ⊗ 𝟙_ _).toFun (Pi.single a 1) c =
          kronMap LinearMap.id (evPowLin v X.len)
            (assocLin (kronMap (coevPowLin v X.len) LinearMap.id
              (Pi.single ((), g2CastIdx (Nat.zero_add X.len) a) 1))) (c, ()) := by
        have happ := congrFun (LinearMap.congr_fun hLHS_comp (Pi.single a 1)) c
        have ha : g2SplitEquiv 0 X.len a = ((), g2CastIdx (Nat.zero_add X.len) a) := by
          ext
          · rfl
          · exact (g2SplitEquiv_leftUnitor X.len a).trans (by rw [g2LeftUnitorIdx_eq_castIdx])
        have hps : permLin (F := F) (g2SplitEquiv 0 X.len) (Pi.single a 1) =
            Pi.single (g2SplitEquiv 0 X.len a) 1 := permLin_single _ _
        refine happ.trans ?_
        change (kronMap LinearMap.id (evPowLin v X.len)
            (assocLin (kronMap (coevPowLin v X.len) LinearMap.id
              (permLin (g2SplitEquiv 0 X.len) (Pi.single a 1))))) (g2SplitEquiv X.len 0 c) = _
        have h1 := congrArg (fun f ↦ kronMap LinearMap.id (evPowLin v X.len)
            (assocLin (kronMap (coevPowLin v X.len) LinearMap.id f))
            (g2SplitEquiv X.len 0 c)) hps
        have h2 := congrArg (fun q ↦ kronMap LinearMap.id (evPowLin v X.len)
            (assocLin (kronMap (coevPowLin v X.len) LinearMap.id (Pi.single q 1)))
            (g2SplitEquiv X.len 0 c)) ha
        exact h1.trans h2
      rw [hstep]
      have hk : kronMap (coevPowLin v X.len)
          (LinearMap.id : Module.End F (g2FundPowIdx X.len → F))
          (Pi.single ((), g2CastIdx (Nat.zero_add X.len) a) 1) =
          ∑ p : g2FundPowIdx X.len,
            coevPowCoeff v p •
              Pi.single ((p, revPow X.len p), g2CastIdx (Nat.zero_add X.len) a) (1 : F) := by
        funext ⟨⟨p, q⟩, y⟩
        rw [kronMap_single, LinearMap.id_apply, coevPowLin_single]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single p]
        · by_cases hy : y = g2CastIdx (Nat.zero_add X.len) a <;>
            by_cases hq : q = revPow X.len p <;> simp [hy, hq]
        · intro p' _ hp'; simp [Ne.symm hp']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hk, map_sum, map_sum, Finset.sum_apply]
      simp_rw [map_smul, assocLin_single, Pi.smul_apply, smul_eq_mul, kronMap_single,
        LinearMap.id_apply]
      rw [Finset.sum_eq_single c]
      · rw [Pi.single_eq_same, one_mul]
        rw [Finset.sum_eq_single (revPow X.len c)]
        · simp only [coevPowLin_single, ↓reduceIte]
        · intro b _ hne; simp only [coevPowLin_single, hne, ↓reduceIte, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro p _ hpc; rw [Pi.single_eq_of_ne (Ne.symm hpc), zero_mul, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL, g2Pow_snake_right hv2 X.len c (g2CastIdx (Nat.zero_add X.len) a)]
    change (if g2CastIdx (Nat.zero_add X.len) a = c then 1 else 0) =
      (permLin (g2CastIdx (Nat.add_zero X.len).symm) ∘ₗ
        permLin (g2CastIdx (Nat.zero_add X.len))) (Pi.single a 1) c
    simp only [LinearMap.comp_apply, permLin_single, permLin_apply, Pi.single_apply]
    change (if g2CastIdx (Nat.zero_add X.len) a = c then (1 : F) else 0) =
      if c = g2CastIdx (Nat.zero_add X.len) a then 1 else 0
    simp only [eq_comm]

instance instHasRightDual (X : G2PowCat v hv hv2) : HasRightDual X where
  rightDual := X
  exact := instExactPairingSelf X

instance instHasLeftDual (X : G2PowCat v hv hv2) : HasLeftDual X where
  leftDual := X
  exact := instExactPairingSelf X

instance instRigidCategory : RigidCategory (G2PowCat v hv hv2) where
  rightDual X := instHasRightDual X
  leftDual X := instHasLeftDual X

@[simp] lemma rightDual_eq (X : G2PowCat v hv hv2) : (Xᘁ : G2PowCat v hv hv2) = X := rfl

@[simp] lemma leftDual_eq (X : G2PowCat v hv hv2) : (ᘁX : G2PowCat v hv hv2) = X := rfl

/-- The categorical right adjoint mate `fᘁ` in `G2PowCat` equals `powMate v f.toFun`. -/
lemma rightAdjointMate_toFun {X Y : G2PowCat v hv hv2} (f : X ⟶ Y) :
    (fᘁ).toFun = powMate v f.toFun := by
  have hspec := congrArg G2LusModHom.toFun (rightAdjointMate_comp_evaluation f)
  change (evPowLin v X.len ∘ₗ permLin (g2SplitEquiv X.len X.len)) ∘ₗ
      (permLin (g2SplitEquiv X.len X.len).symm ∘ₗ
        kronMap (fᘁ).toFun LinearMap.id ∘ₗ
        permLin (g2SplitEquiv Y.len X.len)) =
      (evPowLin v Y.len ∘ₗ permLin (g2SplitEquiv Y.len Y.len)) ∘ₗ
      (permLin (g2SplitEquiv Y.len Y.len).symm ∘ₗ
        kronMap LinearMap.id f.toFun ∘ₗ
        permLin (g2SplitEquiv Y.len X.len)) at hspec
  have hcomp : evPowLin v X.len ∘ₗ kronMap (fᘁ).toFun LinearMap.id =
      evPowLin v Y.len ∘ₗ kronMap LinearMap.id f.toFun := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun hspec (permLin (g2SplitEquiv Y.len X.len).symm x)
    have hYX := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv Y.len X.len)) x
    have hXX := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len X.len))
      (kronMap (fᘁ).toFun LinearMap.id x)
    have hYY := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv Y.len Y.len))
      (kronMap LinearMap.id f.toFun x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 hYX hXX hYY ⊢
    rw [hYX, hXX, hYY] at h1
    exact h1
  have hwt_mate : ∀ q p, powMate v f.toFun (Pi.single q 1) p ≠ 0 → g2PowWt p = g2PowWt q := by
    intro q p hne
    rw [powMate_single] at hne
    have hfn : f.toFun (Pi.single (revPow X.len p) 1) (revPow Y.len q) ≠ 0 :=
      right_ne_zero_of_mul hne
    have hw := f.map_wt (revPow X.len p) (revPow Y.len q) hfn
    rw [g2PowWt_revPow, g2PowWt_revPow, neg_inj] at hw
    exact hw.symm
  change ((fᘁ).toFun : (g2FundPowIdx Y.len → F) →ₗ[F] (g2FundPowIdx X.len → F)) =
    powMate v f.toFun
  refine linMap_ext_single (ι := g2FundPowIdx Y.len) (κ := g2FundPowIdx X.len) fun q p ↦ ?_
  have heq := congrFun (congrArg (fun L ↦ L (Pi.single (q, revPow X.len p) (1 : F))) hcomp) ()
  have hmate_ev := evPowLin_powMate hv2 (powMate v f.toFun) hwt_mate q (revPow X.len p)
  rw [powMate_powMate_eq_self hv2 f.toFun f.map_wt] at hmate_ev
  have heq2 : evPowLin v X.len (kronMap (fᘁ).toFun LinearMap.id
      (Pi.single (q, revPow X.len p) 1)) () =
      evPowLin v X.len (kronMap (powMate v f.toFun) LinearMap.id
        (Pi.single (q, revPow X.len p) 1)) () :=
    heq.trans hmate_ev.symm
  have eval_kron (g : (g2FundPowIdx Y.len → F) →ₗ[F] (g2FundPowIdx X.len → F)) :
      evPowLin v X.len (kronMap g LinearMap.id (Pi.single (q, revPow X.len p) 1)) () =
        evPowCoeff v p * g (Pi.single q 1) p := by
    change ∑ r : g2FundPowIdx X.len, evPowCoeff v r *
        (kronMap g (LinearMap.id : Module.End F (g2FundPowIdx X.len → F))
          (Pi.single (q, revPow X.len p) 1) (r, revPow X.len r)) = _
    simp_rw [kronMap_single, LinearMap.id_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hne
      have h' : revPow X.len r ≠ revPow X.len p := fun h ↦ hne ((revPow X.len).injective h)
      rw [Pi.single_eq_of_ne h', mul_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [eval_kron (fᘁ).toFun, eval_kron (powMate v f.toFun)] at heq2
  have hev_ne : evPowCoeff v p ≠ 0 := by
    intro h0
    have h1 := evPowCoeff_mul_coevPowCoeff_rev hv2 p
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hev_ne heq2

private lemma castHom_mate {X Y : G2PowCat v hv hv2} (h : X.len = Y.len) :
    @CategoryTheory.rightAdjointMate (G2PowCat v hv hv2) _ _ X Y _ _
      (G2LusModHom.castHom v h) = G2LusModHom.castHom v h.symm := by
  rcases X with ⟨a⟩; rcases Y with ⟨b⟩; dsimp only at h; subst h
  have heq : (G2LusModHom.castHom v rfl : (⟨a⟩ : G2PowCat v hv hv2) ⟶ ⟨a⟩) =
      𝟙 (⟨a⟩ : G2PowCat v hv hv2) :=
    G2LusModHom.castHom_refl v a
  rw [heq]
  exact rightAdjointMate_id (X := (⟨a⟩ : G2PowCat v hv hv2))

private lemma revPow_castIdx_comm {a b : ℕ} (h : a = b) (p : g2FundPowIdx a) :
    revPow b (g2CastIdx h p) = g2CastIdx h (revPow a p) := by
  subst h; rfl

private lemma rightDualTensorIso_hom_eq (X Y : G2PowCat v hv hv2) :
    (rightDualTensorIso X Y).hom = G2LusModHom.castHom v (Nat.add_comm X.len Y.len) := by
  apply ExactPairing.rightHom_ext (X := X ⊗ Y) (Y := Yᘁ ⊗ Xᘁ)
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  apply G2LusModHom.ext
  refine linMap_ext_single fun pq u ↦ ?_
  rcases u with ⟨⟩
  have hevT : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (α_ Y X (X ⊗ Y)).hom ≫ Y ◁ (α_ X X Y).inv ≫
        Y ◁ ε_ X X ▷ Y ≫ Y ◁ (λ_ Y).hom ≫ ε_ Y Y := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  let m := X.len
  let n := Y.len
  let z := (g2SplitEquiv (m + n) (m + n) pq).1
  let x := (g2SplitEquiv (m + n) (m + n) pq).2
  have hLHS : (ε_ (X ⊗ Y) (X ⊗ Y)ᘁ).toFun (Pi.single pq 1) () =
      if x = revPow (m + n) z then evPowCoeff v z else 0 := by
    change (evPowLin v (m + n) ∘ₗ permLin (g2SplitEquiv (m + n) (m + n)))
      (Pi.single pq 1) () = _
    rw [LinearMap.comp_apply, permLin_single, evPowLin_single]
  have hRHS_val :
      ((G2LusModHom.castHom v (Nat.add_comm m n) : (X ⊗ Y)ᘁ ⟶ Yᘁ ⊗ Xᘁ) ▷ (X ⊗ Y) ≫
        ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).toFun (Pi.single pq 1) () =
      evPowLin v n (Pi.single ((g2SplitEquiv n m (g2CastIdx (Nat.add_comm m n) z)).1,
        (g2SplitEquiv m n x).2) 1) () *
      evPowLin v m (Pi.single ((g2SplitEquiv n m (g2CastIdx (Nat.add_comm m n) z)).2,
        (g2SplitEquiv m n x).1) 1) () := by
    rw [hevT]
    let y : g2FundPowIdx (n + m) := g2CastIdx (Nat.add_comm m n) z
    let y1 : g2FundPowIdx n := (g2SplitEquiv n m y).1
    let y2 : g2FundPowIdx m := (g2SplitEquiv n m y).2
    let x1 : g2FundPowIdx m := (g2SplitEquiv m n x).1
    let x2 : g2FundPowIdx n := (g2SplitEquiv m n x).2
    have hstep1 : (((G2LusModHom.castHom v (Nat.add_comm m n) :
        (X ⊗ Y)ᘁ ⟶ Yᘁ ⊗ Xᘁ) ▷ (X ⊗ Y)).toFun (Pi.single pq 1)) =
        Pi.single ((g2SplitEquiv (n + m) (m + n)).symm (y, x)) 1 := by
      change (permLin (g2SplitEquiv (n + m) (m + n)).symm ∘ₗ
        kronMap (permLin (g2CastIdx (Nat.add_comm m n))) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (m + n) (m + n))) (Pi.single pq 1) = _
      simp only [LinearMap.comp_apply, permLin_single]
      have hkr : kronMap (permLin (F := F) (g2CastIdx (Nat.add_comm m n)))
          (LinearMap.id : Module.End F (g2FundPowIdx (m + n) → F))
          (Pi.single (z, x) 1) = Pi.single (y, x) 1 := by
        funext ⟨u1, u2⟩
        rw [kronMap_single, permLin_single, LinearMap.id_apply]
        simp only [Pi.single_apply, Prod.mk.injEq, y]; split_ifs <;> simp_all
      rw [hkr, permLin_single]
    have hstep2 : ((α_ Y X (X ⊗ Y)).hom).toFun
        (Pi.single ((g2SplitEquiv (n + m) (m + n)).symm (y, x)) 1) =
        Pi.single ((g2SplitEquiv n (m + (m + n))).symm
          (y1, (g2SplitEquiv m (m + n)).symm (y2, x))) 1 := by
      change permLin (g2CastIdx (Nat.add_assoc n m (m + n)))
        (Pi.single ((g2SplitEquiv (n + m) (m + n)).symm (y, x)) 1) = _
      rw [permLin_single]
      congr 1
      apply (g2SplitEquiv n (m + (m + n))).injective
      rw [Equiv.apply_symm_apply, ← g2AssocIdx_eq_castIdx, g2SplitEquiv_assoc,
        Equiv.apply_symm_apply]
    have hstep3 : (Y ◁ (α_ X X Y).inv).toFun
        (Pi.single ((g2SplitEquiv n (m + (m + n))).symm
          (y1, (g2SplitEquiv m (m + n)).symm (y2, x))) 1) =
        Pi.single ((g2SplitEquiv n ((m + m) + n)).symm
          (y1, (g2SplitEquiv (m + m) n).symm ((g2SplitEquiv m m).symm (y2, x1), x2))) 1 := by
      change (permLin (g2SplitEquiv n ((m + m) + n)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2CastIdx (Nat.add_assoc m m n).symm)) ∘ₗ
          permLin (g2SplitEquiv n (m + (m + n)))) _ = _
      simp only [LinearMap.comp_apply, permLin_single, Equiv.apply_symm_apply]
      have hca : g2CastIdx (Nat.add_assoc m m n).symm ((g2SplitEquiv m (m + n)).symm (y2, x)) =
          (g2SplitEquiv (m + m) n).symm ((g2SplitEquiv m m).symm (y2, x1), x2) := by
        apply (g2CastIdx (Nat.add_assoc m m n)).injective
        rw [g2CastIdx_comp_symm]
        apply (g2SplitEquiv m (m + n)).injective
        rw [Equiv.apply_symm_apply, ← g2AssocIdx_eq_castIdx, g2SplitEquiv_assoc]
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      have hkr : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
          (permLin (g2CastIdx (Nat.add_assoc m m n).symm))
          (Pi.single (y1, (g2SplitEquiv m (m + n)).symm (y2, x)) 1) =
          Pi.single (y1, (g2SplitEquiv (m + m) n).symm
            ((g2SplitEquiv m m).symm (y2, x1), x2)) 1 := by
        funext ⟨u1, u2⟩
        rw [kronMap_single, LinearMap.id_apply, permLin_single, hca]
        simp only [Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
      rw [hkr, permLin_single]
    have hstep4 : (Y ◁ ε_ X X ▷ Y).toFun
        (Pi.single ((g2SplitEquiv n ((m + m) + n)).symm
          (y1, (g2SplitEquiv (m + m) n).symm ((g2SplitEquiv m m).symm (y2, x1), x2))) 1) =
        evPowLin v m (Pi.single (y2, x1) 1) () •
          Pi.single ((g2SplitEquiv n (0 + n)).symm
            (y1, (g2SplitEquiv 0 n).symm ((), x2))) 1 := by
      change (permLin (g2SplitEquiv n (0 + n)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv 0 n).symm ∘ₗ
            kronMap (evPowLin v m ∘ₗ permLin (g2SplitEquiv m m)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (m + m) n)) ∘ₗ
          permLin (g2SplitEquiv n ((m + m) + n))) _ = _
      simp only [LinearMap.comp_apply, permLin_single, Equiv.apply_symm_apply]
      have hev_inner : (permLin (g2SplitEquiv 0 n).symm ∘ₗ
          kronMap (evPowLin v m ∘ₗ permLin (g2SplitEquiv m m))
            (LinearMap.id : Module.End F (g2FundPowIdx n → F)) ∘ₗ
          permLin (g2SplitEquiv (m + m) n))
          (Pi.single ((g2SplitEquiv (m + m) n).symm
            ((g2SplitEquiv m m).symm (y2, x1), x2)) 1) =
          evPowLin v m (Pi.single (y2, x1) 1) () •
            Pi.single ((g2SplitEquiv 0 n).symm ((), x2)) 1 := by
        funext r
        have hperm : permLin (F := F) (g2SplitEquiv m m)
            (Pi.single ((g2SplitEquiv m m).symm (y2, x1)) 1) = Pi.single (y2, x1) 1 := by
          rw [permLin_single, Equiv.apply_symm_apply]
        have hr : r = (g2SplitEquiv 0 n).symm ((), x2) ↔ (g2SplitEquiv 0 n r).2 = x2 := by
          constructor
          · intro h; rw [h, Equiv.apply_symm_apply]
          · intro h; apply (g2SplitEquiv 0 n).injective
            rw [Equiv.apply_symm_apply]; exact Prod.ext rfl h
        change (kronMap (evPowLin v m ∘ₗ permLin (g2SplitEquiv m m))
            (LinearMap.id : Module.End F (g2FundPowIdx n → F))
            (permLin (g2SplitEquiv (m + m) n)
              (Pi.single ((g2SplitEquiv (m + m) n).symm
                ((g2SplitEquiv m m).symm (y2, x1), x2)) 1)))
            ((), (g2SplitEquiv 0 n r).2) =
          evPowLin v m (Pi.single (y2, x1) 1) () *
            (Pi.single ((g2SplitEquiv 0 n).symm ((), x2)) (1 : F) :
              g2FundPowIdx (0 + n) → F) r
        rw [permLin_single, Equiv.apply_symm_apply, kronMap_single, LinearMap.comp_apply,
          hperm, LinearMap.id_apply]
        by_cases h : (g2SplitEquiv 0 n r).2 = x2
        · rw [h, Pi.single_eq_same, mul_one, hr.mpr h, Pi.single_eq_same, mul_one]
        · rw [Pi.single_eq_of_ne h, mul_zero,
            Pi.single_eq_of_ne (fun e ↦ h (hr.mp e)), mul_zero]
      have hkr : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
          (permLin (g2SplitEquiv 0 n).symm ∘ₗ
            kronMap (evPowLin v m ∘ₗ permLin (g2SplitEquiv m m)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (m + m) n))
          (Pi.single (y1, (g2SplitEquiv (m + m) n).symm
            ((g2SplitEquiv m m).symm (y2, x1), x2)) 1) =
          evPowLin v m (Pi.single (y2, x1) 1) () •
            Pi.single (y1, (g2SplitEquiv 0 n).symm ((), x2)) 1 := by
        funext ⟨u1, u2⟩
        rw [kronMap_single, LinearMap.id_apply, hev_inner]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
        by_cases h1 : u1 = y1 <;> by_cases h2 : u2 = (g2SplitEquiv 0 n).symm ((), x2) <;>
          simp [h1, h2]
      rw [hkr, map_smul, permLin_single]
    have hstep5 : (Y ◁ (λ_ Y).hom).toFun
        (Pi.single ((g2SplitEquiv n (0 + n)).symm
          (y1, (g2SplitEquiv 0 n).symm ((), x2))) 1) =
        Pi.single ((g2SplitEquiv n n).symm (y1, x2)) 1 := by
      change (permLin (g2SplitEquiv n n).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2CastIdx (Nat.zero_add n))) ∘ₗ
          permLin (g2SplitEquiv n (0 + n))) _ = _
      simp only [LinearMap.comp_apply, permLin_single, Equiv.apply_symm_apply]
      have hlu : g2CastIdx (Nat.zero_add n) ((g2SplitEquiv 0 n).symm ((), x2)) = x2 := by
        rw [← g2LeftUnitorIdx_eq_castIdx, ← g2SplitEquiv_leftUnitor, Equiv.apply_symm_apply]
      have hkr : kronMap (LinearMap.id : Module.End F (g2FundPowIdx n → F))
          (permLin (g2CastIdx (Nat.zero_add n)))
          (Pi.single (y1, (g2SplitEquiv 0 n).symm ((), x2)) 1) =
          Pi.single (y1, x2) 1 := by
        funext ⟨u1, u2⟩
        rw [kronMap_single, LinearMap.id_apply, permLin_single, hlu]
        simp only [Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
      rw [hkr, permLin_single]
    simp only [comp_toFun, LinearMap.comp_apply]
    rw [hstep1, hstep2, hstep3, hstep4, map_smul, map_smul, hstep5]
    change (evPowLin v m (Pi.single (y2, x1) 1) () •
      (evPowLin v n ∘ₗ permLin (g2SplitEquiv n n))
        (Pi.single ((g2SplitEquiv n n).symm (y1, x2)) 1)) () = _
    rw [Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, permLin_single, Equiv.apply_symm_apply,
      mul_comm]
  rw [hLHS, hRHS_val, evPowLin_single, evPowLin_single]
  have hrev := g2SplitEquiv_revPow m n (g2CastIdx (Nat.add_comm m n) z)
  have hcast_id : g2CastIdx (Nat.add_comm n m) (g2CastIdx (Nat.add_comm m n) z) = z := by
    apply g2ToVec_inj; funext i; rw [g2ToVec_castIdx, g2ToVec_castIdx]; rfl
  rw [hcast_id] at hrev
  have hiff : x = revPow (m + n) z ↔
      (g2SplitEquiv m n x).2 = revPow n (g2SplitEquiv n m (g2CastIdx (Nat.add_comm m n) z)).1 ∧
      (g2SplitEquiv m n x).1 = revPow m (g2SplitEquiv n m (g2CastIdx (Nat.add_comm m n) z)).2 := by
    constructor
    · intro hx; rw [hx, hrev]; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩; apply (g2SplitEquiv m n).injective; rw [hrev]; exact Prod.ext h1 h2
  by_cases h1 : (g2SplitEquiv m n x).2 =
      revPow n (g2SplitEquiv n m (g2CastIdx (Nat.add_comm m n) z)).1
  · by_cases h2 : (g2SplitEquiv m n x).1 =
        revPow m (g2SplitEquiv n m (g2CastIdx (Nat.add_comm m n) z)).2
    · have hxy : x = revPow (m + n) z := hiff.mpr ⟨h1, h2⟩
      rw [h1, h2, hxy]; simp only [↓reduceIte]
      rw [← evPowCoeff_split v (g2CastIdx (Nat.add_comm m n) z), evPowCoeff_castIdx]
    · have hxy : x ≠ revPow (m + n) z := fun hx ↦ h2 (hiff.mp hx).2
      simp only [hxy, h1, h2, ↓reduceIte, mul_zero]
  · have hxy : x ≠ revPow (m + n) z := fun hx ↦ h1 (hiff.mp hx).1
    simp only [hxy, h1, ↓reduceIte, zero_mul]

private lemma rightDualTensorIso_inv_eq (X Y : G2PowCat v hv hv2) :
    (rightDualTensorIso X Y).inv = G2LusModHom.castHom v (Nat.add_comm Y.len X.len) := by
  rw [← cancel_epi (rightDualTensorIso X Y).hom, Iso.hom_inv_id, rightDualTensorIso_hom_eq]
  change G2LusModHom.id v (X.len + Y.len) =
    (G2LusModHom.castHom v (Nat.add_comm Y.len X.len)).comp
      (G2LusModHom.castHom v (Nat.add_comm X.len Y.len))
  rw [G2LusModHom.castHom_comp_castHom, G2LusModHom.castHom_refl]

private lemma doubleRightDualFunctor_ε_eq_id :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor (G2PowCat v hv hv2)) =
      𝟙 (𝟙_ (G2PowCat v hv hv2)) := by
  let p₁ := (RightRigidCategory.rightDual (𝟙_ (G2PowCat v hv hv2))).exact
  let iso := rightDualIso p₁ exactPairingUnit
  have heq : iso.hom = 𝟙 (𝟙_ (G2PowCat v hv hv2)) := by
    apply @ExactPairing.rightHom_ext _ _ _ (𝟙_ (G2PowCat v hv hv2)) (𝟙_ _) _ exactPairingUnit
    rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation p₁ exactPairingUnit]
    apply G2LusModHom.ext
    refine linMap_ext_single (ι := Unit) (κ := Unit) fun p u ↦ ?_
    rcases p with ⟨⟩; rcases u with ⟨⟩
    let u0 : g2FundPowIdx (0 + 0) := ()
    have h1 : (p₁.evaluation' : 𝟙_ (G2PowCat v hv hv2) ⊗ 𝟙_ _ ⟶ 𝟙_ _).toFun
        (Pi.single u0 1) () = 1 := by
      change evPowLin v 0 (permLin (g2SplitEquiv 0 0) (Pi.single u0 1)) () = 1
      rw [permLin_single, evPowLin_single]; rfl
    have h2 : ((𝟙 (𝟙_ (G2PowCat v hv hv2)) ▷ 𝟙_ _) ≫
        @ExactPairing.evaluation _ _ _ (𝟙_ _) (𝟙_ _) exactPairingUnit).toFun
        (Pi.single u0 1) () = 1 := by
      rw [id_whiskerRight, Category.id_comp, TauCeti.ExactPairing.unit_evaluation]
      change permLin (F := F) (g2CastIdx (Nat.zero_add 0)) (Pi.single u0 1) () = 1
      rw [permLin_single]; rfl
    exact h1.trans h2.symm
  have hinv : iso.inv = 𝟙 (𝟙_ (G2PowCat v hv hv2)) := by
    apply G2LusModHom.ext
    have h2 : iso.inv.toFun ∘ₗ iso.hom.toFun = LinearMap.id :=
      congrArg G2LusModHom.toFun iso.hom_inv_id
    have h3 : iso.hom.toFun = LinearMap.id := congrArg G2LusModHom.toFun heq
    rw [h3, LinearMap.comp_id] at h2
    exact h2
  rw [doubleRightDualFunctor_ε_eq_rightAdjointMate]
  apply G2LusModHom.ext
  have hi : iso.inv.toFun = LinearMap.id := congrArg G2LusModHom.toFun hinv
  have hm : ((iso.hom)ᘁ).toFun = LinearMap.id := by
    rw [heq]
    exact congrArg G2LusModHom.toFun (rightAdjointMate_id (X := 𝟙_ (G2PowCat v hv hv2)))
  change (((iso.hom)ᘁ).toFun ∘ₗ iso.inv.toFun : Module.End F (g2FundPowIdx 0 → F)) =
    LinearMap.id
  rw [hm, hi, LinearMap.comp_id]

private lemma doubleRightDualFunctor_μ_eq_id (X Y : G2PowCat v hv hv2) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor (G2PowCat v hv hv2)) X Y = 𝟙 (X ⊗ Y) := by
  rw [doubleRightDualFunctor_μ, rightDualTensorIso_inv_eq, rightDualTensorIso_hom_eq, castHom_mate]
  change (G2LusModHom.castHom v (Nat.add_comm X.len Y.len).symm).comp
    (G2LusModHom.castHom v (Nat.add_comm X.len Y.len)) = G2LusModHom.id v (X.len + Y.len)
  rw [G2LusModHom.castHom_comp_castHom, G2LusModHom.castHom_refl]

instance instG2Pivotal : PivotalCategory (G2PowCat v hv hv2) where
  pivotalIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
    apply G2LusModHom.ext
    change f.toFun ∘ₗ LinearMap.id = ((fᘁ)ᘁ).toFun ∘ₗ LinearMap.id
    rw [LinearMap.comp_id, LinearMap.comp_id, rightAdjointMate_toFun, rightAdjointMate_toFun,
      powMate_powMate_eq_self hv2 f.toFun f.map_wt]
  pivotalIso_isMonoidal :=
    { unit := by
        apply G2LusModHom.ext
        have h := congrArg G2LusModHom.toFun (doubleRightDualFunctor_ε_eq_id (v := v) (hv := hv)
          (hv2 := hv2))
        exact (LinearMap.comp_id _).trans h.symm
      tensor := fun X Y ↦ by
        apply G2LusModHom.ext
        have h := congrArg G2LusModHom.toFun (doubleRightDualFunctor_μ_eq_id X Y)
        change (LinearMap.id ∘ₗ LinearMap.id : Module.End F (g2FundPowIdx (X.len + Y.len) → F)) =
          (Functor.LaxMonoidal.μ (doubleRightDualFunctor (G2PowCat v hv hv2)) X Y).toFun ∘ₗ
            (𝟙 X ⊗ₘ 𝟙 Y).toFun
        rw [id_tensorHom_id, h]
        rfl }

@[simp] lemma pivotalIsoApp_hom_eq (X : G2PowCat v hv hv2) :
    (pivotalIsoApp X).hom = 𝟙 X := by
  rw [← pivotalIso_hom_app]; rfl

@[simp] lemma pivotalIsoApp_inv_eq (X : G2PowCat v hv hv2) :
    (pivotalIsoApp X).inv = 𝟙 X := by
  rw [← pivotalIso_inv_app]; rfl

/-- Evaluation of an endomorphism of `𝟙_` in `G2PowCat` as a scalar in `F`. -/
def unitScalar (f : (𝟙_ (G2PowCat v hv hv2)) ⟶ (𝟙_ (G2PowCat v hv hv2))) : F :=
  f.toFun (Pi.single () 1) ()

@[simp] lemma unitScalar_id :
    unitScalar (𝟙 (𝟙_ (G2PowCat v hv hv2))) = (1 : F) := by
  change (Pi.single () (1 : F) : Unit → F) () = 1; simp

@[simp] lemma unitScalar_smul (c : F)
    (f : (𝟙_ (G2PowCat v hv hv2)) ⟶ (𝟙_ (G2PowCat v hv hv2))) :
    unitScalar (c • f) = c * unitScalar f := rfl

lemma unitHom_eq_smul_id (f : (𝟙_ (G2PowCat v hv hv2)) ⟶ (𝟙_ (G2PowCat v hv hv2))) :
    f = unitScalar f • 𝟙 (𝟙_ (G2PowCat v hv hv2)) := by
  apply G2LusModHom.ext
  refine linMap_ext_single fun a b ↦ ?_
  rcases a with ⟨⟩; rcases b with ⟨⟩
  change f.toFun (Pi.single () 1) () = unitScalar f * (Pi.single () (1 : F) : Unit → F) ()
  simp [unitScalar]

lemma unitScalar_leftTrace {X : G2PowCat v hv hv2} (f : X ⟶ X) :
    unitScalar (leftTrace f) = powLeftTrace v f.toFun := by
  rw [leftTrace_eq_pivotalIsoApp, pivotalIsoApp_inv_eq]
  change unitScalar (η_ X X ≫ X ◁ 𝟙 X ≫ X ◁ f ≫ ε_ X X) = powLeftTrace v f.toFun
  rw [whiskerLeft_id, Category.id_comp]
  have hgoal : (evPowLin v X.len ∘ₗ kronMap LinearMap.id f.toFun ∘ₗ coevPowLin v X.len)
      (Pi.single () 1) () = powLeftTrace v f.toFun := powLeftTrace_eq_ev_coev hv2 f.toFun
  change evPowLin v X.len (permLin (g2SplitEquiv X.len X.len)
      (permLin (g2SplitEquiv X.len X.len).symm
        (kronMap LinearMap.id f.toFun
          (permLin (g2SplitEquiv X.len X.len)
            (permLin (g2SplitEquiv X.len X.len).symm
              (coevPowLin v X.len (Pi.single () 1))))))) () = powLeftTrace v f.toFun
  have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len X.len))
    (coevPowLin v X.len (Pi.single () 1))
  have h2 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len X.len))
    (kronMap LinearMap.id f.toFun (coevPowLin v X.len (Pi.single () 1)))
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  rw [h1, h2]
  exact hgoal

lemma unitScalar_rightTrace {X : G2PowCat v hv hv2} (f : X ⟶ X) :
    unitScalar (rightTrace f) = powRightTrace v f.toFun := by
  rw [rightTrace_eq_pivotalIsoApp, pivotalIsoApp_hom_eq, id_whiskerRight, Category.id_comp]
  have hgoal : (evPowLin v X.len ∘ₗ kronMap f.toFun LinearMap.id ∘ₗ coevPowLin v X.len)
      (Pi.single () 1) () = powRightTrace v f.toFun := powRightTrace_eq_ev_coev hv2 f.toFun
  change evPowLin v X.len (permLin (g2SplitEquiv X.len X.len)
      (permLin (g2SplitEquiv X.len X.len).symm
        (kronMap f.toFun LinearMap.id
          (permLin (g2SplitEquiv X.len X.len)
            (permLin (g2SplitEquiv X.len X.len).symm
              (coevPowLin v X.len (Pi.single () 1))))))) () = powRightTrace v f.toFun
  have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len X.len))
    (coevPowLin v X.len (Pi.single () 1))
  have h2 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len X.len))
    (kronMap f.toFun LinearMap.id (coevPowLin v X.len (Pi.single () 1)))
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  rw [h1, h2]
  exact hgoal

instance instG2Spheric : SphericalCategory (G2PowCat v hv hv2) where
  leftTrace_eq_rightTrace {X} f := by
    rw [unitHom_eq_smul_id (leftTrace f), unitHom_eq_smul_id (rightTrace f),
      unitScalar_leftTrace, unitScalar_rightTrace, powLeftTrace_eq_powRightTrace_of_lusModHom f]

@[simp] lemma unitScalar_trace {X : G2PowCat v hv hv2} (f : X ⟶ X) :
    unitScalar (TauCeti.trace f) = powLeftTrace v f.toFun := by
  rw [trace_eq_leftTrace, unitScalar_leftTrace]

/-! ### 5. Drinfeld Element, Ribbon Structure, and Twist on Singular Vectors -/

/-- `(drinfeldIso ⟨n⟩).hom` has underlying linear map `drinfeldPow hv hv2 n`. -/
theorem drinfeldIso_hom_toFun (n : ℕ) :
    ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun = drinfeldPow hv hv2 n := by
  have hspec := congrArg G2LusModHom.toFun
    (drinfeldIso_hom_comp_evaluation (⟨n⟩ : G2PowCat v hv hv2))
  have hcomp : evPowLin v n ∘ₗ
      kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun LinearMap.id =
      evPowLin v n ∘ₗ g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) := by
    change (evPowLin v n ∘ₗ permLin (g2SplitEquiv n n)) ∘ₗ
        (permLin (g2SplitEquiv n n).symm ∘ₗ
          kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun LinearMap.id ∘ₗ
          permLin (g2SplitEquiv n n)) =
        (evPowLin v n ∘ₗ permLin (g2SplitEquiv n n)) ∘ₗ
        (permLin (g2SplitEquiv n n).symm ∘ₗ
          g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) ∘ₗ
          permLin (g2SplitEquiv n n)) at hspec
    refine LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun hspec (permLin (g2SplitEquiv n n).symm x)
    have hp : ∀ y : g2FundPowIdx n × g2FundPowIdx n → F,
        permLin (F := F) (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm y) = y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv n n)) y
    have hp1 := hp x
    have hpL := hp (kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun LinearMap.id x)
    have hpR := hp (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) x)
    have hL1 : evPowLin v n (permLin (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm
        (kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun LinearMap.id
          (permLin (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm x))))) =
        evPowLin v n (kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun
          LinearMap.id x) :=
      (congrArg (fun z ↦ evPowLin v n (permLin (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm
        (kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun LinearMap.id z)))) hp1).trans
        (congrArg (evPowLin v n) hpL)
    have hR1 : evPowLin v n (permLin (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm
        (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n)
          (permLin (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm x))))) =
        evPowLin v n (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) x) :=
      (congrArg (fun z ↦ evPowLin v n (permLin (g2SplitEquiv n n) (permLin (g2SplitEquiv n n).symm
        (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n) z)))) hp1).trans
        (congrArg (evPowLin v n) hpR)
    exact hL1.symm.trans (h1.trans hR1)
  change (((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun :
      Module.End F (g2FundPowIdx n → F)) = drinfeldPow hv hv2 n
  refine linMap_ext_single (ι := g2FundPowIdx n) (κ := g2FundPowIdx n) fun a c ↦ ?_
  have heq := congrFun (congrArg (fun L ↦ L (Pi.single (a, revPow n c) (1 : F))) hcomp) ()
  have hL : evPowLin v n
      (kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun LinearMap.id
        (Pi.single (a, revPow n c) 1)) () =
      evPowCoeff v c * ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun (Pi.single a 1) c := by
    change ∑ q : g2FundPowIdx n, evPowCoeff v q *
        (kronMap ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun
          (LinearMap.id : Module.End F (g2FundPowIdx n → F))
          (Pi.single (a, revPow n c) 1) (q, revPow n q)) = _
    simp_rw [kronMap_single, LinearMap.id_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro q _ hq
      have h' : revPow n q ≠ revPow n c := fun h ↦ hq ((revPow n).injective h)
      rw [Pi.single_eq_of_ne h', mul_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR := evPowLin_drinfeldPow hv hv2 n a (revPow n c)
  have hL2 : evPowLin v n (kronMap (drinfeldPow hv hv2 n) LinearMap.id
      (Pi.single (a, revPow n c) 1)) () =
      evPowCoeff v c * drinfeldPow hv hv2 n (Pi.single a 1) c := by
    change ∑ q : g2FundPowIdx n, evPowCoeff v q *
        (kronMap (drinfeldPow hv hv2 n)
          (LinearMap.id : Module.End F (g2FundPowIdx n → F))
          (Pi.single (a, revPow n c) 1) (q, revPow n q)) = _
    simp_rw [kronMap_single, LinearMap.id_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro q _ hq
      have h' : revPow n q ≠ revPow n c := fun h ↦ hq ((revPow n).injective h)
      rw [Pi.single_eq_of_ne h', mul_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcomb : evPowCoeff v c *
      ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun (Pi.single a 1) c =
      evPowCoeff v c * drinfeldPow hv hv2 n (Pi.single a 1) c :=
    hL.symm.trans (heq.trans (hR.symm.trans hL2))
  have hev_ne : evPowCoeff v c ≠ 0 := by
    intro h0
    have h1 := evPowCoeff_mul_coevPowCoeff_rev hv2 c
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hev_ne hcomb

private lemma drinfeldIso_one_hom :
    (drinfeldIso (⟨1⟩ : G2PowCat v hv hv2)).hom = (v : F) ^ (-12 : ℤ) • 𝟙 ⟨1⟩ := by
  apply G2LusModHom.ext
  rw [drinfeldIso_hom_toFun]
  change drinfeldPow hv hv2 1 = ((v : F) ^ (-12 : ℤ) • 𝟙 (⟨1⟩ : G2PowCat v hv hv2)).toFun
  refine linMap_ext_single (ι := g2FundPowIdx 1) (κ := g2FundPowIdx 1) fun p q ↦ ?_
  rw [drinfeldPow_single]
  rcases p with ⟨⟨⟩, a⟩; rcases q with ⟨⟨⟩, c⟩
  let pa : g2FundPowIdx 1 := ((), a)
  let pc : g2FundPowIdx 1 := ((), c)
  let pc' : g2FundPowIdx 1 := ((), g2FundRev c)
  have hrev_c : revPow 1 pc = pc' := rfl
  change coevPowCoeff v (revPow 1 pc) *
      evPowLin v 1 (g2Braiding (g2FundPow v hv hv2 1) (g2FundPow v hv hv2 1)
        (Pi.single (pa, revPow 1 pc) 1)) () =
    (v : F) ^ (-12 : ℤ) * (Pi.single pa (1 : F) : g2FundPowIdx 1 → F) pc
  rw [hrev_c]
  let e1 : G2ModHom (g2FundPow v hv hv2 1) (g2FundMod v hv hv2) :=
    g2LeftUnitorHom (g2FundMod v hv hv2)
  let e1Fun : (g2FundPowIdx 1 → F) →ₗ[F] (Fin 7 → F) := e1.toFun
  have he1_inv : ∀ b : Fin 7, e1Fun (Pi.single (((), b) : g2FundPowIdx 1) 1) =
      Pi.single b 1 := fun b ↦ by
    funext (d : Fin 7)
    change (Pi.single ((), b) (1 : F) : Unit × Fin 7 → F) ((), d) =
      (Pi.single b (1 : F) : Fin 7 → F) d
    simp [Pi.single_apply]
  have hnat := g2Braiding_natural e1 e1
  have hev1 : evPowLin v 1 = g2FundEvLin v ∘ₗ kronMap e1Fun e1Fun := by
    refine linMap_ext_single (ι := g2FundPowIdx 1 × g2FundPowIdx 1) (κ := Unit) fun p u ↦ ?_
    rcases u with ⟨⟩
    rcases p with ⟨p₁, p₂⟩
    rw [evPowLin_single, LinearMap.comp_apply]
    change (if p₂ = revPow 1 p₁ then evPowCoeff v p₁ else 0) =
      g2FundEv v (kronMap e1Fun e1Fun (Pi.single (p₁, p₂) 1))
    rw [show kronMap e1Fun e1Fun (Pi.single (p₁, p₂) 1) =
        fun r ↦ e1Fun (Pi.single p₁ 1) r.1 * e1Fun (Pi.single p₂ 1) r.2 from
      funext fun ⟨r₁, r₂⟩ ↦ kronMap_single e1Fun e1Fun p₁ p₂ (r₁, r₂)]
    rcases p₁ with ⟨⟨⟩, b₁⟩; rcases p₂ with ⟨⟨⟩, b₂⟩
    change (if ((), b₂) = ((), g2FundRev b₁) then (1 : F) * g2FundEvCoeff v b₁ else 0) =
      g2FundEv v (fun r ↦ e1Fun (Pi.single (((), b₁) : g2FundPowIdx 1) 1) r.1 *
        e1Fun (Pi.single (((), b₂) : g2FundPowIdx 1) 1) r.2)
    rw [he1_inv, he1_inv]
    have hmul : (fun p : Fin 7 × Fin 7 ↦ (Pi.single b₁ (1 : F) : Fin 7 → F) p.1 *
        (Pi.single b₂ (1 : F) : Fin 7 → F) p.2) = Pi.single (b₁, b₂) 1 := by
      funext ⟨x, y⟩; simp [Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    rw [show g2FundEv v (fun p ↦ (Pi.single b₁ (1 : F) : Fin 7 → F) p.1 *
        (Pi.single b₂ (1 : F) : Fin 7 → F) p.2) =
        g2FundEv v (Pi.single (b₁, b₂) 1) from congrArg (g2FundEv v) hmul,
      g2FundEv_single, one_mul]
    by_cases h : b₂ = g2FundRev b₁ <;> simp [h]
  have hev_br : evPowLin v 1 (g2Braiding (g2FundPow v hv hv2 1) (g2FundPow v hv hv2 1)
      (Pi.single (pa, pc') 1)) () =
      (v : F) ^ (-12 : ℤ) * g2FundEv v (Pi.single (a, g2FundRev c) 1) := by
    have h1 : evPowLin v 1 (g2Braiding (g2FundPow v hv hv2 1) (g2FundPow v hv hv2 1)
        (Pi.single (pa, pc') 1)) () =
        g2FundEv v (kronMap e1Fun e1Fun
          (g2Braiding (g2FundPow v hv hv2 1) (g2FundPow v hv hv2 1)
            (Pi.single (pa, pc') 1))) :=
      congrFun (LinearMap.congr_fun hev1
        (g2Braiding (g2FundPow v hv hv2 1) (g2FundPow v hv hv2 1) (Pi.single (pa, pc') 1))) ()
    have h2 : kronMap e1Fun e1Fun
        (g2Braiding (g2FundPow v hv hv2 1) (g2FundPow v hv hv2 1) (Pi.single (pa, pc') 1)) =
        g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
          (kronMap e1Fun e1Fun (Pi.single (pa, pc') 1)) :=
      LinearMap.congr_fun hnat (Pi.single (pa, pc') 1)
    have hsing : (kronMap e1Fun e1Fun (Pi.single (pa, pc') 1) : Fin 7 × Fin 7 → F) =
        Pi.single (a, g2FundRev c) 1 := by
      funext ⟨x, y⟩
      rw [kronMap_single]
      change e1Fun (Pi.single (((), a) : g2FundPowIdx 1) 1) x *
          e1Fun (Pi.single (((), g2FundRev c) : g2FundPowIdx 1) 1) y =
        (Pi.single (a, g2FundRev c) (1 : F) : Fin 7 × Fin 7 → F) (x, y)
      rw [he1_inv, he1_inv]
      simp [Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    have h3 : g2FundEv v (g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (a, g2FundRev c) 1)) =
        (v : F) ^ (-12 : ℤ) * g2FundEv v (Pi.single (a, g2FundRev c) 1) :=
      congrArg (fun L ↦ L (Pi.single (a, g2FundRev c) 1)) (g2FundEv_comp_braiding hv hv2)
    exact h1.trans ((congrArg (g2FundEv v) h2).trans
      ((congrArg (fun z ↦ g2FundEv v (g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2) z))
        hsing).trans h3))
  rw [hev_br, g2FundEv_single]
  have hco1 : coevPowCoeff v (n := 1) pc' = g2FundCoevCoeff v (g2FundRev c) := by
    change (1 : F) * g2FundCoevCoeff v (g2FundRev c) = _; rw [one_mul]
  rw [hco1]
  by_cases hac : c = a
  · subst hac
    have hpc_eq : pc = pa := rfl
    rw [hpc_eq, Pi.single_eq_same, mul_one]
    simp only [↓reduceIte]
    rw [← mul_assoc, mul_comm (g2FundCoevCoeff v _), mul_assoc]
    have hmul : g2FundCoevCoeff v (g2FundRev c) * g2FundEvCoeff v c = 1 := by
      have h := coevPowCoeff_mul_evPowCoeff_rev hv2 (n := 1) pc'
      have hev : evPowCoeff v (n := 1) (revPow 1 pc') = g2FundEvCoeff v c := by
        have hrr : revPow 1 pc' = pc := by
          change ((), g2FundRev (g2FundRev c)) = ((), c); rw [g2FundRev_rev]
        rw [hrr]
        change (1 : F) * g2FundEvCoeff v c = _; rw [one_mul]
      rwa [hco1, hev] at h
    rw [hmul, mul_one]
  · have hne : g2FundRev c ≠ g2FundRev a := fun h ↦ hac (by
      have h' := congrArg g2FundRev h
      rwa [g2FundRev_rev, g2FundRev_rev] at h')
    simp only [hne, ↓reduceIte, mul_zero]
    have hne' : pc ≠ pa := fun h ↦ hac (Prod.mk.inj h).2
    rw [Pi.single_eq_of_ne hne', mul_zero]

/-- In any braided rigid balanced category, the ribbon duality property `θ_{Xᘁ} = θ_Xᘁ` is
preserved under tensor products. -/
theorem twist_rightDual_tensor {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    {X Y : C}
    (hX : BalancedCategory.twist.hom.app (Xᘁ : C) = (BalancedCategory.twist.hom.app X)ᘁ)
    (hY : BalancedCategory.twist.hom.app (Yᘁ : C) = (BalancedCategory.twist.hom.app Y)ᘁ) :
    BalancedCategory.twist.hom.app ((X ⊗ Y)ᘁ : C) =
      (BalancedCategory.twist.hom.app (X ⊗ Y))ᘁ := by
  let r := rightDualTensorIso X Y
  let d : X ⊗ Y ⟶ X ⊗ Y := (β_ X Y).hom ≫ (β_ Y X).hom
  let d' : (Yᘁ : C) ⊗ (Xᘁ : C) ⟶ (Yᘁ : C) ⊗ (Xᘁ : C) :=
    (β_ (Yᘁ : C) (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) (Yᘁ : C)).hom
  let tX : X ⟶ X := BalancedCategory.twist.hom.app X
  let tY : Y ⟶ Y := BalancedCategory.twist.hom.app Y
  have hd : dᘁ ≫ r.hom = r.hom ≫ d' := by
    apply ExactPairing.rightHom_ext (X := X ⊗ Y) (Y := (Yᘁ : C) ⊗ (Xᘁ : C))
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      rightDualTensorIso_hom_whiskerRight_evaluation X Y,
      rightAdjointMate_comp_evaluation,
      ← rightDualTensorIso_hom_whiskerRight_evaluation X Y,
      whisker_exchange_assoc,
      TauCeti.whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation X Xᘁ Y Yᘁ]
  have hcomm : (tYᘁ ⊗ₘ tXᘁ) ≫ d' = d' ≫ (tYᘁ ⊗ₘ tXᘁ) := by
    dsimp only [d']
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc,
      BraidedCategory.braiding_naturality, ← Category.assoc]
  have hnat : BalancedCategory.twist.hom.app ((X ⊗ Y)ᘁ : C) ≫ r.hom =
      r.hom ≫ BalancedCategory.twist.hom.app ((Yᘁ : C) ⊗ (Xᘁ : C)) :=
    (BalancedCategory.twist.hom.naturality r.hom).symm
  rw [← cancel_mono r.hom]
  calc BalancedCategory.twist.hom.app ((X ⊗ Y)ᘁ : C) ≫ r.hom
      = r.hom ≫ BalancedCategory.twist.hom.app ((Yᘁ : C) ⊗ (Xᘁ : C)) := hnat
    _ = r.hom ≫ ((BalancedCategory.twist.hom.app (Yᘁ : C) ⊗ₘ
          BalancedCategory.twist.hom.app (Xᘁ : C)) ≫ d') := by
        rw [BalancedCategory.twist_tensor (Yᘁ : C) (Xᘁ : C)]
    _ = r.hom ≫ ((tYᘁ ⊗ₘ tXᘁ) ≫ d') := by rw [hY, hX]
    _ = r.hom ≫ (d' ≫ (tYᘁ ⊗ₘ tXᘁ)) := by rw [hcomm]
    _ = (r.hom ≫ d') ≫ (tYᘁ ⊗ₘ tXᘁ) := by rw [← Category.assoc]
    _ = (dᘁ ≫ r.hom) ≫ (tYᘁ ⊗ₘ tXᘁ) := by rw [← hd]
    _ = dᘁ ≫ (r.hom ≫ (tYᘁ ⊗ₘ tXᘁ)) := by rw [Category.assoc]
    _ = dᘁ ≫ ((tX ⊗ₘ tY)ᘁ ≫ r.hom) := by
        rw [← TauCeti.rightDualTensorIso_hom_naturality tX tY]
    _ = (dᘁ ≫ (tX ⊗ₘ tY)ᘁ) ≫ r.hom := by rw [← Category.assoc]
    _ = ((tX ⊗ₘ tY) ≫ d)ᘁ ≫ r.hom := by rw [← comp_rightAdjointMate]
    _ = (BalancedCategory.twist.hom.app (X ⊗ Y))ᘁ ≫ r.hom := by
        rw [BalancedCategory.twist_tensor X Y]

/-- The canonical balanced structure `balancedOfBraidedPivotal (G2PowCat v hv hv2)` is ribbon. -/
theorem ribbonCategory_g2PowCat :
    @RibbonCategory (G2PowCat v hv hv2) _ _ _ _ (balancedOfBraidedPivotal (G2PowCat v hv hv2)) := by
  let _ : BalancedCategory (G2PowCat v hv hv2) := balancedOfBraidedPivotal (G2PowCat v hv hv2)
  constructor
  rintro ⟨n⟩
  induction n with
  | zero =>
    have h0 : BalancedCategory.twist.hom.app (𝟙_ (G2PowCat v hv hv2)) = 𝟙 (𝟙_ _) :=
      BalancedCategory.twist_hom_app_unit
    change BalancedCategory.twist.hom.app (𝟙_ (G2PowCat v hv hv2)) =
      (BalancedCategory.twist.hom.app (𝟙_ (G2PowCat v hv hv2)))ᘁ
    rw [h0]
    exact (rightAdjointMate_id (X := 𝟙_ (G2PowCat v hv hv2))).symm
  | succ n ih =>
    have h1 : BalancedCategory.twist.hom.app ((⟨1⟩ : G2PowCat v hv hv2)ᘁ) =
        (BalancedCategory.twist.hom.app (⟨1⟩ : G2PowCat v hv hv2))ᘁ := by
      have ht1 : BalancedCategory.twist.hom.app (⟨1⟩ : G2PowCat v hv hv2) =
          (v : F) ^ (12 : ℤ) • 𝟙 ⟨1⟩ := by
        rw [balancedOfBraidedPivotal_twist_hom_app, pivotalIsoApp_hom_eq, Category.id_comp,
          ← cancel_epi (drinfeldIso _).hom, Iso.hom_inv_id, drinfeldIso_one_hom,
          Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← zpow_add₀ v.ne_zero]
        simp
      change BalancedCategory.twist.hom.app (⟨1⟩ : G2PowCat v hv hv2) =
        (BalancedCategory.twist.hom.app (⟨1⟩ : G2PowCat v hv hv2))ᘁ
      rw [ht1]
      apply G2LusModHom.ext
      rw [rightAdjointMate_toFun]
      change ((v : F) ^ (12 : ℤ) • (LinearMap.id : Module.End F (g2FundPowIdx 1 → F))) =
        powMate v ((v : F) ^ (12 : ℤ) • LinearMap.id)
      refine linMap_ext_single fun a b ↦ ?_
      rw [powMate_single, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.id_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.id_apply]
      by_cases hba : b = a
      · subst hba
        rw [Pi.single_eq_same, Pi.single_eq_same, mul_one,
          evPowCoeff_mul_coevPowCoeff_rev hv2 b, one_mul]
      · have hne : revPow 1 a ≠ revPow 1 b := fun h ↦ hba ((revPow 1).injective h).symm
        rw [Pi.single_eq_of_ne hba, Pi.single_eq_of_ne hne, mul_zero, mul_zero]
    exact twist_rightDual_tensor ih h1

/-- `drinfeldPow hv hv2 n` is self-mate: `powMate v (drinfeldPow hv hv2 n) = drinfeldPow hv hv2 n`.
-/
theorem powMate_drinfeldPow (n : ℕ) :
    powMate v (drinfeldPow hv hv2 n) = drinfeldPow hv hv2 n := by
  let _ : BalancedCategory (G2PowCat v hv hv2) := balancedOfBraidedPivotal (G2PowCat v hv hv2)
  let _ : RibbonCategory (G2PowCat v hv hv2) := ribbonCategory_g2PowCat
  have h := RibbonCategory.twist_inv_rightDual (⟨n⟩ : G2PowCat v hv hv2)
  have hfun := congrArg G2LusModHom.toFun h
  rw [rightAdjointMate_toFun] at hfun
  have h1 : ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.inv.app ⟨n⟩).toFun =
      drinfeldPow hv hv2 n := by
    rw [balancedOfBraidedPivotal_twist_inv_app, pivotalIsoApp_inv_eq]
    change LinearMap.id ∘ₗ ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun = _
    rw [LinearMap.id_comp, drinfeldIso_hom_toFun]
  change ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.inv.app ⟨n⟩).toFun =
    powMate v ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.inv.app ⟨n⟩).toFun at hfun
  rw [h1] at hfun
  exact hfun.symm

/-- Exact eigenvalue of the ribbon twist `θ_n` on any singular vector of weight `μ` in `P_n`:
`θ_n(m) = v ^ ⟨μ, μ + 2ρ⟩_3 • m`. -/
theorem twist_singular (n : ℕ) {μ : ℤ × ℤ} {m : g2FundPowIdx n → F}
    (hm : IsSingularVec (g2FundPow v hv hv2 n) μ m) :
    ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.hom.app ⟨n⟩).toFun m =
      (v : F) ^ g2WeightForm3 μ (μ + (2, 2)) • m := by
  have hd : drinfeldPow hv hv2 n m = (v : F) ^ (-g2WeightForm3 μ (μ + (2, 2))) • m := by
    rw [← powMate_drinfeldPow (hv := hv) (hv2 := hv2) n]
    exact powMate_drinfeldPow_singular hv hv2 n hm
  have hinv : ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.hom.app ⟨n⟩).toFun ∘ₗ
      drinfeldPow hv hv2 n = LinearMap.id := by
    rw [balancedOfBraidedPivotal_twist_hom_app, pivotalIsoApp_hom_eq,
      ← drinfeldIso_hom_toFun (hv := hv) (hv2 := hv2) n]
    change (((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).inv).toFun ∘ₗ LinearMap.id) ∘ₗ
      ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun = LinearMap.id
    rw [LinearMap.comp_id]
    exact congrArg G2LusModHom.toFun (drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom_inv_id
  have happ := congrArg (fun L ↦ L m) hinv
  rw [LinearMap.comp_apply, LinearMap.id_apply, hd, map_smul] at happ
  have hmul := congrArg ((v : F) ^ g2WeightForm3 μ (μ + (2, 2)) • ·) happ
  rw [smul_smul, ← zpow_add₀ v.ne_zero, add_neg_cancel, zpow_zero, one_smul] at hmul
  exact hmul

/-- Balancing equation in `G2PowCat`: double braiding expressed in terms of ribbon twists. -/
theorem doubleBraid_eq_twist (X Y : G2PowCat v hv hv2) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.inv.app X ⊗ₘ
        (balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.inv.app Y) ≫
        (balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.hom.app (X ⊗ Y) := by
  let _ : BalancedCategory (G2PowCat v hv hv2) := balancedOfBraidedPivotal (G2PowCat v hv hv2)
  rw [BalancedCategory.twist_tensor X Y, ← Category.assoc, tensorHom_comp_tensorHom,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]

/-! ### 6. Hopf Link Scalar and Partial Trace Formula -/

/-- Trace cyclicity for `powLeftTrace` on `G2LusModHom`s. -/
theorem powLeftTrace_comp_comm {m n : ℕ} (f : G2LusModHom v m n) (g : G2LusModHom v n m) :
    powLeftTrace v (g.comp f).toFun = powLeftTrace v (f.comp g).toFun := by
  change ∑ a : g2FundPowIdx m, (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) *
      g.toFun (f.toFun (Pi.single a 1)) a =
    ∑ b : g2FundPowIdx n, (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt b)) *
      f.toFun (g.toFun (Pi.single b 1)) b
  have hexp_gf (a : g2FundPowIdx m) : g.toFun (f.toFun (Pi.single a 1)) a =
      ∑ b : g2FundPowIdx n, f.toFun (Pi.single a 1) b * g.toFun (Pi.single b 1) a := by
    have hfa : f.toFun (Pi.single a 1) = ∑ b : g2FundPowIdx n,
        f.toFun (Pi.single a 1) b • Pi.single b (1 : F) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hfa]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hexp_fg (b : g2FundPowIdx n) : f.toFun (g.toFun (Pi.single b 1)) b =
      ∑ a : g2FundPowIdx m, g.toFun (Pi.single b 1) a * f.toFun (Pi.single a 1) b := by
    have hgb : g.toFun (Pi.single b 1) = ∑ a : g2FundPowIdx m,
        g.toFun (Pi.single b 1) a • Pi.single a (1 : F) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hgb]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hexp_gf, hexp_fg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hf : f.toFun (Pi.single a 1) b = 0
  · rw [hf, zero_mul, mul_zero, mul_zero, mul_zero]
  · rw [f.map_wt a b hf]; ring

/-- Closed-form Hopf link scalar of endomorphisms `p : End(P_m)` and `q : End(P_n)`. -/
def hopfLinkPow {m n : ℕ} (p : G2LusModHom v m m) (q : G2LusModHom v n n) : F :=
  powLeftTrace v
    ((braidLusHom hv hv2 n m).comp ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun

lemma hopfLinkPow_eq_unitScalar_trace {m n : ℕ}
    (p : G2LusModHom v m m) (q : G2LusModHom v n n) :
    hopfLinkPow (hv := hv) (hv2 := hv2) p q =
      unitScalar (TauCeti.trace
        (((p : (⟨m⟩ : G2PowCat v hv hv2) ⟶ ⟨m⟩) ⊗ₘ (q : (⟨n⟩ : G2PowCat v hv hv2) ⟶ ⟨n⟩)) ≫
          (β_ (⟨m⟩ : G2PowCat v hv hv2) ⟨n⟩).hom ≫
            (β_ (⟨n⟩ : G2PowCat v hv hv2) ⟨m⟩).hom)) := by
  rw [unitScalar_trace]; rfl

/-- Symmetry of `hopfLinkPow`: `hopfLinkPow p q = hopfLinkPow q p`. -/
theorem hopfLinkPow_symm {m n : ℕ} (p : G2LusModHom v m m) (q : G2LusModHom v n n) :
    hopfLinkPow (hv := hv) (hv2 := hv2) p q = hopfLinkPow (hv := hv) (hv2 := hv2) q p := by
  have hnat : (braidLusHom hv hv2 m n).comp (p.tensor q) =
      (q.tensor p).comp (braidLusHom hv hv2 m n) := by
    let p' : (⟨m⟩ : G2PowCat v hv hv2) ⟶ ⟨m⟩ := p
    let q' : (⟨n⟩ : G2PowCat v hv hv2) ⟶ ⟨n⟩ := q
    have h0 := BraidedCategory.braiding_naturality p' q'
    exact h0
  unfold hopfLinkPow
  rw [hnat, ← G2LusModHom.comp_assoc, powLeftTrace_comp_comm]

/-- Double-braiding left partial trace operator associated to `p : G2LusModHom v m m` acting on
`P_n`. -/
def partialTraceDoubleBraidPow {m : ℕ} (p : G2LusModHom v m m) (n : ℕ) :
    Module.End F (g2FundPowIdx n → F) :=
  leftPartialTraceDoubleBraid (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
    (LinearMap.proj () ∘ₗ evPowLin v m)
    (kronMap LinearMap.id p.toFun (coevPowLin v m (Pi.single () 1)))

/-- On any singular vector `w` of weight `μ` in `P_n`, `partialTraceDoubleBraidPow p n` acts by
the exact weighted character scalar `∑ a, p_{a,a} v^{2⟨μ + ρ, wt a⟩_3}`. -/
theorem partialTraceDoubleBraidPow_singular {m n : ℕ} (p : G2LusModHom v m m)
    {μ : ℤ × ℤ} {w : g2FundPowIdx n → F} (hw : IsSingularVec (g2FundPow v hv hv2 n) μ w) :
    partialTraceDoubleBraidPow (hv := hv) (hv2 := hv2) p n w =
      (∑ a : g2FundPowIdx m, p.toFun (Pi.single a 1) a *
        (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) (g2PowWt a))) • w := by
  let ev : (g2FundPowIdx m × g2FundPowIdx m → F) →ₗ[F] F := LinearMap.proj () ∘ₗ evPowLin v m
  let coev : g2FundPowIdx m × g2FundPowIdx m → F :=
    kronMap LinearMap.id p.toFun (coevPowLin v m (Pi.single () 1))
  have hev : ∀ b c : g2FundPowIdx m, ev (Pi.single (b, c) 1) ≠ 0 →
      (g2FundPow v hv hv2 m).wt b + (g2FundPow v hv hv2 m).wt c = (0, 0) := by
    intro b c hne
    change evPowLin v m (Pi.single (b, c) 1) () ≠ 0 at hne
    rw [evPowLin_single] at hne
    have hcb : c = revPow m b := by by_contra h; simp only [h, ↓reduceIte] at hne; exact hne rfl
    subst hcb
    rw [g2FundPow_wt, g2FundPow_wt, g2PowWt_revPow, add_neg_cancel]; rfl
  have hcoev_val (b c : g2FundPowIdx m) :
      coev (b, c) = coevPowCoeff v b * p.toFun (Pi.single (revPow m b) 1) c := by
    have hco : coevPowLin v m (Pi.single () 1) =
        ∑ d : g2FundPowIdx m, coevPowCoeff v d • Pi.single (d, revPow m d) (1 : F) := by
      funext ⟨d, e⟩
      simp only [coevPowLin_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single d]
      · by_cases he : e = revPow m d <;> simp [he]
      · intro d' _ hd'; simp [Ne.symm hd']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    dsimp only [coev]
    rw [hco, map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, kronMap_single, LinearMap.id_apply]
    rw [Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, one_mul]
    · intro d _ hd; rw [Pi.single_eq_of_ne (Ne.symm hd), zero_mul, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcoev : ∀ b c : g2FundPowIdx m, coev (b, c) ≠ 0 →
      (g2FundPow v hv hv2 m).wt b + (g2FundPow v hv hv2 m).wt c = (0, 0) := by
    intro b c hne
    rw [hcoev_val] at hne
    have hp := p.map_wt (revPow m b) c (right_ne_zero_of_mul hne)
    rw [g2FundPow_wt, g2FundPow_wt, hp, g2PowWt_revPow, add_neg_cancel]; rfl
  have hsing := leftPartialTraceDoubleBraid_singular
    (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) ev coev hev hcoev hw
  refine hsing.trans (congrArg (· • w) ?_)
  calc ∑ b : g2FundPowIdx m, ∑ c : g2FundPowIdx m,
        coev (b, c) * ev (Pi.single (b, c) 1) *
          (v : F) ^ (2 * g2WeightForm3 μ ((g2FundPow v hv hv2 m).wt c))
      = ∑ b : g2FundPowIdx m,
        coev (b, revPow m b) * evPowCoeff v b *
          (v : F) ^ (2 * g2WeightForm3 μ (g2PowWt (revPow m b))) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (revPow m b)]
        · change coev (b, revPow m b) * evPowLin v m (Pi.single (b, revPow m b) 1) () * _ = _
          simp only [evPowLin_single, ↓reduceIte, g2FundPow_wt]
        · intro c _ hc
          change coev (b, c) * evPowLin v m (Pi.single (b, c) 1) () * _ = 0
          simp only [evPowLin_single, hc, ↓reduceIte, mul_zero, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    _ = ∑ a : g2FundPowIdx m, p.toFun (Pi.single a 1) a *
          (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) (g2PowWt a)) := by
        refine Fintype.sum_equiv (revPow m) _ _ fun b ↦ ?_
        rw [hcoev_val]
        have hm := coevPowCoeff_mul_evPowCoeff hv2 b
        calc coevPowCoeff v b * p.toFun (Pi.single (revPow m b) 1) (revPow m b) *
              evPowCoeff v b * (v : F) ^ (2 * g2WeightForm3 μ (g2PowWt (revPow m b)))
            = p.toFun (Pi.single (revPow m b) 1) (revPow m b) *
              ((coevPowCoeff v b * evPowCoeff v b) *
                (v : F) ^ (2 * g2WeightForm3 μ (g2PowWt (revPow m b)))) := by ring
          _ = p.toFun (Pi.single (revPow m b) 1) (revPow m b) *
              ((v : F) ^ (-2 * g2WeightForm3 (1, 1) (g2PowWt b)) *
                (v : F) ^ (2 * g2WeightForm3 μ (g2PowWt (revPow m b)))) := by rw [hm]
          _ = p.toFun (Pi.single (revPow m b) 1) (revPow m b) *
              (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) (g2PowWt (revPow m b))) := by
              rw [← zpow_add₀ v.ne_zero]
              congr 2
              rw [g2PowWt_revPow]
              simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
              ring

/-- `hopfLinkPow p q` equals `powLeftTrace v (partialTraceDoubleBraidPow p n ∘ₗ q.toFun)`. -/
theorem hopfLinkPow_eq_powLeftTrace_partialTrace {m n : ℕ}
    (p : G2LusModHom v m m) (q : G2LusModHom v n n) :
    hopfLinkPow (hv := hv) (hv2 := hv2) p q =
      powLeftTrace v (partialTraceDoubleBraidPow (hv := hv) (hv2 := hv2) p n ∘ₗ q.toFun) := by
  let DB : Module.End F (g2FundPowIdx m × g2FundPowIdx n → F) :=
    g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 m) ∘ₗ
      g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
  have hLHS : hopfLinkPow (hv := hv) (hv2 := hv2) p q =
      ∑ r : g2FundPowIdx m, ∑ a : g2FundPowIdx n,
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt r + g2PowWt a)) *
          (DB ∘ₗ kronMap p.toFun q.toFun) (Pi.single (r, a) 1) (r, a) := by
    have hcomp : ((braidLusHom hv hv2 n m).comp
        ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun =
        permLin (g2SplitEquiv m n).symm ∘ₗ DB ∘ₗ kronMap p.toFun q.toFun ∘ₗ
          permLin (g2SplitEquiv m n) := by
      refine LinearMap.ext fun x ↦ ?_
      change permLin (g2SplitEquiv m n).symm
          (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 m)
            (permLin (g2SplitEquiv n m)
              (permLin (g2SplitEquiv n m).symm
                (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
                  (permLin (g2SplitEquiv m n)
                    (permLin (g2SplitEquiv m n).symm
                      (kronMap p.toFun q.toFun (permLin (g2SplitEquiv m n) x)))))))) =
        permLin (g2SplitEquiv m n).symm
          (DB (kronMap p.toFun q.toFun (permLin (g2SplitEquiv m n) x)))
      have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv m n))
        (kronMap p.toFun q.toFun (permLin (g2SplitEquiv m n) x))
      have h2 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv n m))
        (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
          (kronMap p.toFun q.toFun (permLin (g2SplitEquiv m n) x)))
      exact congrArg (fun z ↦ permLin (F := F) (g2SplitEquiv m n).symm
        (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 m) z))
        ((congrArg (fun z ↦ permLin (F := F) (g2SplitEquiv n m)
          (permLin (g2SplitEquiv n m).symm
            (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) z))) h1).trans h2)
    change powLeftTrace v ((braidLusHom hv hv2 n m).comp
      ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun = _
    rw [hcomp]
    change ∑ u : g2FundPowIdx (m + n),
      (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt u)) *
        ((permLin (g2SplitEquiv m n).symm ∘ₗ DB ∘ₗ kronMap p.toFun q.toFun ∘ₗ
          permLin (g2SplitEquiv m n)) (Pi.single u 1) u) = _
    rw [show ∑ u : g2FundPowIdx (m + n), _ =
        ∑ rc : g2FundPowIdx m × g2FundPowIdx n,
          (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt rc.1 + g2PowWt rc.2)) *
            (DB ∘ₗ kronMap p.toFun q.toFun) (Pi.single rc 1) rc from by
      refine Fintype.sum_equiv (g2SplitEquiv m n) _ _ fun u ↦ ?_
      rw [G2LusModHom.g2PowWt_splitEquiv u]
      simp only [LinearMap.comp_apply, permLin_single, permLin_apply, Equiv.symm_symm]]
    rw [Fintype.sum_prod_type]
  have hRHS : powLeftTrace v (partialTraceDoubleBraidPow (hv := hv) (hv2 := hv2) p n ∘ₗ q.toFun) =
      ∑ r : g2FundPowIdx m, ∑ a : g2FundPowIdx n,
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt r + g2PowWt a)) *
          (DB ∘ₗ kronMap p.toFun q.toFun) (Pi.single (r, a) 1) (r, a) := by
    let coev : g2FundPowIdx m × g2FundPowIdx m → F :=
      kronMap LinearMap.id p.toFun (coevPowLin v m (Pi.single () 1))
    have hcoev_val (b c : g2FundPowIdx m) :
        coev (b, c) = coevPowCoeff v b * p.toFun (Pi.single (revPow m b) 1) c := by
      have hco : coevPowLin v m (Pi.single () 1) =
          ∑ d : g2FundPowIdx m, coevPowCoeff v d • Pi.single (d, revPow m d) (1 : F) := by
        funext ⟨d, e⟩
        simp only [coevPowLin_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single d]
        · by_cases he : e = revPow m d <;> simp [he]
        · intro d' _ hd'; simp [Ne.symm hd']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      dsimp only [coev]
      rw [hco, map_sum, Finset.sum_apply]
      simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, kronMap_single, LinearMap.id_apply]
      rw [Finset.sum_eq_single b]
      · rw [Pi.single_eq_same, one_mul]
      · intro d _ hd; rw [Pi.single_eq_of_ne (Ne.symm hd), zero_mul, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    change ∑ a : g2FundPowIdx n, (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) *
        ∑ b : g2FundPowIdx m, ∑ c : g2FundPowIdx m, ∑ c' : g2FundPowIdx m,
          coev (b, c) * evPowLin v m (Pi.single (b, c') 1) () *
            DB (fun u ↦ (Pi.single c (1 : F) : g2FundPowIdx m → F) u.1 *
              q.toFun (Pi.single a 1) u.2) (c', a) = _
    have hinner (a : g2FundPowIdx n) (b c : g2FundPowIdx m) :
        (∑ c' : g2FundPowIdx m,
          coev (b, c) * evPowLin v m (Pi.single (b, c') 1) () *
            DB (fun u ↦ (Pi.single c (1 : F) : g2FundPowIdx m → F) u.1 *
              q.toFun (Pi.single a 1) u.2) (c', a)) =
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt (revPow m b))) *
          p.toFun (Pi.single (revPow m b) 1) c *
          DB (fun u ↦ (Pi.single c (1 : F) : g2FundPowIdx m → F) u.1 *
            q.toFun (Pi.single a 1) u.2) (revPow m b, a) := by
      rw [Finset.sum_eq_single (revPow m b)]
      · simp only [evPowLin_single, ↓reduceIte]; rw [hcoev_val]
        have hm := coevPowCoeff_mul_evPowCoeff hv2 b
        have hexp : -2 * g2WeightForm3 (1, 1) (g2PowWt b) =
            2 * g2WeightForm3 (1, 1) (g2PowWt (revPow m b)) := by
          rw [g2PowWt_revPow]; simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg]; ring
        rw [hexp] at hm
        rw [mul_right_comm (coevPowCoeff v b) (p.toFun (Pi.single (revPow m b) 1) c)
          (evPowCoeff v b), hm]
      · intro c' _ hc'; simp only [evPowLin_single, hc', ↓reduceIte, mul_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (revPow m) _ _ fun b ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmul_sum :
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) *
          ∑ c : g2FundPowIdx m,
            (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt (revPow m b))) *
              p.toFun (Pi.single (revPow m b) 1) c *
              DB (fun u ↦ (Pi.single c (1 : F) : g2FundPowIdx m → F) u.1 *
                q.toFun (Pi.single a 1) u.2) (revPow m b, a) =
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt (revPow m b) + g2PowWt a)) *
          (DB ∘ₗ kronMap p.toFun q.toFun) (Pi.single (revPow m b, a) 1) (revPow m b, a) := by
      have hexp : 2 * g2WeightForm3 (1, 1) (g2PowWt (revPow m b) + g2PowWt a) =
          2 * g2WeightForm3 (1, 1) (g2PowWt a) +
            2 * g2WeightForm3 (1, 1) (g2PowWt (revPow m b)) := by
        simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
      rw [hexp, zpow_add₀ v.ne_zero, Finset.mul_sum]
      have hk : kronMap p.toFun q.toFun (Pi.single (revPow m b, a) 1) =
          ∑ c : g2FundPowIdx m, p.toFun (Pi.single (revPow m b) 1) c •
            (fun u : g2FundPowIdx m × g2FundPowIdx n ↦
              (Pi.single c (1 : F) : g2FundPowIdx m → F) u.1 * q.toFun (Pi.single a 1) u.2) := by
        funext ⟨c', d'⟩
        rw [kronMap_single, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single c']
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [LinearMap.comp_apply, hk, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [← Finset.mul_sum]
    exact hmul_sum
  exact hLHS.trans hRHS.symm

end G2PowCat

end G2Quantum

end CategoryTheory
