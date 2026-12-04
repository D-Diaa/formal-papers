module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumTheta

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Braiding Hexagons and Singular Partial Traces for $U_v(\mathfrak{g}_2)$

Building on `G2QuantumTheta`, this module proves:

- Both braiding hexagon axioms (`g2Braiding_tensor_right`, `g2Braiding_tensor_left`).
- Singular (highest-weight) vector predicates `IsWeightVec`, `IsSingularVec`, and exact action of
  `g2Theta`, `g2Braiding`, and double braiding on singular vectors.
- Exact scalar eigenvalue `leftPartialTraceDoubleBraid_singular` of the double-braiding left
  partial trace on any singular vector.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section BraidingHexagons

variable {F : Type*} [Field F] {v : Fˣ}

/-! ### 1. Both Braiding Hexagons -/

/-- **Right braiding hexagon**: $\beta_{M, N \otimes P} = (1_N \otimes \beta_{M, P}) \circ
(\beta_{M, N} \otimes 1_P)$ up to associators. -/
theorem g2Braiding_tensor_right (M N P : G2WeightMod F v) :
    g2Braiding M (N.tensor P) =
      assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
        kronMap (g2Braiding M N) LinearMap.id ∘ₗ assocLinInv := by
  let B := max (min M.heightSpan (N.tensor P).heightSpan)
    (min M.heightSpan N.heightSpan + min M.heightSpan P.heightSpan)
  have hB1 : min M.heightSpan N.heightSpan ≤ B :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hB2 : min M.heightSpan P.heightSpan ≤ B :=
    le_trans (Nat.le_add_left _ _) (le_max_right _ _)
  have hB12 : min M.heightSpan (N.tensor P).heightSpan ≤ B := le_max_left _ _
  apply linMap_ext_single
  intro ⟨a, ⟨b, c⟩⟩ ⟨⟨b', c'⟩, a'⟩
  have hLHS :
      g2Braiding M (N.tensor P) (Pi.single (a, (b, c)) 1) ((b', c'), a') =
      (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
        ∑ ν ∈ g2DegBox B, ∑ p ∈ degSplits ν,
          let D₁ := g2DualBasis v p.1
          let D₂ := g2DualBasis v p.2
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            (M.evalF p.2 (D₂.b r₂) ∘ₗ M.evalF p.1 (D₁.b r₁)) (Pi.single a 1) a' *
            (N.opKDeg p.2 ∘ₗ N.evalE p.1 (D₁.bStar r₁)) (Pi.single b 1) b' *
            P.evalE p.2 (D₂.bStar r₂) (Pi.single c 1) c' := by
    simp only [g2Braiding_def, LinearMap.comp_apply, swapLin_apply, g2DiagD_def, diagEnd_apply]
    let bc : (N.tensor P).ι := (b, c)
    let bc' : (N.tensor P).ι := (b', c')
    change (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
      g2Theta M (N.tensor P) (Pi.single (a, bc) (1 : F)) (a', bc') = _
    congr 1
    rw [g2Theta_eq_box M (N.tensor P) hB12, g2ThetaBox_def]
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    let D := (g2DualBasis v ν).swap
    rw [g2ThetaTerm_eq_of_dualBasis M (N.tensor P) D.swap]
    change (∑ r : Fin D.dim, kronMap (M.evalF ν (D.bStar r)) ((N.tensor P).evalE ν (D.b r)))
      (Pi.single (a, bc) (1 : F)) (a', bc') = _
    simp only [LinearMap.sum_apply, Finset.sum_apply, kronMap_single]
    have hE_exp (r : Fin D.dim) :
        (N.tensor P).evalE ν (D.b r) (Pi.single bc 1) bc' =
        ∑ p ∈ degSplits ν, ∑ w : G2Word ν, ∑ u₂ : G2Word p.2, ∑ u₁ : G2Word p.1,
          D.b r w * coprodCoeff v w.1 u₂.1 u₁.1 *
            (N.opKDeg p.2 ∘ₗ evalWordList N.actE u₁.1) (Pi.single b 1) b' *
            evalWordList P.actE u₂.1 (Pi.single c 1) c' := by
      change (∑ w : G2Word ν, D.b r w • evalWordList (tensorActE N P) w.1)
        (Pi.single (b, c) 1) (b', c') = _
      simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      have hw (w : G2Word ν) :
          D.b r w * evalWordList (tensorActE N P) w.1 (Pi.single (b, c) 1) (b', c') =
          ∑ p ∈ degSplits ν, ∑ u₂ : G2Word p.2, ∑ u₁ : G2Word p.1,
            D.b r w * coprodCoeff v w.1 u₂.1 u₁.1 *
              (N.opKDeg p.2 ∘ₗ evalWordList N.actE u₁.1) (Pi.single b 1) b' *
              evalWordList P.actE u₂.1 (Pi.single c 1) c' := by
        rw [evalWordList_tensorE N P w.1, w.2]
        simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, kronMap_single, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ by ring
      simp_rw [hw]
      rw [Finset.sum_comm]
    simp_rw [hE_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨p₁, p₂⟩
    rw [mem_degSplits_iff] at hp
    have hcomm : p₂ + p₁ = ν := (add_comm p₂ p₁).trans hp
    let D₁ := g2DualBasis v p₁
    let D₂ := g2DualBasis v p₂
    let α₂ : G2Free F p₂ →ₗ[F] F :=
      { toFun := fun x ↦ P.evalE p₂ x (Pi.single c 1) c'
        map_add' := fun x y ↦ by simp
        map_smul' := fun s x ↦ by simp }
    let α₁ : G2Free F p₁ →ₗ[F] F :=
      { toFun := fun x ↦ (N.opKDeg p₂ ∘ₗ N.evalE p₁ x) (Pi.single b 1) b'
        map_add' := fun x y ↦ by simp
        map_smul' := fun s x ↦ by simp }
    let βM : G2Free F (p₂ + p₁) →ₗ[F] F :=
      { toFun := fun y ↦ M.evalF (p₂ + p₁) y (Pi.single a 1) a'
        map_add' := fun x y ↦ by simp
        map_smul' := fun s x ↦ by simp }
    have hα₂ : ∀ x ∈ g2Rad v p₂, α₂ x = 0 := fun x hx ↦ by
      change P.evalE p₂ x (Pi.single c 1) c' = 0
      rw [G2WeightMod.evalE_def, P.actE_rad _ x hx]; rfl
    have hα₁ : ∀ x ∈ g2Rad v p₁, α₁ x = 0 := fun x hx ↦ by
      change (N.opKDeg p₂ ∘ₗ N.evalE p₁ x) (Pi.single b 1) b' = 0
      rw [G2WeightMod.evalE_def, N.actE_rad _ x hx]; simp
    have hβM : ∀ y ∈ g2Rad v (p₂ + p₁), βM y = 0 := fun y hy ↦ by
      change M.evalF (p₂ + p₁) y (Pi.single a 1) a' = 0
      rw [G2WeightMod.evalF_def, M.actF_rad _ y hy]; rfl
    subst hcomm
    have hcop := g2DualBasis_coprod_sum p₂ p₁ D D₂.swap D₁.swap α₂ hα₂ α₁ hα₁ βM hβM
    simp only [smul_eq_mul, G2DualBasis.swap_dim, G2DualBasis.swap_b,
      G2DualBasis.swap_bStar] at hcop
    have hL_match :
        (∑ r : Fin D.dim, M.evalF (p₂ + p₁) (D.bStar r) (Pi.single a 1) a' *
          ∑ w : G2Word (p₂ + p₁), ∑ u₂ : G2Word p₂, ∑ u₁ : G2Word p₁,
            D.b r w * coprodCoeff v w.1 u₂.1 u₁.1 *
              (N.opKDeg p₂ ∘ₗ evalWordList N.actE u₁.1) (Pi.single b 1) b' *
              evalWordList P.actE u₂.1 (Pi.single c 1) c') =
        ∑ r : Fin D.dim,
          (∑ w : G2Word (p₂ + p₁), ∑ u₂ : G2Word p₂, ∑ u₁ : G2Word p₁,
            D.b r w * coprodCoeff v w.1 u₂.1 u₁.1 *
              α₂ (g2BasisVec u₂) * α₁ (g2BasisVec u₁)) *
          βM (D.bStar r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm]
      refine congrArg₂ (· * ·) ?_ rfl
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u₂ _ ↦
        Finset.sum_congr rfl fun u₁ _ ↦ ?_
      change _ = D.b r w * coprodCoeff v w.1 u₂.1 u₁.1 *
        P.evalE p₂ (g2BasisVec u₂) (Pi.single c 1) c' *
        (N.opKDeg p₂ ∘ₗ N.evalE p₁ (g2BasisVec u₁)) (Pi.single b 1) b'
      rw [G2WeightMod.evalE_def, G2WeightMod.evalE_def, evalFree_basisVec, evalFree_basisVec]
      ring
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [hL_match, hcop, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    change (P.evalE p₂ (D₂.bStar r₂) (Pi.single c 1) c' *
        (N.opKDeg p₂ ∘ₗ N.evalE p₁ (D₁.bStar r₁)) (Pi.single b 1) b') *
      M.evalF (p₂ + p₁) (mulFree p₂ p₁ (D₂.b r₂) (D₁.b r₁)) (Pi.single a 1) a' =
      (M.evalF p₂ (D₂.b r₂) ∘ₗ M.evalF p₁ (D₁.b r₁)) (Pi.single a 1) a' *
      (N.opKDeg p₂ ∘ₗ N.evalE p₁ (D₁.bStar r₁)) (Pi.single b 1) b' *
      P.evalE p₂ (D₂.bStar r₂) (Pi.single c 1) c'
    rw [G2WeightMod.evalF_def, evalFree_mulFree, ← G2WeightMod.evalF_def, ← G2WeightMod.evalF_def]
    ring
  have hRHS :
      (assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
        kronMap (g2Braiding M N) LinearMap.id ∘ₗ assocLinInv)
        (Pi.single (a, (b, c)) 1) ((b', c'), a') =
      ∑ ν₁ ∈ g2DegBox B, ∑ ν₂ ∈ g2DegBox B,
        (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
          let D₁ := g2DualBasis v ν₁
          let D₂ := g2DualBasis v ν₂
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            (M.evalF ν₂ (D₂.b r₂) ∘ₗ M.evalF ν₁ (D₁.b r₁)) (Pi.single a 1) a' *
            (N.opKDeg ν₂ ∘ₗ N.evalE ν₁ (D₁.bStar r₁)) (Pi.single b 1) b' *
            P.evalE ν₂ (D₂.bStar r₂) (Pi.single c 1) c' := by
    simp only [LinearMap.comp_apply, assocLinInv_single]
    have hstep1 :
        kronMap (g2Braiding M N) (LinearMap.id : Module.End F (P.ι → F))
          (Pi.single ((a, b), c) 1) =
        ∑ a₁ : M.ι, ∑ b₁ : N.ι,
          g2Braiding M N (Pi.single (a, b) 1) (b₁, a₁) • Pi.single ((b₁, a₁), c) 1 := by
      funext ⟨⟨b₁, a₁⟩, c₁⟩
      rw [kronMap_single, LinearMap.id_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · by_cases hc : c₁ = c <;> simp [hc]
        · intro b₂ _ hb₂; simp [hb₂.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b₂ _ ↦ by simp [ha₂.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hstep1]
    simp_rw [map_sum]
    simp only [map_smul, assocLin_single, assocLinInv_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, kronMap_single, LinearMap.id_apply]
    have hb_pick (a₁ : M.ι) :
        (∑ b₁ : N.ι, g2Braiding M N (Pi.single (a, b) 1) (b₁, a₁) *
          ((Pi.single b₁ (1 : F) : N.ι → F) b' *
            g2Braiding M P (Pi.single (a₁, c) 1) (c', a'))) =
        g2Braiding M N (Pi.single (a, b) 1) (b', a₁) *
          g2Braiding M P (Pi.single (a₁, c) 1) (c', a') := by
      rw [Finset.sum_eq_single b']
      · simp
      · intro b₁ _ hb₁; simp [hb₁.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hb_pick, g2Braiding_def, LinearMap.comp_apply, swapLin_apply, g2DiagD_def,
      diagEnd_apply]
    rw [g2Theta_eq_box M N hB1, g2Theta_eq_box M P hB2]
    simp only [g2ThetaBox_def, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ν₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν₁ _ ↦ Finset.sum_congr rfl fun ν₂ _ ↦ ?_
    have hD_shift (a₁ : M.ι) :
        (v : F) ^ g2WeightForm3 (M.wt a₁) (N.wt b') *
          g2ThetaTerm M N ν₁ (Pi.single (a, b) 1) (a₁, b') *
          ((v : F) ^ g2WeightForm3 (M.wt a') (P.wt c') *
            g2ThetaTerm M P ν₂ (Pi.single (a₁, c) 1) (a', c')) =
        (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
          (v : F) ^ g2WeightForm3 (N.wt b') (g2RootVec ν₂) *
          g2ThetaTerm M N ν₁ (Pi.single (a, b) 1) (a₁, b') *
          g2ThetaTerm M P ν₂ (Pi.single (a₁, c) 1) (a', c') := by
      by_cases h2 : g2ThetaTerm M P ν₂ (Pi.single (a₁, c) 1) (a', c') = 0
      · simp [h2]
      · have hwt := (g2ThetaTerm_wt M P ν₂ a₁ a' c c' h2).1
        have ha1 : M.wt a₁ = M.wt a' + g2RootVec ν₂ := by rw [hwt]; abel
        rw [ha1]
        have hlin : g2WeightForm3 (M.wt a' + g2RootVec ν₂) (N.wt b') +
            g2WeightForm3 (M.wt a') (P.wt c') =
            g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') +
              g2WeightForm3 (N.wt b') (g2RootVec ν₂) := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        calc (v : F) ^ g2WeightForm3 (M.wt a' + g2RootVec ν₂) (N.wt b') *
              g2ThetaTerm M N ν₁ (Pi.single (a, b) 1) (a₁, b') *
              ((v : F) ^ g2WeightForm3 (M.wt a') (P.wt c') *
                g2ThetaTerm M P ν₂ (Pi.single (a₁, c) 1) (a', c'))
            = ((v : F) ^ g2WeightForm3 (M.wt a' + g2RootVec ν₂) (N.wt b') *
                (v : F) ^ g2WeightForm3 (M.wt a') (P.wt c')) *
              g2ThetaTerm M N ν₁ (Pi.single (a, b) 1) (a₁, b') *
              g2ThetaTerm M P ν₂ (Pi.single (a₁, c) 1) (a', c') := by ring
          _ = ((v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
                (v : F) ^ g2WeightForm3 (N.wt b') (g2RootVec ν₂)) *
              g2ThetaTerm M N ν₁ (Pi.single (a, b) 1) (a₁, b') *
              g2ThetaTerm M P ν₂ (Pi.single (a₁, c) 1) (a', c') := by
              rw [← zpow_add₀ v.ne_zero, ← zpow_add₀ v.ne_zero, hlin]
          _ = _ := by ring
    simp_rw [hD_shift, g2ThetaTerm_def]
    simp only [LinearMap.sum_apply, Finset.sum_apply, kronMap_single, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext r₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hcomp :
        M.evalF ν₂ ((g2DualBasis v ν₂).b r₂)
            (M.evalF ν₁ ((g2DualBasis v ν₁).b r₁) (Pi.single a 1)) a' =
        ∑ a₁ : M.ι, M.evalF ν₁ ((g2DualBasis v ν₁).b r₁) (Pi.single a 1) a₁ *
          M.evalF ν₂ ((g2DualBasis v ν₂).b r₂) (Pi.single a₁ 1) a' := by
      have hex : M.evalF ν₁ ((g2DualBasis v ν₁).b r₁) (Pi.single a 1) =
          ∑ a₁ : M.ι, M.evalF ν₁ ((g2DualBasis v ν₁).b r₁) (Pi.single a 1) a₁ •
            Pi.single a₁ 1 := by
        funext x; simp [Pi.single_apply]
      conv_lhs => rw [hex, map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hcomp, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    simp only [G2WeightMod.opKDeg_def, diagEnd_apply]
    ring
  change g2Braiding M (N.tensor P) (Pi.single (a, (b, c)) 1) ((b', c'), a') =
    (assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
      kronMap (g2Braiding M N) LinearMap.id ∘ₗ assocLinInv)
      (Pi.single (a, (b, c)) 1) ((b', c'), a')
  rw [hLHS, hRHS, Finset.mul_sum]
  have hreidx :
      (∑ ν ∈ g2DegBox B, (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
        ∑ p ∈ degSplits ν,
          let D₁ := g2DualBasis v p.1
          let D₂ := g2DualBasis v p.2
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            (M.evalF p.2 (D₂.b r₂) ∘ₗ M.evalF p.1 (D₁.b r₁)) (Pi.single a 1) a' *
            (N.opKDeg p.2 ∘ₗ N.evalE p.1 (D₁.bStar r₁)) (Pi.single b 1) b' *
            P.evalE p.2 (D₂.bStar r₂) (Pi.single c 1) c') =
      ∑ p ∈ (g2DegBox B ×ˢ g2DegBox B).filter (fun p ↦ p.1 + p.2 ∈ g2DegBox B),
        (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b' + P.wt c') *
          let D₁ := g2DualBasis v p.1
          let D₂ := g2DualBasis v p.2
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            (M.evalF p.2 (D₂.b r₂) ∘ₗ M.evalF p.1 (D₁.b r₁)) (Pi.single a 1) a' *
            (N.opKDeg p.2 ∘ₗ N.evalE p.1 (D₁.bStar r₁)) (Pi.single b 1) b' *
            P.evalE p.2 (D₂.bStar r₂) (Pi.single c 1) c' := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := g2DegBox B)
      (g := fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1 + p.2)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun ν hν ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨ν₁, ν₂⟩
    simp only [mem_degSplits_iff, Finset.mem_filter, Finset.mem_product,
      mem_g2DegBox_iff] at hν ⊢
    constructor
    · intro h
      have h1 : ν₁.1 + ν₂.1 = ν.1 := congrArg Prod.fst h
      have h2 : ν₁.2 + ν₂.2 = ν.2 := congrArg Prod.snd h
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨by simp only [Prod.fst_add]; omega, by simp only [Prod.snd_add]; omega⟩⟩, h⟩
    · intro h; exact h.2
  rw [hreidx, ← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨ν₁, ν₂⟩ hp hnot ↦ ?_
  have hnotB : ν₁ + ν₂ ∉ g2DegBox B :=
    fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hp, hmem⟩)
  rw [mem_g2DegBox_iff] at hnotB
  have hgt : B < (ν₁.1 + 3 * ν₁.2) + (ν₂.1 + 3 * ν₂.2) := by
    simp only [Prod.fst_add, Prod.snd_add] at hnotB; omega
  have hor : min M.heightSpan N.heightSpan < ν₁.1 + 3 * ν₁.2 ∨
      min M.heightSpan P.heightSpan < ν₂.1 + 3 * ν₂.2 := by
    have hle : min M.heightSpan N.heightSpan + min M.heightSpan P.heightSpan ≤ B :=
      le_max_right _ _
    omega
  rcases hor with h1 | h2
  · have hzero : ∀ r₁ : Fin (g2DualBasis v ν₁).dim, ∀ r₂ : Fin (g2DualBasis v ν₂).dim,
        (M.evalF ν₂ ((g2DualBasis v ν₂).b r₂) ∘ₗ
            M.evalF ν₁ ((g2DualBasis v ν₁).b r₁)) (Pi.single a 1) a' *
          (N.opKDeg ν₂ ∘ₗ N.evalE ν₁ ((g2DualBasis v ν₁).bStar r₁)) (Pi.single b 1) b' *
          P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂) (Pi.single c 1) c' = 0 := by
      intro r₁ r₂
      rcases le_total M.heightSpan N.heightSpan with hMN | hNM
      · rw [min_eq_left hMN] at h1
        rw [M.evalF_eq_zero_of_height_gt h1]; simp
      · rw [min_eq_right hNM] at h1
        rw [N.evalE_eq_zero_of_height_gt h1]; simp
    simp_rw [hzero]; simp
  · have hzero : ∀ r₁ : Fin (g2DualBasis v ν₁).dim, ∀ r₂ : Fin (g2DualBasis v ν₂).dim,
        (M.evalF ν₂ ((g2DualBasis v ν₂).b r₂) ∘ₗ
            M.evalF ν₁ ((g2DualBasis v ν₁).b r₁)) (Pi.single a 1) a' *
          (N.opKDeg ν₂ ∘ₗ N.evalE ν₁ ((g2DualBasis v ν₁).bStar r₁)) (Pi.single b 1) b' *
          P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂) (Pi.single c 1) c' = 0 := by
      intro r₁ r₂
      rcases le_total M.heightSpan P.heightSpan with hMP | hPM
      · rw [min_eq_left hMP] at h2
        rw [M.evalF_eq_zero_of_height_gt h2]; simp
      · rw [min_eq_right hPM] at h2
        rw [P.evalE_eq_zero_of_height_gt h2]; simp
    simp_rw [hzero]; simp

/-- **Left braiding hexagon**: $\beta_{M \otimes N, P} = (\beta_{M, P} \otimes 1_N) \circ
(1_M \otimes \beta_{N, P})$ up to associators. -/
theorem g2Braiding_tensor_left (M N P : G2WeightMod F v) :
    g2Braiding (M.tensor N) P =
      assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
        kronMap LinearMap.id (g2Braiding N P) ∘ₗ assocLin := by
  let B := max (min (M.tensor N).heightSpan P.heightSpan)
    (min M.heightSpan P.heightSpan + min N.heightSpan P.heightSpan)
  have hB1 : min M.heightSpan P.heightSpan ≤ B :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hB2 : min N.heightSpan P.heightSpan ≤ B :=
    le_trans (Nat.le_add_left _ _) (le_max_right _ _)
  have hB12 : min (M.tensor N).heightSpan P.heightSpan ≤ B := le_max_left _ _
  apply linMap_ext_single
  intro ⟨⟨a, b⟩, c⟩ ⟨c', ⟨a', b'⟩⟩
  have hLHS :
      g2Braiding (M.tensor N) P (Pi.single ((a, b), c) 1) (c', (a', b')) =
      (v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
        ∑ ν ∈ g2DegBox B, ∑ p ∈ degSplits ν,
          let D₁ := g2DualBasis v p.1
          let D₂ := g2DualBasis v p.2
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            M.evalF p.1 (D₁.b r₁) (Pi.single a 1) a' *
            (N.opKDegInv p.1 ∘ₗ N.evalF p.2 (D₂.b r₂)) (Pi.single b 1) b' *
            (P.evalE p.1 (D₁.bStar r₁) ∘ₗ P.evalE p.2 (D₂.bStar r₂))
              (Pi.single c 1) c' := by
    simp only [g2Braiding_def, LinearMap.comp_apply, swapLin_apply, g2DiagD_def, diagEnd_apply]
    let ab : (M.tensor N).ι := (a, b)
    let ab' : (M.tensor N).ι := (a', b')
    change (v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
      g2Theta (M.tensor N) P (Pi.single (ab, c) (1 : F)) (ab', c') = _
    congr 1
    rw [g2Theta_eq_box (M.tensor N) P hB12, g2ThetaBox_def]
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    let D := g2DualBasis v ν
    rw [g2ThetaTerm_eq_of_dualBasis (M.tensor N) P D]
    change (∑ r : Fin D.dim, kronMap ((M.tensor N).evalF ν (D.b r)) (P.evalE ν (D.bStar r)))
      (Pi.single (ab, c) (1 : F)) (ab', c') = _
    simp only [LinearMap.sum_apply, Finset.sum_apply, kronMap_single]
    have hF_exp (r : Fin D.dim) :
        (M.tensor N).evalF ν (D.b r) (Pi.single ab 1) ab' =
        ∑ p ∈ degSplits ν, ∑ w : G2Word ν, ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          D.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
            evalWordList M.actF u₁.1 (Pi.single a 1) a' *
            (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1) (Pi.single b 1) b' := by
      change (∑ w : G2Word ν, D.b r w • evalWordList (tensorActF M N) w.1)
        (Pi.single (a, b) 1) (a', b') = _
      simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      have hw (w : G2Word ν) :
          D.b r w * evalWordList (tensorActF M N) w.1 (Pi.single (a, b) 1) (a', b') =
          ∑ p ∈ degSplits ν, ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
            D.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
              evalWordList M.actF u₁.1 (Pi.single a 1) a' *
              (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1) (Pi.single b 1) b' := by
        rw [evalWordList_tensorF M N w.1, w.2]
        simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, kronMap_single, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
          Finset.sum_congr rfl fun u₂ _ ↦ by ring
      simp_rw [hw]
      rw [Finset.sum_comm]
    simp_rw [hF_exp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨p₁, p₂⟩
    rw [mem_degSplits_iff] at hp
    let D₁ := g2DualBasis v p₁
    let D₂ := g2DualBasis v p₂
    let α₁ : G2Free F p₁ →ₗ[F] F :=
      { toFun := fun x ↦ M.evalF p₁ x (Pi.single a 1) a'
        map_add' := fun x y ↦ by simp
        map_smul' := fun s x ↦ by simp }
    let α₂ : G2Free F p₂ →ₗ[F] F :=
      { toFun := fun x ↦ (N.opKDegInv p₁ ∘ₗ N.evalF p₂ x) (Pi.single b 1) b'
        map_add' := fun x y ↦ by simp
        map_smul' := fun s x ↦ by simp }
    let βP : G2Free F (p₁ + p₂) →ₗ[F] F :=
      { toFun := fun y ↦ P.evalE (p₁ + p₂) y (Pi.single c 1) c'
        map_add' := fun x y ↦ by simp
        map_smul' := fun s x ↦ by simp }
    have hα₁ : ∀ x ∈ g2Rad v p₁, α₁ x = 0 := fun x hx ↦ by
      change M.evalF p₁ x (Pi.single a 1) a' = 0
      rw [G2WeightMod.evalF_def, M.actF_rad _ x hx]; rfl
    have hα₂ : ∀ x ∈ g2Rad v p₂, α₂ x = 0 := fun x hx ↦ by
      change (N.opKDegInv p₁ ∘ₗ N.evalF p₂ x) (Pi.single b 1) b' = 0
      rw [G2WeightMod.evalF_def, N.actF_rad _ x hx]; simp
    have hβP : ∀ y ∈ g2Rad v (p₁ + p₂), βP y = 0 := fun y hy ↦ by
      change P.evalE (p₁ + p₂) y (Pi.single c 1) c' = 0
      rw [G2WeightMod.evalE_def, P.actE_rad _ y hy]; rfl
    subst hp
    have hcop := g2DualBasis_coprod_sum p₁ p₂ D D₁ D₂ α₁ hα₁ α₂ hα₂ βP hβP
    simp only [smul_eq_mul] at hcop
    have hL_match :
        (∑ r : Fin D.dim,
          (∑ w : G2Word (p₁ + p₂), ∑ u₁ : G2Word p₁, ∑ u₂ : G2Word p₂,
            D.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
              evalWordList M.actF u₁.1 (Pi.single a 1) a' *
              (N.opKDegInv p₁ ∘ₗ evalWordList N.actF u₂.1) (Pi.single b 1) b') *
          P.evalE (p₁ + p₂) (D.bStar r) (Pi.single c 1) c') =
        ∑ r : Fin D.dim,
          (∑ w : G2Word (p₁ + p₂), ∑ u₁ : G2Word p₁, ∑ u₂ : G2Word p₂,
            D.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
              α₁ (g2BasisVec u₁) * α₂ (g2BasisVec u₂)) *
          βP (D.bStar r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine congrArg₂ (· * ·) ?_ rfl
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
        Finset.sum_congr rfl fun u₂ _ ↦ ?_
      change _ = D.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
        M.evalF p₁ (g2BasisVec u₁) (Pi.single a 1) a' *
        (N.opKDegInv p₁ ∘ₗ N.evalF p₂ (g2BasisVec u₂)) (Pi.single b 1) b'
      rw [G2WeightMod.evalF_def, G2WeightMod.evalF_def, evalFree_basisVec, evalFree_basisVec]
    dsimp only
    simp_rw [← Finset.sum_mul]
    rw [hL_match, hcop]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    change (M.evalF p₁ (D₁.b r₁) (Pi.single a 1) a' *
        (N.opKDegInv p₁ ∘ₗ N.evalF p₂ (D₂.b r₂)) (Pi.single b 1) b') *
      P.evalE (p₁ + p₂) (mulFree p₁ p₂ (D₁.bStar r₁) (D₂.bStar r₂))
        (Pi.single c 1) c' =
      M.evalF p₁ (D₁.b r₁) (Pi.single a 1) a' *
      (N.opKDegInv p₁ ∘ₗ N.evalF p₂ (D₂.b r₂)) (Pi.single b 1) b' *
      (P.evalE p₁ (D₁.bStar r₁) ∘ₗ P.evalE p₂ (D₂.bStar r₂)) (Pi.single c 1) c'
    rw [G2WeightMod.evalE_def, evalFree_mulFree, ← G2WeightMod.evalE_def, ← G2WeightMod.evalE_def]
  have hRHS :
      (assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
        kronMap LinearMap.id (g2Braiding N P) ∘ₗ assocLin)
        (Pi.single ((a, b), c) 1) (c', (a', b')) =
      ∑ ν₁ ∈ g2DegBox B, ∑ ν₂ ∈ g2DegBox B,
        (v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
          let D₁ := g2DualBasis v ν₁
          let D₂ := g2DualBasis v ν₂
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            M.evalF ν₁ (D₁.b r₁) (Pi.single a 1) a' *
            (N.opKDegInv ν₁ ∘ₗ N.evalF ν₂ (D₂.b r₂)) (Pi.single b 1) b' *
            (P.evalE ν₁ (D₁.bStar r₁) ∘ₗ P.evalE ν₂ (D₂.bStar r₂))
              (Pi.single c 1) c' := by
    simp only [LinearMap.comp_apply, assocLin_single]
    have hstep1 :
        kronMap (LinearMap.id : Module.End F (M.ι → F)) (g2Braiding N P)
          (Pi.single (a, (b, c)) 1) =
        ∑ c₁ : P.ι, ∑ b₁ : N.ι,
          g2Braiding N P (Pi.single (b, c) 1) (c₁, b₁) • Pi.single (a, (c₁, b₁)) 1 := by
      funext ⟨a₁, ⟨c₁, b₁⟩⟩
      rw [kronMap_single, LinearMap.id_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single b₁]
        · by_cases ha : a₁ = a <;> simp [ha]
        · intro b₂ _ hb₂; simp [hb₂.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun b₂ _ ↦ by simp [hc₂.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hstep1]
    simp_rw [map_sum]
    simp only [map_smul, assocLinInv_single, assocLin_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, kronMap_single, LinearMap.id_apply]
    have hb_pick (c₁ : P.ι) :
        (∑ b₁ : N.ι, g2Braiding N P (Pi.single (b, c) 1) (c₁, b₁) *
          (g2Braiding M P (Pi.single (a, c₁) 1) (c', a') *
            (Pi.single b₁ (1 : F) : N.ι → F) b')) =
        g2Braiding N P (Pi.single (b, c) 1) (c₁, b') *
          g2Braiding M P (Pi.single (a, c₁) 1) (c', a') := by
      rw [Finset.sum_eq_single b']
      · simp
      · intro b₁ _ hb₁; simp [hb₁.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hb_pick, g2Braiding_def, LinearMap.comp_apply, swapLin_apply, g2DiagD_def,
      diagEnd_apply]
    rw [g2Theta_eq_box N P hB2, g2Theta_eq_box M P hB1]
    simp only [g2ThetaBox_def, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ν₁
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν₁ _ ↦ Finset.sum_congr rfl fun ν₂ _ ↦ ?_
    have hD_shift (c₁ : P.ι) :
        (v : F) ^ g2WeightForm3 (N.wt b') (P.wt c₁) *
          g2ThetaTerm N P ν₂ (Pi.single (b, c) 1) (b', c₁) *
          ((v : F) ^ g2WeightForm3 (M.wt a') (P.wt c') *
            g2ThetaTerm M P ν₁ (Pi.single (a, c₁) 1) (a', c')) =
        (v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
          (v : F) ^ (-g2WeightForm3 (N.wt b') (g2RootVec ν₁)) *
          g2ThetaTerm M P ν₁ (Pi.single (a, c₁) 1) (a', c') *
          g2ThetaTerm N P ν₂ (Pi.single (b, c) 1) (b', c₁) := by
      by_cases h1 : g2ThetaTerm M P ν₁ (Pi.single (a, c₁) 1) (a', c') = 0
      · simp [h1]
      · have hwt := (g2ThetaTerm_wt M P ν₁ a a' c₁ c' h1).2
        have hc1 : P.wt c₁ = P.wt c' - g2RootVec ν₁ := by rw [hwt]; abel
        rw [hc1]
        have hlin : g2WeightForm3 (N.wt b') (P.wt c' - g2RootVec ν₁) +
            g2WeightForm3 (M.wt a') (P.wt c') =
            g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') +
              (-g2WeightForm3 (N.wt b') (g2RootVec ν₁)) := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
        calc (v : F) ^ g2WeightForm3 (N.wt b') (P.wt c' - g2RootVec ν₁) *
              g2ThetaTerm N P ν₂ (Pi.single (b, c) 1) (b', c₁) *
              ((v : F) ^ g2WeightForm3 (M.wt a') (P.wt c') *
                g2ThetaTerm M P ν₁ (Pi.single (a, c₁) 1) (a', c'))
            = ((v : F) ^ g2WeightForm3 (N.wt b') (P.wt c' - g2RootVec ν₁) *
                (v : F) ^ g2WeightForm3 (M.wt a') (P.wt c')) *
              g2ThetaTerm M P ν₁ (Pi.single (a, c₁) 1) (a', c') *
              g2ThetaTerm N P ν₂ (Pi.single (b, c) 1) (b', c₁) := by ring
          _ = ((v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
                (v : F) ^ (-g2WeightForm3 (N.wt b') (g2RootVec ν₁))) *
              g2ThetaTerm M P ν₁ (Pi.single (a, c₁) 1) (a', c') *
              g2ThetaTerm N P ν₂ (Pi.single (b, c) 1) (b', c₁) := by
              rw [← zpow_add₀ v.ne_zero, ← zpow_add₀ v.ne_zero, hlin]
          _ = _ := by ring
    simp_rw [hD_shift, g2ThetaTerm_def]
    simp only [LinearMap.sum_apply, Finset.sum_apply, kronMap_single, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext r₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hcomp :
        P.evalE ν₁ ((g2DualBasis v ν₁).bStar r₁)
            (P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂) (Pi.single c 1)) c' =
        ∑ c₁ : P.ι, P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂) (Pi.single c 1) c₁ *
          P.evalE ν₁ ((g2DualBasis v ν₁).bStar r₁) (Pi.single c₁ 1) c' := by
      have hex : P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂) (Pi.single c 1) =
          ∑ c₁ : P.ι, P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂) (Pi.single c 1) c₁ •
            Pi.single c₁ 1 := by
        funext x; simp [Pi.single_apply]
      conv_lhs => rw [hex, map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hcomp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    simp only [G2WeightMod.opKDegInv_def, diagEnd_apply]
    ring
  change g2Braiding (M.tensor N) P (Pi.single ((a, b), c) 1) (c', (a', b')) =
    (assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
      kronMap LinearMap.id (g2Braiding N P) ∘ₗ assocLin)
      (Pi.single ((a, b), c) 1) (c', (a', b'))
  rw [hLHS, hRHS, Finset.mul_sum]
  have hreidx :
      (∑ ν ∈ g2DegBox B, (v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
        ∑ p ∈ degSplits ν,
          let D₁ := g2DualBasis v p.1
          let D₂ := g2DualBasis v p.2
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            M.evalF p.1 (D₁.b r₁) (Pi.single a 1) a' *
            (N.opKDegInv p.1 ∘ₗ N.evalF p.2 (D₂.b r₂)) (Pi.single b 1) b' *
            (P.evalE p.1 (D₁.bStar r₁) ∘ₗ P.evalE p.2 (D₂.bStar r₂))
              (Pi.single c 1) c') =
      ∑ p ∈ (g2DegBox B ×ˢ g2DegBox B).filter (fun p ↦ p.1 + p.2 ∈ g2DegBox B),
        (v : F) ^ g2WeightForm3 (M.wt a' + N.wt b') (P.wt c') *
          let D₁ := g2DualBasis v p.1
          let D₂ := g2DualBasis v p.2
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
            M.evalF p.1 (D₁.b r₁) (Pi.single a 1) a' *
            (N.opKDegInv p.1 ∘ₗ N.evalF p.2 (D₂.b r₂)) (Pi.single b 1) b' *
            (P.evalE p.1 (D₁.bStar r₁) ∘ₗ P.evalE p.2 (D₂.bStar r₂))
              (Pi.single c 1) c' := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := g2DegBox B)
      (g := fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1 + p.2)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun ν hν ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨ν₁, ν₂⟩
    simp only [mem_degSplits_iff, Finset.mem_filter, Finset.mem_product,
      mem_g2DegBox_iff] at hν ⊢
    constructor
    · intro h
      have h1 : ν₁.1 + ν₂.1 = ν.1 := congrArg Prod.fst h
      have h2 : ν₁.2 + ν₂.2 = ν.2 := congrArg Prod.snd h
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨by simp only [Prod.fst_add]; omega, by simp only [Prod.snd_add]; omega⟩⟩, h⟩
    · intro h; exact h.2
  rw [hreidx, ← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨ν₁, ν₂⟩ hp hnot ↦ ?_
  have hnotB : ν₁ + ν₂ ∉ g2DegBox B :=
    fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hp, hmem⟩)
  rw [mem_g2DegBox_iff] at hnotB
  have hgt : B < (ν₁.1 + 3 * ν₁.2) + (ν₂.1 + 3 * ν₂.2) := by
    simp only [Prod.fst_add, Prod.snd_add] at hnotB; omega
  have hor : min M.heightSpan P.heightSpan < ν₁.1 + 3 * ν₁.2 ∨
      min N.heightSpan P.heightSpan < ν₂.1 + 3 * ν₂.2 := by
    have hle : min M.heightSpan P.heightSpan + min N.heightSpan P.heightSpan ≤ B :=
      le_max_right _ _
    omega
  rcases hor with h1 | h2
  · have hzero : ∀ r₁ : Fin (g2DualBasis v ν₁).dim, ∀ r₂ : Fin (g2DualBasis v ν₂).dim,
        M.evalF ν₁ ((g2DualBasis v ν₁).b r₁) (Pi.single a 1) a' *
          (N.opKDegInv ν₁ ∘ₗ
            N.evalF ν₂ ((g2DualBasis v ν₂).b r₂)) (Pi.single b 1) b' *
          (P.evalE ν₁ ((g2DualBasis v ν₁).bStar r₁) ∘ₗ
            P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂)) (Pi.single c 1) c' = 0 := by
      intro r₁ r₂
      rcases le_total M.heightSpan P.heightSpan with hMP | hPM
      · rw [min_eq_left hMP] at h1
        rw [M.evalF_eq_zero_of_height_gt h1]; simp
      · rw [min_eq_right hPM] at h1
        rw [P.evalE_eq_zero_of_height_gt h1]; simp
    simp_rw [hzero]; simp
  · have hzero : ∀ r₁ : Fin (g2DualBasis v ν₁).dim, ∀ r₂ : Fin (g2DualBasis v ν₂).dim,
        M.evalF ν₁ ((g2DualBasis v ν₁).b r₁) (Pi.single a 1) a' *
          (N.opKDegInv ν₁ ∘ₗ
            N.evalF ν₂ ((g2DualBasis v ν₂).b r₂)) (Pi.single b 1) b' *
          (P.evalE ν₁ ((g2DualBasis v ν₁).bStar r₁) ∘ₗ
            P.evalE ν₂ ((g2DualBasis v ν₂).bStar r₂)) (Pi.single c 1) c' = 0 := by
      intro r₁ r₂
      rcases le_total N.heightSpan P.heightSpan with hNP | hPN
      · rw [min_eq_left hNP] at h2
        rw [N.evalF_eq_zero_of_height_gt h2]; simp
      · rw [min_eq_right hPN] at h2
        rw [P.evalE_eq_zero_of_height_gt h2]; simp
    simp_rw [hzero]; simp

/-! ### 2. Singular Vectors, Braiding, and Double-Braiding Partial Trace -/

/-- A vector `x : M.ι → F` is a weight vector of weight `μ`. -/
def IsWeightVec (M : G2WeightMod F v) (μ : ℤ × ℤ) (x : M.ι → F) : Prop :=
  ∀ a : M.ι, x a ≠ 0 → M.wt a = μ

@[simp] lemma isWeightVec_zero (M : G2WeightMod F v) (μ : ℤ × ℤ) :
    IsWeightVec M μ 0 := fun _ h ↦ (h rfl).elim

/-- A vector `x : M.ι → F` is a singular (highest-weight) vector of weight `μ`. -/
def IsSingularVec (M : G2WeightMod F v) (μ : ℤ × ℤ) (x : M.ι → F) : Prop :=
  IsWeightVec M μ x ∧ ∀ i : Fin 2, M.actE i x = 0

@[simp] lemma isSingularVec_zero (M : G2WeightMod F v) (μ : ℤ × ℤ) :
    IsSingularVec M μ 0 := ⟨isWeightVec_zero M μ, fun i ↦ map_zero (M.actE i)⟩

lemma evalWordE_singular_eq_zero {M : G2WeightMod F v} {μ : ℤ × ℤ} {x : M.ι → F}
    (hx : IsSingularVec M μ x) {w : List (Fin 2)} (hw : w ≠ []) :
    evalWordList M.actE w x = 0 := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    cases w with
    | nil => simp [hx.2 i]
    | cons j w' =>
      rw [evalWordList_cons, LinearMap.comp_apply, ih (List.cons_ne_nil j w'), map_zero]

lemma evalE_singular_eq_zero {M : G2WeightMod F v} {μ : ℤ × ℤ} {x : M.ι → F}
    (hx : IsSingularVec M μ x) {ν : ℕ × ℕ} (hν : ν ≠ (0, 0)) (y : G2Free F ν) :
    M.evalE ν y x = 0 := by
  rw [M.evalE_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hw : w.1 ≠ [] := fun h ↦ hν (by rw [← w.2, h]; rfl)
  rw [evalWordE_singular_eq_zero hx hw, smul_zero]

/-- On `u ⊗ w` with `w` singular, $\Theta_{M, N}(u \otimes w) = u \otimes w$. -/
theorem g2Theta_apply_singular_right {M N : G2WeightMod F v} {μ : ℤ × ℤ}
    (u : M.ι → F) {w : N.ι → F} (hw : IsSingularVec N μ w) :
    g2Theta M N (fun p ↦ u p.1 * w p.2) = fun p ↦ u p.1 * w p.2 := by
  rw [g2Theta_def, g2ThetaBox_def]
  have h0 : (0, 0) ∈ g2DegBox (min M.heightSpan N.heightSpan) := by
    rw [mem_g2DegBox_iff]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [← Finset.add_sum_erase _ _ h0, g2ThetaTerm_zero, LinearMap.add_apply, LinearMap.id_apply]
  have hrest :
      (∑ ν ∈ (g2DegBox (min M.heightSpan N.heightSpan)).erase (0, 0), g2ThetaTerm M N ν)
        (fun p ↦ u p.1 * w p.2) = 0 := by
    funext p
    simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hne : ν ≠ (0, 0) := (Finset.mem_erase.mp hν).1
    rw [g2ThetaTerm_def]
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [kronMap_apply_mul, evalE_singular_eq_zero hw hne, Pi.zero_apply, mul_zero]
  rw [hrest, add_zero]

/-- On `u ⊗ w` with `u` of weight `μ₁` and `w` singular of weight `μ₂`,
$\beta_{M, N}(u \otimes w) = v^{\langle \mu_1, \mu_2 \rangle_3} (w \otimes u)$. -/
theorem g2Braiding_apply_singular_right {M N : G2WeightMod F v} {μ₁ μ₂ : ℤ × ℤ}
    {u : M.ι → F} (hu : IsWeightVec M μ₁ u) {w : N.ι → F} (hw : IsSingularVec N μ₂ w) :
    g2Braiding M N (fun p ↦ u p.1 * w p.2) =
      (v : F) ^ g2WeightForm3 μ₁ μ₂ • (fun p ↦ w p.1 * u p.2) := by
  funext ⟨b, a⟩
  simp only [g2Braiding_def, LinearMap.comp_apply, g2Theta_apply_singular_right u hw, swapLin_apply,
    g2DiagD_def, diagEnd_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : u a * w b = 0
  · rw [h0, mul_zero]
    have h0' : w b * u a = 0 := by rw [mul_comm, h0]
    rw [h0', mul_zero]
  · rw [hu a (left_ne_zero_of_mul h0), hw.1 b (right_ne_zero_of_mul h0)]; ring

/-- On `u ⊗ w` with both `u` and `w` singular, the double braiding scales by
$v^{2 \langle \mu_1, \mu_2 \rangle_3}$. -/
theorem doubleBraiding_apply_singular {M N : G2WeightMod F v} {μ₁ μ₂ : ℤ × ℤ}
    {u : M.ι → F} (hu : IsSingularVec M μ₁ u)
    {w : N.ι → F} (hw : IsSingularVec N μ₂ w) :
    (g2Braiding N M ∘ₗ g2Braiding M N) (fun p ↦ u p.1 * w p.2) =
      (v : F) ^ (2 * g2WeightForm3 μ₁ μ₂) • (fun p ↦ u p.1 * w p.2) := by
  rw [LinearMap.comp_apply, g2Braiding_apply_singular_right hu.1 hw, map_smul,
    g2Braiding_apply_singular_right hw.1 hu, smul_smul, ← zpow_add₀ v.ne_zero]
  congr 2
  simp only [g2WeightForm3_eq]; ring

/-- Left partial trace of the double braiding `g2Braiding M N ∘ₗ g2Braiding N M` over `N`
with pairing `ev : (N.ι × N.ι → F) →ₗ[F] F` and copairing `coev : N.ι × N.ι → F`. -/
noncomputable def leftPartialTraceDoubleBraid (N M : G2WeightMod F v)
    (ev : (N.ι × N.ι → F) →ₗ[F] F) (coev : N.ι × N.ι → F) :
    Module.End F (M.ι → F) where
  toFun m a' :=
    ∑ b : N.ι, ∑ c : N.ι, ∑ c' : N.ι,
      coev (b, c) * ev (Pi.single (b, c') (1 : F)) *
        (g2Braiding M N ∘ₗ g2Braiding N M)
          (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * m p.2) (c', a')
  map_add' m₁ m₂ := by
    funext a'
    have hadd (c : N.ι) :
        (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * (m₁ + m₂) p.2) =
        (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * m₁ p.2) +
          (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * m₂ p.2) := by
      funext p; simp [mul_add]
    simp_rw [hadd, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' s m := by
    funext a'
    have hsm (c : N.ι) :
        (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * (s • m) p.2) =
        s • (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * m p.2) := by
      funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

lemma leftPartialTraceDoubleBraid_apply (N M : G2WeightMod F v)
    (ev : (N.ι × N.ι → F) →ₗ[F] F) (coev : N.ι × N.ι → F) (m : M.ι → F) (a' : M.ι) :
    leftPartialTraceDoubleBraid N M ev coev m a' =
      ∑ b : N.ι, ∑ c : N.ι, ∑ c' : N.ι,
        coev (b, c) * ev (Pi.single (b, c') (1 : F)) *
          (g2Braiding M N ∘ₗ g2Braiding N M)
            (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * m p.2) (c', a') := rfl

/-- **Exact eigenvalue of `leftPartialTraceDoubleBraid` on any singular vector**:
for weight-preserving `ev` and `coev` on `N` and any singular vector `m` of weight `μ` in `M`,
every `ν ≠ (0, 0)` term in $\Theta_{M, N}$ is strictly height-raising on `N` and killed by `ev`,
leaving the exact scalar $\sum_{b, c} \mathrm{coev}(b, c)\,\mathrm{ev}(b, c)\,
v^{2 \langle \mu, \mathrm{wt}\,c \rangle_3}$. -/
theorem leftPartialTraceDoubleBraid_singular (N M : G2WeightMod F v)
    (ev : (N.ι × N.ι → F) →ₗ[F] F) (coev : N.ι × N.ι → F)
    (hev : ∀ b c : N.ι, ev (Pi.single (b, c) 1) ≠ 0 → N.wt b + N.wt c = (0, 0))
    (hcoev : ∀ b c : N.ι, coev (b, c) ≠ 0 → N.wt b + N.wt c = (0, 0))
    {μ : ℤ × ℤ} {m : M.ι → F} (hm : IsSingularVec M μ m) :
    leftPartialTraceDoubleBraid N M ev coev m =
      (∑ b : N.ι, ∑ c : N.ι,
        coev (b, c) * ev (Pi.single (b, c) 1) *
          (v : F) ^ (2 * g2WeightForm3 μ (N.wt c))) • m := by
  funext a'
  simp only [leftPartialTraceDoubleBraid_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hc_wt : IsWeightVec N (N.wt c) (Pi.single c 1) := by
    intro d hd
    have hcd : d = c := by by_contra hne; exact hd (by simp [hne])
    rw [hcd]
  have hdb :
      (g2Braiding M N ∘ₗ g2Braiding N M)
        (fun p : N.ι × M.ι ↦ (Pi.single c (1 : F) : N.ι → F) p.1 * m p.2) =
      (v : F) ^ g2WeightForm3 (N.wt c) μ •
        g2Braiding M N
          (fun p : M.ι × N.ι ↦ m p.1 * (Pi.single c (1 : F) : N.ι → F) p.2) := by
    rw [LinearMap.comp_apply, g2Braiding_apply_singular_right hc_wt hm, map_smul]
  simp_rw [hdb, Pi.smul_apply, smul_eq_mul]
  by_cases hco : coev (b, c) = 0
  · simp [hco]
  · have hwt_bc : N.wt b + N.wt c = (0, 0) := hcoev b c hco
    have hterm (c' : N.ι) :
        coev (b, c) * ev (Pi.single (b, c') 1) *
          ((v : F) ^ g2WeightForm3 (N.wt c) μ *
            g2Braiding M N
              (fun p : M.ι × N.ι ↦ m p.1 * (Pi.single c (1 : F) : N.ι → F) p.2) (c', a')) =
        if c' = c then
          coev (b, c) * ev (Pi.single (b, c) 1) *
            (v : F) ^ (2 * g2WeightForm3 μ (N.wt c)) * m a'
        else 0 := by
      by_cases hevc : ev (Pi.single (b, c') 1) = 0
      · split_ifs with hcc
        · subst hcc; simp [hevc]
        · simp [hevc]
      · have hwt_bc' : N.wt b + N.wt c' = (0, 0) := hev b c' hevc
        have hwt_eq : N.wt c' = N.wt c := by
          have := hwt_bc'.trans hwt_bc.symm
          exact add_left_cancel this
        have hth_eq :
            g2Theta M N
              (fun p : M.ι × N.ι ↦ m p.1 * (Pi.single c (1 : F) : N.ι → F) p.2) (a', c') =
            if c' = c then m a' else 0 := by
          rw [g2Theta_def, g2ThetaBox_def]
          have h0 : (0, 0) ∈ g2DegBox (min M.heightSpan N.heightSpan) := by
            rw [mem_g2DegBox_iff]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          rw [← Finset.add_sum_erase _ _ h0, g2ThetaTerm_zero, LinearMap.add_apply,
            LinearMap.id_apply, Pi.add_apply]
          have hrest :
              (∑ ν ∈ (g2DegBox (min M.heightSpan N.heightSpan)).erase (0, 0),
                g2ThetaTerm M N ν)
                (fun p : M.ι × N.ι ↦ m p.1 * (Pi.single c (1 : F) : N.ι → F) p.2) (a', c') = 0 := by
            simp only [LinearMap.sum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun ν hν ↦ ?_
            have hne : ν ≠ (0, 0) := (Finset.mem_erase.mp hν).1
            rw [g2ThetaTerm_def]
            simp only [LinearMap.sum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [kronMap_apply_mul]
            have hE0 : N.evalE ν ((g2DualBasis v ν).bStar r) (Pi.single c 1) c' = 0 := by
              by_contra hEne
              have hwtE := N.evalE_wt _ c' c hEne
              rw [hwt_eq] at hwtE
              have hh := congrArg g2Height hwtE
              rw [g2Height_add, g2Height_rootVec] at hh
              apply hne; ext <;> omega
            rw [hE0, mul_zero]
          rw [hrest, add_zero, Pi.single_apply]
          split_ifs <;> simp
        simp only [g2Braiding_def, LinearMap.comp_apply, swapLin_apply, g2DiagD_def, diagEnd_apply,
          hth_eq]
        by_cases hcc : c' = c
        · subst hcc
          simp only [↓reduceIte]
          by_cases hma : m a' = 0
          · simp [hma]
          · rw [hm.1 a' hma]
            have hexp : g2WeightForm3 (N.wt c') μ + g2WeightForm3 μ (N.wt c') =
                2 * g2WeightForm3 μ (N.wt c') := by
              simp only [g2WeightForm3_eq]; ring
            calc coev (b, c') * ev (Pi.single (b, c') 1) *
                  ((v : F) ^ g2WeightForm3 (N.wt c') μ *
                    ((v : F) ^ g2WeightForm3 μ (N.wt c') * m a'))
                = coev (b, c') * ev (Pi.single (b, c') 1) *
                  ((v : F) ^ g2WeightForm3 (N.wt c') μ *
                    (v : F) ^ g2WeightForm3 μ (N.wt c')) * m a' := by ring
              _ = _ := by rw [← zpow_add₀ v.ne_zero, hexp]
        · simp [hcc]
    simp_rw [hterm]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc']
    · intro h; exact (h (Finset.mem_univ _)).elim

end BraidingHexagons

end G2Quantum

end CategoryTheory
