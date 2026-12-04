/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearTorsion
public import PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree

import PaperLib.Algebra.KTheory.BassMilnorSerre.ScalarUnitAugment
import PaperLib.Algebra.KTheory.NeatCongruence.HomologyFiniteGeneration
import PaperLib.Algebra.KTheory.VoronoiTorsion.HadamardChainTorsion
import PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Special Linear Group Homology Torsion Bounds via Restricted Bar–Voronoï Resolution

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
finiteness and explicit single-exponential discriminant bounds on the degree-two integral group
homology torsion subgroup `addTorsionSubgroup (groupHomology (Rep.trivial ℤ (SL_N(𝓞 F₀)) ℤ) 2)`
for `2 ≤ N` (`specialLinear_voronoi_cap_of_rank`) and at Garland–Suslin matrix rank `N = 12`
(`specialLinear_voronoi_torsion_cap`):

1. **Restricted `AugSL F₀ N` Bar–Voronoï Resolution and Orbit Bounds**:
   restricts the free `GL_N(𝓞 F₀)` Bar–Voronoï resolution of `ℤ` along `augToGL F₀ N` to bound
   `AugSL F₀ N`-orbits and Hadamard homology torsion on `addTorsionSubgroup H_q(AugSL F₀ N, ℤ)`.
2. **Split-Retract Descent onto `SL_N(𝓞 F₀)` (`specialLinear_voronoi_cap_of_rank`,
   `specialLinear_voronoi_torsion_cap`)**:
   embeds `addTorsionSubgroup H_2(SL_N(𝓞 F₀), ℤ)` into `addTorsionSubgroup H_2(AugSL F₀ N, ℤ)` via
   `ScalarUnitAugment.barHomMap_injective_of_retract` and `SpecialLinearTorsion.barHomEquivGroupH2`.
-/

public noncomputable section

open PaperLib.AlgebraicKTheory.SimplicialPoset CategoryTheory Finset Function Limits Matrix Module
open NumberField Set Submodule
open PaperLib.Algebra.KTheory.HomologyFinGen
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.BassMilnorSerre.ScalarUnitAugment
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open PaperLib.Algebra.KTheory.VoronoiTorsion.HadamardChainTorsion
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open scoped BigOperators Matrix MonoidAlgebra NumberField Pointwise TensorProduct
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearHomology

private def expBound (F₀ : Type) [Field F₀] [NumberField F₀] (C : ℝ) (B N : ℕ) : ℝ :=
  Real.exp (C * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ B *
    Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)))

private theorem expBound_def (F₀ : Type) [Field F₀] [NumberField F₀] (C : ℝ) (B N : ℕ) :
    expBound F₀ C B N =
      Real.exp (C * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ B *
        Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) :=
  rfl

private theorem expBound_pos (F₀ : Type) [Field F₀] [NumberField F₀] (C : ℝ) (B N : ℕ) :
    0 < expBound F₀ C B N :=
  Real.exp_pos _

private theorem one_le_expBound (F₀ : Type) [Field F₀] [NumberField F₀]
    {C : ℝ} (hC : 0 ≤ C) (B N : ℕ) :
    1 ≤ expBound F₀ C B N :=
  Real.one_le_exp (mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) B))
    (log_two_discr_nonneg F₀))

/-! ### 1. Restricted Bar–Voronoï Resolution and Orbit Cap over `AugSL F₀ N` -/

private structure BarCell (F : Type) [Field F] [NumberField F] (N n : ℕ) where
  p : ℕ
  r : ℕ
  degEq : r + p = n
  bar : Fin (p + 1) → GL (Fin N) (𝓞 F) ⧸ congThreeKer F N
  chain : StrictChain (VoronoiFace F N) r

private scoped instance instGLCellAction (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MulAction (GL (Fin N) (𝓞 F)) (BarCell F N n) where
  smul g w := ⟨w.p, w.r, w.degEq, g • w.bar, g • w.chain⟩
  one_smul w := by
    cases w
    exact congrArg₂ (BarCell.mk _ _ _) (one_smul _ _) (one_smul _ _)
  mul_smul g₁ g₂ w := by
    cases w
    exact congrArg₂ (BarCell.mk _ _ _) (mul_smul g₁ g₂ _) (mul_smul g₁ g₂ _)

private scoped instance instAugCellAction (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MulAction (AugSL F N) (BarCell F N n) where
  smul h w := (augToGL F N h) • w
  one_smul w := by
    change (augToGL F N 1) • w = w
    rw [map_one]
    exact one_smul _ w
  mul_smul h₁ h₂ w := by
    change (augToGL F N (h₁ * h₂)) • w = (augToGL F N h₁) • ((augToGL F N h₂) • w)
    rw [map_mul]
    exact mul_smul _ _ w

private theorem quot_smul_eq (F₀ : Type) [Field F₀] (N : ℕ)
    [Normal : (congThreeKer F₀ N).Normal] (g : GL (Fin N) (𝓞 F₀))
    (x : GL (Fin N) (𝓞 F₀) ⧸ congThreeKer F₀ N) :
    g • x = QuotientGroup.mk' (congThreeKer F₀ N) g * x := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (congThreeKer F₀ N) x
  exact (map_mul (QuotientGroup.mk' (congThreeKer F₀ N)) g h).symm

private theorem free_gl_bar_cell (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (n : ℕ) :
    IsCancelSMul (GL (Fin N) (𝓞 F₀)) (BarCell F₀ N n) := by
  have _ : (congThreeKer F₀ N).Normal :=
    MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  refine ⟨fun g₁ g₂ ⟨p, r, h, u, σ⟩ hgx ↦ ?_⟩
  have hbar : (g₂⁻¹ * g₁) • u = u := by
    rw [mul_smul, inv_smul_eq_iff]
    exact eq_of_heq (BarCell.mk.inj hgx).2.2.1
  have hch : (g₂⁻¹ * g₁) • σ = σ := by
    rw [mul_smul, inv_smul_eq_iff]
    exact eq_of_heq (BarCell.mk.inj hgx).2.2.2
  have hq0 : (g₂⁻¹ * g₁) • u 0 = u 0 := congrFun hbar 0
  rw [quot_smul_eq F₀ N] at hq0
  have hmem : g₂⁻¹ * g₁ ∈ congThreeKer F₀ N :=
    (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (hq0.trans (one_mul _).symm))
  have hstab : (⟨g₂⁻¹ * g₁, hmem⟩ : congThreeKer F₀ N) ∈
      MulAction.stabilizer (congThreeKer F₀ N) (σ 0) :=
    congrArg (fun τ : StrictChain _ _ ↦ τ 0) hch
  have hone : (⟨g₂⁻¹ * g₁, hmem⟩ : congThreeKer F₀ N) = 1 :=
    Subgroup.mem_bot.mp
      (free_cong_face F₀ hN (σ 0) ▸ MulAction.mem_stabilizer_iff.mp hstab)
  exact (inv_mul_eq_one.mp (congrArg Subtype.val hone)).symm

private theorem free_aug_bar_cell (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN2 : 2 ≤ N) (n : ℕ) :
    IsCancelSMul (AugSL F₀ N) (BarCell F₀ N n) := by
  have hGL := free_gl_bar_cell F₀ (by omega : 1 ≤ N) n
  have hinj := (augToGL_injective_and_quotient_le F₀ hN2).1
  exact ⟨fun h₁ h₂ w heq ↦
    hinj (hGL.right_cancel' (augToGL F₀ N h₁) (augToGL F₀ N h₂) w heq)⟩

private def barHorizFun (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    BarCell F N (n + 1) → MonoidAlgebra ℤ (BarCell F N n) :=
  fun w ↦ match w with
    | .mk 0 _ _ _ _ => 0
    | .mk (p' + 1) r h u σ =>
        ∑ i : Fin (p' + 2), (-1 : ℤ) ^ (i : ℕ) •
          MonoidAlgebra.single ⟨p', r, Nat.succ.inj h, u ∘ i.succAbove, σ⟩ (1 : ℤ)

private def barVertFun (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    BarCell F N (n + 1) → MonoidAlgebra ℤ (BarCell F N n) :=
  fun w ↦ match w with
    | .mk _ 0 _ _ _ => 0
    | .mk p (r' + 1) h u σ =>
        (-1 : ℤ) ^ p • ∑ j : Fin (r' + 2), (-1 : ℤ) ^ (j : ℕ) •
          MonoidAlgebra.single
            ⟨p, r', Nat.succ_add r' p ▸ h |> Nat.succ.inj, u, voronoiFace j σ⟩ (1 : ℤ)

private theorem constr_single {α M : Type} [AddCommMonoid M] [Module ℤ M] [SMulCommClass ℤ ℤ M]
    (f : α → M) (w : α) (c : ℤ) :
    (MonoidAlgebra.basis α ℤ).constr ℤ f (MonoidAlgebra.single w c) = c • f w := by
  rw [show MonoidAlgebra.single w c = c • (MonoidAlgebra.basis α ℤ) w by simp,
    map_smul, Module.Basis.constr_basis]

private def barHorizLin (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MonoidAlgebra ℤ (BarCell F N (n + 1)) →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F N n) :=
  (MonoidAlgebra.basis (BarCell F N (n + 1)) ℤ).constr ℤ (barHorizFun F N n)

private theorem barHoriz_single (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (w : BarCell F N (n + 1)) (c : ℤ) :
    barHorizLin F N n (MonoidAlgebra.single w c) = c • barHorizFun F N n w :=
  constr_single (barHorizFun F N n) w c

private def barVertLin (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MonoidAlgebra ℤ (BarCell F N (n + 1)) →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F N n) :=
  (MonoidAlgebra.basis (BarCell F N (n + 1)) ℤ).constr ℤ (barVertFun F N n)

private theorem barVert_single (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (w : BarCell F N (n + 1)) (c : ℤ) :
    barVertLin F N n (MonoidAlgebra.single w c) = c • barVertFun F N n w :=
  constr_single (barVertFun F N n) w c

private def augBarDiffMap (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    Rep.ofMulAction ℤ (AugSL F N) (BarCell F N (n + 1)) ⟶
      Rep.ofMulAction ℤ (AugSL F N) (BarCell F N n) :=
  Rep.ofHom
    { toLinearMap := barHorizLin F N n + barVertLin F N n
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single, barHoriz_single, barVert_single, one_smul,
          map_add]
        congr 1
        · rcases w with ⟨_ | p', r, h, u, σ⟩
          · exact (map_zero _).symm
          · change barHorizFun F N n ⟨p' + 1, r, h, (augToGL F N g) • u, (augToGL F N g) • σ⟩ = _
            simp only [barHorizFun, map_sum, map_zsmul, Representation.ofMulAction_single]
            rfl
        · rcases w with ⟨p, _ | r', h, u, σ⟩
          · exact (map_zero _).symm
          · change barVertFun F N n ⟨p, r' + 1, h, (augToGL F N g) • u, (augToGL F N g) • σ⟩ = _
            simp only [barVertFun, map_zsmul, map_sum, Representation.ofMulAction_single]
            rfl }

private def augBarFaceRep (F : Type) [Field F] [NumberField F] (N : ℕ) :
    ChainComplex (Rep ℤ (AugSL F N)) ℕ :=
  ChainComplex.of (fun n ↦ Rep.ofMulAction ℤ (AugSL F N) (BarCell F N n))
    (augBarDiffMap F N) fun n ↦ by
      have hhh : (barHorizLin F N n).comp (barHorizLin F N (n + 1)) = 0 :=
        MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, MonoidAlgebra.lsingle_apply,
            barHoriz_single, one_smul]
          rcases w with ⟨_ | _ | p'', r, h, u, σ⟩
          · exact map_zero _
          · simp [barHorizFun, barHoriz_single]
          · have h2 : r + p'' = n := by omega
            simp only [barHorizFun, map_sum, map_zsmul, barHoriz_single, Finset.smul_sum,
              smul_smul, one_mul, ← pow_add]
            exact alt_double_sum
              (fun i j ↦ MonoidAlgebra.single
                (⟨p'', r, h2, (u ∘ i.succAbove) ∘ j.succAbove, σ⟩ : BarCell F N n) (1 : ℤ))
              fun q ↦ congrArg (MonoidAlgebra.single · (1 : ℤ))
                (congrArg₂ (BarCell.mk p'' r h2) (funext fun k ↦ congrArg u
                  (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)) rfl)
      have hvv : (barVertLin F N n).comp (barVertLin F N (n + 1)) = 0 :=
        MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, MonoidAlgebra.lsingle_apply,
            barVert_single, one_smul]
          rcases w with ⟨p, _ | _ | r'', h, u, σ⟩
          · exact map_zero _
          · simp [barVertFun, barVert_single]
          · have h2 : r'' + p = n := by omega
            simp only [barVertFun, map_zsmul, map_sum, barVert_single, one_smul]
            have hpull : (-1 : ℤ) ^ p • ∑ i : Fin (r'' + 3), (-1 : ℤ) ^ (i : ℕ) •
                ((-1 : ℤ) ^ p • ∑ j : Fin (r'' + 2), (-1 : ℤ) ^ (j : ℕ) • MonoidAlgebra.single
                  (⟨p, r'', h2, u, voronoiFace j (voronoiFace i σ)⟩ : BarCell F N n) (1 : ℤ)) =
                ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) • ∑ i : Fin (r'' + 3), ∑ j : Fin (r'' + 2),
                  (-1 : ℤ) ^ (i.val + j.val) • MonoidAlgebra.single
                    ⟨p, r'', h2, u, voronoiFace j (voronoiFace i σ)⟩ (1 : ℤ) := by
              simp only [Finset.smul_sum, smul_smul]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                congr 1
                rw [← pow_add]
                ring
            rw [hpull]
            exact (congrArg (((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) • ·) (alt_double_sum _ fun q ↦
              congrArg (MonoidAlgebra.single · (1 : ℤ)) (congrArg₂ (BarCell.mk p r'' h2) rfl
                (StrictChain.ext (funext fun k ↦ congrArg σ
                  (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)))))).trans (smul_zero _)
      have hhv : (barVertLin F N n).comp (barHorizLin F N (n + 1)) +
          (barHorizLin F N n).comp (barVertLin F N (n + 1)) = 0 :=
        MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
            MonoidAlgebra.lsingle_apply, barHoriz_single, barVert_single, one_smul]
          rcases w with ⟨_ | p', _ | r', h, u, σ⟩
          · simp [barHorizFun, barVertFun]
          · simp [barHorizFun, barVertFun, barHoriz_single]
          · simp [barHorizFun, barVertFun, barVert_single]
          · have h2 : r' + p' = n := by omega
            simp only [barHorizFun, barVertFun, map_sum, map_zsmul, barHoriz_single,
              barVert_single, one_smul]
            have hpull : (∑ i : Fin (p' + 2), (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ p' •
                ∑ j : Fin (r' + 2), (-1 : ℤ) ^ (j : ℕ) • MonoidAlgebra.single
                  (⟨p', r', h2, u ∘ i.succAbove, voronoiFace j σ⟩ : BarCell F N n) (1 : ℤ))) =
                (-1 : ℤ) ^ p' • ∑ j : Fin (r' + 2), (-1 : ℤ) ^ (j : ℕ) •
                  ∑ i : Fin (p' + 2), (-1 : ℤ) ^ (i : ℕ) • MonoidAlgebra.single
                    ⟨p', r', h2, u ∘ i.succAbove, voronoiFace j σ⟩ (1 : ℤ) := by
              simp only [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                congr 1
                ring
            rw [hpull, pow_succ (-1 : ℤ) p', mul_neg_one, neg_smul, add_neg_cancel]
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, augBarDiffMap,
        Rep.hom_ofHom, Rep.zero_hom, LinearMap.add_comp, LinearMap.comp_add, hhh, hvv, zero_add,
        add_zero]
      exact hhv

private theorem augBarRep_d (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (x : MonoidAlgebra ℤ (BarCell F N (n + 1))) :
    ((augBarFaceRep F N).d (n + 1) n).hom x = barHorizLin F N n x + barVertLin F N n x := by
  have hd : (augBarFaceRep F N).d (n + 1) n = augBarDiffMap F N n := by
    dsimp only [augBarFaceRep, ChainComplex.of]
    exact ChainComplex.of_d _ _ n
  exact congrArg (fun f ↦ f.hom x) hd

private def augBarFaceRes (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN2 : 2 ≤ N) :
    ProjectiveResolution (Rep.trivial ℤ (AugSL F₀ N) ℤ) :=
  let H := AugSL F₀ N
  let Γ := congThreeKer F₀ N
  let Q := GL (Fin N) (𝓞 F₀) ⧸ Γ
  let A₀ : Rep ℤ H := Rep.trivial ℤ H ℤ
  let CRep := augBarFaceRep F₀ N
  let πBarLin : MonoidAlgebra ℤ (BarCell F₀ N 0) →ₗ[ℤ] ℤ :=
    (MonoidAlgebra.basis (BarCell F₀ N 0) ℤ).constr ℤ fun _ ↦ (1 : ℤ)
  let πBarHom : CRep.X 0 ⟶ A₀ := Rep.ofHom
    { toLinearMap := πBarLin
      isIntertwining' := fun _ ↦ MonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single, πBarLin, constr_single]
        rfl }
  let πRep : CRep ⟶ (ChainComplex.single₀ (Rep ℤ H)).obj A₀ :=
    (ChainComplex.toSingle₀Equiv CRep A₀).symm ⟨πBarHom,
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z ↦ by
        have hlin : πBarLin.comp (barHorizLin F₀ N 0 + barVertLin F₀ N 0) = 0 :=
          MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
            simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply,
              MonoidAlgebra.lsingle_apply, barHoriz_single, barVert_single, one_smul]
            have hcases : (p = 0 ∧ r = 1) ∨ (p = 1 ∧ r = 0) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [barHorizFun, barVertFun, pow_zero, one_smul, zero_add]
              rw [Fin.sum_univ_two]
              simp [πBarLin, constr_single]
            · simp only [barHorizFun, barVertFun, add_zero]
              rw [Fin.sum_univ_two]
              simp [πBarLin, constr_single]
        exact (congrArg πBarLin (augBarRep_d F₀ N 0 z)).trans (LinearMap.congr_fun hlin z)))⟩
  { complex := CRep
    projective := fun n ↦
      let _ : IsCancelSMul H (BarCell F₀ N n) := free_aug_bar_cell F₀ hN2 n
      TauCeti.projective_ofMulAction ℤ (BarCell F₀ N n)
    π := πRep
    quasiIso := by
      classical
      have _ : Γ.Normal := MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
      let FG := forget₂ (Rep ℤ H) (ModuleCat.{0} ℤ)
      rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology πRep FG]
      let CMod := (FG.mapHomologicalComplex (ComplexShape.down ℕ)).obj CRep
      have hcmod_d : ∀ (n : ℕ) (x : MonoidAlgebra ℤ (BarCell F₀ N (n + 1))),
          (CMod.d (n + 1) n).hom x = barHorizLin F₀ N n x + barVertLin F₀ N n x :=
        fun n x ↦ augBarRep_d F₀ N n x
      let πPosFun (n : ℕ) : BarCell F₀ N n → PosetChain (VoronoiFace F₀ N) n :=
        fun w ↦ match w with
          | .mk 0 _ rfl _ σ => Finsupp.single σ (1 : ℤ)
          | .mk (_ + 1) _ _ _ _ => 0
      let πPosLin (n : ℕ) :
          MonoidAlgebra ℤ (BarCell F₀ N n) →ₗ[ℤ] PosetChain (VoronoiFace F₀ N) n :=
        (MonoidAlgebra.basis (BarCell F₀ N n) ℤ).constr ℤ (πPosFun n)
      let πPos : CMod ⟶ posetCpx F₀ N :=
        { f := fun n ↦ (ModuleCat.ofHom (πPosLin n) : CMod.X n ⟶ (posetCpx F₀ N).X n)
          comm' := fun i j hij ↦ by
            obtain rfl : j + 1 = i := hij
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : (voronoiBoundary j).comp (πPosLin (j + 1)) =
                (πPosLin j).comp (barHorizLin F₀ N j + barVertLin F₀ N j) :=
              MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
                simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply,
                  barHoriz_single, barVert_single, one_smul, map_add]
                rcases w with ⟨_ | _ | p'', r, h, u, σ⟩
                · obtain rfl : r = j + 1 := h
                  simp only [barHorizFun, barVertFun, pow_zero, one_smul, map_zero, zero_add,
                    map_sum, map_zsmul, πPosLin, constr_single, πPosFun, voronoiBoundary_single]
                · rcases r with _ | r'
                  · obtain rfl : 0 = j := Nat.succ.inj h
                    obtain rfl : h = rfl := Subsingleton.elim _ _
                    simp only [πPosLin, constr_single, πPosFun, map_zero, barHorizFun, barVertFun,
                      map_sum, map_zsmul, one_smul, add_zero]
                    rw [Fin.sum_univ_two]
                    simp
                  · obtain rfl : r' + 1 = j := Nat.succ.inj h
                    obtain rfl : h = rfl := Subsingleton.elim _ _
                    simp only [πPosLin, constr_single, πPosFun, map_zero, barHorizFun, barVertFun,
                      map_sum, map_zsmul, one_smul, smul_zero, Finset.sum_const_zero, add_zero]
                    rw [Fin.sum_univ_two]
                    simp
                · rcases r with _ | r'
                  · simp [barHorizFun, barVertFun, πPosLin, constr_single, πPosFun]
                  · simp [barHorizFun, barVertFun, πPosLin, constr_single, πPosFun]
            exact (posetCpx_d F₀ N j (πPosLin (j + 1) z)).trans
              ((LinearMap.congr_fun hlin z).trans (congrArg (πPosLin j) (hcmod_d j z).symm)) }
      let ιPosLin (n : ℕ) :
          PosetChain (VoronoiFace F₀ N) n →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F₀ N n) :=
        Finsupp.linearCombination ℤ fun σ ↦
          MonoidAlgebra.single (⟨0, n, rfl, fun _ ↦ 1, σ⟩ : BarCell F₀ N n) (1 : ℤ)
      let ιPos : posetCpx F₀ N ⟶ CMod :=
        { f := fun n ↦ (ModuleCat.ofHom (ιPosLin n) : (posetCpx F₀ N).X n ⟶ CMod.X n)
          comm' := fun i j hij ↦ by
            obtain rfl : j + 1 = i := hij
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : (barHorizLin F₀ N j + barVertLin F₀ N j).comp (ιPosLin (j + 1)) =
                (ιPosLin j).comp (voronoiBoundary j) :=
              Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
                simp only [ιPosLin, LinearMap.comp_apply, LinearMap.add_apply,
                  Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
                  barHoriz_single, barVert_single, barHorizFun, barVertFun, pow_zero,
                  zero_add, voronoiBoundary_single, map_sum, map_zsmul]
            exact (hcmod_d j (ιPosLin (j + 1) z)).trans
              ((LinearMap.congr_fun hlin z).trans
                (congrArg (ιPosLin j) (posetCpx_d F₀ N j z).symm)) }
      have hsec : ιPos ≫ πPos = 𝟙 (posetCpx F₀ N) := by
        ext n : 1
        refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
        have hlin : (πPosLin n).comp (ιPosLin n) = LinearMap.id :=
          Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
            simp [ιPosLin, πPosLin, constr_single, LinearMap.comp_apply, πPosFun]
        exact LinearMap.congr_fun hlin z
      let coneFun (n : ℕ) : BarCell F₀ N n → MonoidAlgebra ℤ (BarCell F₀ N (n + 1)) :=
        fun ⟨p, r, h, u, σ⟩ ↦
          MonoidAlgebra.single ⟨p + 1, r, congrArg Nat.succ h, Fin.cons 1 u, σ⟩ (1 : ℤ)
      let sStepLin (n : ℕ) :
          MonoidAlgebra ℤ (BarCell F₀ N n) →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F₀ N (n + 1)) :=
        (MonoidAlgebra.basis (BarCell F₀ N n) ℤ).constr ℤ (coneFun n)
      let homMat : ∀ i j : ℕ, CMod.X i ⟶ CMod.X j := fun i j ↦
        if h : i + 1 = j then
          (ModuleCat.ofHom (sStepLin i) : CMod.X i ⟶ CMod.X (i + 1)) ≫ eqToHom (h ▸ rfl)
        else 0
      have hhom_adj : ∀ n : ℕ, homMat n (n + 1) =
          (ModuleCat.ofHom (sStepLin n) : CMod.X n ⟶ CMod.X (n + 1)) := fun _ ↦ by simp [homMat]
      have hcons1 : ∀ (u : Fin 1 → Q),
          Fin.cons (1 : Q) u ∘ (1 : Fin 2).succAbove = fun _ ↦ (1 : Q) := fun _ ↦
        funext fun k ↦ by
          fin_cases k
          rfl
      have hnull_eq : 𝟙 CMod - (πPos ≫ ιPos) = Homotopy.nullHomotopicMap homMat := by
        ext n : 1
        cases n with
        | zero =>
            rw [ChainComplex.nullHomotopicMap_f_zero, hhom_adj 0]
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : LinearMap.id - (ιPosLin 0).comp (πPosLin 0) =
                (barHorizLin F₀ N 0 + barVertLin F₀ N 0).comp (sStepLin 0) :=
              MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
                obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
                obtain rfl : h = rfl := Subsingleton.elim _ _
                simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
                  LinearMap.add_apply, MonoidAlgebra.lsingle_apply, πPosLin, ιPosLin, sStepLin,
                  constr_single, one_smul, coneFun, πPosFun, Finsupp.linearCombination_single,
                  barHoriz_single, barVert_single, barHorizFun, barVertFun, add_zero]
                rw [Fin.sum_univ_two]
                simp [Fin.cons_comp_succ, hcons1, sub_eq_add_neg]
            exact (LinearMap.congr_fun hlin z).trans (hcmod_d 0 (sStepLin 0 z)).symm
        | succ n =>
            rw [ChainComplex.nullHomotopicMap_f_succ, hhom_adj n, hhom_adj (n + 1)]
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : LinearMap.id - (ιPosLin (n + 1)).comp (πPosLin (n + 1)) =
                (sStepLin n).comp (barHorizLin F₀ N n + barVertLin F₀ N n) +
                  (barHorizLin F₀ N (n + 1) + barVertLin F₀ N (n + 1)).comp (sStepLin (n + 1)) :=
              MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
                simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
                  LinearMap.add_apply, MonoidAlgebra.lsingle_apply, map_add, πPosLin, sStepLin,
                  constr_single, coneFun, barHoriz_single, barVert_single, one_smul]
                have hvert_cancel :
                    (sStepLin n) (barVertFun F₀ N n ⟨p, r, h, u, σ⟩) +
                      barVertFun F₀ N (n + 1)
                        ⟨p + 1, r, congrArg Nat.succ h, Fin.cons 1 u, σ⟩ = 0 := by
                  rcases r with _ | r'
                  · simp [barVertFun]
                  · simp only [barVertFun, sStepLin, map_zsmul, map_sum, constr_single, one_smul,
                      coneFun]
                    rw [pow_succ (-1 : ℤ) p, mul_neg_one, neg_smul, add_neg_cancel]
                have hhoriz_id :
                    (sStepLin n) (barHorizFun F₀ N n ⟨p, r, h, u, σ⟩) +
                      barHorizFun F₀ N (n + 1)
                        ⟨p + 1, r, congrArg Nat.succ h, Fin.cons 1 u, σ⟩ =
                    MonoidAlgebra.single ⟨p, r, h, u, σ⟩ (1 : ℤ) -
                      (ιPosLin (n + 1)) (πPosFun (n + 1) ⟨p, r, h, u, σ⟩) := by
                  rcases p with _ | p'
                  · obtain rfl : r = n + 1 := h
                    simp only [barHorizFun, map_zero, zero_add, ιPosLin, πPosFun,
                      Finsupp.linearCombination_single, one_smul]
                    rw [Fin.sum_univ_two]
                    simp [Fin.cons_comp_succ, hcons1, sub_eq_add_neg]
                  · simp only [barHorizFun, πPosFun, sStepLin, map_zero, sub_zero, map_sum,
                      map_zsmul, constr_single, one_smul, coneFun]
                    rw [Fin.sum_univ_succ (n := p' + 2)]
                    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
                      Fin.cons_comp_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
                      Finset.sum_neg_distrib]
                    have hbar_ext : ∀ (h₁ h₂ : r + (p' + 1) = n + 1) {u₁ u₂ : Fin (p' + 2) → Q},
                        u₁ = u₂ → (⟨p' + 1, r, h₁, u₁, σ⟩ : BarCell F₀ N (n + 1)) =
                          ⟨p' + 1, r, h₂, u₂, σ⟩ := by
                      rintro _ _ _ _ rfl
                      rfl
                    have hhead : (⟨p' + 1, r, Nat.succ.inj (congrArg Nat.succ h), u, σ⟩ :
                        BarCell F₀ N (n + 1)) = ⟨p' + 1, r, h, u, σ⟩ := hbar_ext _ _ rfl
                    have htail : (∑ x : Fin (p' + 2), (-1 : ℤ) ^ (x : ℕ) • MonoidAlgebra.single
                        (⟨p' + 1, r, congrArg Nat.succ (Nat.succ.inj h),
                          Fin.cons 1 (u ∘ x.succAbove), σ⟩ : BarCell F₀ N (n + 1)) (1 : ℤ)) =
                        ∑ x : Fin (p' + 2), (-1 : ℤ) ^ (x : ℕ) • MonoidAlgebra.single
                          ⟨p' + 1, r, Nat.succ.inj (congrArg Nat.succ h),
                            Fin.cons 1 u ∘ x.succ.succAbove, σ⟩ (1 : ℤ) :=
                      Finset.sum_congr rfl fun x _ ↦ congrArg ((-1 : ℤ) ^ (x : ℕ) • ·)
                        (congrArg (MonoidAlgebra.single · (1 : ℤ))
                          (hbar_ext _ _ (funext fun k ↦ Fin.cases rfl
                            (fun _ ↦ by simp [Fin.succ_succAbove_succ]) k)))
                    rw [hhead, htail]
                    abel
                have hrearr : ∀ (a b c d : MonoidAlgebra ℤ (BarCell F₀ N (n + 1))),
                    (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
                rw [hrearr, hhoriz_id, hvert_cancel, add_zero]
            let z0 : MonoidAlgebra ℤ (BarCell F₀ N (n + 1)) := z
            have hz1 := LinearMap.congr_fun hlin z0
            change z0 - ιPosLin (n + 1) (πPosLin (n + 1) z0) =
              sStepLin n (barHorizLin F₀ N n z0 + barVertLin F₀ N n z0) +
                (barHorizLin F₀ N (n + 1) (sStepLin (n + 1) z0) +
                  barVertLin F₀ N (n + 1) (sStepLin (n + 1) z0)) at hz1
            exact hz1.trans (congrArg₂ (· + ·) (congrArg (sStepLin n) (hcmod_d n z0).symm)
              (hcmod_d (n + 1) (sStepLin (n + 1) z0)).symm)
      let heqv : HomotopyEquiv CMod (posetCpx F₀ N) :=
        { hom := πPos
          inv := ιPos
          homotopyHomInvId := (Homotopy.equivSubZero.symm ((Homotopy.ofEq hnull_eq).trans
            (Homotopy.nullHomotopy homMat fun i j hij ↦ by
              simp only [ComplexShape.down_Rel] at hij
              simp [homMat, hij]))).symm
          homotopyInvHomId := Homotopy.ofEq hsec }
      have _ : QuasiIso πPos := by
        rw [quasiIso_iff]
        intro m
        rw [quasiIsoAt_iff_isIso_homologyMap]
        exact ⟨(heqv.toHomologyIso m).inv, (heqv.toHomologyIso m).hom_inv_id,
          (heqv.toHomologyIso m).inv_hom_id⟩
      let isoTgt : (FG.mapHomologicalComplex (ComplexShape.down ℕ)).obj
          ((ChainComplex.single₀ (Rep ℤ H)).obj A₀) ≅
            (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) :=
        (HomologicalComplex.singleMapHomologicalComplex FG (ComplexShape.down ℕ) 0).app A₀
      have _ : QuasiIso (posetAug F₀ N) := poset_quasi_iso F₀ (by omega : 1 ≤ N)
      have hcomm_π : (FG.mapHomologicalComplex (ComplexShape.down ℕ)).map πRep ≫ isoTgt.hom =
          πPos ≫ posetAug F₀ N := by
        refine HomologicalComplex.to_single_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
        have hπ0 : πRep.f 0 = πBarHom := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
        have hp0 : (posetAug F₀ N).f 0 = ModuleCat.ofHom augment :=
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
        have ht0 : isoTgt.hom.f 0 = 𝟙 (FG.obj A₀) :=
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self FG (ComplexShape.down ℕ) 0 A₀
        have hlhs : (((FG.mapHomologicalComplex (ComplexShape.down ℕ)).map πRep ≫
            isoTgt.hom).f 0).hom z = πBarLin z :=
          (congrArg (fun g ↦ g.hom ((FG.map (πRep.f 0)).hom z)) ht0).trans
            (congrArg (fun g ↦ (FG.map g).hom z) hπ0)
        have hrhs : ((πPos ≫ posetAug F₀ N).f 0).hom z = augment (πPosLin 0 z) :=
          congrArg (fun g ↦ g.hom (πPosLin 0 z)) hp0
        have hlin : πBarLin = augment.comp (πPosLin 0) :=
          MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
            obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
            obtain rfl : h = rfl := Subsingleton.elim _ _
            simp [πBarLin, πPosLin, constr_single, LinearMap.comp_apply, πPosFun]
        exact hlhs.trans ((LinearMap.congr_fun hlin z).trans hrhs.symm)
      rw [← quasiIso_iff_comp_right _ isoTgt.hom, hcomm_π]
      infer_instance }

private theorem gl_bar_orbit_bound (F₀ : Type) [Field F₀] [NumberField F₀] {N n : ℕ}
    (hN : 1 ≤ N) (hn : n ≤ N + 1) :
    Finite (MulAction.orbitRel.Quotient (GL (Fin N) (𝓞 F₀)) (BarCell F₀ N n)) ∧
      (Nat.card (MulAction.orbitRel.Quotient (GL (Fin N) (𝓞 F₀)) (BarCell F₀ N n)) : ℝ) ≤
        expBound F₀ 76 6 N := by
  classical
  let G := GL (Fin N) (𝓞 F₀)
  let Γ := congThreeKer F₀ N
  have _ : Γ.Normal := MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  let Q := G ⧸ Γ
  obtain ⟨_, hcard_gl3⟩ := natCard_gl_quotient_natScaleIdeal_le F₀ N (by norm_num : 1 ≤ 3)
  let kerLift : Q →* GL (Fin N) (𝓞 F₀ ⧸ natScaleIdeal F₀ 3) :=
    QuotientGroup.kerLift (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  have _ : Finite Q := Finite.of_injective kerLift (QuotientGroup.kerLift_injective _)
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQ_card : Fintype.card Q ≤ 3 ^ (Module.finrank ℚ F₀ * N ^ 2) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective kerLift
      (QuotientGroup.kerLift_injective _)).trans hcard_gl3
  let d := Module.finrank ℚ F₀
  let m := d * N
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : 1 ≤ m := Nat.mul_pos hd hN
  let OrbTot : Type := MulAction.orbitRel.Quotient G (BarCell F₀ N n)
  let BarIdx : Type := {x : ℕ × ℕ // x.2 + x.1 = n}
  let eqvIdx : Fin (n + 1) ≃ BarIdx :=
    { toFun := fun a ↦ ⟨(a.val, n - a.val), by omega⟩
      invFun := fun ⟨⟨p, _⟩, hi⟩ ↦ ⟨p, by
        dsimp only at hi
        omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun ⟨⟨_, _⟩, hi⟩ ↦ Subtype.ext (Prod.ext rfl (by
        dsimp only at hi ⊢
        omega)) }
  let _ : Fintype BarIdx := Fintype.ofEquiv (Fin (n + 1)) eqvIdx
  have hr_le : ∀ i : BarIdx, i.1.2 ≤ 2 * (d * N ^ 2) := fun ⟨⟨p, r⟩, hi⟩ ↦ by
    dsimp only at hi ⊢
    have h1 : N ≤ d * N ^ 2 := by
      simpa [sq, mul_assoc] using Nat.mul_le_mul hd (Nat.le_mul_of_pos_right N hN)
    omega
  have _ : ∀ i : BarIdx, Finite (MulAction.orbitRel.Quotient Γ
      (StrictChain (VoronoiFace F₀ N) i.1.2)) :=
    fun i ↦ (face_orbit_bound F₀ hN (hr_le i)).1
  let _ (i : BarIdx) : Fintype (MulAction.orbitRel.Quotient Γ
      (StrictChain (VoronoiFace F₀ N) i.1.2)) := Fintype.ofFinite _
  let CovN := Σ i : BarIdx, (Fin (i.1.1 + 1) → Q) ×
    MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) i.1.2)
  let toOrb : CovN → OrbTot := fun ⟨i, tup, o⟩ ↦ Quotient.mk'' ⟨i.1.1, i.1.2, i.2, tup, o.out⟩
  have hsurj : Function.Surjective toOrb := fun z ↦
    Quotient.inductionOn' z fun ⟨p, r, h, tup, σ⟩ ↦ by
      obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk'' σ :
        MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) r)))
      refine ⟨⟨⟨(p, r), h⟩, tup, Quotient.mk'' σ⟩, Quotient.sound ⟨γ.1, ?_⟩⟩
      refine congrArg₂ (BarCell.mk p r h) (funext fun k ↦ ?_) hγ
      change γ.1 • tup k = tup k
      rw [quot_smul_eq F₀ N, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr γ.2,
        one_mul]
  let _ : Finite OrbTot := Finite.of_surjective toOrb hsurj
  let _ : Fintype OrbTot := Fintype.ofFinite _
  have hb_le_cov : Nat.card OrbTot ≤ Fintype.card CovN := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective toOrb hsurj
  let D := (NumberField.discr F₀).natAbs
  let L := Real.log (2 * (D : ℝ))
  have hD : 1 ≤ D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F₀)
  have hL_nn : 0 ≤ L := le_trans (by norm_num) (half_le_log_two_discr F₀)
  have hterm_le : ∀ i : BarIdx,
      (Fintype.card ((Fin (i.1.1 + 1) → Q) × MulAction.orbitRel.Quotient Γ
        (StrictChain (VoronoiFace F₀ N) i.1.2)) : ℝ) ≤ expBound F₀ 70 6 N := fun i ↦ by
    let OrbI := MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) i.1.2)
    rw [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := OrbI), Nat.cast_mul, Nat.cast_pow]
    have hp_le : i.1.1 + 1 ≤ 3 * N := by
      rcases i with ⟨⟨p, r⟩, hi⟩
      dsimp only at hi ⊢
      omega
    have hQ_env : (Fintype.card Q : ℝ) ≤ expBound F₀ 6 3 N :=
      (show (Fintype.card Q : ℝ) ≤ ((3 ^ (d * N ^ 2) : ℕ) : ℝ) by exact_mod_cast hQ_card).trans
        (three_pow_le_exp_discr F₀ hN)
    have hpow_Q : (Fintype.card Q : ℝ) ^ (i.1.1 + 1) ≤ expBound F₀ 18 6 N := by
      calc (Fintype.card Q : ℝ) ^ (i.1.1 + 1)
          ≤ (expBound F₀ 6 3 N) ^ (i.1.1 + 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_env _
        _ ≤ (expBound F₀ 6 3 N) ^ (3 * N) :=
              pow_le_pow_right₀ (one_le_expBound F₀ (by norm_num) 3 N) hp_le
        _ = Real.exp ((3 * N : ℕ) * (6 * (m : ℝ) ^ 3 * L)) := by
              rw [expBound_def, ← Real.exp_nat_mul]
        _ ≤ expBound F₀ 18 6 N := by
              rw [expBound_def]
              apply Real.exp_le_exp.mpr
              have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N hd
              have hm46 : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 6 :=
                pow_le_pow_right₀ (by exact_mod_cast hm) (by omega)
              have hmul4 : (3 * N : ℕ) * (6 * (m : ℝ) ^ 3) ≤ 18 * (m : ℝ) ^ 6 := by
                push_cast
                nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
              simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hmul4 hL_nn
    have hface_env : (Nat.card OrbI : ℝ) ≤ expBound F₀ 52 6 N := by
      have hcard_f : (Nat.card OrbI : ℝ) ≤ (2 * (D : ℝ)) ^ (52 * m ^ 6) := by
        exact_mod_cast (face_orbit_bound F₀ hN (hr_le i)).2
      have h2D_pos : (0 : ℝ) < 2 * (D : ℝ) := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        linarith
      refine hcard_f.trans_eq ?_
      rw [← Real.exp_log h2D_pos, ← Real.exp_nat_mul, expBound_def]
      dsimp only [m, d, D]
      push_cast
      ring_nf
    calc (Fintype.card Q : ℝ) ^ (i.1.1 + 1) * (Nat.card OrbI : ℝ)
        ≤ expBound F₀ 18 6 N * expBound F₀ 52 6 N :=
          mul_le_mul hpow_Q hface_env (Nat.cast_nonneg _) (expBound_pos F₀ 18 6 N).le
      _ = expBound F₀ 70 6 N := by
          rw [expBound_def, expBound_def, ← Real.exp_add, expBound_def]
          ring_nf
  have hcov_cast : (Fintype.card CovN : ℝ) ≤ (n + 1 : ℝ) * expBound F₀ 70 6 N := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc ∑ i : BarIdx, (Fintype.card _ : ℝ)
        ≤ ∑ _ : BarIdx, expBound F₀ 70 6 N := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (n + 1 : ℝ) * expBound F₀ 70 6 N := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr eqvIdx.symm,
            Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hn1_env : (n + 1 : ℝ) ≤ expBound F₀ 6 6 N := by
    have hn3 : n + 1 ≤ 3 * m := by
      dsimp only [m]
      nlinarith
    have hlin6 : (3 : ℝ) * ((d * N : ℕ) : ℝ) ≤ expBound F₀ 6 6 N := by
      rw [expBound_def]
      refine ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
        (Real.exp_le_exp.mpr ?_)
      have hm16 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hm : (1 : ℝ) ≤ m) (by omega : 1 ≤ 6)
      calc (3 : ℝ) * ((d * N : ℕ) : ℝ)
          ≤ 3 * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hm16 (by norm_num)
        _ = 6 * ((d * N : ℕ) : ℝ) ^ 6 * (1 / 2) := by
            dsimp only [m]
            ring
        _ ≤ 6 * ((d * N : ℕ) : ℝ) ^ 6 * L :=
            mul_le_mul_of_nonneg_left (half_le_log_two_discr F₀) (by positivity)
    exact (show (n + 1 : ℝ) ≤ (3 : ℝ) * ((d * N : ℕ) : ℝ) by exact_mod_cast hn3).trans hlin6
  refine ⟨Finite.of_surjective toOrb hsurj, ?_⟩
  calc (Nat.card OrbTot : ℝ) ≤ (Fintype.card CovN : ℝ) := by exact_mod_cast hb_le_cov
    _ ≤ (n + 1 : ℝ) * expBound F₀ 70 6 N := hcov_cast
    _ ≤ expBound F₀ 6 6 N * expBound F₀ 70 6 N :=
        mul_le_mul_of_nonneg_right hn1_env (expBound_pos F₀ 70 6 N).le
    _ = expBound F₀ 76 6 N := by
        rw [expBound_def, expBound_def, ← Real.exp_add, expBound_def]
        ring_nf

private theorem aug_bar_orbit_bound (F₀ : Type) [Field F₀] [NumberField F₀] {N n : ℕ}
    (hN2 : 2 ≤ N) (hn : n ≤ N + 1) :
    Finite (MulAction.orbitRel.Quotient (AugSL F₀ N) (BarCell F₀ N n)) ∧
      (Nat.card (MulAction.orbitRel.Quotient (AugSL F₀ N) (BarCell F₀ N n)) : ℝ) ≤
        expBound F₀ 88 6 N := by
  classical
  obtain ⟨_, hNormK, hFinKQuot, hCardKLe⟩ :=
    augToGL_injective_and_quotient_le F₀ hN2
  obtain ⟨hFinOrbG, hCardOrbG⟩ :=
    gl_bar_orbit_bound F₀ (by omega : 1 ≤ N) hn
  let G := GL (Fin N) (𝓞 F₀)
  let K := (augToGL F₀ N).range
  have _ : K.Normal := hNormK
  let _ : Finite (G ⧸ K) := hFinKQuot
  let _ : Finite (MulAction.orbitRel.Quotient G (BarCell F₀ N n)) := hFinOrbG
  let OrbG := MulAction.orbitRel.Quotient G (BarCell F₀ N n)
  let OrbAug := MulAction.orbitRel.Quotient (AugSL F₀ N) (BarCell F₀ N n)
  let cosetToOrb : (G ⧸ K) × OrbG → OrbAug := fun ⟨q, o⟩ ↦
    Quotient.liftOn' q (fun g ↦ (Quotient.mk'' (g • o.out) : OrbAug)) (fun g₁ g₂ hrel ↦ by
      have hk : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
      have hk_conj : g₂ * g₁⁻¹ ∈ K := by
        have hc := hNormK.conj_mem _ hk g₁
        have heq_g : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ = g₂ * g₁⁻¹ := by group
        rwa [heq_g] at hc
      obtain ⟨h, hh⟩ := hk_conj
      refine Quotient.sound ⟨h⁻¹, ?_⟩
      change (augToGL F₀ N h⁻¹) • (g₂ • o.out) = g₁ • o.out
      rw [map_inv, hh, ← mul_smul]
      have hsimp : (g₂ * g₁⁻¹)⁻¹ * g₂ = g₁ := by group
      rw [hsimp])
  have hSurj : Function.Surjective cosetToOrb := fun z ↦
    Quotient.inductionOn' z fun w ↦ by
      let o : OrbG := Quotient.mk'' w
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
      refine ⟨(QuotientGroup.mk' K g⁻¹, o), ?_⟩
      change (Quotient.mk'' (g⁻¹ • o.out) : OrbAug) = Quotient.mk'' w
      rw [inv_smul_eq_iff.mpr hg.symm]
  have hFinAug : Finite OrbAug := Finite.of_surjective cosetToOrb hSurj
  let _ : Finite OrbAug := hFinAug
  have hCardLe : Nat.card OrbAug ≤ Nat.card (G ⧸ K) * Nat.card OrbG := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_surjective cosetToOrb hSurj
  refine ⟨hFinAug, ?_⟩
  calc (Nat.card OrbAug : ℝ)
      ≤ (Nat.card (G ⧸ K) : ℝ) * (Nat.card OrbG : ℝ) := by exact_mod_cast hCardLe
    _ ≤ expBound F₀ 12 6 N * expBound F₀ 76 6 N :=
        mul_le_mul hCardKLe hCardOrbG (Nat.cast_nonneg _) (expBound_pos F₀ 12 6 N).le
    _ = expBound F₀ 88 6 N := by
        rw [expBound_def, expBound_def, ← Real.exp_add, expBound_def]
        ring_nf

private def lOneNorm {b : ℕ} (v : Fin b → ℤ) : ℕ :=
  ∑ i : Fin b, (v i).natAbs

private def matOf {a b : ℕ} (L : (Fin a → ℤ) →ₗ[ℤ] (Fin b → ℤ)) : Matrix (Fin b) (Fin a) ℤ :=
  Matrix.of fun i j ↦ L (Pi.single j 1) i

private theorem mat_mulVec {a b : ℕ} (L : (Fin a → ℤ) →ₗ[ℤ] (Fin b → ℤ)) :
    (matOf L).mulVecLin = L := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  have hv : v = ∑ j : Fin a, v j • Pi.single j (1 : ℤ) :=
    funext fun k ↦ by simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  change ∑ j : Fin a, L (Pi.single j 1) i * v j = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private def torsionEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    addTorsionSubgroup A ≃ addTorsionSubgroup B where
  toFun x := ⟨e x.1, let ⟨k, hk, hx⟩ := x.2
    ⟨k, hk, by rw [← map_nsmul, hx, map_zero]⟩⟩
  invFun y := ⟨e.symm y.1, let ⟨k, hk, hy⟩ := y.2
    ⟨k, hk, by rw [← map_nsmul, hy, map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private theorem aug_homology_torsion_cap
    (F₀ : Type) [Field F₀] [NumberField F₀] {N q : ℕ}
    (hN2 : 2 ≤ N) (hq_pos : 1 ≤ q) (hqN : q ≤ N) :
    Finite (addTorsionSubgroup (groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) q)) ∧
      Real.log
        (Nat.card
          (addTorsionSubgroup (groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) q)) : ℝ) ≤
        expBound F₀ 96 6 N := by
  classical
  let H := AugSL F₀ N
  let A₀ : Rep ℤ H := Rep.trivial ℤ H ℤ
  let _ (n : ℕ) : IsCancelSMul H (BarCell F₀ N n) := free_aug_bar_cell F₀ hN2 n
  let resAug : ProjectiveResolution A₀ := augBarFaceRes F₀ hN2
  let d := Module.finrank ℚ F₀
  let m := d * N
  have hN1 : 1 ≤ N := by omega
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : 1 ≤ m := Nat.mul_pos hd hN1
  let OrbAug (n : ℕ) : Type := MulAction.orbitRel.Quotient H (BarCell F₀ N n)
  have horb_le : ∀ {n : ℕ} (hn : n ≤ q + 1),
      Finite (OrbAug n) ∧ (Nat.card (OrbAug n) : ℝ) ≤ expBound F₀ 88 6 N :=
    fun hn ↦ aug_bar_orbit_bound F₀ hN2 (hn.trans (Nat.add_le_add_right hqN 1))
  let ftypeOrb {n : ℕ} (hn : n ≤ q + 1) : Fintype (OrbAug n) := @Fintype.ofFinite _ (horb_le hn).1
  let bRank {n : ℕ} (hn : n ≤ q + 1) : ℕ := @Fintype.card (OrbAug n) (ftypeOrb hn)
  let eqvOrb {n : ℕ} (hn : n ≤ q + 1) : OrbAug n ≃ Fin (bRank hn) :=
    @Fintype.equivFin (OrbAug n) (ftypeOrb hn)
  have hq_le : q ≤ q + 1 := Nat.le_succ q
  have hqm_le : q - 1 ≤ q + 1 := by omega
  have hb_bound : (bRank hq_le : ℝ) ≤ expBound F₀ 88 6 N := by
    let _ : Fintype (OrbAug q) := ftypeOrb hq_le
    simpa only [bRank, Nat.card_eq_fintype_card] using (horb_le hq_le).2
  let CTot := resAug.complex.coinvariantsTensorObj A₀
  let finEquivOrb {n : ℕ} (hn : n ≤ q + 1) : (OrbAug n →₀ ℤ) ≃ₗ[ℤ] (OrbAug n → ℤ) := by
    let _ : Finite (OrbAug n) := (horb_le hn).1
    exact Finsupp.linearEquivFunOnFinite ℤ ℤ (OrbAug n)
  let eCoinvN {n : ℕ} (hn : n ≤ q + 1) : (CTot.X n) ≃ₗ[ℤ] (Fin (bRank hn) → ℤ) :=
    (((Rep.coinvariantsTensor ℤ H).obj A₀).mapIso
      (TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n))).toLinearEquiv.trans
      ((Rep.coinvariantsTensorFreeLEquiv A₀ (OrbAug n)).trans
        ((finEquivOrb hn).trans (LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) (eqvOrb hn))))
  have heCoinv_mk : ∀ {n : ℕ} (hn : n ≤ q + 1) (w : BarCell F₀ N n),
      eCoinvN hn (Rep.coinvariantsTensorMk A₀ (Rep.ofMulAction ℤ H (BarCell F₀ N n)) (1 : ℤ)
        (MonoidAlgebra.single w (1 : ℤ))) =
        Pi.single (eqvOrb hn (Quotient.mk'' w)) (1 : ℤ) := fun {n} hn w ↦ by
    let _ : Finite (OrbAug n) := (horb_le hn).1
    let o : OrbAug n := Quotient.mk'' w
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
    have hw_eq : g⁻¹ • o.out = w := inv_smul_eq_iff.mpr hg.symm
    change LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) (eqvOrb hn)
      (finEquivOrb hn (Rep.coinvariantsTensorFreeLEquiv A₀ (OrbAug n)
        (Rep.coinvariantsTensorMk A₀ (Rep.free ℤ H (OrbAug n)) (1 : A₀)
          ((TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n)).hom.hom
            (MonoidAlgebra.single w (1 : ℤ)))))) =
      Pi.single (eqvOrb hn (Quotient.mk'' w)) (1 : ℤ)
    rw [show (TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n)).hom.hom
        (MonoidAlgebra.single w (1 : ℤ)) =
        Finsupp.single o (MonoidAlgebra.single g⁻¹ (1 : ℤ)) by
      rw [← hw_eq, TauCeti.ofMulActionIsoFree_hom_hom_single]]
    have hfree_val : (Rep.coinvariantsTensorFreeLEquiv A₀ (OrbAug n))
        (Rep.coinvariantsTensorMk A₀ (Rep.free ℤ H (OrbAug n)) (1 : A₀)
          (Finsupp.single o (MonoidAlgebra.single g⁻¹ (1 : ℤ)))) =
        Finsupp.single o (1 : ℤ) :=
      (Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single A₀ (1 : A₀) o g⁻¹ (1 : ℤ)).trans
        (by
          rw [one_smul]
          rfl)
    rw [hfree_val, show finEquivOrb hn (Finsupp.single o (1 : ℤ)) =
      Finsupp.linearEquivFunOnFinite ℤ ℤ (OrbAug n) (Finsupp.single o (1 : ℤ)) from rfl]
    ext k
    simp only [LinearEquiv.piCongrLeft'_apply, Finsupp.linearEquivFunOnFinite_single,
      Pi.single_apply, (eqvOrb hn).symm_apply_eq]
    rfl
  have heCoinv_symm : ∀ {n : ℕ} (hn : n ≤ q + 1) (idx : Fin (bRank hn)),
      (eCoinvN hn).symm (Pi.single idx (1 : ℤ)) =
        Rep.coinvariantsTensorMk A₀ (Rep.ofMulAction ℤ H (BarCell F₀ N n)) (1 : ℤ)
          (MonoidAlgebra.single ((eqvOrb hn).symm idx).out (1 : ℤ)) :=
    fun {n} hn idx ↦ (eCoinvN hn).injective <| by
      rw [LinearEquiv.apply_symm_apply, heCoinv_mk hn]
      have hout : (Quotient.mk'' ((eqvOrb hn).symm idx).out : OrbAug n) =
          (eqvOrb hn).symm idx := Quotient.out_eq _
      rw [hout, (eqvOrb hn).apply_symm_apply]
  let dInLin : (Fin (bRank le_rfl) → ℤ) →ₗ[ℤ] (Fin (bRank hq_le) → ℤ) :=
    (eCoinvN hq_le).toLinearMap.comp
      ((CTot.d (q + 1) q).hom.comp (eCoinvN le_rfl).symm.toLinearMap)
  let dOutLin : (Fin (bRank hq_le) → ℤ) →ₗ[ℤ] (Fin (bRank hqm_le) → ℤ) :=
    (eCoinvN hqm_le).toLinearMap.comp
      ((CTot.d q (q - 1)).hom.comp (eCoinvN hq_le).symm.toLinearMap)
  have hcomp_lin : dOutLin.comp dInLin = 0 := LinearMap.ext fun v ↦ by
    simp only [dOutLin, dInLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
    have hdd := congrArg (fun f ↦ f.hom ((eCoinvN le_rfl).symm v))
      (CTot.d_comp_d (q + 1) q (q - 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hdd
    rw [hdd, map_zero]
  have hl1_add : ∀ {k : ℕ} (u v : Fin k → ℤ), lOneNorm (u + v) ≤ lOneNorm u + lOneNorm v :=
    fun u v ↦ by
      rw [lOneNorm, lOneNorm, lOneNorm, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (u i) (v i)
  have hl1_sign : ∀ {k : ℕ} (s : ℕ) (v : Fin k → ℤ),
      lOneNorm (((-1 : ℤ) ^ s) • v) = lOneNorm v := fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp [Int.natAbs_mul]
  have hl1_single : ∀ {k : ℕ} (idx : Fin k), lOneNorm (Pi.single idx (1 : ℤ)) = 1 := fun idx ↦ by
    dsimp only [lOneNorm]
    rw [Finset.sum_eq_single idx]
    · simp
    · exact fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne]
    · exact fun hm_in ↦ absurd (Finset.mem_univ idx) hm_in
  have hl1_sum : ∀ {k s : ℕ} (f : Fin s → (Fin k → ℤ)),
      (∀ t, lOneNorm (f t) ≤ 1) → lOneNorm (∑ t : Fin s, f t) ≤ s := by
    intro k s
    induction s with
    | zero => exact fun _ _ ↦ by simp [lOneNorm]
    | succ s ih =>
        intro f hf
        rw [Fin.sum_univ_castSucc]
        exact (hl1_add _ _).trans (Nat.add_le_add (ih _ fun t ↦ hf t.castSucc) (hf (Fin.last s)))
  have hcol_bound : ∀ j : Fin (bRank le_rfl),
      (∑ i : Fin (bRank hq_le), ((matOf dInLin) i j).natAbs) ≤ q + 3 := fun j ↦ by
    change lOneNorm (dInLin (Pi.single j (1 : ℤ))) ≤ q + 3
    let wj : BarCell F₀ N (q + 1) := ((eqvOrb le_rfl).symm j).out
    let mkQ : MonoidAlgebra ℤ (BarCell F₀ N q) →ₗ[ℤ] CTot.X q :=
      Rep.coinvariantsTensorMk A₀ (Rep.ofMulAction ℤ H (BarCell F₀ N q)) (1 : ℤ)
    let fQ : MonoidAlgebra ℤ (BarCell F₀ N q) →ₗ[ℤ] (Fin (bRank hq_le) → ℤ) :=
      (eCoinvN hq_le).toLinearMap.comp mkQ
    have hfQ : ∀ w : BarCell F₀ N q, lOneNorm (fQ (MonoidAlgebra.single w (1 : ℤ))) = 1 :=
      fun w ↦ (congrArg lOneNorm (heCoinv_mk hq_le w)).trans (hl1_single _)
    have hd_eq : dInLin (Pi.single j (1 : ℤ)) =
        fQ (barHorizLin F₀ N q (MonoidAlgebra.single wj (1 : ℤ))) +
        fQ (barVertLin F₀ N q (MonoidAlgebra.single wj (1 : ℤ))) :=
      (congrArg (fun x ↦ eCoinvN hq_le ((CTot.d (q + 1) q).hom x))
        (heCoinv_symm le_rfl j)).trans
        ((congrArg (eCoinvN hq_le)
          (congrArg mkQ (augBarRep_d F₀ N q (MonoidAlgebra.single wj (1 : ℤ))))).trans
          (map_add fQ _ _))
    rw [hd_eq]
    rcases wj with ⟨p, r, hpr, u, σ⟩
    have hrp : r + p = q + 1 := hpr
    have hh_le : lOneNorm (fQ (barHorizLin F₀ N q
        (MonoidAlgebra.single ⟨p, r, hpr, u, σ⟩ (1 : ℤ)))) ≤ p + 1 := by
      rw [barHoriz_single, one_smul]
      rcases p with _ | p'
      · simp [barHorizFun, lOneNorm]
      · simp only [barHorizFun, map_sum, map_zsmul]
        exact (hl1_sum _ fun t ↦ by rw [hl1_sign, hfQ]).trans (by omega)
    have hv_le : lOneNorm (fQ (barVertLin F₀ N q
        (MonoidAlgebra.single ⟨p, r, hpr, u, σ⟩ (1 : ℤ)))) ≤ r + 1 := by
      rw [barVert_single, one_smul]
      rcases r with _ | r'
      · simp [barVertFun, lOneNorm]
      · simp only [barVertFun, map_zsmul, map_sum, hl1_sign]
        exact (hl1_sum _ fun t ↦ by rw [hl1_sign, hfQ]).trans (by omega)
    exact (hl1_add _ _).trans ((Nat.add_le_add hh_le hv_le).trans (by omega))
  let Sstep : IntChainStep (bRank le_rfl) (bRank hq_le) (bRank hqm_le) :=
    { inMat := matOf dInLin
      outMat := matOf dOutLin
      compZero := Matrix.ext fun i j ↦ by
        have h0 : (matOf dOutLin * matOf dInLin).mulVecLin = 0 := by
          rw [Matrix.mulVecLin_mul, mat_mulVec, mat_mulVec, hcomp_lin]
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
          LinearMap.zero_apply, Pi.zero_apply, Matrix.zero_apply] using
            congrFun (congrArg (fun L ↦ L (Pi.single j (1 : ℤ))) h0) i
      colCap := q + 3
      oneLeCap := by omega
      colBound := hcol_bound }
  let Scat := ShortComplex.moduleCatMk Sstep.inMat.mulVecLin Sstep.outMat.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, Sstep.compZero, Matrix.mulVecLin_zero])
  have hq_next : (ComplexShape.down ℕ).next q = q - 1 := by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp
  let isoSc : CTot.sc q ≅ Scat :=
    (CTot.isoSc' (q + 1) q (q - 1) (by simp) hq_next).trans
      (ShortComplex.isoMk (eCoinvN le_rfl).toModuleIso (eCoinvN hq_le).toModuleIso
        (eCoinvN hqm_le).toModuleIso
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
          change Sstep.inMat.mulVecLin (eCoinvN le_rfl x) =
            eCoinvN hq_le ((CTot.d (q + 1) q).hom x)
          rw [mat_mulVec dInLin]
          simp [dInLin]))
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
          change Sstep.outMat.mulVecLin (eCoinvN hq_le x) =
            eCoinvN hqm_le ((CTot.d q (q - 1)).hom x)
          rw [mat_mulVec dOutLin]
          simp [dOutLin])))
  let eKer : LinearMap.ker Scat.g.hom ≃ₗ[ℤ] LinearMap.ker Sstep.outMat.mulVecLin :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩
      invFun := fun z ↦ ⟨z.1, z.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eQuot : ↑(Scat.moduleCatLeftHomologyData.H) ≃ₗ[ℤ] chainHomology Sstep :=
    Submodule.Quotient.equiv (LinearMap.range Scat.moduleCatToCycles)
      ((LinearMap.range Sstep.inMat.mulVecLin).comap
        (LinearMap.ker Sstep.outMat.mulVecLin).subtype)
      eKer (by
        ext z
        exact ⟨fun ⟨_, ⟨x, rfl⟩, hw⟩ ↦ ⟨x, congrArg Subtype.val hw⟩,
          fun ⟨x, hx⟩ ↦ ⟨Scat.moduleCatToCycles x, ⟨x, rfl⟩, Subtype.ext hx⟩⟩)
  let eHomAdd : groupHomology A₀ q ≃+ chainHomology Sstep :=
    (groupHomologyIso A₀ q resAug).toLinearEquiv.toAddEquiv.trans
      ((ShortComplex.homologyMapIso isoSc).toLinearEquiv.trans
        (Scat.moduleCatHomologyIso.toLinearEquiv.trans eQuot)).toAddEquiv
  obtain ⟨hfin_torS, _, hlog_S⟩ := hadamard_torsion_and_rank_le Sstep
  let eTorQ := torsionEquiv eHomAdd.symm
  have _ : Finite (addTorsionSubgroup (chainHomology Sstep)) := hfin_torS
  have hlog_Hq :
      Real.log (Nat.card (addTorsionSubgroup (groupHomology A₀ q)) : ℝ) ≤
        expBound F₀ 96 6 N := by
    rw [← Nat.card_congr eTorQ]
    have hc4 : q + 3 ≤ 4 * m := by
      dsimp only [m]
      nlinarith
    have hcap_le : (Sstep.colCap : ℝ) ≤ (4 : ℝ) * ((d * N : ℕ) : ℝ) := by
      have hc4_real : ((q + 3 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := Nat.cast_le.mpr hc4
      dsimp only [Sstep, m] at hc4_real ⊢
      push_cast at hc4_real ⊢
      linarith
    have hlin8 : (4 : ℝ) * ((d * N : ℕ) : ℝ) ≤ expBound F₀ 8 6 N := by
      rw [expBound_def]
      refine ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
        (Real.exp_le_exp.mpr ?_)
      have hm16 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hm : (1 : ℝ) ≤ m) (by omega : 1 ≤ 6)
      calc (4 : ℝ) * ((d * N : ℕ) : ℝ)
          ≤ 4 * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hm16 (by norm_num)
        _ = 8 * ((d * N : ℕ) : ℝ) ^ 6 * (1 / 2) := by
            dsimp only [m]
            ring
        _ ≤ 8 * ((d * N : ℕ) : ℝ) ^ 6 * Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left (half_le_log_two_discr F₀) (by positivity)
    have hlog_cap : Real.log (Sstep.colCap : ℝ) ≤ expBound F₀ 8 6 N :=
      ((Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Sstep.colCap)).trans
        (by linarith [hcap_le])).trans hlin8
    calc Real.log (Nat.card (addTorsionSubgroup (chainHomology Sstep)) : ℝ)
        ≤ (bRank hq_le : ℝ) * Real.log (Sstep.colCap : ℝ) := hlog_S
      _ ≤ expBound F₀ 88 6 N * expBound F₀ 8 6 N :=
          mul_le_mul hb_bound hlog_cap (Real.log_nonneg (by exact_mod_cast Sstep.oneLeCap))
            (expBound_pos F₀ 88 6 N).le
      _ = expBound F₀ 96 6 N := by
          rw [expBound_def, expBound_def, ← Real.exp_add, expBound_def]
          ring_nf
  exact ⟨Finite.of_equiv _ eTorQ, hlog_Hq⟩

/-! ### 2. Split-Retract Descent onto `SL_N(𝓞 F₀)` and `specialLinear_voronoi_torsion_cap` -/

/-- **Special Linear Degree-Two Group Homology Torsion Bound across Ranks `2 ≤ N`**:
proves finiteness and the explicit single-exponential discriminant bound on
`addTorsionSubgroup (groupHomology (Rep.trivial ℤ (SL_N(𝓞 F₀)) ℤ) 2)` for all `2 ≤ N`
(`\label{thm:bms-slh-cap}`). -/
theorem specialLinear_voronoi_cap_of_rank
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN2 : 2 ≤ N) :
    Finite
      (addTorsionSubgroup
        (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) ∧
      Real.log
        (Nat.card
          (addTorsionSubgroup
            (groupHomology
              (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) : ℝ) ≤
        Real.exp (96 * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
  obtain ⟨hFinAug, hLogAug⟩ :=
    aug_homology_torsion_cap F₀ hN2 (by omega : 1 ≤ 2) hN2
  let _ := hFinAug
  let inlSL : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) →* AugSL F₀ N := MonoidHom.inl _ _
  let fstSL : AugSL F₀ N →* Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := MonoidHom.fst _ _
  have hinjBar : Function.Injective (barHomMap inlSL) :=
    barHomMap_injective_of_retract inlSL fstSL (fun _ ↦ rfl)
  let eSL := SpecialLinearTorsion.barHomEquivGroupH2 (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
  let eAug := SpecialLinearTorsion.barHomEquivGroupH2 (AugSL F₀ N)
  let injH2 :
      groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2 →+
        groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) 2 :=
    eAug.toAddMonoidHom.comp ((barHomMap inlSL).comp eSL.symm.toAddMonoidHom)
  have hinjH2 : Function.Injective injH2 :=
    eAug.injective.comp (hinjBar.comp eSL.symm.injective)
  let torsMap :
      addTorsionSubgroup
        (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2) →
      addTorsionSubgroup
        (groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) 2) :=
    fun x ↦ ⟨injH2 x.1, let ⟨k, hk, hx⟩ := x.2
      ⟨k, hk, by rw [← map_nsmul, hx, map_zero]⟩⟩
  have hinjTors : Function.Injective torsMap := fun a b h ↦
    Subtype.ext (hinjH2 (congrArg Subtype.val h))
  have hFinSL :
      Finite
        (addTorsionSubgroup
          (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) :=
    Finite.of_injective torsMap hinjTors
  let _ := hFinSL
  have hCardLe :
      Nat.card
        (addTorsionSubgroup
          (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) ≤
      Nat.card
        (addTorsionSubgroup (groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) 2)) :=
    Nat.card_le_card_of_injective torsMap hinjTors
  have hPosSL :
      (0 : ℝ) <
        (Nat.card
          (addTorsionSubgroup
            (groupHomology
              (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) : ℝ) := by
    exact_mod_cast Nat.card_pos
  have hCastLe :
      (Nat.card
        (addTorsionSubgroup
          (groupHomology
            (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) : ℝ) ≤
      (Nat.card
        (addTorsionSubgroup (groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) 2)) : ℝ) := by
    exact_mod_cast hCardLe
  exact ⟨hFinSL, (Real.log_le_log hPosSL hCastLe).trans hLogAug⟩

/-- **Rank-`12` Special Linear Degree-Two Voronoï Torsion Cap
(`specialLinear_voronoi_torsion_cap`)**:
specializes `specialLinear_voronoi_cap_of_rank` to Garland–Suslin matrix rank `N = 12` at
`ESL12 = ⟨96, 6⟩` (`\label{thm:bms-slh-cap}`). -/
theorem specialLinear_voronoi_torsion_cap (F₀ : Type) [Field F₀] [NumberField F₀] :
    Finite
      (addTorsionSubgroup
        (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) (𝓞 F₀)) ℤ) 2)) ∧
      Real.log
        (Nat.card
          (addTorsionSubgroup
            (groupHomology
              (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) (𝓞 F₀)) ℤ) 2)) : ℝ) ≤
        Real.exp (96 * ((Module.finrank ℚ F₀ * 12 : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) :=
  specialLinear_voronoi_cap_of_rank F₀ (by omega : 2 ≤ 12)

/-! ### 3. Concrete Ground Producers over `ℚ` -/

/-- Closed `0`-binder ground witness exercising `specialLinear_voronoi_torsion_cap ℚ` and
`SpecialLinearTorsion.barHomEquivGroupH2` at rank `12` (`\label{prop:bms-slh-ground}`). -/
theorem ground_specialLinear_homology :
    Finite
      (addTorsionSubgroup
        (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) (𝓞 ℚ)) ℤ) 2)) ∧
      SpecialLinearTorsion.barHomEquivGroupH2 (Matrix.SpecialLinearGroup (Fin 12) (𝓞 ℚ)) 0 = 0 :=
  ⟨(specialLinear_voronoi_torsion_cap ℚ).1, map_zero _⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearHomology

end
