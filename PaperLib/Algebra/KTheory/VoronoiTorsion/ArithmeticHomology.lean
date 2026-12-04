/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
public import PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve

import Mathlib.RepresentationTheory.Coinvariants
import PaperLib.Algebra.KTheory.NeatCongruence.HomologyFiniteGeneration
import PaperLib.Algebra.KTheory.VoronoiTorsion.HadamardChainTorsion
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Equivariant Bar–Voronoï Resolution and Arithmetic Group Homology Bounds

Constructs an equivariant Bar–Voronoï projective `ℤ[GL_N(𝓞 F₀)]`-resolution of `ℤ` and
establishes unconditional finite generation, torsion finiteness, and explicit single-exponential
discriminant bounds on the integral group homology `ArithHomology F₀ N q` of `GL_N(𝓞 F₀)` for
every number field `F₀`, rank `1 ≤ N`, and degree `q ≤ N`:

1. **Free `ℤ[GL_N(𝓞 F₀)]` Bar–Voronoï Resolution**: combines the homogeneous bar complex of the
   finite level-`3` quotient `GL_N(𝓞 F₀) ⧸ congThreeKer F₀ N` with strict chains in
   `VoronoiFace F₀ N`, using level-`3` stabilizer triviality (`free_cong_face`) for freeness and
   Voronoï nerve acyclicity (`poset_quasi_iso`) for quasi-isomorphism to `ℤ`.
2. **Arithmetic Homology Finite Generation, Torsion, and Betti Bounds
   (`arithHomology_fg_and_torsion_le`)**: proves `AddGroup.FG (ArithHomology F₀ N q)`,
   `Finite (addTorsionSubgroup (ArithHomology F₀ N q))`, and explicit single-exponential
   discriminant bounds on torsion log-cardinality and rational Betti rank.

## Main results

* `PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology.arithHomology_fg_and_torsion_le`:
  finite generation, torsion finiteness, and single-exponential discriminant bounds for
  `H_q(GL_N(𝓞 F₀), ℤ)` when `1 ≤ N` and `q ≤ N`.

## References

* G. Voronoï, *J. Reine Angew. Math.* **133** (1908), 97–178.
* A. Ash, *Math. Ann.* **225** (1977), 69–76.
* C. Soulé, *Invent. Math.* **55** (1979), 251–295; *J. Reine Angew. Math.* **517** (1999),
  199–209.
* W. G. Dwyer and E. M. Friedlander, *Algebraic and étale $K$-theory*, Trans. Amer. Math. Soc.
  **292** (1985), 247–280, DOI `10.2307/2000179`.
* C. A. Weibel, *The $K$-book: an introduction to algebraic $K$-theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, ISBN `978-0-8218-9132-2`.
-/

public noncomputable section

open PaperLib.AlgebraicKTheory.SimplicialPoset CategoryTheory Finset Function Limits Matrix Module
open NumberField Set Submodule
open PaperLib.Algebra.KTheory.HomologyFinGen
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open PaperLib.Algebra.KTheory.VoronoiTorsion.HadamardChainTorsion
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open scoped BigOperators Matrix MonoidAlgebra NumberField Pointwise TensorProduct
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology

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

private theorem expBound_mono_const (F₀ : Type) [Field F₀] [NumberField F₀]
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (B N : ℕ) :
    expBound F₀ C₁ B N ≤ expBound F₀ C₂ B N :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (Nat.cast_nonneg _) B))
    (log_two_discr_nonneg F₀))

/-! ### 1. Equivariant Bar–Voronoï Resolution -/

private structure BarCell (F : Type) [Field F] [NumberField F] (N n : ℕ) where
  p : ℕ
  r : ℕ
  degEq : r + p = n
  bar : Fin (p + 1) → GL (Fin N) (𝓞 F) ⧸ congThreeKer F N
  chain : StrictChain (VoronoiFace F N) r

private scoped instance instCellAction (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MulAction (GL (Fin N) (𝓞 F)) (BarCell F N n) where
  smul g w := ⟨w.p, w.r, w.degEq, g • w.bar, g • w.chain⟩
  one_smul w := by
    cases w
    exact congrArg₂ (BarCell.mk _ _ _) (one_smul _ _) (one_smul _ _)
  mul_smul g₁ g₂ w := by
    cases w
    exact congrArg₂ (BarCell.mk _ _ _) (mul_smul g₁ g₂ _) (mul_smul g₁ g₂ _)

private theorem quot_smul_eq (F₀ : Type) [Field F₀] (N : ℕ)
    [Normal : (congThreeKer F₀ N).Normal] (g : GL (Fin N) (𝓞 F₀))
    (x : GL (Fin N) (𝓞 F₀) ⧸ congThreeKer F₀ N) :
    g • x = QuotientGroup.mk' (congThreeKer F₀ N) g * x := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (congThreeKer F₀ N) x
  exact (map_mul (QuotientGroup.mk' (congThreeKer F₀ N)) g h).symm

private theorem free_bar_cell (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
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

private def barDiffMap (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    Rep.ofMulAction ℤ (GL (Fin N) (𝓞 F)) (BarCell F N (n + 1)) ⟶
      Rep.ofMulAction ℤ (GL (Fin N) (𝓞 F)) (BarCell F N n) :=
  Rep.ofHom
    { toLinearMap := barHorizLin F N n + barVertLin F N n
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single, barHoriz_single, barVert_single, one_smul,
          map_add]
        congr 1
        · rcases w with ⟨_ | p', r, h, u, σ⟩
          · exact (map_zero _).symm
          · change barHorizFun F N n ⟨p' + 1, r, h, g • u, g • σ⟩ = _
            simp only [barHorizFun, map_sum, map_zsmul, Representation.ofMulAction_single]
            rfl
        · rcases w with ⟨p, _ | r', h, u, σ⟩
          · exact (map_zero _).symm
          · change barVertFun F N n ⟨p, r' + 1, h, g • u, g • σ⟩ = _
            simp only [barVertFun, map_zsmul, map_sum, Representation.ofMulAction_single]
            rfl }

private def barFaceRep (F : Type) [Field F] [NumberField F] (N : ℕ) :
    ChainComplex (Rep ℤ (GL (Fin N) (𝓞 F))) ℕ :=
  ChainComplex.of (fun n ↦ Rep.ofMulAction ℤ (GL (Fin N) (𝓞 F)) (BarCell F N n))
    (barDiffMap F N) fun n ↦ by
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
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, barDiffMap,
        Rep.hom_ofHom, Rep.zero_hom, LinearMap.add_comp, LinearMap.comp_add, hhh, hvv, zero_add,
        add_zero]
      exact hhv

private theorem barRep_d (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (x : MonoidAlgebra ℤ (BarCell F N (n + 1))) :
    ((barFaceRep F N).d (n + 1) n).hom x = barHorizLin F N n x + barVertLin F N n x := by
  have hd : (barFaceRep F N).d (n + 1) n = barDiffMap F N n := by
    dsimp only [barFaceRep, ChainComplex.of]
    exact ChainComplex.of_d _ _ n
  exact congrArg (fun f ↦ f.hom x) hd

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

private theorem lin_le_envelope (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (a : ℕ) {c : ℝ} (hc : 2 * (a : ℝ) = c) :
    (a : ℝ) * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ≤ expBound F₀ c 6 N := by
  let m : ℕ := Module.finrank ℚ F₀ * N
  have hm : 1 ≤ m := Nat.mul_pos Module.finrank_pos hN
  rw [expBound_def, ← hc]
  refine ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
    (Real.exp_le_exp.mpr ?_)
  have hm16 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast hm : (1 : ℝ) ≤ m) (by omega : 1 ≤ 6)
  calc (a : ℝ) * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ)
      ≤ (a : ℝ) * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hm16 (Nat.cast_nonneg a)
    _ = 2 * (a : ℝ) * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ 6 * (1 / 2) := by
        dsimp only [m]
        ring
    _ ≤ 2 * (a : ℝ) * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_left (half_le_log_two_discr F₀) (by positivity)

private def barFaceRes (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) :
    ProjectiveResolution (trivialGLRep ℤ N (𝓞 F₀) ℤ) :=
  let G := GL (Fin N) (𝓞 F₀)
  let Γ := congThreeKer F₀ N
  let Q := G ⧸ Γ
  let A₀ : Rep ℤ G := trivialGLRep ℤ N (𝓞 F₀) ℤ
  let CRep := barFaceRep F₀ N
  let πBarLin : MonoidAlgebra ℤ (BarCell F₀ N 0) →ₗ[ℤ] ℤ :=
    (MonoidAlgebra.basis (BarCell F₀ N 0) ℤ).constr ℤ fun _ ↦ (1 : ℤ)
  let πBarHom : CRep.X 0 ⟶ A₀ := Rep.ofHom
    { toLinearMap := πBarLin
      isIntertwining' := fun _ ↦ MonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single, πBarLin, constr_single]
        rfl }
  let πRep : CRep ⟶ (ChainComplex.single₀ (Rep ℤ G)).obj A₀ :=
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
        exact (congrArg πBarLin (barRep_d F₀ N 0 z)).trans (LinearMap.congr_fun hlin z)))⟩
  { complex := CRep
    projective := fun n ↦
      let _ : IsCancelSMul G (BarCell F₀ N n) := free_bar_cell F₀ hN n
      TauCeti.projective_ofMulAction ℤ (BarCell F₀ N n)
    π := πRep
    quasiIso := by
      classical
      have _ : Γ.Normal := MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
      let FG := forget₂ (Rep ℤ G) (ModuleCat.{0} ℤ)
      rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology πRep FG]
      let CMod := (FG.mapHomologicalComplex (ComplexShape.down ℕ)).obj CRep
      have hcmod_d : ∀ (n : ℕ) (x : MonoidAlgebra ℤ (BarCell F₀ N (n + 1))),
          (CMod.d (n + 1) n).hom x = barHorizLin F₀ N n x + barVertLin F₀ N n x :=
        fun n x ↦ barRep_d F₀ N n x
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
          ((ChainComplex.single₀ (Rep ℤ G)).obj A₀) ≅
            (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) :=
        (HomologicalComplex.singleMapHomologicalComplex FG (ComplexShape.down ℕ) 0).app A₀
      have _ : QuasiIso (posetAug F₀ N) := poset_quasi_iso F₀ hN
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

/-! ### 2. Coinvariant Orbit Envelopes and `voronoi_homology_cap` -/

private theorem bar_orbit_bound (F₀ : Type) [Field F₀] [NumberField F₀] {N n : ℕ}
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
  refine ⟨Finite.of_surjective toOrb hsurj, ?_⟩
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
    exact (show (n + 1 : ℝ) ≤ ((3 : ℕ) : ℝ) * ((d * N : ℕ) : ℝ) by exact_mod_cast hn3).trans
      (lin_le_envelope F₀ hN 3 (by norm_num))
  calc (Nat.card OrbTot : ℝ) ≤ (Fintype.card CovN : ℝ) := by exact_mod_cast hb_le_cov
    _ ≤ (n + 1 : ℝ) * expBound F₀ 70 6 N := hcov_cast
    _ ≤ expBound F₀ 6 6 N * expBound F₀ 70 6 N :=
        mul_le_mul_of_nonneg_right hn1_env (expBound_pos F₀ 70 6 N).le
    _ = expBound F₀ 76 6 N := by
        rw [expBound_def, expBound_def, ← Real.exp_add, expBound_def]
        ring_nf

/-- **Ash–Voronoï Arithmetic Group Homology Finite Generation, Torsion, and Betti Bounds**
(`\label{thm:vt-ah-results}`): for every number field `F₀`, rank `1 ≤ N`, and degree `q ≤ N`,
`ArithHomology F₀ N q` is finitely generated, has finite torsion subgroup, and satisfies explicit
single-exponential discriminant bounds on torsion log-cardinality and rational Betti rank. -/
theorem arithHomology_fg_and_torsion_le
    (F₀ : Type) [Field F₀] [NumberField F₀] {N q : ℕ} (hN : 1 ≤ N) (hqN : q ≤ N) :
    AddGroup.FG (ArithHomology F₀ N q) ∧
      Finite (addTorsionSubgroup (ArithHomology F₀ N q)) ∧
      Real.log (Nat.card (addTorsionSubgroup (ArithHomology F₀ N q)) : ℝ) ≤
        Real.exp (84 * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) ∧
      (Module.finrank ℚ (ℚ ⊗[ℤ] ArithHomology F₀ N q) : ℝ) ≤
        Real.exp (84 * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
  classical
  let G := GL (Fin N) (𝓞 F₀)
  let Γ := congThreeKer F₀ N
  have _ : Γ.Normal := MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  let Q := G ⧸ Γ
  let A₀ : Rep ℤ G := trivialGLRep ℤ N (𝓞 F₀) ℤ
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · obtain ⟨_, hcard_gl3⟩ := natCard_gl_quotient_natScaleIdeal_le F₀ N (by norm_num : 1 ≤ 3)
    let kerLift : Q →* GL (Fin N) (𝓞 F₀ ⧸ natScaleIdeal F₀ 3) :=
      QuotientGroup.kerLift (congruenceMap F₀ N (natScaleIdeal F₀ 3))
    have _ : Finite Q := Finite.of_injective kerLift (QuotientGroup.kerLift_injective _)
    let _ : Fintype Q := Fintype.ofFinite Q
    have hQ_card : Fintype.card Q ≤ 3 ^ (Module.finrank ℚ F₀ * N ^ 2) := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_le_card_of_injective kerLift
        (QuotientGroup.kerLift_injective _)).trans hcard_gl3
    let _ : DistribMulAction Q ℤ := DistribMulAction.compHom ℤ (1 : Q →* AddMonoid.End ℤ)
    have hker_triv : Representation.Coinvariants.ker A₀.ρ = ⊥ :=
      eq_bot_iff.mpr (Submodule.span_le.mpr (by
        rintro _ ⟨⟨_, z⟩, rfl⟩
        exact sub_self z))
    let eH0 : ArithHomology F₀ N 0 ≃ₗ[ℤ] ℤ :=
      (H0CoinvariantsLinearEquiv A₀).trans (Submodule.quotEquivOfEqBot _ hker_triv)
    have hcoinv_le : ∀ x ∈ coinvSubgroup Q ℤ, x = 0 := fun x hx ↦
      AddSubgroup.closure_induction
        (by
          rintro _ ⟨_, z, rfl⟩
          exact sub_self z)
        rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero]) (fun _ _ ha ↦ by rw [ha, neg_zero]) hx
    let eCoinv : coinvGroup Q ℤ ≃+ ArithHomology F₀ N 0 :=
      ({ toFun := QuotientAddGroup.lift (coinvSubgroup Q ℤ) (AddMonoidHom.id ℤ) hcoinv_le
         invFun := QuotientAddGroup.mk' (coinvSubgroup Q ℤ)
         left_inv := fun u ↦ QuotientAddGroup.induction_on u fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_add' := map_add _ } : coinvGroup Q ℤ ≃+ ℤ).trans eH0.symm.toAddEquiv
    have htor_Z : Subsingleton (addTorsionSubgroup ℤ) := ⟨fun a b ↦ Subtype.ext <| by
      obtain ⟨ma, hma, ha0⟩ := a.2
      obtain ⟨mb, hmb, hb0⟩ := b.2
      exact ((mul_eq_zero.mp (nsmul_eq_mul ma a.1 ▸ ha0)).resolve_left (by omega)).trans
        ((mul_eq_zero.mp (nsmul_eq_mul mb b.1 ▸ hb0)).resolve_left (by omega)).symm⟩
    have hcard_torZ : Nat.card (addTorsionSubgroup ℤ) ≤ 1 := by
      have _ : Unique (addTorsionSubgroup ℤ) := ⟨⟨0⟩, fun a ↦ htor_Z.elim a 0⟩
      rw [Nat.card_unique]
    have hfr_Z : Module.finrank ℚ (ℚ ⊗[ℤ] ℤ) ≤ 1 := by
      rw [Module.finrank_eq_card_basis ((Module.Basis.singleton Unit ℤ).baseChange ℚ),
        Fintype.card_unique]
    obtain ⟨hfin_c, hfr_c, hcard_c⟩ := coinvariant_torsion_and_rank_le Q ℤ
      (Module.Finite.iff_addGroup_fg.mp inferInstance) le_rfl Finite.of_subsingleton
      hcard_torZ hfr_Z
    have hlog_c := coinv_log_le_exp_discr F₀ (T := 1) (Q := Fintype.card Q) (R := 1)
      hN le_rfl Fintype.card_pos (by simpa using (Real.exp_pos _).le) hQ_card
      (by simpa [expBound] using one_le_expBound F₀ (C := 48) (by norm_num) 6 N)
    let eTor := torsionEquiv eCoinv
    have _ : Finite (addTorsionSubgroup (coinvGroup Q ℤ)) := hfin_c
    have hlog_H0 : Real.log (Nat.card (addTorsionSubgroup (ArithHomology F₀ N 0)) : ℝ) ≤
        expBound F₀ 84 6 N := by
      rw [← Nat.card_congr eTor]
      have hle_cast : (Nat.card (addTorsionSubgroup (coinvGroup Q ℤ)) : ℝ) ≤
          ((1 * (Fintype.card Q) ^ 1 : ℕ) : ℝ) := by exact_mod_cast hcard_c
      exact (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) hle_cast).trans
        (hlog_c.trans (expBound_mono_const F₀ (by norm_num) 6 N))
    have hfr_H0 : (Module.finrank ℚ (ℚ ⊗[ℤ] ArithHomology F₀ N 0) : ℝ) ≤
        expBound F₀ 84 6 N := by
      have heq_fr := ((addEquivToIntLinearEquiv eCoinv).baseChange ℤ ℚ _ _).finrank_eq
      exact (show (Module.finrank ℚ (ℚ ⊗[ℤ] ArithHomology F₀ N 0) : ℝ) ≤ 1 by
        exact_mod_cast (heq_fr ▸ hfr_c)).trans (one_le_expBound F₀ (by norm_num) 6 N)
    exact ⟨Module.Finite.iff_addGroup_fg.mp
      (module_finite_int_of_addEquiv (inferInstance : Module.Finite ℤ ℤ) eH0.symm.toAddEquiv),
      Finite.of_equiv _ eTor, hlog_H0, hfr_H0⟩
  · let _ (n : ℕ) : IsCancelSMul G (BarCell F₀ N n) := free_bar_cell F₀ hN n
    let CRep := barFaceRep F₀ N
    let resBV : ProjectiveResolution A₀ := barFaceRes F₀ hN
    let d := Module.finrank ℚ F₀
    let m := d * N
    have hd : 1 ≤ d := Module.finrank_pos
    let OrbTot (n : ℕ) : Type := MulAction.orbitRel.Quotient G (BarCell F₀ N n)
    have horb_le : ∀ {n : ℕ} (hn : n ≤ q + 1),
        Finite (OrbTot n) ∧ (Nat.card (OrbTot n) : ℝ) ≤ expBound F₀ 76 6 N :=
      fun hn ↦ bar_orbit_bound F₀ hN (hn.trans (Nat.add_le_add_right hqN 1))
    let ftypeOrb {n : ℕ} (hn : n ≤ q + 1) : Fintype (OrbTot n) := @Fintype.ofFinite _ (horb_le hn).1
    let bRank {n : ℕ} (hn : n ≤ q + 1) : ℕ := @Fintype.card (OrbTot n) (ftypeOrb hn)
    let eqvOrb {n : ℕ} (hn : n ≤ q + 1) : OrbTot n ≃ Fin (bRank hn) :=
      @Fintype.equivFin (OrbTot n) (ftypeOrb hn)
    have hq_le : q ≤ q + 1 := Nat.le_succ q
    have hqm_le : q - 1 ≤ q + 1 := by omega
    have hb_bound : (bRank hq_le : ℝ) ≤ expBound F₀ 76 6 N := by
      let _ : Fintype (OrbTot q) := ftypeOrb hq_le
      simpa only [bRank, Nat.card_eq_fintype_card] using (horb_le hq_le).2
    let CTot := resBV.complex.coinvariantsTensorObj A₀
    let finEquivOrb {n : ℕ} (hn : n ≤ q + 1) : (OrbTot n →₀ ℤ) ≃ₗ[ℤ] (OrbTot n → ℤ) := by
      let _ : Finite (OrbTot n) := (horb_le hn).1
      exact Finsupp.linearEquivFunOnFinite ℤ ℤ (OrbTot n)
    let eCoinvN {n : ℕ} (hn : n ≤ q + 1) : (CTot.X n) ≃ₗ[ℤ] (Fin (bRank hn) → ℤ) :=
      (((Rep.coinvariantsTensor ℤ G).obj A₀).mapIso
        (TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n))).toLinearEquiv.trans
        ((Rep.coinvariantsTensorFreeLEquiv A₀ (OrbTot n)).trans
          ((finEquivOrb hn).trans (LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) (eqvOrb hn))))
    have heCoinv_mk : ∀ {n : ℕ} (hn : n ≤ q + 1) (w : BarCell F₀ N n),
        eCoinvN hn (Rep.coinvariantsTensorMk A₀ (Rep.ofMulAction ℤ G (BarCell F₀ N n)) (1 : ℤ)
          (MonoidAlgebra.single w (1 : ℤ))) =
          Pi.single (eqvOrb hn (Quotient.mk'' w)) (1 : ℤ) := fun {n} hn w ↦ by
      let _ : Finite (OrbTot n) := (horb_le hn).1
      let o : OrbTot n := Quotient.mk'' w
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
      have hw_eq : g⁻¹ • o.out = w := inv_smul_eq_iff.mpr hg.symm
      change LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) (eqvOrb hn)
        (finEquivOrb hn (Rep.coinvariantsTensorFreeLEquiv A₀ (OrbTot n)
          (Rep.coinvariantsTensorMk A₀ (Rep.free ℤ G (OrbTot n)) (1 : A₀)
            ((TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n)).hom.hom
              (MonoidAlgebra.single w (1 : ℤ)))))) =
        Pi.single (eqvOrb hn (Quotient.mk'' w)) (1 : ℤ)
      rw [show (TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n)).hom.hom
          (MonoidAlgebra.single w (1 : ℤ)) =
          Finsupp.single o (MonoidAlgebra.single g⁻¹ (1 : ℤ)) by
        rw [← hw_eq, TauCeti.ofMulActionIsoFree_hom_hom_single]]
      have hfree_val : (Rep.coinvariantsTensorFreeLEquiv A₀ (OrbTot n))
          (Rep.coinvariantsTensorMk A₀ (Rep.free ℤ G (OrbTot n)) (1 : A₀)
            (Finsupp.single o (MonoidAlgebra.single g⁻¹ (1 : ℤ)))) =
          Finsupp.single o (1 : ℤ) :=
        (Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single A₀ (1 : A₀) o g⁻¹ (1 : ℤ)).trans
          (by
            rw [one_smul]
            rfl)
      rw [hfree_val, show finEquivOrb hn (Finsupp.single o (1 : ℤ)) =
        Finsupp.linearEquivFunOnFinite ℤ ℤ (OrbTot n) (Finsupp.single o (1 : ℤ)) from rfl]
      ext k
      simp only [LinearEquiv.piCongrLeft'_apply, Finsupp.linearEquivFunOnFinite_single,
        Pi.single_apply, (eqvOrb hn).symm_apply_eq]
      rfl
    have heCoinv_symm : ∀ {n : ℕ} (hn : n ≤ q + 1) (idx : Fin (bRank hn)),
        (eCoinvN hn).symm (Pi.single idx (1 : ℤ)) =
          Rep.coinvariantsTensorMk A₀ (Rep.ofMulAction ℤ G (BarCell F₀ N n)) (1 : ℤ)
            (MonoidAlgebra.single ((eqvOrb hn).symm idx).out (1 : ℤ)) :=
      fun {n} hn idx ↦ (eCoinvN hn).injective <| by
        rw [LinearEquiv.apply_symm_apply, heCoinv_mk hn]
        have hout : (Quotient.mk'' ((eqvOrb hn).symm idx).out : OrbTot n) =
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
        Rep.coinvariantsTensorMk A₀ (Rep.ofMulAction ℤ G (BarCell F₀ N q)) (1 : ℤ)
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
            (congrArg mkQ (barRep_d F₀ N q (MonoidAlgebra.single wj (1 : ℤ))))).trans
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
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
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
    let eHomAdd : ArithHomology F₀ N q ≃+ chainHomology Sstep :=
      (groupHomologyIso A₀ q resBV).toLinearEquiv.toAddEquiv.trans
        ((ShortComplex.homologyMapIso isoSc).toLinearEquiv.trans
          (Scat.moduleCatHomologyIso.toLinearEquiv.trans eQuot)).toAddEquiv
    have hfin_CTotH : Module.Finite ℤ ↑(CTot.homology q) :=
      module_finite_chainComplex_homology CTot q
        (module_finite_of_linearEquiv inferInstance (eCoinvN hq_le).symm)
    obtain ⟨hfin_torS, hfr_S, hlog_S⟩ := hadamard_torsion_and_rank_le Sstep
    let eTorQ := torsionEquiv eHomAdd.symm
    have _ : Finite (addTorsionSubgroup (chainHomology Sstep)) := hfin_torS
    have hfr_Hq : (Module.finrank ℚ (ℚ ⊗[ℤ] ArithHomology F₀ N q) : ℝ) ≤
        expBound F₀ 84 6 N := by
      have heq := ((addEquivToIntLinearEquiv eHomAdd).baseChange ℤ ℚ _ _).finrank_eq
      exact ((show (Module.finrank ℚ (ℚ ⊗[ℤ] ArithHomology F₀ N q) : ℝ) ≤ (bRank hq_le : ℝ) by
        exact_mod_cast (heq.trans_le hfr_S)).trans hb_bound).trans
        (expBound_mono_const F₀ (by norm_num) 6 N)
    have hlog_Hq : Real.log (Nat.card (addTorsionSubgroup (ArithHomology F₀ N q)) : ℝ) ≤
        expBound F₀ 84 6 N := by
      rw [← Nat.card_congr eTorQ]
      have hc4 : q + 3 ≤ 4 * m := by
        dsimp only [m]
        nlinarith
      have hcap_le : (Sstep.colCap : ℝ) ≤ ((4 : ℕ) : ℝ) * ((d * N : ℕ) : ℝ) := by
        exact_mod_cast hc4
      have hlog_cap : Real.log (Sstep.colCap : ℝ) ≤ expBound F₀ 8 6 N :=
        ((Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Sstep.colCap)).trans
          (by linarith)).trans (lin_le_envelope F₀ hN 4 (by norm_num))
      calc Real.log (Nat.card (addTorsionSubgroup (chainHomology Sstep)) : ℝ)
          ≤ (bRank hq_le : ℝ) * Real.log (Sstep.colCap : ℝ) := hlog_S
        _ ≤ expBound F₀ 76 6 N * expBound F₀ 8 6 N :=
            mul_le_mul hb_bound hlog_cap (Real.log_nonneg (by exact_mod_cast Sstep.oneLeCap))
              (expBound_pos F₀ 76 6 N).le
        _ = expBound F₀ 84 6 N := by
            rw [expBound_def, expBound_def, ← Real.exp_add, expBound_def]
            ring_nf
    exact ⟨Module.Finite.iff_addGroup_fg.mp (module_finite_int_of_addEquiv hfin_CTotH
      (groupHomologyIso A₀ q resBV).symm.toLinearEquiv.toAddEquiv),
      Finite.of_equiv _ eTorQ, hlog_Hq, hfr_Hq⟩

end PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology

end
