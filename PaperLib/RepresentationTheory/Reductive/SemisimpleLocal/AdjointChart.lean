/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation

import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.CompleteIntersection
import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.SemisimpleCharacter
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Semisimple.CommutativeImage
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction

/-!
# Adjoint Determinant Triviality and Smooth Local Charts at the Identity

This module establishes (under standard Lean axioms):

1. `PaperLib.RepresentationTheory.SemisimpleLocal.det_adjointPointRepresentation_eq_one` and
   `PaperLib.RepresentationTheory.SemisimpleLocal.det_basePointsAdjointLieEquiv_eq_one`:
   for any connected semisimple finite-type affine algebraic group `G` over a field `F`, every
   rational point `g : RationalPoints F G` acts on `Lie(G)` with determinant `1`.
2. `PaperLib.RepresentationTheory.SemisimpleLocal.exists_localAnalyticChart_at_one`:
   for any smooth finite-type affine algebraic group `G` over a complete nontrivially normed field
   `F`, `RationalPoints F G` admits a local `F`-analytic coordinate chart `κ` at `1` into
   `Fin d → F` (`d = finrank F Lie(G)`) whose group operations are analytic on chart overlaps and
   whose conjugation differential at `1` has the same determinant as `Ad(g)`.

## References

* J.-P. Serre, *Lie Algebras and Lie Groups* (2006), Lecture Notes in Mathematics 1500,
  Part II, Chapter III–IV, doi:10.1007/978-3-540-70634-2.
* A. Borel, *Linear Algebraic Groups* (1991), Graduate Texts in Mathematics 126,
  doi:10.1007/978-1-4612-0941-6.
* J. S. Milne, *Algebraic Groups* (2017), Cambridge Studies in Advanced Mathematics 170,
  doi:10.1017/9781316711736.
-/

public section

open CategoryTheory TauCeti WithConv
open scoped Topology

namespace PaperLib.RepresentationTheory.SemisimpleLocal

universe u

section PolynomialAnalyticHelpers

private lemma eval_mvPolynomial_analyticAt {F : Type*} [NontriviallyNormedField F]
    {n : ℕ} (p : MvPolynomial (Fin n) F) (c : Fin n → F) :
    AnalyticAt F (fun x : Fin n → F ↦ MvPolynomial.eval x p) c := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p q hp hq =>
      convert hp.add hq using 1
      ext x
      simp
  | mul_X p i hp =>
      have hX : AnalyticAt F (fun x : Fin n → F ↦ x i) c :=
        (ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i).analyticAt c
      convert hp.mul hX using 1
      ext x
      simp

private lemma eval_mvPolynomial_hasFDerivAt {F : Type*} [NontriviallyNormedField F]
    {n : ℕ} (p : MvPolynomial (Fin n) F) (c : Fin n → F) :
    HasFDerivAt (fun x : Fin n → F ↦ MvPolynomial.eval x p)
      (∑ i : Fin n, (MvPolynomial.pderiv i p).eval c •
        ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) c := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
      convert hasFDerivAt_const (𝕜 := F) a c using 1
      ext v
      simp
  | add p q hp hq =>
      have hsum : (∑ i : Fin n, (MvPolynomial.pderiv i (p + q)).eval c •
          ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) =
          (∑ i : Fin n, (MvPolynomial.pderiv i p).eval c •
            ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) +
          (∑ i : Fin n, (MvPolynomial.pderiv i q).eval c •
            ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) := by
        ext v
        simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      convert hp.add hq using 1
      ext x
      simp
  | mul_X p j hp =>
      have hX : HasFDerivAt (fun x : Fin n → F ↦ x j)
          (ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) j) c :=
        (ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) j).hasFDerivAt
      have hmul := hp.mul hX
      have hder : (MvPolynomial.eval c p) •
          ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) j +
          (c j) • (∑ i : Fin n, (MvPolynomial.pderiv i p).eval c •
            ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) =
          ∑ i : Fin n, (MvPolynomial.pderiv i (p * MvPolynomial.X j)).eval c •
            ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i := by
        ext v
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X, Pi.single_apply]
        simp only [apply_ite (MvPolynomial.eval c), map_one, map_zero, mul_ite, mul_one, mul_zero,
          add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        rw [add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [← hder]
      convert hmul using 1
      ext x
      simp

private lemma eval_mvPolynomial_fderiv_apply {F : Type*} [NontriviallyNormedField F]
    {n : ℕ} (p : MvPolynomial (Fin n) F) (c v : Fin n → F) :
    fderiv F (fun x : Fin n → F ↦ MvPolynomial.eval x p) c v =
      ∑ i : Fin n, (MvPolynomial.pderiv i p).eval c * v i := by
  rw [(eval_mvPolynomial_hasFDerivAt p c).fderiv]
  simp [smul_eq_mul]

end PolynomialAnalyticHelpers

section LocalAnalyticChart

open scoped PointTopology

private lemma isClosedEmbedding_eval_ofConv {F : Type u} [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) {n : ℕ} {a : Fin n → G.obj}
    (ha : Algebra.adjoin F (Set.range a) = ⊤) :
    Topology.IsClosedEmbedding (fun (x : RationalPoints F G) i ↦ x.ofConv (a i)) :=
  (TauCeti.PointTopology.isClosedEmbedding_eval_generators ha).comp
    (Homeomorph.isClosedEmbedding
      { toFun := WithConv.ofConv
        invFun := WithConv.toConv
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_induced_dom
        continuous_invFun := continuous_induced_rng.mpr continuous_id })

private lemma pderiv_eval_eq_zero_of_mul_span {F : Type*} [Field F] {n r : ℕ}
    {g : Fin r → MvPolynomial (Fin n) F} (hg0 : ∀ k, (g k).eval 0 = 0)
    {h f : MvPolynomial (Fin n) F} (hh0 : h.eval 0 ≠ 0) (hf0 : f.eval 0 = 0)
    (hmul : h * f ∈ Ideal.span (Set.range g)) {v : Fin n → F}
    (hv : ∀ k, ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * v i = 0) :
    ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * v i = 0 := by
  rw [Ideal.mem_span_range_iff_exists_fun] at hmul
  rcases hmul with ⟨c, hc⟩
  have hdiff : h.eval 0 * ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * v i = 0 := by
    have h1 : ∀ i : Fin n,
        h.eval 0 * (MvPolynomial.pderiv i f).eval 0 =
          ∑ k : Fin r, (c k).eval 0 * (MvPolynomial.pderiv i (g k)).eval 0 := by
      intro i
      have hi := congrArg (fun p ↦ (MvPolynomial.pderiv i p).eval 0) hc.symm
      simp only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, hf0] at hi
      have hterm : ∀ k : Fin r,
          (MvPolynomial.pderiv i (c k)).eval 0 * (g k).eval 0 +
            (c k).eval 0 * (MvPolynomial.pderiv i (g k)).eval 0 =
            (c k).eval 0 * (MvPolynomial.pderiv i (g k)).eval 0 := fun k ↦ by
        rw [hg0 k, mul_zero, zero_add]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k] at hi
      simpa [mul_zero, add_zero] using hi
    calc h.eval 0 * ∑ i : Fin n, (MvPolynomial.pderiv i f).eval 0 * v i
        = ∑ i : Fin n, (h.eval 0 * (MvPolynomial.pderiv i f).eval 0) * v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ i : Fin n, (∑ k : Fin r, (c k).eval 0 * (MvPolynomial.pderiv i (g k)).eval 0) * v i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [h1 i]
      _ = ∑ k : Fin r, (c k).eval 0 *
            ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * v i := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = 0 := by simp only [hv, mul_zero, Finset.sum_const_zero]
  exact (mul_eq_zero.mp hdiff).resolve_left hh0

private noncomputable def buildSmoothChart {F : Type u} [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    {n r d : ℕ} (a : Fin n → G.obj) (g : Fin r → MvPolynomial (Fin n) F)
    (σ : Fin d ↪ Fin n) (h : MvPolynomial (Fin n) F)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤)
    (hgI : ∀ k, MvPolynomial.aeval (R := F) a (g k) = 0)
    (hh_mul : ∀ f : MvPolynomial (Fin n) F, MvPolynomial.aeval (R := F) a f = 0 →
      h * f ∈ Ideal.span (Set.range g))
    (Θ : OpenPartialHomeomorph (Fin n → F) ((Fin d → F) × (Fin r → F)))
    (hΘ_eq : (Θ : (Fin n → F) → (Fin d → F) × (Fin r → F)) =
      fun v ↦ (fun j ↦ v (σ j), fun k ↦ MvPolynomial.eval v (g k)))
    (hΘ_sub : Θ.source ⊆ {v : Fin n → F | MvPolynomial.eval v h ≠ 0})
    {V : Set (Fin d → F)} {V' : Set (Fin r → F)}
    (hV_open : IsOpen V) (hV'_open : IsOpen V') (h0V' : 0 ∈ V')
    (hVV'_sub : V ×ˢ V' ⊆ Θ.target) :
    OpenPartialHomeomorph (RationalPoints F G) (Fin d → F) := by
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] G.obj := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  have hsurj : Function.Surjective π := aeval_surjective_of_adjoin_eq_top ha_gen
  let ι : RationalPoints F G → (Fin n → F) := fun x i ↦ x.ofConv (a i)
  have hι : Topology.IsClosedEmbedding ι := isClosedEmbedding_eval_ofConv G ha_gen
  let Φ : (Fin n → F) → (Fin d → F) × (Fin r → F) :=
    fun v ↦ (fun j ↦ v (σ j), fun k ↦ MvPolynomial.eval v (g k))
  let W₀ : Set (Fin n → F) := Θ.source ∩ Θ ⁻¹' (V ×ˢ V')
  have hW₀_open : IsOpen W₀ :=
    ContinuousOn.isOpen_inter_preimage Θ.continuousOn Θ.open_source (hV_open.prod hV'_open)
  have hι_aeval : ∀ (x : RationalPoints F G) (p : P),
      x.ofConv (π p) = MvPolynomial.eval (ι x) p := fun x p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
        rw [show π (MvPolynomial.C c) = algebraMap F G.obj c from MvPolynomial.aeval_C a c,
          AlgHom.commutes]
        simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, hp]
        rw [show π (MvPolynomial.X i) = a i from MvPolynomial.aeval_X a i]
        simp [ι]
  have hI_ker : ∀ (y : Fin d → F), y ∈ V → ∀ f : P, f ∈ I →
      MvPolynomial.eval (Θ.symm (y, 0)) f = 0 := by
    intro y hy f hf
    let v := Θ.symm (y, 0)
    have hv_tgt : (y, (0 : Fin r → F)) ∈ Θ.target := hVV'_sub (Set.mk_mem_prod hy h0V')
    have hv_src : v ∈ Θ.source := Θ.map_target hv_tgt
    have hv_h : MvPolynomial.eval v h ≠ 0 := hΘ_sub hv_src
    have hv_Phi : Φ v = (y, 0) := by
      have h1 : Φ v = Θ v := (congrFun hΘ_eq v).symm
      rw [h1]
      exact Θ.right_inv hv_tgt
    have hv_g : ∀ k : Fin r, MvPolynomial.eval v (g k) = 0 := fun k ↦ by
      have := congrArg (fun p : (Fin d → F) × (Fin r → F) ↦ p.2 k) hv_Phi
      simpa [Φ] using this
    have hmul := hh_mul f hf
    rw [Ideal.mem_span_range_iff_exists_fun] at hmul
    rcases hmul with ⟨c, hc⟩
    have hev : MvPolynomial.eval v h * MvPolynomial.eval v f = 0 := by
      have := congrArg (MvPolynomial.eval v) hc.symm
      simp only [map_sum, map_mul, hv_g, mul_zero, Finset.sum_const_zero] at this
      exact this
    exact (mul_eq_zero.mp hev).resolve_left hv_h
  let ePI : (P ⧸ I) ≃ₐ[F] G.obj := AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ I π fun _ hx ↦ hx)
    ⟨fun x y hxy ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H x =>
          induction y using Submodule.Quotient.induction_on with
          | H y =>
              apply Ideal.Quotient.eq.mpr
              change π (x - y) = 0
              rw [map_sub]
              exact sub_eq_zero.mpr hxy,
     fun y ↦ by obtain ⟨p, rfl⟩ := hsurj y; exact ⟨Ideal.Quotient.mk I p, rfl⟩⟩
  let hinv_alg : (y : Fin d → F) → y ∈ V → G.obj →ₐ[F] F := fun y hy ↦
    (Ideal.Quotient.liftₐ I (MvPolynomial.aeval (R := F) (Θ.symm (y, 0)))
      fun f hf ↦ by change MvPolynomial.eval (Θ.symm (y, 0)) f = 0; exact hI_ker y hy f hf).comp
      ePI.symm.toAlgHom
  have hinv_alg_aeval : ∀ (y : Fin d → F) (hy : y ∈ V) (p : P),
      hinv_alg y hy (π p) = MvPolynomial.eval (Θ.symm (y, 0)) p := by
    intro y hy p
    have hePI_symm : ePI.symm (π p) = Ideal.Quotient.mk I p := by
      apply ePI.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    have h_eq : ePI.symm.toAlgHom (π p) = Ideal.Quotient.mk I p := hePI_symm
    dsimp only [hinv_alg]
    rw [AlgHom.comp_apply, h_eq]
    change Ideal.Quotient.lift I (MvPolynomial.aeval (R := F) (Θ.symm (y, 0))).toRingHom _
        (Ideal.Quotient.mk I p) = MvPolynomial.eval (Θ.symm (y, 0)) p
    simp [Ideal.Quotient.lift_mk]
  classical
  exact
    { toFun := fun x j ↦ x.ofConv (a (σ j))
      invFun := fun y ↦ if hy : y ∈ V then WithConv.toConv (hinv_alg y hy) else 1
      source := ι ⁻¹' W₀
      target := V
      map_source' := fun x hx ↦ by
        rcases hx with ⟨_, hx_tgt⟩
        have hΘx : Θ (ι x) = Φ (ι x) := congrFun hΘ_eq (ι x)
        rw [Set.mem_preimage, hΘx] at hx_tgt
        exact hx_tgt.1
      map_target' := fun y hy ↦ by
        rw [dite_eq_left_of_eq_true (eq_true hy)]
        have hι_inv : ι (WithConv.toConv (hinv_alg y hy)) = Θ.symm (y, 0) := funext fun i ↦ by
          dsimp only [ι]
          rw [show a i = π (MvPolynomial.X i) from (MvPolynomial.aeval_X (R := F) a i).symm,
            hinv_alg_aeval y hy (MvPolynomial.X i), MvPolynomial.eval_X]
        rw [Set.mem_preimage, hι_inv]
        have hv_tgt : (y, (0 : Fin r → F)) ∈ Θ.target := hVV'_sub (Set.mk_mem_prod hy h0V')
        exact ⟨Θ.map_target hv_tgt, by
          rw [Set.mem_preimage, Θ.right_inv hv_tgt]
          exact Set.mk_mem_prod hy h0V'⟩
      left_inv' := fun x hx ↦ by
        have hιx_W : ι x ∈ W₀ := hx
        have hΘx : Θ (ι x) = Φ (ι x) := congrFun hΘ_eq (ι x)
        have htoFunV : (fun j ↦ x.ofConv (a (σ j))) ∈ V := by
          have := hιx_W.2
          rw [Set.mem_preimage, hΘx] at this
          exact this.1
        rw [dite_eq_left_of_eq_true (eq_true htoFunV)]
        apply hι.injective
        have hι_inv : ι (WithConv.toConv (hinv_alg _ htoFunV)) =
            Θ.symm ((fun j ↦ x.ofConv (a (σ j))), 0) :=
          funext fun i ↦ by
            dsimp only [ι]
            rw [show a i = π (MvPolynomial.X i) from (MvPolynomial.aeval_X (R := F) a i).symm,
              hinv_alg_aeval _ htoFunV (MvPolynomial.X i), MvPolynomial.eval_X]
        rw [hι_inv]
        have hΦx_eq : Φ (ι x) = (fun j ↦ x.ofConv (a (σ j)), 0) := by
          ext k
          · rfl
          · change MvPolynomial.eval (ι x) (g k) = 0
            rw [← hι_aeval x (g k), hgI k, map_zero]
        rw [← hΦx_eq, ← hΘx, Θ.left_inv hιx_W.1]
      right_inv' := fun y hy ↦ by
        rw [dite_eq_left_of_eq_true (eq_true hy)]
        ext j
        change hinv_alg y hy (a (σ j)) = y j
        rw [show a (σ j) = π (MvPolynomial.X (σ j)) from
            (MvPolynomial.aeval_X (R := F) a (σ j)).symm,
          hinv_alg_aeval y hy (MvPolynomial.X (σ j)), MvPolynomial.eval_X]
        have hv_tgt : (y, (0 : Fin r → F)) ∈ Θ.target := hVV'_sub (Set.mk_mem_prod hy h0V')
        have hΘ_app := congrFun hΘ_eq (Θ.symm (y, 0))
        have hΦ_eq := hΘ_app.symm.trans (Θ.right_inv hv_tgt)
        have := congrArg (fun p : (Fin d → F) × (Fin r → F) ↦ p.1 j) hΦ_eq
        simpa using this
      open_source := hW₀_open.preimage hι.continuous
      open_target := hV_open
      continuousOn_toFun :=
        (continuous_pi fun j ↦ (continuous_apply (σ j)).comp hι.continuous).continuousOn
      continuousOn_invFun := by
        rw [hι.isInducing.continuousOn_iff]
        have hcongr : Set.EqOn
            (ι ∘ fun y ↦ if hy : y ∈ V then WithConv.toConv (hinv_alg y hy) else 1)
            (fun y ↦ Θ.symm (y, 0)) V := fun y hy ↦ by
          change ι (if hy' : y ∈ V then WithConv.toConv (hinv_alg y hy') else 1) = Θ.symm (y, 0)
          rw [dite_eq_left_of_eq_true (eq_true hy)]
          ext i
          dsimp only [ι]
          change hinv_alg y hy (a i) = (Θ.symm (y, 0)) i
          rw [show a i = π (MvPolynomial.X i) from (MvPolynomial.aeval_X (R := F) a i).symm,
            hinv_alg_aeval y hy (MvPolynomial.X i), MvPolynomial.eval_X]
        refine ContinuousOn.congr ?_ hcongr
        refine Θ.symm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
        intro y hy
        exact hVV'_sub (Set.mk_mem_prod hy h0V') }

private lemma buildSmoothChart_eval_symm {F : Type u} [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    {n r d : ℕ} (a : Fin n → G.obj) (g : Fin r → MvPolynomial (Fin n) F)
    (σ : Fin d ↪ Fin n) (h : MvPolynomial (Fin n) F)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤)
    (hgI : ∀ k, MvPolynomial.aeval (R := F) a (g k) = 0)
    (hh_mul : ∀ f : MvPolynomial (Fin n) F, MvPolynomial.aeval (R := F) a f = 0 →
      h * f ∈ Ideal.span (Set.range g))
    (Θ : OpenPartialHomeomorph (Fin n → F) ((Fin d → F) × (Fin r → F)))
    (hΘ_eq : (Θ : (Fin n → F) → (Fin d → F) × (Fin r → F)) =
      fun v ↦ (fun j ↦ v (σ j), fun k ↦ MvPolynomial.eval v (g k)))
    (hΘ_sub : Θ.source ⊆ {v : Fin n → F | MvPolynomial.eval v h ≠ 0})
    {V : Set (Fin d → F)} {V' : Set (Fin r → F)}
    (hV_open : IsOpen V) (hV'_open : IsOpen V') (h0V' : 0 ∈ V')
    (hVV'_sub : V ×ˢ V' ⊆ Θ.target) {y : Fin d → F} (hy : y ∈ V) (i : Fin n) :
    let κ := buildSmoothChart G a g σ h ha_gen hgI hh_mul Θ hΘ_eq hΘ_sub
      hV_open hV'_open h0V' hVV'_sub
    (κ.symm y).ofConv (a i) = (Θ.symm (y, 0)) i := by
  intro κ
  have hL : κ.symm y ∈ κ.source := κ.map_target hy
  have h1 : ∀ j : Fin d, (κ.symm y).ofConv (a (σ j)) = y j := fun j ↦
    congrFun (κ.right_inv hy) j
  have hι_mem : (fun k : Fin n ↦ (κ.symm y).ofConv (a k)) ∈ Θ.source := hL.1
  have hΦ : (fun v : Fin n → F ↦ (fun j ↦ v (σ j), fun k ↦ MvPolynomial.eval v (g k)))
      (fun k ↦ (κ.symm y).ofConv (a k)) = (y, 0) := by
    ext k
    · exact h1 k
    · change MvPolynomial.eval (fun m ↦ (κ.symm y).ofConv (a m)) (g k) = 0
      have hae : ∀ p : MvPolynomial (Fin n) F,
          (κ.symm y).ofConv (MvPolynomial.aeval (R := F) a p) =
            MvPolynomial.eval (fun m ↦ (κ.symm y).ofConv (a m)) p := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p m hp =>
            simp only [map_mul, hp]
            rw [MvPolynomial.aeval_X]
            simp
      rw [← hae (g k), hgI k, map_zero]
  have hΘ_val : Θ (fun k ↦ (κ.symm y).ofConv (a k)) = (y, 0) := by
    rw [congrFun hΘ_eq _]
    exact hΦ
  exact (congrArg (fun v : Fin n → F ↦ v i) (Θ.left_inv hι_mem)).symm.trans (by simp [hΘ_val])

private lemma smoothChart_det_conj {F : Type u} [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    {n r d : ℕ} (a : Fin n → G.obj) (g : Fin r → MvPolynomial (Fin n) F)
    (σ : Fin d ↪ Fin n) (h : MvPolynomial (Fin n) F)
    (L : (Fin n → F) ≃ₗ[F] (Fin d → F) × (Fin r → F))
    (ha_counit : ∀ i, Bialgebra.counitAlgHom F G.obj (a i) = 0)
    (ha_gen : Algebra.adjoin F (Set.range a) = ⊤)
    (_hgI : ∀ k, MvPolynomial.aeval (R := F) a (g k) = 0)
    (hg0 : ∀ k, (g k).eval 0 = 0)
    (hh_eval : h.eval 0 ≠ 0)
    (hh_mul : ∀ f : MvPolynomial (Fin n) F, MvPolynomial.aeval (R := F) a f = 0 →
      h * f ∈ Ideal.span (Set.range g))
    (hL : ∀ v : Fin n → F, L v = (fun j ↦ v (σ j),
      fun k ↦ ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * v i))
    (hd_eq : d = Module.finrank F
      (pderivAnnihilator (RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom)))
    (κ : OpenPartialHomeomorph (RationalPoints F G) (Fin d → F))
    (η : (Fin d → F) → (Fin n → F))
    (h1_src : 1 ∈ κ.source) (hκ_1 : κ 1 = 0) (hκ_symm_0 : κ.symm 0 = 1)
    (hη_0 : η 0 = 0) (hη0_an : AnalyticAt F η 0)
    (hη_fderiv : ∀ w : Fin d → F, fderiv F η 0 w = L.symm (w, 0))
    (hι_κsymm : ∀ᶠ y in 𝓝 (0 : Fin d → F), ∀ i : Fin n, (κ.symm y).ofConv (a i) = η y i)
    (hconj_an : ∀ grp : RationalPoints F G,
      AnalyticAt F (fun x ↦ κ (grp * κ.symm x * grp⁻¹)) 0) :
    ∀ grp : RationalPoints F G,
      LinearMap.det (fderiv F (fun x ↦ κ (grp * κ.symm x * grp⁻¹)) 0 :
        (Fin d → F) →ₗ[F] (Fin d → F)) =
      LinearMap.det
        (Derivation.basePointsAdjointLieEquiv (R := F) (H := G.obj) grp).toLinearMap := by
  intro grp
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] G.obj := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  have hsurj : Function.Surjective π := aeval_surjective_of_adjoin_eq_top ha_gen
  have hL_ann : ∀ w : Fin d → F, L.symm (w, 0) ∈ pderivAnnihilator I := by
    intro w f hf
    have hf0 : f.eval 0 = 0 := by
      rw [← counit_aeval_eq_eval_zero a ha_counit f]
      have : π f = 0 := hf
      change Bialgebra.counitAlgHom F G.obj (π f) = 0
      rw [this, map_zero]
    have hLw := hL (L.symm (w, 0))
    rw [L.apply_symm_apply] at hLw
    have hv_g : ∀ k : Fin r,
        ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 * (L.symm (w, 0)) i = 0 := fun k ↦
      congrArg (fun p : (Fin d → F) × (Fin r → F) ↦ p.2 k) hLw.symm
    exact pderiv_eval_eq_zero_of_mul_span hg0 hh_eval hf0 (hh_mul f hf) hv_g
  let e_ann_lin : (Fin d → F) →ₗ[F] pderivAnnihilator I :=
    { toFun := fun w ↦ ⟨L.symm (w, 0), hL_ann w⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (by
        change L.symm (w₁ + w₂, 0) = L.symm (w₁, 0) + L.symm (w₂, 0)
        rw [← map_add]; congr 1; simp)
      map_smul' := fun c w ↦ Subtype.ext (by
        change L.symm (c • w, 0) = c • L.symm (w, 0)
        rw [← map_smul]; congr 1; simp) }
  have he_ann_inj : Function.Injective e_ann_lin := fun w₁ w₂ h12 ↦ by
    have hL12 : L.symm (w₁, 0) = L.symm (w₂, 0) := congrArg Subtype.val h12
    exact congrArg (fun p : (Fin d → F) × (Fin r → F) ↦ p.1) (L.symm.injective hL12)
  have he_ann_fin : Module.finrank F (Fin d → F) = Module.finrank F (pderivAnnihilator I) := by
    rw [Module.finrank_fin_fun, hd_eq]
  have he_ann_bij : Function.Bijective e_ann_lin :=
    ⟨he_ann_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he_ann_fin).mp he_ann_inj⟩
  let e_ann : (Fin d → F) ≃ₗ[F] pderivAnnihilator I :=
    LinearEquiv.ofBijective e_ann_lin he_ann_bij
  let D_equiv := Derivation.cotangentLinearEquiv (R := F) (A := G.obj) (B := F)
  let E : (Fin d → F) ≃ₗ[F] Derivation F G.obj (Bialgebra.CounitAlgebra F G.obj F) :=
    e_ann.trans (derivationEquivAnnihilator a ha_counit ha_gen).symm
  let Φ_Lie : (Fin d → F) ≃ₗ[F] Module.Dual F (Bialgebra.CotangentSpace F G.obj) :=
    E.trans D_equiv.symm
  let cEquiv := Bialgebra.CounitAlgebra.algEquivSelf F G.obj F
  have hκ_symm_aeval : ∀ (y : Fin d → F) (p : P),
      (κ.symm y).ofConv (π p) = MvPolynomial.eval (fun i ↦ (κ.symm y).ofConv (a i)) p := by
    intro y p
    induction p using MvPolynomial.induction_on with
    | C c =>
        rw [show π (MvPolynomial.C c) = algebraMap F G.obj c from MvPolynomial.aeval_C a c,
          AlgHom.commutes]
        simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, hp]
        rw [show π (MvPolynomial.X i) = a i from MvPolynomial.aeval_X a i]
        simp
  have hE_fderiv : ∀ (w : Fin d → F) (b : G.obj),
      cEquiv (E w b) = fderiv F (fun y ↦ (κ.symm y).ofConv b) 0 w := by
    intro w b
    obtain ⟨p, rfl⟩ := hsurj b
    have hev_b : (fun y ↦ (κ.symm y).ofConv (π p)) =ᶠ[𝓝 0]
        fun y ↦ MvPolynomial.eval (η y) p := by
      filter_upwards [hι_κsymm] with y hy
      rw [hκ_symm_aeval y p, funext hy]
    have hfd_comp : fderiv F (fun y ↦ (κ.symm y).ofConv (π p)) 0 w =
        ∑ i : Fin n, (MvPolynomial.pderiv i p).eval 0 * (L.symm (w, 0)) i := by
      rw [hev_b.fderiv_eq]
      have hp_diff : DifferentiableAt F (fun x : Fin n → F ↦ MvPolynomial.eval x p) (η 0) :=
        (eval_mvPolynomial_analyticAt p (η 0)).differentiableAt
      have hcomp : fderiv F (fun y ↦ MvPolynomial.eval (η y) p) 0 =
          (fderiv F (fun x : Fin n → F ↦ MvPolynomial.eval x p) (η 0)).comp (fderiv F η 0) :=
        fderiv_comp 0 hp_diff hη0_an.differentiableAt
      rw [hcomp, ContinuousLinearMap.comp_apply, hη_0, hη_fderiv w]
      exact eval_mvPolynomial_fderiv_apply p 0 (L.symm (w, 0))
    rw [hfd_comp]
    dsimp only [cEquiv]
    change (Bialgebra.CounitAlgebra.algEquivSelf F G.obj F)
        ((derivationEquivAnnihilator a ha_counit ha_gen).symm (e_ann w) (MvPolynomial.aeval a p)) =
      ∑ i : Fin n, (MvPolynomial.pderiv i p).eval 0 * (e_ann w).1 i
    exact derivationEquivAnnihilator_symm_apply a ha_counit ha_gen (e_ann w) p
  have hκ_symm_an_eval : ∀ (b : G.obj), AnalyticAt F (fun y ↦ (κ.symm y).ofConv b) 0 := by
    intro b
    obtain ⟨p, rfl⟩ := hsurj b
    have hev_b : (fun y ↦ (κ.symm y).ofConv (π p)) =ᶠ[𝓝 0]
        fun y ↦ MvPolynomial.eval (η y) p := by
      filter_upwards [hι_κsymm] with y hy
      rw [hκ_symm_aeval y p, funext hy]
    exact ((eval_mvPolynomial_analyticAt p (η 0)).comp hη0_an).congr hev_b.symm
  let ψ : (Fin d → F) → (Fin d → F) := fun x ↦ κ (grp * κ.symm x * grp⁻¹)
  have hψ_an : AnalyticAt F ψ 0 := hconj_an grp
  have hψ0 : ψ 0 = 0 := by simp [ψ, hκ_symm_0, hκ_1]
  have hψ_conj : ∀ w : Fin d → F,
      Φ_Lie (fderiv F ψ 0 w) = (Derivation.basePointsAdjointLieEquiv grp) (Φ_Lie w) := by
    intro w
    apply D_equiv.injective
    have hD_lhs : D_equiv (Φ_Lie (fderiv F ψ 0 w)) = E (fderiv F ψ 0 w) :=
      D_equiv.apply_symm_apply _
    rw [hD_lhs]
    ext b
    apply cEquiv.injective
    have hLHS : cEquiv (E (fderiv F ψ 0 w) b) =
        fderiv F (fun y ↦ (κ.symm (ψ y)).ofConv b) 0 w := by
      rw [hE_fderiv (fderiv F ψ 0 w) b]
      have hb_diff : DifferentiableAt F (fun y ↦ (κ.symm y).ofConv b) (ψ 0) := by
        rw [hψ0]
        exact (hκ_symm_an_eval b).differentiableAt
      have hcomp : fderiv F (fun y ↦ (κ.symm (ψ y)).ofConv b) 0 =
          (fderiv F (fun y ↦ (κ.symm y).ofConv b) (ψ 0)).comp (fderiv F ψ 0) :=
        fderiv_comp 0 hb_diff hψ_an.differentiableAt
      rw [hcomp, ContinuousLinearMap.comp_apply, hψ0]
    have hRHS_D : D_equiv ((Derivation.basePointsAdjointLieEquiv grp) (Φ_Lie w)) =
        Derivation.adDerivation F (Derivation.pointInCounitAlgebra F grp) (E w) := by
      let φ := Φ_Lie w
      have hφ_eq : D_equiv φ = E w := D_equiv.apply_symm_apply (E w)
      let := Derivation.adjointComodule (R := F) (H := G.obj)
      have h1 : Derivation.tangentScalarExtensionEquiv
          ((1 : F) ⊗ₜ[F] (Derivation.basePointsAdjointLieEquiv grp) φ) =
          D_equiv ((Derivation.basePointsAdjointLieEquiv grp) φ) := by
        rw [Derivation.tangentScalarExtensionEquiv_tmul]
        ext x
        rw [smul_apply, Derivation.mapValue_apply, Algebra.ofId_self]
        change (1 : F) • (D_equiv ((Derivation.basePointsAdjointLieEquiv grp) φ) x) = _
        rw [one_smul]
      have hpt : ∀ z : TensorProduct F F (Module.Dual F (Bialgebra.CotangentSpace F G.obj)),
          (1 : F) ⊗ₜ[F] (TensorProduct.lid F _ z) = z := fun z ↦
        (TensorProduct.lid F (Module.Dual F (Bialgebra.CotangentSpace F G.obj))).injective
          (by rw [TensorProduct.lid_tmul, one_smul])
      have h3 : Derivation.tangentScalarExtensionEquiv ((1 : F) ⊗ₜ[F] φ) = E w := by
        rw [Derivation.tangentScalarExtensionEquiv_tmul, ← hφ_eq]
        ext x
        rw [smul_apply, Derivation.mapValue_apply, Algebra.ofId_self]
        change (1 : F) • (D_equiv φ x) = _
        rw [one_smul]
      let grp_pt : ↑(HopfAlgebra.points (CommAlgCat.of F F)) := grp
      rw [← h1, Derivation.basePointsAdjointLieEquiv_apply, Comodule.basePointsRepresentation_apply,
        Derivation.adjointComodule_endOfPoint_eq_adjointAction (A := CommAlgCat.of F F) grp_pt,
        hpt _]
      exact (Derivation.tangentScalarExtensionEquiv_adjointAction (CommAlgCat.of F F) grp_pt
        ((1 : F) ⊗ₜ[F] φ)).trans (by rw [h3])
    have hev_conj : (fun y ↦ (κ.symm (ψ y)).ofConv b) =ᶠ[𝓝 0]
        fun y ↦ (grp * κ.symm y * grp⁻¹).ofConv b := by
      have hcont_c : ContinuousOn (fun y ↦ grp * κ.symm y * grp⁻¹) κ.target :=
        (continuousOn_const.mul κ.continuousOn_invFun).mul continuousOn_const
      let Oc := κ.target ∩ (fun y ↦ grp * κ.symm y * grp⁻¹) ⁻¹' κ.source
      have hOc_open : IsOpen Oc :=
        ContinuousOn.isOpen_inter_preimage hcont_c κ.open_target κ.open_source
      have h0T : (0 : Fin d → F) ∈ κ.target := by rw [← hκ_1]; exact κ.map_source h1_src
      have hOc_0 : (0 : Fin d → F) ∈ Oc := ⟨h0T, by simpa [hκ_symm_0] using h1_src⟩
      filter_upwards [hOc_open.mem_nhds hOc_0] with y hy
      rw [show ψ y = κ (grp * κ.symm y * grp⁻¹) from rfl, κ.left_inv hy.2]
    let 𝓡₁ := Coalgebra.Repr.arbitrary F b
    have hconv_eq : ∀ y : Fin d → F, (grp * κ.symm y * grp⁻¹).ofConv b =
        ∑ i ∈ 𝓡₁.index,
          (∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
            grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) *
              (κ.symm y).ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j)) *
            grp⁻¹.ofConv (𝓡₁.right i) := by
      intro y
      have h1 : (toConv (grp * κ.symm y * grp⁻¹).ofConv.toLinearMap).ofConv b =
          (toConv (grp * κ.symm y).ofConv.toLinearMap *
            toConv grp⁻¹.ofConv.toLinearMap).ofConv b := by
        rw [← AlgHom.toLinearMap_convMul]
      change (toConv (grp * κ.symm y * grp⁻¹).ofConv.toLinearMap).ofConv b = _
      rw [h1, Coalgebra.Repr.convMul_apply 𝓡₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have h2 : (toConv (grp * κ.symm y).ofConv.toLinearMap).ofConv (𝓡₁.left i) =
          (toConv grp.ofConv.toLinearMap *
            toConv (κ.symm y).ofConv.toLinearMap).ofConv (𝓡₁.left i) := by
        rw [← AlgHom.toLinearMap_convMul]
      change (toConv (grp * κ.symm y).ofConv.toLinearMap).ofConv (𝓡₁.left i) = _
      rw [h2]
      exact Coalgebra.Repr.convMul_apply (Coalgebra.Repr.arbitrary F (𝓡₁.left i))
        (toConv grp.ofConv.toLinearMap) (toConv (κ.symm y).ofConv.toLinearMap)
    have hhas : HasFDerivAt (fun y ↦ (grp * κ.symm y * grp⁻¹).ofConv b)
        (∑ i ∈ 𝓡₁.index,
          (grp⁻¹.ofConv (𝓡₁.right i)) •
            ∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
              grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) •
                fderiv F (fun y ↦ (κ.symm y).ofConv
                  ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j)) 0) 0 := by
      have hfun_eq : (fun y ↦ (grp * κ.symm y * grp⁻¹).ofConv b) =
          fun y ↦ ∑ i ∈ 𝓡₁.index,
            (∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
              grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) *
                (κ.symm y).ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j)) *
              grp⁻¹.ofConv (𝓡₁.right i) := funext hconv_eq
      rw [hfun_eq]
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hinner : HasFDerivAt
          (fun y ↦ ∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
            grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) *
              (κ.symm y).ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j))
          (∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
            grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) •
              fderiv F (fun y ↦ (κ.symm y).ofConv
                ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j)) 0) 0 := by
        refine HasFDerivAt.fun_sum fun j _ ↦ ?_
        simpa only [smul_eq_mul] using
          ((hκ_symm_an_eval _).differentiableAt.hasFDerivAt.const_mul
            (grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j)))
      exact hinner.mul_const (grp⁻¹.ofConv (𝓡₁.right i))
    have hLHS' : fderiv F (fun y ↦ (κ.symm (ψ y)).ofConv b) 0 w =
        ∑ i ∈ 𝓡₁.index,
          (∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
            grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) *
              cEquiv (E w ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j))) *
            grp⁻¹.ofConv (𝓡₁.right i) := by
      rw [hev_conj.fderiv_eq, hhas.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (grp⁻¹.ofConv (𝓡₁.right i))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hE_fderiv w]
    have hRHS' : cEquiv (Derivation.adDerivation F (Derivation.pointInCounitAlgebra F grp)
        (E w) b) =
        ∑ i ∈ 𝓡₁.index,
          (∑ j ∈ (Coalgebra.Repr.arbitrary F (𝓡₁.left i)).index,
            grp.ofConv ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).left j) *
              cEquiv (E w ((Coalgebra.Repr.arbitrary F (𝓡₁.left i)).right j))) *
            grp⁻¹.ofConv (𝓡₁.right i) := by
      rw [Derivation.adDerivation_apply, Coalgebra.Repr.convMul_apply 𝓡₁, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      congr 1
      · let 𝓡₂ := Coalgebra.Repr.arbitrary F (𝓡₁.left i)
        rw [Coalgebra.Repr.convMul_apply 𝓡₂, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        dsimp only [cEquiv]
        change (Bialgebra.CounitAlgebra.algEquivSelf F G.obj F)
            (((Derivation.pointInCounitAlgebra F grp).ofConv) (𝓡₂.left j)) *
            (Bialgebra.CounitAlgebra.algEquivSelf F G.obj F) (E w (𝓡₂.right j)) =
          grp.ofConv (𝓡₂.left j) *
            (Bialgebra.CounitAlgebra.algEquivSelf F G.obj F) (E w (𝓡₂.right j))
        rw [Bialgebra.CounitAlgebra.algEquivSelf_apply, Derivation.pointInCounitAlgebra_apply]
      · dsimp only [cEquiv]
        change (Bialgebra.CounitAlgebra.algEquivSelf F G.obj F)
            (((Derivation.pointInCounitAlgebra (R := F) (H := G.obj) F grp)⁻¹.ofConv)
              (𝓡₁.right i)) =
          grp⁻¹.ofConv (𝓡₁.right i)
        rw [Bialgebra.CounitAlgebra.algEquivSelf_apply,
          ← map_inv (Derivation.pointInCounitAlgebra (R := F) (H := G.obj) F) grp,
          Derivation.pointInCounitAlgebra_apply]
    rw [hLHS, hRHS_D, hLHS', hRHS']
  have hconj_lin : (fderiv F ψ 0 : (Fin d → F) →ₗ[F] (Fin d → F)) =
      Φ_Lie.symm.toLinearMap.comp
        ((Derivation.basePointsAdjointLieEquiv (R := F) (H := G.obj) grp).toLinearMap.comp
          Φ_Lie.toLinearMap) := by
    refine LinearMap.ext fun w ↦ ?_
    have hw := congrArg Φ_Lie.symm (hψ_conj w)
    simpa using hw
  rw [hconj_lin]
  exact LinearMap.det_conj _ Φ_Lie.symm

private lemma smoothChart_analytic_mul {F : Type u} [NontriviallyNormedField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {n d : ℕ}
    (κ : OpenPartialHomeomorph (RationalPoints F G) (Fin d → F))
    (σ : Fin d ↪ Fin n) (ι : RationalPoints F G → (Fin n → F))
    (η : (Fin d → F) → (Fin n → F))
    (μ_coord : (Fin n → F) → (Fin n → F) → (Fin n → F))
    (hκ_eq : ∀ (x : RationalPoints F G) (j : Fin d), κ x j = ι x (σ j))
    (hι_κsymm : ∀ y ∈ κ.target, ι (κ.symm y) = η y)
    (hη_an : ∀ x ∈ κ.target, AnalyticAt F η x)
    (hι_mul : ∀ x y : RationalPoints F G, ι (x * y) = μ_coord (ι x) (ι y))
    (hμ_an : ∀ u₀ v₀ : Fin n → F,
      AnalyticAt F (fun p : (Fin n → F) × (Fin n → F) ↦ μ_coord p.1 p.2) (u₀, v₀))
    (g h : RationalPoints F G) (x y : Fin d → F)
    (hx : x ∈ κ.target) (hy : y ∈ κ.target)
    (hmem : g * κ.symm x * h * κ.symm y ∈ κ.source) :
    AnalyticAt F
      (fun p : (Fin d → F) × (Fin d → F) ↦ κ (g * κ.symm p.1 * h * κ.symm p.2)) (x, y) := by
  let f_alg : (Fin d → F) × (Fin d → F) → Fin d → F :=
    fun p j ↦ (μ_coord (μ_coord (μ_coord (ι g) (η p.1)) (ι h)) (η p.2)) (σ j)
  have hf_an : AnalyticAt F f_alg (x, y) := by
    refine AnalyticAt.pi fun j ↦ ?_
    have hη1 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ η p.1) (x, y) :=
      AnalyticAt.comp (g := η) (f := Prod.fst) (hη_an x hx) analyticAt_fst
    have hη2 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ η p.2) (x, y) :=
      AnalyticAt.comp (g := η) (f := Prod.snd) (hη_an y hy) analyticAt_snd
    have h1 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ μ_coord (ι g) (η p.1)) (x, y) :=
      AnalyticAt.comp (g := fun q : (Fin n → F) × (Fin n → F) ↦ μ_coord q.1 q.2)
        (f := fun p : (Fin d → F) × (Fin d → F) ↦ (ι g, η p.1))
        (hμ_an (ι g) (η x)) (analyticAt_const.prod hη1)
    have h2 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦
        μ_coord (μ_coord (ι g) (η p.1)) (ι h)) (x, y) :=
      AnalyticAt.comp (g := fun q : (Fin n → F) × (Fin n → F) ↦ μ_coord q.1 q.2)
        (f := fun p : (Fin d → F) × (Fin d → F) ↦ (μ_coord (ι g) (η p.1), ι h))
        (hμ_an _ (ι h)) (h1.prod analyticAt_const)
    have h3 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦
        μ_coord (μ_coord (μ_coord (ι g) (η p.1)) (ι h)) (η p.2)) (x, y) :=
      AnalyticAt.comp (g := fun q : (Fin n → F) × (Fin n → F) ↦ μ_coord q.1 q.2)
        (f := fun p : (Fin d → F) × (Fin d → F) ↦ (μ_coord (μ_coord (ι g) (η p.1)) (ι h), η p.2))
        (hμ_an _ (η y)) (h2.prod hη2)
    exact ((ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) (σ j)).analyticAt
      _).comp h3
  have hcont : ContinuousOn (fun p : (Fin d → F) × (Fin d → F) ↦
      g * κ.symm p.1 * h * κ.symm p.2) (κ.target ×ˢ κ.target) := by
    have h1 : ContinuousOn (fun p : (Fin d → F) × (Fin d → F) ↦ κ.symm p.1)
        (κ.target ×ˢ κ.target) :=
      κ.continuousOn_invFun.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have h2 : ContinuousOn (fun p : (Fin d → F) × (Fin d → F) ↦ κ.symm p.2)
        (κ.target ×ˢ κ.target) :=
      κ.continuousOn_invFun.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact (((continuousOn_const.mul h1).mul continuousOn_const).mul h2)
  let O : Set ((Fin d → F) × (Fin d → F)) :=
    (κ.target ×ˢ κ.target) ∩
      (fun p : (Fin d → F) × (Fin d → F) ↦ g * κ.symm p.1 * h * κ.symm p.2) ⁻¹' κ.source
  have hO_open : IsOpen O :=
    ContinuousOn.isOpen_inter_preimage hcont (κ.open_target.prod κ.open_target) κ.open_source
  have hO_nhds : O ∈ 𝓝 (x, y) := hO_open.mem_nhds ⟨Set.mk_mem_prod hx hy, hmem⟩
  refine hf_an.congr ?_
  filter_upwards [hO_nhds] with p hp
  ext j
  change (μ_coord (μ_coord (μ_coord (ι g) (η p.1)) (ι h)) (η p.2)) (σ j) =
    κ (g * κ.symm p.1 * h * κ.symm p.2) j
  rw [hκ_eq, ← hι_κsymm p.1 hp.1.1, ← hι_κsymm p.2 hp.1.2, ← hι_mul, ← hι_mul, ← hι_mul]

private lemma smoothChart_analytic_inv {F : Type u} [NontriviallyNormedField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {n d : ℕ}
    (κ : OpenPartialHomeomorph (RationalPoints F G) (Fin d → F))
    (σ : Fin d ↪ Fin n) (ι : RationalPoints F G → (Fin n → F))
    (η : (Fin d → F) → (Fin n → F))
    (μ_coord : (Fin n → F) → (Fin n → F) → (Fin n → F))
    (inv_coord : (Fin n → F) → (Fin n → F))
    (hκ_eq : ∀ (x : RationalPoints F G) (j : Fin d), κ x j = ι x (σ j))
    (hι_κsymm : ∀ y ∈ κ.target, ι (κ.symm y) = η y)
    (hη_an : ∀ x ∈ κ.target, AnalyticAt F η x)
    (hι_mul : ∀ x y : RationalPoints F G, ι (x * y) = μ_coord (ι x) (ι y))
    (hμ_an : ∀ u₀ v₀ : Fin n → F,
      AnalyticAt F (fun p : (Fin n → F) × (Fin n → F) ↦ μ_coord p.1 p.2) (u₀, v₀))
    (hι_inv : ∀ x : RationalPoints F G, ι (x⁻¹) = inv_coord (ι x))
    (hinv_an : ∀ u₀ : Fin n → F, AnalyticAt F inv_coord u₀)
    (g h : RationalPoints F G) (x : Fin d → F)
    (hx : x ∈ κ.target) (hmem : g * (κ.symm x)⁻¹ * h ∈ κ.source) :
    AnalyticAt F (fun z ↦ κ (g * (κ.symm z)⁻¹ * h)) x := by
  let f_alg : (Fin d → F) → Fin d → F :=
    fun z j ↦ (μ_coord (μ_coord (ι g) (inv_coord (η z))) (ι h)) (σ j)
  have hf_an : AnalyticAt F f_alg x := by
    refine AnalyticAt.pi fun j ↦ ?_
    have h1 : AnalyticAt F (fun z ↦ inv_coord (η z)) x :=
      AnalyticAt.comp (g := inv_coord) (f := η) (hinv_an (η x)) (hη_an x hx)
    have h2 : AnalyticAt F (fun z ↦ μ_coord (ι g) (inv_coord (η z))) x :=
      AnalyticAt.comp (g := fun q : (Fin n → F) × (Fin n → F) ↦ μ_coord q.1 q.2)
        (f := fun z : Fin d → F ↦ (ι g, inv_coord (η z))) (hμ_an (ι g) (inv_coord (η x)))
        (analyticAt_const.prod h1)
    have h3 : AnalyticAt F (fun z ↦ μ_coord (μ_coord (ι g) (inv_coord (η z))) (ι h)) x :=
      AnalyticAt.comp (g := fun q : (Fin n → F) × (Fin n → F) ↦ μ_coord q.1 q.2)
        (f := fun z : Fin d → F ↦ (μ_coord (ι g) (inv_coord (η z)), ι h)) (hμ_an _ (ι h))
        (h2.prod analyticAt_const)
    exact ((ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) (σ j)).analyticAt
      _).comp h3
  have hcont : ContinuousOn (fun z ↦ g * (κ.symm z)⁻¹ * h) κ.target :=
    (continuousOn_const.mul (continuous_inv.comp_continuousOn κ.continuousOn_invFun)).mul
      continuousOn_const
  let O : Set (Fin d → F) := κ.target ∩ (fun z ↦ g * (κ.symm z)⁻¹ * h) ⁻¹' κ.source
  have hO_open : IsOpen O := ContinuousOn.isOpen_inter_preimage hcont κ.open_target κ.open_source
  have hO_nhds : O ∈ 𝓝 x := hO_open.mem_nhds ⟨hx, hmem⟩
  refine hf_an.congr ?_
  filter_upwards [hO_nhds] with z hz
  ext j
  change (μ_coord (μ_coord (ι g) (inv_coord (η z))) (ι h)) (σ j) =
    κ (g * (κ.symm z)⁻¹ * h) j
  rw [hκ_eq, ← hι_κsymm z hz.1, ← hι_inv, ← hι_mul, ← hι_mul]

/-- For any smooth finite-type affine algebraic group `G` over a complete nontrivially normed field
`F`, the topological group `RationalPoints F G` admits a local `F`-analytic coordinate chart `κ`
at the identity `1` into `Fin d → F` (`d = finrank F Lie(G)`) whose group operations are analytic
on chart overlaps and whose conjugation differential at `1` has the same determinant as `Ad(g)`. -/
theorem exists_localAnalyticChart_at_one {F : Type u} [NontriviallyNormedField F] [CompleteSpace F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) (hG : smoothCommHopfAlgProperty F G.obj) :
    let d := Module.finrank F (Module.Dual F (Bialgebra.CotangentSpace F G.obj))
    ∃ κ : OpenPartialHomeomorph (RationalPoints F G) (Fin d → F),
      1 ∈ κ.source ∧
      κ 1 = 0 ∧
      AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ κ (κ.symm p.1 * κ.symm p.2)) (0, 0) ∧
      fderiv F (fun x ↦ κ (κ.symm x * κ.symm 0)) 0 = ContinuousLinearMap.id F (Fin d → F) ∧
      fderiv F (fun y ↦ κ (κ.symm 0 * κ.symm y)) 0 = ContinuousLinearMap.id F (Fin d → F) ∧
      (∀ (g h : RationalPoints F G) (x y : Fin d → F),
        x ∈ κ.target → y ∈ κ.target → g * κ.symm x * h * κ.symm y ∈ κ.source →
        AnalyticAt F
          (fun p : (Fin d → F) × (Fin d → F) ↦ κ (g * κ.symm p.1 * h * κ.symm p.2)) (x, y)) ∧
      (∀ (g h : RationalPoints F G) (x : Fin d → F),
        x ∈ κ.target → g * (κ.symm x)⁻¹ * h ∈ κ.source →
        AnalyticAt F (fun z ↦ κ (g * (κ.symm z)⁻¹ * h)) x) ∧
      (∀ (g h : RationalPoints F G) (x : Fin d → F),
        x ∈ κ.target → g * κ.symm x * h ∈ κ.source →
        AnalyticAt F (fun z ↦ κ (g * κ.symm z * h)) x) ∧
      (∀ g : RationalPoints F G,
        LinearMap.det (fderiv F (fun x ↦ κ (g * κ.symm x * g⁻¹)) 0 :
          (Fin d → F) →ₗ[F] (Fin d → F)) =
        LinearMap.det
          (Derivation.basePointsAdjointLieEquiv (R := F) (H := G.obj) g).toLinearMap) := by
  intro d
  have hsm : Algebra.Smooth F G.obj :=
    (TauCeti.smoothCommHopfAlgProperty_iff (CommHopfAlgCat.of F G.obj)).mp hG
  obtain ⟨n, r, a, g, σ, h, L, _, ha_counit, ha_gen, hgI, hh_eval, hh_mul, hL⟩ :=
    exists_smooth_complete_intersection_equations G hsm
  let P := MvPolynomial (Fin n) F
  let π : P →ₐ[F] G.obj := MvPolynomial.aeval (R := F) a
  let I : Ideal P := RingHom.ker π.toRingHom
  have hsurj : Function.Surjective π := aeval_surjective_of_adjoin_eq_top ha_gen
  let ι : RationalPoints F G → (Fin n → F) := fun x i ↦ x.ofConv (a i)
  have hι_one : ι 1 = 0 := funext fun i ↦ by
    change (1 : RationalPoints F G).ofConv (a i) = 0
    simpa [ι] using ha_counit i
  have hι_aeval : ∀ (x : RationalPoints F G) (p : P),
      x.ofConv (π p) = MvPolynomial.eval (ι x) p := fun x p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
        rw [show π (MvPolynomial.C c) = algebraMap F G.obj c from MvPolynomial.aeval_C a c,
          AlgHom.commutes]
        simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, hp]
        rw [show π (MvPolynomial.X i) = a i from MvPolynomial.aeval_X a i]
        simp [ι]
  have hg0 : ∀ k : Fin r, (g k).eval 0 = 0 := fun k ↦ by
    rw [← counit_aeval_eq_eval_zero a ha_counit (g k), hgI k, map_zero]
  let Φ : (Fin n → F) → (Fin d → F) × (Fin r → F) :=
    fun v ↦ (fun j ↦ v (σ j), fun k ↦ MvPolynomial.eval v (g k))
  have hΦ_zero : Φ 0 = (0, 0) := by
    ext j
    · simp [Φ]
    · simpa [Φ] using hg0 j
  have hΦ_an : AnalyticAt F Φ 0 :=
    ((ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) (σ j)).analyticAt 0).prod
      (AnalyticAt.pi fun k ↦ eval_mvPolynomial_analyticAt (g k) 0)
  let L_clm : (Fin n → F) ≃L[F] (Fin d → F) × (Fin r → F) := L.toContinuousLinearEquiv
  have hΦ_hasFDeriv : HasFDerivAt Φ (L_clm : (Fin n → F) →L[F] (Fin d → F) × (Fin r → F)) 0 := by
    have h1 : HasFDerivAt (fun v : Fin n → F ↦ fun j ↦ v (σ j))
        (ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) (σ j)) 0 :=
      (ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) (σ j)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : Fin n → F ↦ fun k ↦ MvPolynomial.eval v (g k))
        (ContinuousLinearMap.pi fun k ↦
          ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 •
            ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) 0 :=
      hasFDerivAt_pi.mpr fun k ↦ eval_mvPolynomial_hasFDerivAt (g k) 0
    have hprod := h1.prodMk h2
    have hL_eq : (ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) (σ j)).prod
        (ContinuousLinearMap.pi fun k ↦
          ∑ i : Fin n, (MvPolynomial.pderiv i (g k)).eval 0 •
            ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin n ↦ F) i) =
        (L_clm : (Fin n → F) →L[F] (Fin d → F) × (Fin r → F)) := by
      ext v <;> simp [L_clm, hL v, smul_eq_mul]
    rwa [hL_eq] at hprod
  have hΦ_fderiv : fderiv F Φ 0 = (L_clm : (Fin n → F) →L[F] (Fin d → F) × (Fin r → F)) :=
    hΦ_hasFDeriv.fderiv
  let s : Set (Fin n → F) := {v : Fin n → F | MvPolynomial.eval v h ≠ 0}
  have hh_cont : Continuous (fun v : Fin n → F ↦ MvPolynomial.eval v h) :=
    continuous_iff_continuousAt.mpr fun v ↦ (eval_mvPolynomial_analyticAt h v).continuousAt
  have hs_nhds : s ∈ 𝓝 (0 : Fin n → F) := (isOpen_ne_fun hh_cont continuous_const).mem_nhds hh_eval
  obtain ⟨Θ, hΘ_eq, h0_src, hΘ_sub, _, hΘ_symm_an⟩ :=
    hΦ_an.exists_openPartialHomeomorph hΦ_fderiv hs_nhds
  have hΘ_0 : Θ 0 = (0, 0) := by
    have h := congrFun hΘ_eq 0
    simpa [hΦ_zero] using h
  have h0_tgt : ((0 : Fin d → F), (0 : Fin r → F)) ∈ Θ.target := by
    rw [← hΘ_0]; exact Θ.map_source h0_src
  obtain ⟨V, V', hV_open, hV'_open, h0V, h0V', hVV'_sub⟩ :=
    isOpen_prod_iff.mp Θ.open_target 0 0 h0_tgt
  let κ := buildSmoothChart G a g σ h ha_gen hgI hh_mul Θ hΘ_eq hΘ_sub
    hV_open hV'_open h0V' hVV'_sub
  have h1_src : (1 : RationalPoints F G) ∈ κ.source := by
    change ι 1 ∈ Θ.source ∩ Θ ⁻¹' (V ×ˢ V')
    rw [hι_one]
    exact ⟨h0_src, by simpa [Set.mem_preimage, hΘ_0] using Set.mk_mem_prod h0V h0V'⟩
  have hκ_1 : κ 1 = 0 := funext fun j ↦ by
    change (1 : RationalPoints F G).ofConv (a (σ j)) = 0
    exact congrFun hι_one (σ j)
  have hκ_symm_0 : κ.symm 0 = 1 := by rw [← hκ_1]; exact κ.left_inv h1_src
  let η : (Fin d → F) → (Fin n → F) := fun y ↦ Θ.symm (y, 0)
  have hη_0 : η 0 = 0 := by change Θ.symm (0, 0) = 0; rw [← hΘ_0]; exact Θ.left_inv h0_src
  have hι_κsymm : ∀ y ∈ κ.target, ι (κ.symm y) = η y := fun y hy ↦ funext fun i ↦
    buildSmoothChart_eval_symm G a g σ h ha_gen hgI hh_mul Θ hΘ_eq hΘ_sub
      hV_open hV'_open h0V' hVV'_sub hy i
  have hη_an : ∀ x ∈ κ.target, AnalyticAt F η x := fun x hx ↦
    AnalyticAt.comp (g := Θ.symm) (f := fun y ↦ (y, (0 : Fin r → F)))
      (hΘ_symm_an (x, 0) (hVV'_sub (Set.mk_mem_prod hx h0V')))
      (analyticAt_id.prod analyticAt_const)
  have h𝓡 := fun i : Fin n ↦ Coalgebra.Repr.arbitrary F (a i)
  choose pL hpL using fun i : Fin n ↦ fun t : (h𝓡 i).index ↦ hsurj ((h𝓡 i).left t)
  choose pR hpR using fun i : Fin n ↦ fun t : (h𝓡 i).index ↦ hsurj ((h𝓡 i).right t)
  let μ_coord : (Fin n → F) → (Fin n → F) → (Fin n → F) := fun u v i ↦
    ∑ t ∈ (h𝓡 i).index.attach, MvPolynomial.eval u (pL i ⟨t.1, t.2⟩) *
      MvPolynomial.eval v (pR i ⟨t.1, t.2⟩)
  have hι_mul : ∀ x y : RationalPoints F G, ι (x * y) = μ_coord (ι x) (ι y) := fun x y ↦
    funext fun i ↦ by
      have hconv : (toConv (x * y).ofConv.toLinearMap).ofConv (a i) =
          (toConv x.ofConv.toLinearMap * toConv y.ofConv.toLinearMap).ofConv (a i) := by
        rw [← AlgHom.toLinearMap_convMul]
      change (toConv (x * y).ofConv.toLinearMap).ofConv (a i) = _
      rw [hconv, Coalgebra.Repr.convMul_apply (h𝓡 i)]
      dsimp only [μ_coord]
      rw [← Finset.sum_attach (h𝓡 i).index fun t ↦
        (toConv x.ofConv.toLinearMap).ofConv ((h𝓡 i).left t) *
          (toConv y.ofConv.toLinearMap).ofConv ((h𝓡 i).right t)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change x.ofConv ((h𝓡 i).left t.1) * y.ofConv ((h𝓡 i).right t.1) = _
      rw [← hpL i t, ← hpR i t, hι_aeval x, hι_aeval y]
  have hμ_an : ∀ u₀ v₀ : Fin n → F,
      AnalyticAt F (fun p : (Fin n → F) × (Fin n → F) ↦ μ_coord p.1 p.2) (u₀, v₀) := by
    intro u₀ v₀
    refine AnalyticAt.pi fun i ↦ Finset.analyticAt_fun_sum _ fun t _ ↦ ?_
    have hL_an : AnalyticAt F (fun p : (Fin n → F) × (Fin n → F) ↦
        MvPolynomial.eval p.1 (pL i ⟨t.1, t.2⟩)) (u₀, v₀) :=
      AnalyticAt.comp (g := fun u ↦ MvPolynomial.eval u (pL i ⟨t.1, t.2⟩)) (f := Prod.fst)
        (eval_mvPolynomial_analyticAt (pL i ⟨t.1, t.2⟩) u₀) analyticAt_fst
    have hR_an : AnalyticAt F (fun p : (Fin n → F) × (Fin n → F) ↦
        MvPolynomial.eval p.2 (pR i ⟨t.1, t.2⟩)) (u₀, v₀) :=
      AnalyticAt.comp (g := fun v ↦ MvPolynomial.eval v (pR i ⟨t.1, t.2⟩)) (f := Prod.snd)
        (eval_mvPolynomial_analyticAt (pR i ⟨t.1, t.2⟩) v₀) analyticAt_snd
    exact hL_an.mul hR_an
  choose pS hpS using fun i : Fin n ↦ hsurj (HopfAlgebra.antipode F (a i))
  let inv_coord : (Fin n → F) → (Fin n → F) := fun u i ↦ MvPolynomial.eval u (pS i)
  have hι_inv : ∀ x : RationalPoints F G, ι (x⁻¹) = inv_coord (ι x) := fun x ↦ funext fun i ↦ by
    change (x⁻¹).ofConv (a i) = MvPolynomial.eval (ι x) (pS i)
    have hinv : (x⁻¹).ofConv (a i) = x.ofConv (HopfAlgebra.antipode F (a i)) := by simp
    rw [hinv, ← hpS i, hι_aeval x (pS i)]
  have hinv_an : ∀ u₀ : Fin n → F, AnalyticAt F inv_coord u₀ := fun u₀ ↦
    AnalyticAt.pi fun i ↦ eval_mvPolynomial_analyticAt (pS i) u₀
  have hmul_gen := smoothChart_analytic_mul κ σ ι η μ_coord
    (fun _ _ ↦ rfl) hι_κsymm hη_an hι_mul hμ_an
  have hinv_gen := smoothChart_analytic_inv κ σ ι η μ_coord inv_coord
    (fun _ _ ↦ rfl) hι_κsymm hη_an hι_mul hμ_an hι_inv hinv_an
  have hlr_gen : ∀ (g h : RationalPoints F G) (x : Fin d → F),
      x ∈ κ.target → g * κ.symm x * h ∈ κ.source →
      AnalyticAt F (fun z ↦ κ (g * κ.symm z * h)) x := by
    intro g h x hx hmem
    have h0V_tgt : (0 : Fin d → F) ∈ κ.target := by rw [← hκ_1]; exact κ.map_source h1_src
    have hmem' : g * κ.symm x * h * κ.symm 0 ∈ κ.source := by simpa [hκ_symm_0] using hmem
    have han := AnalyticAt.comp
      (g := fun p : (Fin d → F) × (Fin d → F) ↦ κ (g * κ.symm p.1 * h * κ.symm p.2))
      (f := fun z : Fin d → F ↦ (z, (0 : Fin d → F)))
      (hmul_gen g h x 0 hx h0V_tgt hmem') (analyticAt_id.prod analyticAt_const)
    exact han.congr (Filter.Eventually.of_forall fun z ↦ by simp [hκ_symm_0])
  have hm00 : AnalyticAt F
      (fun p : (Fin d → F) × (Fin d → F) ↦ κ (κ.symm p.1 * κ.symm p.2)) (0, 0) := by
    have hmem : 1 * κ.symm 0 * 1 * κ.symm 0 ∈ κ.source := by simpa [hκ_symm_0] using h1_src
    exact (hmul_gen 1 1 0 0 h0V h0V hmem).congr
      (Filter.Eventually.of_forall fun p ↦ by simp)
  have hdx : fderiv F (fun x ↦ κ (κ.symm x * κ.symm 0)) 0 =
      ContinuousLinearMap.id F (Fin d → F) := by
    have hev : (fun x ↦ κ (κ.symm x * κ.symm 0)) =ᶠ[𝓝 0] id := by
      filter_upwards [hV_open.mem_nhds h0V] with x hx
      rw [hκ_symm_0, mul_one]
      exact κ.right_inv hx
    rw [hev.fderiv_eq, fderiv_id]
  have hdy : fderiv F (fun y ↦ κ (κ.symm 0 * κ.symm y)) 0 =
      ContinuousLinearMap.id F (Fin d → F) := by
    have hev : (fun y ↦ κ (κ.symm 0 * κ.symm y)) =ᶠ[𝓝 0] id := by
      filter_upwards [hV_open.mem_nhds h0V] with y hy
      rw [hκ_symm_0, one_mul]
      exact κ.right_inv hy
    rw [hev.fderiv_eq, fderiv_id]
  have hη0_an : AnalyticAt F η 0 := hη_an 0 h0V
  have hη_fderiv : ∀ w : Fin d → F, fderiv F η 0 w = L.symm (w, 0) := by
    intro w
    have hcomp_ev : Φ ∘ η =ᶠ[𝓝 (0 : Fin d → F)] fun y ↦ (y, (0 : Fin r → F)) := by
      filter_upwards [hV_open.mem_nhds h0V] with y hy
      have hv_tgt : (y, (0 : Fin r → F)) ∈ Θ.target := hVV'_sub (Set.mk_mem_prod hy h0V')
      change Φ (Θ.symm (y, 0)) = (y, 0)
      rw [← congrFun hΘ_eq (Θ.symm (y, 0))]
      exact Θ.right_inv hv_tgt
    have hf_comp : fderiv F (Φ ∘ η) 0 =
        ContinuousLinearMap.inl F (Fin d → F) (Fin r → F) := by
      rw [hcomp_ev.fderiv_eq]
      exact (ContinuousLinearMap.inl F (Fin d → F) (Fin r → F)).fderiv
    have hΦ_diff : DifferentiableAt F Φ (η 0) := by rw [hη_0]; exact hΦ_an.differentiableAt
    have hchain : (fderiv F Φ (η 0)).comp (fderiv F η 0) =
        ContinuousLinearMap.inl F (Fin d → F) (Fin r → F) := by
      rw [← fderiv_comp 0 hΦ_diff hη0_an.differentiableAt]
      exact hf_comp
    have hw1 : L (fderiv F η 0 w) = (w, 0) := by
      have hw0 := congrArg (fun T : (Fin d → F) →L[F] (Fin d → F) × (Fin r → F) ↦ T w) hchain
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hw0
      rw [hη_0, hΦ_fderiv] at hw0
      exact hw0
    exact (L.eq_symm_apply).mpr hw1
  have hd_eq : d = Module.finrank F (pderivAnnihilator I) :=
    ((Derivation.cotangentLinearEquiv (R := F) (A := G.obj) (B := F)).trans
      (derivationEquivAnnihilator a ha_counit ha_gen)).finrank_eq
  have hι_ev : ∀ᶠ y in 𝓝 (0 : Fin d → F), ∀ i : Fin n, (κ.symm y).ofConv (a i) = η y i := by
    filter_upwards [hV_open.mem_nhds h0V] with y hy i
    exact congrFun (hι_κsymm y hy) i
  have hconj_an : ∀ grp : RationalPoints F G,
      AnalyticAt F (fun x ↦ κ (grp * κ.symm x * grp⁻¹)) 0 := fun grp ↦
    hlr_gen grp grp⁻¹ 0 h0V (by simpa [hκ_symm_0] using h1_src)
  exact ⟨κ, h1_src, hκ_1, hm00, hdx, hdy, hmul_gen, hinv_gen, hlr_gen,
    smoothChart_det_conj G a g σ h L ha_counit ha_gen hgI hg0 hh_eval hh_mul hL hd_eq
      κ η h1_src hκ_1 hκ_symm_0 hη_0 hη0_an hη_fderiv hι_ev hconj_an⟩

end LocalAnalyticChart

section AdjointDeterminant

/-- If every group-like element of `G.obj` is `1`, then for every `F`-rational point
`g : RationalPoints F G`, the adjoint Lie automorphism `basePointsAdjointLieEquiv g` has
determinant `1`. -/
theorem det_basePointsAdjointLieEquiv_eq_one_of_forall_groupLike
    {F : Type u} [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hgl : ∀ x : GroupLike F G.obj, x = 1) (g : RationalPoints F G) :
    LinearMap.det
      (Derivation.basePointsAdjointLieEquiv (R := F) (H := G.obj) g).toLinearMap = 1 := by
  classical
  let _instComod : Comodule F G.obj (Module.Dual F (Bialgebra.CotangentSpace F G.obj)) :=
    Derivation.adjointComodule
  let M := Module.Dual F (Bialgebra.CotangentSpace F G.obj)
  let b := Module.Basis.ofVectorSpace F M
  have hm := Comodule.toMatrix_endOfPoint (R := F) (C := G.obj) (A := F) b g.ofConv
  have hdet_gl : IsGroupLikeElem F (Comodule.coefficientMatrix (R := F) (C := G.obj) b).det :=
    Comodule.isGroupLikeElem_det_coefficientMatrix b
  have hgl_one : (Comodule.coefficientMatrix (R := F) (C := G.obj) b).det = 1 :=
    congrArg GroupLike.val (hgl (GroupLike.mk _ hdet_gl))
  have hmap_eq : b.map (TensorProduct.lid F M).symm = b.baseChange F := by
    ext i
    simp [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  have hmat : LinearMap.toMatrix b b
      (Derivation.basePointsAdjointLieEquiv (R := F) (H := G.obj) g).toLinearMap =
      (Comodule.coefficientMatrix (R := F) (C := G.obj) b).map g.ofConv := by
    ext i j
    have hij := congrArg (fun M' ↦ M' i j) hm
    rw [Matrix.map_apply] at hij
    rw [Matrix.map_apply, ← hij]
    simp only [LinearMap.toMatrix_apply, Derivation.basePointsAdjointLieEquiv_toLinearMap]
    have hL : ((Comodule.basePointsRepresentation (H := G.obj) M) g) (b j) =
        (TensorProduct.lid F M) ((Comodule.endOfPoint (H := G.obj) M g.ofConv) (1 ⊗ₜ[F] b j)) :=
      Comodule.basePointsRepresentation_apply (H := G.obj) g (b j)
    rw [hL, ← hmap_eq, Module.Basis.map_repr]
    simp
  rw [← LinearMap.det_toMatrix b, hmat]
  change (RingHom.mapMatrix (g.ofConv : G.obj →+* F)
    (Comodule.coefficientMatrix (R := F) (C := G.obj) b)).det = 1
  rw [← RingHom.map_det, hgl_one, map_one]

private lemma det_adjointPointRepresentation_of_forall_groupLike
    {F : Type u} [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hgl : ∀ x : GroupLike F G.obj, x = 1)
    (A : CommAlgCat.{u, u} F) (g : ↑(HopfAlgebra.points (R := F) (H := G.obj) A)) :
    LinearMap.det
      (((ConcreteCategory.hom
        ((Derivation.adjointPointRepresentation (R := F) (H := G.obj)).action A)) g :
          LinearMap.GeneralLinearGroup A _) :
        TensorProduct F A (Module.Dual F (Bialgebra.CotangentSpace F G.obj)) →ₗ[A]
          TensorProduct F A (Module.Dual F (Bialgebra.CotangentSpace F G.obj))) = 1 := by
  classical
  let _instComod : Comodule F G.obj (Module.Dual F (Bialgebra.CotangentSpace F G.obj)) :=
    Derivation.adjointComodule
  let M := Module.Dual F (Bialgebra.CotangentSpace F G.obj)
  let b := Module.Basis.ofVectorSpace F M
  have hlin :
      (((ConcreteCategory.hom
        ((Derivation.adjointPointRepresentation (R := F) (H := G.obj)).action A)) g :
          LinearMap.GeneralLinearGroup A _) :
        TensorProduct F A M →ₗ[A] TensorProduct F A M) =
      Comodule.endOfPoint (R := F) (H := G.obj) (A := A) M g.ofConv := by
    refine LinearMap.ext fun x ↦ ?_
    rw [Derivation.adjointPointRepresentation_action A g]
    exact (Derivation.adjointComodule_endOfPoint_eq_adjointAction (R := F) (H := G.obj) A g x).symm
  rw [hlin]
  have hm := Comodule.toMatrix_endOfPoint (R := F) (C := G.obj) (A := A) b g.ofConv
  have hdet_gl : IsGroupLikeElem F (Comodule.coefficientMatrix (R := F) (C := G.obj) b).det :=
    Comodule.isGroupLikeElem_det_coefficientMatrix b
  have hgl_one : (Comodule.coefficientMatrix (R := F) (C := G.obj) b).det = 1 :=
    congrArg GroupLike.val (hgl (GroupLike.mk _ hdet_gl))
  rw [← LinearMap.det_toMatrix (b.baseChange A), hm]
  change (RingHom.mapMatrix (g.ofConv : G.obj →+* A)
    (Comodule.coefficientMatrix (R := F) (C := G.obj) b)).det = 1
  rw [← RingHom.map_det, hgl_one, map_one]

/-- For any connected semisimple finite-type affine algebraic group `G` over a field `F`, the
adjoint Lie automorphism `basePointsAdjointLieEquiv g` of every `F`-rational point
`g : RationalPoints F G` has determinant `1`. -/
theorem det_basePointsAdjointLieEquiv_eq_one
    {F : Type u} [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G) (g : RationalPoints F G) :
    LinearMap.det
      (Derivation.basePointsAdjointLieEquiv (R := F) (H := G.obj) g).toLinearMap = 1 :=
  det_basePointsAdjointLieEquiv_eq_one_of_forall_groupLike G
    (semisimple_groupLike_eq_one F G hG) g

/-- For any connected semisimple finite-type affine algebraic group `G` over a field `F`, every
`A`-point `g ∈ G(A)` acts with determinant `1` in the adjoint point representation on
`A ⊗_F Lie(G)`. -/
theorem det_adjointPointRepresentation_eq_one
    {F : Type u} [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (A : CommAlgCat.{u, u} F) (g : ↑(HopfAlgebra.points (R := F) (H := G.obj) A)) :
    LinearMap.det
      (((ConcreteCategory.hom
        ((Derivation.adjointPointRepresentation (R := F) (H := G.obj)).action A)) g :
          LinearMap.GeneralLinearGroup A _) :
        TensorProduct F A (Module.Dual F (Bialgebra.CotangentSpace F G.obj)) →ₗ[A]
          TensorProduct F A (Module.Dual F (Bialgebra.CotangentSpace F G.obj))) = 1 :=
  det_adjointPointRepresentation_of_forall_groupLike G
    (semisimple_groupLike_eq_one F G hG) A g

/-- Non-vacuity witness: `SL₂` over any field `F` satisfies the hypotheses of
`det_basePointsAdjointLieEquiv_eq_one`. -/
private example (F : Type u) [Field F]
    (g : RationalPoints F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) :
    LinearMap.det
      (Derivation.basePointsAdjointLieEquiv (R := F)
        (H := (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)).obj)
        g).toLinearMap = 1 :=
  det_basePointsAdjointLieEquiv_eq_one
    (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
    (semisimpleCommHopfAlgProperty_sl2 F) g

end AdjointDeterminant

end PaperLib.RepresentationTheory.SemisimpleLocal
