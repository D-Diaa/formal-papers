/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicVectorHaar
public import PaperLib.NumberTheory.Automorphic.RankinSelbergConvolution.MirabolicSubgroup

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.Module.ZLattice.ChangeOfVariables
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Mirabolic Coset Unfolding, $n$-Variable Adelic Fourier Transform, and Vector Poisson Summation

Building on `PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicVectorHaar`, for a
global number field $F$ and rank $n$ this module establishes under standard Lean axioms:

1. **Mirabolic and Center-Mirabolic Right-Coset Unfolding**:
   Canonical right-coset bijections $P_n(F) \backslash \mathrm{GL}_n(F) \simeq F^n \setminus \{0\}$
   (`mirabolicBottomRightCosetEquiv`), $(Z_n(F) \sqcup P_n(F)) \backslash \mathrm{GL}_n(F) \simeq
   \mathbb{P}(F^n)$ (`centerMirabolicBottomRightCosetEquiv`), and
   $((Z_n(F) \sqcup P_n(F)) \backslash \mathrm{GL}_n(F)) \times F^\times \simeq F^n \setminus \{0\}$
   (`centerMirabolicUnitsEquivNonzeroVec`), together with exact `tsum` unfoldings
   (`tsum_mirabolicBottom_cosets`, `tsum_centerMirabolicBottom_units`).
2. **$n$-Variable Adelic Fourier Transform and Vector Poisson Summation**:
   `vecArchFourierCLM`, `vecAdelicFourier`, `vecAdelicFourier_glAct`,
   `summable_norm_adelicFactorizedVec`, `adelic_vec_poisson_summation_one`, and full
   $\mathrm{GL}_n(\mathbb{A}_F) \times \mathbb{A}_F^\times$-twisted vector Poisson summation
   `adelic_vec_poisson_summation`.
3. **Concrete Nonnegative Unramified Witness Away from Zero**:
   `archShiftedBumpVec` and `archShiftedBumpVec_spec` exhibiting $\Phi$ ($n \ge 1$) with
   $\Phi(0) = 0$, $\Phi \ge 0$, $\Phi_{\mathrm{fin}} = \mathbf{1}_{\widehat{\mathcal{O}}_F^n}$, and
   $\widehat{\Phi}(0) > 0$.
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module
  NumberField NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
  Set Topology TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform Matrix MatrixGroups
  NNReal Real RealInnerProductSpace SchwartzMap nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

/-- Classical `Fintype` instance on real infinite places of `F`. -/
noncomputable local instance instFintypeIsRealASP {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `F`. -/
noncomputable local instance instFintypeIsComplexASP {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Mirabolic and Center-Mirabolic Right-Coset Unfolding -/

section MirabolicCosetUnfolding

private lemma exists_vecMul_stdBottomRow {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    {ξ : Fin n → F} (hξ : ξ ≠ 0) :
    ∃ γ : GL (Fin n) F, Matrix.vecMul (stdBottomRow n F) γ.val = ξ := by
  let eIdx := finCongr (Nat.sub_add_cancel hn)
  have hv_ne : ξ ∘ eIdx ≠ 0 := fun h0 ↦ hξ <| funext fun j ↦ by
    simpa using congrFun h0 (eIdx.symm j)
  obtain ⟨g₀, hg₀⟩ := RankinSelbergConvolution.Mirabolic.exists_bottomRow_eq (n := n - 1) hv_ne
  refine ⟨Units.map (Matrix.reindexAlgEquiv F F eIdx).toMonoidHom g₀, funext fun j ↦ ?_⟩
  rw [← show RankinSelbergConvolution.Mirabolic.bottomRow g₀ (eIdx.symm j) = ξ j by
    simpa [Function.comp_apply] using congrFun hg₀ (eIdx.symm j),
    RankinSelbergConvolution.Mirabolic.bottomRow_eq_vecMul_stdBottomVec]
  change (∑ k : Fin n, stdBottomRow n F k * g₀.val (eIdx.symm k) (eIdx.symm j)) = _
  rw [← eIdx.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.symm_apply_apply, stdBottomRow_apply,
    RankinSelbergConvolution.Mirabolic.stdBottomVec_apply]
  have hiff : (eIdx i).1 + 1 = n ↔ i = Fin.last (n - 1) := by
    rw [Fin.ext_iff]
    change i.1 + 1 = n ↔ i.1 = n - 1
    omega
  by_cases hi : i = Fin.last (n - 1)
  · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
  · rw [ite_eq_right (mt hiff.mp hi), ite_eq_right hi]

private lemma vecMul_stdBottomRow_eq_iff {n : ℕ} {R : Type*} [CommRing R] {g₁ g₂ : GL (Fin n) R} :
    Matrix.vecMul (stdBottomRow n R) g₁.val = Matrix.vecMul (stdBottomRow n R) g₂.val ↔
      g₁ * g₂⁻¹ ∈ mirabolicBottomSubgroup n R := by
  change _ ↔ Matrix.vecMul (stdBottomRow n R) (g₁.val * (g₂⁻¹).val) = stdBottomRow n R
  rw [← Matrix.vecMul_vecMul]
  exact ⟨fun heq ↦ by rw [heq, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one],
    fun hmem ↦ by
      have hm := congrArg (fun u ↦ Matrix.vecMul u g₂.val) hmem
      rwa [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] at hm⟩

/-- Canonical right-coset bijection
$P_n(F) \backslash \mathrm{GL}_n(F) \xrightarrow{\sim} F^n \setminus \{0\}$ for $n \ge 1$. -/
def mirabolicBottomRightCosetEquiv {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] :
    AutomorphicForm.RightCosetQuotient (mirabolicBottomSubgroup n F) ≃
      {ξ : Fin n → F // ξ ≠ 0} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun γ ↦ ⟨Matrix.vecMul (stdBottomRow n F) γ.val, vecMul_stdBottomRow_ne_zero hn γ⟩)
      fun _ _ hrel ↦ Subtype.ext <|
        (vecMul_stdBottomRow_eq_iff.mpr (QuotientGroup.rightRel_apply.mp hrel)).symm)
    ⟨Quotient.ind₂ fun _ _ heq ↦ Quotient.sound <| QuotientGroup.rightRel_apply.mpr <|
        vecMul_stdBottomRow_eq_iff.mp (congrArg Subtype.val heq).symm,
      fun ⟨_, hξ⟩ ↦ by
        obtain ⟨γ, hγ⟩ := exists_vecMul_stdBottomRow hn hξ
        exact ⟨Quotient.mk _ γ, Subtype.ext hγ⟩⟩

/-- Evaluation of `mirabolicBottomRightCosetEquiv` on a right-coset representative `γ`. -/
@[simp]
theorem mirabolicBottomRightCosetEquiv_mk {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (γ : GL (Fin n) F) :
    (mirabolicBottomRightCosetEquiv hn F (Quotient.mk _ γ)).1 =
      Matrix.vecMul (stdBottomRow n F) γ.val := by
  unfold mirabolicBottomRightCosetEquiv
  rfl

private lemma mem_centerMirabolicBottom_iff {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    {g : GL (Fin n) F} :
    g ∈ centerMirabolicBottomSubgroup n F ↔
      ∃ c : Fˣ, Matrix.vecMul (stdBottomRow n F) g.val = (c : F) • stdBottomRow n F := by
  rw [centerMirabolicBottomSubgroup_def]
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let S : Subgroup (GL (Fin n) F) :=
      { carrier := {q | ∃ c : Fˣ,
          Matrix.vecMul (stdBottomRow n F) q.val = (c : F) • stdBottomRow n F}
        one_mem' := ⟨1, by simp⟩
        mul_mem' := fun {q₁ q₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ * c₂, by
          change Matrix.vecMul _ (q₁.val * q₂.val) = _
          rw [← Matrix.vecMul_vecMul, hc₁, Matrix.smul_vecMul, hc₂, smul_smul, Units.val_mul]⟩
        inv_mem' := fun {q} ⟨c, hc⟩ ↦ ⟨c⁻¹, by
          have h1 : stdBottomRow n F =
              ((c⁻¹ : Fˣ) : F) • Matrix.vecMul (stdBottomRow n F) q.val := by
            rw [hc, smul_smul, Units.inv_mul, one_smul]
          calc Matrix.vecMul (stdBottomRow n F) (q⁻¹).val
              = Matrix.vecMul (((c⁻¹ : Fˣ) : F) • Matrix.vecMul (stdBottomRow n F) q.val)
                  (q⁻¹).val := by rw [← h1]
            _ = ((c⁻¹ : Fˣ) : F) • stdBottomRow n F := by
                  rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]⟩ }
    have hle₁ : Subgroup.center (GL (Fin n) F) ≤ S := fun z hz ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨c, rfl⟩ := hz
      exact ⟨c, vecMul_scalar_eq (stdBottomRow (m + 1) F) (c : F)⟩
    have hle₂ : mirabolicBottomSubgroup n F ≤ S := fun p hp ↦
      ⟨1, by rw [Units.val_one, one_smul, show Matrix.vecMul _ p.val = _ from hp]⟩
    have hle : Subgroup.center (GL (Fin n) F) ⊔ mirabolicBottomSubgroup n F ≤ S :=
      sup_le hle₁ hle₂
    exact hle hg
  · let z := Matrix.GeneralLinearGroup.scalar (Fin n) c
    have hz : z ∈ Subgroup.center (GL (Fin n) F) := Subgroup.mem_center_iff.mpr fun h ↦
      Units.ext <| Matrix.ext fun i j ↦ by
        change (h.val * Matrix.scalar (Fin n) (c : F)) i j =
          (Matrix.scalar (Fin n) (c : F) * h.val) i j
        simp [mul_comm]
    have hp : z⁻¹ * g ∈ mirabolicBottomSubgroup n F := by
      change Matrix.vecMul (stdBottomRow n F) ((z⁻¹).val * g.val) = stdBottomRow n F
      have hzi : (z⁻¹).val = Matrix.scalar (Fin n) ((c⁻¹ : Fˣ) : F) := by
        change ((Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹).val = _
        rw [← map_inv]
        rfl
      rw [← Matrix.vecMul_vecMul, hzi, vecMul_scalar_eq, Matrix.smul_vecMul, hc, smul_smul,
        Units.inv_mul, one_smul]
    simpa only [mul_inv_cancel_left] using Subgroup.mul_mem_sup hz hp

/-- Canonical right-coset bijection
$(Z_n(F) \sqcup P_n(F)) \backslash \mathrm{GL}_n(F) \xrightarrow{\sim} \mathbb{P}(F^n)$
for $n \ge 1$. -/
def centerMirabolicBottomRightCosetEquiv {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] :
    AutomorphicForm.RightCosetQuotient (centerMirabolicBottomSubgroup n F) ≃
      Projectivization F (Fin n → F) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun γ ↦ Projectivization.mk F (Matrix.vecMul (stdBottomRow n F) γ.val)
        (vecMul_stdBottomRow_ne_zero hn γ))
      fun γ₁ γ₂ hrel ↦ by
        rw [Projectivization.mk_eq_mk_iff]
        obtain ⟨c, hc⟩ := (mem_centerMirabolicBottom_iff hn).mp
          (QuotientGroup.rightRel_apply.mp hrel)
        have hmul := congrArg (fun u ↦ Matrix.vecMul u γ₁.val) hc
        change Matrix.vecMul (Matrix.vecMul (stdBottomRow n F) (γ₂.val * (γ₁⁻¹).val)) γ₁.val =
          Matrix.vecMul ((c : F) • stdBottomRow n F) γ₁.val at hmul
        rw [Matrix.vecMul_vecMul, mul_assoc, Units.inv_mul, mul_one, Matrix.smul_vecMul] at hmul
        exact ⟨c⁻¹, by rw [Units.smul_def, hmul, smul_smul, Units.inv_mul, one_smul]⟩)
    ⟨Quotient.ind₂ fun γ₁ γ₂ heq ↦ Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
        dsimp only [Quotient.lift_mk] at heq
        rw [Projectivization.mk_eq_mk_iff] at heq
        obtain ⟨c, hc⟩ := heq
        refine (mem_centerMirabolicBottom_iff hn).mpr ⟨c⁻¹, ?_⟩
        change Matrix.vecMul (stdBottomRow n F) (γ₂.val * (γ₁⁻¹).val) = _
        rw [← Matrix.vecMul_vecMul, show Matrix.vecMul (stdBottomRow n F) γ₂.val =
            ((c⁻¹ : Fˣ) : F) • Matrix.vecMul (stdBottomRow n F) γ₁.val by
          rw [← hc, Units.smul_def, smul_smul, Units.inv_mul, one_smul],
          Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one],
      fun p ↦ Projectivization.ind (fun _ hξ ↦ by
        obtain ⟨γ, hγ⟩ := exists_vecMul_stdBottomRow hn hξ
        refine ⟨Quotient.mk _ γ, ?_⟩
        dsimp only [Quotient.lift_mk]
        congr 1) p⟩

/-- Evaluation of `centerMirabolicBottomRightCosetEquiv` on a right-coset representative `γ`. -/
@[simp]
theorem centerMirabolicBottomRightCosetEquiv_mk {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (γ : GL (Fin n) F) :
    centerMirabolicBottomRightCosetEquiv hn F (Quotient.mk _ γ) =
      Projectivization.mk F (Matrix.vecMul (stdBottomRow n F) γ.val)
        (vecMul_stdBottomRow_ne_zero hn γ) := by
  unfold centerMirabolicBottomRightCosetEquiv
  rfl

/-- Two-stage bijection
$((Z_n(F) \sqcup P_n(F)) \backslash \mathrm{GL}_n(F)) \times F^\times \xrightarrow{\sim}
F^n \setminus \{0\}$ sending $(p, a)$ to $a \cdot (e_n \, p.\mathrm{out})$. -/
def centerMirabolicUnitsEquivNonzeroVec {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] :
    AutomorphicForm.RightCosetQuotient (centerMirabolicBottomSubgroup n F) × Fˣ ≃
      {ξ : Fin n → F // ξ ≠ 0} :=
  Equiv.ofBijective
    (fun pa ↦ ⟨(pa.2 : F) • Matrix.vecMul (stdBottomRow n F) pa.1.out.val, fun h0 ↦
      (vecMul_stdBottomRow_ne_zero hn pa.1.out) ((smul_eq_zero.mp h0).resolve_left pa.2.ne_zero)⟩)
    ⟨fun ⟨p₁, a₁⟩ ⟨p₂, a₂⟩ heq ↦ by
        have hval : (a₁ : F) • Matrix.vecMul (stdBottomRow n F) p₁.out.val =
            (a₂ : F) • Matrix.vecMul (stdBottomRow n F) p₂.out.val := congrArg Subtype.val heq
        have hp : p₁ = p₂ := by
          apply (centerMirabolicBottomRightCosetEquiv hn F).injective
          conv_lhs => rw [← Quotient.out_eq p₁]
          conv_rhs => rw [← Quotient.out_eq p₂]
          rw [centerMirabolicBottomRightCosetEquiv_mk, centerMirabolicBottomRightCosetEquiv_mk,
            Projectivization.mk_eq_mk_iff]
          exact ⟨a₁⁻¹ * a₂, by
            rw [Units.smul_def, Units.val_mul, mul_smul, ← hval, ← mul_smul, Units.inv_mul,
              one_smul]⟩
        subst hp
        have hex : ∃ j : Fin n, Matrix.vecMul (stdBottomRow n F) p₁.out.val j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact vecMul_stdBottomRow_ne_zero hn p₁.out (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hcj := congrFun hval j
        simp only [Pi.smul_apply, smul_eq_mul] at hcj
        exact Prod.ext rfl (Units.ext (mul_right_cancel₀ hj hcj)),
      fun ⟨ξ, hξ⟩ ↦ by
        let p := (centerMirabolicBottomRightCosetEquiv hn F).symm (Projectivization.mk F ξ hξ)
        have hout : centerMirabolicBottomRightCosetEquiv hn F (Quotient.mk _ p.out) =
            Projectivization.mk F ξ hξ := by
          rw [Quotient.out_eq p]
          exact (centerMirabolicBottomRightCosetEquiv hn F).apply_symm_apply _
        rw [centerMirabolicBottomRightCosetEquiv_mk, Projectivization.mk_eq_mk_iff] at hout
        obtain ⟨c, hc⟩ := hout
        refine ⟨(p, c⁻¹), Subtype.ext ?_⟩
        change ((c⁻¹ : Fˣ) : F) • Matrix.vecMul (stdBottomRow n F) p.out.val = ξ
        rw [← hc, Units.smul_def, smul_smul, Units.inv_mul, one_smul]⟩

private lemma vecMul_stdBottomRow_rationalGLHom {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Matrix.vecMul (stdBottomRow n (AdeleRing (𝓞 F) F))
        ((AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g).val) =
      Matrix.vecMul (ratAdelicVec F (Matrix.vecMul (stdBottomRow n F) γ.val)) g.val := by
  change Matrix.vecMul (stdBottomRow n (AdeleRing (𝓞 F) F))
      ((AutomorphicForm.rationalGLHom (𝓞 F) F n γ).val * g.val) = _
  rw [← Matrix.vecMul_vecMul]
  congr 1
  funext j
  change (∑ i : Fin n, stdBottomRow n (AdeleRing (𝓞 F) F) i *
      algebraMap F (AdeleRing (𝓞 F) F) (γ.val i j)) =
    algebraMap F (AdeleRing (𝓞 F) F) (∑ i : Fin n, stdBottomRow n F i * γ.val i j)
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  congr 1
  rw [stdBottomRow_apply, stdBottomRow_apply]
  split_ifs
  · exact (map_one _).symm
  · exact (map_zero _).symm

/-- Mirabolic right-coset summation unfolding over $P_n(F) \backslash \mathrm{GL}_n(F)$. -/
theorem tsum_mirabolicBottom_cosets {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ)
    (a : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (∑' c : AutomorphicForm.RightCosetQuotient (mirabolicBottomSubgroup n F),
        Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) *
          Matrix.vecMul (stdBottomRow n (AdeleRing (𝓞 F) F))
            ((AutomorphicForm.rationalGLHom (𝓞 F) F n c.out * g).val) j)) =
      ∑' ξ : {v : Fin n → F // v ≠ 0},
        Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) *
          Matrix.vecMul (ratAdelicVec F ξ.1) g.val j) := by
  rw [← (mirabolicBottomRightCosetEquiv hn F).tsum_eq]
  refine tsum_congr fun c ↦ ?_
  have hout : (mirabolicBottomRightCosetEquiv hn F c).1 =
      Matrix.vecMul (stdBottomRow n F) c.out.val := by
    conv_lhs => rw [← Quotient.out_eq c]
    exact mirabolicBottomRightCosetEquiv_mk hn c.out
  rw [hout, vecMul_stdBottomRow_rationalGLHom]

/-- Two-stage center-mirabolic right-coset unfolding over
$(Z_n(F) \sqcup P_n(F)) \backslash \mathrm{GL}_n(F)$ and $F^\times$. -/
theorem tsum_centerMirabolicBottom_units {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (hsum : Summable fun ξ : {v : Fin n → F // v ≠ 0} ↦
      ‖Φ (Matrix.vecMul (ratAdelicVec F ξ.1) g.val)‖) :
    (∑' p : AutomorphicForm.RightCosetQuotient (centerMirabolicBottomSubgroup n F),
      ∑' a : Fˣ,
        Φ (fun j ↦ algebraMap F (AdeleRing (𝓞 F) F) (a : F) *
          Matrix.vecMul (stdBottomRow n (AdeleRing (𝓞 F) F))
            ((AutomorphicForm.rationalGLHom (𝓞 F) F n p.out * g).val) j)) =
      ∑' ξ : {v : Fin n → F // v ≠ 0}, Φ (Matrix.vecMul (ratAdelicVec F ξ.1) g.val) := by
  let fProd : AutomorphicForm.RightCosetQuotient (centerMirabolicBottomSubgroup n F) × Fˣ → ℂ :=
    fun pa ↦ Φ (Matrix.vecMul (ratAdelicVec F (centerMirabolicUnitsEquivNonzeroVec hn F pa).1)
      g.val)
  have hsum_prod : Summable fProd :=
    ((centerMirabolicUnitsEquivNonzeroVec hn F).summable_iff.mpr hsum).of_norm
  rw [← (centerMirabolicUnitsEquivNonzeroVec hn F).tsum_eq
      (fun ξ : {v : Fin n → F // v ≠ 0} ↦ Φ (Matrix.vecMul (ratAdelicVec F ξ.1) g.val)),
    show (∑' pa, fProd pa) = ∑' p, ∑' a, fProd (p, a) from hsum_prod.tsum_prod]
  refine tsum_congr fun p ↦ tsum_congr fun a ↦ ?_
  dsimp only [fProd]
  rw [vecMul_stdBottomRow_rationalGLHom]
  have hsmul : ratAdelicVec F (centerMirabolicUnitsEquivNonzeroVec hn F (p, a)).1 =
      algebraMap F (AdeleRing (𝓞 F) F) (a : F) •
        ratAdelicVec F (Matrix.vecMul (stdBottomRow n F) p.out.val) :=
    funext fun i ↦ map_mul (algebraMap F (AdeleRing (𝓞 F) F)) (a : F) _
  rw [hsmul, Matrix.smul_vecMul]
  rfl

end MirabolicCosetUnfolding

/-! ### 2. $n$-Variable Adelic Fourier Transform and Vector Poisson Summation -/

section VectorPoissonSummation

open scoped Pointwise

/-- Archimedean $n$-variable Fourier transform on `𝓢(Fin n → mixedSpace F, ℂ)`. -/
def vecArchFourierCLM (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    𝓢(Fin n → mixedSpace F, ℂ) →L[ℂ] 𝓢(Fin n → mixedSpace F, ℂ) :=
  ((2 ^ nrComplexPlaces F : ℂ) ^ n) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((ContinuousLinearEquiv.piCongrRight fun _ : Fin n ↦ traceToEuclidean F).trans
          (mixedVecToEuclid F n))).comp
      ((SchwartzMap.fourierTransformCLM ℂ).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedVecToEuclid F n).symm)))

/-- Pointwise integral formula for `vecArchFourierCLM F n G`. -/
theorem vecArchFourierCLM_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (G : 𝓢(Fin n → mixedSpace F, ℂ)) (v : Fin n → mixedSpace F) :
    vecArchFourierCLM F n G v = ((2 ^ nrComplexPlaces F : ℂ) ^ n) *
      ∫ u : Fin n → mixedSpace F,
        (Real.fourierChar (-∑ i : Fin n, mixedInner F (u i) (traceToEuclidean F (v i))) : ℂ) *
          G u := by
  change ((2 ^ nrComplexPlaces F : ℂ) ^ n) *
      𝓕 (fun w : EuclidVec F n ↦ G ((mixedVecToEuclid F n).symm w))
        (mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (v i))) = _
  refine congrArg (((2 ^ nrComplexPlaces F : ℂ) ^ n) * ·) ?_
  rw [Real.fourier_eq, ← (measurePreserving_mixedVecToEuclid F n).map_eq]
  have hint := (mixedVecToEuclid F n).toHomeomorph.measurableEmbedding.integral_map
    (μ := volume) (fun w : EuclidVec F n ↦
      Real.fourierChar (-⟪w, mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (v i))⟫) •
        G ((mixedVecToEuclid F n).symm w))
  change ∫ w, _ ∂Measure.map (mixedVecToEuclid F n) volume = _ at hint
  rw [hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hch : (Real.fourierChar (-⟪(mixedVecToEuclid F n).toHomeomorph u,
      mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (v i))⟫) : ℂ) =
      (Real.fourierChar (-∑ i : Fin n, mixedInner F (u i) (traceToEuclidean F (v i))) : ℂ) :=
    congrArg (fun r : ℝ ↦ (Real.fourierChar (-r) : ℂ))
      (inner_mixedVecToEuclid u (fun i ↦ traceToEuclidean F (v i)))
  have hG : G ((mixedVecToEuclid F n).symm ((mixedVecToEuclid F n).toHomeomorph u)) = G u :=
    congrArg G ((mixedVecToEuclid F n).symm_apply_apply u)
  change (Real.fourierChar (-⟪(mixedVecToEuclid F n).toHomeomorph u,
    mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (v i))⟫) : ℂ) *
      G ((mixedVecToEuclid F n).symm ((mixedVecToEuclid F n).toHomeomorph u)) = _
  rw [hch, hG]

private lemma integral_pi_infAdeleHaar_char {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (G : 𝓢(Fin n → mixedSpace F, ℂ)) (y_inf : Fin n → InfiniteAdeleRing F) :
    ∫ x_inf : Fin n → InfiniteAdeleRing F,
        (∏ i : Fin n, infAdeleChar F (-(x_inf i * y_inf i))) *
          G (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i))
        ∂(Measure.pi fun _ : Fin n ↦ infAdeleHaar F) =
      vecArchFourierCLM F n G (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y_inf i)) := by
  let h : (Fin n → mixedSpace F) ≃ₜ (Fin n → InfiniteAdeleRing F) :=
    Homeomorph.piCongrRight fun _ : Fin n ↦ (InfiniteAdeleRing.homeomorphMixedSpace F).symm
  have hmeas : (((2 ^ nrComplexPlaces F : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) • Measure.map h volume =
      Measure.pi (fun _ : Fin n ↦ infAdeleHaar F) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [_root_.smul_apply, smul_eq_mul,
      Measure.map_apply h.continuous.measurable (MeasurableSet.univ_pi hs)]
    have hpre : h ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ (InfiniteAdeleRing.homeomorphMixedSpace F).symm ⁻¹' (s i) := by
      ext u
      simp [h]
    rw [hpre, volume_pi_pi, ENNReal.coe_pow,
      show (((2 ^ nrComplexPlaces F : ℝ≥0) : ℝ≥0∞) ^ n) =
        ∏ _ : Fin n, ((2 ^ nrComplexPlaces F : ℝ≥0) : ℝ≥0∞) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change ((2 ^ nrComplexPlaces F : ℝ≥0) : ℝ≥0∞) * _ =
      (((2 ^ nrComplexPlaces F : ℝ≥0) : ℝ≥0∞) •
        Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume) (s i)
    rw [_root_.smul_apply, smul_eq_mul,
      Measure.map_apply (InfiniteAdeleRing.homeomorphMixedSpace F).symm.continuous.measurable
        (hs i)]
  rw [← hmeas, integral_smul_measure, ENNReal.coe_toReal, h.measurableEmbedding.integral_map,
    vecArchFourierCLM_apply, Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hu (i : Fin n) : InfiniteAdeleRing.ringEquiv_mixedSpace F (h u i) = u i := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((InfiniteAdeleRing.homeomorphMixedSpace F).symm (u i)) = u i
    rw [InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, RingEquiv.apply_symm_apply]
  have hf_sum : ∀ {m : ℕ} (r : Fin m → ℝ),
      (Real.fourierChar (-∑ i : Fin m, r i) : ℂ) =
        ∏ i : Fin m, (Real.fourierChar (-r i) : ℂ) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ by simp
    | succ k ih =>
      intro r
      rw [Fin.sum_univ_succ, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, ih,
        Fin.prod_univ_succ]
  have hterm (i : Fin n) : infAdeleChar F (-(h u i * y_inf i)) =
      (Real.fourierChar (-mixedInner F (u i)
        (traceToEuclidean F (InfiniteAdeleRing.ringEquiv_mixedSpace F (y_inf i)))) : ℂ) := by
    rw [infAdeleChar_neg, infAdeleChar_mul, hu i, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      ← Complex.inv_eq_conj (Circle.norm_coe _)]
  rw [hf_sum, Finset.prod_congr rfl fun i _ ↦ hterm i]
  exact congrArg₂ (· * ·) rfl (congrArg G (funext hu))

private lemma integral_pi_finAdeleChar_box {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c y_f : Fin n → FiniteAdeleRing (𝓞 F) F) :
    ∫ x_f : Fin n → FiniteAdeleRing (𝓞 F) F,
        (∏ i : Fin n, finAdeleChar F (-(x_f i * y_f i))) *
          (∏ i : Fin n, finCosetInd F I (c i) (x_f i))
        ∂(Measure.pi fun _ : Fin n ↦ finAdeleHaar F) =
      (∏ i : Fin n, finAdeleChar F (-(c i * y_f i))) *
        (((finAdeleHaar F (finIdealSet F I)).toReal : ℂ) ^ n) *
        ∏ i : Fin n, (finIdealSet F (traceDualIdeal F I)).indicator
          (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f i) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun i t ↦ finAdeleChar F (-(t * y_f i)) * finCosetInd F I (c i) t)]
  have h1d (i : Fin n) :
      (∫ t : FiniteAdeleRing (𝓞 F) F, finAdeleChar F (-(t * y_f i)) *
        finCosetInd F I (c i) t ∂(finAdeleHaar F)) =
      finAdeleChar F (-(c i * y_f i)) * ((finAdeleHaar F (finIdealSet F I)).toReal : ℂ) *
        (finIdealSet F (traceDualIdeal F I)).indicator
          (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f i) := by
    rw [← integral_add_right_eq_self _ (c i)]
    have hrew (u : FiniteAdeleRing (𝓞 F) F) :
        finAdeleChar F (-((u + c i) * y_f i)) * finCosetInd F I (c i) (u + c i) =
        finAdeleChar F (-(c i * y_f i)) *
          (finIdealSet F I).indicator (fun z ↦ finAdeleChar F (-(z * y_f i))) u := by
      have hch : finAdeleChar F (-((u + c i) * y_f i)) =
          finAdeleChar F (-(c i * y_f i)) * finAdeleChar F (-(u * y_f i)) := by
        rw [← finAdeleChar_add]
        exact congrArg (finAdeleChar F) (by ring)
      have hmem : u + c i ∈ c i +ᵥ finIdealSet F I ↔ u ∈ finiteIdealSubgroup F I :=
        ⟨fun ⟨z, hz, hzu⟩ ↦ add_right_cancel (hzu.symm.trans (add_comm (c i) z)) ▸
            SetLike.mem_coe.mp hz,
          fun hu ↦ ⟨u, SetLike.mem_coe.mpr hu, add_comm (c i) u⟩⟩
      by_cases hu : u ∈ finiteIdealSubgroup F I
      · rw [finCosetInd_apply, Set.indicator_of_mem (hmem.mpr hu),
          Set.indicator_of_mem (SetLike.mem_coe.mpr hu), Pi.one_apply, mul_one, hch]
      · rw [finCosetInd_apply, Set.indicator_of_notMem (mt hmem.mp hu),
          Set.indicator_of_notMem (show u ∉ finIdealSet F I from hu), mul_zero, mul_zero]
    simp_rw [hrew]
    rw [integral_const_mul, integral_indicator (measurableSet_finiteIdealSubgroup F I),
      integral_finAdeleChar_finiteIdealSubgroup F I (y_f i)]
    split_ifs with hy
    · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hy), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (show y_f i ∉ finIdealSet F (traceDualIdeal F I) from hy),
        mul_zero, mul_zero]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_pi_finAdeleChar_box {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c y_f : Fin n → FiniteAdeleRing (𝓞 F) F) :
    Integrable (fun x_f : Fin n → FiniteAdeleRing (𝓞 F) F ↦
      (∏ i : Fin n, finAdeleChar F (-(x_f i * y_f i))) *
        ∏ i : Fin n, finCosetInd F I (c i) (x_f i))
      (Measure.pi fun _ : Fin n ↦ finAdeleHaar F) := by
  let B : Set (Fin n → FiniteAdeleRing (𝓞 F) F) := Set.univ.pi fun i ↦ c i +ᵥ finIdealSet F I
  have hB_comp : IsCompact B :=
    isCompact_univ_pi fun i ↦
      (isCompact_finiteIdealSubgroup F I).image (continuous_const_vadd (c i))
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun i ↦
      (Homeomorph.vadd (c i)).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_finiteIdealSubgroup F I)
  have hcont : Continuous (fun x_f : Fin n → FiniteAdeleRing (𝓞 F) F ↦
      ∏ i : Fin n, finAdeleChar F (-(x_f i * y_f i))) :=
    continuous_finsetProd _ fun i _ ↦
      (continuous_finAdeleChar F).comp
        (continuous_neg.comp ((continuous_apply i).mul continuous_const))
  have hind_eq (x_f : Fin n → FiniteAdeleRing (𝓞 F) F) :
      (∏ i : Fin n, finCosetInd F I (c i) (x_f i)) =
        B.indicator (1 : (Fin n → FiniteAdeleRing (𝓞 F) F) → ℂ) x_f := by
    by_cases hx : x_f ∈ B
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hx i trivial) _
    · have hex : ∃ i : Fin n, x_f i ∉ c i +ᵥ finIdealSet F I := by
        by_contra hall
        push Not at hall
        exact hx fun i _ ↦ hall i
      obtain ⟨i, hi⟩ := hex
      rw [Set.indicator_of_notMem hx,
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
  simp_rw [hind_eq]
  have hdom : Integrable (B.indicator (1 : (Fin n → FiniteAdeleRing (𝓞 F) F) → ℝ))
      (Measure.pi fun _ : Fin n ↦ finAdeleHaar F) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hB_comp.measure_lt_top.ne)).integrable_indicator
      hB_meas
  refine hdom.mono (hcont.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hB_meas))
    (Filter.Eventually.of_forall fun x_f ↦ ?_)
  by_cases hx : x_f ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply, mul_one,
      norm_prod]
    simp_rw [norm_finAdeleChar F, Finset.prod_const_one, norm_one]
    exact le_rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, norm_zero, norm_zero]

/-- Global $n$-variable adelic Fourier transform on `AdelicFactorizedVec F n`:
$(\widehat{\Phi})(y) = \int_{\mathbb{A}_F^n} \psi_F(-\langle x, y\rangle) \Phi(x)\,dx$. -/
def vecAdelicFourier {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) : AdelicFactorizedVec F n :=
  let I := (exists_fin_coset_sum Φ).choose
  let h1 := (exists_fin_coset_sum Φ).choose_spec
  let J := h1.choose
  let h2 := h1.choose_spec
  let Q := h2.choose
  { arch := vecArchFourierCLM F n Φ.arch
    fin := fun y_f ↦
      ∑ q ∈ Q, Φ.fin (ratFinVec F q) *
        ((∏ i : Fin n, finAdeleChar F (-(ratFinVec F q i * y_f i))) *
          (((finAdeleHaar F (finIdealSet F I)).toReal : ℂ) ^ n) *
          ∏ i : Fin n, (finIdealSet F (traceDualIdeal F I)).indicator
            (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f i))
    exists_fin_level := by
      have hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J := h2.choose_spec.1
      have hqJ : ∀ q ∈ Q, ∀ i : Fin n, q i ∈ (J : Set F) := h2.choose_spec.2.1
      have hdual_le : (traceDualIdeal F J : FractionalIdeal (𝓞 F)⁰ F) ≤ traceDualIdeal F I :=
        fun x hx ↦ by
          rw [coe_traceDualIdeal, FractionalIdeal.mem_dual I.ne_zero]
          rw [coe_traceDualIdeal, FractionalIdeal.mem_dual J.ne_zero] at hx
          exact fun a ha ↦ hx a (hIJ ha)
      refine ⟨traceDualIdeal F J, traceDualIdeal F I, hdual_le, fun y_f ⟨i, hi⟩ ↦ ?_,
        fun y_f z hz ↦ Finset.sum_congr rfl fun q hqQ ↦ ?_⟩
      · refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hp0 : (∏ j : Fin n, (finIdealSet F (traceDualIdeal F I)).indicator
            (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (Set.indicator_of_notMem (show y_f i ∉ finIdealSet F (traceDualIdeal F I) from hi) _)
        rw [hp0, mul_zero, mul_zero]
      · congr 1
        have hch (i : Fin n) :
            finAdeleChar F (-(ratFinVec F q i * (y_f + z) i)) =
            finAdeleChar F (-(ratFinVec F q i * y_f i)) := by
          have hz_mem : -(ratFinVec F q i * z i) - algebraMap F (FiniteAdeleRing (𝓞 F) F) 0 ∈
              finiteIdealSubgroup F (differentInv F) := by
            rw [map_zero, sub_zero]
            refine (finiteIdealSubgroup F (differentInv F)).neg_mem ?_
            have hm := mul_mem_finiteIdealSubgroup
              ((algebraMap_mem_finiteIdealSubgroup_iff F (q i) J).mpr (hqJ q hqQ i)) (hz i)
            have hid : J * traceDualIdeal F J = differentInv F := by
              rw [traceDualIdeal_eq_differentInv_mul_inv F J, mul_comm (differentInv F),
                mul_inv_cancel_left]
            rwa [hid] at hm
          have h1 : finAdeleChar F (-(ratFinVec F q i * z i)) = 1 := by
            rw [finAdeleChar_eq_of_sub_mem F hz_mem, map_zero, Rat.cast_zero, neg_zero,
              AddChar.map_zero_eq_one, Circle.coe_one]
          rw [Pi.add_apply, show -(ratFinVec F q i * (y_f i + z i)) =
            -(ratFinVec F q i * y_f i) + (-(ratFinVec F q i * z i)) by ring,
            finAdeleChar_add, h1, mul_one]
        have hind (i : Fin n) :
            (finIdealSet F (traceDualIdeal F I)).indicator
              (1 : FiniteAdeleRing (𝓞 F) F → ℂ) ((y_f + z) i) =
            (finIdealSet F (traceDualIdeal F I)).indicator
              (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f i) := by
          have hzi : z i ∈ finiteIdealSubgroup F (traceDualIdeal F I) := fun v ↦
            (hz i v).trans (WithZero.exp_le_exp.mpr (neg_le_neg
              (FractionalIdeal.count_mono F v (traceDualIdeal F J).ne_zero hdual_le)))
          have hiff : y_f i + z i ∈ finiteIdealSubgroup F (traceDualIdeal F I) ↔
              y_f i ∈ finiteIdealSubgroup F (traceDualIdeal F I) :=
            ⟨fun h ↦ by simpa using (finiteIdealSubgroup F (traceDualIdeal F I)).sub_mem h hzi,
              fun h ↦ (finiteIdealSubgroup F (traceDualIdeal F I)).add_mem h hzi⟩
          by_cases hy : y_f i ∈ finiteIdealSubgroup F (traceDualIdeal F I)
          · rw [Pi.add_apply, Set.indicator_of_mem (SetLike.mem_coe.mpr (hiff.mpr hy)),
              Set.indicator_of_mem (SetLike.mem_coe.mpr hy), Pi.one_apply, Pi.one_apply]
          · rw [Pi.add_apply, Set.indicator_of_notMem
              (show y_f i + z i ∉ finIdealSet F _ from mt hiff.mp hy),
              Set.indicator_of_notMem (show y_f i ∉ finIdealSet F _ from hy)]
        rw [Finset.prod_congr rfl fun i _ ↦ hch i, Finset.prod_congr rfl fun i _ ↦ hind i] }

private lemma integral_vecAdelicHaar_char_split {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (y : Fin n → AdeleRing (𝓞 F) F) :
    ∫ x : Fin n → AdeleRing (𝓞 F) F,
        (∏ i : Fin n, adelicChar F (-(x i * y i))) * Φ x ∂(vecAdelicHaar F n) =
      vecArchFourierCLM F n Φ.arch (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y i).1) *
        ∫ x_fin : Fin n → FiniteAdeleRing (𝓞 F) F,
          (∏ i : Fin n, finAdeleChar F (-(x_fin i * (y i).2))) * Φ.fin x_fin
          ∂(Measure.pi fun _ : Fin n ↦ finAdeleHaar F) := by
  rw [← (measurePreserving_adelicVecSplitEquiv F n).integral_comp']
  let fI : (Fin n → InfiniteAdeleRing F) → ℂ := fun x_inf ↦
    (∏ i : Fin n, infAdeleChar F (-(x_inf i * (y i).1))) *
      Φ.arch (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i))
  let fF : (Fin n → FiniteAdeleRing (𝓞 F) F) → ℂ := fun x_fin ↦
    (∏ i : Fin n, finAdeleChar F (-(x_fin i * (y i).2))) * Φ.fin x_fin
  have hfun (p : (Fin n → InfiniteAdeleRing F) × (Fin n → FiniteAdeleRing (𝓞 F) F)) :
      (∏ i : Fin n, adelicChar F (-((adelicVecSplitEquiv F n p i) * y i))) *
        Φ (adelicVecSplitEquiv F n p) = fI p.1 * fF p.2 := by
    rw [AdelicFactorizedVec.coe_apply]
    have hch : (∏ i : Fin n, adelicChar F (-((adelicVecSplitEquiv F n p i) * y i))) =
        (∏ i : Fin n, infAdeleChar F (-(p.1 i * (y i).1))) *
          (∏ i : Fin n, finAdeleChar F (-(p.2 i * (y i).2))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    change (∏ i : Fin n, adelicChar F (-((adelicVecSplitEquiv F n p i) * y i))) *
      (Φ.arch (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 i)) * Φ.fin p.2) =
      fI p.1 * fF p.2
    rw [hch]
    dsimp only [fI, fF]
    ring
  simp_rw [hfun]
  refine Eq.trans (integral_prod_mul
    (μ := Measure.pi fun _ : Fin n ↦ infAdeleHaar F)
    (ν := Measure.pi fun _ : Fin n ↦ finAdeleHaar F) fI fF) ?_
  rw [integral_pi_infAdeleHaar_char]

/-- Global integral identity for `vecAdelicFourier Φ`. -/
theorem vecAdelicFourier_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (y : Fin n → AdeleRing (𝓞 F) F) :
    vecAdelicFourier Φ y = ∫ x : Fin n → AdeleRing (𝓞 F) F,
      (∏ i : Fin n, adelicChar F (-(x i * y i))) * Φ x ∂(vecAdelicHaar F n) := by
  let I := (exists_fin_coset_sum Φ).choose
  let h1 := (exists_fin_coset_sum Φ).choose_spec
  let h2 := h1.choose_spec
  let Q := h2.choose
  have hcoset := h2.choose_spec.2.2
  rw [integral_vecAdelicHaar_char_split, AdelicFactorizedVec.coe_apply]
  dsimp only [vecAdelicFourier]
  congr 1
  have hfF : (fun x_fin : Fin n → FiniteAdeleRing (𝓞 F) F ↦
      (∏ i : Fin n, finAdeleChar F (-(x_fin i * (y i).2))) * Φ.fin x_fin) =
      fun x_fin ↦ ∑ q ∈ Q, Φ.fin (ratFinVec F q) *
        ((∏ i : Fin n, finAdeleChar F (-(x_fin i * (y i).2))) *
          ∏ i : Fin n, finCosetInd F I (ratFinVec F q i) (x_fin i)) :=
    funext fun x_fin ↦ by
      rw [hcoset x_fin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  symm
  rw [hfF, integral_finsetSum Q fun q _ ↦
    (integrable_pi_finAdeleChar_box I (ratFinVec F q) (fun i ↦ (y i).2)).const_mul _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_pi_finAdeleChar_box]

/-- Value of `vecAdelicFourier Φ` at `0` equals the total Haar integral
$\int_{\mathbb{A}_F^n} \Phi$. -/
theorem vecAdelicFourier_apply_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) :
    vecAdelicFourier Φ 0 = ∫ x : Fin n → AdeleRing (𝓞 F) F, Φ x ∂(vecAdelicHaar F n) := by
  rw [vecAdelicFourier_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1 : (∏ i : Fin n, adelicChar F (-(x i * (0 : Fin n → AdeleRing (𝓞 F) F) i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [adelicChar_zero]
  rw [h1, one_mul]

/-- Right $\mathrm{GL}_n(\mathbb{A}_F)$-covariance of `vecAdelicFourier`:
$\widehat{\mathrm{glAct}\,g\,\Phi}(y) = |\det g|_{\mathbb{A}_F}^{-1} \widehat{\Phi}(y\,(g^T)^{-1})$.
-/
theorem vecAdelicFourier_glAct {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (Φ : AdelicFactorizedVec F n)
    (y : Fin n → AdeleRing (𝓞 F) F) :
    vecAdelicFourier (glAct g Φ) y =
      ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ) *
        vecAdelicFourier Φ (Matrix.vecMul y ((transposeGL g)⁻¹).val) := by
  rw [vecAdelicFourier_apply, vecAdelicFourier_apply]
  have hsub := integral_vecMul_vecAdelicHaar
    (fun u ↦ (∏ i : Fin n, adelicChar F (-(Matrix.vecMul u (g⁻¹).val i * y i))) * Φ u) g
  have hcancel (x : Fin n → AdeleRing (𝓞 F) F) :
      (∏ i : Fin n, adelicChar F (-(Matrix.vecMul (Matrix.vecMul x g.val) (g⁻¹).val i * y i))) *
        Φ (Matrix.vecMul x g.val) =
      (∏ i : Fin n, adelicChar F (-(x i * y i))) * glAct g Φ x := by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, glAct_apply]
  simp_rw [hcancel] at hsub
  rw [hsub, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 1
  have hprod : ∀ {m : ℕ} (z : Fin m → AdeleRing (𝓞 F) F),
      (∏ i : Fin m, adelicChar F (z i)) = adelicChar F (∑ i : Fin m, z i) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ by simp [adelicChar_zero]
    | succ k ih =>
      intro z
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, adelicChar_add, ih]
  rw [hprod, hprod]
  congr 1
  simp_rw [Matrix.vecMul, dotProduct]
  change (∑ i : Fin n, -((∑ j : Fin n, u j * (g⁻¹).val j i) * y i)) =
    ∑ j : Fin n, -(u j * ∑ i : Fin n, y i * (g⁻¹).val j i)
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma summable_and_poisson_boxFactorizedVec {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (G : 𝓢(Fin n → mixedSpace F, ℂ)) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (q : Fin n → F) :
    Summable (fun x : Fin n → F ↦
      ‖boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F x)‖) ∧
    (∑' x : Fin n → F, boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F x)) =
      ∑' y : Fin n → F,
        vecAdelicFourier (boxFactorizedVec G I (ratFinVec F q)) (ratAdelicVec F y) := by
  let E₁ := EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)
  let L₁ : Submodule ℤ E₁ :=
    ZLattice.comap ℝ (idealLattice F I) (coordMixedToEuclid F).symm.toLinearMap
  have hmp₁_symm : MeasurePreserving (coordMixedToEuclid F).symm volume volume :=
    ((measurePreserving_coordMixedToEuclid F).symm
      (coordMixedToEuclid F).toHomeomorph.toMeasurableEquiv)
  have hcov₁ : ZLattice.covolume L₁ = ZLattice.covolume (idealLattice F I) :=
    ZLattice.covolume_comap (idealLattice F I) volume volume hmp₁_symm
  let o₁ := EuclideanSpace.basisFun (NumberField.mixedEmbedding.index F) ℝ
  obtain ⟨A₁, hA₁, -, hdet₁⟩ := ZLattice.exists_comap_span_orthonormalBasis_eq L₁ o₁
  let oₙ := EuclideanSpace.basisFun (Fin n × NumberField.mixedEmbedding.index F) ℝ
  let Aₙ : EuclidVec F n ≃L[ℝ] EuclidVec F n :=
    (uncurryEuclid F n).symm.trans
      ((ContinuousLinearEquiv.piCongrRight fun _ : Fin n ↦ A₁).trans (uncurryEuclid F n))
  have hu_oₙ := ZLattice.isUnimodular_span_orthonormalBasis oₙ
  rw [← oₙ.coe_toBasis] at hu_oₙ
  let Lₙ : Submodule ℤ (EuclidVec F n) :=
    ZLattice.comap ℝ (Submodule.span ℤ (Set.range oₙ.toBasis)) Aₙ.symm.toLinearMap
  have hcov_Lₙ : ZLattice.covolume Lₙ = (ZLattice.covolume (idealLattice F I)) ^ n := by
    have hc := ZLattice.covolume_comap_continuousLinearEquiv
      (Submodule.span ℤ (Set.range oₙ.toBasis)) Aₙ.symm
    rw [hu_oₙ.covolume_eq_one, mul_one, ContinuousLinearEquiv.toLinearEquiv_symm,
      LinearEquiv.det_coe_symm, abs_inv, inv_inv] at hc
    have hval := congrArg Units.val (LinearEquiv.det_conj
      (LinearEquiv.piCongrRight fun _ : Fin n ↦ A₁.toLinearEquiv)
      (uncurryEuclid F n).toLinearEquiv)
    rw [LinearEquiv.coe_det, LinearEquiv.coe_det] at hval
    have hpi : ((LinearEquiv.piCongrRight fun _ : Fin n ↦ A₁.toLinearEquiv) :
        (Fin n → E₁) →ₗ[ℝ] (Fin n → E₁)) =
        LinearMap.pi fun i : Fin n ↦ A₁.toLinearMap.comp (LinearMap.proj i) := by
      ext u i
      rfl
    have hdet_Aₙ : LinearMap.det (Aₙ : EuclidVec F n →ₗ[ℝ] EuclidVec F n) =
        (LinearMap.det (A₁ : E₁ →ₗ[ℝ] E₁)) ^ n := by
      have hA_eq : (Aₙ : EuclidVec F n →ₗ[ℝ] EuclidVec F n) =
          (((uncurryEuclid F n).toLinearEquiv.symm.trans
            (LinearEquiv.piCongrRight fun _ : Fin n ↦ A₁.toLinearEquiv)).trans
            (uncurryEuclid F n).toLinearEquiv : EuclidVec F n →ₗ[ℝ] EuclidVec F n) := by
        ext w p
        rfl
      rw [hA_eq, hval, hpi, LinearMap.det_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    refine Eq.trans hc ?_
    rw [hdet_Aₙ, abs_pow, hdet₁, hcov₁]
  have hmem_Lₙ (w : EuclidVec F n) :
      w ∈ Lₙ ↔ ∀ i : Fin n, ((mixedVecToEuclid F n).symm w) i ∈ idealLattice F I := by
    rw [ZLattice.mem_comap, oₙ.toBasis.mem_span_iff_repr_mem ℤ]
    have hrepr : ∀ p : Fin n × NumberField.mixedEmbedding.index F,
        oₙ.toBasis.repr (Aₙ.symm.toLinearMap w) p =
          o₁.toBasis.repr (A₁.symm.toLinearMap ((uncurryEuclid F n).symm w p.1)) p.2 :=
      fun ⟨i, k⟩ ↦ by
        rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr]
        rfl
    simp_rw [hrepr]
    rw [Prod.forall]
    refine forall_congr' fun i ↦ ?_
    dsimp only
    rw [← o₁.toBasis.mem_span_iff_repr_mem ℤ]
    have hm : A₁.symm.toLinearMap ((uncurryEuclid F n).symm w i) ∈
        Submodule.span ℤ (Set.range o₁) ↔ (uncurryEuclid F n).symm w i ∈ L₁ := by
      rw [← hA₁]
      exact Iff.rfl
    rw [← o₁.coe_toBasis] at hm
    rw [hm, ZLattice.mem_comap]
    rfl
  have hmem_dual (w : EuclidVec F n) :
      w ∈ ZLattice.dual Lₙ ↔
        ∀ i : Fin n, ((mixedVecToEuclid F n).symm w) i ∈ mixedDual F (idealLattice F I) := by
    rw [ZLattice.mem_dual]
    refine ⟨fun hw i ↦ ?_, fun hw y hy ↦ ?_⟩
    · rw [mem_mixedDual]
      intro z hz
      let y := mixedVecToEuclid F n (fun j ↦ if j = i then z else 0)
      have hy : y ∈ Lₙ := (hmem_Lₙ y).mpr fun j ↦ by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        split_ifs with hj
        · exact hz
        · exact (idealLattice F I).zero_mem
      obtain ⟨m, hm⟩ := hw y hy
      refine ⟨m, ?_⟩
      rw [← hm, ← ContinuousLinearEquiv.apply_symm_apply (mixedVecToEuclid F n) w,
        inner_mixedVecToEuclid, Finset.sum_eq_single i]
      · simp only [↓reduceIte, ContinuousLinearEquiv.symm_apply_apply, mixedInner_comm]
      · exact fun j _ hji ↦ by simp only [hji, ↓reduceIte, ← mixedInnerBilin_apply, map_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · choose m hm using fun i : Fin n ↦ (mem_mixedDual.mp (hw i))
        (((mixedVecToEuclid F n).symm y) i) ((hmem_Lₙ y).mp hy i)
      refine ⟨∑ i : Fin n, m i, ?_⟩
      rw [← ContinuousLinearEquiv.apply_symm_apply (mixedVecToEuclid F n) w,
        ← ContinuousLinearEquiv.apply_symm_apply (mixedVecToEuclid F n) y,
        inner_mixedVecToEuclid, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mixedInner_comm, hm i]
  let eLat : {a : Fin n → F // ∀ i, a i ∈ (I : Set F)} ≃ Lₙ :=
    Equiv.ofBijective
      (fun a ↦ ⟨mixedVecToEuclid F n (fun i ↦ mixedEmbedding F (a.1 i)), (hmem_Lₙ _).mpr fun i ↦ by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (mem_idealLattice F I).mpr ⟨a.1 i, a.2 i, rfl⟩⟩)
      ⟨fun a₁ a₂ heq ↦ Subtype.ext <| funext fun i ↦ mixedEmbedding_injective F <|
          congrFun ((mixedVecToEuclid F n).injective (congrArg Subtype.val heq)) i,
        fun ⟨w, hw⟩ ↦ by
          choose a ha hwa using fun i ↦ (mem_idealLattice F I).mp ((hmem_Lₙ w).mp hw i)
          exact ⟨⟨a, ha⟩, Subtype.ext <| (mixedVecToEuclid F n).symm.injective <| by
            rw [ContinuousLinearEquiv.symm_apply_apply]
            exact funext hwa⟩⟩
  let eDual : {y : Fin n → F // ∀ i, y i ∈ (traceDualIdeal F I : Set F)} ≃ ZLattice.dual Lₙ :=
    Equiv.ofBijective
      (fun y ↦ ⟨mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (mixedEmbedding F (y.1 i))),
        (hmem_dual _).mpr fun i ↦ by
          rw [ContinuousLinearEquiv.symm_apply_apply,
            mixedDual_idealLattice (coe_traceDualIdeal F I)]
          exact Submodule.mem_map_of_mem
            ((mem_idealLattice F (traceDualIdeal F I)).mpr ⟨y.1 i, y.2 i, rfl⟩)⟩)
      ⟨fun y₁ y₂ heq ↦ Subtype.ext <| funext fun i ↦ mixedEmbedding_injective F <|
          (traceToEuclidean F).injective <|
            congrFun ((mixedVecToEuclid F n).injective (congrArg Subtype.val heq)) i,
        fun ⟨w, hw⟩ ↦ by
          have hw' (i : Fin n) : ∃ y ∈ (traceDualIdeal F I : Set F),
              traceToEuclidean F (mixedEmbedding F y) = ((mixedVecToEuclid F n).symm w) i := by
            have hm := (hmem_dual w).mp hw i
            rw [mixedDual_idealLattice (coe_traceDualIdeal F I)] at hm
            obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp hm
            obtain ⟨y, hy, rfl⟩ := (mem_idealLattice F (traceDualIdeal F I)).mp hz
            exact ⟨y, hy, hzw⟩
          choose y hy hwy using hw'
          exact ⟨⟨y, hy⟩, Subtype.ext <| (mixedVecToEuclid F n).symm.injective <| by
            rw [ContinuousLinearEquiv.symm_apply_apply]
            exact funext hwy⟩⟩
  let f : 𝓢(EuclidVec F n, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedVecToEuclid F n).symm G
  let v₀ : EuclidVec F n := mixedVecToEuclid F n (fun i ↦ mixedEmbedding F (q i))
  have hbox_eval (a : Fin n → F) :
      boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F (q + a)) =
      {b : Fin n → F | ∀ i, b i ∈ (I : Set F)}.indicator
        (fun b ↦ G (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (b i))) a := by
    rw [AdelicFactorizedVec.coe_apply, boxFactorizedVec_arch, boxFactorizedVec_fin]
    have hmem (i : Fin n) :
        (ratAdelicVec F (q + a) i).2 ∈ ratFinVec F q i +ᵥ finIdealSet F I ↔
        a i ∈ (I : Set F) := by
      change (algebraMap F (AdeleRing (𝓞 F) F) (q i + a i)).2 ∈ _ ↔ _
      rw [AdeleRing.algebraMap_snd_def, map_add]
      exact ⟨fun ⟨z, hz, hza⟩ ↦ (algebraMap_mem_finiteIdealSubgroup_iff F (a i) I).mp
          (add_left_cancel hza ▸ SetLike.mem_coe.mp hz),
        fun hai ↦ ⟨algebraMap F _ (a i),
          SetLike.mem_coe.mpr ((algebraMap_mem_finiteIdealSubgroup_iff F (a i) I).mpr hai), rfl⟩⟩
    by_cases ha : ∀ i, a i ∈ (I : Set F)
    · rw [Set.indicator_of_mem ha, Finset.prod_eq_one fun i _ ↦
        Set.indicator_of_mem ((hmem i).mpr (ha i)) _, mul_one]
      congr 1
      funext i
      change InfiniteAdeleRing.ringEquiv_mixedSpace F
        (algebraMap F (AdeleRing (𝓞 F) F) (q i + a i)).1 = _
      rw [AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
        map_add]
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      rw [Set.indicator_of_notMem (show a ∉ {b | ∀ j, b j ∈ (I : Set F)} from fun h ↦ hi (h i)),
        Finset.prod_eq_zero (Finset.mem_univ i)
          (Set.indicator_of_notMem (mt (hmem i).mp hi) _), mul_zero]
  have hsum_lat : Summable fun x : Fin n → F ↦
      ‖boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F x)‖ := by
    rw [← (Equiv.addLeft q).summable_iff]
    change Summable fun a : Fin n → F ↦
      ‖boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F (q + a))‖
    simp_rw [hbox_eval]
    have hnorm (a : Fin n → F) :
        ‖{b : Fin n → F | ∀ i, b i ∈ (I : Set F)}.indicator
          (fun b ↦ G (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (b i))) a‖ =
        {b : Fin n → F | ∀ i, b i ∈ (I : Set F)}.indicator
          (fun b ↦ ‖G (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (b i))‖) a := by
      by_cases ha : a ∈ {b : Fin n → F | ∀ i, b i ∈ (I : Set F)}
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, norm_zero]
    simp_rw [hnorm]
    rw [← summable_subtype_iff_indicator]
    refine (eLat.summable_iff.mpr (ZLattice.summable_norm_poisson_left Lₙ f v₀)).congr fun b ↦ ?_
    dsimp only [Function.comp_apply, f, v₀, eLat]
    change ‖G ((mixedVecToEuclid F n).symm (mixedVecToEuclid F n (fun i ↦ mixedEmbedding F (q i)) +
      mixedVecToEuclid F n (fun i ↦ mixedEmbedding F (b.1 i))))‖ = _
    rw [← map_add (mixedVecToEuclid F n), ContinuousLinearEquiv.symm_apply_apply]
    rfl
  refine ⟨hsum_lat, ?_⟩
  have hlhs : (∑' x : Fin n → F, boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F x)) =
      ∑' ℓ : Lₙ, f (v₀ + ℓ) := by
    rw [← (Equiv.addLeft q).tsum_eq]
    change (∑' a : Fin n → F, boxFactorizedVec G I (ratFinVec F q) (ratAdelicVec F (q + a))) = _
    simp_rw [hbox_eval]
    rw [← tsum_subtype, ← eLat.tsum_eq]
    refine tsum_congr fun b ↦ ?_
    change G _ = G ((mixedVecToEuclid F n).symm
      (mixedVecToEuclid F n (fun i ↦ mixedEmbedding F (q i)) +
        mixedVecToEuclid F n (fun i ↦ mixedEmbedding F (b.1 i))))
    rw [← map_add (mixedVecToEuclid F n), ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hlhs, SchwartzMap.tsum_eq_tsum_dual_fourier f Lₙ v₀, ← eDual.tsum_eq, hcov_Lₙ]
  have hcov : ((ZLattice.covolume (idealLattice F I) ^ n : ℝ) : ℂ)⁻¹ =
      ((2 ^ nrComplexPlaces F : ℂ) ^ n) *
        (((finAdeleHaar F (finIdealSet F I)).toReal : ℂ) ^ n) := by
    have h1 : ((ZLattice.covolume (idealLattice F I))⁻¹ : ℂ) =
        (2 ^ nrComplexPlaces F : ℂ) * ((finAdeleHaar F (finIdealSet F I)).toReal : ℂ) := by
      exact_mod_cast (two_pow_nrComplexPlaces_mul_finAdeleHaar_eq_covolume_inv F I).symm
    rw [Complex.ofReal_pow, ← inv_pow, h1, mul_pow]
  rw [hcov, ← tsum_mul_left]
  symm
  have hterm (y : Fin n → F) :
      vecAdelicFourier (boxFactorizedVec G I (ratFinVec F q)) (ratAdelicVec F y) =
      {z : Fin n → F | ∀ i, z i ∈ (traceDualIdeal F I : Set F)}.indicator
        (fun z ↦ (((2 ^ nrComplexPlaces F : ℂ) ^ n) *
            (((finAdeleHaar F (finIdealSet F I)).toReal : ℂ) ^ n)) *
          (𝓕 (f : EuclidVec F n → ℂ)
              (mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (mixedEmbedding F (z i)))) *
            cexp (2 * π * Complex.I * ⟪v₀, mixedVecToEuclid F n
              (fun i ↦ traceToEuclidean F (mixedEmbedding F (z i)))⟫))) y := by
    rw [vecAdelicFourier_apply, integral_vecAdelicHaar_char_split, boxFactorizedVec_arch]
    simp_rw [boxFactorizedVec_fin]
    rw [integral_pi_finAdeleChar_box]
    have hmem (i : Fin n) :
        (ratAdelicVec F y i).2 ∈ finiteIdealSubgroup F (traceDualIdeal F I) ↔
        y i ∈ (traceDualIdeal F I : Set F) := by
      rw [ratAdelicVec_apply, AdeleRing.algebraMap_snd_def, algebraMap_mem_finiteIdealSubgroup_iff]
    by_cases hy : ∀ i, y i ∈ (traceDualIdeal F I : Set F)
    · have hp1 : (∏ i : Fin n, (finIdealSet F (traceDualIdeal F I)).indicator
          (1 : FiniteAdeleRing (𝓞 F) F → ℂ) ((ratAdelicVec F y i).2)) = 1 :=
        Finset.prod_eq_one fun i _ ↦
          Set.indicator_of_mem (SetLike.mem_coe.mpr ((hmem i).mpr (hy i))) _
      rw [Set.indicator_of_mem hy, hp1, mul_one]
      have harch : vecArchFourierCLM F n G
          (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (ratAdelicVec F y i).1) =
          ((2 ^ nrComplexPlaces F : ℂ) ^ n) * 𝓕 (f : EuclidVec F n → ℂ)
            (mixedVecToEuclid F n (fun i ↦ traceToEuclidean F (mixedEmbedding F (y i)))) := by
        rw [show (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (ratAdelicVec F y i).1) =
            fun i ↦ mixedEmbedding F (y i) from funext fun i ↦ by
          rw [ratAdelicVec_apply, AdeleRing.algebraMap_fst_def,
            ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]]
        rfl
      have hph : (∏ i : Fin n, finAdeleChar F (-(ratFinVec F q i * (ratAdelicVec F y i).2))) =
          cexp (2 * π * Complex.I * ⟪v₀, mixedVecToEuclid F n
            (fun i ↦ traceToEuclidean F (mixedEmbedding F (y i)))⟫) := by
        rw [inner_mixedVecToEuclid, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ratAdelicVec_apply, ratFinVec_apply, AdeleRing.algebraMap_snd_def, ← map_mul, ← map_neg,
          finAdeleChar_algebraMap,
          show -(Algebra.trace ℚ F (-(q i * y i)) : ℝ) = (Algebra.trace ℚ F (q i * y i) : ℝ) by
            rw [map_neg, Rat.cast_neg, neg_neg],
          Real.fourierChar_apply, mixedInner_mixedEmbedding_traceToEuclidean]
        congr 1
        push_cast
        ring
      rw [harch, hph]
      ring
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hp0 : (∏ j : Fin n, (finIdealSet F (traceDualIdeal F I)).indicator
          (1 : FiniteAdeleRing (𝓞 F) F → ℂ) ((ratAdelicVec F y j).2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (Set.indicator_of_notMem
            (show (ratAdelicVec F y i).2 ∉ finIdealSet F (traceDualIdeal F I) from
              mt (hmem i).mp hi) _)
      rw [Set.indicator_of_notMem
          (show y ∉ {z | ∀ j, z j ∈ (traceDualIdeal F I : Set F)} from fun h ↦ hi (h i)),
        hp0, mul_zero, mul_zero]
  simp_rw [hterm]
  rw [← tsum_subtype]
  rfl

/-- Absolute summability of any `Φ : AdelicFactorizedVec F n` over `Fin n → F`. -/
theorem summable_norm_adelicFactorizedVec {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) :
    Summable fun x : Fin n → F ↦ ‖Φ (ratAdelicVec F x)‖ := by
  obtain ⟨I, J, Q, -, -, hcoset⟩ := exists_fin_coset_sum Φ
  have hsum : Summable fun x : Fin n → F ↦ ∑ q ∈ Q,
      ‖Φ.fin (ratFinVec F q)‖ * ‖boxFactorizedVec Φ.arch I (ratFinVec F q) (ratAdelicVec F x)‖ :=
    summable_sum fun q _ ↦ (summable_and_poisson_boxFactorizedVec Φ.arch I q).1.mul_left _
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  have heq : Φ (ratAdelicVec F x) = ∑ q ∈ Q, Φ.fin (ratFinVec F q) *
      boxFactorizedVec Φ.arch I (ratFinVec F q) (ratAdelicVec F x) := by
    rw [AdelicFactorizedVec.coe_apply, hcoset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [AdelicFactorizedVec.coe_apply, boxFactorizedVec_arch, boxFactorizedVec_fin]
    ring
  rw [heq]
  exact (norm_sum_le Q _).trans (Finset.sum_le_sum fun q _ ↦ (norm_mul _ _).le)

/-- **$n$-Variable Adelic Vector Poisson Summation at $(1, I_n)$**:
$\sum_{\xi \in F^n} \Phi(\xi) = \sum_{\eta \in F^n} \widehat{\Phi}(\eta)$. -/
theorem adelic_vec_poisson_summation_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) :
    (∑' ξ : Fin n → F, Φ (ratAdelicVec F ξ)) =
      ∑' η : Fin n → F, vecAdelicFourier Φ (ratAdelicVec F η) := by
  obtain ⟨I, J, Q, -, -, hcoset⟩ := exists_fin_coset_sum Φ
  have hdecomp (x : Fin n → AdeleRing (𝓞 F) F) :
      Φ x = ∑ q ∈ Q, Φ.fin (ratFinVec F q) * boxFactorizedVec Φ.arch I (ratFinVec F q) x := by
    rw [AdelicFactorizedVec.coe_apply, hcoset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [AdelicFactorizedVec.coe_apply, boxFactorizedVec_arch, boxFactorizedVec_fin]
    ring
  have hf_decomp (y : Fin n → AdeleRing (𝓞 F) F) :
      vecAdelicFourier Φ y = ∑ q ∈ Q, Φ.fin (ratFinVec F q) *
        vecAdelicFourier (boxFactorizedVec Φ.arch I (ratFinVec F q)) y := by
    rw [vecAdelicFourier_apply, integral_vecAdelicHaar_char_split]
    have hfF : (fun x_fin : Fin n → FiniteAdeleRing (𝓞 F) F ↦
        (∏ i : Fin n, finAdeleChar F (-(x_fin i * (y i).2))) * Φ.fin x_fin) =
        fun x_fin ↦ ∑ q ∈ Q, Φ.fin (ratFinVec F q) *
          ((∏ i : Fin n, finAdeleChar F (-(x_fin i * (y i).2))) *
            ∏ i : Fin n, finCosetInd F I (ratFinVec F q i) (x_fin i)) :=
      funext fun x_fin ↦ by
        rw [hcoset x_fin, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfF, integral_finsetSum Q fun q _ ↦
      (integrable_pi_finAdeleChar_box I (ratFinVec F q) (fun i ↦ (y i).2)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, vecAdelicFourier_apply, integral_vecAdelicHaar_char_split,
      boxFactorizedVec_arch]
    simp_rw [boxFactorizedVec_fin]
    ring
  simp_rw [hdecomp, hf_decomp]
  have hsR (q : Fin n → F) (_ : q ∈ Q) : Summable fun η : Fin n → F ↦
      Φ.fin (ratFinVec F q) *
        vecAdelicFourier (boxFactorizedVec Φ.arch I (ratFinVec F q)) (ratAdelicVec F η) :=
    ((summable_norm_adelicFactorizedVec
      (vecAdelicFourier (boxFactorizedVec Φ.arch I (ratFinVec F q)))).of_norm).mul_left _
  rw [Summable.tsum_finsetSum fun q _ ↦
      ((summable_and_poisson_boxFactorizedVec Φ.arch I q).1.of_norm).mul_left _,
    Summable.tsum_finsetSum hsR]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tsum_mul_left, tsum_mul_left, (summable_and_poisson_boxFactorizedVec Φ.arch I q).2]

/-- **$n$-Variable Adelic Vector Poisson Summation**:
for every `Φ : AdelicFactorizedVec F n`, `a : IdeleGroup (𝓞 F) F`, and
`g : GL (Fin n) (AdeleRing (𝓞 F) F)`,
$$\sum_{\xi \in F^n} \Phi(a \cdot (\xi \, g)) =
  |\det g|_{\mathbb{A}_F}^{-1} \|a\|_{\mathbb{A}_F}^{-n}
  \sum_{\eta \in F^n} \widehat{\Phi}(a^{-1} \cdot (\eta \, (g^T)^{-1})).$$ -/
theorem adelic_vec_poisson_summation {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (a : IdeleGroup (𝓞 F) F)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (∑' ξ : Fin n → F,
        Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ) g.val j)) =
      ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ) *
        ((((ideleNorm a : ℝ≥0) : ℝ) ^ n)⁻¹ : ℂ) *
        ∑' η : Fin n → F,
          vecAdelicFourier Φ (fun j ↦ ((a⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
            Matrix.vecMul (ratAdelicVec F η) ((transposeGL g)⁻¹).val j) := by
  let h : GL (Fin n) (AdeleRing (𝓞 F) F) := g * Matrix.GeneralLinearGroup.scalar (Fin n) a
  have hlhs (ξ : Fin n → F) :
      Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ) g.val j) =
      glAct h Φ (ratAdelicVec F ξ) := by
    rw [glAct_apply]
    congr 1
    change _ = Matrix.vecMul _ (g.val * Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F))
    rw [← Matrix.vecMul_vecMul, vecMul_scalar_eq]
    rfl
  simp_rw [hlhs]
  rw [adelic_vec_poisson_summation_one (glAct h Φ)]
  have hdet_h : ((GodementJacquet.adelicDetNorm F h)⁻¹ : ℂ) =
      ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ) *
        ((((ideleNorm a : ℝ≥0) : ℝ) ^ n)⁻¹ : ℂ) := by
    rw [GodementJacquet.adelicDetNorm_mul, adelicDetNorm_scalar, Complex.ofReal_mul, mul_inv,
      Complex.ofReal_pow]
  have htr_inv : ((transposeGL h)⁻¹).val =
      Matrix.scalar (Fin n) (((a⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) *
        ((transposeGL g)⁻¹).val := by
    have hcomm : Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F) * (g.val)ᵀ =
        (g.val)ᵀ * Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F) :=
      Matrix.ext fun i j ↦ by simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hmul : (transposeGL h).val *
        (Matrix.scalar (Fin n) (((a⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) *
          ((transposeGL g)⁻¹).val) = 1 := by
      change (g.val * Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F))ᵀ * _ = 1
      rw [Matrix.transpose_mul, show (Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F))ᵀ =
          Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F) from Matrix.diagonal_transpose _,
        hcomm, mul_assoc, ← mul_assoc (Matrix.scalar _ (a : AdeleRing (𝓞 F) F)),
        ← RingHom.map_mul (Matrix.scalar (Fin n)), Units.mul_inv, map_one, one_mul]
      exact Units.mul_inv (transposeGL g)
    have hinv := congrArg (((transposeGL h)⁻¹).val * ·) hmul
    rw [← mul_assoc, Units.inv_mul (transposeGL h), one_mul, mul_one] at hinv
    exact hinv.symm
  simp_rw [vecAdelicFourier_glAct, hdet_h, htr_inv]
  rw [← tsum_mul_left]
  refine tsum_congr fun η ↦ ?_
  congr 1
  have hvec : Matrix.vecMul (ratAdelicVec F η)
      (Matrix.scalar (Fin n) (((a⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) *
        ((transposeGL g)⁻¹).val) =
      fun j ↦ ((a⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
        Matrix.vecMul (ratAdelicVec F η) ((transposeGL g)⁻¹).val j := by
    rw [← Matrix.vecMul_vecMul, vecMul_scalar_eq, Matrix.smul_vecMul]
    rfl
  rw [hvec]

end VectorPoissonSummation

/-! ### 3. Concrete Nonnegative Unramified Witness Away from Zero -/

section NonvacuityWitness

open scoped Pointwise

/-- Euclidean bump center `mixedVecToEuclid F n (stdBottomRow n (mixedSpace F))`. -/
def bumpCenterEuclid (F : Type*) [Field F] [NumberField F] {n : ℕ} : EuclidVec F n :=
  mixedVecToEuclid F n (stdBottomRow n (mixedSpace F))

/-- Smooth compactly supported Euclidean bump centered at `bumpCenterEuclid F` with inner radius
`1 / 4` and outer radius `1 / 2`. -/
def archBumpEuclid (F : Type*) [Field F] [NumberField F] {n : ℕ} :
    ContDiffBump (bumpCenterEuclid F (n := n)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Concrete nonnegative unramified factorized test function $\Phi \in
\mathrm{AdelicFactorizedVec}(F, n)$ ($n \ge 1$) supported on a compact archimedean ball away from
$0$ with $\Phi(0) = 0$, $\Phi_{\mathrm{fin}} = \mathbf{1}_{\widehat{\mathcal{O}}_F^n}$, and
$\widehat{\Phi}(0) > 0$. -/
def archShiftedBumpVec (F : Type*) [Field F] [NumberField F] {n : ℕ} (_hn : 1 ≤ n) :
    AdelicFactorizedVec F n :=
  let b := archBumpEuclid F (n := n)
  let fC : EuclidVec F n → ℂ := fun w ↦ (b w : ℂ)
  have hsupp : HasCompactSupport fC := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hdiff : ContDiff ℝ (∞) fC := Complex.ofRealCLM.contDiff.comp b.contDiff
  boxFactorizedVec
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedVecToEuclid F n)
      (hsupp.toSchwartzMap hdiff)) 1 0

/-- **Non-Vacuity and Positivity Specification for `archShiftedBumpVec`**:
for $n \ge 1$, $\Phi = \mathrm{archShiftedBumpVec}\,F\,hn$ satisfies $\Phi(0) = 0$, $\Phi(x) \in
\mathbb{R}_{\ge 0}$ everywhere, $\Phi_{\mathrm{fin}} = \mathbf{1}_{\widehat{\mathcal{O}}_F^n}$, and
$\mathrm{Re}(\widehat{\Phi}(0)) > 0$ (hence $\widehat{\Phi}(0) \ne 0$). -/
theorem archShiftedBumpVec_spec (F : Type*) [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n) :
    archShiftedBumpVec F hn 0 = 0 ∧
    (∀ x : Fin n → AdeleRing (𝓞 F) F,
      0 ≤ (archShiftedBumpVec F hn x).re ∧ (archShiftedBumpVec F hn x).im = 0) ∧
    (archShiftedBumpVec F hn).fin =
      (fun y_f ↦ ∏ i : Fin n,
        (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
          (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f i)) ∧
    0 < (vecAdelicFourier (archShiftedBumpVec F hn) 0).re ∧
    (vecAdelicFourier (archShiftedBumpVec F hn) 0).im = 0 ∧
    vecAdelicFourier (archShiftedBumpVec F hn) 0 ≠ 0 := by
  let b := archBumpEuclid F (n := n)
  let S₀ : Set (FiniteAdeleRing (𝓞 F) F) :=
    (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  have hb_arch (u : Fin n → mixedSpace F) :
      (archShiftedBumpVec F hn).arch u = (b (mixedVecToEuclid F n u) : ℂ) := by
    simp only [archShiftedBumpVec, boxFactorizedVec_arch,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  have hfin : (archShiftedBumpVec F hn).fin =
      fun y_f ↦ ∏ i : Fin n, S₀.indicator (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_f i) := by
    funext y_f
    rw [archShiftedBumpVec, boxFactorizedVec_fin]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change finCosetInd F 1 0 (y_f i) = _
    rw [finCosetInd_apply, zero_vadd, finIdealSet_def, finiteIdealSubgroup_one F]
  have h0_arch : (archShiftedBumpVec F hn).arch 0 = 0 := by
    rw [hb_arch, map_zero]
    have hge1 : (1 : ℝ) ≤ ‖bumpCenterEuclid F (n := n)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, bumpCenterEuclid, inner_mixedVecToEuclid]
      let last : Fin n := ⟨n - 1, by omega⟩
      have h1 : (1 : ℝ) ≤ mixedInner F (stdBottomRow n (mixedSpace F) last)
          (stdBottomRow n (mixedSpace F) last) := by
        rw [stdBottomRow_apply, ite_eq_left (Nat.sub_add_cancel hn)]
        have hn1 : ‖(1 : mixedSpace F)‖ ^ 2 ≤ mixedInner F 1 1 :=
          norm_sq_le_mixedInner_self F 1
        rwa [norm_one, one_pow] at hn1
      have hle : mixedInner F (stdBottomRow n (mixedSpace F) last)
          (stdBottomRow n (mixedSpace F) last) ≤
          ∑ i : Fin n, mixedInner F (stdBottomRow n (mixedSpace F) i)
            (stdBottomRow n (mixedSpace F) i) :=
        Finset.single_le_sum
          (f := fun i : Fin n ↦ mixedInner F (stdBottomRow n (mixedSpace F) i)
            (stdBottomRow n (mixedSpace F) i))
          (fun i _ ↦ mixedInner_self_nonneg F _) (Finset.mem_univ last)
      linarith
    have hdist : b.rOut ≤ dist (0 : EuclidVec F n) (bumpCenterEuclid F (n := n)) := by
      rw [dist_zero_left]
      have h1 : (1 : ℝ) ≤ ‖bumpCenterEuclid F (n := n)‖ := by
        nlinarith [norm_nonneg (bumpCenterEuclid F (n := n))]
      change (1 / 2 : ℝ) ≤ _
      linarith
    rw [b.zero_of_le_dist hdist, Complex.ofReal_zero]
  have h0 : archShiftedBumpVec F hn 0 = 0 := by
    rw [AdelicFactorizedVec.coe_apply,
      show (fun i : Fin n ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((0 : Fin n → AdeleRing (𝓞 F) F) i).1) = 0 from funext fun _ ↦ map_zero _,
      h0_arch, zero_mul]
  have hval (x : Fin n → AdeleRing (𝓞 F) F) :
      0 ≤ (archShiftedBumpVec F hn x).re ∧ (archShiftedBumpVec F hn x).im = 0 := by
    rw [AdelicFactorizedVec.coe_apply, hfin, hb_arch]
    let r₂ : ℝ := ∏ i : Fin n, S₀.indicator (1 : FiniteAdeleRing (𝓞 F) F → ℝ) (x i).2
    have hind : (∏ i : Fin n, S₀.indicator (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (x i).2) =
        (r₂ : ℂ) := by
      dsimp only [r₂]
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : (x i).2 ∈ S₀
      · simp [Set.indicator_of_mem hi]
      · simp [Set.indicator_of_notMem hi]
    dsimp only
    rw [hind, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨mul_nonneg b.nonneg (Finset.prod_nonneg fun i _ ↦ ?_), rfl⟩
    by_cases hi : (x i).2 ∈ S₀
    · simp [Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]
  have hfour : vecAdelicFourier (archShiftedBumpVec F hn) 0 =
      ((((2 ^ nrComplexPlaces F : ℝ) ^ n * ∫ w : EuclidVec F n, b w) *
        (finAdeleHaar F S₀).toReal ^ n : ℝ) : ℂ) := by
    rw [vecAdelicFourier_apply, integral_vecAdelicHaar_char_split]
    have harch : vecArchFourierCLM F n (archShiftedBumpVec F hn).arch
        (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F ((0 : Fin n → AdeleRing (𝓞 F) F) i).1) =
        (((2 ^ nrComplexPlaces F : ℝ) ^ n * ∫ w : EuclidVec F n, b w : ℝ) : ℂ) := by
      rw [vecArchFourierCLM_apply]
      have hch1 (u : Fin n → mixedSpace F) :
          (Real.fourierChar (-∑ i : Fin n, mixedInner F (u i)
            (traceToEuclidean F (InfiniteAdeleRing.ringEquiv_mixedSpace F
              ((0 : Fin n → AdeleRing (𝓞 F) F) i).1))) : ℂ) *
            (archShiftedBumpVec F hn).arch u =
          ((b (mixedVecToEuclid F n u) : ℝ) : ℂ) := by
        have hsum0 : (∑ i : Fin n, mixedInner F (u i)
            (traceToEuclidean F (InfiniteAdeleRing.ringEquiv_mixedSpace F 0))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [map_zero, map_zero, ← mixedInnerBilin_apply, map_zero]
        change (Real.fourierChar (-∑ i : Fin n, mixedInner F (u i)
          (traceToEuclidean F (InfiniteAdeleRing.ringEquiv_mixedSpace F 0))) : ℂ) * _ = _
        rw [hsum0, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, hb_arch]
      simp_rw [hch1]
      rw [show (∫ u : Fin n → mixedSpace F, ((b (mixedVecToEuclid F n u) : ℝ) : ℂ)) =
          ((∫ u : Fin n → mixedSpace F, b (mixedVecToEuclid F n u) : ℝ) : ℂ) from
            integral_ofReal,
        (measurePreserving_mixedVecToEuclid F n).integral_comp
          (mixedVecToEuclid F n).toHomeomorph.measurableEmbedding]
      push_cast
      rfl
    have hfin_int : (∫ x_fin : Fin n → FiniteAdeleRing (𝓞 F) F,
        (∏ i : Fin n, finAdeleChar F (-(x_fin i * ((0 : Fin n → AdeleRing (𝓞 F) F) i).2))) *
          (archShiftedBumpVec F hn).fin x_fin
        ∂(Measure.pi fun _ : Fin n ↦ finAdeleHaar F)) =
        (((finAdeleHaar F S₀).toReal ^ n : ℝ) : ℂ) := by
      have heq (x_fin : Fin n → FiniteAdeleRing (𝓞 F) F) :
          (∏ i : Fin n, finAdeleChar F (-(x_fin i * ((0 : Fin n → AdeleRing (𝓞 F) F) i).2))) *
            (archShiftedBumpVec F hn).fin x_fin =
          (∏ i : Fin n, finAdeleChar F (-(x_fin i * (0 : Fin n → FiniteAdeleRing (𝓞 F) F) i))) *
            ∏ i : Fin n, finCosetInd F 1 ((0 : Fin n → FiniteAdeleRing (𝓞 F) F) i) (x_fin i) := by
        rw [hfin]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ rfl)
          (Finset.prod_congr rfl fun i _ ↦ by
            change _ = finCosetInd F 1 0 (x_fin i)
            rw [finCosetInd_apply, zero_vadd, finIdealSet_def, finiteIdealSubgroup_one F])
      simp_rw [heq]
      rw [integral_pi_finAdeleChar_box 1 0 0]
      have hc1 : (∏ i : Fin n, finAdeleChar F (-((0 : Fin n → _) i * (0 : Fin n → _) i))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by simp [finAdeleChar_zero]
      have hd1 : (∏ i : Fin n, (finIdealSet F (traceDualIdeal F 1)).indicator
          (1 : FiniteAdeleRing (𝓞 F) F → ℂ) ((0 : Fin n → _) i)) = 1 :=
        Finset.prod_eq_one fun _ _ ↦
          Set.indicator_of_mem (SetLike.mem_coe.mpr (finiteIdealSubgroup F _).zero_mem) _
      rw [hc1, hd1, one_mul, mul_one, finIdealSet_def, finiteIdealSubgroup_one F]
      push_cast
      rfl
    rw [harch, hfin_int, ← Complex.ofReal_mul]
  have hpos_re : 0 < (vecAdelicFourier (archShiftedBumpVec F hn) 0).re := by
    rw [hfour, Complex.ofReal_re]
    have hb_pos : 0 < ∫ w : EuclidVec F n, b w := b.integral_pos
    have hhaar_pos : 0 < (finAdeleHaar F S₀).toReal := by
      rw [finAdeleHaar_integralAdeles F, ENNReal.toReal_ofReal (by positivity)]
      exact inv_pos.mpr (Real.sqrt_pos.mpr
        (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)))
    positivity
  have him0 : (vecAdelicFourier (archShiftedBumpVec F hn) 0).im = 0 := by
    rw [hfour, Complex.ofReal_im]
  exact ⟨h0, hval, hfin, hpos_re, him0, fun hz ↦ by
    rw [hz, Complex.zero_re] at hpos_re
    linarith⟩

end NonvacuityWitness

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

end PaperLib
end
