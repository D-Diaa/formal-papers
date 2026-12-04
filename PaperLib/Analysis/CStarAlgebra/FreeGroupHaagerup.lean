/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.FreeGroup
public import PaperLib.Analysis.CStarAlgebra.GroupPosDef
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Analysis.CStarModelTheory.WEP

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Herz–Schur Multipliers and Haagerup's Weak Conditional Expectation on Free Groups

This module constructs unital completely positive Herz–Schur multipliers on
$\mathcal{B}(\ell^2(\Gamma))$ from unital scalar positive definite functions on discrete groups
$\Gamma$, applies Haagerup's exponential positive definite functions and rapid-decay inequality on
$\mathbf{F}_2$ to deduce relative weak injectivity from right-regular commutant conditional
expectations, and constructs the ping-pong embedding $\mathbf{F}_{\mathbb{N}} \hookrightarrow
\mathbf{F}_2$.

## Main results

- `PaperLib.CStarAlgebra.herzSchurUCPMap`: u.c.p. Herz–Schur multiplier associated with a unital
  positive definite function.
- `PaperLib.CStarAlgebra.herzSchurUCPMap_matrixCoeff`: matrix-coefficient formula
  $\langle \delta_g, M_\varphi(T)\delta_h \rangle =
  \varphi(gh^{-1}) \langle \delta_g, T\delta_h \rangle$.
- `PaperLib.CStarAlgebra.isUnitalMatrixPosDef_exp_neg_mul_wordLength`: unital positive definiteness
  of $g \mapsto \exp(-t |g|)$ on `FreeGroup α` for $t \ge 0$.
- `PaperLib.CStarAlgebra.leftConvFreeGroup_eq_subtype`: identification of `leftConvFreeGroup f`
  with an explicit finite linear combination in `ReducedGroupCStarAlgebra (FreeGroup (Fin 2))`.
- `PaperLib.CStarAlgebra.haagerup_exp_ucpMap_mem_range_subtype`: for every operator $T$ commuting
  with the right regular representation and $t > 0$, `herzSchurUCPMap` sends $T$ into the range of
  `ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))`.
- `PaperLib.CStarAlgebra.isRelativelyWeaklyInjective_of_commute_rightRegular_ucp`: any
  unital $*$-homomorphism out of $C^*_r(\mathbf{F}_2)$ admitting a u.c.p. map into the
  commutant of the right regular representation is relatively weakly injective.
- `PaperLib.CStarAlgebra.pingPongFreeNatHom`,
  `PaperLib.CStarAlgebra.injective_pingPongFreeNatHom`,
  `PaperLib.CStarAlgebra.exists_injective_freeGroup_finTwo_of_countable`: ping-pong embedding of
  $\mathbf{F}_{\mathbb{N}}$ and any countable free group into $\mathbf{F}_2$.

## References

- U. Haagerup, *An example of a non nuclear $C^*$-algebra, which has the metric approximation
  property*, Invent. Math. **50** (1978/79), no. 3, 279–293, Lemmas 1.2 and 1.4.
- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Chapter 13.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace NNReal

namespace PaperLib.CStarAlgebra

section HerzSchurMultiplier

open _root_.CStarAlgebra

universe u

private noncomputable def lpAmpliationStarAlgHom (ι : Type*) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (lp (fun _ : ι ↦ K) 2 →L[ℂ] lp (fun _ : ι ↦ K) 2) where
  toFun := lp.ampliation ι 2
  map_one' := lp.ampliation_one
  map_mul' := lp.ampliation_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    ext x i
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := (lp.star_ampliation T).symm

private noncomputable def herzSchurCol {Γ ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (w : Γ → H)
    (hw : ∀ g : Γ, ‖w g‖ = 1) (i : ι) (f : L2Group Γ) : L2Group Γ :=
  ⟨fun g ↦ (b.repr (w g)) i * f g, by
    change Memℓp (fun g ↦ (b.repr (w g)) i * f g) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable fun g : Γ ↦ ‖f g‖ ^ 2 := by
      have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa using h
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun g ↦ ?_) hf
    have hcoeff : ‖(b.repr (w g)) i‖ ≤ 1 := by
      have hle : ‖(b.repr (w g)) i‖ ≤ ‖b.repr (w g)‖ :=
        lp.norm_apply_le_norm (by norm_num) (b.repr (w g)) i
      simpa [b.repr.norm_map, hw g] using hle
    calc ‖(b.repr (w g)) i * f g‖ ^ 2
        = (‖(b.repr (w g)) i‖ * ‖f g‖) ^ 2 := by rw [norm_mul]
      _ ≤ (1 * ‖f g‖) ^ 2 := by gcongr
      _ = ‖f g‖ ^ 2 := by ring⟩

private lemma herzSchurCol_apply {Γ ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (w : Γ → H)
    (hw : ∀ g : Γ, ‖w g‖ = 1) (i : ι) (f : L2Group Γ) (g : Γ) :
    herzSchurCol b w hw i f g = (b.repr (w g)) i * f g := rfl

private lemma memℓp_herzSchurCol {Γ ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (w : Γ → H)
    (hw : ∀ g : Γ, ‖w g‖ = 1) (f : L2Group Γ) :
    Memℓp (fun i : ι ↦ herzSchurCol b w hw i f) 2 ∧
      (∑' i : ι, ‖herzSchurCol b w hw i f‖ ^ 2) = ‖f‖ ^ 2 := by
  have htsum_eq : ∑' i : ι, ENNReal.ofReal (‖herzSchurCol b w hw i f‖ ^ 2) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    have hcol_norm : ∀ i : ι, ENNReal.ofReal (‖herzSchurCol b w hw i f‖ ^ 2) =
        ∑' g : Γ, ENNReal.ofReal (‖(b.repr (w g)) i‖ ^ 2) * ENNReal.ofReal (‖f g‖ ^ 2) := by
      intro i
      have hnr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
        (herzSchurCol b w hw i f)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr
      have hsum : Summable fun g : Γ ↦ ‖(herzSchurCol b w hw i f) g‖ ^ 2 := by
        have h := (lp.memℓp (herzSchurCol b w hw i f)).summable
          (by norm_num : 0 < (2 : ENNReal).toReal)
        simpa using h
      rw [hnr, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
      refine tsum_congr fun g ↦ ?_
      rw [herzSchurCol_apply, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hcol_norm]
    rw [tsum_comm]
    have hinner : ∀ g : Γ,
        (∑' i : ι, ENNReal.ofReal (‖(b.repr (w g)) i‖ ^ 2) * ENNReal.ofReal (‖f g‖ ^ 2)) =
          ENNReal.ofReal (‖f g‖ ^ 2) := by
      intro g
      rw [ENNReal.tsum_mul_right]
      have hsum_b : Summable fun i : ι ↦ ‖(b.repr (w g)) i‖ ^ 2 := by
        have h := (lp.memℓp (b.repr (w g))).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        simpa using h
      have hnr_b := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (b.repr (w g))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map, hw g, one_pow] at hnr_b
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_b, ← hnr_b,
        ENNReal.ofReal_one, one_mul]
    simp_rw [hinner]
    have hf_sum : Summable fun g : Γ ↦ ‖f g‖ ^ 2 := by
      have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa using h
    have hnr_f := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr_f
    rw [hnr_f, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hf_sum]
  let a : ι → ℝ≥0 := fun i ↦ ⟨‖herzSchurCol b w hw i f‖ ^ 2, sq_nonneg _⟩
  have hne_top : ∑' i : ι, (a i : ENNReal) ≠ ⊤ := by
    have hcoe : (fun i : ι ↦ (a i : ENNReal)) =
        fun i : ι ↦ ENNReal.ofReal (‖herzSchurCol b w hw i f‖ ^ 2) := by
      funext i; exact ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, htsum_eq]
    exact ENNReal.ofReal_ne_top
  have hsum_nn : Summable a := ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
  have hsum_real : Summable fun i : ι ↦ ‖herzSchurCol b w hw i f‖ ^ 2 :=
    NNReal.summable_coe.mpr hsum_nn
  refine ⟨?_, ?_⟩
  · rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa using hsum_real
  · have h := congrArg ENNReal.toReal htsum_eq
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_real,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact h

private noncomputable def herzSchurIsometry {Γ ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (w : Γ → H)
    (hw : ∀ g : Γ, ‖w g‖ = 1) :
    L2Group Γ →ₗᵢ[ℂ] lp (fun _ : ι ↦ L2Group Γ) 2 where
  toFun f := ⟨fun i ↦ herzSchurCol b w hw i f, (memℓp_herzSchurCol b w hw f).1⟩
  map_add' f₁ f₂ := by
    ext i g
    change herzSchurCol b w hw i (f₁ + f₂) g =
      herzSchurCol b w hw i f₁ g + herzSchurCol b w hw i f₂ g
    simp [herzSchurCol_apply, mul_add]
  map_smul' c f := by
    ext i g
    change herzSchurCol b w hw i (c • f) g = c * herzSchurCol b w hw i f g
    simp [herzSchurCol_apply, mul_left_comm]
  norm_map' f := by
    let y : lp (fun _ : ι ↦ L2Group Γ) 2 :=
      ⟨fun i ↦ herzSchurCol b w hw i f, (memℓp_herzSchurCol b w hw f).1⟩
    change ‖y‖ = ‖f‖
    have hnr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr
    have hsq : ‖y‖ ^ 2 = ‖f‖ ^ 2 :=
      hnr.trans (memℓp_herzSchurCol b w hw f).2
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg f)).mp hsq

private structure HerzSchurData {Γ : Type u} [Group Γ] (φ : Γ → ℂ) where
  H : Type u
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  ι : Type u
  b : HilbertBasis ι ℂ H
  w : Γ → H
  hw_norm : ∀ g : Γ, ‖w g‖ = 1
  hw_inner : ∀ g h : Γ, ⟪w g, w h⟫_ℂ = φ (g * h⁻¹)

attribute [instance] HerzSchurData.normedAddCommGroup HerzSchurData.innerProductSpace

private noncomputable def mkHerzSchurData {Γ : Type u} [Group Γ] (φ : Γ → ℂ)
    (hφ : IsUnitalMatrixPosDef 1 (fun g ↦ Matrix.of fun _ _ ↦ φ g)) :
    HerzSchurData φ := by
  classical
  let H := (exists_unitaryMatrixRep_eq_of_isUnitalMatrixPosDef hφ).choose
  have h1 := (exists_unitaryMatrixRep_eq_of_isUnitalMatrixPosDef hφ).choose_spec
  let : NormedAddCommGroup H := h1.choose
  have h2 := h1.choose_spec
  let : InnerProductSpace ℂ H := h2.choose
  have h3 := h2.choose_spec
  let : CompleteSpace H := h3.choose
  have h4 := h3.choose_spec
  let π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H) := h4.choose
  have h5 := h4.choose_spec
  let v : PiLp 2 (fun _ : Fin 1 ↦ H) := h5.choose
  have hv : Orthonormal ℂ v.ofLp ∧ unitaryMatrixRep π v = fun g ↦ Matrix.of fun _ _ ↦ φ g :=
    h5.choose_spec
  have hhb := exists_hilbertBasis ℂ H
  let idxSet : Set H := hhb.choose
  let b : HilbertBasis idxSet ℂ H := hhb.choose_spec.choose
  let w : Γ → H := fun g ↦ π (GroupCStarAlgebra.ofGroup Γ g⁻¹) (v 0)
  have hw_inner : ∀ g h : Γ, ⟪w g, w h⟫_ℂ = φ (g * h⁻¹) := fun g h ↦ by
    have hrep := congrFun (congrFun (congrFun hv.2 (g * h⁻¹)) 0) 0
    simp only [unitaryMatrixRep_apply_entry, Matrix.of_apply] at hrep
    rw [← hrep]
    have hadj : ContinuousLinearMap.adjoint (π (GroupCStarAlgebra.ofGroup Γ g⁻¹)) =
        π (GroupCStarAlgebra.ofGroup Γ g) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
        ← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv, inv_inv]
    change ⟪π (GroupCStarAlgebra.ofGroup Γ g⁻¹) (v 0),
        π (GroupCStarAlgebra.ofGroup Γ h⁻¹) (v 0)⟫_ℂ =
      ⟪v 0, π (GroupCStarAlgebra.ofGroup Γ (g * h⁻¹)) (v 0)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    change ⟪v 0, (π (GroupCStarAlgebra.ofGroup Γ g) * π (GroupCStarAlgebra.ofGroup Γ h⁻¹))
        (v 0)⟫_ℂ = _
    rw [← map_mul, ← Submonoid.coe_mul, ← map_mul]
  have hw_norm : ∀ g : Γ, ‖w g‖ = 1 := fun g ↦ by
    have hself := hw_inner g g
    rw [mul_inv_cancel] at hself
    have hφ1 : φ 1 = 1 := by
      have hmat := congrFun (congrFun (isUnitalMatrixPosDef_iff.mp hφ).2 0) 0
      simpa using hmat
    rw [hφ1, inner_self_eq_norm_sq_to_K] at hself
    have hsq : ‖w g‖ ^ 2 = 1 := by
      simpa [Complex.norm_of_nonneg (norm_nonneg (w g))] using congrArg norm hself
    nlinarith [norm_nonneg (w g)]
  exact
    { H := H
      ι := idxSet
      b := b
      w := w
      hw_norm := hw_norm
      hw_inner := hw_inner }

/-- The unital completely positive Herz–Schur multiplier on $\mathcal{B}(\ell^2(\Gamma))$
associated with a unital scalar positive definite function $\varphi : \Gamma \to \mathbb{C}$. -/
noncomputable def herzSchurUCPMap {Γ : Type u} [Group Γ] (φ : Γ → ℂ)
    (hφ : IsUnitalMatrixPosDef 1 (fun g ↦ Matrix.of fun _ _ ↦ φ g)) :
    UCPMap (L2Group Γ →L[ℂ] L2Group Γ) (L2Group Γ →L[ℂ] L2Group Γ) :=
  let D := mkHerzSchurData φ hφ
  let V := herzSchurIsometry D.b D.w D.hw_norm
  let ρ := lpAmpliationStarAlgHom D.ι (L2Group Γ)
  UCPMap.ofCompletelyPositiveMap
    (compressionCP ρ.toNonUnitalStarAlgHom V.toContinuousLinearMap)
    (by
      rw [compressionCP_apply]
      change ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
        (ρ 1 ∘L V.toContinuousLinearMap) = 1
      rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        LinearIsometry.adjoint_comp_self])

/-- Matrix-coefficient formula for `herzSchurUCPMap`: for all $T \in \mathcal{B}(\ell^2(\Gamma))$
and $g, h \in \Gamma$,
$$\langle \delta_g, M_\varphi(T)\delta_h \rangle = \varphi(gh^{-1})
\langle \delta_g, T\delta_h \rangle.$$ -/
theorem herzSchurUCPMap_matrixCoeff {Γ : Type u} [Group Γ] [DecidableEq Γ] (φ : Γ → ℂ)
    (hφ : IsUnitalMatrixPosDef 1 (fun g ↦ Matrix.of fun _ _ ↦ φ g))
    (T : L2Group Γ →L[ℂ] L2Group Γ) (g h : Γ) :
    ⟪lp.single 2 g (1 : ℂ), herzSchurUCPMap φ hφ T (lp.single 2 h (1 : ℂ))⟫_ℂ =
      φ (g * h⁻¹) * ⟪lp.single 2 g (1 : ℂ), T (lp.single 2 h (1 : ℂ))⟫_ℂ := by
  let D := mkHerzSchurData φ hφ
  let V := herzSchurIsometry D.b D.w D.hw_norm
  have happ : herzSchurUCPMap φ hφ T =
      ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
        (lp.ampliation D.ι 2 T ∘L V.toContinuousLinearMap) := by
    dsimp only [herzSchurUCPMap]
    rw [UCPMap.ofCompletelyPositiveMap_apply, compressionCP_apply]
    rfl
  rw [happ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have hV_single : ∀ (k : Γ) (i : D.ι),
      V (lp.single 2 k (1 : ℂ)) i = (D.b.repr (D.w k)) i • lp.single 2 k (1 : ℂ) := by
    intro k i
    ext x
    change herzSchurCol D.b D.w D.hw_norm i (lp.single 2 k (1 : ℂ)) x =
      ((D.b.repr (D.w k)) i • (lp.single 2 k (1 : ℂ) : L2Group Γ)) x
    rw [herzSchurCol_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]
    split_ifs with hx
    · subst hx; ring
    · simp
  change ⟪V (lp.single 2 g (1 : ℂ)), lp.ampliation D.ι 2 T (V (lp.single 2 h (1 : ℂ)))⟫_ℂ = _
  rw [lp.inner_ampliation_apply]
  have hterm : ∀ i : D.ι,
      ⟪(V (lp.single 2 g (1 : ℂ))) i, T ((V (lp.single 2 h (1 : ℂ))) i)⟫_ℂ =
        ⟪(D.b.repr (D.w g)) i, (D.b.repr (D.w h)) i⟫_ℂ *
          ⟪lp.single 2 g (1 : ℂ), T (lp.single 2 h (1 : ℂ))⟫_ℂ := fun i ↦ by
    rw [hV_single g i, hV_single h i, map_smul, inner_smul_left, inner_smul_right]
    change star ((D.b.repr (D.w g)) i) * ((D.b.repr (D.w h)) i * _) = _
    rw [RCLike.inner_apply, starRingEnd_apply]
    ring
  simp_rw [hterm]
  have hsum : Summable fun i : D.ι ↦ ⟪(D.b.repr (D.w g)) i, (D.b.repr (D.w h)) i⟫_ℂ :=
    lp.summable_inner (D.b.repr (D.w g)) (D.b.repr (D.w h))
  rw [hsum.tsum_mul_right, ← lp.inner_eq_tsum, D.b.repr.inner_map_map, D.hw_inner g h]

end HerzSchurMultiplier

/-! ### 2. Haagerup's Exponential Multipliers and Rapid Decay on `FreeGroup (Fin 2)` -/

section HaagerupFreeGroup

open _root_.CStarAlgebra
open _root_.CStarAlgebra.EtaleGroupoid

/-- For every `t ≥ 0`, the Haagerup exponential kernel
`g ↦ (Real.exp (-(t * (FreeGroup.wordLength g : ℝ))) : ℂ)` defines a unital scalar positive
definite function on `FreeGroup α`. -/
theorem isUnitalMatrixPosDef_exp_neg_mul_wordLength {α : Type*} {t : ℝ} (ht : 0 ≤ t) :
    IsUnitalMatrixPosDef 1
      (fun g : FreeGroup α ↦
        Matrix.of fun _ _ : Fin 1 ↦ (Real.exp (-(t * (FreeGroup.wordLength g : ℝ))) : ℂ)) := by
  rw [isUnitalMatrixPosDef_iff]
  refine ⟨?_, ?_⟩
  · rw [isMatrixPosDef_iff]
    intro s c
    let M : Matrix (FreeGroup α) (FreeGroup α) ℂ :=
      fun g h : FreeGroup α ↦ (Real.exp (-(t * (FreeGroup.wordLength (g * h⁻¹) : ℝ))) : ℂ)
    have hpsd : (M.submatrix (fun x : s ↦ x.1⁻¹) (fun x : s ↦ x.1⁻¹)).PosSemidef :=
      (FreeGroup.posSemidef_exp_neg_mul_wordLength (α := α) ht).submatrix _
    have hquad := hpsd.dotProduct_mulVec_nonneg (fun x : s ↦ c 0 x.1)
    have heq : (star fun x : s ↦ c 0 x.1) ⬝ᵥ
          Matrix.mulVec (M.submatrix (fun x : s ↦ x.1⁻¹) (fun x : s ↦ x.1⁻¹))
            (fun x : s ↦ c 0 x.1) =
        ∑ i : Fin 1, ∑ j : Fin 1, ∑ g ∈ s, ∑ h ∈ s,
          star (c i h) * c j g *
            (Matrix.of fun _ _ : Fin 1 ↦
              (Real.exp (-(t * (FreeGroup.wordLength (h⁻¹ * g) : ℝ))) : ℂ)) i j := by
      simp only [Fin.sum_univ_one, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.submatrix_apply]
      dsimp only [M]
      rw [inv_inv]
      ring
    rwa [heq] at hquad
  · ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [FreeGroup.wordLength_one]

/-- Bridge between `CStarAlgebra.EtaleGroupoid.leftConvFreeGroup f` and the corresponding finite
linear combination in `ReducedGroupCStarAlgebra (FreeGroup (Fin 2))`. -/
theorem leftConvFreeGroup_eq_subtype (f : FreeGroup (Fin 2) →₀ ℂ) :
    leftConvFreeGroup f =
      ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))
        (f.sum fun g c ↦
          c • (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
            ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))) := by
  rw [leftConvFreeGroup_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, ReducedGroupCStarAlgebra.subtype_ofGroup]
  rfl

private lemma rightRegularEquiv_apply_single {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (g k : Γ) (c : ℂ) :
    (rightRegularEquiv k : L2Group Γ →L[ℂ] L2Group Γ) (lp.single 2 g c) =
      lp.single 2 (g * k⁻¹) c := by
  ext x
  change rightRegularEquiv k (lp.single 2 g c) x = _
  rw [rightRegularEquiv_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
    Pi.single_apply]
  by_cases h : x * k = g
  · have h' : x = g * k⁻¹ := eq_mul_inv_of_mul_eq h
    simp [h']
  · have h' : x ≠ g * k⁻¹ := fun heq ↦ h (mul_eq_of_eq_mul_inv heq)
    simp [h, h']

private lemma rightRegularEquiv_symm_eq {Γ : Type*} [Group Γ] (k : Γ) :
    ((rightRegularEquiv k).symm : L2Group Γ →L[ℂ] L2Group Γ) =
      (rightRegularEquiv k⁻¹ : L2Group Γ →L[ℂ] L2Group Γ) := by
  ext f x
  change (rightRegularEquiv k).symm f x = rightRegularEquiv k⁻¹ f x
  rw [rightRegularEquiv_symm_apply, rightRegularEquiv_apply]

private lemma cstar_exp_wordLength_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      Real.exp (-(2 * t * (m : ℝ))) * (1 + (m : ℝ)) ^ 4 ≤ C := by
  refine ⟨24 * Real.exp (2 * t) / (2 * t) ^ 4, by positivity, fun m ↦ ?_⟩
  let x : ℝ := 2 * t * (1 + (m : ℝ))
  have hx : 0 < x := by positivity
  have hexp_ge := Real.sum_le_exp_of_nonneg hx.le 5
  have hterm : x ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp x := by
    have h4 : ∑ i ∈ Finset.range 5, x ^ i / (Nat.factorial i : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfact]
    have h0123 : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
    linarith
  have hx_exp : Real.exp x = Real.exp (2 * t) * Real.exp (2 * t * (m : ℝ)) := by
    rw [show x = 2 * t + 2 * t * (m : ℝ) from by ring, Real.exp_add]
  have hpos_t : 0 < (2 * t) ^ 4 := pow_pos (by linarith) 4
  have hpos_e : 0 < Real.exp (2 * t * (m : ℝ)) := Real.exp_pos _
  rw [Real.exp_neg]
  rw [hx_exp] at hterm
  have hmul : (2 * t) ^ 4 * (1 + (m : ℝ)) ^ 4 / 24 ≤
      Real.exp (2 * t) * Real.exp (2 * t * (m : ℝ)) := by
    simpa [x, mul_pow, Nat.factorial] using hterm
  rw [div_le_iff₀ (by positivity)] at hmul
  rw [inv_mul_eq_div, div_le_div_iff₀ hpos_e hpos_t]
  nlinarith

private lemma eq_of_single_inner_eq {Γ : Type*} [DecidableEq Γ]
    {A B : L2Group Γ →L[ℂ] L2Group Γ}
    (h : ∀ g h : Γ,
      ⟪lp.single 2 g (1 : ℂ), A (lp.single 2 h (1 : ℂ))⟫_ℂ =
        ⟪lp.single 2 g (1 : ℂ), B (lp.single 2 h (1 : ℂ))⟫_ℂ) :
    A = B := by
  have hcol : ∀ k : Γ, A (lp.single 2 k (1 : ℂ)) = B (lp.single 2 k (1 : ℂ)) := by
    intro k
    ext g
    have hg := h g k
    simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using hg
  ext ξ x
  have hsum := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) ξ
  have hA : HasSum (fun k : Γ ↦ ξ k • A (lp.single 2 k (1 : ℂ))) (A ξ) := by
    have h1 := hsum.mapL A
    refine h1.congr_fun fun k ↦ ?_
    rw [← map_smul]
    congr 1
    ext y
    simp [lp.single_apply, Pi.single_apply]
  have hB : HasSum (fun k : Γ ↦ ξ k • B (lp.single 2 k (1 : ℂ))) (B ξ) := by
    have h1 := hsum.mapL B
    refine h1.congr_fun fun k ↦ ?_
    rw [← map_smul]
    congr 1
    ext y
    simp [lp.single_apply, Pi.single_apply]
  have hB' : HasSum (fun k : Γ ↦ ξ k • A (lp.single 2 k (1 : ℂ))) (B ξ) :=
    hB.congr_fun fun k ↦ by rw [hcol k]
  exact congrArg (fun f : L2Group Γ ↦ f x) (hA.unique hB')

/-- **Haagerup (1978), Lemma 1.2 / Lemma 1.4:** for every bounded operator $T$ on
$\ell^2(\mathbf{F}_2)$ commuting with the right regular representation and every $t > 0$,
the Herz–Schur multiplier `herzSchurUCPMap` associated with $g \mapsto \exp(-t |g|)$ maps $T$ into
the range of `ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))`. -/
theorem haagerup_exp_ucpMap_mem_range_subtype
    (T : L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2)))
    (hT : ∀ k : FreeGroup (Fin 2),
      T * (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) =
      (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) * T)
    {t : ℝ} (ht : 0 < t) :
    herzSchurUCPMap
      (fun g : FreeGroup (Fin 2) ↦ (Real.exp (-(t * (FreeGroup.wordLength g : ℝ))) : ℂ))
      (isUnitalMatrixPosDef_exp_neg_mul_wordLength ht.le) T ∈
      Set.range (ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))) := by
  let Γ := FreeGroup (Fin 2)
  let δ : Γ → L2Group Γ := fun g ↦ lp.single 2 g (1 : ℂ)
  let c : Γ → ℂ := fun k ↦ T (δ 1) k
  have hT_coeff : ∀ g h : Γ, ⟪δ g, T (δ h)⟫_ℂ = c (g * h⁻¹) := fun g h ↦ by
    have hδh : δ h = (rightRegularEquiv h⁻¹ : L2Group Γ →L[ℂ] L2Group Γ) (δ 1) := by
      rw [rightRegularEquiv_apply_single, inv_inv, one_mul]
    have hcomm : T ((rightRegularEquiv h⁻¹ : L2Group Γ →L[ℂ] L2Group Γ) (δ 1)) =
        (rightRegularEquiv h⁻¹ : L2Group Γ →L[ℂ] L2Group Γ) (T (δ 1)) :=
      congrArg (fun S : L2Group Γ →L[ℂ] L2Group Γ ↦ S (δ 1)) (hT h⁻¹)
    rw [hδh, hcomm]
    have hiso : ⟪δ g, (rightRegularEquiv h⁻¹) (T (δ 1))⟫_ℂ =
        ⟪(rightRegularEquiv h⁻¹).symm (δ g), T (δ 1)⟫_ℂ := by
      simpa using ((rightRegularEquiv h⁻¹).symm.inner_map_map (δ g)
        ((rightRegularEquiv h⁻¹) (T (δ 1)))).symm
    change ⟪δ g, (rightRegularEquiv h⁻¹) (T (δ 1))⟫_ℂ = c (g * h⁻¹)
    rw [hiso]
    have hsymm : (rightRegularEquiv h⁻¹).symm (δ g) = δ (g * h⁻¹) := by
      have h1 : (rightRegularEquiv h⁻¹).symm (δ g) =
          (rightRegularEquiv h : L2Group Γ →L[ℂ] L2Group Γ) (δ g) := by
        simpa [inv_inv] using
          congrArg (fun S : L2Group Γ →L[ℂ] L2Group Γ ↦ S (δ g))
            (rightRegularEquiv_symm_eq (Γ := Γ) h⁻¹)
      rw [h1, rightRegularEquiv_apply_single]
    rw [hsymm]
    simp only [δ, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    rfl
  let φ : Γ → ℂ := fun g ↦ (Real.exp (-(t * (FreeGroup.wordLength g : ℝ))) : ℂ)
  let a : Γ → ℂ := fun g ↦ φ g * c g
  let w : Γ → ℝ := fun g ↦ ‖a g‖ ^ 2 * (1 + (FreeGroup.wordLength g : ℝ)) ^ 4
  have hw_nonneg : ∀ g : Γ, 0 ≤ w g := fun _ ↦ by positivity
  obtain ⟨C, _, hC⟩ := cstar_exp_wordLength_bound ht
  have hw_le : ∀ g : Γ, w g ≤ C * ‖c g‖ ^ 2 := fun g ↦ by
    have hφnorm : ‖φ g‖ ^ 2 = Real.exp (-(2 * t * (FreeGroup.wordLength g : ℝ))) := by
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1; ring
    have hw_eq : w g =
        (Real.exp (-(2 * t * (FreeGroup.wordLength g : ℝ))) *
          (1 + (FreeGroup.wordLength g : ℝ)) ^ 4) * ‖c g‖ ^ 2 := by
      simp only [w, a, norm_mul, mul_pow, hφnorm]; ring
    rw [hw_eq]
    exact mul_le_mul_of_nonneg_right (hC (FreeGroup.wordLength g)) (sq_nonneg _)
  have hc_sum : Summable fun g : Γ ↦ ‖c g‖ ^ 2 := by
    have h := (lp.memℓp (T (δ 1))).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simpa [c] using h
  have hw_sum : Summable w :=
    Summable.of_nonneg_of_le hw_nonneg hw_le (hc_sum.mul_left C)
  let B : ℕ → Finset Γ := fun R ↦ (FreeGroup.finite_wordLength_le R).toFinset
  let f : ℕ → Γ →₀ ℂ := fun R ↦ ∑ g ∈ B R, Finsupp.single g (a g)
  have hf_apply : ∀ (R : ℕ) (g : Γ), f R g = if g ∈ B R then a g else 0 := fun R g ↦ by
    change (∑ k ∈ B R, Finsupp.single k (a k)) g = _
    rw [Finset.sum_apply']
    simp [Finsupp.single_apply]
  let xSeq : ℕ → ReducedGroupCStarAlgebra Γ := fun R ↦
    (f R).sum fun g z ↦
      z • (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ)
  have hx_sub : ∀ R : ℕ, ReducedGroupCStarAlgebra.subtype Γ (xSeq R) = leftConvFreeGroup (f R) :=
    fun R ↦ (leftConvFreeGroup_eq_subtype (f R)).symm
  have hx_cauchy : CauchySeq xSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < (ε / 2) ^ 2 := by positivity
    have htail : ∃ s₀ : Finset Γ, ∀ s : Finset Γ, Disjoint s s₀ →
        ∑ g ∈ s, w g < (ε / 2) ^ 2 := by
      have hhas : Filter.Tendsto (fun s : Finset Γ ↦ ∑ g ∈ s, w g) Filter.atTop
          (nhds (∑' g : Γ, w g)) := hw_sum.hasSum
      rw [Metric.tendsto_atTop] at hhas
      obtain ⟨s₀, hs₀⟩ := hhas ((ε / 2) ^ 2) hδ
      refine ⟨s₀, fun s hdisj ↦ ?_⟩
      have h1 := hs₀ (s₀ ∪ s) Finset.subset_union_left
      have h2 := hs₀ s₀ Finset.Subset.rfl
      rw [Real.dist_eq] at h1 h2
      have hle_sum : ∑ g ∈ s₀ ∪ s, w g ≤ ∑' g, w g :=
        hw_sum.sum_le_tsum (s₀ ∪ s) fun g _ ↦ hw_nonneg g
      have hle_sum₀ : ∑ g ∈ s₀, w g ≤ ∑' g, w g :=
        hw_sum.sum_le_tsum s₀ fun g _ ↦ hw_nonneg g
      rw [abs_of_nonpos (sub_nonpos.mpr hle_sum), neg_sub] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr hle_sum₀), neg_sub] at h2
      have hunion : ∑ g ∈ s₀ ∪ s, w g = ∑ g ∈ s₀, w g + ∑ g ∈ s, w g :=
        Finset.sum_union hdisj.symm
      linarith
    obtain ⟨s₀, hs₀⟩ := htail
    let N : ℕ := s₀.sup FreeGroup.wordLength
    refine ⟨N, fun R₁ hR₁ R₂ hR₂ ↦ ?_⟩
    have hdiff_supp : (f R₁ - f R₂).support ⊆ (B R₁ \ B R₂) ∪ (B R₂ \ B R₁) := by
      intro g hg
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, hf_apply, hf_apply] at hg
      by_cases h1 : g ∈ B R₁ <;> by_cases h2 : g ∈ B R₂ <;> simp [h1, h2] at hg ⊢
    have hdisj : Disjoint ((f R₁ - f R₂).support) s₀ := by
      rw [Finset.disjoint_left]
      intro g hg hgs₀
      have hmem := hdiff_supp hg
      have hleN : FreeGroup.wordLength g ≤ N := Finset.le_sup hgs₀
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hmem
      rcases hmem with ⟨_, hnot2⟩ | ⟨_, hnot1⟩
      · apply hnot2
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact hleN.trans hR₂
      · apply hnot1
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact hleN.trans hR₁
    have hsum_lt : ∑ g ∈ (f R₁ - f R₂).support, ‖(f R₁ - f R₂) g‖ ^ 2 *
        (1 + (FreeGroup.wordLength g : ℝ)) ^ 4 < (ε / 2) ^ 2 := by
      have hle_w : ∑ g ∈ (f R₁ - f R₂).support, ‖(f R₁ - f R₂) g‖ ^ 2 *
          (1 + (FreeGroup.wordLength g : ℝ)) ^ 4 ≤
          ∑ g ∈ (f R₁ - f R₂).support, w g := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hmem := hdiff_supp hg
        rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hmem
        rw [Finsupp.sub_apply, hf_apply, hf_apply]
        rcases hmem with ⟨h1, hnot2⟩ | ⟨h2, hnot1⟩
        · simp [h1, hnot2, w]
        · simp [h2, hnot1, w]
      exact hle_w.trans_lt (hs₀ _ hdisj)
    have hdist : dist (xSeq R₁) (xSeq R₂) = ‖leftConvFreeGroup (f R₁ - f R₂)‖ := by
      have hsub_f : leftConvFreeGroup (f R₁) - leftConvFreeGroup (f R₂) =
          leftConvFreeGroup (f R₁ - f R₂) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (leftConvFreeGroup (f R₂)),
          ← neg_one_smul ℂ (f R₂), ← leftConvFreeGroup_smul, ← leftConvFreeGroup_add]
      rw [dist_eq_norm, ← ReducedGroupCStarAlgebra.norm_subtype, map_sub, hx_sub R₁, hx_sub R₂,
        hsub_f]
    rw [hdist]
    have hhaag := haagerup_ineq_freeGroup_finTwo (f R₁ - f R₂)
    have hsqrt : 2 * Real.sqrt (∑ g ∈ (f R₁ - f R₂).support, ‖(f R₁ - f R₂) g‖ ^ 2 *
        (1 + (FreeGroup.wordLength g : ℝ)) ^ 4) < ε := by
      have hsq_lt := (Real.sqrt_lt' (by linarith)).mpr hsum_lt
      linarith
    exact hhaag.trans_lt hsqrt
  obtain ⟨x, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hsub_tendsto : Filter.Tendsto (fun R ↦ leftConvFreeGroup (f R)) Filter.atTop
      (nhds (ReducedGroupCStarAlgebra.subtype Γ x)) := by
    have h1 := ReducedGroupCStarAlgebra.subtype_isometry.continuous.tendsto x |>.comp hx_tendsto
    refine h1.congr fun R ↦ ?_
    exact hx_sub R
  refine ⟨x, ?_⟩
  refine eq_of_single_inner_eq fun g h ↦ ?_
  have hcoeff_R : ∀ᶠ R in Filter.atTop,
      ⟪δ g, leftConvFreeGroup (f R) (δ h)⟫_ℂ =
        φ (g * h⁻¹) * ⟪δ g, T (δ h)⟫_ℂ := by
    rw [Filter.eventually_atTop]
    refine ⟨FreeGroup.wordLength (g * h⁻¹), fun R hR ↦ ?_⟩
    have hmem : g * h⁻¹ ∈ B R := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hR
    have hleft : leftConvFreeGroup (f R) (δ h) =
        ∑ k ∈ (f R).support, f R k • δ (k * h) := by
      rw [leftConvFreeGroup_def, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply]
      congr 1
      ext y
      change (PaperLib.leftRegularCLM Γ k) (δ h) y = (δ (k * h)) y
      rw [PaperLib.leftRegularCLM_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
        Pi.single_apply]
      simp only [inv_mul_eq_iff_eq_mul]
    rw [hleft, inner_sum]
    have hterm : ∀ k ∈ (f R).support,
        ⟪δ g, f R k • δ (k * h)⟫_ℂ = if k = g * h⁻¹ then f R k else 0 := fun k _ ↦ by
      rw [inner_smul_right, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
        lp.single_apply, Pi.single_apply]
      by_cases hgk : g = k * h
      · have hk : k = g * h⁻¹ := eq_mul_inv_of_mul_eq hgk.symm
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hgk hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hk hnot), mul_one]
      · have hk : k ≠ g * h⁻¹ := fun hEq ↦ hgk (by simp [hEq])
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hgk),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hk), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hsupp : g * h⁻¹ ∈ (f R).support
    · simp only [hsupp, ↓reduceIte, hf_apply, hmem, a, hT_coeff g h]
    · have ha0 : a (g * h⁻¹) = 0 := by
        have hf0 := Finsupp.notMem_support_iff.mp hsupp
        rwa [hf_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd hmem hnot)] at hf0
      simp only [hsupp, ↓reduceIte, hT_coeff g h]
      exact ha0.symm
  have hlim_inner : Filter.Tendsto (fun R ↦ ⟪δ g, leftConvFreeGroup (f R) (δ h)⟫_ℂ)
      Filter.atTop (nhds ⟪δ g, ReducedGroupCStarAlgebra.subtype Γ x (δ h)⟫_ℂ) := by
    have hev : Filter.Tendsto (fun R ↦ leftConvFreeGroup (f R) (δ h)) Filter.atTop
        (nhds (ReducedGroupCStarAlgebra.subtype Γ x (δ h))) :=
      (ContinuousLinearMap.apply ℂ (L2Group Γ) (δ h)).continuous.tendsto _ |>.comp hsub_tendsto
    exact (continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto _ |>.comp hev
  have hconst_lim : Filter.Tendsto (fun _ : ℕ ↦ φ (g * h⁻¹) * ⟪δ g, T (δ h)⟫_ℂ)
      Filter.atTop (nhds (φ (g * h⁻¹) * ⟪δ g, T (δ h)⟫_ℂ)) := tendsto_const_nhds
  have hEq : ⟪δ g, ReducedGroupCStarAlgebra.subtype Γ x (δ h)⟫_ℂ =
      φ (g * h⁻¹) * ⟪δ g, T (δ h)⟫_ℂ :=
    tendsto_nhds_unique hlim_inner (hconst_lim.congr' (hcoeff_R.mono fun _ h ↦ h.symm))
  rw [hEq]
  exact (herzSchurUCPMap_matrixCoeff φ (isUnitalMatrixPosDef_exp_neg_mul_wordLength ht.le)
    T g h).symm

private noncomputable def haagerupExpTime (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma haagerupExpTime_pos (n : ℕ) : 0 < haagerupExpTime n := by
  dsimp [haagerupExpTime]; positivity

private noncomputable def haagerupExpKernel (n : ℕ) (g : FreeGroup (Fin 2)) : ℂ :=
  (Real.exp (-(haagerupExpTime n * (FreeGroup.wordLength g : ℝ))) : ℂ)

private noncomputable def haagerupExpChoose {B : Type*} [CStarAlgebra B]
    (E : UCPMap B (L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))))
    (hE_comm : ∀ (b : B) (k : FreeGroup (Fin 2)),
      E b * (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) =
      (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) * E b)
    (n : ℕ) (b : B) : ReducedGroupCStarAlgebra (FreeGroup (Fin 2)) :=
  (haagerup_exp_ucpMap_mem_range_subtype (E b) (hE_comm b) (haagerupExpTime_pos n)).choose

private lemma subtype_haagerupExpChoose {B : Type*} [CStarAlgebra B]
    (E : UCPMap B (L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))))
    (hE_comm : ∀ (b : B) (k : FreeGroup (Fin 2)),
      E b * (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) =
      (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) * E b)
    (n : ℕ) (b : B) :
    ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))
        (haagerupExpChoose E hE_comm n b) =
      herzSchurUCPMap (haagerupExpKernel n)
        (isUnitalMatrixPosDef_exp_neg_mul_wordLength (haagerupExpTime_pos n).le) (E b) :=
  (haagerup_exp_ucpMap_mem_range_subtype (E b) (hE_comm b) (haagerupExpTime_pos n)).choose_spec

private noncomputable def haagerupExpUCPMap {B : Type*} [CStarAlgebra B]
    (E : UCPMap B (L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))))
    (hE_comm : ∀ (b : B) (k : FreeGroup (Fin 2)),
      E b * (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) =
      (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) * E b)
    (n : ℕ) :
    UCPMap B (ReducedGroupCStarAlgebra (FreeGroup (Fin 2))) where
  toLinearMap :=
    { toFun := haagerupExpChoose E hE_comm n
      map_add' := fun b₁ b₂ ↦ ReducedGroupCStarAlgebra.subtype_injective <| by
        rw [map_add, subtype_haagerupExpChoose, subtype_haagerupExpChoose,
          subtype_haagerupExpChoose, map_add, map_add]
      map_smul' := fun c b ↦ ReducedGroupCStarAlgebra.subtype_injective <| by
        rw [map_smul, subtype_haagerupExpChoose, subtype_haagerupExpChoose, map_smul, map_smul]
        rfl }
  map_one' := ReducedGroupCStarAlgebra.subtype_injective <| by
    change ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))
      (haagerupExpChoose E hE_comm n 1) =
      ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2)) 1
    rw [subtype_haagerupExpChoose, E.map_one, UCPMap.map_one, map_one]
  map_cstarMatrix_nonneg' := fun {oB sB oA sA} k X hX ↦ by
    let Γ := FreeGroup (Fin 2)
    let A := ReducedGroupCStarAlgebra Γ
    let M : UCPMap (L2Group Γ →L[ℂ] L2Group Γ) (L2Group Γ →L[ℂ] L2Group Γ) :=
      herzSchurUCPMap (haagerupExpKernel n)
        (isUnitalMatrixPosDef_exp_neg_mul_wordLength (haagerupExpTime_pos n).le)
    let sub := ReducedGroupCStarAlgebra.subtype Γ
    let subMat : CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ]
        CStarMatrix (Fin k) (Fin k) (L2Group Γ →L[ℂ] L2Group Γ) :=
      { toFun := fun Z ↦ Z.map sub
        map_one' := by
          refine CStarMatrix.ext fun i j ↦ ?_
          simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
          split_ifs <;> simp
        map_mul' := fun Z₁ Z₂ ↦ by
          refine CStarMatrix.ext fun i j ↦ ?_
          simp [CStarMatrix.mul_apply, map_sum, map_mul]
        map_zero' := by refine CStarMatrix.ext fun i j ↦ ?_; simp
        map_add' := fun Z₁ Z₂ ↦ by
          refine CStarMatrix.ext fun i j ↦ ?_; simp [map_add]
        commutes' := fun c ↦ by
          refine CStarMatrix.ext fun i j ↦ ?_
          simp only [CStarMatrix.map_apply, Algebra.algebraMap_eq_smul_one,
            CStarMatrix.smul_apply, CStarMatrix.one_apply]
          split_ifs <;> simp
        map_star' := fun Z ↦ by
          refine CStarMatrix.ext fun i j ↦ ?_
          rw [CStarMatrix.map_apply, CStarMatrix.star_apply, CStarMatrix.star_apply,
            CStarMatrix.map_apply, map_star] }
    have hsub_inj : Function.Injective subMat := fun Z₁ Z₂ hZ ↦ by
      refine CStarMatrix.ext fun i j ↦ ?_
      exact ReducedGroupCStarAlgebra.subtype_injective
        (congrArg (fun M : CStarMatrix (Fin k) (Fin k) (L2Group Γ →L[ℂ] L2Group Γ) ↦ M i j) hZ)
    rw [← NonUnitalStarAlgHom.map_le_map_iff subMat hsub_inj, map_zero]
    have hmap_eq : (X.map fun b ↦ haagerupExpChoose E hE_comm n b).map sub = X.map (M.comp E) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      simp only [CStarMatrix.map_apply, UCPMap.comp_apply]
      exact subtype_haagerupExpChoose E hE_comm n (X i j)
    change 0 ≤ (X.map fun b ↦ haagerupExpChoose E hE_comm n b).map sub
    rw [hmap_eq]
    exact (M.comp E).map_cstarMatrix_nonneg k X hX

private lemma haagerupExpUCPMap_apply_ofGroup {B : Type*} [CStarAlgebra B]
    (ι : ReducedGroupCStarAlgebra (FreeGroup (Fin 2)) →⋆ₐ[ℂ] B)
    (E : UCPMap B (L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))))
    (hE_iota : ∀ a : ReducedGroupCStarAlgebra (FreeGroup (Fin 2)),
      E (ι a) = ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2)) a)
    (hE_comm : ∀ (b : B) (k : FreeGroup (Fin 2)),
      E b * (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) =
      (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) * E b)
    (n : ℕ) (g : FreeGroup (Fin 2)) :
    haagerupExpUCPMap E hE_comm n
        (ι (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
          ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))) =
      haagerupExpKernel n g •
        (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
          ReducedGroupCStarAlgebra (FreeGroup (Fin 2))) := by
  refine ReducedGroupCStarAlgebra.subtype_injective ?_
  change ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2))
      (haagerupExpChoose E hE_comm n _) =
    ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2)) (haagerupExpKernel n g • _)
  rw [subtype_haagerupExpChoose, hE_iota, map_smul, ReducedGroupCStarAlgebra.subtype_ofGroup]
  refine eq_of_single_inner_eq fun x y ↦ ?_
  erw [herzSchurUCPMap_matrixCoeff]
  rw [smul_apply, inner_smul_right, leftRegularUnitary_apply_single, lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, lp.single_apply, Pi.single_apply]
  by_cases hxy : x = g * y
  · have hmul : x * y⁻¹ = g := by subst hxy; simp
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hxy hnot), hmul]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hxy), mul_zero, mul_zero]

private lemma dense_span_ofGroup_reducedGroupCStarAlgebra (Γ : Type*) [Group Γ] :
    (Submodule.span ℂ
      (Set.range fun g : Γ ↦ (ReducedGroupCStarAlgebra.ofGroup Γ g :
        ReducedGroupCStarAlgebra Γ))).topologicalClosure = ⊤ := by
  have hdense_alg : DenseRange
      ((canonicalQuotient Γ).comp (GroupCStarAlgebra.ofGroupAlgebra Γ)) :=
    (surjective_canonicalQuotient Γ).denseRange.comp
      GroupCStarAlgebra.denseRange_ofGroupAlgebra
      (UCPMap.ofStarAlgHom (canonicalQuotient Γ)).toContinuousLinearMap.continuous
  have hrange_le : Set.range ((canonicalQuotient Γ).comp (GroupCStarAlgebra.ofGroupAlgebra Γ)) ⊆
      (Submodule.span ℂ (Set.range fun g : Γ ↦ (ReducedGroupCStarAlgebra.ofGroup Γ g :
        ReducedGroupCStarAlgebra Γ)) : Set (ReducedGroupCStarAlgebra Γ)) := by
    rintro _ ⟨f, rfl⟩
    rw [GroupAlgebra.eq_sum_support_smul_single_one f, map_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, ?_⟩)
    change (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ) =
      canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ (GroupAlgebra.single g 1))
    rw [ReducedGroupCStarAlgebra.coe_ofGroup, GroupCStarAlgebra.coe_ofGroup]
  rw [SetLike.ext'_iff, Submodule.topologicalClosure_coe, Submodule.top_coe]
  exact Dense.closure_eq (hdense_alg.mono hrange_le)

private lemma ucpMap_tendsto_of_ofGroup {B : Type*} [CStarAlgebra B]
    (ι : ReducedGroupCStarAlgebra (FreeGroup (Fin 2)) →⋆ₐ[ℂ] B)
    (En : ℕ → UCPMap B (ReducedGroupCStarAlgebra (FreeGroup (Fin 2))))
    (hgen : ∀ g : FreeGroup (Fin 2),
      Filter.Tendsto
        (fun n : ℕ ↦ En n (ι (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
          ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))))
        Filter.atTop
        (nhds (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
          ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))))
    (a : ReducedGroupCStarAlgebra (FreeGroup (Fin 2))) :
    Filter.Tendsto (fun n : ℕ ↦ En n (ι a)) Filter.atTop (nhds a) := by
  let Γ := FreeGroup (Fin 2)
  let A := ReducedGroupCStarAlgebra Γ
  let S : Submodule ℂ A :=
    { carrier := {x : A | Filter.Tendsto (fun n : ℕ ↦ En n (ι x)) Filter.atTop (nhds x)}
      add_mem' := fun hx hy ↦ by simpa only [Set.mem_ofPred_eq, map_add] using hx.add hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact tendsto_const_nhds
      smul_mem' := fun c {x} hx ↦ by
        simpa only [Set.mem_ofPred_eq, map_smul] using (tendsto_const_nhds (x := c)).smul hx }
  have hdense : S.topologicalClosure = ⊤ := by
    have hspan : Submodule.span ℂ
        (Set.range fun g : Γ ↦ (ReducedGroupCStarAlgebra.ofGroup Γ g : A)) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact hgen g
    exact top_le_iff.mp
      ((dense_span_ofGroup_reducedGroupCStarAlgebra Γ) ▸ Submodule.topologicalClosure_mono hspan)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem_clos : a ∈ closure (S : Set A) := by
    rw [← Submodule.topologicalClosure_coe, hdense]
    exact Submodule.mem_top
  obtain ⟨a₀, ha₀_mem, ha₀_dist⟩ :=
    Metric.mem_closure_iff.mp hmem_clos (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha₀_mem (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hEn_norm : ‖En n (ι (a - a₀))‖ ≤ ‖a - a₀‖ :=
    ((En n).norm_apply_le _).trans ((UCPMap.ofStarAlgHom ι).norm_apply_le _)
  have htri₁ := norm_add_le (En n (ι (a - a₀)) + (En n (ι a₀) - a₀)) (a₀ - a)
  have htri₂ := norm_add_le (En n (ι (a - a₀))) (En n (ι a₀) - a₀)
  have hrev : ‖a₀ - a‖ = ‖a - a₀‖ := norm_sub_rev _ _
  calc dist (En n (ι a)) a
      = ‖En n (ι a) - a‖ := dist_eq_norm _ _
    _ = ‖En n (ι (a - a₀)) + (En n (ι a₀) - a₀) + (a₀ - a)‖ := by
        rw [map_sub, map_sub]; abel_nf
    _ ≤ ‖En n (ι (a - a₀))‖ + ‖En n (ι a₀) - a₀‖ + ‖a₀ - a‖ := by linarith
    _ ≤ ‖a - a₀‖ + ‖En n (ι a₀) - a₀‖ + ‖a - a₀‖ := by linarith [hEn_norm, hrev]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 : ‖a - a₀‖ < ε / 3 := by simpa [dist_eq_norm] using ha₀_dist
        have h2 : ‖En n (ι a₀) - a₀‖ < ε / 3 := by simpa [dist_eq_norm] using hN n hn
        linarith
    _ = ε := by ring

private lemma haagerupExpKernel_tendsto (g : FreeGroup (Fin 2)) :
    Filter.Tendsto (fun n : ℕ ↦ haagerupExpKernel n g) Filter.atTop (nhds (1 : ℂ)) := by
  have ht_lim : Filter.Tendsto haagerupExpTime Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have harg : Filter.Tendsto
      (fun n : ℕ ↦ -(haagerupExpTime n * (FreeGroup.wordLength g : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (ht_lim.mul_const (FreeGroup.wordLength g : ℝ)).neg
  have hexp : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-(haagerupExpTime n * (FreeGroup.wordLength g : ℝ))))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp harg
    simpa [Function.comp_def] using h
  have hc := (Complex.continuous_ofReal.tendsto 1).comp hexp
  simpa [haagerupExpKernel, Function.comp_def] using hc

/-- Any unital $*$-homomorphism out of $C^*_r(\mathbf{F}_2)$ admitting a u.c.p. map into the
commutant of the right regular representation that restricts to the canonical inclusion on
$C^*_r(\mathbf{F}_2)$ is relatively weakly injective. -/
theorem isRelativelyWeaklyInjective_of_commute_rightRegular_ucp
    {B : Type*} [CStarAlgebra B]
    (ι : ReducedGroupCStarAlgebra (FreeGroup (Fin 2)) →⋆ₐ[ℂ] B)
    (E : UCPMap B (L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))))
    (hE_iota : ∀ a : ReducedGroupCStarAlgebra (FreeGroup (Fin 2)),
      E (ι a) = ReducedGroupCStarAlgebra.subtype (FreeGroup (Fin 2)) a)
    (hE_comm : ∀ (b : B) (k : FreeGroup (Fin 2)),
      E b * (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) =
      (rightRegularEquiv k :
        L2Group (FreeGroup (Fin 2)) →L[ℂ] L2Group (FreeGroup (Fin 2))) * E b) :
    IsRelativelyWeaklyInjective ι := by
  let ω : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  let En := haagerupExpUCPMap E hE_comm
  let Φ : UCPBidualMap B (ReducedGroupCStarAlgebra (FreeGroup (Fin 2))) :=
    UCPBidualMap.ultralimit ω fun n ↦ UCPBidualMap.ofUCPMap (En n)
  have hgen : ∀ g : FreeGroup (Fin 2),
      Filter.Tendsto
        (fun n : ℕ ↦ En n (ι (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
          ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))))
        Filter.atTop
        (nhds (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
          ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))) := fun g ↦ by
    simp_rw [En, haagerupExpUCPMap_apply_ofGroup ι E hE_iota hE_comm]
    have hsm := (haagerupExpKernel_tendsto g).smul
      (tendsto_const_nhds (x := (ReducedGroupCStarAlgebra.ofGroup (FreeGroup (Fin 2)) g :
        ReducedGroupCStarAlgebra (FreeGroup (Fin 2)))))
    simpa [one_smul] using hsm
  refine isRelativelyWeaklyInjective_iff.mpr ⟨Φ, ?_⟩
  rw [isWeakConditionalExpectation_iff]
  intro a
  ext f
  have h1 := UCPBidualMap.ultralimit_apply_eval_tendsto ω
    (fun n ↦ UCPBidualMap.ofUCPMap (En n)) (ι a) f
  have h2 : Filter.Tendsto (fun n : ℕ ↦ f (En n (ι a))) (ω : Filter ℕ) (nhds (f a)) :=
    (f.continuous.tendsto a |>.comp (ucpMap_tendsto_of_ofGroup ι En hgen a)).mono_left
      (Ultrafilter.of_le _)
  rw [evalBidual_apply]
  exact tendsto_nhds_unique h1 h2

end HaagerupFreeGroup

/-! ### 3. Ping-Pong Embedding $\mathbf{F}_{\mathbb{N}} \hookrightarrow \mathbf{F}_2$ -/

section PingPongFreeGroup

/-- The ping-pong homomorphism `FreeGroup ℕ →* FreeGroup (Fin 2)` sending `n` to
$a^{n+1} b a^{-(n+1)}$ where $a = \mathrm{of}(0)$ and $b = \mathrm{of}(1)$. -/
def pingPongFreeNatHom : FreeGroup ℕ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n : ℕ ↦
    FreeGroup.of (0 : Fin 2) ^ (n + 1 : ℤ) * FreeGroup.of (1 : Fin 2) *
      FreeGroup.of (0 : Fin 2) ^ (-(n + 1 : ℤ))

theorem pingPongFreeNatHom_of (n : ℕ) :
    pingPongFreeNatHom (FreeGroup.of n) =
      FreeGroup.of (0 : Fin 2) ^ (n + 1 : ℤ) * FreeGroup.of (1 : Fin 2) *
        FreeGroup.of (0 : Fin 2) ^ (-(n + 1 : ℤ)) :=
  FreeGroup.lift_apply_of

private def pingPongGap (m n : ℕ) : List (Fin 2 × Bool) :=
  if m < n then List.replicate (n - m) ((0 : Fin 2), true)
  else List.replicate (m - n) ((0 : Fin 2), false)

private def pingPongTail (m : ℕ) (L : List (ℕ × Bool)) : List (Fin 2 × Bool) :=
  List.rec (fun m ↦ List.replicate (m + 1) ((0 : Fin 2), false))
    (fun (p : ℕ × Bool) _ ih m ↦ pingPongGap m p.1 ++ ([((1 : Fin 2), p.2)] ++ ih p.1)) L m

private def pingPongWord : List (ℕ × Bool) → List (Fin 2 × Bool)
  | [] => []
  | (m, ε) :: rest =>
      List.replicate (m + 1) ((0 : Fin 2), true) ++ ([((1 : Fin 2), ε)] ++ pingPongTail m rest)

private lemma isReduced_replicate (a : Fin 2 × Bool) (n : ℕ) :
    FreeGroup.IsReduced (List.replicate n a) := by
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    rw [List.replicate_succ]
    refine List.IsChain.cons ih fun y hy ↦ ?_
    rw [List.head?_replicate] at hy
    split_ifs at hy with hn
    · cases hy
    · rw [Option.mem_some_iff] at hy
      subst hy
      intro _
      rfl

private lemma isReduced_pingPongTail (m : ℕ) (ε : Bool) (rest : List (ℕ × Bool))
    (hred : FreeGroup.IsReduced ((m, ε) :: rest)) :
    FreeGroup.IsReduced ([((1 : Fin 2), ε)] ++ pingPongTail m rest) := by
  induction rest generalizing m ε with
  | nil =>
    change FreeGroup.IsReduced (((1 : Fin 2), ε) :: List.replicate (m + 1) ((0 : Fin 2), false))
    refine List.IsChain.cons (isReduced_replicate _ _) fun y hy ↦ ?_
    rw [List.head?_replicate] at hy
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Option.mem_some_iff] at hy
    subst hy
    intro h
    simp at h
  | cons p rest' ih =>
    rcases p with ⟨n, δ⟩
    have hcons := List.isChain_cons.mp hred
    have htail := ih n δ hcons.2
    change List.IsChain (fun a b : Fin 2 × Bool ↦ a.1 = b.1 → a.2 = b.2)
      (((1 : Fin 2), ε) :: (pingPongGap m n ++ ([((1 : Fin 2), δ)] ++ pingPongTail n rest')))
    rw [List.isChain_cons]
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · by_cases hmn : m < n
      · have hgap : pingPongGap m n =
            ((0 : Fin 2), true) :: List.replicate (n - m - 1) ((0 : Fin 2), true) := by
          rw [pingPongGap, ite_eq_left_iff.mpr (fun hnot ↦ absurd hmn hnot),
            ← List.replicate_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hmn)]
        rw [hgap, List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
        subst hy
        intro h; simp at h
      · by_cases hnm : n < m
        · have hgap : pingPongGap m n =
              ((0 : Fin 2), false) :: List.replicate (m - n - 1) ((0 : Fin 2), false) := by
            rw [pingPongGap, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hmn),
              ← List.replicate_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hnm)]
          rw [hgap, List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
          subst hy
          intro h; simp at h
        · have heq : m = n := Nat.le_antisymm (Nat.le_of_not_gt hnm) (Nat.le_of_not_gt hmn)
          subst heq
          have hgap : pingPongGap m m = [] := by simp [pingPongGap]
          rw [hgap, List.nil_append, List.singleton_append, List.head?_cons,
            Option.mem_some_iff] at hy
          rw [← hy]
          intro _
          exact hcons.1 (m, δ) rfl rfl
    · rw [List.isChain_append]
      refine ⟨?_, htail, fun x hx y hy ↦ ?_⟩
      · simp only [pingPongGap]
        split_ifs <;> exact isReduced_replicate _ _
      · by_cases hmn : m < n
        · have hne : n - m ≠ 0 := Nat.sub_ne_zero_of_lt hmn
          rw [pingPongGap, ite_eq_left_iff.mpr (fun hnot ↦ absurd hmn hnot),
            List.getLast?_replicate, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne),
            Option.mem_some_iff] at hx
          subst hx
          simp only [List.singleton_append, List.head?_cons, Option.mem_some_iff] at hy
          subst hy
          intro h; simp at h
        · by_cases hnm : n < m
          · have hne : m - n ≠ 0 := Nat.sub_ne_zero_of_lt hnm
            rw [pingPongGap, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hmn),
              List.getLast?_replicate, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne),
              Option.mem_some_iff] at hx
            subst hx
            simp only [List.singleton_append, List.head?_cons, Option.mem_some_iff] at hy
            subst hy
            intro h; simp at h
          · have heq : m = n := Nat.le_antisymm (Nat.le_of_not_gt hnm) (Nat.le_of_not_gt hmn)
            simp [pingPongGap, heq] at hx

private lemma isReduced_pingPongWord {L : List (ℕ × Bool)} (hred : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (pingPongWord L) := by
  cases L with
  | nil => exact List.isChain_nil
  | cons p rest =>
    rcases p with ⟨m, ε⟩
    change FreeGroup.IsReduced
      (List.replicate (m + 1) ((0 : Fin 2), true) ++ ([((1 : Fin 2), ε)] ++ pingPongTail m rest))
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨isReduced_replicate _ _, isReduced_pingPongTail m ε rest hred, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_replicate] at hx
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Option.mem_some_iff] at hx
    subst hx
    simp only [List.singleton_append, List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    intro h; simp at h

private lemma mk_replicate_true (a : Fin 2) (k : ℕ) :
    FreeGroup.mk (List.replicate k (a, true)) = FreeGroup.of a ^ (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcons : List.replicate (k + 1) (a, true) = [(a, true)] ++ List.replicate k (a, true) := rfl
    rw [hcons, ← FreeGroup.mul_mk]
    have h1 : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
    rw [h1, ih, zpow_natCast, zpow_natCast, pow_succ']

private lemma mk_replicate_false (a : Fin 2) (k : ℕ) :
    FreeGroup.mk (List.replicate k (a, false)) = FreeGroup.of a ^ (-(k : ℤ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcons : List.replicate (k + 1) (a, false) = [(a, false)] ++ List.replicate k (a, false) :=
      rfl
    rw [hcons, ← FreeGroup.mul_mk]
    have h1 : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
    rw [h1, ih, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ, mul_inv_rev]

private lemma mk_pingPongGap (m n : ℕ) :
    FreeGroup.mk (pingPongGap m n) =
      FreeGroup.of (0 : Fin 2) ^ (-(m + 1 : ℤ)) * FreeGroup.of (0 : Fin 2) ^ (n + 1 : ℤ) := by
  simp only [pingPongGap]
  split_ifs with hmn
  · rw [mk_replicate_true, ← zpow_add]
    congr 1; omega
  · rw [mk_replicate_false, ← zpow_add]
    congr 1; omega

private lemma mk_pingPongTail (m : ℕ) (rest : List (ℕ × Bool)) :
    FreeGroup.mk (pingPongTail m rest) =
      FreeGroup.of (0 : Fin 2) ^ (-(m + 1 : ℤ)) * pingPongFreeNatHom (FreeGroup.mk rest) := by
  induction rest generalizing m with
  | nil =>
    simp only [pingPongTail, mk_replicate_false]
    have h1 : FreeGroup.mk ([] : List (ℕ × Bool)) = 1 := rfl
    rw [h1, map_one, mul_one]
    push_cast
    rfl
  | cons p rest' ih =>
    rcases p with ⟨n, δ⟩
    change FreeGroup.mk (pingPongGap m n ++ ([((1 : Fin 2), δ)] ++ pingPongTail n rest')) = _
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_pingPongGap, ih n]
    have hsplit : ((n, δ) :: rest' : List (ℕ × Bool)) = [(n, δ)] ++ rest' := rfl
    rw [hsplit, ← FreeGroup.mul_mk, map_mul]
    have hgen : pingPongFreeNatHom (FreeGroup.mk [(n, δ)]) =
        FreeGroup.of (0 : Fin 2) ^ (n + 1 : ℤ) * FreeGroup.mk [((1 : Fin 2), δ)] *
          FreeGroup.of (0 : Fin 2) ^ (-(n + 1 : ℤ)) := by
      cases δ
      · have hmk : FreeGroup.mk [(n, false)] = (FreeGroup.of n)⁻¹ := rfl
        have hmk1 : FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
        rw [hmk, map_inv, pingPongFreeNatHom_of, hmk1]
        group
      · have hmk : FreeGroup.mk [(n, true)] = FreeGroup.of n := rfl
        have hmk1 : FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of (1 : Fin 2) := rfl
        rw [hmk, pingPongFreeNatHom_of, hmk1]
    rw [hgen]
    group

private lemma mk_pingPongWord (L : List (ℕ × Bool)) :
    FreeGroup.mk (pingPongWord L) = pingPongFreeNatHom (FreeGroup.mk L) := by
  cases L with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (ℕ × Bool)) = 1 := rfl
    change FreeGroup.mk [] = pingPongFreeNatHom (FreeGroup.mk [])
    rw [h1, map_one]
    rfl
  | cons p rest =>
    rcases p with ⟨m, ε⟩
    change FreeGroup.mk
      (List.replicate (m + 1) ((0 : Fin 2), true) ++
        ([((1 : Fin 2), ε)] ++ pingPongTail m rest)) = _
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_replicate_true, mk_pingPongTail]
    have hsplit : ((m, ε) :: rest : List (ℕ × Bool)) = [(m, ε)] ++ rest := rfl
    rw [hsplit, ← FreeGroup.mul_mk, map_mul]
    have hgen : pingPongFreeNatHom (FreeGroup.mk [(m, ε)]) =
        FreeGroup.of (0 : Fin 2) ^ (m + 1 : ℤ) * FreeGroup.mk [((1 : Fin 2), ε)] *
          FreeGroup.of (0 : Fin 2) ^ (-(m + 1 : ℤ)) := by
      cases ε
      · have hmk : FreeGroup.mk [(m, false)] = (FreeGroup.of m)⁻¹ := rfl
        have hmk1 : FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
        rw [hmk, map_inv, pingPongFreeNatHom_of, hmk1]
        group
      · have hmk : FreeGroup.mk [(m, true)] = FreeGroup.of m := rfl
        have hmk1 : FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of (1 : Fin 2) := rfl
        rw [hmk, pingPongFreeNatHom_of, hmk1]
    rw [hgen]
    push_cast
    group

/-- `pingPongFreeNatHom` is injective: $\{a^{n+1} b a^{-(n+1)} \mid n \in \mathbb{N}\}$ freely
generates a copy of $\mathbf{F}_{\mathbb{N}}$ inside $\mathbf{F}_2$. -/
theorem injective_pingPongFreeNatHom : Function.Injective pingPongFreeNatHom := by
  rw [injective_iff_map_eq_one']
  intro x
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_one]⟩
  by_contra hx1
  have hne : x.toWord ≠ [] := by
    intro hnil
    exact hx1 (FreeGroup.toWord_eq_nil_iff.mp hnil)
  cases hL : x.toWord with
  | nil => exact hne hL
  | cons p rest =>
    have hred : FreeGroup.IsReduced (pingPongWord x.toWord) :=
      isReduced_pingPongWord FreeGroup.isReduced_toWord
    have hmk : pingPongFreeNatHom x = FreeGroup.mk (pingPongWord x.toWord) := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
      exact (mk_pingPongWord x.toWord).symm
    have hword : (pingPongFreeNatHom x).toWord = pingPongWord x.toWord := by
      rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]
    rw [hx, FreeGroup.toWord_one, hL] at hword
    rcases p with ⟨m, ε⟩
    simp [pingPongWord] at hword

/-- Every countable free group `FreeGroup S` embeds injectively into `FreeGroup (Fin 2)`. -/
theorem exists_injective_freeGroup_finTwo_of_countable (S : Type*) [Countable S] :
    ∃ φ : FreeGroup S →* FreeGroup (Fin 2), Function.Injective φ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  exact ⟨pingPongFreeNatHom.comp (FreeGroup.map f),
    injective_pingPongFreeNatHom.comp (FreeGroup.map_injective hf)⟩

end PingPongFreeGroup

end PaperLib.CStarAlgebra
