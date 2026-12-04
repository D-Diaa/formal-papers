module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveTorsion
public import TauCeti.RingTheory.RootsOfUnity.ZMod

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Growth
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

/-!
# Twisted Eisenstein Series and the Analytic Kummer–Picard Isomorphism on $X_1(L)$

For every integer level $L \ge 5$ and $n \ge 1$, this module constructs weight-$4$
$\chi$-twisted Eisenstein series `twistedE4 χ` for every parabolic-trivial multiplier
$\chi : \Gamma_1(L) \to \mu_n(\mathbb{C})$, proves that their $n$-th powers define holistic
modular forms `twistedE4PowMF hn χ` of weight $4n$ on $\Gamma_1(L)$, deduces surjectivity of the
analytic Kummer homomorphism `kummerMultiplierX1`, and establishes the canonical additive
isomorphisms
$$\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n] \simeq_+
  \mathrm{Hom}_{\mathrm{par}}(\Gamma_1(L), \mu_n(\mathbb{C})) \simeq_+
  \mathrm{Hom}_{\mathbb{Z}}(\ker(\partial_{\Gamma_1(L)}), \mathbb{Z}/n\mathbb{Z})$$
together with the finiteness of $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$, under standard Lean
axioms.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PeriodPair Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.EisensteinSeries TauCeti.Fuchsian TauCeti.ModularGroup TensorProduct UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveTorsion
open scoped Manifold MatrixGroups ModularForm Pointwise Topology
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveKummer

/-! ### 1. Twisted Weight-4 Eisenstein Series for Parabolic Multipliers -/

private def eisWeight {L n : ℕ} (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ))
    (v : Fin 2 → ℤ) : ℂ :=
  let _ : Decidable (∃ γ : ↥(Gamma1 L), (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v 0 ∧
      (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v 1) := Classical.dec _
  if h : ∃ γ : ↥(Gamma1 L), (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v 0 ∧
      (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v 1 then
    (((χ.1 h.choose : rootsOfUnity n ℂ) : ℂˣ) : ℂ)⁻¹
  else 0

private lemma eisWeight_eq_of_mem {L n : ℕ}
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (γ : ↥(Gamma1 L)) :
    eisWeight χ ![(γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1] =
      (((χ.1 γ : rootsOfUnity n ℂ) : ℂˣ) : ℂ)⁻¹ := by
  have hex : ∃ γ' : ↥(Gamma1 L), (γ'.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = γ.1 1 0 ∧
      (γ'.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = γ.1 1 1 := ⟨γ, rfl, rfl⟩
  simp only [eisWeight, Matrix.cons_val_zero, Matrix.cons_val_one, hex, ↓reduceDIte]
  let γ₀ := hex.choose; obtain ⟨h10, h11⟩ := hex.choose_spec
  have hfix : Matrix.SpecialLinearGroup.mapGL ℚ (γ * γ₀⁻¹).1 • (∞ : OnePoint ℚ) =
      (∞ : OnePoint ℚ) := by
    rw [mapGL_rat_smul_infty_iff_one_zero]; change (γ.1 * γ₀.1⁻¹) 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp only [Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    dsimp only [γ₀]; rw [h10, h11]; ring
  have h1 := χ.2 (γ * γ₀⁻¹) (∞ : OnePoint ℚ) hfix
  rw [map_mul, map_inv, mul_inv_eq_one] at h1; rw [h1]

private lemma norm_eisWeight_le_one {L n : ℕ} (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (v : Fin 2 → ℤ) :
    ‖eisWeight χ v‖ ≤ 1 := by
  unfold eisWeight; dsimp only; split_ifs with h
  · rw [norm_inv, Complex.norm_eq_one_of_pow_eq_one (n := n)
      (by simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) ((mem_rootsOfUnity n _).mp (χ.1 h.choose).2))
      hn, inv_one]
  · simp

/-- Weight-$4$ $\chi$-twisted Eisenstein series on the upper half-plane associated to a
parabolic-trivial multiplier $\chi : \Gamma_1(L) \to \mu_n(\mathbb{C})$. -/
def twistedE4 {L n : ℕ} (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (z : ℍ) :
    ℂ :=
  ∑' v : Fin 2 → ℤ, eisWeight χ v * EisensteinSeries.eisSummand 4 v z

private lemma mdifferentiable_twistedE4 {L n : ℕ} (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (twistedE4 χ) := by
  have hloc : TendstoLocallyUniformly
      (fun s : Finset (Fin 2 → ℤ) ↦ (∑ v ∈ s, eisWeight χ v * EisensteinSeries.eisSummand 4 v ·))
      (twistedE4 χ) atTop := by
    simp only [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK; obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
    have hk' : (2 : ℝ) < (4 : ℤ) := by norm_num
    refine (tendstoUniformlyOn_tsum
      (hu := (EisensteinSeries.summable_one_div_norm_rpow hk').mul_left
        (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-4 : ℝ))) (fun v z hz ↦ ?_)).mono HABK
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eisWeight_le_one hn χ v)).trans ?_
    simpa only [EisensteinSeries.eisSummand, one_div, ← _root_.zpow_neg, norm_zpow,
      ← Real.rpow_intCast, Int.cast_neg, Int.cast_ofNat] using
      EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (4 : ℝ)) (by norm_num) v hB hz
  exact TauCeti.UpperHalfPlane.mdifferentiable_of_tendstoLocallyUniformly hloc
    (.of_forall fun _ ↦ UpperHalfPlane.mdifferentiable_iff.mpr (DifferentiableOn.fun_sum
      fun v _ ↦ (EisensteinSeries.eisSummand_extension_differentiableOn 4 v).const_mul _))

private lemma mdifferentiable_twistedE4_slash {L n : ℕ} (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (a : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (twistedE4 χ ∣[(4 : ℤ)] a) := fun z ↦ by
  have hmd := (mdifferentiable_twistedE4 hn χ).comp
    (UpperHalfPlane.mdifferentiable_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ a) (by simp))
  have hden : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ denom a w ^ (-4 : ℤ)) z := by
    rw [UpperHalfPlane.mdifferentiableAt_iff]
    have hlin : DifferentiableAt ℂ
        (fun w : ℂ ↦ ((a 1 0 : ℤ) : ℂ) * w + ((a 1 1 : ℤ) : ℂ)) (z : ℂ) :=
      ((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)
    refine (hlin.zpow (m := (-4 : ℤ))
      (.inl (by simpa [denom] using denom_ne_zero a z))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp_apply, denom, ofComplex_apply_of_im_pos hw]
  have hfun : (twistedE4 χ ∣[(4 : ℤ)] a) =
      (twistedE4 χ ∘ fun τ : ℍ ↦ Matrix.SpecialLinearGroup.mapGL ℝ a • τ) *
        (fun w : ℍ ↦ denom a w ^ (-4 : ℤ)) := by
    ext w; exact ModularForm.SL_slash_apply (twistedE4 χ) a w
  rw [hfun]; exact (hmd z).mul hden

private lemma twistedE4_slash_apply {L n : ℕ}
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (σ : SL(2, ℤ)) (z : ℍ) :
    (twistedE4 χ ∣[(4 : ℤ)] σ) z =
      ∑' v : Fin 2 → ℤ,
        eisWeight χ (v ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
          EisensteinSeries.eisSummand 4 v z := by
  rw [ModularForm.SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ (denom_ne_zero _ z)), twistedE4]
  simp_rw [EisensteinSeries.eisSummand_SL2_apply, mul_left_comm _ (_ ^ (4 : ℤ)), tsum_mul_left,
    mul_comm (_ ^ (4 : ℤ))]
  congr 1
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLinearEquivRight'OfInv (M := ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (σ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have he : e.symm v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = v := e.apply_symm_apply v
  have he' : (e.symm v : Fin 2 → ℤ) = v ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := rfl
  change eisWeight χ (e.symm v) *
      EisensteinSeries.eisSummand 4 (e.symm v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) z = _
  rw [he, he']

private lemma twistedE4_slash_gamma1 {L n : ℕ}
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (γ : ↥(Gamma1 L)) :
    twistedE4 χ ∣[(4 : ℤ)] γ.1 = (((χ.1 γ : rootsOfUnity n ℂ) : ℂˣ) : ℂ) • twistedE4 χ := by
  ext z; rw [twistedE4_slash_apply, Pi.smul_apply, smul_eq_mul, twistedE4, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  rw [← mul_assoc]; congr 1
  have hrow (δ : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
      ![(δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1] ᵥ* M =
        ![((δ : Matrix (Fin 2) (Fin 2) ℤ) * M) 1 0, ((δ : Matrix (Fin 2) (Fin 2) ℤ) * M) 1 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hv : ∃ β : ↥(Gamma1 L), (β.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v 0 ∧
      (β.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v 1
  · obtain ⟨β, hb0, hb1⟩ := hv
    have hv_eq : v =
        ![(β.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (β.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1] := by
      ext i; fin_cases i <;> simp [hb0, hb1]
    rw [hv_eq, hrow β.1 ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ),
      ← Matrix.SpecialLinearGroup.coe_mul,
      show β.1 * γ.1⁻¹ = (β * γ⁻¹).1 from rfl, eisWeight_eq_of_mem χ (β * γ⁻¹),
      eisWeight_eq_of_mem χ β, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul, Units.val_inv_eq_inv_val, _root_.mul_inv_rev, inv_inv, mul_comm]
  · have hv' : ¬ ∃ α : ↥(Gamma1 L), (α.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
        (v ᵥ* ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 0 ∧
        (α.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
        (v ᵥ* ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 := by
      rintro ⟨α, ha0, ha1⟩; refine hv ⟨α * γ, ?_⟩
      have ha_eq : ![(α.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (α.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1] =
          v ᵥ* ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i; fin_cases i <;> simp [ha0, ha1]
      have hmul := (hrow α.1 (γ.1 : Matrix (Fin 2) (Fin 2) ℤ)).symm
      rw [ha_eq, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul γ.1⁻¹ γ.1,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] at hmul
      exact ⟨congrFun hmul 0, congrFun hmul 1⟩
    simp only [eisWeight, hv', hv, ↓reduceDIte, mul_zero]

private lemma denom_T_zpow (k : ℤ) (z : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ k)) z = 1 := by
  rw [denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    ModularGroup.coe_T_zpow]
  simp

private lemma isBoundedAtImInfty_twistedE4_slash {L n : ℕ} [NeZero L] (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty (twistedE4 χ ∣[(4 : ℤ)] σ) := by
  have hT_mem (m : ℤ) : ModularGroup.T ^ ((L : ℤ) * m) ∈ Gamma L := by
    rw [Gamma_mem']; ext i j; simp only [Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, Int.coe_castRingHom, ModularGroup.coe_T_zpow,
      Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;> simp
  have hper (m : ℤ) : (twistedE4 χ ∣[(4 : ℤ)] σ) ∣[(4 : ℤ)] (ModularGroup.T ^ ((L : ℤ) * m)) =
      twistedE4 χ ∣[(4 : ℤ)] σ := by
    let δ : SL(2, ℤ) := σ * ModularGroup.T ^ ((L : ℤ) * m) * σ⁻¹
    have hδG : δ ∈ Gamma1 L :=
      Gamma_le_Gamma1 L ((Gamma_normal L).conj_mem _ (hT_mem m) σ)
    have hfix : Matrix.SpecialLinearGroup.mapGL ℚ δ •
        (Matrix.SpecialLinearGroup.mapGL ℚ σ • (∞ : OnePoint ℚ)) =
        Matrix.SpecialLinearGroup.mapGL ℚ σ • (∞ : OnePoint ℚ) := by
      dsimp only [δ]
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul]
      congr 1; rw [mapGL_rat_smul_infty_iff_one_zero, ModularGroup.coe_T_zpow]; rfl
    have hχ1 : χ.1 ⟨δ, hδG⟩ = 1 := χ.2 ⟨δ, hδG⟩ _ hfix
    have hmul : σ * ModularGroup.T ^ ((L : ℤ) * m) = δ * σ := by simp [δ, mul_assoc]
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, twistedE4_slash_gamma1 χ ⟨δ, hδG⟩,
      hχ1, OneMemClass.coe_one, Units.val_one, one_smul]
  have hk' : (2 : ℝ) < (4 : ℤ) := by norm_num
  have hsum : Summable fun v : Fin 2 → ℤ ↦
      EisensteinSeries.r ⟨⟨L, 2⟩, Nat.ofNat_pos⟩ ^ (-4 : ℤ) * ‖v‖ ^ (-4 : ℤ) := by
    exact_mod_cast (EisensteinSeries.summable_one_div_norm_rpow hk').mul_left
      (EisensteinSeries.r ⟨⟨L, 2⟩, Nat.ofNat_pos⟩ ^ (-4 : ℤ))
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑' v : Fin 2 → ℤ,
    EisensteinSeries.r ⟨⟨L, 2⟩, Nat.ofNat_pos⟩ ^ (-4 : ℤ) * ‖v‖ ^ (-4 : ℤ), 2, fun z hz ↦ ?_⟩
  obtain ⟨m, hm⟩ := ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos L)
  have hval : (twistedE4 χ ∣[(4 : ℤ)] σ) z =
      (twistedE4 χ ∣[(4 : ℤ)] σ) (ModularGroup.T ^ ((L : ℤ) * m) • z) := by
    have hp := congrFun (hper m) z
    rw [ModularForm.SL_slash_apply,
      show denom (toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ))
        (ModularGroup.T ^ ((L : ℤ) * m)))) z = 1 from denom_T_zpow ((L : ℤ) * m) z,
      _root_.one_zpow, mul_one] at hp
    exact hp.symm
  rw [hval, twistedE4_slash_apply]
  let z' := ModularGroup.T ^ ((L : ℤ) * m) • z
  have hterm (v : Fin 2 → ℤ) :
      ‖eisWeight χ (v ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
        EisensteinSeries.eisSummand 4 v z'‖ ≤
      EisensteinSeries.r ⟨⟨L, 2⟩, Nat.ofNat_pos⟩ ^ (-4 : ℤ) * ‖v‖ ^ (-4 : ℤ) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eisWeight_le_one hn χ _)).trans ?_
    simp_rw [EisensteinSeries.eisSummand, norm_zpow]
    have hm' : z' ∈ UpperHalfPlane.verticalStrip L z.im := by
      simpa [z', MulAction.compHom_smul_def, map_zpow] using hm
    exact_mod_cast EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (4 : ℝ))
      (by norm_num) v two_pos (UpperHalfPlane.verticalStrip_anti_right L hz hm')
  have hsn := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hsum)

private lemma exists_twistedE4_ne_zero {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) :
    ∃ z : ℍ, twistedE4 χ z ≠ 0 := by
  have : NeZero L := ⟨by omega⟩
  let zseq (k : ℕ) : ℍ :=
    ⟨Complex.I * ((k : ℝ) + 2), by
      simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
        Complex.add_re, Complex.ofReal_re, Complex.re_ofNat]
      positivity⟩
  have hvs (k : ℕ) : zseq k ∈ UpperHalfPlane.verticalStrip L 2 :=
    ⟨by change |(zseq k : ℂ).re| ≤ L; simp [zseq],
     by change (2 : ℝ) ≤ (zseq k : ℂ).im; simp [zseq]⟩
  have hk' : (2 : ℝ) < (4 : ℤ) := by norm_num
  have hsum : Summable fun v : Fin 2 → ℤ ↦
      EisensteinSeries.r ⟨⟨L, 2⟩, Nat.ofNat_pos⟩ ^ (-4 : ℤ) * ‖v‖ ^ (-4 : ℤ) := by
    exact_mod_cast (EisensteinSeries.summable_one_div_norm_rpow hk').mul_left
      (EisensteinSeries.r ⟨⟨L, 2⟩, Nat.ofNat_pos⟩ ^ (-4 : ℤ))
  let g : (Fin 2 → ℤ) → ℂ := Pi.single ![0, 1] 1
  have hlim : Tendsto (fun k : ℕ ↦ twistedE4 χ (zseq k)) atTop (𝓝 (∑' v, g v)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun v ↦ ?_) (.of_forall fun k v ↦ ?_)
    · by_cases hv0 : v 0 = 0
      · by_cases hv1 : v 1 = 1
        · have hv_eq : v = ![0, 1] := by ext i; fin_cases i <;> simp [hv0, hv1]
          rw [hv_eq]; simp only [g, Pi.single_eq_same]
          have hw1 : eisWeight χ ![0, 1] = 1 := by simpa using eisWeight_eq_of_mem χ 1
          have hs1 (k : ℕ) : EisensteinSeries.eisSummand 4 ![0, 1] (zseq k) = 1 := by
            simp [EisensteinSeries.eisSummand]
          simp [hw1, hs1]
        · have hv_ne : v ≠ ![0, 1] := fun h ↦ hv1 (congrFun h 1)
          have hw0 : eisWeight χ v = 0 := by
            have hnex : ¬∃ γ : ↥(Gamma1 L), (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v 0 ∧
                (γ.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v 1 := by
              rintro ⟨γ, h10, h11⟩
              have hdet := γ.1.det_coe
              rw [Matrix.det_fin_two, h10, h11, hv0, mul_zero, sub_zero] at hdet
              rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, hd⟩ | ⟨_, hd⟩
              · exact hv1 hd
              · obtain ⟨-, hg11, -⟩ := (Gamma1_mem L γ.1).mp γ.2
                have hm1 : ((-1 : ℤ) : ZMod L) = 1 := by simpa [h11, hd] using hg11
                have hdvd : (L : ℤ) ∣ 1 - (-1) :=
                  (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 L).mp (by simpa using hm1)
                have hle := Int.le_of_dvd (by norm_num) hdvd; omega
            simp only [eisWeight, hnex, ↓reduceDIte]
          simp [g, Pi.single_eq_of_ne hv_ne, hw0]
      · have hv_ne : v ≠ ![0, 1] := fun h ↦ hv0 (congrFun h 0)
        simp only [g, Pi.single_eq_of_ne hv_ne]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) (g := fun k : ℕ ↦ (((k : ℝ) + 2) ^ (4 : ℤ))⁻¹) ?_
        · rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eisWeight_le_one hn χ v)).trans ?_
          rw [EisensteinSeries.eisSummand, _root_.zpow_neg, norm_inv, norm_zpow]
          refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
          have him : ((k : ℝ) + 2) ≤ |((v 0 : ℝ) * ((k : ℝ) + 2))| := by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
            have h1 : (1 : ℝ) ≤ |(v 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
            nlinarith
          refine him.trans (?_ : |((v 0 : ℝ) * ((k : ℝ) + 2))| ≤ ‖(v 0 : ℂ) * zseq k + v 1‖)
          have him_eq : ((v 0 : ℂ) * zseq k + v 1).im = (v 0 : ℝ) * ((k : ℝ) + 2) := by
            simp [zseq]
          rw [← him_eq]; exact Complex.abs_im_le_norm _
        · have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 4) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa only [zpow_ofNat, Pi.inv_def] using ht.inv_tendsto_atTop
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eisWeight_le_one hn χ v)).trans ?_
      simp_rw [EisensteinSeries.eisSummand, norm_zpow]
      exact_mod_cast EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (4 : ℝ))
        (by norm_num) v two_pos (hvs k)
  rw [tsum_eq_single ![0, 1] fun v hv ↦ Pi.single_eq_of_ne hv 1] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_ne one_ne_zero).exists
  exact ⟨zseq k, hk⟩

/-- The $n$-th power of the weight-$4$ $\chi$-twisted Eisenstein series `twistedE4 χ`, realized
as a holomorphic modular form of weight $4n$ for $\Gamma_1(L)$. -/
def twistedE4PowMF {L : ℕ} [NeZero L] {n : ℕ} (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (4 * (n : ℤ)) where
  toFun := fun z ↦ twistedE4 χ z ^ n
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩; ext z
    rw [Matrix.SpecialLinearGroup.mapGL, MonoidHom.comp_apply,
      show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl,
      ← ModularForm.SL_slash, ModularForm.SL_slash_apply]
    have hsl := congrFun (twistedE4_slash_gamma1 χ ⟨γ, hγ⟩) z
    rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at hsl
    have hpow := congrArg (· ^ n) hsl
    have hχn : (((χ.1 ⟨γ, hγ⟩ : rootsOfUnity n ℂ) : ℂˣ) : ℂ) ^ n = 1 := by
      simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ))
        ((mem_rootsOfUnity n _).mp (χ.1 ⟨γ, hγ⟩).2)
    have hdn : (denom γ z ^ (-4 : ℤ)) ^ n = denom γ z ^ (-(4 * (n : ℤ))) := by
      rw [← zpow_natCast, ← _root_.zpow_mul]; ring_nf
    rw [mul_pow, hdn, mul_pow, hχn, one_mul] at hpow
    exact hpow
  holo' := fun z ↦ (mdifferentiable_twistedE4 hn χ z).pow n
  bdd_at_cusps' := fun hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
    obtain ⟨σ, rfl⟩ := hc
    rw [OnePoint.isBoundedAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ σ) rfl,
      UpperHalfPlane.isBoundedAtImInfty_iff]
    obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (isBoundedAtImInfty_twistedE4_slash hn χ σ)
    refine ⟨M ^ n, A, fun z hz ↦ ?_⟩
    change ‖((fun w ↦ twistedE4 χ w ^ n) ∣[(4 * (n : ℤ))]
      (Matrix.SpecialLinearGroup.mapGL ℝ σ)) z‖ ≤ M ^ n
    rw [Matrix.SpecialLinearGroup.mapGL, MonoidHom.comp_apply,
      show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl,
      ← ModularForm.SL_slash, ModularForm.SL_slash_apply,
      show twistedE4 χ (σ • z) ^ n * denom σ z ^ (-(4 * (n : ℤ))) =
        ((twistedE4 χ ∣[(4 : ℤ)] σ) z) ^ n by
        rw [ModularForm.SL_slash_apply, mul_pow,
          show (denom σ z ^ (-4 : ℤ)) ^ n = denom σ z ^ (-(4 * (n : ℤ))) by
            rw [← zpow_natCast, ← _root_.zpow_mul, neg_mul]],
      norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMA z hz) n

@[simp]
theorem twistedE4PowMF_apply {L : ℕ} [NeZero L] {n : ℕ} (hn : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) (z : ℍ) :
    twistedE4PowMF hn χ z = twistedE4 χ z ^ n := (rfl)

private lemma twistedE4_analyticOnNhd {L n : ℕ} (hn0 : n ≠ 0)
    (ψ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) :
    AnalyticOnNhd ℂ (twistedE4 ψ ∘ ofComplex) uhpOpen := by
  have hd : DifferentiableOn ℂ (twistedE4 ψ ∘ ofComplex) uhpOpen := fun w hw ↦
    ((UpperHalfPlane.mdifferentiableAt_iff.mp
      (mdifferentiable_twistedE4 hn0 ψ ⟨w, hw⟩)).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_uhpHalfPlane 0).mem_nhds hw] with u hu
        have hu' : 0 < u.im := hu
        simp [Function.comp_apply, ofComplex_apply_of_im_pos hu'])).differentiableWithinAt
  exact fun w hw ↦ hd.analyticAt ((isOpen_uhpHalfPlane 0).mem_nhds hw)

private lemma meromorphicOrderAt_twistedE4_ne_top {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn0 : n ≠ 0)
    (ψ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) {w : ℂ} (hw : w ∈ uhpOpen) :
    meromorphicOrderAt (twistedE4 ψ ∘ ofComplex) w ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := exists_twistedE4_ne_zero hL hn0 ψ
  exact (twistedE4_analyticOnNhd hn0 ψ).meromorphicOrderAt_ne_top_of_exists_ne_zero
    isConnected_uhpOpen
    ⟨(z₀ : ℂ), z₀.im_pos, by simpa [Function.comp_apply, ofComplex_apply] using hz₀⟩ hw

private lemma order_ofCusp_twistedE4PowMF_div_dvd {L : ℕ} (hL : 5 ≤ L) [NeZero L] {n : ℕ}
    (hn0 : n ≠ 0) (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ))
    {Gdesc : RiemannSurface.MeromorphicFunction
      ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage.CompactifiedQuotient}
    (hGdesc_spec :
      (∀ z : ℍ, ∀ᶠ w : ℍ in 𝓝[≠] z,
        Gdesc (.ofQuotient (Quotient.mk _ w)) =
          ((twistedE4PowMF hn0 χ w /
            twistedE4PowMF hn0 (1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) w : ℂ) :
            OnePoint ℂ)) ∧
      (∀ z : ℍ,
        twistedE4PowMF hn0 (1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) z ≠ 0 →
        Gdesc (.ofQuotient (Quotient.mk _ z)) =
          ((twistedE4PowMF hn0 χ z /
            twistedE4PowMF hn0 (1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) z : ℂ) :
            OnePoint ℂ)))
    (hGdesc_ne : Gdesc ≠ 0)
    (C : ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage.CuspOrbit) :
    ∃ k : ℤ, RiemannSurface.MeromorphicFunction.order (.ofCusp C) Gdesc =
      (((n : ℤ) * k : ℤ) : WithTop ℤ) := by
  let χ1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ) := 1
  let F1 := twistedE4PowMF hn0 χ1
  let fχ : ℍ → ℂ := fun z ↦ twistedE4 χ z / twistedE4 χ1 z
  obtain ⟨z₂, hz₂⟩ := exists_twistedE4_ne_zero hL hn0 χ1
  let ΓG := (Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have eeq : ((Gamma1 L).map sl2zToPSL2R) = ΓG.detOnePSLImage :=
    (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm
  obtain ⟨cp, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  have hc1 : ((Gamma1 L).map sl2zToPSL2R).IsCuspPoint (cp : OnePoint ℝ) := by
    rw [eeq]; exact Subgroup.mem_cuspPoints.mp cp.2
  obtain ⟨p, hp⟩ := mem_orbit_iff.mp
    (((Gamma1 L).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty (cp : OnePoint ℝ)).mp hc1)
  obtain ⟨q, hq⟩ := p.2
  induction q using QuotientGroup.induction_on with
  | H a =>
    have hsc : sl2zToPSL2R a⁻¹ • (cp : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      rw [map_inv, inv_smul_eq_iff, ← psl2zToPSL2R_mk, hq]; exact hp.symm
    obtain ⟨Dc, hDc_c, hDc_sc⟩ := (Subgroup.mem_cuspPoints.mp cp.2).exists_cuspDatum hsc
    have hDO : Dc.cuspOrbit = ΓG.detOnePSLImage.cuspOrbitMk cp :=
      Subtype.ext (by dsimp only [ΓG]; simp [hDc_c])
    rw [← hDO]
    let gχ_a : ℍ → ℂ := twistedE4 χ ∣[(4 : ℤ)] a
    let g1_a : ℍ → ℂ := twistedE4 χ1 ∣[(4 : ℤ)] a
    have hratio_a (z : ℍ) : fχ (Dc.scaling⁻¹ • z) = gχ_a z / g1_a z := by
      have hsc_z : Dc.scaling⁻¹ • z = a • z := by
        rw [hDc_sc, map_inv, inv_inv, sl2zToPSL2R_smul]
      simp only [fχ, gχ_a, g1_a, hsc_z, ModularForm.SL_slash_apply]
      exact (mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero a z))).symm
    have hper_L (ψ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) :
        Periodic ((twistedE4 ψ ∣[(4 : ℤ)] a) ∘ ofComplex) (L : ℝ) := by
      apply UpperHalfPlane.periodic_comp_ofComplex; intro z
      let δ : SL(2, ℤ) := a * ModularGroup.T ^ (L : ℤ) * a⁻¹
      have hTM : ModularGroup.T ^ (L : ℤ) ∈ Gamma L := by
        rw [Gamma_mem']; ext i j; simp only [Matrix.SpecialLinearGroup.map_apply_coe,
          Matrix.map_apply, Int.coe_castRingHom,
          ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_one]
        fin_cases i <;> fin_cases j <;> simp
      have hδG : δ ∈ Gamma1 L :=
        Gamma_le_Gamma1 L ((Gamma_normal L).conj_mem _ hTM a)
      have hfix : Matrix.SpecialLinearGroup.mapGL ℚ δ •
          (Matrix.SpecialLinearGroup.mapGL ℚ a • (∞ : OnePoint ℚ)) =
          Matrix.SpecialLinearGroup.mapGL ℚ a • (∞ : OnePoint ℚ) := by
        dsimp only [δ]
        rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul]
        congr 1; rw [mapGL_rat_smul_infty_iff_one_zero, ModularGroup.coe_T_zpow]; rfl
      have hψ1 : ψ.1 ⟨δ, hδG⟩ = 1 := ψ.2 ⟨δ, hδG⟩ _ hfix
      have hmul : a * ModularGroup.T ^ (L : ℤ) = δ * a := by simp [δ, mul_assoc]
      have hp := congrFun (by
        rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul,
          twistedE4_slash_gamma1 ψ ⟨δ, hδG⟩, hψ1, OneMemClass.coe_one, Units.val_one,
          one_smul] :
        (twistedE4 ψ ∣[(4 : ℤ)] a) ∣[(4 : ℤ)] (ModularGroup.T ^ (L : ℤ)) =
          twistedE4 ψ ∣[(4 : ℤ)] a) z
      rw [ModularForm.SL_slash_apply,
        show denom (toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ))
          (ModularGroup.T ^ (L : ℤ)))) z = 1 from denom_T_zpow (L : ℤ) z,
        _root_.one_zpow, mul_one, modular_T_zpow_smul z (L : ℤ), Int.cast_natCast] at hp
      exact hp
    have hL_pos : (0 : ℝ) < L := by positivity
    have han_cuspL (ψ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) :
        AnalyticAt ℂ (UpperHalfPlane.cuspFunction (L : ℝ) (twistedE4 ψ ∣[(4 : ℤ)] a)) 0 :=
      TauCeti.UpperHalfPlane.analyticAt_cuspFunction_zero_of_eventually_mdifferentiableAt
        hL_pos (hper_L ψ) (.of_forall (mdifferentiable_twistedE4_slash hn0 ψ a))
        (isBoundedAtImInfty_twistedE4_slash hn0 ψ a)
    have hg1_nt : analyticOrderAt (UpperHalfPlane.cuspFunction (L : ℝ) g1_a) 0 ≠ ⊤ := by
      intro htop
      obtain ⟨r₀, hr₀, hball0⟩ := Metric.eventually_nhds_iff.mp (analyticOrderAt_eq_top.mp htop)
      obtain ⟨M₁, hM₁⟩ := (UpperHalfPlane.atImInfty_mem _).mp
        ((TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hL_pos).eventually
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₀)))
      let w_test : ℂ := Complex.I * (max M₁ 1 + 1)
      have hw_test : w_test ∈ uhpOpen := by
        change 0 < w_test.im
        simp only [w_test, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
          Complex.add_re, Complex.ofReal_re, Complex.one_re]
        linarith [le_max_right M₁ 1]
      have hga_an : AnalyticOnNhd ℂ (g1_a ∘ ofComplex) uhpOpen := by
        have hd : DifferentiableOn ℂ (g1_a ∘ ofComplex) uhpOpen := fun w hw ↦
          ((UpperHalfPlane.mdifferentiableAt_iff.mp
            (mdifferentiable_twistedE4_slash hn0 χ1 a ⟨w, hw⟩)).congr_of_eventuallyEq (by
              filter_upwards [(isOpen_uhpHalfPlane 0).mem_nhds hw] with u hu
              have hu' : 0 < u.im := hu
              simp [g1_a, Function.comp_apply,
                ofComplex_apply_of_im_pos hu'])).differentiableWithinAt
        exact fun w hw ↦ hd.analyticAt ((isOpen_uhpHalfPlane 0).mem_nhds hw)
      have hga_eq0 : ∀ᶠ w in 𝓝 w_test, (g1_a ∘ ofComplex) w = 0 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (show max M₁ 1 < w_test.im by simp [w_test])] with w hw
        have hwU : 0 < w.im := by linarith [le_max_right M₁ 1, show max M₁ 1 < w.im from hw]
        let τ : ℍ := ⟨w, hwU⟩
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hwU]
        exact (UpperHalfPlane.eq_cuspFunction τ hL_pos.ne' (hper_L χ1)).symm.trans
          (hball0 (Metric.mem_ball.mp
            (hM₁ τ (le_trans (le_max_left M₁ 1) (le_of_lt hw)))))
      have hall0 := hga_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_uhpHalfPlane 0) hw_test hga_eq0
      exact hz₂ (by simpa [g1_a, ModularForm.SL_slash_apply, smul_inv_smul, Function.comp_apply,
        ofComplex_apply, denom_ne_zero] using hall0 (a⁻¹ • z₂).im_pos)
    have hF1_ev_nz : ∀ᶠ z : ℍ in atImInfty, F1 (Dc.scaling⁻¹ • z) ≠ 0 := by
      have hcusp_nz : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
          UpperHalfPlane.cuspFunction (L : ℝ) g1_a q ≠ 0 :=
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (han_cuspL χ1).meromorphicAt).mp
          (by rw [(han_cuspL χ1).meromorphicOrderAt_eq]; simpa using hg1_nt)
      filter_upwards [(TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hL_pos).eventually
        hcusp_nz] with z hz
      have hsc_z : Dc.scaling⁻¹ • z = a • z := by
        rw [hDc_sc, map_inv, inv_inv, sl2zToPSL2R_smul]
      have hg1_z : g1_a z ≠ 0 := by
        dsimp only [g1_a]; rwa [← UpperHalfPlane.eq_cuspFunction z hL_pos.ne' (hper_L χ1)]
      rw [hsc_z]; dsimp only [F1]; rw [twistedE4PowMF_apply]
      exact pow_ne_zero n fun h0 ↦ hg1_z <| by
        rw [show g1_a z = twistedE4 χ1 (a • z) * denom a z ^ (-4 : ℤ) from
          ModularForm.SL_slash_apply (twistedE4 χ1) a z, h0, zero_mul]
    have hGf_cusp : ∀ᶠ z : ℍ in atImInfty,
        Gdesc (.ofQuotient (Quotient.mk _ (Dc.scaling⁻¹ • z))) =
          (((fun w ↦ fχ w ^ n) (Dc.scaling⁻¹ • z) : ℂ) : OnePoint ℂ) :=
      hF1_ev_nz.mono fun z hz ↦ (hGdesc_spec.2 _ hz).trans <|
        congrArg OnePoint.some (by simp [fχ, χ1, div_pow])
    have hstab_fχ : ∀ (g : stabilizer ΓG.detOnePSLImage Dc.cusp) (z : ℍ),
        fχ (g • z) = fχ z := fun g z ↦ by
      have hg_mem : (g.1 : PSL(2, ℝ)) ∈ (Gamma1 L).map sl2zToPSL2R := by rw [eeq]; exact g.1.2
      obtain ⟨γ, hγ, hγ_eq⟩ := Subgroup.mem_map.mp hg_mem
      have hfix_psl : sl2zToPSL2R (a⁻¹ * γ * a) • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
        have hg_c := mem_stabilizer_iff.mp g.2
        rw [Subgroup.smul_def, ← hγ_eq, hDc_c] at hg_c
        have hsc' : (cp : OnePoint ℝ) = sl2zToPSL2R a • (∞ : OnePoint ℝ) := by
          rw [← inv_smul_eq_iff, ← map_inv]; exact hsc
        rw [hsc'] at hg_c
        rw [map_mul, map_mul, mul_smul, mul_smul, hg_c, map_inv, inv_smul_smul]
      have h10 := sl2zToPSL2R_smul_infty_iff_one_zero.mp hfix_psl
      have hfix_q : Matrix.SpecialLinearGroup.mapGL ℚ γ •
          (Matrix.SpecialLinearGroup.mapGL ℚ a • (∞ : OnePoint ℚ)) =
          Matrix.SpecialLinearGroup.mapGL ℚ a • (∞ : OnePoint ℚ) := by
        rw [← mul_smul, ← map_mul, ← inv_smul_eq_iff, ← map_inv, ← mul_smul, ← map_mul,
          ← mul_assoc]
        exact mapGL_rat_smul_infty_iff_one_zero.mpr h10
      have hχ1 : χ.1 ⟨γ, hγ⟩ = 1 := χ.2 ⟨γ, hγ⟩ _ hfix_q
      change fχ ((g : PSL(2, ℝ)) • z) = fχ z
      rw [← hγ_eq, sl2zToPSL2R_smul]
      have hslχ := congrFun (twistedE4_slash_gamma1 χ ⟨γ, hγ⟩) z
      have hsl1 := congrFun (twistedE4_slash_gamma1 χ1 ⟨γ, hγ⟩) z
      rw [ModularForm.SL_slash_apply, hχ1, Pi.smul_apply, OneMemClass.coe_one, Units.val_one,
        one_smul] at hslχ
      rw [ModularForm.SL_slash_apply, Pi.smul_apply] at hsl1
      simp only [χ1, Subgroup.coe_one, MonoidHom.one_apply, Units.val_one, one_smul] at hsl1
      have hdnz : denom γ z ^ (-4 : ℤ) ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ z)
      dsimp only [fχ]
      rw [(eq_div_iff hdnz).mpr hslχ, (eq_div_iff hdnz).mpr hsl1,
        div_div_div_cancel_right₀ hdnz]
    have hper_Dc : Periodic ((fun z : ℍ ↦ fχ (Dc.scaling⁻¹ • z)) ∘ ofComplex) Dc.width :=
      TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul Dc fχ hstab_fχ
    let δL : SL(2, ℤ) := a * ModularGroup.T ^ (L : ℤ) * a⁻¹
    have hδL_mem : δL ∈ Gamma1 L := Gamma_le_Gamma1 L
      ((Gamma_normal L).conj_mem _ (by
        rw [Gamma_mem']; ext i j; simp only [Matrix.SpecialLinearGroup.map_apply_coe,
          Matrix.map_apply, Int.coe_castRingHom,
          ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_one]
        fin_cases i <;> fin_cases j <;> simp) a)
    let gL : ↥ΓG.detOnePSLImage :=
      ⟨sl2zToPSL2R δL, eeq ▸ Subgroup.mem_map_of_mem _ hδL_mem⟩
    have hgL_stab : gL ∈ stabilizer ΓG.detOnePSLImage Dc.cusp := by
      rw [mem_stabilizer_iff, Subgroup.smul_def, hDc_c]
      have hcp_eq : (cp : OnePoint ℝ) = sl2zToPSL2R a • (∞ : OnePoint ℝ) := by
        rw [← inv_smul_eq_iff, ← map_inv]; exact hsc
      change sl2zToPSL2R δL • (cp : OnePoint ℝ) = _
      rw [hcp_eq]; dsimp only [δL]
      rw [map_mul, map_mul, mul_smul, mul_smul, map_inv, inv_smul_smul,
        sl2zToPSL2R_smul_infty_iff_one_zero.mpr (by rw [ModularGroup.coe_T_zpow]; rfl)]
    obtain ⟨d_int, hd_conj⟩ := Dc.mem_stabilizer_iff_conj.mp hgL_stab
    have hL_eq_d : (L : ℝ) = (d_int : ℝ) * Dc.width := by
      apply Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
      have hlhs : Dc.scaling * (gL : PSL(2, ℝ)) * Dc.scaling⁻¹ =
          Matrix.ProjectiveSpecialLinearGroup.upperRightHom (L : ℝ) := by
        change Dc.scaling * sl2zToPSL2R δL * Dc.scaling⁻¹ = _
        dsimp only [δL]
        rw [hDc_sc, ← map_inv, inv_inv, ← map_mul, ← map_mul,
          show a⁻¹ * (a * ModularGroup.T ^ (L : ℤ) * a⁻¹) * a = ModularGroup.T ^ (L : ℤ) by group]
        simpa using UpperHalfPlane.sl2zToPSL2R_T_zpow (L : ℤ)
      exact hlhs.symm.trans hd_conj
    have hd_pos_real : (0 : ℝ) < d_int :=
      (mul_pos_iff_of_pos_right Dc.width_pos).mp (hL_eq_d ▸ hL_pos)
    have hd_pos_int : 0 < d_int := by exact_mod_cast hd_pos_real
    let d : ℕ := d_int.toNat
    have hd_ne : d ≠ 0 := by omega
    have : NeZero d := ⟨hd_ne⟩
    have hL_eq_nat : (L : ℝ) = (d : ℝ) * Dc.width := by
      rw [hL_eq_d]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hd_pos_int.le).symm
    have hmero_L : _root_.MeromorphicAt
        (UpperHalfPlane.cuspFunction (L : ℝ) fun z ↦ gχ_a z / g1_a z) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
        (han_cuspL χ).meromorphicAt (han_cuspL χ1).meromorphicAt
    let ψc := UpperHalfPlane.cuspFunction Dc.width fun z ↦ fχ (Dc.scaling⁻¹ • z)
    have hpow_d : (fun u : ℂ ↦ ψc (u ^ d)) =ᶠ[𝓝[≠] 0]
        UpperHalfPlane.cuspFunction (L : ℝ) fun z ↦ gχ_a z / g1_a z := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with u hu0 hub
      let τ : ℍ := ⟨Periodic.invQParam (L : ℝ) u,
        Periodic.im_invQParam_pos_of_norm_lt_one hL_pos (mem_ball_zero_iff.mp hub) hu0⟩
      have hqτ : Periodic.qParam (L : ℝ) τ = u := Periodic.qParam_right_inv hL_pos.ne' hu0
      have hqτd : Periodic.qParam Dc.width τ = u ^ d := by
        rw [← hqτ, hL_eq_nat, ← TauCeti.Periodic.qParam_nat_mul_pow hd_ne]
      have hper_L_ratio : Periodic ((fun z : ℍ ↦ gχ_a z / g1_a z) ∘ ofComplex) (L : ℝ) := by
        rw [show (fun z : ℍ ↦ gχ_a z / g1_a z) = fun z ↦ fχ (Dc.scaling⁻¹ • z) from
          funext fun z ↦ (hratio_a z).symm, hL_eq_nat]
        simpa [Complex.ofReal_mul] using hper_Dc.nat_mul d
      have heq1 := UpperHalfPlane.eq_cuspFunction τ Dc.width_pos.ne' hper_Dc
      have heq2 := UpperHalfPlane.eq_cuspFunction τ hL_pos.ne' hper_L_ratio
      rw [hqτd] at heq1; rw [hqτ] at heq2
      exact heq1.trans ((hratio_a τ).trans heq2.symm)
    have hψc_mero : _root_.MeromorphicAt ψc 0 := by
      have hd := TauCeti.meromorphicAt_descendPow (m := d) (hmero_L.congr hpow_d.symm)
        (.of_forall fun u ζ ↦ congrArg _ (rootsOfUnity.smul_pow ζ u))
      rwa [TauCeti.descendPow_comp_pow] at hd
    have hcusp_pow : UpperHalfPlane.cuspFunction Dc.width
        (fun z ↦ fχ (Dc.scaling⁻¹ • z) ^ n) =ᶠ[𝓝[≠] 0] ψc ^ n := by
      filter_upwards [self_mem_nhdsWithin] with q hq0
      simp only [ψc, Pi.pow_apply, UpperHalfPlane.cuspFunction,
        Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0, Function.comp_apply]
    have hord_cusp :=
      Subgroup.CompactifiedQuotient.order_ofCusp_eq_meromorphicOrderAt_cuspFunction
        (f := fun w ↦ fχ w ^ n) Dc hGf_cusp
    have hord_ne_top : RiemannSurface.MeromorphicFunction.order (.ofCusp Dc.cuspOrbit) Gdesc ≠
        ⊤ := ((RiemannSurface.MeromorphicFunction.order _).ne_top_iff).mpr hGdesc_ne
    have hψc_nt : meromorphicOrderAt ψc 0 ≠ ⊤ := fun htop ↦ by
      rw [hord_cusp, meromorphicOrderAt_congr hcusp_pow, meromorphicOrderAt_pow hψc_mero,
        htop, WithTop.mul_top (by exact_mod_cast hn0)] at hord_ne_top
      exact hord_ne_top rfl
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hψc_nt
    refine ⟨k, ?_⟩
    rw [hord_cusp, meromorphicOrderAt_congr hcusp_pow, meromorphicOrderAt_pow hψc_mero,
      ← hk, ← WithTop.coe_natCast, ← WithTop.coe_mul]

private lemma order_twistedE4PowMF_div_dvd {L : ℕ} (hL : 5 ≤ L) [NeZero L] {n : ℕ} (hn0 : n ≠ 0)
    (χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ))
    {Gdesc : RiemannSurface.MeromorphicFunction
      ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage.CompactifiedQuotient}
    (hGdesc_spec :
      (∀ z : ℍ, ∀ᶠ w : ℍ in 𝓝[≠] z,
        Gdesc (.ofQuotient (Quotient.mk _ w)) =
          ((twistedE4PowMF hn0 χ w /
            twistedE4PowMF hn0 (1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) w : ℂ) :
            OnePoint ℂ)) ∧
      (∀ z : ℍ,
        twistedE4PowMF hn0 (1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) z ≠ 0 →
        Gdesc (.ofQuotient (Quotient.mk _ z)) =
          ((twistedE4PowMF hn0 χ z /
            twistedE4PowMF hn0 (1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ)) z : ℂ) :
            OnePoint ℂ)))
    (hGdesc_ne : Gdesc ≠ 0)
    (y : ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage.CompactifiedQuotient) :
    ∃ k : ℤ, RiemannSurface.MeromorphicFunction.order y Gdesc =
      (((n : ℤ) * k : ℤ) : WithTop ℤ) := by
  let χ1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ) := 1
  let Gχ : ℂ → ℂ := fun w ↦ twistedE4 χ (ofComplex w) / twistedE4 χ1 (ofComplex w)
  have hGχ_m : MeromorphicOn Gχ uhpOpen :=
    (twistedE4_analyticOnNhd hn0 χ).meromorphicOn.div
      (twistedE4_analyticOnNhd hn0 χ1).meromorphicOn
  have hGχ_nt (w : ℂ) (hw : w ∈ uhpOpen) : meromorphicOrderAt Gχ w ≠ ⊤ := by
    rw [show Gχ = (twistedE4 χ ∘ ofComplex) * (twistedE4 χ1 ∘ ofComplex)⁻¹ by
        ext; simp [Gχ, div_eq_mul_inv],
      meromorphicOrderAt_mul ((twistedE4_analyticOnNhd hn0 χ w hw).meromorphicAt)
        ((twistedE4_analyticOnNhd hn0 χ1 w hw).meromorphicAt.inv),
      meromorphicOrderAt_inv]
    obtain ⟨a₁, ha₁⟩ :=
      WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_twistedE4_ne_top hL hn0 χ hw)
    obtain ⟨a₂, ha₂⟩ :=
      WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_twistedE4_ne_top hL hn0 χ1 hw)
    rw [← ha₁, ← ha₂, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    exact WithTop.coe_ne_top
  cases y with
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h τ =>
      let ΓG := (Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)
      have hsub : Unique ↥(stabilizer ΓG.detOnePSLImage τ) := by
        dsimp only [ΓG]
        rw [Subgroup.detOnePSLImage_map_mapGL (Gamma1 L),
          stabilizer_Gamma1_map_eq_bot (by omega) τ]; infer_instance
      rw [Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div hGdesc_spec.1 hGdesc_ne τ,
        Nat.card_unique, Nat.cast_one, Int.ediv_one, TauCeti.orderOfVanishingAt_def]
      have hev : (fun z ↦ twistedE4PowMF hn0 χ z / twistedE4PowMF hn0 χ1 z) ∘ ofComplex =ᶠ[
          𝓝[≠] (τ : ℂ)] Gχ ^ n := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]
          with w hw
        simp [twistedE4PowMF_apply, Gχ, div_pow, ofComplex_apply_of_im_pos hw]
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hGχ_nt (τ : ℂ) τ.im_pos)
      refine ⟨k, ?_⟩
      rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_pow (hGχ_m (τ : ℂ) τ.im_pos),
        ← hk, ← WithTop.coe_natCast, ← WithTop.coe_mul, WithTop.untop₀_coe]
  | ofCusp C =>
    exact order_ofCusp_twistedE4PowMF_div_dvd hL hn0 χ hGdesc_spec hGdesc_ne C

private lemma exists_divisor_unit_of_parabolicAddHom {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (χadd : parabolicAddHomSubgroup (Gamma1 L) (Additive (rootsOfUnity n ℂ))) :
    ∃ (D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L)))
      (H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ)
      (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D),
      Divisor.degree D = 0 ∧ homToAddParabolic (kummerMultiplierOfUnit hL hn hH) = χadd := by
  have : NeZero L := ⟨by omega⟩
  have hn0 : n ≠ 0 := by omega
  let χ : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ) :=
    ⟨{ toFun := fun γ ↦ Additive.toMul (χadd.1 (Additive.ofMul γ))
       map_one' := by simp
       map_mul' := fun γ₁ γ₂ ↦ by rw [ofMul_mul, map_add, toMul_add] },
     fun γ α hα ↦ by dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]; rw [χadd.2 γ α hα, toMul_zero]⟩
  let χ1 : parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ) := 1
  let Fχ := twistedE4PowMF hn0 χ
  let F1 := twistedE4PowMF hn0 χ1
  obtain ⟨Gdesc, hGdesc_spec⟩ := _root_.ModularForm.exists_meromorphicFunction_div Fχ F1
  let Hfn : RiemannSurface.MeromorphicFunction (X1 L) :=
    Subgroup.compactifiedQuotientComap (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm.le Gdesc
  obtain ⟨z₁, _⟩ := exists_twistedE4_ne_zero hL hn0 χ
  have hdiff_Eχ := twistedE4_analyticOnNhd hn0 χ
  have hdiff_E1 := twistedE4_analyticOnNhd hn0 χ1
  let Gχ : ℂ → ℂ := fun w ↦ twistedE4 χ (ofComplex w) / twistedE4 χ1 (ofComplex w)
  have hGχ_m : MeromorphicOn Gχ uhpOpen := hdiff_Eχ.meromorphicOn.div hdiff_E1.meromorphicOn
  have hGχ_nt (w : ℂ) (hw : w ∈ uhpOpen) : meromorphicOrderAt Gχ w ≠ ⊤ := by
    rw [show Gχ = (twistedE4 χ ∘ ofComplex) * (twistedE4 χ1 ∘ ofComplex)⁻¹ by
        ext; simp [Gχ, div_eq_mul_inv],
      meromorphicOrderAt_mul ((hdiff_Eχ w hw).meromorphicAt) ((hdiff_E1 w hw).meromorphicAt.inv),
      meromorphicOrderAt_inv]
    obtain ⟨a₁, ha₁⟩ :=
      WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_twistedE4_ne_top hL hn0 χ hw)
    obtain ⟨a₂, ha₂⟩ :=
      WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_twistedE4_ne_top hL hn0 χ1 hw)
    rw [← ha₁, ← ha₂, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    exact WithTop.coe_ne_top
  have hU_ev : ∀ᶠ w in 𝓝[≠] (z₁ : ℂ), w ∈ uhpOpen :=
    nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds z₁.im_pos)
  obtain ⟨w_nz, ⟨hw_nzU, hw_nzχ⟩, hw_nz1⟩ :=
    ((hU_ev.and
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        ((hdiff_Eχ _ z₁.im_pos).meromorphicAt)).mp
          (meromorphicOrderAt_twistedE4_ne_top hL hn0 χ z₁.im_pos))).and
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        ((hdiff_E1 _ z₁.im_pos).meromorphicAt)).mp
          (meromorphicOrderAt_twistedE4_ne_top hL hn0 χ1 z₁.im_pos))).exists
  let z_nz : ℍ := ⟨w_nz, hw_nzU⟩
  have hFχ_nz : Fχ z_nz ≠ 0 := by
    dsimp only [Fχ]; rw [twistedE4PowMF_apply]
    exact pow_ne_zero n
      (by simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw_nzU] using hw_nzχ)
  have hF1_nz : F1 z_nz ≠ 0 := by
    dsimp only [F1]; rw [twistedE4PowMF_apply]
    exact pow_ne_zero n
      (by simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw_nzU] using hw_nz1)
  have hGdesc_val := hGdesc_spec.2 z_nz hF1_nz
  have hGdesc_ne : Gdesc ≠ 0 := fun h0 ↦ by
    rw [h0, RiemannSurface.MeromorphicFunction.coe_zero, OnePoint.coe_eq_coe] at hGdesc_val
    exact div_ne_zero hFχ_nz hF1_nz hGdesc_val.symm
  have hHfn_ne : Hfn ≠ 0 := fun h0 ↦ by
    have hval : Hfn (.ofQuotient (Quotient.mk _ z_nz)) =
        Gdesc (.ofQuotient (Quotient.mk _ z_nz)) := by
      unfold Hfn; rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
        TauCeti.Setoid.map_of_le_mk]
    rw [h0, RiemannSurface.MeromorphicFunction.coe_zero, hGdesc_val, OnePoint.coe_eq_coe] at hval
    exact div_ne_zero hFχ_nz hF1_nz hval.symm
  have hGdesc_dvd := order_twistedE4PowMF_div_dvd hL hn0 χ hGdesc_spec hGdesc_ne
  let Hunit : (RiemannSurface.MeromorphicFunction (X1 L))ˣ := Units.mk0 Hfn hHfn_ne
  have hH_dvd (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :
      (n : ℤ) ∣ P.ord Hunit.1 := by
    obtain ⟨x, rfl⟩ := (placeEquivX1 hL).surjective P
    have ho := order_eq_ord_placeEquivX1 hL x hHfn_ne
    have : ((Gamma1 L).map sl2zToPSL2R).IsFiniteRelIndex
        ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage :=
      ⟨by rw [Subgroup.detOnePSLImage_map_mapGL (Gamma1 L), Subgroup.relIndex_self]
          exact one_ne_zero⟩
    let φ := compactifiedQuotientFiniteHolomorphicMap
      (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm.le
    have hcomap :=
      RiemannSurface.MeromorphicFunction.principalDivisor_comap φ (Units.mk0 Gdesc hGdesc_ne)
    have hcoeff := congrArg (fun E : WeilDivisor (X1 L) ↦ (E.coeff x : WithTop ℤ)) hcomap
    rw [RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem,
      RiemannSurface.coeff_divisorPullback, WithTop.coe_mul,
      RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem] at hcoeff
    have hH_eq_comap : (Units.map
        (RiemannSurface.MeromorphicFunction.comapₐ φ φ.holomorphic φ.nonconstant).toMonoidHom
        (Units.mk0 Gdesc hGdesc_ne) : RiemannSurface.MeromorphicFunction (X1 L)) = Hfn :=
      RiemannSurface.MeromorphicFunction.ext fun y ↦ by
        simp [Hfn, φ, RiemannSurface.MeromorphicFunction.comapₐ_apply,
          RiemannSurface.MeromorphicFunction.comap_apply,
          coe_compactifiedQuotientFiniteHolomorphicMap]
    simp only [toMul_ofMul, hH_eq_comap, Units.val_mk0] at hcoeff
    obtain ⟨k, hk⟩ := hGdesc_dvd (φ x)
    rw [hk] at hcoeff; rw [hcoeff, ← WithTop.coe_mul] at ho
    exact ⟨RiemannSurface.localMultiplicity φ x * k, by
      rw [show Hunit.1 = Hfn from rfl, ← WithTop.coe_inj.mp ho]; ring⟩
  let Dχ : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
    Finsupp.mapRange (· / (n : ℤ)) (Int.zero_ediv _)
      (Divisor.principal (isFunctionField_X1 hL) Hunit)
  have hH_princ : Divisor.principal (isFunctionField_X1 hL) Hunit = n • Dχ := by
    ext P
    rw [Divisor.coeff_principal, WeilDivisor.coeff_nsmul,
      show Dχ.coeff P = (Divisor.principal (isFunctionField_X1 hL) Hunit).coeff P / (n : ℤ) from
        Finsupp.mapRange_apply,
      Divisor.coeff_principal]
    exact (Int.mul_ediv_cancel' (hH_dvd P)).symm
  have hDχ_deg : Divisor.degree Dχ = 0 := by
    have hd := congrArg Divisor.degree hH_princ
    rw [Divisor.degree_principal, map_nsmul, nsmul_eq_mul] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (Nat.cast_ne_zero.mpr hn0)
  have hGχ_pow (z : ℂ) (hz : z ∈ uhpOpen) : Gχ ^ n =ᶠ[𝓝[≠] z] pullbackUhp Hunit.1 := by
    filter_upwards [(tendsto_ofComplex_nhdsNE hz).eventually (hGdesc_spec.1 ⟨z, hz⟩)] with w hw
    have hH_w : Hfn (.ofQuotient (Quotient.mk _ (ofComplex w))) =
        Gdesc (.ofQuotient (Quotient.mk _ (ofComplex w))) := by
      unfold Hfn; rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
        TauCeti.Setoid.map_of_le_mk]
    have hval : Hfn (.ofQuotient (Quotient.mk _ (ofComplex w))) =
        ((Gχ w ^ n : ℂ) : OnePoint ℂ) := by
      rw [hH_w, hw]; simp [Fχ, F1, twistedE4PowMF_apply, Gχ, div_pow]
    exact (RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hval).symm
  have hkeq := kummerMultiplierOfUnit_eq_of_root hL hn hH_princ hGχ_m hGχ_nt hGχ_pow
  have hhom_eq : homToAddParabolic (kummerMultiplierOfUnit hL hn hH_princ) = χadd := by
    refine Subtype.ext (AddMonoidHom.ext fun g ↦ ?_)
    let γ := Additive.toMul g
    rw [homToAddParabolic_apply, hkeq]
    have hχ_eq : unitMultiplierOfRoot hn0 hGχ_m hGχ_nt hGχ_pow
        (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 Hunit.1 ⟨δ, hδ⟩ hz) γ = χ.1 γ := by
      refine unitMultiplierOfRoot_eq_of_eventuallyEq hn0 hGχ_m hGχ_nt hGχ_pow
        (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 Hunit.1 ⟨δ, hδ⟩ hz) γ fun z hz ↦ ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w hw
      have hw' : 0 < w.im := hw
      let τ : ℍ := ⟨w, hw'⟩
      have hslχ := congrFun (twistedE4_slash_gamma1 χ γ) τ
      have hsl1 := congrFun (twistedE4_slash_gamma1 χ1 γ) τ
      rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at hslχ hsl1
      simp only [χ1, Subgroup.coe_one, MonoidHom.one_apply, Units.val_one, one_mul] at hsl1
      have hdnz : denom γ.1 τ ^ (-4 : ℤ) ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ.1 τ)
      simp only [Function.comp_apply, Gχ, sl2MobiusComplex_eq_coe_smul γ.1 hw',
        ofComplex_apply_of_im_pos hw', ofComplex_apply]
      change twistedE4 χ (γ.1 • τ) / twistedE4 χ1 (γ.1 • τ) =
        (((χ.1 γ : rootsOfUnity n ℂ) : ℂˣ) : ℂ) * (twistedE4 χ τ / twistedE4 χ1 τ)
      rw [(eq_div_iff hdnz).mpr hslχ, (eq_div_iff hdnz).mpr hsl1,
        div_div_div_cancel_right₀ hdnz, mul_div_assoc]
    rw [hχ_eq]; simp [χ, γ]
  exact ⟨Dχ, Hunit, hH_princ, hDχ_deg, hhom_eq⟩

theorem kummerMultiplierX1_surjective {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (kummerMultiplierX1 hL hn) := fun χadd ↦
  (exists_divisor_unit_of_parabolicAddHom hL hn χadd).elim fun D hD ↦
    hD.elim fun H hH ↦
      hH.elim fun hprinc ⟨hdeg, hhom⟩ ↦ by
        let cχ_ker : (Divisor.degreeClass (isFunctionField_X1 hL)).ker :=
          Divisor.degreeZeroClassHom (isFunctionField_X1 hL) ⟨D, AddMonoidHom.mem_ker.mpr hdeg⟩
        have hcχ_tor : cχ_ker ∈ _root_.AddSubgroup.torsionBy
            (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ) := by
          change (n : ℤ) • cχ_ker = 0
          rw [natCast_zsmul, ← map_nsmul]
          exact (Divisor.degreeZeroClassHom_eq_zero_iff (isFunctionField_X1 hL)).mpr ⟨H, hprinc⟩
        exact ⟨⟨cχ_ker, hcχ_tor⟩,
          (kummerMultiplierX1_apply_eq_of_unit hL hn ⟨cχ_ker, hcχ_tor⟩
            (Divisor.coe_degreeZeroClassHom_apply (isFunctionField_X1 hL)
              ⟨D, AddMonoidHom.mem_ker.mpr hdeg⟩).symm hprinc).trans hhom⟩

/-- Analytic Kummer–Picard isomorphism between $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ and
parabolic-trivial homomorphisms $\Gamma_1(L) \to \mu_n(\mathbb{C})$. -/
def analyticKummerMultiplierEquiv {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ) ≃+
      parabolicAddHomSubgroup (Gamma1 L) (Additive (rootsOfUnity n ℂ)) :=
  AddEquiv.ofBijective (kummerMultiplierX1 hL hn)
    ⟨kummerMultiplierX1_injective hL hn, kummerMultiplierX1_surjective hL hn⟩

private def parabolicAddHomCongr (Γ : Subgroup SL(2, ℤ)) {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    parabolicAddHomSubgroup Γ A ≃+ parabolicAddHomSubgroup Γ B where
  toFun χ := ⟨e.toAddMonoidHom.comp χ.1, fun γ α hα ↦ by simp [χ.2 γ α hα]⟩
  invFun χ := ⟨e.symm.toAddMonoidHom.comp χ.1, fun γ α hα ↦ by simp [χ.2 γ α hα]⟩
  left_inv χ := Subtype.ext (AddMonoidHom.ext fun _ ↦ e.symm_apply_apply _)
  right_inv χ := Subtype.ext (AddMonoidHom.ext fun _ ↦ e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (AddMonoidHom.ext fun _ ↦ map_add e _ _)

/-- Analytic Kummer–Picard isomorphism identifying $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ with
$\mathrm{Hom}_{\mathbb{Z}}(\ker(\partial_{\Gamma_1(L)}), \mathbb{Z}/n\mathbb{Z})$. -/
def analyticKummerPicardEquiv {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ) ≃+
      (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :=
  have : NeZero n := ⟨by omega⟩
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)
  have hζ : IsPrimitiveRoot ζ n :=
    ⟨Units.ext (by
        simpa [ζ] using (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one),
      fun l hl ↦ (Complex.isPrimitiveRoot_exp n (by omega)).dvd_of_pow_eq_one l
        (by simpa [ζ] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hl)⟩
  (analyticKummerMultiplierEquiv hL hn).trans <|
    (parabolicAddHomCongr (Gamma1 L) hζ.zmodEquivRootsOfUnity.symm).trans
      (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)).symm

/-- Finiteness of $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ for $L \ge 5$ and $n \ge 1$. -/
theorem finite_torsionBy_picZero_X1 {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    Finite (_root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) := by
  have : NeZero L := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have _fin := finite_parabolicAddHomSubgroup (Gamma1 L) (ZMod n)
  exact Finite.of_equiv _ ((kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)).symm.trans
    (analyticKummerPicardEquiv hL hn).symm).toEquiv

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveKummer
