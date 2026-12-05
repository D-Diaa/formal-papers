module

public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.RealEdgeAsymptotic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.MellinTransform
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Level-One Rankin--Selberg Unfolding, Entire Continuation, and Petersson Residue

This leaf carries out the geometric upper-half-plane Rankin--Selberg unfolding and constructs the
entire pole-cleared continuation of `L(s, g × g̅)` for level-`1` cuspidal newforms
`g : Newform 1 (k : ℤ)` (`1 ≤ k`), proving strict positivity of the Petersson residue at `s = 1`,
exactness of the abscissa of absolute convergence `σ_a(R_g) = 1`, and the real-axis `O((σ - 1)⁻¹)`
bound as `σ → 1⁺` (Rankin 1939, Selberg 1940, Shimura 1975, and Iwaniec 1997, Ch. 13):

1. **Parabolic Coset-Ray Decomposition (`cosetRayEquiv1`)**:
   Bijects nonzero integer lattice pairs `{p : ℤ × ℤ // p ≠ 0}` with
   `Bool × {c : ℕ // 0 < c} × (PSL(2, ℤ) ⧸ H_∞)` via Bézout row lifts in `SL(2, ℤ)`, expressing
   `(1 / 2) * (θ(t, w) - 1)` as a double `tsum` over positive radial scales and parabolic cosets,
   and proves that the open unit strip `{0 < Re(w) < 1}` is a fundamental domain for `H_∞`.
2. **Horizontal Parseval and Vertical Gamma Strip Integration (`strip_lintegral_normSq_im_rpow`)**:
   Integrates `|g(z)|² y^{σ + k}` over `{0 < Re(z) < 1}` against hyperbolic measure `dx dy / y²`
   by combining horizontal Fourier-Parseval orthogonality with mode-by-mode vertical Mellin Gamma
   integration.
3. **Entire Regularized Continuation, Positive Petersson Residue, and Exact Abscissa `σ_a = 1`**:
   Constructs `entireLevelOneRankinReg f` (`Differentiable ℂ`) from `levelOneThetaWeakFEPair f`,
   evaluates `entireLevelOneRankinReg f 1 = (π (4π)^k / (2 Γ(k))) * levelOnePeterssonSelf f` with
   strictly positive real part whenever `f ≠ 0`, proves
   `entireLevelOneRankinReg g.toCuspForm s = (s - 1) * LSeries (rankinSelfCoeff g) s` across
   `{1 < Re(s)}`, deduces `abscissaOfAbsConv (rankinSelfCoeff g) = 1`, and establishes
   `LSeries (rankinSelfCoeff g) σ = O((σ - 1)⁻¹)` on `𝓝[>] 1`.

## References

- R. A. Rankin (1939), *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35**, 357--372.
- A. Selberg (1940), *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der
  Modulformen nahe verbunden ist*, Arch. Math. Naturvid. **43**, 47--50.
- G. Shimura (1975), *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3)
  **31**, 79--98.
- H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics
  **17**, American Mathematical Society, Chapter 13.
-/

@[expose] public section

open Asymptotics Complex CongruenceSubgroup Filter Finset HeckeRing.GL2
open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup MeasureTheory
open ModularSymbols.LandauDirichlet Set
open UpperHalfPlane hiding I
open scoped ComplexOrder MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace ModularSymbols.RankinEdge.Unfolding

/-! ### 1. Parabolic Coset-Ray Decomposition and Fundamental Strip -/

section CosetRayAndStrip

private def HInftyPSL : Subgroup PSL(2, ℤ) :=
  Subgroup.zpowers (QuotientGroup.mk ModularGroup.T : PSL(2, ℤ))

private lemma T_psl_zpow_smul (n : ℤ) (w : ℍ) :
    (((QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) ^ n) • w) = (n : ℝ) +ᵥ w := by
  rw [← QuotientGroup.mk_zpow, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]

private def openUnitStrip : Set ℍ := {w : ℍ | 0 < w.re ∧ w.re < 1}

private lemma measurableSet_openUnitStrip : MeasurableSet openUnitStrip :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const) |>.measurableSet

private lemma isFundamentalDomain_openUnitStrip :
    IsFundamentalDomain HInftyPSL openUnitStrip (volume : Measure ℍ) := by
  refine ⟨measurableSet_openUnitStrip.nullMeasurableSet, ?_, ?_⟩
  · have hnull : (volume : Measure ℍ) (⋃ m : ℤ, {w : ℍ | w.re = (m : ℝ)}) = 0 :=
      measure_iUnion_null fun m ↦ TauCeti.UpperHalfPlane.volume_setOf_re_eq (m : ℝ)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    let n : ℤ := -Int.floor w.re
    refine ⟨⟨(QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) ^ n,
      Subgroup.zpow_mem_zpowers _ n⟩, ?_⟩
    change (((QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) ^ n) • w) ∈ openUnitStrip
    rw [T_psl_zpow_smul]
    have hlo : (Int.floor w.re : ℝ) < w.re := lt_of_le_of_ne (Int.floor_le w.re)
      (fun heq ↦ hw (Set.mem_iUnion.mpr ⟨Int.floor w.re, heq.symm⟩))
    have hhi : w.re < (Int.floor w.re : ℝ) + 1 := Int.lt_floor_add_one w.re
    simp only [openUnitStrip, Set.mem_ofPred_eq, UpperHalfPlane.vadd_re, n, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  · intro g₁ g₂ hne
    obtain ⟨n₁, hn₁⟩ := Subgroup.mem_zpowers_iff.mp g₁.2
    obtain ⟨n₂, hn₂⟩ := Subgroup.mem_zpowers_iff.mp g₂.2
    have hnne : n₁ ≠ n₂ := fun h ↦ hne (Subtype.ext (by rw [← hn₁, ← hn₂, h]))
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    obtain ⟨w₁, ⟨hw₁0, hw₁1⟩, rfl⟩ := hz₁
    obtain ⟨w₂, ⟨hw₂0, hw₂1⟩, heq⟩ := hz₂
    change (g₂ : PSL(2, ℤ)) • w₂ = (g₁ : PSL(2, ℤ)) • w₁ at heq
    rw [← hn₂, T_psl_zpow_smul, ← hn₁, T_psl_zpow_smul] at heq
    have hre := congrArg UpperHalfPlane.re heq
    simp only [UpperHalfPlane.vadd_re] at hre
    have hdiff : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := mod_cast Int.one_le_abs (sub_ne_zero.mpr hnne)
    linarith

private lemma sl2_neg_mul (A B : SL(2, ℤ)) : (-A) * B = -(A * B) := Subtype.ext (Matrix.ext
  fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma sl2_mul_neg (A B : SL(2, ℤ)) : A * (-B) = -(A * B) := Subtype.ext (Matrix.ext
  fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma sl2_neg_inv (A : SL(2, ℤ)) : (-A)⁻¹ = -A⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [sl2_neg_mul, sl2_mul_neg, neg_neg, mul_inv_cancel])

private lemma sl2_mul_entry (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_inv_entries (A : SL(2, ℤ)) :
    (A⁻¹ : SL(2, ℤ)) 0 0 = A 1 1 ∧ (A⁻¹ : SL(2, ℤ)) 0 1 = -A 0 1 ∧
      (A⁻¹ : SL(2, ℤ)) 1 0 = -A 1 0 ∧ (A⁻¹ : SL(2, ℤ)) 1 1 = A 0 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℤ) * B = 1 := Matrix.ext fun i j ↦ by
    fin_cases i
    · fin_cases j
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdet
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    · fin_cases j
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdet
  have hBdet : B.det = 1 := by
    simp only [B, Matrix.det_fin_two_of]
    linear_combination hdet
  rw [show A⁻¹ = (⟨B, hBdet⟩ : SL(2, ℤ)) from inv_eq_of_mul_eq_one_right (Subtype.ext hmul)]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma T_zpow_mul_row_one (m : ℤ) (X : SL(2, ℤ)) :
    (ModularGroup.T ^ m * X) 1 0 = X 1 0 ∧ (ModularGroup.T ^ m * X) 1 1 = X 1 1 := by
  have h10 : (ModularGroup.T ^ m) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ m) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  rw [sl2_mul_entry, sl2_mul_entry, h10, h11]
  omega

private lemma eq_T_zpow_of_row_one {M : SL(2, ℤ)} (h10 : M 1 0 = 0) (h11 : M 1 1 = 1) :
    M = ModularGroup.T ^ (M 0 1) := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M
  rw [h10, h11, mul_one, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i
  · fin_cases j
    · simp [ModularGroup.coe_T_zpow, hdet]
    · simp [ModularGroup.coe_T_zpow]
  · fin_cases j
    · simp [ModularGroup.coe_T_zpow, h10]
    · simp [ModularGroup.coe_T_zpow, h11]

private lemma mul_eq_T_zpow_of_inv_row_eq {X Z : SL(2, ℤ)}
    (hc : X 1 0 = Z⁻¹ 1 0) (hd : X 1 1 = Z⁻¹ 1 1) : X * Z = ModularGroup.T ^ ((X * Z) 0 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2_inv_entries Z⁻¹
  have hZ : Z = (Z⁻¹)⁻¹ := (inv_inv Z).symm
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one Z⁻¹
  refine eq_T_zpow_of_row_one ?_ ?_
  · rw [hZ, sl2_mul_entry, h00, h10, hc, hd]
    ring
  · rw [hZ, sl2_mul_entry, h01, h11, hc, hd]
    linear_combination hdet

private lemma quotient_HInftyPSL_eq_iff_inv_row (γ₁ γ₂ : SL(2, ℤ)) :
    (QuotientGroup.mk (QuotientGroup.mk γ₁ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ HInftyPSL) =
      QuotientGroup.mk (QuotientGroup.mk γ₂ : PSL(2, ℤ)) ↔
    (γ₁⁻¹ 1 0 = γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = γ₂⁻¹ 1 1) ∨
      (γ₁⁻¹ 1 0 = -γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = -γ₂⁻¹ 1 1) := by
  rw [QuotientGroup.eq, HInftyPSL, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hval : (QuotientGroup.mk (γ₁⁻¹ * γ₂) : PSL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hn]
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
      (QuotientGroup.eq.mp hval) with h1 | hneg
    · have h3 : ModularGroup.T ^ n = γ₁⁻¹ * γ₂ := (eq_of_inv_mul_eq_one h1).symm
      have heq : γ₂⁻¹ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by rw [← h3, zpow_neg]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      exact Or.inl ⟨((congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq).trans hrow.1).symm,
        ((congrArg (fun M : SL(2, ℤ) ↦ M 1 1) heq).trans hrow.2).symm⟩
    · have h3 : -(γ₁⁻¹ * γ₂) = ModularGroup.T ^ n := by
        have hmul := (congrArg (γ₁⁻¹ * γ₂ * ·) hneg).symm
        rwa [← mul_assoc, mul_inv_cancel, one_mul, sl2_mul_neg, mul_one] at hmul
      have h4 : (γ₁⁻¹ * γ₂)⁻¹ = -(ModularGroup.T ^ (-n)) := by
        have hinv := congrArg Inv.inv h3
        rw [sl2_neg_inv, ← zpow_neg] at hinv
        exact neg_eq_iff_eq_neg.mp hinv
      have heq : γ₂⁻¹ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by rw [h4, sl2_neg_mul]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      have hc0 := (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq).trans (congrArg Neg.neg hrow.1)
      have hd0 := (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) heq).trans (congrArg Neg.neg hrow.2)
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · have hMT := mul_eq_T_zpow_of_inv_row_eq hc hd
      refine ⟨(γ₁⁻¹ * γ₂) 0 1, ?_⟩
      rw [← QuotientGroup.mk_zpow, ← hMT, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · let Y : SL(2, ℤ) := -γ₂
      have hY_inv : Y⁻¹ = -γ₂⁻¹ := sl2_neg_inv γ₂
      have hMT := mul_eq_T_zpow_of_inv_row_eq (X := γ₁⁻¹) (Z := Y)
        (hc.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) hY_inv.symm))
        (hd.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) hY_inv.symm))
      refine ⟨(γ₁⁻¹ * Y) 0 1, ?_⟩
      rw [← QuotientGroup.mk_zpow, ← hMT, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        show (QuotientGroup.mk Y : PSL(2, ℤ)) = QuotientGroup.mk γ₂ from mk_neg γ₂]

private def sl2Bezout (m r : ℤ) (hcop : Nat.Coprime m.natAbs r.natAbs) : SL(2, ℤ) := by
  have hgcd : (Int.gcd m r : ℤ) = 1 := mod_cast (show Nat.gcd m.natAbs r.natAbs = 1 from hcop)
  refine ⟨Matrix.of ![![Int.gcdB m r, -Int.gcdA m r], ![m, r]], ?_⟩
  simp only [Matrix.det_fin_two_of]
  linear_combination (Int.gcd_eq_gcd_ab m r).symm.trans hgcd

private noncomputable def cosetRepSL2 (c : PSL(2, ℤ) ⧸ HInftyPSL) : SL(2, ℤ) :=
  (c.out : PSL(2, ℤ)).out

private lemma cosetRepSL2_mk_eq (c : PSL(2, ℤ) ⧸ HInftyPSL) :
    (QuotientGroup.mk (cosetRepSL2 c) : PSL(2, ℤ)) = c.out :=
  QuotientGroup.out_eq' c.out

private lemma quotient_mk_cosetRepSL2 (c : PSL(2, ℤ) ⧸ HInftyPSL) :
    (QuotientGroup.mk (QuotientGroup.mk (cosetRepSL2 c) : PSL(2, ℤ)) :
      PSL(2, ℤ) ⧸ HInftyPSL) = c := by
  rw [cosetRepSL2_mk_eq]
  exact QuotientGroup.out_eq' c

private lemma cosetRep_inv_coprime (c : PSL(2, ℤ) ⧸ HInftyPSL) :
    Nat.Coprime ((cosetRepSL2 c)⁻¹ 1 0).natAbs ((cosetRepSL2 c)⁻¹ 1 1).natAbs ∧
      (((cosetRepSL2 c)⁻¹ 1 0, (cosetRepSL2 c)⁻¹ 1 1) ≠ (0, 0)) := by
  let M₀ : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M₀
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_), fun h0 ↦ ?_⟩
  · rw [← Int.natCast_dvd_natCast]
    have hd1 : (Nat.gcd (M₀ 1 0).natAbs (M₀ 1 1).natAbs : ℤ) ∣ M₀ 1 0 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (M₀ 1 0).natAbs (M₀ 1 1).natAbs : ℤ) ∣ M₀ 1 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd_comb := dvd_sub (dvd_mul_of_dvd_right hd2 (M₀ 0 0)) (dvd_mul_of_dvd_right hd1 (M₀ 0 1))
    rwa [show M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0 = 1 from hdet] at hd_comb
  · obtain ⟨hu0, hv0⟩ := Prod.mk.inj h0
    change M₀ 1 0 = 0 at hu0
    change M₀ 1 1 = 0 at hv0
    rw [hu0, hv0, mul_zero, mul_zero, sub_zero] at hdet
    omega

private def sgnInt (b : Bool) (g : ℕ) : ℤ := if b then (g : ℤ) else -(g : ℤ)

@[simp] private lemma sgnInt_true (g : ℕ) : sgnInt true g = (g : ℤ) := rfl

@[simp] private lemma sgnInt_false (g : ℕ) : sgnInt false g = -(g : ℤ) := rfl

private lemma sgnInt_ne_zero (b : Bool) {g : ℕ} (hg : 0 < g) : sgnInt b g ≠ 0 := by
  cases b
  · exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hg.ne')
  · exact Int.natCast_ne_zero.mpr hg.ne'

private lemma natAbs_sgnInt (b : Bool) (g : ℕ) : (sgnInt b g).natAbs = g := by
  cases b
  · simp
  · simp

private noncomputable def cosetRayMap1
    (x : Bool × {g : ℕ // 0 < g} × (PSL(2, ℤ) ⧸ HInftyPSL)) :
    {p : ℤ × ℤ // p ≠ 0} :=
  ⟨(sgnInt x.1 x.2.1.1 * (cosetRepSL2 x.2.2)⁻¹ 1 0,
      sgnInt x.1 x.2.1.1 * (cosetRepSL2 x.2.2)⁻¹ 1 1),
    fun h0 ↦ by
      obtain ⟨_, huv_ne⟩ := cosetRep_inv_coprime x.2.2
      have h0' : (sgnInt x.1 x.2.1.1 * (cosetRepSL2 x.2.2)⁻¹ 1 0,
          sgnInt x.1 x.2.1.1 * (cosetRepSL2 x.2.2)⁻¹ 1 1) = (0, 0) := h0
      obtain ⟨h1, h2⟩ := Prod.mk.inj h0'
      have hs := sgnInt_ne_zero x.1 x.2.1.2
      exact huv_ne (Prod.ext ((mul_eq_zero.mp h1).resolve_left hs)
        ((mul_eq_zero.mp h2).resolve_left hs))⟩

private lemma cosetRayMap1_val (b : Bool) (g : {g : ℕ // 0 < g}) (c : PSL(2, ℤ) ⧸ HInftyPSL) :
    (cosetRayMap1 (b, g, c)).1 =
      (sgnInt b g.1 * (cosetRepSL2 c)⁻¹ 1 0, sgnInt b g.1 * (cosetRepSL2 c)⁻¹ 1 1) :=
  rfl

private noncomputable def cosetRayEquiv1 :
    Bool × {g : ℕ // 0 < g} × (PSL(2, ℤ) ⧸ HInftyPSL) ≃ {p : ℤ × ℤ // p ≠ 0} := by
  refine Equiv.ofBijective cosetRayMap1 ⟨?_, ?_⟩
  · rintro ⟨b₁, g₁, c₁⟩ ⟨b₂, g₂, c₂⟩ heq
    have hval := Subtype.ext_iff.mp heq
    rw [cosetRayMap1_val, cosetRayMap1_val] at hval
    obtain ⟨hm_eq, hr_eq⟩ := Prod.mk.inj hval
    let M₁ : SL(2, ℤ) := (cosetRepSL2 c₁)⁻¹
    let M₂ : SL(2, ℤ) := (cosetRepSL2 c₂)⁻¹
    change sgnInt b₁ g₁.1 * M₁ 1 0 = sgnInt b₂ g₂.1 * M₂ 1 0 at hm_eq
    change sgnInt b₁ g₁.1 * M₁ 1 1 = sgnInt b₂ g₂.1 * M₂ 1 1 at hr_eq
    obtain ⟨hcop₁, huv_ne₁⟩ := cosetRep_inv_coprime c₁
    obtain ⟨hcop₂, _⟩ := cosetRep_inv_coprime c₂
    have hg_eq : g₁.1 = g₂.1 := by
      have hg₁ : Nat.gcd (sgnInt b₁ g₁.1 * M₁ 1 0).natAbs
          (sgnInt b₁ g₁.1 * M₁ 1 1).natAbs = g₁.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₁.gcd_eq_one,
          mul_one]
      have hg₂ : Nat.gcd (sgnInt b₂ g₂.1 * M₂ 1 0).natAbs
          (sgnInt b₂ g₂.1 * M₂ 1 1).natAbs = g₂.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₂.gcd_eq_one,
          mul_one]
      exact hg₁.symm.trans
        ((congrArg₂ (fun a b : ℤ ↦ Nat.gcd a.natAbs b.natAbs) hm_eq hr_eq).trans hg₂)
    have hg_sub : g₁ = g₂ := Subtype.ext hg_eq
    subst hg_sub
    have hs_ne := sgnInt_ne_zero b₁ g₁.2
    by_cases hb : b₁ = b₂
    · subst hb
      have hc10 : M₁ 1 0 = M₂ 1 0 := mul_left_cancel₀ hs_ne hm_eq
      have hv_eq : M₁ 1 1 = M₂ 1 1 := mul_left_cancel₀ hs_ne hr_eq
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mk_cosetRepSL2 c₁, ← quotient_mk_cosetRepSL2 c₂]
        exact (quotient_HInftyPSL_eq_iff_inv_row (cosetRepSL2 c₁) (cosetRepSL2 c₂)).mpr
          (Or.inl ⟨hc10, hv_eq⟩)
      subst hc_eq
      rfl
    · have hs_neg : sgnInt b₂ g₁.1 = -sgnInt b₁ g₁.1 := by
        cases b₁
        · cases b₂
          · exact False.elim (hb rfl)
          · simp
        · cases b₂
          · simp
          · exact False.elim (hb rfl)
      rw [hs_neg, neg_mul] at hm_eq hr_eq
      have hu_neg : M₁ 1 0 = -(M₂ 1 0) := mul_left_cancel₀ hs_ne (by linarith)
      have hv_neg : M₁ 1 1 = -(M₂ 1 1) := mul_left_cancel₀ hs_ne (by linarith)
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mk_cosetRepSL2 c₁, ← quotient_mk_cosetRepSL2 c₂]
        exact (quotient_HInftyPSL_eq_iff_inv_row (cosetRepSL2 c₁) (cosetRepSL2 c₂)).mpr
          (Or.inr ⟨hu_neg, hv_neg⟩)
      subst hc_eq
      have hu0 : (cosetRepSL2 c₁)⁻¹ 1 0 = -((cosetRepSL2 c₁)⁻¹ 1 0) := hu_neg
      have hv0 : (cosetRepSL2 c₁)⁻¹ 1 1 = -((cosetRepSL2 c₁)⁻¹ 1 1) := hv_neg
      exact False.elim (huv_ne₁ (Prod.ext (by omega) (by omega)))
  · intro p
    let g : ℕ := Nat.gcd p.1.1.natAbs p.1.2.natAbs
    have hg_pos : 0 < g := by
      by_cases hm : p.1.1 = 0
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr fun hr ↦ p.2 (Prod.ext hm hr))
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm)
    let m' : ℤ := p.1.1 / (g : ℤ)
    let r' : ℤ := p.1.2 / (g : ℤ)
    have hm_eq : (g : ℤ) * m' = p.1.1 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hr_eq : (g : ℤ) * r' = p.1.2 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hcop_mr : Nat.Coprime m'.natAbs r'.natAbs := by
      have h1 : g * Nat.gcd m'.natAbs r'.natAbs = g := by
        rw [← Nat.gcd_mul_left,
          show g * m'.natAbs = p.1.1.natAbs by rw [← hm_eq, Int.natAbs_mul, Int.natAbs_natCast],
          show g * r'.natAbs = p.1.2.natAbs by rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]]
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm))
    let γ₀ : SL(2, ℤ) := sl2Bezout m' r' hcop_mr
    let c : PSL(2, ℤ) ⧸ HInftyPSL := QuotientGroup.mk (QuotientGroup.mk γ₀⁻¹ : PSL(2, ℤ))
    have hrow := (quotient_HInftyPSL_eq_iff_inv_row γ₀⁻¹ (cosetRepSL2 c)).mp
      (quotient_mk_cosetRepSL2 c).symm
    rw [inv_inv, show γ₀ 1 0 = m' from rfl, show γ₀ 1 1 = r' from rfl] at hrow
    rcases hrow with ⟨hc10, hc11⟩ | ⟨hc10, hc11⟩
    · refine ⟨(true, ⟨g, hg_pos⟩, c), Subtype.ext ?_⟩
      rw [cosetRayMap1_val, sgnInt_true, ← hc10, ← hc11]
      exact Prod.ext hm_eq hr_eq
    · refine ⟨(false, ⟨g, hg_pos⟩, c), Subtype.ext ?_⟩
      rw [cosetRayMap1_val, sgnInt_false,
        show (cosetRepSL2 c)⁻¹ 1 0 = -m' by linarith,
        show (cosetRepSL2 c)⁻¹ 1 1 = -r' by linarith]
      exact Prod.ext (by linarith [hm_eq]) (by linarith [hr_eq])

private lemma half_latticeTheta_sub_one_eq_tsum_cosets {t : ℝ} (ht : 0 < t) (w : ℍ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ * (Real.latticeTheta t w - 1)) =
      ∑' g : {g : ℕ // 0 < g}, ∑' c : PSL(2, ℤ) ⧸ HInftyPSL,
        ENNReal.ofReal (Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t /
          (((c.out : PSL(2, ℤ))⁻¹ • w).im))) := by
  let term0 : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-Real.pi * t * (‖(p.1 : ℂ) * (w : ℂ) + (p.2 : ℂ)‖ ^ 2 / w.im))
  have hs0 : Summable term0 := Real.summable_latticeTheta_term ht w
  let term : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦
    Real.exp (-Real.pi * t * Complex.normSq ((p.1.1 : ℂ) * (w : ℂ) + (p.1.2 : ℂ)) / w.im)
  have hsum_term : Summable term :=
    (hs0.comp_injective Subtype.val_injective).congr fun p ↦ by
      simp only [Function.comp_apply, term0, term, ← Complex.normSq_eq_norm_sq, mul_div_assoc']
  have hθ_sub : Real.latticeTheta t w - 1 = ∑' p : {p : ℤ × ℤ // p ≠ 0}, term p := by
    have hsplit := hs0.tsum_eq_add_tsum_ite (0, 0)
    have h00 : term0 (0, 0) = 1 := by simp [term0]
    have hite : (∑' p : ℤ × ℤ, if p = (0, 0) then 0 else term0 p) =
        ∑' p : {p : ℤ × ℤ // p ≠ 0}, term p := by
      change _ = ∑' p : ↑{p : ℤ × ℤ | p ≠ 0}, term p
      rw [tsum_subtype {p : ℤ × ℤ | p ≠ 0} (fun p : ℤ × ℤ ↦
        Real.exp (-Real.pi * t * Complex.normSq ((p.1 : ℂ) * (w : ℂ) + (p.2 : ℂ)) / w.im))]
      refine tsum_congr fun p ↦ ?_
      by_cases hp : p = (0, 0)
      · subst hp
        simp
      · have hp0 : p ∈ {q : ℤ × ℤ | q ≠ 0} := hp
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp h), Set.indicator_of_mem hp0]
        simp only [term0, ← Complex.normSq_eq_norm_sq, mul_div_assoc']
    rw [Real.latticeTheta_def, show (∑' p : ℤ × ℤ,
      Real.exp (-Real.pi * t * (‖(p.1 : ℂ) * (w : ℂ) + (p.2 : ℂ)‖ ^ 2 / w.im))) =
      ∑' p : ℤ × ℤ, term0 p from rfl, hsplit, h00, hite]
    ring
  rw [hθ_sub, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_tsum_of_nonneg (fun p ↦ (Real.exp_pos _).le) hsum_term,
    ← cosetRayEquiv1.tsum_eq, tsum_prod', tsum_bool]
  have hbool : ∀ (b : Bool) (gc : {g : ℕ // 0 < g} × (PSL(2, ℤ) ⧸ HInftyPSL)),
      ENNReal.ofReal (term (cosetRayEquiv1 (b, gc))) =
        ENNReal.ofReal (Real.exp (-Real.pi * (gc.1.1 : ℝ) ^ 2 * t /
          (((gc.2.out : PSL(2, ℤ))⁻¹ • w).im))) := by
    intro b ⟨g, c⟩
    let M₀ : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
    have hsgn_sq : Complex.normSq (sgnInt b g.1 : ℂ) = (g.1 : ℝ) ^ 2 := by
      cases b
      · simp [Complex.normSq_neg, Complex.normSq_natCast, sq]
      · simp [Complex.normSq_natCast, sq]
    have hden_eq : ((M₀ 1 0 : ℤ) : ℂ) * (w : ℂ) + ((M₀ 1 1 : ℤ) : ℂ) = denom M₀ w := by
      simp [denom]
    have hcout_inv : (c.out : PSL(2, ℤ))⁻¹ = QuotientGroup.mk M₀ := by
      rw [← cosetRepSL2_mk_eq c, ← QuotientGroup.mk_inv]
    have hden_ne : Complex.normSq (denom M₀ w) ≠ 0 := by
      have him_pos : 0 < (M₀ • w).im := (M₀ • w).im_pos
      rw [ModularGroup.im_smul_eq_div_normSq] at him_pos
      exact fun h0 ↦ by simp [h0] at him_pos
    have hray : (cosetRayEquiv1 (b, (g, c))).1 = (sgnInt b g.1 * M₀ 1 0, sgnInt b g.1 * M₀ 1 1) :=
      rfl
    have hnsq : Complex.normSq (((sgnInt b g.1 * M₀ 1 0 : ℤ) : ℂ) * (w : ℂ) +
        ((sgnInt b g.1 * M₀ 1 1 : ℤ) : ℂ)) =
        (g.1 : ℝ) ^ 2 * (w.im / (((c.out : PSL(2, ℤ))⁻¹ • w).im)) := by
      rw [show (((sgnInt b g.1 * M₀ 1 0 : ℤ) : ℂ) * (w : ℂ) +
            ((sgnInt b g.1 * M₀ 1 1 : ℤ) : ℂ)) =
          (sgnInt b g.1 : ℂ) * (((M₀ 1 0 : ℤ) : ℂ) * (w : ℂ) + ((M₀ 1 1 : ℤ) : ℂ)) by
          push_cast
          ring,
        Complex.normSq_mul, hsgn_sq, hden_eq, hcout_inv, UpperHalfPlane.pslMk_smul,
        ModularGroup.im_smul_eq_div_normSq]
      field_simp [hden_ne, w.im_ne_zero]
    dsimp only [term]
    rw [hray, hnsq]
    congr 2
    field_simp [w.im_ne_zero, UpperHalfPlane.im_ne_zero _]
  rw [tsum_congr (hbool false), tsum_congr (hbool true), ← two_mul, ← mul_assoc]
  have h2cancel : ENNReal.ofReal (2 : ℝ)⁻¹ * (2 : ℝ≥0∞) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [h2cancel, one_mul, tsum_prod']

end CosetRayAndStrip

/-! ### 2. Horizontal Parseval and Vertical Gamma Strip Integration -/

section StripParsevalMellin

private lemma lintegral_ofReal_rpow_mul_exp_neg {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t)))) =
      ENNReal.ofReal (r ^ (-a) * Real.Gamma a) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) :=
    IntegrableOn.congr_fun
      (TauCeti.mellinConvergent_exp_neg_mul hr (z := (a : ℂ)) (by simpa using ha)).norm
      (fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        simp) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le]

private def mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

private lemma continuous_mkReIm {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ ↦ mkReIm x hy := by
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I
  fun_prop

private lemma norm_sq_qExpansion_term_eq {k : ℕ} (g : Newform 1 (k : ℤ)) (σ : ℝ) (n : ℕ) :
    ‖(qExpansion 1 g.toCuspForm).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)) =
      ‖LSeries.term (CuspBridge.normSqSeq (g.symmPowerCoeff 1)) (σ : ℂ) n‖ := by
  have h1per : (1 : ℝ) ∈ ((Gamma1 1).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map 1
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero g.toCuspForm zero_lt_one h1per]
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [CuspBridge.qExpansion_coeff_eq_symmPowerCoeff_one_mul g n, Int.cast_natCast, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (((k : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hn_pos.le,
      show (((k : ℝ) - 1) / 2) * (2 : ℕ) = (k : ℝ) - 1 by
        push_cast
        ring,
      mul_assoc, ← Real.rpow_add hn_pos,
      show (k : ℝ) - 1 + -(σ + (k : ℝ) - 1) = -σ by ring,
      LSeries.norm_term_eq]
    simp only [hn, ↓reduceIte, CuspBridge.normSqSeq_apply, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), ofReal_re, Real.rpow_neg hn_pos.le, div_eq_mul_inv]

private lemma strip_lintegral_normSq_im_rpow {k : ℕ} (g : Newform 1 (k : ℤ))
    {σ : ℝ} (hσ : 2 < σ) :
    ∫⁻ z in openUnitStrip,
        ENNReal.ofReal (Complex.normSq (g.toCuspForm z) * z.im ^ (σ + (k : ℝ)))
          ∂(volume : Measure ℍ) =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
        ∑' n : ℕ, ‖(qExpansion 1 g.toCuspForm).coeff n‖ ^ 2 *
          (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) := by
  let f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ) := g.toCuspForm
  have h1per : (1 : ℝ) ∈ ((Gamma1 1).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map 1
  have hcoeff0 := CuspFormClass.qExpansion_coeff_zero f zero_lt_one h1per
  let Spos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  let mkH : Spos → ℍ := fun p ↦ mkReIm p.1.1 p.2
  have hmkH_cont : Continuous mkH := by
    refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
    change Continuous fun p : Spos ↦ (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
    fun_prop
  let Fprod : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if hp : p ∈ Spos then
    ENNReal.ofReal (‖f (mkH ⟨p, hp⟩)‖ ^ 2 * p.2 ^ (σ + (k : ℝ) - 2)) else 0
  have hFprod_meas : Measurable Fprod := by
    have hf_sub : Measurable fun p : {p : ℝ × ℝ | 0 < p.2} ↦
        ENNReal.ofReal (‖f (mkH p)‖ ^ 2 * p.1.2 ^ (σ + (k : ℝ) - 2)) := by
      have hy_cont : Continuous fun p : Spos ↦ p.1.2 :=
        continuous_snd.comp (continuous_subtype_val (p := fun q : ℝ × ℝ ↦ 0 < q.2))
      exact ENNReal.measurable_ofReal.comp ((((ModularFormClass.continuous f).comp
        hmkH_cont).norm.pow 2).mul (hy_cont.rpow_const fun p ↦ Or.inl p.2.ne')).measurable
    exact Measurable.dite hf_sub measurable_const
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
        continuous_snd).measurableSet
  have hdens_eq : ∀ z : ℍ,
      (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (z.im ^ (-2 : ℝ)) :=
    fun z ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, one_div, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg z.im_pos.le]
      norm_num
  have hmeas_dens :
      Measurable (fun z : ℍ ↦ (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [funext hdens_eq]
    exact ENNReal.measurable_ofReal.comp
      (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero).measurable
  have hmeas_int :
      Measurable (fun z : ℍ ↦ ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.comp (ModularFormClass.continuous f)).mul
        (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
  have hvol : ∫⁻ z in openUnitStrip,
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), Fprod p ∂(volume : Measure (ℝ × ℝ)) := by
    rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_dens
      hmeas_int measurableSet_openUnitStrip]
    let hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe,
        by rw [UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.map_comap]⟩
    let Φ : ℂ → ℝ≥0∞ := fun z ↦ Fprod (Complex.measurableEquivRealProd z)
    have hpt : ∀ z : ℍ, (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) = Φ (z : ℂ) := fun z ↦ by
      have hy : 0 < z.im := z.im_pos
      have hz_mem : (z.re, z.im) ∈ Spos := hy
      have hz_eq : mkH ⟨(z.re, z.im), hz_mem⟩ = z := UpperHalfPlane.ext (UpperHalfPlane.re_add_im z)
      rw [hdens_eq z, ← ENNReal.ofReal_mul (by positivity)]
      simp only [Φ, Fprod, Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, hz_mem, ↓reduceDIte, hz_eq, Complex.normSq_eq_norm_sq]
      congr 1
      rw [show z.im ^ (-2 : ℝ) * (‖f z‖ ^ 2 * z.im ^ (σ + (k : ℝ))) =
          ‖f z‖ ^ 2 * (z.im ^ (-2 : ℝ) * z.im ^ (σ + (k : ℝ))) by ring, ← Real.rpow_add hy]
      congr 2
      ring
    trans ∫⁻ z in openUnitStrip, Φ (z : ℂ) ∂(volume.comap UpperHalfPlane.coe)
    · exact lintegral_congr hpt
    rw [hmp.setLIntegral_comp_emb UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
        Φ openUnitStrip,
      Measure.restrict_restrict
        (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
          measurableSet_openUnitStrip),
      Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
      show UpperHalfPlane.coe '' openUnitStrip =
        Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) from
        Set.ext fun z ↦ ⟨fun ⟨τ, hτ, hcoe⟩ ↦ hcoe ▸ ⟨hτ, τ.im_pos⟩,
          fun hz ↦ ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩]
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding Fprod _
  rw [hvol, Measure.volume_eq_prod, setLIntegral_prod_symm _ hFprod_meas.aemeasurable]
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) 1, Fprod (x, y) =
      ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ∑' n : ℕ, ENNReal.ofReal
        (‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n : ℝ) * y))) := by
    intro y (hy : 0 < y)
    have hcont_x : Continuous fun x : ℝ ↦ ‖f (mkReIm x hy)‖ ^ 2 :=
      ((ModularFormClass.continuous f).comp (continuous_mkReIm hy)).norm.pow 2
    have hcongr_x : ∀ x : ℝ, Fprod (x, y) =
        ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ENNReal.ofReal (‖f (mkReIm x hy)‖ ^ 2) := by
      intro x
      have hmem : (x, y) ∈ Spos := hy
      simp only [Fprod, hmem, ↓reduceDIte, mkH]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    simp_rw [hcongr_x]
    rw [lintegral_const_mul (ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)))
      (f := fun x : ℝ ↦ ENNReal.ofReal (‖f (mkReIm x hy)‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hcont_x.measurable)]
    congr 1
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont_x.integrableOn_Ioc
        (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hparseval := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (f := f)
      zero_lt_one (SlashInvariantFormClass.periodic_comp_ofComplex f h1per)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hy
    simp only [inv_one, one_mul, div_one] at hparseval
    have hmk_eq : (∫ x in (0 : ℝ)..1, ‖f (mkReIm x hy)‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, ‖f ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 := rfl
    rw [hmk_eq, ← hparseval.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hparseval.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hinner y hy]
  have hpull : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) *
        (∑' n : ℕ, ENNReal.ofReal
          (‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) =
      ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) := by
    intro y (hy : 0 < y)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hpull y hy,
    lintegral_tsum fun n ↦ by fun_prop]
  have hsk_pos : 0 < σ + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmode : ∀ n : ℕ, (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) * y))))) =
      ENNReal.ofReal (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1)) *
        (‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h4pi : 0 < 4 * Real.pi := by positivity
      have hr : 0 < 4 * Real.pi * (n : ℝ) := by positivity
      simp_rw [show σ + (k : ℝ) - 2 = (σ + (k : ℝ) - 1) - 1 by ring,
        ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul (ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2))
        (f := fun y : ℝ ↦ ENNReal.ofReal
          (y ^ ((σ + (k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) (by fun_prop),
        lintegral_ofReal_rpow_mul_exp_neg hsk_pos hr, ← ENNReal.ofReal_mul (sq_nonneg _),
        Real.mul_rpow h4pi.le hn_pos.le]
      congr 1
      ring
  rw [tsum_congr hmode]
  have hsum_ls : Summable fun n : ℕ ↦
      ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)) :=
    (CuspBridge.LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re g
      (s := (σ : ℂ)) (by simpa using hσ)).norm.congr fun n ↦
      (norm_sq_qExpansion_term_eq g σ n).symm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_ls.mul_left _), tsum_mul_left]

end StripParsevalMellin

/-! ### 3. Entire Regularized Continuation, Positive Petersson Residue, and `σ_a(R_g) = 1` -/

section EntireContinuationAndResidue

/-- **Entire Regularized Level-One Rankin--Selberg Continuation**: entire extension of
`(s - 1) * LSeries (Convolution.rankinSelfCoeff g) s` to all of `ℂ` for any cusp form
`f ∈ S_k(Γ_1(1))`, canceling the kinematic Mellin pole at `s = 0` against the simple zero of
`Complex.Gamma⁻¹` via `1 / (s * Γ(s)) = 1 / Γ(s + 1)`. -/
noncomputable def entireLevelOneRankinReg {k : ℕ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ s * (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) *
    (Complex.Gamma (s + (k : ℂ) - 1))⁻¹ *
    (((s - 1) * (RealAsymptotic.levelOneThetaWeakFEPair f).Λ₀ s +
        (PoleSynthesis.levelOnePeterssonSelf f : ℂ)) * (Complex.Gamma s)⁻¹ -
      (s - 1) * (PoleSynthesis.levelOnePeterssonSelf f : ℂ) * (Complex.Gamma (s + 1))⁻¹)

/-- Definitional formula for `entireLevelOneRankinReg`. -/
theorem entireLevelOneRankinReg_def {k : ℕ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    entireLevelOneRankinReg f s =
      (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ s * (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) *
        (Complex.Gamma (s + (k : ℂ) - 1))⁻¹ *
        (((s - 1) * (RealAsymptotic.levelOneThetaWeakFEPair f).Λ₀ s +
            (PoleSynthesis.levelOnePeterssonSelf f : ℂ)) * (Complex.Gamma s)⁻¹ -
          (s - 1) * (PoleSynthesis.levelOnePeterssonSelf f : ℂ) * (Complex.Gamma (s + 1))⁻¹) :=
  rfl

private lemma differentiable_pos_cpow {c : ℝ} (hc : 0 < c) {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    Differentiable ℂ fun s : ℂ ↦ (c : ℂ) ^ (h s) := by
  rw [show (fun s : ℂ ↦ (c : ℂ) ^ (h s)) = fun s : ℂ ↦ Complex.exp (Complex.log c * h s) from
    funext fun s ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (h s)]
  exact ((differentiable_const _).mul hh).cexp

/-- `entireLevelOneRankinReg f` is entire (`Differentiable ℂ`) across all of `ℂ`. -/
theorem differentiable_entireLevelOneRankinReg {k : ℕ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ)) :
    Differentiable ℂ (entireLevelOneRankinReg f) := by
  have hπ := differentiable_pos_cpow Real.pi_pos differentiable_id
  have h4π : Differentiable ℂ fun s : ℂ ↦ (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) := by
    rw [show (fun s : ℂ ↦ (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1)) =
      fun s : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (s + (k : ℂ) - 1) by
        push_cast
        rfl]
    exact differentiable_pos_cpow (by positivity) ((differentiable_id.add_const _).sub_const _)
  have hGsk := Complex.differentiable_one_div_Gamma.comp
    ((differentiable_id.add_const (k : ℂ)).sub_const 1)
  have hGs := Complex.differentiable_one_div_Gamma
  have hGs1 := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
  let P := RealAsymptotic.levelOneThetaWeakFEPair f
  exact ((((differentiable_const _).mul hπ).mul h4π).mul hGsk).mul
    (((((differentiable_id.sub_const 1).mul P.differentiable_Λ₀).add_const _).mul hGs).sub
      (((differentiable_id.sub_const 1).mul_const _).mul hGs1))

/-- **Exact Petersson Residue Formula at `s = 1`**: `entireLevelOneRankinReg f 1` equals
`(π (4π)^k / (2 Γ(k))) * levelOnePeterssonSelf f`. -/
theorem entireLevelOneRankinReg_one {k : ℕ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ)) :
    entireLevelOneRankinReg f 1 =
      (((2 : ℝ)⁻¹ * Real.pi * (4 * Real.pi) ^ (k : ℝ) * (Real.Gamma (k : ℝ))⁻¹ *
        PoleSynthesis.levelOnePeterssonSelf f : ℝ) : ℂ) := by
  rw [entireLevelOneRankinReg_def]
  simp only [sub_self, zero_mul, zero_add, sub_zero, Complex.cpow_one, Complex.Gamma_one,
    inv_one, mul_one, add_sub_cancel_left]
  have h4π : (4 * Real.pi : ℂ) ^ (k : ℂ) = (((4 * Real.pi) ^ (k : ℝ) : ℝ) : ℂ) := by
    rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by
        push_cast
        rfl,
      show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
  have hGk : (Complex.Gamma (k : ℂ))⁻¹ = (((Real.Gamma (k : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.Gamma_ofReal, Complex.ofReal_inv]
  rw [h4π, hGk]
  push_cast
  ring

/-- **Strict Positivity of the Petersson Residue at `s = 1`**: for `1 ≤ k` and `f ≠ 0`,
`0 < (entireLevelOneRankinReg f 1).re` and `entireLevelOneRankinReg f 1 ≠ 0`. -/
theorem re_entireLevelOneRankinReg_one_pos {k : ℕ} (hk : 1 ≤ k)
    {f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ)} (hf : f ≠ 0) :
    0 < (entireLevelOneRankinReg f 1).re ∧ entireLevelOneRankinReg f 1 ≠ 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hGk_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
  have hpet_pos : 0 < PoleSynthesis.levelOnePeterssonSelf f :=
    (PoleSynthesis.levelOnePeterssonSelf_pos_iff f).mpr hf
  have hre : 0 < (entireLevelOneRankinReg f 1).re := by
    rw [entireLevelOneRankinReg_one f, Complex.ofReal_re]
    positivity
  exact ⟨hre, fun h0 ↦ by simp [h0] at hre⟩

private lemma petersson_self_sl2_smul {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) (γ : SL(2, ℤ)) (w : ℍ) :
    Complex.normSq (f (γ • w)) * (γ • w).im ^ k = Complex.normSq (f w) * w.im ^ k := by
  have hγ : γ ∈ Gamma1 1 := by
    simp [Gamma1_mem, Subsingleton.elim (γ 0 0 : ZMod 1) 1,
      Subsingleton.elim (γ 1 1 : ZMod 1) 1, Subsingleton.elim (γ 1 0 : ZMod 1) 0]
  have hslash : ⇑f ∣[k] γ = ⇑f :=
    SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ) (Subgroup.mem_map_of_mem (mapGL ℝ) hγ)
  have hpet := petersson_slash_SL k (⇑f) (⇑f) γ w
  rw [hslash, petersson_self_eq_ofReal, petersson_self_eq_ofReal] at hpet
  exact (Complex.ofReal_injective hpet).symm

private lemma entireLevelOneRankinReg_real_gt_two {k : ℕ}
    (g : Newform 1 (k : ℤ)) {σ : ℝ} (hσ : 2 < σ) :
    entireLevelOneRankinReg g.toCuspForm (σ : ℂ) =
      ((σ : ℂ) - 1) * LSeries (Convolution.rankinSelfCoeff g) (σ : ℂ) := by
  let f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (k : ℤ) := g.toCuspForm
  let P := RealAsymptotic.levelOneThetaWeakFEPair f
  let I₀ : ℂ := (PoleSynthesis.levelOnePeterssonSelf f : ℂ)
  have hσ1 : 1 < σ := by linarith
  have hσ_pos : 0 < σ := by linarith
  have hσ0C : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have h1σC : (1 : ℂ) - (σ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ1.ne)
  have hGs1 : (Complex.Gamma ((σ : ℂ) + 1))⁻¹ = (σ : ℂ)⁻¹ * (Complex.Gamma (σ : ℂ))⁻¹ := by
    rw [Complex.Gamma_add_one (σ : ℂ) hσ0C, mul_inv]
  have hPΛ : P.Λ (σ : ℂ) = P.Λ₀ (σ : ℂ) - (σ : ℂ)⁻¹ * I₀ - (1 / (1 - (σ : ℂ))) * I₀ := by
    simp [WeakFEPair.Λ, P, I₀, one_div]
  have halg : ((((σ : ℂ) - 1) * P.Λ₀ (σ : ℂ) + I₀) * (Complex.Gamma (σ : ℂ))⁻¹ -
        ((σ : ℂ) - 1) * I₀ * (Complex.Gamma ((σ : ℂ) + 1))⁻¹) =
      ((σ : ℂ) - 1) * P.Λ (σ : ℂ) * (Complex.Gamma (σ : ℂ))⁻¹ := by
    rw [hGs1, hPΛ]
    field_simp [hσ0C, h1σC]
    ring
  let G : ℝ → ℝ := fun t ↦
    ∫ τ in ModularGroup.fd, Complex.normSq (f τ) * τ.im ^ (k : ℤ) * (Real.latticeTheta t τ - 1)
  let hR : ℝ → ℝ := fun t ↦ t ^ (σ - 1) * G t
  have hm := P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ1])
  have hpt_mellin : ∀ {t : ℝ} (ht : 0 < t),
      (t : ℂ) ^ ((σ : ℂ) - 1) • (P.f t - P.f₀) = (hR t : ℂ) := fun {t} ht ↦ by
    dsimp only [P, hR]
    rw [RealAsymptotic.levelOneThetaWeakFEPair_f, RealAsymptotic.levelOneThetaWeakFEPair_f₀,
      PoleSynthesis.levelOneThetaIntegral_sub_eq_setIntegral f ht, smul_eq_mul,
      show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by
        push_cast
        rfl,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
  have hintG_c : IntegrableOn (fun t : ℝ ↦ (hR t : ℂ)) (Ioi 0) volume :=
    IntegrableOn.congr_fun hm.1 (fun _ ht ↦ hpt_mellin ht) measurableSet_Ioi
  have hint_halfG : IntegrableOn (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t)) (Ioi 0) volume := by
    have hre := hintG_c.re
    have h1 : IntegrableOn hR (Ioi 0) volume :=
      hre.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    exact h1.const_mul (2 : ℝ)⁻¹
  have hofR : (∫ t in Ioi (0 : ℝ), (hR t : ℂ)) = ((∫ t in Ioi (0 : ℝ), hR t : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ) (f := hR) (μ := volume.restrict (Ioi (0 : ℝ))))
  have hPΛ_int : (2 : ℂ)⁻¹ * P.Λ (σ : ℂ) =
      ((∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) : ℝ) : ℂ) := by
    rw [← hm.2, mellin, setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ hpt_mellin ht,
      hofR,
      show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, ← MeasureTheory.integral_const_mul]
  have hGt_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ G t := fun {t} ht ↦
    setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le _))
        (sub_nonneg.mpr (Real.one_le_latticeTheta ht τ))
  let Ψ : {c : ℕ // 0 < c} → ℝ → ℍ → ℝ≥0∞ := fun c t z ↦
    ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (k : ℤ) *
      Real.exp (-Real.pi * (c.1 : ℝ) ^ 2 * t / z.im))
  have hΨ_cont : ∀ c : {c : ℕ // 0 < c}, Continuous fun tz : ℝ × ℍ ↦
      Complex.normSq (f tz.2) * tz.2.im ^ (k : ℤ) *
        Real.exp (-Real.pi * (c.1 : ℝ) ^ 2 * tz.1 / tz.2.im) := fun c ↦
    ((Complex.continuous_normSq.comp ((ModularFormClass.continuous f).comp continuous_snd)).mul
      ((UpperHalfPlane.continuous_im.comp continuous_snd).zpow₀ _ fun tz ↦
        Or.inl tz.2.im_ne_zero)).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).div
        (UpperHalfPlane.continuous_im.comp continuous_snd) fun tz ↦ tz.2.im_ne_zero))
  have hΨ_meas : ∀ c,
      Measurable (fun tz : ℝ × ℍ ↦ ENNReal.ofReal (tz.1 ^ (σ - 1)) * Ψ c tz.1 tz.2) :=
    fun c ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (hΨ_cont c).measurable)
  have hΨ_meas_z : ∀ c t, Measurable (Ψ c t) := fun c t ↦ ENNReal.measurable_ofReal.comp
    ((hΨ_cont c).comp (continuous_const.prodMk continuous_id)).measurable
  have hunfold_t : ∀ {t : ℝ} (ht : 0 < t), ENNReal.ofReal ((2 : ℝ)⁻¹ * G t) =
      ∑' c : {c : ℕ // 0 < c}, ∫⁻ z in openUnitStrip, Ψ c t z := fun {t} ht ↦ by
    have hK_int : IntegrableOn
        (fun τ : ℍ ↦ (2 : ℝ)⁻¹ * (Complex.normSq (f τ) * τ.im ^ (k : ℤ) *
          (Real.latticeTheta t τ - 1))) ModularGroup.fd volume :=
      (PoleSynthesis.integrableOn_levelOneTheta_sub_one f ht).const_mul (2 : ℝ)⁻¹
    have hG_lint : ENNReal.ofReal ((2 : ℝ)⁻¹ * G t) =
        ∫⁻ w in ModularGroup.fdo,
          ENNReal.ofReal (Complex.normSq (f w) * w.im ^ (k : ℤ) *
            ((2 : ℝ)⁻¹ * (Real.latticeTheta t w - 1))) := by
      dsimp only [G]
      rw [← MeasureTheory.integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ fun τ ↦
          mul_nonneg (by positivity) (mul_nonneg
            (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le _))
            (sub_nonneg.mpr (Real.one_le_latticeTheta ht τ)))),
        setLIntegral_congr ModularGroup.fd_ae_eq_fdo]
      exact setLIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun w _ ↦ by
        congr 1
        ring
    rw [hG_lint]
    have hpt : ∀ w : ℍ, ENNReal.ofReal (Complex.normSq (f w) * w.im ^ (k : ℤ) *
          ((2 : ℝ)⁻¹ * (Real.latticeTheta t w - 1))) =
        ∑' c : {c : ℕ // 0 < c}, ∑' q : PSL(2, ℤ) ⧸ HInftyPSL,
          Ψ c t (((q.out : PSL(2, ℤ))⁻¹) • w) := fun w ↦ by
      rw [ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        half_latticeTheta_sub_one_eq_tsum_cosets ht w, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun c ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      let γ : SL(2, ℤ) := ((q.out : PSL(2, ℤ))⁻¹).out
      have hγ_mk : (QuotientGroup.mk γ : PSL(2, ℤ)) = (q.out : PSL(2, ℤ))⁻¹ :=
        QuotientGroup.out_eq' _
      dsimp only [Ψ]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        ← hγ_mk, UpperHalfPlane.pslMk_smul, petersson_self_sl2_smul f γ w]
    simp_rw [hpt]
    have hmeas_cq : ∀ (c : {c : ℕ // 0 < c}) (q : PSL(2, ℤ) ⧸ HInftyPSL),
        Measurable fun w : ℍ ↦ Ψ c t (((q.out : PSL(2, ℤ))⁻¹) • w) :=
      fun c q ↦ (hΨ_meas_z c t).comp (measurable_const_smul _)
    rw [lintegral_tsum fun c ↦ (Measurable.tsum fun q ↦ hmeas_cq c q).aemeasurable]
    refine tsum_congr fun c ↦ ?_
    rw [lintegral_tsum fun q ↦ (hmeas_cq c q).aemeasurable]
    have hq_emb : ∀ q : PSL(2, ℤ) ⧸ HInftyPSL,
        ∫⁻ w in ModularGroup.fdo, Ψ c t (((q.out : PSL(2, ℤ))⁻¹) • w) =
          ∫⁻ z in ((q.out : PSL(2, ℤ))⁻¹) • (ModularGroup.fdo : Set ℍ), Ψ c t z := fun q ↦ by
      rw [(measurePreserving_smul ((q.out : PSL(2, ℤ))⁻¹)
        (volume : Measure ℍ)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (Ψ c t) ModularGroup.fdo, Set.image_smul]
    simp_rw [hq_emb]
    have haedisj : Pairwise fun q₁ q₂ : PSL(2, ℤ) ⧸ HInftyPSL ↦ AEDisjoint (volume : Measure ℍ)
        (((q₁.out : PSL(2, ℤ))⁻¹) • (ModularGroup.fdo : Set ℍ))
        (((q₂.out : PSL(2, ℤ))⁻¹) • (ModularGroup.fdo : Set ℍ)) :=
      fun q₁ q₂ hne ↦ ModularGroup.isFundamentalDomain_fdo.aedisjoint fun hinv ↦ hne <| by
        rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, inv_injective hinv]
    rw [← lintegral_iUnion₀
      (fun q ↦ ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet.smul _) haedisj]
    refine (ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo HInftyPSL).setLIntegral_eq
      isFundamentalDomain_openUnitStrip (Ψ c t) fun h z ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.2
    change Ψ c t ((h : PSL(2, ℤ)) • z) = Ψ c t z
    rw [← hn, T_psl_zpow_smul]
    let A : SL(2, ℤ) := ModularGroup.T ^ n
    have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, n], ![0, 1]] :=
      ModularGroup.coe_T_zpow n
    have hTn : A ∈ Gamma1 1 := by simp [Gamma1_mem, hA]
    have hf_per : f ((n : ℝ) +ᵥ z) = f z := by
      have hslash := SlashInvariantFormClass.slash_action_eq f (mapGL ℝ A)
        (Subgroup.mem_map_of_mem (mapGL ℝ) hTn)
      change ⇑f ∣[(k : ℤ)] A = ⇑f at hslash
      have h1 := congrFun hslash z
      have hsm : A • z = (n : ℝ) +ᵥ z := by
        rw [← UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
          TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]
      rw [ModularForm.SL_slash_apply, hsm,
        show denom (A : GL (Fin 2) ℝ) z = 1 by simp [denom, hA], one_zpow, mul_one] at h1
      exact h1
    simp [Ψ, hf_per, UpperHalfPlane.vadd_im]
  have hlhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (hGt_nn ht))
  have hG1 := Real.Gamma_pos_of_pos hσ_pos
  have hG2 := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < σ + (k : ℝ) - 1)
  have hlint_eq : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t)) =
      ENNReal.ofReal (Real.pi ^ (-σ) * Real.Gamma σ *
        (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
        (∑' c : {c : ℕ // 0 < c}, (c.1 : ℝ) ^ (-(2 * σ))) *
        (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_halfG
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (hGt_nn ht))),
      setLIntegral_congr_fun (g := fun t ↦ ∑' c : {c : ℕ // 0 < c},
        ∫⁻ z in openUnitStrip, ENNReal.ofReal (t ^ (σ - 1)) * Ψ c t z) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ by
          rw [show (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) = t ^ (σ - 1) * ((2 : ℝ)⁻¹ * G t) by ring,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hunfold_t ht, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun c ↦
            (lintegral_const_mul (ENNReal.ofReal (t ^ (σ - 1))) (hΨ_meas_z c t)).symm,
      lintegral_tsum fun c ↦ (hΨ_meas c).lintegral_prod_right'.aemeasurable]
    have hc_eval : ∀ c : {c : ℕ // 0 < c},
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in openUnitStrip, ENNReal.ofReal (t ^ (σ - 1)) * Ψ c t z) =
          ENNReal.ofReal (Real.pi ^ (-σ) * Real.Gamma σ * (c.1 : ℝ) ^ (-(2 * σ)) *
            ((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
              ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) :=
      fun c ↦ by
        rw [lintegral_lintegral_swap (hΨ_meas c).aemeasurable]
        have hz_eval : ∀ z : ℍ, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1)) * Ψ c t z) =
            ENNReal.ofReal (Real.pi ^ (-σ) * Real.Gamma σ * (c.1 : ℝ) ^ (-(2 * σ))) *
              ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) := fun z ↦ by
          let r : ℝ := Real.pi * (c.1 : ℝ) ^ 2 / z.im
          have hc_pos : 0 < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
          have hr_pos : 0 < r := by positivity
          have hmeas_rexp : Measurable (fun t : ℝ ↦
              ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(r * t)))) :=
            ENNReal.measurable_ofReal.comp (by fun_prop)
          rw [setLIntegral_congr_fun (g := fun t ↦
                ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (k : ℤ)) *
                  ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(r * t))))
              measurableSet_Ioi fun t (ht : 0 < t) ↦ by
                dsimp only [Ψ, r]
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul
                  (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _))]
                congr 1
                rw [show -Real.pi * (c.1 : ℝ) ^ 2 * t / z.im =
                  -(Real.pi * (c.1 : ℝ) ^ 2 / z.im * t) by ring]
                ring,
            lintegral_const_mul _ hmeas_rexp,
            lintegral_ofReal_rpow_mul_exp_neg hσ_pos hr_pos,
            ← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1r : r ^ (-σ) = z.im ^ σ * Real.pi ^ (-σ) * (c.1 : ℝ) ^ (-(2 * σ)) := by
            rw [Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le,
              show r⁻¹ = z.im * (Real.pi⁻¹ * ((c.1 : ℝ) ^ 2)⁻¹) by
                dsimp only [r]
                field_simp [Real.pi_ne_zero, hc_pos.ne', z.im_ne_zero],
              Real.mul_rpow z.im_pos.le (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
              Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (c.1 : ℝ) 2,
              ← Real.rpow_mul hc_pos.le, ← Real.rpow_neg hc_pos.le]
            push_cast
            ring
          rw [show Complex.normSq (f z) * z.im ^ (k : ℤ) * (r ^ (-σ) * Real.Gamma σ) =
              r ^ (-σ) * Real.Gamma σ * Complex.normSq (f z) * z.im ^ (k : ℤ) by ring, h1r,
            show z.im ^ σ * Real.pi ^ (-σ) * (c.1 : ℝ) ^ (-(2 * σ)) * Real.Gamma σ *
                Complex.normSq (f z) * z.im ^ (k : ℤ) =
              Real.pi ^ (-σ) * Real.Gamma σ * (c.1 : ℝ) ^ (-(2 * σ)) *
                (Complex.normSq (f z) * (z.im ^ (k : ℤ) * z.im ^ σ)) by ring,
            ← Real.rpow_intCast z.im (k : ℤ), Int.cast_natCast, ← Real.rpow_add z.im_pos, add_comm]
        simp_rw [hz_eval]
        have hmeas_z : Measurable (fun z : ℍ ↦
            ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ)))) :=
          ENNReal.measurable_ofReal.comp
            ((Complex.continuous_normSq.comp (ModularFormClass.continuous f)).mul
              (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
        rw [lintegral_const_mul _ hmeas_z, strip_lintegral_normSq_im_rpow g hσ,
          ← ENNReal.ofReal_mul (by positivity)]
    rw [tsum_congr hc_eval]
    have hsum_c : Summable fun c : {c : ℕ // 0 < c} ↦ (c.1 : ℝ) ^ (-(2 * σ)) := by
      have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * σ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      exact (hp.comp_injective Subtype.val_injective).congr fun c ↦ by
        simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg c.1)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((hsum_c.mul_left (Real.pi ^ (-σ) * Real.Gamma σ)).mul_right _)]
    congr 1
    simp_rw [mul_assoc (Real.pi ^ (-σ) * Real.Gamma σ)]
    rw [tsum_mul_left, tsum_mul_right]
    ring
  have hrhs_nn : 0 ≤ Real.pi ^ (-σ) * Real.Gamma σ *
      (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
      (∑' c : {c : ℕ // 0 < c}, (c.1 : ℝ) ^ (-(2 * σ))) *
      (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) :=
    mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
      (tsum_nonneg fun _ ↦ by positivity)
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint_eq
  have hLF_eq : (((∑' c : {c : ℕ // 0 < c}, (c.1 : ℝ) ^ (-(2 * σ))) : ℝ) : ℂ) =
      DirichletCharacter.LFunctionTrivChar 1 (2 * (σ : ℂ)) := by
    have h2σ : 1 < (2 * (σ : ℂ)).re := by
      simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      linarith
    rw [DirichletCharacter.LFunctionTrivChar,
      DirichletCharacter.LFunction_eq_LSeries _ h2σ, LSeries, Complex.ofReal_tsum]
    change (∑' x : ↑{c : ℕ | 0 < c}, (((x.1 : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) = _
    rw [tsum_subtype {c : ℕ | 0 < c} (fun c : ℕ ↦ (((c : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ))]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Set.indicator_of_mem (Nat.pos_of_ne_zero hn),
        show (1 : DirichletCharacter ℂ 1) n = 1 from
          MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n)),
        one_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rw [Complex.cpow_neg]
  have hNS_eq : (((∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 *
      (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) : ℝ) : ℂ) =
      LSeries (CuspBridge.normSqSeq (g.symmPowerCoeff 1)) (σ : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [CuspFormClass.qExpansion_coeff_zero f zero_lt_one
        (TauCeti.one_mem_strictPeriods_Gamma1_map 1)]
    · have hterm := norm_sq_qExpansion_term_eq g σ n
      rw [LSeries.term_of_ne_zero hn, CuspBridge.normSqSeq_apply,
        show (((‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) : ℝ) : ℂ) =
          ((‖LSeries.term (CuspBridge.normSqSeq (g.symmPowerCoeff 1)) (σ : ℂ) n‖ : ℝ) : ℂ) by
          exact congrArg Complex.ofReal hterm,
        LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, CuspBridge.normSqSeq_apply, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), ofReal_re, Complex.ofReal_mul, div_eq_mul_inv]
      rw [Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hπ_cancel : (Real.pi : ℂ) ^ (σ : ℂ) * (((Real.pi ^ (-σ) : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.ofReal_neg, add_neg_cancel,
      Complex.cpow_zero]
  have h4π_cancel : (4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
      ((((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) : ℝ) : ℂ)) = 1 := by
    have h4ne : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by
        push_cast
        rfl,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      ← Complex.cpow_add _ _ h4ne,
      show (σ : ℂ) + (k : ℂ) - 1 + ((-(σ + (k : ℝ) - 1) : ℝ) : ℂ) = 0 by
        push_cast
        ring,
      Complex.cpow_zero]
  have hG1_cancel : (Complex.Gamma (σ : ℂ))⁻¹ * (Real.Gamma σ : ℂ) = 1 := by
    rw [Complex.Gamma_ofReal, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hG1.ne')]
  have hG2_cancel : (Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ *
      (Real.Gamma (σ + (k : ℝ) - 1) : ℂ) = 1 := by
    have heq : (σ : ℂ) + (k : ℂ) - 1 = ((σ + (k : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, Complex.Gamma_ofReal, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hG2.ne')]
  have hprod_LS : DirichletCharacter.LFunctionTrivChar 1 (2 * (σ : ℂ)) *
        LSeries (CuspBridge.normSqSeq (g.symmPowerCoeff 1)) (σ : ℂ) =
      LSeries (Convolution.rankinSelfCoeff g) (σ : ℂ) :=
    (PoleSynthesis.LSeries_rankinSelfCoeff_eq_mul_normSqSeq g (by simpa using by linarith)
      (CuspBridge.LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re g
        (by simpa using hσ))).symm
  rw [entireLevelOneRankinReg_def]
  change (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ (σ : ℂ) * (4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
      (Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ *
      ((((σ : ℂ) - 1) * P.Λ₀ (σ : ℂ) + I₀) * (Complex.Gamma (σ : ℂ))⁻¹ -
        ((σ : ℂ) - 1) * I₀ * (Complex.Gamma ((σ : ℂ) + 1))⁻¹) = _
  rw [halg,
    show (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ (σ : ℂ) * (4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
        (Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ *
        (((σ : ℂ) - 1) * P.Λ (σ : ℂ) * (Complex.Gamma (σ : ℂ))⁻¹) =
      ((σ : ℂ) - 1) * ((Real.pi : ℂ) ^ (σ : ℂ) * (4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
        (Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ * (Complex.Gamma (σ : ℂ))⁻¹ *
        ((2 : ℂ)⁻¹ * P.Λ (σ : ℂ))) by ring,
    hPΛ_int, hreal_eq]
  simp only [Complex.ofReal_mul]
  rw [hLF_eq, hNS_eq, ← hprod_LS]
  have harch_one : (Real.pi : ℂ) ^ (σ : ℂ) * (4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
      (Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ * (Complex.Gamma (σ : ℂ))⁻¹ *
      (((Real.pi ^ (-σ) : ℝ) : ℂ) * (Real.Gamma σ : ℂ) *
        (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) : ℝ) : ℂ) *
        (Real.Gamma (σ + (k : ℝ) - 1) : ℂ)) = 1 := by
    calc _ = ((Real.pi : ℂ) ^ (σ : ℂ) * ((Real.pi ^ (-σ) : ℝ) : ℂ)) *
          ((4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
            (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) : ℝ) : ℂ)) *
          ((Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ *
            (Real.Gamma (σ + (k : ℝ) - 1) : ℂ)) *
          ((Complex.Gamma (σ : ℂ))⁻¹ * (Real.Gamma σ : ℂ)) := by ring
      _ = 1 := by rw [hπ_cancel, h4π_cancel, hG2_cancel, hG1_cancel, mul_one, mul_one, mul_one]
  calc _ = ((σ : ℂ) - 1) * ((Real.pi : ℂ) ^ (σ : ℂ) *
        (4 * Real.pi : ℂ) ^ ((σ : ℂ) + (k : ℂ) - 1) *
        (Complex.Gamma ((σ : ℂ) + (k : ℂ) - 1))⁻¹ * (Complex.Gamma (σ : ℂ))⁻¹ *
        (((Real.pi ^ (-σ) : ℝ) : ℂ) * (Real.Gamma σ : ℂ) *
          (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) : ℝ) : ℂ) *
          (Real.Gamma (σ + (k : ℝ) - 1) : ℂ)) *
        (DirichletCharacter.LFunctionTrivChar 1 (2 * (σ : ℂ)) *
          LSeries (CuspBridge.normSqSeq (g.symmPowerCoeff 1)) (σ : ℂ))) := by ring
    _ = _ := by rw [harch_one, one_mul]

/-- **Rankin--Selberg Pole-Cleared Continuation Across `1 < Re(s)`**: for any level-`1` newform
`g : Newform 1 (k : ℤ)` and every `s : ℂ` with `1 < s.re`,
`entireLevelOneRankinReg g.toCuspForm s = (s - 1) * LSeries (Convolution.rankinSelfCoeff g) s`. -/
theorem entireLevelOneRankinReg_eq_sub_one_mul_LSeries {k : ℕ}
    (g : Newform 1 (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    entireLevelOneRankinReg g.toCuspForm s =
      (s - 1) * LSeries (Convolution.rankinSelfCoeff g) s := by
  have hgt2 : ∀ w : ℂ, 2 < w.re →
      entireLevelOneRankinReg g.toCuspForm w =
        (w - 1) * LSeries (Convolution.rankinSelfCoeff g) w := by
    let U : Set ℂ := {z : ℂ | 2 < z.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
      simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero] at hx hy ⊢
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    have hdiff_lhs : DifferentiableOn ℂ (entireLevelOneRankinReg g.toCuspForm) U :=
      (differentiable_entireLevelOneRankinReg g.toCuspForm).differentiableOn
    have hdiff_LS : DifferentiableOn ℂ (LSeries (Convolution.rankinSelfCoeff g)) U :=
      (LSeries_differentiableOn _).mono fun z hz ↦ by
        have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
          exact one_add_one_eq_two.symm
        exact (PoleSynthesis.abscissaOfAbsConv_rankinSelfCoeff_le_two g).trans_lt
          (h2 ▸ EReal.coe_lt_coe_iff.mpr hz)
    have hdiff_rhs : DifferentiableOn ℂ
        (fun z : ℂ ↦ (z - 1) * LSeries (Convolution.rankinSelfCoeff g) z) U :=
      (differentiableOn_id.sub_const 1).mul hdiff_LS
    have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ),
        entireLevelOneRankinReg g.toCuspForm z =
          (z - 1) * LSeries (Convolution.rankinSelfCoeff g) z := by
      let u : ℕ → ℂ := fun m ↦ (((3 : ℝ) + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
      have hu_tend : Tendsto u atTop (𝓝[≠] (3 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
        · have hc := (Complex.continuous_ofReal.tendsto 3).comp
            (show Tendsto (fun m : ℕ ↦ (3 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 3) by
              simpa using
                tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          rwa [Complex.ofReal_ofNat] at hc
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
          exact_mod_cast (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity] :
            (3 : ℝ) < (3 : ℝ) + 1 / ((m : ℝ) + 1)).ne'
      refine hu_tend.frequently ((Eventually.of_forall fun m : ℕ ↦ ?_).frequently)
      exact entireLevelOneRankinReg_real_gt_two g
        (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
    intro w hw
    exact (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hdiff_rhs.analyticOnNhd hU_open) hU_conv.isPreconnected (by norm_num [U] : (3 : ℂ) ∈ U)
      hfreq hw
  exact PoleSynthesis.eq_sub_one_mul_LSeries_rankinSelfCoeff_of_one_lt_re g
    (σ₁ := 0) zero_lt_one (differentiable_entireLevelOneRankinReg g.toCuspForm).differentiableOn
    hgt2 hs

/-- Every level-`1` newform `g : Newform 1 k` has nonzero underlying cusp form
`g.toCuspForm ≠ 0`. -/
theorem toCuspForm_ne_zero {k : ℤ} (g : Newform 1 k) : g.toCuspForm ≠ 0 :=
  g.ne_zero

/-- **Exact Abscissa of Absolute Convergence `σ_a(R_g) = 1`**: for any level-`1` newform
`g : Newform 1 (k : ℤ)` of positive weight `1 ≤ k`,
`LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) = 1`. -/
theorem abscissaOfAbsConv_rankinSelfCoeff_eq_one {k : ℕ} (hk : 1 ≤ k)
    (g : Newform 1 (k : ℤ)) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) = 1 := by
  have hle : LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) ≤ 1 :=
    PoleSynthesis.abscissaOfAbsConv_rankinSelfCoeff_le_one_of_continuation g
      (σ₁ := 0) zero_lt_one (differentiable_entireLevelOneRankinReg g.toCuspForm).differentiableOn
      fun w hw ↦ entireLevelOneRankinReg_eq_sub_one_mul_LSeries g (by linarith)
  refine le_antisymm hle ?_
  by_contra! hlt
  have hmem : (1 : ℂ) ∈ {z : ℂ |
      LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) < (z.re : EReal)} := by
    simpa using hlt
  have hopen : IsOpen {z : ℂ |
      LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) < (z.re : EReal)} := by
    rcases eq_or_ne (LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g)) ⊥ with hbot | hnbot
    · rw [hbot]
      have heq : {z : ℂ | (⊥ : EReal) < (z.re : EReal)} = Set.univ :=
        Set.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ EReal.bot_lt_coe z.re⟩
      rw [heq]
      exact isOpen_univ
    · lift LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) to ℝ using
        ⟨PoleSynthesis.abscissaOfAbsConv_rankinSelfCoeff_ne_top g, hnbot⟩ with σ₀
      have heq : {z : ℂ | (σ₀ : EReal) < (z.re : EReal)} = {z : ℂ | σ₀ < z.re} :=
        Set.ext fun z ↦ EReal.coe_lt_coe_iff
      rw [heq]
      exact isOpen_lt continuous_const Complex.continuous_re
  have hcont_LS : ContinuousAt (LSeries (Convolution.rankinSelfCoeff g)) 1 :=
    ((LSeries_differentiableOn _).differentiableAt (hopen.mem_nhds hmem)).continuousAt
  let u : ℕ → ℂ := fun m ↦ (((1 : ℝ) + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hu_tend : Tendsto u atTop (𝓝 (1 : ℂ)) := by
    have hc := (Complex.continuous_ofReal.tendsto 1).comp
      (show Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rwa [Complex.ofReal_one] at hc
  have hlhs_tend : Tendsto (fun m ↦ entireLevelOneRankinReg g.toCuspForm (u m)) atTop
      (𝓝 (entireLevelOneRankinReg g.toCuspForm 1)) :=
    (differentiable_entireLevelOneRankinReg g.toCuspForm).continuous.continuousAt.tendsto.comp
      hu_tend
  have hrhs_tend : Tendsto
      (fun m ↦ (u m - 1) * LSeries (Convolution.rankinSelfCoeff g) (u m)) atTop (𝓝 0) := by
    have h1 := (hu_tend.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul
      (hcont_LS.tendsto.comp hu_tend)
    simpa using h1
  have heq_seq : (fun m ↦ entireLevelOneRankinReg g.toCuspForm (u m)) =
      fun m ↦ (u m - 1) * LSeries (Convolution.rankinSelfCoeff g) (u m) := by
    ext m
    refine entireLevelOneRankinReg_eq_sub_one_mul_LSeries g ?_
    simp only [u, ofReal_re]
    linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  rw [heq_seq] at hlhs_tend
  exact (re_entireLevelOneRankinReg_one_pos hk (toCuspForm_ne_zero g)).2
    (tendsto_nhds_unique hlhs_tend hrhs_tend)

/-- **Real-Axis `O((σ - 1)⁻¹)` Bound as `σ → 1⁺`**: for any level-`1` newform
`g : Newform 1 (k : ℤ)`, `LSeries (Convolution.rankinSelfCoeff g) σ = O((σ - 1)⁻¹)` on `𝓝[>] 1`. -/
theorem isBigO_LSeries_rankinSelfCoeff_nhdsWithin_one {k : ℕ}
    (g : Newform 1 (k : ℤ)) :
    (fun σ : ℝ ↦ LSeries (Convolution.rankinSelfCoeff g) (σ : ℂ)) =O[𝓝[>] 1]
      fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ))⁻¹ := by
  have hcont : ContinuousAt (entireLevelOneRankinReg g.toCuspForm) 1 :=
    (differentiable_entireLevelOneRankinReg g.toCuspForm).continuous.continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine IsBigO.of_bound (‖entireLevelOneRankinReg g.toCuspForm 1‖ + 1) ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + r)] with σ ⟨hσ1, hσr⟩
  have hdist : dist (σ : ℂ) 1 < r := by
    rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hlt := hr_ball hdist
  rw [Complex.dist_eq] at hlt
  have hnorm_reg : ‖entireLevelOneRankinReg g.toCuspForm (σ : ℂ)‖ ≤
      ‖entireLevelOneRankinReg g.toCuspForm 1‖ + 1 := by
    have htri := norm_sub_norm_le (entireLevelOneRankinReg g.toCuspForm (σ : ℂ))
      (entireLevelOneRankinReg g.toCuspForm 1)
    linarith
  have heq := entireLevelOneRankinReg_eq_sub_one_mul_LSeries g (s := (σ : ℂ)) (by simpa using hσ1)
  have hne : (((σ - 1 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsub : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsub] at heq
  have hLS : LSeries (Convolution.rankinSelfCoeff g) (σ : ℂ) =
      entireLevelOneRankinReg g.toCuspForm (σ : ℂ) * (((σ - 1 : ℝ) : ℂ))⁻¹ := by
    rw [heq, mul_comm (((σ - 1 : ℝ) : ℂ)), mul_inv_cancel_right₀ hne]
  rw [hLS, norm_mul]
  exact mul_le_mul_of_nonneg_right hnorm_reg (norm_nonneg _)

end EntireContinuationAndResidue

end ModularSymbols.RankinEdge.Unfolding
