module

public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.PoincareSeriesGamma0
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
import TauCeti.NumberTheory.ModularForms.Petersson.Normal
import TauCeti.NumberTheory.ModularForms.Petersson.Orthogonal
import TauCeti.NumberTheory.ModularForms.Petersson.Unitary

/-!
# Petersson Unfolding of $\Gamma_0(N)$ Poincaré Series

Proves the Rankin--Selberg / Petersson unfolding formula for the holomorphic level-$N$,
weight-$k$ Nebentypus Poincaré series $P_{k,\chi,m}^{(N)} \in S_k(\Gamma_0(N), \chi)$
(`PaperLib.ModularForm.poincareSeriesGamma0Char`) under standard Lean axioms, together with its
orthonormal basis spectral expansion.

## Main results

- `PaperLib.ModularForm.peterssonInnerCosets_eq_peterssonInner_Gamma0_of_mem_cuspFormCharSpace`:
  passing the level-$\Gamma_1(N)$ Petersson inner product of two forms in $S_k(\Gamma_0(N), \chi)$
  to an integral over any fundamental domain of $\Gamma_0(N)$ in $\mathbb{H}$, scaling by the
  center-adjoined index ratio $[\overline{\Gamma_0(N)} : \overline{\Gamma_1(N)}]$.
- `PaperLib.ModularForm.isFundamentalDomain_verticalStrip_Ioc`: the vertical strip
  $\{z \in \mathbb{H} : 0 < \mathrm{Re}(z) \le 1\}$ is a fundamental domain for the parabolic
  stabilizer subgroup $\Gamma_\infty = \langle T \rangle$ acting on $\mathbb{H}$.
- `PaperLib.ModularForm.peterssonInnerCosets_poincareSeriesGamma0Char`: unfolding identity for
  $\langle P_{k,\chi,m}^{(N)}, f \rangle_{\Gamma_1(N)}$ against any $f \in S_k(\Gamma_0(N), \chi)$.
- `PaperLib.ModularForm.poincareSeriesGamma0Char_eq_sum_basis`: orthonormal basis expansion of
  $P_{k,\chi,m}^{(N)}$ in $S_k(\Gamma_0(N), \chi)$.
- `PaperLib.ModularForm.qExpansion_coeff_poincareSeriesGamma0Char_eq_spectral`: spectral expansion
  of the normalized $n$-th Fourier coefficient of $P_{k,\chi,m}^{(N)}$ in terms of any Petersson
  orthonormal basis.

## References

- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**, 2004.
- T. Miyake, *Modular Forms*, Springer Monographs in Mathematics, 1989.
-/

public section

open Complex ComplexConjugate CongruenceSubgroup Filter Function MeasureTheory Set Subgroup
open Matrix hiding one_zpow zpow_neg
open Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm NNReal Pointwise Real Topology

namespace PaperLib.ModularForm

open PaperLib.ModularForm

/-! ### 1. Passing from $\Gamma_1(N)$ to a $\Gamma_0(N)$ Fundamental Domain -/

private lemma conj_mul_self_unitHom {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ)
    (u : (ZMod N)ˣ) :
    conj ((χ u : ℂˣ) : ℂ) * ((χ u : ℂˣ) : ℂ) = 1 := by
  have hnorm : ‖((χ u : ℂˣ) : ℂ)‖ = 1 :=
    (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite u)).norm_eq_one
  rw [RCLike.conj_mul, hnorm]
  norm_num

private lemma petersson_smul_of_mem_charSpace {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.cuspFormCharSpace k χ) (hg : g ∈ TauCeti.cuspFormCharSpace k χ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    UpperHalfPlane.petersson k ⇑f ⇑g (γ • τ) = UpperHalfPlane.petersson k ⇑f ⇑g τ := by
  let α : ↥(Gamma0 N) := ⟨γ, hγ⟩
  have hf_slash : ⇑f ∣[k] γ = ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) • ⇑f := by
    rw [ModularForm.SL_slash]
    exact (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hf α
  have hg_slash : ⇑g ∣[k] γ = ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) • ⇑g := by
    rw [ModularForm.SL_slash]
    exact (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ g).mp hg α
  rw [← UpperHalfPlane.petersson_slash_SL k ⇑f ⇑g γ τ, hf_slash, hg_slash]
  simp only [UpperHalfPlane.petersson, Pi.smul_apply, smul_eq_mul, map_mul]
  have hunit : conj ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) *
      ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) = 1 :=
    conj_mul_self_unitHom χ _
  calc conj ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) * conj (f τ) *
        (((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) * g τ) * (τ.im : ℂ) ^ k
      = (conj ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) *
          ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ)) *
          (conj (f τ) * g τ * (τ.im : ℂ) ^ k) := by ring
    _ = conj (f τ) * g τ * (τ.im : ℂ) ^ k := by rw [hunit, one_mul]

private lemma petersson_psl_smul_of_mem_charSpace {N : ℕ} {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.cuspFormCharSpace k χ) (hg : g ∈ TauCeti.cuspFormCharSpace k χ)
    (q : (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (τ : ℍ) :
    UpperHalfPlane.petersson k ⇑f ⇑g ((q : PSL(2, ℤ)) • τ) =
      UpperHalfPlane.petersson k ⇑f ⇑g τ := by
  obtain ⟨γ, hγ, hq⟩ := q.2
  rw [← hq, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul]
  exact petersson_smul_of_mem_charSpace hf hg hγ τ

private lemma peterssonInner_slash_slash_of_mem_Gamma0_withCenter {N : ℕ} {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.cuspFormCharSpace k χ) (hg : g ∈ TauCeti.cuspFormCharSpace k χ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ (Gamma0 N).withCenter) (β : SL(2, ℤ)) :
    UpperHalfPlane.peterssonInner k ModularGroup.fd ((⇑f ∣[k] γ) ∣[k] β) ((⇑g ∣[k] γ) ∣[k] β) =
      UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] β) (⇑g ∣[k] β) := by
  have hγ0 : γ ∈ Gamma0 N := CongruenceSubgroup.withCenter_le_Gamma0 (le_refl (Gamma0 N)) hγ
  let α : ↥(Gamma0 N) := ⟨γ, hγ0⟩
  have hf_slash : ⇑f ∣[k] γ = ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) • ⇑f := by
    rw [ModularForm.SL_slash]
    exact (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hf α
  have hg_slash : ⇑g ∣[k] γ = ((χ ((Gamma0Map N).toHomUnits α) : ℂˣ) : ℂ) • ⇑g := by
    rw [ModularForm.SL_slash]
    exact (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ g).mp hg α
  rw [hf_slash, hg_slash, ModularForm.SL_smul_slash, ModularForm.SL_smul_slash,
    UpperHalfPlane.peterssonInner_smul_left, UpperHalfPlane.peterssonInner_smul_right,
    ← mul_assoc, conj_mul_self_unitHom, one_mul]

/-- Passing the `Γ₁(N)` Petersson inner product of two forms in `S_k(Γ₀(N), χ)` to an integral
over any fundamental domain `D` of `Γ₀(N)` in `ℍ`. -/
theorem peterssonInnerCosets_eq_peterssonInner_Gamma0_of_mem_cuspFormCharSpace
    {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.cuspFormCharSpace k χ) (hg : g ∈ TauCeti.cuspFormCharSpace k χ)
    {D : Set ℍ}
    (hD : MeasureTheory.IsFundamentalDomain
      ((Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) D volume) :
    CuspForm.peterssonInnerCosets f g =
      (((Gamma1 N).withCenter.index : ℂ) / ((Gamma0 N).withCenter.index : ℂ)) *
        UpperHalfPlane.peterssonInner k D ⇑f ⇑g := by
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma0 N)
  have hwc : (Gamma1 N).withCenter ≤ (Gamma0 N).withCenter :=
    Subgroup.withCenter_le_iff.mpr
      ⟨(Gamma1_in_Gamma0 N).trans (Gamma0 N).le_withCenter, (Gamma0 N).center_le_withCenter⟩
  let _instF : Fintype ((Gamma0 N).withCenter ⧸
      (Gamma1 N).withCenter.subgroupOf (Gamma0 N).withCenter) :=
    Fintype.ofFinite _
  have hkey : ∀ (p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter)
      (i : (Gamma0 N).withCenter ⧸ (Gamma1 N).withCenter.subgroupOf (Gamma0 N).withCenter),
      UpperHalfPlane.peterssonInner k ModularGroup.fd
        (⇑f ∣[k] (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹)
        (⇑g ∣[k] (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹) =
      UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] (p.out)⁻¹) (⇑g ∣[k] (p.out)⁻¹) := by
    intro p i
    induction i using QuotientGroup.induction_on with
    | H γ =>
      have hsymm : (Subgroup.quotientEquivProdOfLE hwc).symm (p, QuotientGroup.mk γ) =
          (QuotientGroup.mk (p.out * (γ : SL(2, ℤ))) : SL(2, ℤ) ⧸ (Gamma1 N).withCenter) := rfl
      rw [hsymm, CuspForm.peterssonInner_slash_inv_out f g (p.out * (γ : SL(2, ℤ))),
        _root_.mul_inv_rev, SlashAction.slash_mul, SlashAction.slash_mul,
        peterssonInner_slash_slash_of_mem_Gamma0_withCenter hf hg
          ((Gamma0 N).withCenter.inv_mem γ.2)]
  have hcoset : CuspForm.peterssonInnerCosets f g =
      (((Gamma1 N).withCenter.relIndex (Gamma0 N).withCenter : ℂ)) *
        ∑ p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
          UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] (p.out)⁻¹)
            (⇑g ∣[k] (p.out)⁻¹) := by
    rw [CuspForm.peterssonInnerCosets_def, ← (Subgroup.quotientEquivProdOfLE hwc).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [hkey, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hsum_union :
      (∑ p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] (p.out)⁻¹) (⇑g ∣[k] (p.out)⁻¹)) =
      UpperHalfPlane.peterssonInner k
        (⋃ p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((p.out)⁻¹ • ModularGroup.fdo)) ⇑f ⇑g := by
    rw [UpperHalfPlane.peterssonInner_def,
      MeasureTheory.integral_iUnion_fintype
        (fun p ↦ (ModularGroup.isOpen_smul_fdo _).measurableSet)
        (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter (Gamma0 N))
        (fun p ↦ (UpperHalfPlane.integrableOn_petersson_sl_smul_fd_left
          k ((Gamma1 N).map (mapGL ℝ)) f g _).mono_set
          (Set.smul_set_mono ModularGroup.fdo_subset_fd))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hae : ((((p.out)⁻¹ : SL(2, ℤ)) • ModularGroup.fd : Set ℍ)) =ᵐ[volume]
        (((p.out)⁻¹ : SL(2, ℤ)) • ModularGroup.fdo) := by
      rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
      exact (MeasureTheory.smul_set_ae_eq _).mpr ModularGroup.fd_ae_eq_fdo
    rw [UpperHalfPlane.peterssonInner_slash_slash_SL, UpperHalfPlane.peterssonInner_congr_set hae,
      UpperHalfPlane.peterssonInner_def]
  have hD_eq : UpperHalfPlane.peterssonInner k
        (⋃ p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((p.out)⁻¹ • ModularGroup.fdo)) ⇑f ⇑g =
      UpperHalfPlane.peterssonInner k D ⇑f ⇑g := by
    rw [UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def]
    exact (ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter
      (Gamma0 N)).setIntegral_eq hD (petersson_psl_smul_of_mem_charSpace hf hg)
  have hmul : (Gamma1 N).withCenter.relIndex (Gamma0 N).withCenter *
      (Gamma0 N).withCenter.index = (Gamma1 N).withCenter.index :=
    Subgroup.relIndex_mul_index hwc
  have hpos0 : ((Gamma0 N).withCenter.index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Subgroup.index_pos (H := (Gamma0 N).withCenter)).ne'
  rw [hcoset, hsum_union, hD_eq, ← hmul]
  push_cast
  field_simp [hpos0]

/-! ### 2. Parabolic Fundamental Domain and Bottom-Row Coset Bijection -/

private def gammaInfty : Subgroup SL(2, ℤ) :=
  Subgroup.zpowers ModularGroup.T

private def pslGammaInfty : Subgroup PSL(2, ℤ) :=
  gammaInfty.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

private def pslGamma0 (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

private lemma gammaInfty_le_gamma0 (N : ℕ) : gammaInfty ≤ Gamma0 N :=
  Subgroup.zpowers_le.mpr (by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.coe_T])

private lemma pslGammaInfty_le_pslGamma0 (N : ℕ) : pslGammaInfty ≤ pslGamma0 N :=
  Subgroup.map_mono (gammaInfty_le_gamma0 N)

private lemma mem_pslGammaInfty_iff {g : PSL(2, ℤ)} :
    g ∈ pslGammaInfty ↔ ∃ n : ℤ, g = (ModularGroup.T ^ n : PSL(2, ℤ)) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨ModularGroup.T ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, rfl⟩

/-- The vertical strip `{z : ℍ | z.re ∈ Set.Ioc 0 1}` is a fundamental domain for the
image of `Γ_∞ = ⟨T⟩` in `PSL(2, ℤ)` acting on `ℍ`. -/
theorem isFundamentalDomain_verticalStrip_Ioc :
    MeasureTheory.IsFundamentalDomain
      ((Subgroup.zpowers ModularGroup.T).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} volume := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable
  refine ⟨hS_meas.nullMeasurableSet, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    let n : ℤ := 1 - ⌈z.re⌉
    refine ⟨⟨QuotientGroup.mk' _ (ModularGroup.T ^ n),
      ⟨ModularGroup.T ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, rfl⟩⟩, ?_⟩
    change ((QuotientGroup.mk (ModularGroup.T ^ n) : PSL(2, ℤ)) • z) ∈ S
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.modular_T_zpow_smul]
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ioc, ← UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re]
    have hre : (z : ℂ).re = z.re := UpperHalfPlane.coe_re z
    have h1 : z.re ≤ (⌈z.re⌉ : ℝ) := Int.le_ceil z.re
    have h2 : (⌈z.re⌉ : ℝ) < z.re + 1 := Int.ceil_lt_add_one z.re
    constructor <;> · dsimp only [n]; push_cast; linarith [h1, h2, hre]
  · intro g₁ g₂ hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro w ⟨z₁, hz₁, hw₁⟩ ⟨z₂, hz₂, hw₂⟩
    obtain ⟨γ₁, hγ₁, hq₁⟩ := g₁.2
    obtain ⟨γ₂, hγ₂, hq₂⟩ := g₂.2
    obtain ⟨n₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ₁
    obtain ⟨n₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ₂
    have hn_ne : n₁ ≠ n₂ := by
      rintro rfl
      exact hne (Subtype.ext (hq₁.symm.trans hq₂))
    have hre1 : w.re = (n₁ : ℝ) + z₁.re := by
      have hw : w = (g₁ : PSL(2, ℤ)) • z₁ := hw₁.symm
      rw [hw, ← hq₁, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
      simp
    have hre2 : w.re = (n₂ : ℝ) + z₂.re := by
      have hw : w = (g₂ : PSL(2, ℤ)) • z₂ := hw₂.symm
      rw [hw, ← hq₂, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
      simp
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hz₁ hz₂
    have hdiff : ((n₁ - n₂ : ℤ) : ℝ) = z₂.re - z₁.re := by push_cast; linarith
    have hlt1 : ((n₁ - n₂ : ℤ) : ℝ) < 1 := by linarith [hz₁.1, hz₂.2]
    have hgt1 : (-1 : ℝ) < ((n₁ - n₂ : ℤ) : ℝ) := by linarith [hz₁.2, hz₂.1]
    have hlt1Z : n₁ - n₂ < 1 := by exact_mod_cast hlt1
    have hgt1Z : -1 < n₁ - n₂ := by exact_mod_cast hgt1
    omega

private def gamma0BottomRowPos (N : ℕ) : Type :=
  {v : gamma0BottomRow N // 0 < v.1 0 ∨ (v.1 0 = 0 ∧ v.1 1 = 1)}

private lemma mem_gamma0BottomRowPos_or_neg {N : ℕ} (v : gamma0BottomRow N) :
    (0 < v.1 0 ∨ (v.1 0 = 0 ∧ v.1 1 = 1)) ∨
      (0 < (-v.1) 0 ∨ ((-v.1) 0 = 0 ∧ (-v.1) 1 = 1)) := by
  rcases lt_trichotomy (v.1 0) 0 with hlt | heq | hgt
  · exact Or.inr (Or.inl (by simp; omega))
  · have hcop := v.2.2
    rw [heq, isCoprime_zero_left] at hcop
    rcases Int.isUnit_iff.mp hcop with h1 | hm1
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inr ⟨by simp [heq], by simp [hm1]⟩)
  · exact Or.inl (Or.inl hgt)

private lemma not_both_gamma0BottomRowPos {N : ℕ} {v₁ v₂ : gamma0BottomRowPos N}
    (h : v₁.1.1 = -v₂.1.1) : False := by
  have h10 : v₁.1.1 0 = -(v₂.1.1 0) := congrFun h 0
  have h11 : v₁.1.1 1 = -(v₂.1.1 1) := congrFun h 1
  rcases v₁.2 with h1 | ⟨h1a, h1b⟩ <;> rcases v₂.2 with h2 | ⟨h2a, h2b⟩ <;> omega

private lemma poincareRawGamma0_eq_tsum_pos {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) (m : ℕ) (z : ℍ) :
    poincareRawGamma0 k χ m z =
      ∑' v : gamma0BottomRowPos N, poincareSummandGamma0 k χ m v.1 z := by
  let P : Set (gamma0BottomRow N) := {v | 0 < v.1 0 ∨ (v.1 0 = 0 ∧ v.1 1 = 1)}
  have hsum := summable_poincareSummandGamma0 hk χ m z
  have hsp := (hsum.tsum_subtype_add_tsum_subtype_compl P).symm
  let ePos : gamma0BottomRowPos N ≃ {v : gamma0BottomRow N // v ∈ P} :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun v ↦ ⟨v.1, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eNeg : gamma0BottomRowPos N ≃ {v : gamma0BottomRow N // v ∈ Pᶜ} :=
    { toFun := fun v ↦ ⟨⟨-v.1.1, neg_mem_gamma0BottomRow v.1.2⟩, by
        intro hmem
        exact not_both_gamma0BottomRowPos (v₁ := ⟨⟨-v.1.1, neg_mem_gamma0BottomRow v.1.2⟩, hmem⟩)
          (v₂ := v) rfl⟩
      invFun := fun v ↦ ⟨⟨-v.1.1, neg_mem_gamma0BottomRow v.1.2⟩, by
        rcases mem_gamma0BottomRowPos_or_neg v.1 with h | h
        · exact absurd h v.2
        · exact h⟩
      left_inv := fun v ↦ Subtype.ext (Subtype.ext (by ext i; simp))
      right_inv := fun v ↦ Subtype.ext (Subtype.ext (by ext i; simp)) }
  rw [poincareRawGamma0_def, hsp, ← ePos.tsum_eq, ← eNeg.tsum_eq]
  have hneg_eq : (∑' v : gamma0BottomRowPos N,
        poincareSummandGamma0 k χ m (eNeg v).1 z) =
      ∑' v : gamma0BottomRowPos N, poincareSummandGamma0 k χ m v.1 z :=
    tsum_congr fun v ↦ poincareSummandGamma0_neg k χ hpar m v.1 z
  rw [hneg_eq]
  change (2 : ℂ)⁻¹ * ((∑' v : gamma0BottomRowPos N, poincareSummandGamma0 k χ m v.1 z) +
    (∑' v : gamma0BottomRowPos N, poincareSummandGamma0 k χ m v.1 z)) = _
  ring

private lemma pslMk_mul_inv_mem_pslGammaInfty_iff (γ₁ γ₂ : SL(2, ℤ)) :
    (γ₁ : PSL(2, ℤ)) * (γ₂ : PSL(2, ℤ))⁻¹ ∈ pslGammaInfty ↔
      ((γ₁ 1 0 = γ₂ 1 0 ∧ γ₁ 1 1 = γ₂ 1 1) ∨
        (γ₁ 1 0 = -γ₂ 1 0 ∧ γ₁ 1 1 = -γ₂ 1 1)) := by
  have hrow_eq : ∀ α β : SL(2, ℤ),
      (α 1 0 = β 1 0 ∧ α 1 1 = β 1 1) →
        ∃ n : ℤ, α * β⁻¹ = ModularGroup.T ^ n := fun α β ⟨h10, h11⟩ ↦ by
    have hβ := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one β
    have hd10 : (α * β⁻¹) 1 0 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h10, h11]; ring
    have hd11 : (α * β⁻¹) 1 1 = 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h10, h11]
      linear_combination hβ
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one (α * β⁻¹)
    rw [hd10, hd11, mul_one, mul_zero, sub_zero] at hdet
    refine ⟨(α * β⁻¹) 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hdet, hd10, hd11]
  rw [mem_pslGammaInfty_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hmk : (QuotientGroup.mk (γ₁ * γ₂⁻¹) : SL(2, ℤ) ⧸ Subgroup.center SL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact hn
    have hmem : (γ₁ * γ₂⁻¹)⁻¹ * ModularGroup.T ^ n ∈ Subgroup.center SL(2, ℤ) :=
      QuotientGroup.eq.mp hmk
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | hm1
    · have hprod : γ₁ = ModularGroup.T ^ n * γ₂ := by
        have hinv : γ₁ * γ₂⁻¹ = ModularGroup.T ^ n := inv_inj.mp (mul_eq_one_iff_eq_inv.mp h1)
        exact eq_mul_of_mul_inv_eq hinv
      left
      rw [hprod]
      simp
    · have hprod : γ₁ = -(ModularGroup.T ^ n * γ₂) := by
        have h1' : (γ₁ * γ₂⁻¹)⁻¹ * (-ModularGroup.T ^ n) = 1 := by
          rw [mul_neg, hm1, neg_neg]
        have hinv : γ₁ * γ₂⁻¹ = -ModularGroup.T ^ n := inv_inj.mp (mul_eq_one_iff_eq_inv.mp h1')
        have hmul := congrArg (· * γ₂) hinv
        simpa [mul_assoc, neg_mul] using hmul
      right
      rw [hprod]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
      norm_num
  · rintro (⟨h10, h11⟩ | ⟨h10, h11⟩)
    · obtain ⟨n, hn⟩ := hrow_eq γ₁ γ₂ ⟨h10, h11⟩
      exact ⟨n, by
        rw [show (γ₁ : PSL(2, ℤ)) * (γ₂ : PSL(2, ℤ))⁻¹ =
          (QuotientGroup.mk (γ₁ * γ₂⁻¹) : PSL(2, ℤ)) from rfl, hn]; rfl⟩
    · obtain ⟨n, hn⟩ := hrow_eq (-γ₁) γ₂ ⟨by simp [h10], by simp [h11]⟩
      refine ⟨n, ?_⟩
      have hneg : γ₁ * γ₂⁻¹ = -(ModularGroup.T ^ n) := by
        have := congrArg Neg.neg hn
        simpa [neg_mul] using this
      rw [show (γ₁ : PSL(2, ℤ)) * (γ₂ : PSL(2, ℤ))⁻¹ =
        (QuotientGroup.mk (γ₁ * γ₂⁻¹) : PSL(2, ℤ)) from rfl, hneg]
      exact QuotientGroup.eq.mpr (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
        (Or.inr (by simp)))

private noncomputable def gamma0BottomRowPosToCoset (N : ℕ) :
    gamma0BottomRowPos N → pslGamma0 N ⧸ pslGammaInfty.subgroupOf (pslGamma0 N) :=
  fun v ↦ QuotientGroup.mk ⟨((liftGamma0 v.1 : SL(2, ℤ)) : PSL(2, ℤ))⁻¹,
    (pslGamma0 N).inv_mem ⟨liftGamma0 v.1, (liftGamma0 v.1).2, rfl⟩⟩

private lemma gamma0BottomRowPosToCoset_bijective (N : ℕ) :
    Function.Bijective (gamma0BottomRowPosToCoset N) := by
  constructor
  · intro v₁ v₂ h
    rw [gamma0BottomRowPosToCoset, gamma0BottomRowPosToCoset, QuotientGroup.eq] at h
    have hmem : ((liftGamma0 v₁.1 : SL(2, ℤ)) : PSL(2, ℤ)) *
        ((liftGamma0 v₂.1 : SL(2, ℤ)) : PSL(2, ℤ))⁻¹ ∈ pslGammaInfty := by
      simpa [Subgroup.mem_subgroupOf] using h
    rw [pslMk_mul_inv_mem_pslGammaInfty_iff] at hmem
    simp only [liftGamma0_bottom_zero, liftGamma0_bottom_one] at hmem
    rcases hmem with ⟨h10, h11⟩ | ⟨h10, h11⟩
    · exact Subtype.ext (Subtype.ext (funext fun i ↦ by fin_cases i <;> assumption))
    · exact absurd (funext fun i ↦ by fin_cases i <;> [exact h10; exact h11])
        not_both_gamma0BottomRowPos
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, hγ, hg⟩ := g.2
      let δ : SL(2, ℤ) := γ⁻¹
      have hδ : δ ∈ Gamma0 N := (Gamma0 N).inv_mem hγ
      have hv_mem : ![δ 1 0, δ 1 1] ∈ gamma0BottomRow N := by
        refine ⟨(CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hδ), ?_⟩
        have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
        exact ⟨-(δ 0 1), δ 0 0, by simp; linear_combination hdet⟩
      let v0 : gamma0BottomRow N := ⟨![δ 1 0, δ 1 1], hv_mem⟩
      have hγ_inv : (QuotientGroup.mk γ : PSL(2, ℤ)) = ((δ : SL(2, ℤ)) : PSL(2, ℤ))⁻¹ :=
        congrArg (QuotientGroup.mk ·) (inv_inv γ).symm
      rcases mem_gamma0BottomRowPos_or_neg v0 with hv | hv
      · refine ⟨⟨v0, hv⟩, QuotientGroup.eq.mpr ?_⟩
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, ← hg,
          QuotientGroup.mk'_apply, hγ_inv, pslMk_mul_inv_mem_pslGammaInfty_iff]
        left
        simp [v0]
      · let vneg : gamma0BottomRow N := ⟨-v0.1, neg_mem_gamma0BottomRow v0.2⟩
        refine ⟨⟨vneg, hv⟩, QuotientGroup.eq.mpr ?_⟩
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, ← hg,
          QuotientGroup.mk'_apply, hγ_inv, pslMk_mul_inv_mem_pslGammaInfty_iff]
        right
        simp [vneg, v0]

/-! ### 3. Unfolding the Petersson Inner Product of `poincareSeriesGamma0Char` -/

private noncomputable def poincareExp (m : ℕ) (w : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (m : ℂ) * (w : ℂ))

private lemma petersson_poincareSummandGamma0_eq {N k : ℕ} (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (v : gamma0BottomRow N) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) (z : ℍ) :
    UpperHalfPlane.petersson (k : ℤ) (poincareSummandGamma0 k χ m v) ⇑f z =
      UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f ((liftGamma0 v : SL(2, ℤ)) • z) := by
  let γ : SL(2, ℤ) := liftGamma0 v
  let u : (ZMod N)ˣ := gamma0BottomRowUnit v
  have hu : u = (Gamma0Map N).toHomUnits (liftGamma0 v) :=
    gamma0BottomRowUnit_eq_toHomUnits_liftGamma0 v
  have hP : poincareSummandGamma0 k χ m v =
      ((χ⁻¹ u : ℂˣ) : ℂ) • (poincareExp m ∣[(k : ℤ)] γ) := by
    ext τ
    rw [poincareSummandGamma0_def, Pi.smul_apply, smul_eq_mul, ModularForm.SL_slash_apply,
      ModularGroup.denom_apply]
    simp only [γ, u, liftGamma0_bottom_zero, liftGamma0_bottom_one, poincareExp, Subgroup.smul_def]
    ring
  have hf_slash : ⇑f ∣[(k : ℤ)] γ = ((χ u : ℂˣ) : ℂ) • ⇑f := by
    rw [ModularForm.SL_slash, hu]
    exact (TauCeti.mem_cuspFormCharSpace_iff_nebentypus (k : ℤ) χ f).mp hf (liftGamma0 v)
  have hf_eq : (⇑f : ℍ → ℂ) = ((χ⁻¹ u : ℂˣ) : ℂ) • (⇑f ∣[(k : ℤ)] γ) := by
    rw [hf_slash, smul_smul]
    have h1 : ((χ⁻¹ u : ℂˣ) : ℂ) * ((χ u : ℂˣ) : ℂ) = 1 := by
      norm_cast; rw [MonoidHom.inv_apply, inv_mul_cancel, Units.val_one]
    rw [h1, one_smul]
  rw [hP]
  conv_lhs =>
    arg 3
    rw [hf_eq]
  simp only [UpperHalfPlane.petersson, Pi.smul_apply, smul_eq_mul, map_mul]
  have hunit : conj ((χ⁻¹ u : ℂˣ) : ℂ) * ((χ⁻¹ u : ℂˣ) : ℂ) = 1 :=
    conj_mul_self_unitHom χ⁻¹ u
  calc conj ((χ⁻¹ u : ℂˣ) : ℂ) * conj ((poincareExp m ∣[(k : ℤ)] γ) z) *
        (((χ⁻¹ u : ℂˣ) : ℂ) * (⇑f ∣[(k : ℤ)] γ) z) * (z.im : ℂ) ^ (k : ℤ)
      = (conj ((χ⁻¹ u : ℂˣ) : ℂ) * ((χ⁻¹ u : ℂˣ) : ℂ)) *
          UpperHalfPlane.petersson (k : ℤ) (poincareExp m ∣[(k : ℤ)] γ) (⇑f ∣[(k : ℤ)] γ) z := by
        simp only [UpperHalfPlane.petersson]; ring
    _ = UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f (γ • z) := by
        rw [hunit, one_mul, UpperHalfPlane.petersson_slash_SL]

private lemma petersson_poincareExp_pslGammaInfty_smul {N k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) (h : pslGammaInfty) (w : ℍ) :
    UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f ((h : PSL(2, ℤ)) • w) =
      UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f w := by
  obtain ⟨n, hn⟩ := mem_pslGammaInfty_iff.mp h.2
  have hqn : (ModularGroup.T : PSL(2, ℤ)) ^ n = ((ModularGroup.T ^ n : SL(2, ℤ)) : PSL(2, ℤ)) :=
    (map_zpow (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ModularGroup.T n).symm
  rw [hn, hqn, UpperHalfPlane.pslMk_smul,
    ← UpperHalfPlane.petersson_slash_SL (k : ℤ) (poincareExp m) ⇑f (ModularGroup.T ^ n) w]
  have hG : poincareExp m ∣[(k : ℤ)] (ModularGroup.T ^ n) = poincareExp m := by
    ext τ
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul]
    have hden : UpperHalfPlane.denom (ModularGroup.T ^ n : SL(2, ℤ)) τ = 1 := by
      rw [ModularGroup.denom_apply]; simp [ModularGroup.coe_T_zpow]
    rw [hden, one_zpow, mul_one]
    dsimp only [poincareExp]
    rw [UpperHalfPlane.coe_vadd]
    simp only [mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * Real.pi * I * (m : ℂ) * (n : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) * (n : ℂ) = ((m * n : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (m * n)
    rw [Complex.ofReal_intCast, h1, one_mul]
  have hfT : ⇑f ∣[(k : ℤ)] (ModularGroup.T ^ n) = ⇑f :=
    SlashInvariantFormClass.SL_slash_eq f _ (CongruenceSubgroup.T_zpow_mem_Gamma1 N n)
  rw [hG, hfT]

private lemma petersson_poincareExp_liftGamma0_eq_coset {N k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (m : ℕ) (v : gamma0BottomRowPos N) (z : ℍ) :
    UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f ((liftGamma0 v.1 : SL(2, ℤ)) • z) =
      UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f
        (((gamma0BottomRowPosToCoset N v).out : PSL(2, ℤ))⁻¹ • z) := by
  let q := gamma0BottomRowPosToCoset N v
  have hmem : ((liftGamma0 v.1 : SL(2, ℤ)) : PSL(2, ℤ)) * (q.out : PSL(2, ℤ)) ∈ pslGammaInfty := by
    have hq := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hq' := (pslGammaInfty.subgroupOf (pslGamma0 N)).inv_mem hq
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      _root_.mul_inv_rev, inv_inv, inv_inv] at hq'
    exact hq'
  let h : pslGammaInfty :=
    ⟨((liftGamma0 v.1 : SL(2, ℤ)) : PSL(2, ℤ)) * (q.out : PSL(2, ℤ)), hmem⟩
  have heq : ((liftGamma0 v.1 : SL(2, ℤ)) : PSL(2, ℤ)) =
    (h : PSL(2, ℤ)) * (q.out : PSL(2, ℤ))⁻¹ := by
    simp [h]
  rw [← UpperHalfPlane.pslMk_smul (liftGamma0 v.1 : SL(2, ℤ)) z, heq, mul_smul]
  exact petersson_poincareExp_pslGammaInfty_smul f m h _

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Set.Ioi (0 : ℝ)) := by
  have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn
      (fun t : ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (r * t))
      (Set.Ioi (0 : ℝ)) :=
    ((hg.integrable_indicator measurableSet_Ioi).comp_mul_left' hr.ne').integrableOn
  refine IntegrableOn.congr_fun (hcomp.const_mul (r ^ (a - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have hrt : r * t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (mul_pos hr ht0)
  simp only [Set.indicator_of_mem hrt, Real.mul_rpow hr.le ht0.le]
  have hr0 : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (a - 1)).ne'
  field_simp [hr0]

private lemma verticalStrip_coe_image :
    UpperHalfPlane.coe '' {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
  ext w
  simp only [Set.mem_image, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · rintro ⟨hw1, hw2⟩
    exact ⟨⟨w, hw2⟩, hw1, rfl⟩

private lemma integrableOn_verticalStrip_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℍ → E) :
    IntegrableOn H {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} volume ↔
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          if hp : 0 < p.2 then ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) +
            (p.2 : ℂ) * I, by simpa using hp⟩
          else 0)
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable
  let w : ℍ → ℝ≥0 := fun z ↦ (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have hw_eq : w = fun z : ℍ ↦ Real.toNNReal ((1 / z.im) ^ 2) := by
    ext z; simp [w, sq_nonneg]
  have hw_meas : Measurable w := by
    rw [hw_eq]
    exact (continuous_real_toNNReal.comp
      ((continuous_const.div UpperHalfPlane.continuous_im
        fun z ↦ z.im_pos.ne').pow 2)).measurable
  have h1 : IntegrableOn H S volume ↔
      IntegrableOn (fun z : ℍ ↦ (w z : ℝ) • H z) S (volume.comap UpperHalfPlane.coe) := by
    rw [IntegrableOn, UpperHalfPlane.volume_def, MeasureTheory.restrict_withDensity hS_meas,
      MeasureTheory.integrable_withDensity_iff_integrable_coe_smul hw_meas]
    rfl
  let F_C : ℂ → E := fun z ↦
    if hz : 0 < z.im then ((z.im : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨z, hz⟩ else 0
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have h2 : IntegrableOn (fun z : ℍ ↦ (w z : ℝ) • H z) S (volume.comap UpperHalfPlane.coe) ↔
      IntegrableOn F_C (UpperHalfPlane.coe '' S) volume := by
    have hcomp : (F_C ∘ UpperHalfPlane.coe) = fun z : ℍ ↦ (w z : ℝ) • H z := by
      ext z
      dsimp only [Function.comp_apply, F_C, w]
      split_ifs with hz
      · congr 1
        simp [one_div]
      · exact absurd (UpperHalfPlane.coe_im z ▸ z.im_pos) hz
    have himg := hmp.integrableOn_image UpperHalfPlane.measurableEmbedding_coe (f := F_C) (s := S)
    rw [IntegrableOn, Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at himg
    rw [← hcomp]
    exact himg.symm
  have h3 : IntegrableOn F_C (UpperHalfPlane.coe '' S) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ F_C (Complex.measurableEquivRealProd.symm p))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
    rw [verticalStrip_coe_image]
    let G : ℝ × ℝ → E := fun p ↦ F_C (Complex.measurableEquivRealProd.symm p)
    have hcomp_G : G ∘ Complex.measurableEquivRealProd = F_C := by
      ext z
      simp [G]
    have heq := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding (f := G)
      (s := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))).symm
    rw [hcomp_G] at heq
    exact heq.symm
  have h4 : (fun p : ℝ × ℝ ↦ F_C (Complex.measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ ↦
        if hp : 0 < p.2 then
          ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp⟩
        else 0 := by
    ext p
    have hcoe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hcoe]
    simp only [F_C, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [h1, h2, h3, h4]

private lemma setIntegral_verticalStrip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℍ → E) :
    (∫ z in {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}, H z ∂volume) =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
        (if hp : 0 < p.2 then ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) +
          (p.2 : ℂ) * I, by simpa using hp⟩
         else 0) ∂volume := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable
  let w : ℍ → ℝ≥0 := fun z ↦ (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have hw_eq : w = fun z : ℍ ↦ Real.toNNReal ((1 / z.im) ^ 2) := by
    ext z; simp [w, sq_nonneg]
  have hw_meas : Measurable w := by
    rw [hw_eq]
    exact (continuous_real_toNNReal.comp
      ((continuous_const.div UpperHalfPlane.continuous_im
        fun z ↦ z.im_pos.ne').pow 2)).measurable
  rw [UpperHalfPlane.volume_def, setIntegral_withDensity_eq_setIntegral_smul hw_meas H hS_meas]
  let F_C : ℂ → E := fun z ↦
    if hz : 0 < z.im then ((z.im : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨z, hz⟩ else 0
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hcomp : (fun z : ℍ ↦ F_C (z : ℂ)) = fun z : ℍ ↦ w z • H z := by
    ext z
    dsimp only [F_C, w]
    split_ifs with hz
    · congr 1
      simp [one_div]
    · exact absurd (UpperHalfPlane.coe_im z ▸ z.im_pos) hz
  have himg := hmp.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe F_C S
  rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at himg
  rw [← hcomp, ← himg, verticalStrip_coe_image]
  let G : ℝ × ℝ → E := fun p ↦ F_C (Complex.measurableEquivRealProd.symm p)
  have hprod_int : (∫ y in Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)), F_C y ∂volume) =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), G p ∂volume := by
    have hcomp_G : (fun y : ℂ ↦ G (Complex.measurableEquivRealProd y)) = F_C := by
      ext y
      simp [G]
    have hpre := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding G (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
    rw [hcomp_G] at hpre
    exact hpre
  rw [hprod_int]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioi)
    fun p _ ↦ ?_
  have hcoe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp
  dsimp only [G]
  rw [hcoe]
  simp only [F_C, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private lemma integrableOn_petersson_poincareExp_verticalStrip {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f)
      {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} volume := by
  rw [integrableOn_verticalStrip_iff]
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  let C' : ℝ := max C 0
  have hC' : ∀ τ : ℍ, ‖f τ‖ ≤ C' / τ.im ^ ((k : ℝ) / 2) := fun τ ↦
    (hC τ).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have ha : (0 : ℝ) < (k : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hr : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
  let g_dom : ℝ × ℝ → ℝ := fun p ↦
    (1 : ℝ) * (C' * (p.2 ^ (((k : ℝ) / 2 - 1) - 1) * Real.exp (-(2 * Real.pi * (m : ℝ) * p.2))))
  have hg_int : IntegrableOn g_dom (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_const measure_Ioc_lt_top.ne).mul_prod
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr).const_mul C')
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        if hp : 0 < p.2 then
          ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) •
            UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f
              ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp⟩
        else 0)
      (volume.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))) := by
    have hcont_H : Continuous (fun τ : ℍ ↦ UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f τ)
      := by
      have hpoinc : Continuous (poincareExp m) :=
        Complex.continuous_exp.comp (continuous_const.mul UpperHalfPlane.continuous_coe)
      have hf_cont : Continuous (⇑f : ℍ → ℂ) := (ModularFormClass.holo f).continuous
      have him_pow : Continuous (fun τ : ℍ ↦ (τ.im : ℂ) ^ (k : ℤ)) :=
        Continuous.zpow₀ (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im) (k : ℤ)
          fun τ ↦ Or.inl (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')
      exact ((continuous_star.comp hpoinc).mul hf_cont).mul him_pow
    have hcontOn : ContinuousOn
        (fun p : ℝ × ℝ ↦
          if hp : 0 < p.2 then
            ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) •
              UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f
                ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp⟩
          else 0)
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
      intro p hp
      have hp2 : 0 < p.2 := hp.2
      let c : ℝ := p.2 / 2
      have hc0 : 0 < c := half_pos hp2
      have hcp : c < p.2 := half_lt_self hp2
      let φ : ℝ × ℝ → ℍ := fun q ↦
        ⟨(q.1 : ℂ) + ((max q.2 c : ℝ) : ℂ) * I, by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
          exact lt_of_lt_of_le hc0 (le_max_right q.2 c)⟩
      have hcont_φ : Continuous φ := by
        refine continuous_induced_rng.mpr ?_
        change Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + ((max q.2 c : ℝ) : ℂ) * I
        exact (Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp (continuous_snd.max continuous_const)).mul
            continuous_const)
      have hcontAt : ContinuousAt
          (fun q : ℝ × ℝ ↦
            ((q.2 : ℝ)⁻¹ ^ 2 : ℝ) •
              UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f (φ q)) p := by
        have hs1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℝ)⁻¹ ^ 2) p :=
          ((continuousAt_snd.inv₀ hp2.ne').pow 2)
        have hs2 : ContinuousAt
            (fun q : ℝ × ℝ ↦ UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f (φ q)) p :=
          (hcont_H.comp hcont_φ).continuousAt
        exact hs1.smul hs2
      have hev : (fun q : ℝ × ℝ ↦
            if hq : 0 < q.2 then
              ((q.2 : ℝ)⁻¹ ^ 2 : ℝ) •
                UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f
                  ⟨(q.1 : ℂ) + (q.2 : ℂ) * I, by simpa using hq⟩
            else 0) =ᶠ[𝓝 p]
          fun q : ℝ × ℝ ↦
            ((q.2 : ℝ)⁻¹ ^ 2 : ℝ) •
              UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f (φ q) := by
        have hopen : IsOpen {q : ℝ × ℝ | c < q.2} := isOpen_lt continuous_const continuous_snd
        filter_upwards [hopen.mem_nhds hcp] with q hqc
        have hq2 : 0 < q.2 := hc0.trans hqc
        have hmax : max q.2 c = q.2 := max_eq_left hqc.le
        rw [dite_eq_left_of_eq_true (eq_true hq2)]
        have hsub : (⟨(q.1 : ℂ) + (q.2 : ℂ) * I, by simpa using hq2⟩ : ℍ) = φ q :=
          UpperHalfPlane.ext (by dsimp [φ]; rw [hmax])
        rw [hsub]
      exact (hcontAt.congr hev.symm).continuousWithinAt
    exact hcontOn.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)
  refine hg_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  have hp2 : 0 < p.2 := hp.2
  rw [dite_eq_left_of_eq_true (eq_true hp2)]
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (p.2)⁻¹ ^ 2)]
  let τ : ℍ := ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp2⟩
  have hτ_im : τ.im = p.2 := by simp [τ]
  have hnorm_G : ‖poincareExp m τ‖ = Real.exp (-2 * Real.pi * (m : ℝ) * p.2) := by
    rw [poincareExp, Complex.norm_exp]
    congr 1
    have h1 : 2 * (Real.pi : ℂ) * I * (m : ℂ) * (τ : ℂ) =
        ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (I * (τ : ℂ)) := by push_cast; ring
    rw [h1, Complex.mul_re]
    simp [hτ_im]
  have hnorm_pet : ‖UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f τ‖ =
      ‖poincareExp m τ‖ * ‖f τ‖ * p.2 ^ (k : ℝ) := by
    simp only [UpperHalfPlane.petersson, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, ← Real.rpow_intCast, Int.cast_natCast, hτ_im,
      Real.norm_of_nonneg hp2.le]
  rw [hnorm_pet, hnorm_G]
  have hf_bd := hC' τ
  rw [hτ_im] at hf_bd
  calc (p.2)⁻¹ ^ 2 * (Real.exp (-2 * Real.pi * (m : ℝ) * p.2) * ‖f τ‖ * p.2 ^ (k : ℝ))
      ≤ (p.2)⁻¹ ^ 2 * (Real.exp (-2 * Real.pi * (m : ℝ) * p.2) *
          (C' / p.2 ^ ((k : ℝ) / 2)) * p.2 ^ (k : ℝ)) := by gcongr
    _ = g_dom p := by
        dsimp only [g_dom]
        have hpow1 : p.2 ^ (k : ℝ) / p.2 ^ ((k : ℝ) / 2) = p.2 ^ ((k : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hp2.le, ← Real.rpow_add hp2]
          congr 1; ring
        have hpow2 : (p.2)⁻¹ ^ 2 * p.2 ^ ((k : ℝ) / 2) = p.2 ^ (((k : ℝ) / 2 - 1) - 1) := by
          rw [inv_pow, ← Real.rpow_natCast p.2 2, ← Real.rpow_neg hp2.le, ← Real.rpow_add hp2]
          congr 1; push_cast; ring
        calc (p.2)⁻¹ ^ 2 * (Real.exp (-2 * Real.pi * (m : ℝ) * p.2) *
              (C' / p.2 ^ ((k : ℝ) / 2)) * p.2 ^ (k : ℝ))
            = C' * ((p.2)⁻¹ ^ 2 * (p.2 ^ (k : ℝ) / p.2 ^ ((k : ℝ) / 2))) *
                Real.exp (-2 * Real.pi * (m : ℝ) * p.2) := by ring
          _ = 1 * (C' * (p.2 ^ (((k : ℝ) / 2 - 1) - 1) *
                Real.exp (-(2 * Real.pi * (m : ℝ) * p.2)))) := by
              rw [hpow1, hpow2]; ring

private lemma peterssonInner_poincareExp_verticalStrip {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    UpperHalfPlane.peterssonInner (k : ℤ) {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
        (poincareExp m) ⇑f =
      ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ) * (m : ℂ)) ^ (k - 1)) *
        (UpperHalfPlane.qExpansion 1 f).coeff m := by
  have hint_S := integrableOn_petersson_poincareExp_verticalStrip hk f hm
  have hint_prod := (integrableOn_verticalStrip_iff _).mp hint_S
  rw [UpperHalfPlane.peterssonInner_def, setIntegral_verticalStrip_eq]
  rw [IntegrableOn, Measure.volume_eq_prod] at hint_prod
  let g_prod : ℝ × ℝ → ℂ := fun p ↦
    if hp : 0 < p.2 then
      ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) •
        UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f
          ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp⟩
    else 0
  have hint_swap : IntegrableOn (fun q : ℝ × ℝ ↦ g_prod q.swap)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) := by
    have hmp := (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integrableOn_image
      MeasurableEquiv.prodComm.measurableEmbedding (f := fun q : ℝ × ℝ ↦ g_prod q.swap)
      (s := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
    have himg : Prod.swap '' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) =
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) 1 := by
      ext ⟨y, x⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, Prod.exists, Prod.swap,
        Prod.mk.injEq]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hby, hax⟩ ↦ ⟨hby ▸ hb, hax ▸ ha⟩,
        fun ⟨hy, hx⟩ ↦ ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩⟩
    rw [himg] at hmp
    exact hmp.mpr hint_prod
  have hswap : (∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), g_prod p ∂volume) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioc (0 : ℝ) 1, g_prod (x, y) ∂volume ∂volume := by
    rw [Measure.volume_eq_prod,
      ← MeasureTheory.setIntegral_prod_swap (Set.Ioc (0 : ℝ) 1) (Set.Ioi (0 : ℝ)) g_prod]
    exact MeasureTheory.setIntegral_prod (fun q : ℝ × ℝ ↦ g_prod q.swap) hint_swap
  change (∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), g_prod p ∂volume) = _
  rw [hswap]
  have hinner : ∀ y ∈ Set.Ioi (0 : ℝ),
      (∫ x in Set.Ioc (0 : ℝ) 1, g_prod (x, y)) =
      (((y ^ (((k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ)) *
        (UpperHalfPlane.qExpansion 1 f).coeff m := fun y hy ↦ by
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have him : ∀ x : ℝ, 0 < ((x : ℂ) + (y : ℂ) * I).im := fun x ↦ by simp [hy0]
    have hfun : (fun x : ℝ ↦ g_prod (x, y)) =
        fun x : ℝ ↦
          (((y ^ (((k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ)) *
            ((Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ m)⁻¹ *
              f ⟨(x : ℂ) + (y : ℂ) * I, him x⟩) := by
      ext x
      dsimp only [g_prod]
      rw [dite_eq_left_of_eq_true (eq_true hy0)]
      let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, him x⟩
      have hτ_im : τ.im = y := by simp [τ]
      have hf_eq : f ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy0⟩ = f τ := by
        congr 1
      have hconj : conj (poincareExp m τ) =
          (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℂ) *
            (Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ m)⁻¹ := by
        simp only [poincareExp, Function.Periodic.qParam, ← Complex.exp_nat_mul,
          ← Complex.exp_neg, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [τ, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
          Complex.conj_ofNat]
        push_cast
        have hL : 2 * (Real.pi : ℂ) * (-I) * (m : ℂ) * ((x : ℂ) + (y : ℂ) * (-I)) =
            2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ) * (I * I) -
              2 * (Real.pi : ℂ) * (m : ℂ) * I * (x : ℂ) := by ring
        have hR : -(4 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) +
            -((m : ℂ) * (2 * (Real.pi : ℂ) * I * ((x : ℂ) + (y : ℂ) * I) / (1 : ℂ))) =
            -(4 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) -
              2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ) * (I * I) -
              2 * (Real.pi : ℂ) * (m : ℂ) * I * (x : ℂ) := by
          rw [div_one]; ring
        rw [hL, hR, Complex.I_mul_I]
        ring
      have hpow_y : (((y : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * ((τ.im : ℂ) ^ (k : ℤ)) =
          ((y ^ (((k : ℝ) - 1) - 1) : ℝ) : ℂ) := by
        rw [hτ_im, ← Complex.ofReal_zpow, ← Complex.ofReal_mul]
        congr 1
        rw [inv_pow, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy0.le,
          ← Real.rpow_intCast y k, ← Real.rpow_add hy0]
        congr 1; push_cast; ring
      change ((y : ℝ)⁻¹ ^ 2 : ℝ) •
          (conj (poincareExp m ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy0⟩) *
            f ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy0⟩ *
            (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy0⟩ : ℍ).im ^ (k : ℤ)) = _
      have hτ_mk : (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy0⟩ : ℍ) = τ := rfl
      rw [hτ_mk, hf_eq, Complex.real_smul, hconj]
      calc (((y : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * ((Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℂ) *
            (Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ m)⁻¹ *
            f τ * (τ.im : ℂ) ^ (k : ℤ))
          = ((((y : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * ((τ.im : ℂ) ^ (k : ℤ)) *
              (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℂ)) *
              ((Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ m)⁻¹ * f τ) := by ring
        _ = _ := by rw [hpow_y, ← Complex.ofReal_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun x _ ↦ congrFun hfun x),
      MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    have hq_int :
        (∫ x in (0 : ℝ)..1,
          (Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ m)⁻¹ *
            f ⟨(x : ℂ) + (y : ℂ) * I, him x⟩) =
        (UpperHalfPlane.qExpansion 1 f).coeff m := by
      have hq := ModularFormClass.qExpansion_coeff_eq_intervalIntegral f one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N) m hy0
      simp only [Complex.ofReal_one, one_div, inv_one, one_mul] at hq
      rw [hq]
    rw [hq_int]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner,
    MeasureTheory.integral_mul_const]
  have ha : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hr : (0 : ℝ) < 4 * Real.pi * (m : ℝ) := by positivity
  have hint_y : (∫ y in Set.Ioi (0 : ℝ),
        (((y ^ (((k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ))) =
      ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ) * (m : ℂ)) ^ (k - 1)) := by
    have h_ofReal : (∫ y in Set.Ioi (0 : ℝ),
          ((y ^ (((k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ)) =
        ((∫ y in Set.Ioi (0 : ℝ),
          y ^ (((k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h_ofReal, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
    have hgam : Real.Gamma ((k : ℝ) - 1) = ((Nat.factorial (k - 2) : ℕ) : ℝ) := by
      rw [show (k : ℝ) - 1 = (((k - 2 : ℕ) : ℝ) + 1) by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring]
      exact Real.Gamma_nat_eq_factorial (k - 2)
    rw [hgam, show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
      Real.rpow_natCast, one_div, inv_pow]
    push_cast
    rw [div_eq_inv_mul, mul_comm]
  rw [hint_y]

/-- **Unfolding the Petersson inner product of `poincareSeriesGamma0Char`**: for any weight `k ≥ 3`,
index `m ≥ 1`, parity-compatible character `χ(-1) = (-1)^k`, and `f ∈ S_k(Γ₀(N), χ)`,
`⟨P_{k,χ,m}^{(N)}, f⟩_{Γ₁(N)}` equals `[±Γ₀(N) : ±Γ₁(N)] · ((k - 2)! / (4πm)^{k - 1}) · a_m(f)`. -/
theorem peterssonInnerCosets_poincareSeriesGamma0Char {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)}
    (hf : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) :
    CuspForm.peterssonInnerCosets (poincareSeriesGamma0Char hk χ hm).1 f =
      (((Gamma1 N).withCenter.index : ℂ) / ((Gamma0 N).withCenter.index : ℂ)) *
        ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ) * (m : ℂ)) ^ (k - 1)) *
        (UpperHalfPlane.qExpansion 1 f).coeff m := by
  let D0 : Set ℍ := ⋃ p : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((p.out)⁻¹ • ModularGroup.fdo)
  have hD0 : MeasureTheory.IsFundamentalDomain (pslGamma0 N) D0 volume :=
    ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 N)
  rw [peterssonInnerCosets_eq_peterssonInner_Gamma0_of_mem_cuspFormCharSpace
    (poincareSeriesGamma0Char hk χ hm).2 hf hD0]
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma0 N)
  let Hinf := pslGammaInfty.subgroupOf (pslGamma0 N)
  let e : gamma0BottomRowPos N ≃ pslGamma0 N ⧸ Hinf :=
    Equiv.ofBijective (gamma0BottomRowPosToCoset N) (gamma0BottomRowPosToCoset_bijective N)
  let Dtilde : Set ℍ := ⋃ q : pslGamma0 N ⧸ Hinf, ((q.out : PSL(2, ℤ))⁻¹ • D0)
  have hDtilde_sub : MeasureTheory.IsFundamentalDomain Hinf
      (⋃ q : pslGamma0 N ⧸ Hinf, ((q.out : pslGamma0 N)⁻¹ • D0)) volume :=
    hD0.subgroup_iUnion_out_inv_smul Hinf
  have hDtilde_eq : (⋃ q : pslGamma0 N ⧸ Hinf, ((q.out : pslGamma0 N)⁻¹ • D0)) = Dtilde := by
    refine Set.iUnion_congr fun q ↦ ?_
    rfl
  have hDtilde : MeasureTheory.IsFundamentalDomain pslGammaInfty Dtilde volume := by
    have h1 := (hDtilde_eq ▸ hDtilde_sub).of_subgroupOf
    rwa [inf_of_le_left (pslGammaInfty_le_pslGamma0 N)] at h1
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS : MeasureTheory.IsFundamentalDomain pslGammaInfty S volume :=
    isFundamentalDomain_verticalStrip_Ioc
  let F : ℍ → ℂ := UpperHalfPlane.petersson (k : ℤ) (poincareExp m) ⇑f
  have hF_inv : ∀ (g : pslGammaInfty) (τ : ℍ), F ((g : PSL(2, ℤ)) • τ) = F τ :=
    petersson_poincareExp_pslGammaInfty_smul f m
  have hF_int_S : IntegrableOn F S volume :=
    integrableOn_petersson_poincareExp_verticalStrip hk f hm
  have hF_int_Dtilde : IntegrableOn F Dtilde volume :=
    (hDtilde.integrableOn_iff hS hF_inv).mpr hF_int_S
  have hD0_null : ∀ q : pslGamma0 N ⧸ Hinf,
      NullMeasurableSet ((q.out : PSL(2, ℤ))⁻¹ • D0) volume := fun q ↦
    hD0.nullMeasurableSet_smul q.out⁻¹
  have hD0_disj : Pairwise (AEDisjoint volume on
      fun q : pslGamma0 N ⧸ Hinf ↦ (q.out : PSL(2, ℤ))⁻¹ • D0) := by
    intro q₁ q₂ hne
    refine hD0.aedisjoint (i := q₁.out⁻¹) (j := q₂.out⁻¹) fun heq ↦ hne ?_
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, inv_inj.mp heq]
  have hsum_F_norm : Summable fun q : pslGamma0 N ⧸ Hinf ↦
      ∫ w in (q.out : PSL(2, ℤ))⁻¹ • D0, ‖F w‖ ∂volume :=
    (MeasureTheory.hasSum_integral_iUnion_ae hD0_null hD0_disj hF_int_Dtilde.norm).summable
  have hsum_F_D0 : Summable fun q : pslGamma0 N ⧸ Hinf ↦
      ∫ z in D0, ‖F ((q.out : PSL(2, ℤ))⁻¹ • z)‖ ∂volume := by
    refine hsum_F_norm.congr fun q ↦ ?_
    have hmp := (measurePreserving_smul (q.out : PSL(2, ℤ))⁻¹ volume).setIntegral_image_emb
      (measurableEmbedding_const_smul (q.out : PSL(2, ℤ))⁻¹) (fun w ↦ ‖F w‖) D0
    simpa [Set.image_smul] using hmp
  have hF_int_piece : ∀ q : pslGamma0 N ⧸ Hinf,
      IntegrableOn (fun z ↦ F ((q.out : PSL(2, ℤ))⁻¹ • z)) D0 volume := fun q ↦ by
    have hmp := (measurePreserving_smul (q.out : PSL(2, ℤ))⁻¹
      (volume : Measure ℍ)).integrableOn_image
      (measurableEmbedding_const_smul (q.out : PSL(2, ℤ))⁻¹) (f := F) (s := D0)
    have hq_sub : ((q.out : PSL(2, ℤ))⁻¹ • D0) ⊆ Dtilde :=
      Set.subset_iUnion (fun q : pslGamma0 N ⧸ Hinf ↦ ((q.out : PSL(2, ℤ))⁻¹ • D0)) q
    exact hmp.mp (by simpa [Set.image_smul] using hF_int_Dtilde.mono_set hq_sub)
  have hsum_F_eq :
      (∫ z in D0, (∑' q : pslGamma0 N ⧸ Hinf, F ((q.out : PSL(2, ℤ))⁻¹ • z)) ∂volume) =
      ∑' q : pslGamma0 N ⧸ Hinf, ∫ z in D0, F ((q.out : PSL(2, ℤ))⁻¹ • z) ∂volume :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int_piece hsum_F_D0).symm
  have hhasSum_F := MeasureTheory.hasSum_integral_iUnion_ae hD0_null hD0_disj hF_int_Dtilde
  have htsum_Dtilde : (∑' q : pslGamma0 N ⧸ Hinf,
        ∫ z in D0, F ((q.out : PSL(2, ℤ))⁻¹ • z) ∂volume) =
      ∫ w in Dtilde, F w ∂volume := by
    rw [← hhasSum_F.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have hmp := (measurePreserving_smul (q.out : PSL(2, ℤ))⁻¹ volume).setIntegral_image_emb
      (measurableEmbedding_const_smul (q.out : PSL(2, ℤ))⁻¹) F D0
    simpa [Set.image_smul] using hmp.symm
  have hDtilde_S : (∫ w in Dtilde, F w ∂volume) = ∫ w in S, F w ∂volume :=
    hDtilde.setIntegral_eq hS hF_inv
  have hintegrand_eq : ∀ z : ℍ,
      UpperHalfPlane.petersson (k : ℤ) ⇑(poincareSeriesGamma0Char hk χ hm).1 ⇑f z =
      ∑' q : pslGamma0 N ⧸ Hinf, F ((q.out : PSL(2, ℤ))⁻¹ • z) := fun z ↦ by
    rw [← e.tsum_eq]
    have hP_z : (poincareSeriesGamma0Char hk χ hm).1 z =
        ∑' v : gamma0BottomRowPos N, poincareSummandGamma0 k χ m v.1 z := by
      rw [poincareSeriesGamma0Char_apply, poincareRawGamma0_eq_tsum_pos hk χ hpar m z]
    have hsumm_pos : Summable fun v : gamma0BottomRowPos N ↦
        poincareSummandGamma0 k χ m v.1 z :=
      (summable_poincareSummandGamma0 hk χ m z).subtype _
    have hconj : starRingEnd ℂ ((poincareSeriesGamma0Char hk χ hm).1 z) =
        ∑' v : gamma0BottomRowPos N,
          starRingEnd ℂ (poincareSummandGamma0 k χ m v.1 z) := by
      rw [hP_z]
      exact Complex.conjCLE.map_tsum
    have hmul : UpperHalfPlane.petersson (k : ℤ) ⇑(poincareSeriesGamma0Char hk χ hm).1 ⇑f z =
        ∑' v : gamma0BottomRowPos N,
          UpperHalfPlane.petersson (k : ℤ) (poincareSummandGamma0 k χ m v.1) ⇑f z := by
      have hsumm_conj : Summable fun v : gamma0BottomRowPos N ↦
          starRingEnd ℂ (poincareSummandGamma0 k χ m v.1 z) :=
        hsumm_pos.map Complex.conjCLE Complex.conjCLE.continuous
      simp only [UpperHalfPlane.petersson, hconj]
      rw [← hsumm_conj.tsum_mul_right, ← (hsumm_conj.mul_right (f z)).tsum_mul_right]
    rw [hmul]
    refine tsum_congr fun v ↦ ?_
    rw [petersson_poincareSummandGamma0_eq χ m v.1 hf z]
    exact petersson_poincareExp_liftGamma0_eq_coset f m v z
  have hunfold : UpperHalfPlane.peterssonInner (k : ℤ) D0
        ⇑(poincareSeriesGamma0Char hk χ hm).1 ⇑f =
      UpperHalfPlane.peterssonInner (k : ℤ) S (poincareExp m) ⇑f := by
    rw [UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def]
    simp_rw [hintegrand_eq]
    rw [hsum_F_eq, htsum_Dtilde, hDtilde_S]
  rw [hunfold, peterssonInner_poincareExp_verticalStrip hk f hm]
  ring

/-! ### 4. Orthonormal Basis Spectral Expansion -/

/-- Expansion of `poincareSeriesGamma0Char hk χ hm` in any Petersson orthonormal basis `B` of
`TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ`. -/
theorem poincareSeriesGamma0Char_eq_sum_basis {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ (TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ))
    (hB : ∀ i j : ι, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0) :
    poincareSeriesGamma0Char hk χ hm =
      ∑ i : ι,
        (CuspForm.peterssonInnerCosets (B i).1 (poincareSeriesGamma0Char hk χ hm).1) • B i := by
  classical
  let P : TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ := poincareSeriesGamma0Char hk χ hm
  have hrepr : ∀ i : ι, B.repr P i = CuspForm.peterssonInnerCosets (B i).1 P.1 := fun i ↦ by
    let innerB := TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ (N := N) (k : ℤ) χ (B i)
    have h1 := congrArg innerB (B.sum_repr P).symm
    rw [TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply] at h1
    rw [h1, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    dsimp only [innerB]
    simp_rw [TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply, hB i]
    simp
  change P = _
  conv_lhs => rw [← B.sum_repr P]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrepr i]

/-- Spectral expansion of the normalized `n`-th `q`-expansion coefficient of
`poincareSeriesGamma0Char hk χ hm` in any Petersson orthonormal basis `B` of
`TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ`. -/
theorem qExpansion_coeff_poincareSeriesGamma0Char_eq_spectral {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k)
    {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ (TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ))
    (hB : ∀ i j : ι, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (((n : ℝ) ^ (-(((k : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        (UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n =
      ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ)) ^ (k - 1)) *
        (((Gamma1 N).withCenter.index : ℂ) / ((Gamma0 N).withCenter.index : ℂ)) *
        ∑ i : ι, (starRingEnd ℂ ((UpperHalfPlane.qExpansion 1 (B i).1).coeff m) /
            (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
          ((UpperHalfPlane.qExpansion 1 (B i).1).coeff n /
            (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
  let L : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) →ₗ[ℂ] ℂ :=
    CuspForm.qExpansionCoeffₗ one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) (k : ℤ) n
  have hP := congrArg (fun g : TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ ↦ L g.1)
    (poincareSeriesGamma0Char_eq_sum_basis hk χ hm B hB)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, L,
    CuspForm.qExpansionCoeffₗ_apply] at hP
  have hinner : ∀ i : ι,
      CuspForm.peterssonInnerCosets (B i).1 (poincareSeriesGamma0Char hk χ hm).1 =
        (((Gamma1 N).withCenter.index : ℂ) / ((Gamma0 N).withCenter.index : ℂ)) *
          ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ) * (m : ℂ)) ^ (k - 1)) *
          starRingEnd ℂ ((UpperHalfPlane.qExpansion 1 (B i).1).coeff m) := fun i ↦ by
    rw [← CuspForm.peterssonInnerCosets_conj_symm,
      peterssonInnerCosets_poincareSeriesGamma0Char hk χ hpar hm (B i).2,
      map_mul, map_mul, map_div₀, map_div₀, map_pow, map_mul, map_mul]
    simp [Complex.conj_ofReal, Complex.conj_ofNat]
  simp_rw [hinner] at hP
  rw [hP]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_neg : (((n : ℝ) ^ (-(((k : ℝ) - 1) / 2)) : ℝ) : ℂ) =
      (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Complex.ofReal_inv]
  have hm_rpow_ne : (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hm_pos _).ne'
  have hm_pow_split : (m : ℂ) ^ (k - 1) =
      (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    have hr : (m : ℝ) ^ (((k : ℝ) - 1) / 2) * (m : ℝ) ^ (((k : ℝ) - 1) / 2) =
        (m : ℝ) ^ (k - 1) := by
      rw [← Real.rpow_add hm_pos, show ((k : ℝ) - 1) / 2 + ((k : ℝ) - 1) / 2 =
          ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring, Real.rpow_natCast]
    exact_mod_cast hr.symm
  rw [hn_neg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, hm_pow_split]
  field_simp [hm_rpow_ne]

/-! ### 5. Non-Degeneracy Witness Against the Ramanujan $\Delta$ Cusp Form -/

/- Non-degeneracy witness at level `1`, weight `12`, trivial character, and `m = 1`:
`poincareSeriesGamma0Char` has strictly nonzero Petersson pairing against the level-one Ramanujan
discriminant cusp form `Δ`. -/
example :
    CuspForm.peterssonInnerCosets
        (poincareSeriesGamma0Char (N := 1) (by decide : 3 ≤ 12) 1 (by decide : 1 ≤ 1)).1
        ((TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant) ≠ 0 := by
  have hpar : ((1 : (ZMod 1)ˣ →* ℂˣ) (-1) : ℂ) = (-1 : ℂ) ^ 12 := by simp; norm_num
  have hmem := CuspForm.mem_cuspFormCharSpace_one_level_one
    ((TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant)
  rw [peterssonInnerCosets_poincareSeriesGamma0Char (by decide : 3 ≤ 12) 1 hpar
    (by decide : 1 ≤ 1) hmem]
  have hq : (UpperHalfPlane.qExpansion 1
        ((TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant :
          CuspForm ((Gamma1 1).map (mapGL ℝ)) 12)).coeff 1 = 1 := by
    have hcoe : (⇑((TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant :
        CuspForm ((Gamma1 1).map (mapGL ℝ)) 12) : ℍ → ℂ) = ⇑CuspForm.discriminant :=
      CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply _
    change (UpperHalfPlane.qExpansion 1
      ⇑((TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant)).coeff 1 = 1
    rw [hcoe]
    exact _root_.ModularForm.discriminant_qExpansion_coeff_one
  rw [hq, mul_one]
  have hidx1 : (Gamma1 1).withCenter.index ≠ 0 :=
    (Subgroup.index_pos (H := (Gamma1 1).withCenter)).ne'
  have hidx0 : (Gamma0 1).withCenter.index ≠ 0 :=
    (Subgroup.index_pos (H := (Gamma0 1).withCenter)).ne'
  have hfac : ((Nat.factorial (12 - 2) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hden : (4 * (Real.pi : ℂ) * ((1 : ℕ) : ℂ)) ^ (12 - 1) ≠ 0 := by
    refine pow_ne_zero _ ?_
    simp [Real.pi_ne_zero]
  exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hidx1) (Nat.cast_ne_zero.mpr hidx0))
    (div_ne_zero hfac hden)

end PaperLib.ModularForm
