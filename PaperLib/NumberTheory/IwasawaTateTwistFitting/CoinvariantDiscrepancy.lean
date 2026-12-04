module

public import PaperLib.NumberTheory.IwasawaTateTwistFitting.CoinvariantEuler
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.SpecializationFitting

import Mathlib.RingTheory.FiniteLength
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Coinvariant–Fitting Discrepancy, Pseudo-Null Boundary Ratios, and $p$-adic Witnesses

Building on `PaperLib.NumberTheory.IwasawaTateTwistFitting.CoinvariantEuler` and
`PaperLib.NumberTheory.IwasawaTateTwistFitting.SpecializationFitting` (using standard Lean axioms
only), this module proves the exact discrepancy formulas relating coinvariant cardinalities,
specialized Fitting ideals, and pseudo-null boundary invariants:

1. **Exact Fitting–coinvariant discrepancy at $\Gamma$**:
   - `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_coinvariant_tateTwist_eq`:
     Cornut–Vatsal specialization
     $\mathrm{Fitt}_0^{\mathcal{O}}(M(j)_\Gamma) =
     \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}})) \cdot
     \mathrm{ev}_{u,j}(\mathrm{char}_\Lambda(M))$;
   - `NumberTheory.IwasawaTateTwistFitting.length_torsionBy_X_tateTwist_eq`: exact
     $\mathcal{O}$-length identification of
     $M(j)^\Gamma$ with $\mathcal{O} / \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}}))$;
   - `NumberTheory.IwasawaTateTwistFitting.natCard_torsionBy_X_tateTwist_eq`,
     `natCard_quotSMulTop_tateTwist_eq_natCard_quotient_fittingIdeal`,
     `NumberTheory.IwasawaTateTwistFitting.natCard_quotSMulTop_tateTwist_eq_mul_natCard_quotient`,
     and
     `NumberTheory.IwasawaTateTwistFitting.padicInt_natCard_quotSMulTop_tateTwist_eq_mul_inv_norm`.
2. **Level-$n$ ($\Gamma_n$, $\omega_{p,n}$) pseudo-null-free vanishing and boundary ratio**:
   - `NumberTheory.IwasawaTateTwistFitting.torsionBy_omegaSeries_tateTwist_eq_bot_of_pseudoNullFree`
     and
     `natCard_quotSMulTop_tateTwist_level_eq_of_pseudoNullFree`;
   -
     `torsionBy_omegaSeries_tateTwist_pseudoNullSubmodule_equiv`,
     `NumberTheory.IwasawaTateTwistFitting.natCard_quotSMulTop_tateTwist_level_eq_boundary_mul`, and
     `padicInt_natCard_quotSMulTop_tateTwist_level_eq_boundary_mul`.
3. **Concrete $p$-adic discrepancy and finite-level witnesses**:
   - `NumberTheory.IwasawaTateTwistFitting.padicInt_one_add_p_infinite_order`: $u = 1 + p \in
     \mathbb{Z}_p^\times$ has infinite
     order for every prime $p$;
   - `NumberTheory.IwasawaTateTwistFitting.padicInt_coinvariantDiscrepancy_witness`: $M = \Lambda /
     (X - (u^2 - 1)) \times
     \Lambda / (p, X)$ with $u = 1 + p$, checking exact finiteness iff $j \ne -2$, exact jump by
     $p$ in $\#M(j)_\Gamma$ vs. $|u^{j+2} - 1|_p^{-1}$, exact equality with
     $\#(\mathbb{Z}_p / \mathrm{Fitt}_0^{\mathbb{Z}_p}(M(j)_\Gamma))$, and cancellation of
     $\mathbb{Z}/p\mathbb{Z}$ in the Herbrand ratio;
   - `NumberTheory.IwasawaTateTwistFitting.padicInt_level_coinvariant_witness`: explicit level-$n$
     computation on
     $\Lambda / (p) \times \Lambda / (p, X)$.
-/

public section

open Filter IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

open Iwasawa (omegaSeries omegaSeries_eq_one_add_X_pow_sub_one)

namespace NumberTheory.IwasawaTateTwistFitting

/-! ### 1. Exact Fitting–Coinvariant Discrepancy at `X` (`Γ`) -/

section DiscrepancyTheory

private lemma enat_add_right_cancel {a b c : ℕ∞} (hc : c ≠ ⊤) (h : a + c = b + c) : a = b :=
  le_antisymm ((WithTop.add_le_add_iff_right hc).mp h.le)
    ((WithTop.add_le_add_iff_right hc).mp h.ge)

private lemma ideal_eq_pow_maximalIdeal_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {I : Ideal O} (hI : I ≠ ⊥) :
    ∃ d : ℕ, I = maximalIdeal O ^ d ∧ Module.length O (O ⧸ I) = d := by
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
  rw [Ideal.submodule_span_eq] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hI (by simpa using ha)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨d, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
  have hpow : I = maximalIdeal O ^ d := by
    rw [ha, Ideal.span_singleton_eq_span_singleton.mpr ⟨v, hv⟩,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  refine ⟨d, hpow, ?_⟩
  rw [(Submodule.quotEquivOfEq _ _ hpow).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

private lemma length_quotient_ideal_mul_span_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {I : Ideal O} (hI : I ≠ ⊥) {c : O} (hc : c ≠ 0) :
    Module.length O (O ⧸ (I * Ideal.span {c})) =
      Module.length O (O ⧸ I) + IsDiscreteValuationRing.addVal O c := by
  obtain ⟨d₁, hd₁_eq, hd₁_len⟩ := ideal_eq_pow_maximalIdeal_dvr hI
  obtain ⟨d₂, hd₂_eq, -⟩ := ideal_eq_pow_maximalIdeal_dvr (I := Ideal.span {c})
    (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
  have hmul : I * Ideal.span {c} = maximalIdeal O ^ (d₁ + d₂) := by
    rw [hd₁_eq, hd₂_eq, pow_add]
  have haddVal : IsDiscreteValuationRing.addVal O c = d₂ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨e, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc hϖ
    have hpow : Ideal.span {c} = maximalIdeal O ^ e := by
      rw [Ideal.span_singleton_eq_span_singleton.mpr ⟨v, hv⟩,
        (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
    have hlen_c : Module.length O (O ⧸ Ideal.span {c}) = e := by
      rw [(Submodule.quotEquivOfEq _ _ hpow).length_eq,
        IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    have hlen_d2 : Module.length O (O ⧸ Ideal.span {c}) = d₂ := by
      rw [(Submodule.quotEquivOfEq _ _ hd₂_eq).length_eq,
        IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    have he : e = d₂ := Nat.cast_inj (R := ℕ∞) |>.mp (hlen_c.symm.trans hlen_d2)
    rw [← he, IsDiscreteValuationRing.addVal_def c v⁻¹ hϖ e
      (by rw [← mul_one c, ← Units.mul_inv v, ← mul_assoc, hv, mul_comm])]
  rw [(Submodule.quotEquivOfEq _ _ hmul).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, hd₁_len, haddVal, Nat.cast_add]

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

section CoinvTower

variable [Module.Finite O⟦X⟧ M]

/-- **Specialized Cornut–Vatsal factorization on coinvariants**: for any finitely generated
torsion $O\llbracket X \rrbracket$-module $M$,
$\mathrm{Fitt}_0^{\mathcal{O}}(M(j)_\Gamma) =
\mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}})) \cdot
\mathrm{ev}_{u,j}(\mathrm{char}_\Lambda(M))$. -/
theorem fittingIdeal_zero_coinvariant_tateTwist_eq [Module O M] [IsScalarTower O O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    @TauCeti.fittingIdeal O
        (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) _ _ _
        (moduleFinite_quotSMulTop_X O) 0 =
      (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map (evalTwistHom O u hu j) *
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).map (evalTwistHom O u hu j) := by
  rw [specializationFitting_eq u hu j 0,
    fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM,
    Ideal.map_mul]

private lemma fittingIdeal_zero_coinvariant_ne_bot [Module O M] [IsScalarTower O O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    @TauCeti.fittingIdeal O
        (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) _ _ _
        (moduleFinite_quotSMulTop_X O) 0 ≠ ⊥ := by
  have _ : Module.Finite O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) :=
    moduleFinite_quotSMulTop_X O
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, hk, -⟩ := exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal
    (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)) hM
  have hmem_m : PowerSeries.C ϖ ∈ maximalIdeal O⟦X⟧ := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C]
    exact (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hmem_fitt : PowerSeries.C (ϖ ^ k) * f ∈ TauCeti.fittingIdeal O⟦X⟧ M 0 := hk <| by
    rw [map_pow]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hmem_m k)
      (hchar ▸ Ideal.mem_span_singleton_self f)
  have hev_mem : ϖ ^ k * PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ∈
      @TauCeti.fittingIdeal O
        (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) _ _ _
        (moduleFinite_quotSMulTop_X O) 0 := by
    rw [specializationFitting_eq u hu j 0]
    have h1 := Ideal.mem_map_of_mem (evalTwistHom O u hu j) hmem_fitt
    simpa [map_mul, evalTwistHom_C, evalTwistHom_apply] using h1
  intro hbot
  rw [hbot, Ideal.mem_bot] at hev_mem
  exact mul_ne_zero (pow_ne_zero k hϖ.ne_zero) hfj hev_mem

/-- **Exact length discrepancy formula at $\Gamma$**: whenever $(\sigma_{-j} f)(0) \ne 0$ for
$\mathrm{char}_\Lambda(M) = (f)$, the specialized Fitting ideal of $M_{\mathrm{pn}}$ is nonzero
and computes $\ell_{\mathcal{O}}(M(j)^\Gamma)$ exactly:
$\ell_{\mathcal{O}}(M(j)^\Gamma) =
\ell_{\mathcal{O}}(\mathcal{O} / \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}})))$
and $\ell_{\mathcal{O}}(M(j)_\Gamma) =
\ell_{\mathcal{O}}(\mathcal{O} / \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}}))) +
v_{\mathcal{O}}((\sigma_{-j} f)(0))$. -/
theorem length_torsionBy_X_tateTwist_eq [Module O M] [IsScalarTower O O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    let Ipn := (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map
      (evalTwistHom O u hu j)
    Ipn ≠ ⊥ ∧
      Module.length O (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) =
        Module.length O (O ⧸ Ipn) ∧
      Module.length O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
        Module.length O (O ⧸ Ipn) +
          IsDiscreteValuationRing.addVal O
            (PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)) := by
  dsimp only
  let Q := QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)
  let Ipn := (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map
    (evalTwistHom O u hu j)
  let cj := PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)
  have _ : Module.Finite O Q := moduleFinite_quotSMulTop_X O
  have hQ_fitt_ne : TauCeti.fittingIdeal O Q 0 ≠ ⊥ :=
    fittingIdeal_zero_coinvariant_ne_bot u hu j hM hchar hfj
  have hQ_tor : Module.IsTorsion O Q := fittingIdeal_zero_ne_bot_iff_isTorsion.mp hQ_fitt_ne
  have hQ_fitt_eq : TauCeti.fittingIdeal O Q 0 = Ipn * Ideal.span {cj} := by
    rw [fittingIdeal_zero_coinvariant_tateTwist_eq u hu j hM, hchar, Ideal.map_span,
      Set.image_singleton, evalTwistHom_apply]
  have hIpn_ne : Ipn ≠ ⊥ := by
    intro h0
    apply hQ_fitt_ne
    rw [hQ_fitt_eq, h0, Ideal.bot_mul]
  have hlen_Q_fitt : Module.length O Q = Module.length O (O ⧸ TauCeti.fittingIdeal O Q 0) :=
    (length_quotient_fittingIdeal_zero_dvr hQ_tor).symm
  have hlen_prod : Module.length O Q =
      Module.length O (O ⧸ Ipn) + IsDiscreteValuationRing.addVal O cj := by
    rw [hlen_Q_fitt, hQ_fitt_eq]
    exact length_quotient_ideal_mul_span_dvr hIpn_ne hfj
  have h_euler := eulerChar_length_enat_tateTwist_eq u hu j hM hchar hfj
  have hcj_fin : IsDiscreteValuationRing.addVal O cj ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hfj
  have hlen_tor := enat_add_right_cancel hcj_fin (h_euler.symm.trans hlen_prod)
  exact ⟨hIpn_ne, hlen_tor, hlen_prod⟩

/-- **Exact cardinality formula for $M(j)^\Gamma$ via $\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}})$**:
when $(\sigma_{-j} f)(0) \ne 0$,
$\# M(j)^\Gamma = \#(\mathcal{O} / \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}})))$.
-/
theorem natCard_torsionBy_X_tateTwist_eq (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) =
      Nat.card (O ⧸ (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map
        (evalTwistHom O u hu j)) := by
  let _ : Module O M := Module.compHom M (PowerSeries.C : O →+* O⟦X⟧)
  let _ : IsScalarTower O O⟦X⟧ M := ⟨fun r g m ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, mul_smul]; rfl⟩
  let T := Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)
  let Ipn := (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map
    (evalTwistHom O u hu j)
  obtain ⟨hIpn_ne, hlen_eq, -⟩ := length_torsionBy_X_tateTwist_eq u hu j hM hchar hfj
  have hIpn_tor : Module.IsTorsion O (O ⧸ Ipn) := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIpn_ne
    exact Ideal.isTorsion_quotient_of_mem ha (mem_nonZeroDivisors_of_ne_zero ha0)
  have hT_len_ne : Module.length O T ≠ ⊤ := by
    have h_eul := eulerChar_length_enat_tateTwist_eq u hu j hM hchar hfj
    have hQ_fitt_ne := fittingIdeal_zero_coinvariant_ne_bot u hu j hM hchar hfj
    have _ : Module.Finite O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) :=
      moduleFinite_quotSMulTop_X O
    have hQ_len := (fittingIdeal_zero_dvr_eq_pow_maximalIdeal
      (fittingIdeal_zero_ne_bot_iff_isTorsion.mp hQ_fitt_ne)).1
    intro htop
    rw [htop, top_add] at h_eul
    exact hQ_len h_eul
  obtain ⟨_, hT_tor⟩ := length_ne_top_iff_finite_and_isTorsion_dvr.mp hT_len_ne
  rw [natCard_eq_natCard_residueField_pow_length_dvr hT_tor,
    natCard_eq_natCard_residueField_pow_length_dvr hIpn_tor, hlen_eq]

variable [Finite (ResidueField O)]

/-- **Exact Fitting–coinvariant cardinality identity**:
$\# M(j)_\Gamma = \#(\mathcal{O} / \mathrm{Fitt}_0^{\mathcal{O}}(M(j)_\Gamma))$ whenever
$(\sigma_{-j} f)(0) \ne 0$. -/
theorem natCard_quotSMulTop_tateTwist_eq_natCard_quotient_fittingIdeal
    [Module O M] [IsScalarTower O O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
      Nat.card (O ⧸ @TauCeti.fittingIdeal O
        (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) _ _ _
        (moduleFinite_quotSMulTop_X O) 0) := by
  have _ : Module.Finite O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) :=
    moduleFinite_quotSMulTop_X O
  exact (natCard_quotient_fittingIdeal_zero_dvr (fittingIdeal_zero_ne_bot_iff_isTorsion.mp
    (fittingIdeal_zero_coinvariant_ne_bot u hu j hM hchar hfj))).2

/-- **Product discrepancy formula for $\#M(j)_\Gamma$**:
$\#M(j)_\Gamma =
\#(\mathcal{O} / \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}}))) \cdot
\#(\mathcal{O} / ((\sigma_{-j} f)(0)))$. -/
theorem natCard_quotSMulTop_tateTwist_eq_mul_natCard_quotient
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
      Nat.card (O ⧸ (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map
        (evalTwistHom O u hu j)) *
      Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)}) := by
  rw [natCard_quotSMulTop_tateTwist_eq u hu j hM hchar hfj,
    natCard_torsionBy_X_tateTwist_eq u hu j hM hchar hfj]

end CoinvTower

end DiscrepancyTheory

/-- **$p$-adic norm discrepancy formula over $\mathbb{Z}_p$**:
$\#M(j)_\Gamma =
\#(\mathbb{Z}_p / \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M_{\mathrm{pn}}))) \cdot
|(\sigma_{-j} f)(0)|_p^{-1}$ in $\mathbb{R}$. -/
theorem padicInt_natCard_quotSMulTop_tateTwist_eq_mul_inv_norm (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) (j : ℤ) {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M)
    {f : ℤ_[p]⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) f) ≠ 0) :
    (Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) : ℝ) =
      (Nat.card (ℤ_[p] ⧸ (TauCeti.fittingIdeal ℤ_[p]⟦X⟧
        (pseudoNullSubmodule ℤ_[p]⟦X⟧ M) 0).map (evalTwistHom ℤ_[p] u hu j)) : ℝ) *
      ‖PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) f)‖⁻¹ := by
  have hcard := congrArg ((↑) : ℕ → ℝ)
    (natCard_quotSMulTop_tateTwist_eq_mul_natCard_quotient u hu j hM hchar hfj)
  have hinv : (Nat.card (ℤ_[p] ⧸ Ideal.span
      {PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) f)}) : ℝ) =
      ‖PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) f)‖⁻¹ := by
    rw [PadicInt.natCard_quotient_span hfj, PadicInt.norm_eq_zpow_neg_valuation hfj,
      ← zpow_neg, neg_neg, zpow_natCast, Nat.cast_pow]
  rw [Nat.cast_mul, hinv] at hcard
  exact hcard

/-! ### 2. Level-`n` (`Γ_n`, `ω_{p,n}`) Pseudo-Null-Free Vanishing and Boundary Ratio -/

section LevelBoundaryRatio

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

/-- **Vanishing of finite level-$n$ twisted invariants for pseudo-null-free modules**: if
$M$ is pseudo-null-free and finitely generated torsion over $O\llbracket X \rrbracket$, and
$\mathrm{N}(\pi_n(\sigma_{-j} f)) \ne 0$, then $M(j)[\omega_{p,n}] = 0$. -/
theorem torsionBy_omegaSeries_tateTwist_eq_bot_of_pseudoNullFree (p : ℕ) [Fact p.Prime]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    [PseudoNullFree O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (n : ℕ)
    (hnorm : Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
      (tateTwistAlgEquiv O u hu (-j) f)) ≠ 0) :
    Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n) = ⊥ := by
  have hfin : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) :=
    (finite_coinvariant_and_invariant_tateTwist_level_iff u hu j p hp hM hchar n).1.mpr hnorm
  have hpnf : PseudoNullFree O⟦X⟧ (TateTwist O u hu j M) :=
    (pseudoNullFree_tateTwist_iff O u hu j M).mpr inferInstance
  exact (pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mp hpnf) _ hfin

/-- **Exact level-$n$ coinvariant cardinality for pseudo-null-free modules**: under
`PseudoNullFree O⟦X⟧ M` and $\mathrm{N}(\pi_n(\sigma_{-j} f)) \ne 0$,
$\#(M(j)/\omega_{p,n} M(j)) = \#(\mathcal{O}/(\mathrm{N}(\pi_n(\sigma_{-j} f))))$. -/
theorem natCard_quotSMulTop_tateTwist_level_eq_of_pseudoNullFree (p : ℕ) [Fact p.Prime]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    [PseudoNullFree O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (n : ℕ)
    (hnorm : Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
      (tateTwistAlgEquiv O u hu (-j) f)) ≠ 0) :
    Nat.card (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) =
      Nat.card (O ⧸ Ideal.span {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
        (tateTwistAlgEquiv O u hu (-j) f))}) := by
  have hfin : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) :=
    (finite_coinvariant_and_invariant_tateTwist_level_iff u hu j p hp hM hchar n).1.mpr hnorm
  have hbot := torsionBy_omegaSeries_tateTwist_eq_bot_of_pseudoNullFree u hu j p hp hM hchar n hnorm
  have : Subsingleton (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) :=
    Submodule.subsingleton_iff_eq_bot.mpr hbot
  have hcard1 :
      Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) = 1 :=
    Nat.card_unique
  have hdiv := (natCard_quotSMulTop_tateTwist_level_div_natCard_torsionBy_eq
    u hu j p hp hM hchar n hfin).2
  rw [hcard1, Nat.cast_one, div_one] at hdiv
  exact Nat.cast_injective (R := ℚ) hdiv

/-- **Pseudo-null invariance identification at finite level $n$**: whenever
$M(j)[\omega_{p,n}]$ is finite, $(M / M_{\mathrm{pn}})(j)[\omega_{p,n}] = 0$ and the canonical
inclusion induces a $\Lambda$-linear isomorphism
$M_{\mathrm{pn}}(j)[\omega_{p,n}] \simeq_\Lambda M(j)[\omega_{p,n}]$. -/
theorem torsionBy_omegaSeries_tateTwist_pseudoNullSubmodule_equiv (p : ℕ)
    [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M] (n : ℕ)
    (hfin : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n))) :
    Submodule.torsionBy O⟦X⟧
        (TateTwist O u hu j (M ⧸ pseudoNullSubmodule O⟦X⟧ M)) (omegaSeries p O n) = ⊥ ∧
      ∃ e : Submodule.torsionBy O⟦X⟧
          (TateTwist O u hu j (pseudoNullSubmodule O⟦X⟧ M)) (omegaSeries p O n) ≃ₗ[O⟦X⟧]
          Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n),
        ∀ x, (e x : TateTwist O u hu j M) =
          TateTwist.map O u hu j (pseudoNullSubmodule O⟦X⟧ M).subtype x.1 := by
  let P := pseudoNullSubmodule O⟦X⟧ M
  let Q := M ⧸ P
  let ω := omegaSeries p O n
  let ι : TateTwist O u hu j P →ₗ[O⟦X⟧] TateTwist O u hu j M :=
    TateTwist.map O u hu j P.subtype
  let π : TateTwist O u hu j M →ₗ[O⟦X⟧] TateTwist O u hu j Q :=
    TateTwist.map O u hu j P.mkQ
  have hι : Function.Injective ι := TateTwist.map_injective O u hu j P.subtype_injective
  have hπ : Function.Surjective π := TateTwist.map_surjective O u hu j P.mkQ_surjective
  have hιπ : Function.Exact ι π := TateTwist.map_exact O u hu j (LinearMap.exact_subtype_mkQ P)
  have hP_fin : Finite (TateTwist O u hu j P) := by
    have : Finite P :=
      finite_pseudoNullSubmodule
        (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O))
    exact Finite.of_equiv P (toTateTwist O u hu j).toEquiv
  let TQ := Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j Q) ω
  let TM := Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) ω
  let lift : TQ → TateTwist O u hu j M := fun q ↦ Classical.choose (hπ q.1)
  have hlift : ∀ q : TQ, π (lift q) = q.1 := fun q ↦ Classical.choose_spec (hπ q.1)
  have hlift_mem : ∀ q : TQ, ∃ p₀ : TateTwist O u hu j P, ι p₀ = ω • lift q := fun q ↦
    (hιπ (ω • lift q)).mp (by
      rw [map_smul, hlift, (Submodule.mem_torsionBy_iff ω q.1).mp q.2])
  let err : TQ → TateTwist O u hu j P := fun q ↦ Classical.choose (hlift_mem q)
  have herr : ∀ q : TQ, ι (err q) = ω • lift q := fun q ↦ Classical.choose_spec (hlift_mem q)
  have hTQ_fin : Finite TQ := by
    have huniv : (Set.univ : Set TQ) = ⋃ p₀ : TateTwist O u hu j P, {q : TQ | err q = p₀} := by
      ext q
      simp
    have hfib : ∀ p₀ : TateTwist O u hu j P, ({q : TQ | err q = p₀}).Finite := by
      intro p₀
      by_cases hp₀ : ({q : TQ | err q = p₀}).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hp₀
        let g : ↥{q : TQ | err q = p₀} → TM := fun ⟨q, hq⟩ ↦
          ⟨lift q - lift q₀, by
            rw [Submodule.mem_torsionBy_iff, smul_sub, ← herr q, ← herr q₀, hq, hq₀, sub_self]⟩
        have hg : Function.Injective g := by
          intro ⟨q₁, _⟩ ⟨q₂, _⟩ h12
          have hsub : lift q₁ - lift q₀ = lift q₂ - lift q₀ := congrArg Subtype.val h12
          have hqeq : lift q₁ = lift q₂ := sub_left_inj.mp hsub
          have hval : q₁.1 = q₂.1 := by rw [← hlift q₁, ← hlift q₂, hqeq]
          exact Subtype.ext (Subtype.ext hval)
        have : Finite ↥{q : TQ | err q = p₀} := Finite.of_injective g hg
        exact Set.toFinite _
      · rw [Set.not_nonempty_iff_eq_empty.mp hp₀]
        exact Set.finite_empty
    rw [← Set.finite_univ_iff, huniv]
    exact Set.finite_iUnion hfib
  have hQ_pnf : PseudoNullFree O⟦X⟧ (TateTwist O u hu j Q) :=
    (pseudoNullFree_tateTwist_iff O u hu j Q).mpr
      (inferInstance : PseudoNullFree O⟦X⟧ (M ⧸ pseudoNullSubmodule O⟦X⟧ M))
  have hQ_bot : Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j Q) ω = ⊥ :=
    (pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mp hQ_pnf) _ hTQ_fin
  refine ⟨hQ_bot, ?_⟩
  let φ : Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j P) ω →ₗ[O⟦X⟧]
      Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) ω :=
    TauCeti.torsionByMap ω ι
  have hφ_inj : Function.Injective φ := TauCeti.injective_torsionByMap hι
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hπy : π y.1 ∈ Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j Q) ω := by
      rw [Submodule.mem_torsionBy_iff, ← map_smul, (Submodule.mem_torsionBy_iff ω y.1).mp y.2,
        map_zero]
    rw [hQ_bot, Submodule.mem_bot] at hπy
    obtain ⟨x, hx⟩ := (hιπ y.1).mp hπy
    have hx_tor : x ∈ Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j P) ω := by
      rw [Submodule.mem_torsionBy_iff]
      apply hι
      rw [map_smul, hx, map_zero, (Submodule.mem_torsionBy_iff ω y.1).mp y.2]
    exact ⟨⟨x, hx_tor⟩,
      Subtype.ext ((TauCeti.coe_torsionByMap_apply ω ι ⟨x, hx_tor⟩).trans hx)⟩
  refine ⟨LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, fun x ↦ ?_⟩
  exact TauCeti.coe_torsionByMap_apply ω ι x

/-- **Level-$n$ coinvariant order up to explicit pseudo-null boundary ratio**: whenever
$M(j)[\omega_{p,n}]$ is finite,
$\#(M(j)/\omega_{p,n} M(j)) = \# M_{\mathrm{pn}}(j)[\omega_{p,n}] \cdot
\#(\mathcal{O}/(\mathrm{N}(\pi_n(\sigma_{-j} f))))$. -/
theorem natCard_quotSMulTop_tateTwist_level_eq_boundary_mul (p : ℕ) [Fact p.Prime]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (n : ℕ)
    (hfin : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n))) :
    Nat.card (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) =
      Nat.card (Submodule.torsionBy O⟦X⟧
        (TateTwist O u hu j (pseudoNullSubmodule O⟦X⟧ M)) (omegaSeries p O n)) *
      Nat.card (O ⧸ Ideal.span {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
        (tateTwistAlgEquiv O u hu (-j) f))}) := by
  obtain ⟨-, e, -⟩ :=
    torsionBy_omegaSeries_tateTwist_pseudoNullSubmodule_equiv u hu j p n hfin
  have hdiv := (natCard_quotSMulTop_tateTwist_level_div_natCard_torsionBy_eq
    u hu j p hp hM hchar n hfin).2
  have hpos : (Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M)
      (omegaSeries p O n)) : ℚ) ≠ 0 := by
    have := hfin
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : Nat.card (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) =
      Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) *
      Nat.card (O ⧸ Ideal.span {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
        (tateTwistAlgEquiv O u hu (-j) f))}) :=
    Nat.cast_injective (R := ℚ) (by rw [Nat.cast_mul, ← hdiv, mul_div_cancel₀ _ hpos])
  rwa [Nat.card_congr e.toEquiv]

end LevelBoundaryRatio

/-- **$p$-adic norm level-$n$ coinvariant formula over $\mathbb{Z}_p$**: whenever
$M(j)[\omega_{p,n}]$ is finite,
$\#(M(j)/\omega_{p,n} M(j)) = \# M_{\mathrm{pn}}(j)[\omega_{p,n}] \cdot
|\mathrm{N}(\pi_n(\sigma_{-j} f))|_p^{-1}$. -/
theorem padicInt_natCard_quotSMulTop_tateTwist_level_eq_boundary_mul (p : ℕ) [Fact p.Prime]
    (u : ℤ_[p]ˣ) (hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) (n : ℕ)
    (hfin : Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
      (omegaSeries p ℤ_[p] n))) :
    (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M)) : ℝ) =
      (Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧
        (TateTwist ℤ_[p] u hu j (pseudoNullSubmodule ℤ_[p]⟦X⟧ M))
        (omegaSeries p ℤ_[p] n)) : ℝ) *
      ‖Algebra.norm ℤ_[p] (TauCeti.Iwasawa.levelCoordinate
        ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))) n
        (tateTwistAlgEquiv ℤ_[p] u hu (-j) f))‖⁻¹ := by
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
    (mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
  have hnorm : Algebra.norm ℤ_[p] (TauCeti.Iwasawa.levelCoordinate hp n
      (tateTwistAlgEquiv ℤ_[p] u hu (-j) f)) ≠ 0 :=
    (finite_coinvariant_and_invariant_tateTwist_level_iff u hu j p hp hM hchar n).1.mp hfin
  have hcard := congrArg ((↑) : ℕ → ℝ)
    (natCard_quotSMulTop_tateTwist_level_eq_boundary_mul u hu j p hp hM hchar n hfin)
  rw [Nat.cast_mul, PadicInt.natCard_quotient_span hnorm] at hcard
  rw [hcard, PadicInt.norm_eq_zpow_neg_valuation hnorm, ← zpow_neg, neg_neg, zpow_natCast,
    Nat.cast_pow]

/-! ### 3. Mandatory Non-Vacuity Discrepancy and Level-`n` Witnesses over `ℤ_[p]⟦X⟧` -/

section PadicWitnesses

/-- For every prime $p$, the principal unit $u = 1 + p \in \mathbb{Z}_p^\times$ satisfies
$u - 1 \in \mathfrak{m}_{\mathbb{Z}_p}$ and has infinite order ($u^n \ne 1$ for all $n > 0$). -/
theorem padicInt_one_add_p_infinite_order (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 1) (v := 1 + (p : ℤ_[p]))
      (by decide) ⟨1, by simp⟩ : ℤ_[p]ˣ)
    ((u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) ∧ (∀ n : ℕ, 0 < n → u ^ n ≠ 1) := by
  intro u
  have hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := by
    rw [TauCeti.coe_unitsPrincipalMk, add_sub_cancel_left, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  refine ⟨hu, fun n hn hpow ↦ ?_⟩
  have hval : ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by rw [hpow, Units.val_one]
  rw [Units.val_pow_eq_pow_val, TauCeti.coe_unitsPrincipalMk] at hval
  have hnat : ((1 + p) ^ n : ℕ) = 1 := Nat.cast_injective (R := ℤ_[p]) (by simpa using hval)
  have hgt : 1 < (1 + p) ^ n := one_lt_pow₀ (by have := (Fact.out : p.Prime).two_le; omega) hn.ne'
  omega

private lemma padicInt_quotient_p_X_card (p : ℕ) [Fact p.Prime] :
    Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}) = p := by
  have h_eq := Ideal.quotEquivOfEq
    (TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (R := ℤ_[p]) PadicInt.irreducible_p).symm
  have hres : (ℤ_[p]⟦X⟧ ⧸ maximalIdeal ℤ_[p]⟦X⟧) ≃ (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
    { toFun := Ideal.Quotient.lift _ ((Ideal.Quotient.mk (maximalIdeal ℤ_[p])).comp
        PowerSeries.constantCoeff) fun _ hx ↦ by simpa [Ideal.Quotient.eq_zero_iff_mem,
          TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff] using hx
      invFun := Ideal.Quotient.lift _ ((Ideal.Quotient.mk (maximalIdeal ℤ_[p]⟦X⟧)).comp
        PowerSeries.C) fun _ hr ↦ by simpa [Ideal.Quotient.eq_zero_iff_mem,
          TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff] using hr
      left_inv q := by obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q; simp [Ideal.Quotient.eq,
        TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, zero_mem]
      right_inv r := by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; simp }
  exact (Nat.card_congr (h_eq.toEquiv.trans hres)).trans (PadicInt.card_residueField p)

private lemma padicInt_zpow_sub_sq_eq (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (j : ℤ) :
    (((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1) - ((u : ℤ_[p]) ^ 2 - 1) =
      -((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) * (((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  have hmul : ((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) * ((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) =
      (u : ℤ_[p]) ^ 2 := by
    rw [← Units.val_mul, ← zpow_add, show -j + (j + 2) = ((2 : ℕ) : ℤ) by ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [neg_mul, mul_sub, mul_one, hmul]
  ring

private lemma padicInt_span_evalTwist_p_X (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) (j : ℤ) :
    (Ideal.span {PowerSeries.C (p : ℤ_[p]), (PowerSeries.X : ℤ_[p]⟦X⟧)}).map
        (evalTwistHom ℤ_[p] u hu j) = Ideal.span {(p : ℤ_[p])} := by
  rw [Ideal.map_span, Set.image_pair, evalTwistHom_C, evalTwistHom_X]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span rfl
    · rw [← PadicInt.maximalIdeal_eq_span_p]
      exact principalUnit_zpow_sub_one_mem_maximalIdeal hu (-j)
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

private lemma smul_idealQuotMk_zero_of_mem {R : Type*} [CommRing R] {I : Ideal R} {r : R}
    (hr : r ∈ I) (q : R ⧸ I) : r • q = 0 :=
  Quotient.inductionOn q fun x ↦ by
    change Ideal.Quotient.mk I (r * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right x I hr)

/-- **Mandatory discrepancy witness over $\mathbb{Z}_p\llbracket X \rrbracket$**: for every
prime $p$, $u = 1 + p \in \mathbb{Z}_p^\times$, and
$M = \Lambda / (X - (u^2 - 1)) \times \Lambda / (p, X)$:
1. $M$ is nontrivial and torsion with $\mathrm{char}_\Lambda(M) = (X - (u^2 - 1))$,
   $\# M_{\mathrm{pn}} = p$, and $\mathrm{Fitt}_0^\Lambda(M) = (p, X) \cdot (X - (u^2 - 1))$;
2. Both $M(j)_\Gamma$ and $M(j)^\Gamma$ are finite if and only if $j \ne -2$;
3. For every $j \in \mathbb{Z}$, $\mathrm{Fitt}_0^{\mathbb{Z}_p}(M(j)_\Gamma) =
   \mathrm{ev}_{u,j}(\mathrm{Fitt}_0^\Lambda(M)) = (p (u^{j+2} - 1))$;
4. For every $j \ne -2$, $\# M(j)^\Gamma = p$,
   $\# M(j)_\Gamma = p \cdot |u^{j+2} - 1|_p^{-1} =
   \#(\mathbb{Z}_p / \mathrm{Fitt}_0^{\mathbb{Z}_p}(M(j)_\Gamma))$ (exhibiting the exact factor-$p$
   jump), and the Herbrand ratio cancels $\mathbb{Z}/p\mathbb{Z}$ cleanly:
   $\# M(j)_\Gamma / \# M(j)^\Gamma = |u^{j+2} - 1|_p^{-1}$. -/
theorem padicInt_coinvariantDiscrepancy_witness (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 1) (v := 1 + (p : ℤ_[p]))
      (by decide) ⟨1, by simp⟩ : ℤ_[p]ˣ)
    let hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] :=
      (padicInt_one_add_p_infinite_order p).1
    let P : ℤ_[p][X] := Polynomial.X - Polynomial.C ((u : ℤ_[p]) ^ 2 - 1)
    let M : Type := (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}) ×
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X})
    Nontrivial M ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {(P : ℤ_[p]⟦X⟧)} ∧
      Nat.card (pseudoNullSubmodule ℤ_[p]⟦X⟧ M) = p ∧
      TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0 =
        Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X} * Ideal.span {(P : ℤ_[p]⟦X⟧)} ∧
      (∀ j : ℤ,
        Finite (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) ↔ j ≠ -2) ∧
      (∀ j : ℤ,
        Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
          (PowerSeries.X : ℤ_[p]⟦X⟧)) ↔ j ≠ -2) ∧
      (∀ j : ℤ,
        @TauCeti.fittingIdeal ℤ_[p]
            (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) _ _ _
            (moduleFinite_quotSMulTop_X ℤ_[p]) 0 =
          (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0).map (evalTwistHom ℤ_[p] u hu j) ∧
        (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0).map (evalTwistHom ℤ_[p] u hu j) =
          Ideal.span {(p : ℤ_[p]) * (((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1)}) ∧
      (∀ j : ℤ, j ≠ -2 →
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
          (PowerSeries.X : ℤ_[p]⟦X⟧)) = p ∧
        (Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) : ℝ) =
          (p : ℝ) * ‖((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖⁻¹ ∧
        Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) =
          Nat.card (ℤ_[p] ⧸ @TauCeti.fittingIdeal ℤ_[p]
            (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) _ _ _
            (moduleFinite_quotSMulTop_X ℤ_[p]) 0) ∧
        (Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) : ℝ) /
            Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
              (PowerSeries.X : ℤ_[p]⟦X⟧)) =
          ‖((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖⁻¹) := by
  intro u hu P M
  let A := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}
  let B := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
  have hu_inf := (padicInt_one_add_p_infinite_order p).2
  have hB_card : Nat.card B = p := padicInt_quotient_p_X_card p
  have hB_fin : Finite B := Nat.finite_of_card_ne_zero (hB_card ▸ (Fact.out : p.Prime).ne_zero)
  have hB_pn : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ B :=
    (isPseudoNull_iff_finite_powerSeries).mpr hB_fin
  have hP_monic : P.Monic := Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hP_dist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, hP_monic⟩
    rw [hP_deg] at hk
    obtain rfl : k = 0 := by omega
    have hz : ((u : ℤ_[p]) ^ 2 - 1) ∈ maximalIdeal ℤ_[p] := by
      simpa [zpow_two] using principalUnit_zpow_sub_one_mem_maximalIdeal hu 2
    rw [show P.coeff 0 = -((u : ℤ_[p]) ^ 2 - 1) by
      change (Polynomial.X - Polynomial.C ((u : ℤ_[p]) ^ 2 - 1)).coeff 0 = _
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]]
    exact neg_mem hz
  have hP_irr : Irreducible P := Polynomial.irreducible_X_sub_C _
  have hP_prime : Prime (P : ℤ_[p]⟦X⟧) := hP_dist.prime_coe_iff.mpr hP_irr.prime
  have hP_ne : (P : ℤ_[p]⟦X⟧) ≠ 0 := hP_prime.ne_zero
  have hA_nt : Nontrivial A := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
    exact hP_prime.not_isUnit
  have hA_pnf : PseudoNullFree ℤ_[p]⟦X⟧ A := by
    have h1 := pseudoNullFree_quotient_span_prime_pow hP_prime 1
    rwa [pow_one] at h1
  have hA_tor : Module.IsTorsion ℤ_[p]⟦X⟧ A :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hP_ne)
  have hB_tor : Module.IsTorsion ℤ_[p]⟦X⟧ B := hB_pn.isTorsion
  have hM_tor : Module.IsTorsion ℤ_[p]⟦X⟧ M := fun ⟨a, b⟩ ↦ by
    obtain ⟨⟨x₂, hx₂⟩, h₂⟩ := @hB_tor b
    have h₂' : x₂ • b = 0 := h₂
    refine ⟨⟨(P : ℤ_[p]⟦X⟧) * x₂,
        mul_mem (mem_nonZeroDivisors_of_ne_zero hP_ne) hx₂⟩, Prod.ext ?_ ?_⟩
    · change ((P : ℤ_[p]⟦X⟧) * x₂) • a = 0
      rw [mul_comm, mul_smul, smul_idealQuotMk_zero_of_mem (Ideal.mem_span_singleton_self _) a,
        smul_zero]
    · change ((P : ℤ_[p]⟦X⟧) * x₂) • b = 0
      rw [mul_smul, h₂', smul_zero]
  have hM_char : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {(P : ℤ_[p]⟦X⟧)} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM_tor
        (LinearMap.exact_iff.mpr (LinearMap.ker_fst _ A B)) LinearMap.inr_injective
        LinearMap.fst_surjective,
      hB_pn.charIdeal_eq_top, TauCeti.Iwasawa.charIdeal_quotient_span_singleton hP_ne,
      Ideal.top_mul]
  have hM_pn : pseudoNullSubmodule ℤ_[p]⟦X⟧ M =
      (⊥ : Submodule ℤ_[p]⟦X⟧ A).prod (⊤ : Submodule ℤ_[p]⟦X⟧ B) := by
    rw [pseudoNullSubmodule_prod, @pseudoNullSubmodule_eq_bot _ _ A _ _ hA_pnf,
      isPseudoNull_iff_pseudoNullSubmodule_eq_top.mp hB_pn]
  let ePN : pseudoNullSubmodule ℤ_[p]⟦X⟧ M ≃ₗ[ℤ_[p]⟦X⟧] B :=
    { toFun x := x.1.2
      invFun b := ⟨(0, b), hM_pn.symm ▸ ⟨Submodule.zero_mem _, Submodule.mem_top⟩⟩
      left_inv x := by
        have hx2 : x.1 ∈ (⊥ : Submodule ℤ_[p]⟦X⟧ A).prod (⊤ : Submodule ℤ_[p]⟦X⟧ B) :=
          hM_pn ▸ x.2
        exact Subtype.ext <| Prod.ext ((Submodule.mem_bot _).mp hx2.1).symm rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hPN_card : Nat.card (pseudoNullSubmodule ℤ_[p]⟦X⟧ M) = p :=
    (Nat.card_congr ePN.toEquiv).trans hB_card
  have hM_fitt : TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0 =
      Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X} * Ideal.span {(P : ℤ_[p]⟦X⟧)} := by
    rw [TauCeti.fittingIdeal_prod_zero, TauCeti.fittingIdeal_quotient_zero,
      TauCeti.fittingIdeal_quotient_zero, mul_comm]
  have hev_P (j : ℤ) :
      evalTwistHom ℤ_[p] u hu j (P : ℤ_[p]⟦X⟧) =
        -((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) * (((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    rw [evalTwistHom_coe_poly]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact padicInt_zpow_sub_sq_eq p u j
  have hne_iff (j : ℤ) :
      evalTwistHom ℤ_[p] u hu j (P : ℤ_[p]⟦X⟧) ≠ 0 ↔ j ≠ -2 := by
    rw [hev_P j, mul_ne_zero_iff, neg_ne_zero]
    refine ⟨fun ⟨_, h2⟩ hj ↦ h2 (by subst hj; simp), fun hj ↦ ⟨Units.ne_zero _, fun h0 ↦ ?_⟩⟩
    have hu_pow : u ^ (j + 2) = 1 := Units.ext (sub_eq_zero.mp h0)
    rcases Int.lt_trichotomy (j + 2) 0 with h | h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr h.le)
      exact hu_inf n (by omega) (by rw [← zpow_natCast, ← hn, zpow_neg, hu_pow, inv_one])
    · exact hj (by omega)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.le
      exact hu_inf n (by omega) (by rwa [hn, zpow_natCast] at hu_pow)
  have hfit_spec (j : ℤ) :
      @TauCeti.fittingIdeal ℤ_[p]
          (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) _ _ _
          (moduleFinite_quotSMulTop_X ℤ_[p]) 0 =
        (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0).map (evalTwistHom ℤ_[p] u hu j) ∧
      (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0).map (evalTwistHom ℤ_[p] u hu j) =
        Ideal.span {(p : ℤ_[p]) * (((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1)} := by
    refine ⟨specializationFitting_eq u hu j 0, ?_⟩
    rw [hM_fitt, Ideal.map_mul, padicInt_span_evalTwist_p_X, Ideal.map_span, Set.image_singleton,
      hev_P j]
    have hu_unit : IsUnit (-((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p])) := (Units.isUnit _).neg
    rw [Ideal.span_singleton_mul_left_unit hu_unit, Ideal.span_singleton_mul_span_singleton]
  have h_inf_neg2 :
      Infinite (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu (-2) M)) ∧
      Infinite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu (-2) M)
        (PowerSeries.X : ℤ_[p]⟦X⟧)) := by
    have hA_inf : Infinite A := by
      let evA : A →+* ℤ_[p] := Ideal.Quotient.lift _ (evalTwistHom ℤ_[p] u hu (-2)) fun x hx ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [map_mul, (not_ne_iff.mp ((hne_iff (-2)).not.mpr (not_not.mpr rfl))), zero_mul]
      have hevA_surj : Function.Surjective evA := fun r ↦
        ⟨Ideal.Quotient.mk _ (PowerSeries.C r), by
          change evalTwistHom ℤ_[p] u hu (-2) (PowerSeries.C r) = r
          exact evalTwistHom_C r⟩
      have : Infinite ℤ_[p] := TauCeti.IsDiscreteValuationRing.infinite
      exact Infinite.of_surjective evA hevA_surj
    have hM_inf : Infinite (TateTwist ℤ_[p] u hu (-2) M) :=
      Infinite.of_injective (fun a : A ↦ toTateTwist ℤ_[p] u hu (-2) (a, (0 : B))) fun _ _ h ↦ by
        have h' := congrArg (fun z ↦ (TateTwist.ofTateTwist z).1) h
        simpa using h'
    have hP_coe : (P : ℤ_[p]⟦X⟧) = 1 + PowerSeries.X - PowerSeries.C ((u : ℤ_[p]) ^ 2) := by
      change ((Polynomial.X - Polynomial.C ((u : ℤ_[p]) ^ 2 - 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) = _
      simp only [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_sub, map_one,
        Polynomial.coe_one]
      ring
    have hσX_mem_B : tateTwistAlgEquiv ℤ_[p] u hu (-2) PowerSeries.X ∈
        Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X} := by
      rw [← TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p,
        tateTwistAlgEquiv_mem_maximalIdeal_iff]
      exact TauCeti.PowerSeries.X_mem_maximalIdeal
    have hX_zero (x : TateTwist ℤ_[p] u hu (-2) M) : (PowerSeries.X : ℤ_[p]⟦X⟧) • x = 0 := by
      apply TateTwist.ext
      rw [ofTateTwist_smul, ofTateTwist_zero]
      refine Prod.ext ?_ (smul_idealQuotMk_zero_of_mem hσX_mem_B _)
      change (tateTwistAlgEquiv ℤ_[p] u hu (-2) PowerSeries.X) • x.ofTateTwist.1 = 0
      rw [tateTwistAlgEquiv_X_eq_mul_sub, neg_neg, show (u ^ (2 : ℤ) : ℤ_[p]ˣ) = u ^ 2 from rfl,
        Units.val_pow_eq_pow_val, ← hP_coe, mul_smul,
        smul_idealQuotMk_zero_of_mem (Ideal.mem_span_singleton_self _) _, smul_zero]
    have hbot : (PowerSeries.X : ℤ_[p]⟦X⟧) •
        (⊤ : Submodule ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu (-2) M)) = ⊥ :=
      eq_bot_iff.mpr fun _ ⟨y, _, hy⟩ ↦ hy ▸ hX_zero y
    have htop : Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu (-2) M)
        (PowerSeries.X : ℤ_[p]⟦X⟧) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsionBy_iff _ _).mpr (hX_zero x)
    exact ⟨Equiv.infinite_iff (Submodule.quotEquivOfEqBot _ hbot).toEquiv |>.mpr hM_inf,
      Equiv.infinite_iff (Submodule.topEquiv.symm.trans
        (LinearEquiv.ofEq _ _ htop.symm)).toEquiv |>.mp hM_inf⟩
  have hfin_coinv (j : ℤ) :
      Finite (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) ↔ j ≠ -2 := by
    refine ⟨fun hfin hj ↦ ?_, fun hj ↦ ?_⟩
    · subst hj
      exact not_finite_iff_infinite.mpr h_inf_neg2.1 hfin
    · exact (finite_coinvariant_and_invariant_tateTwist u hu j hM_tor hM_char
        ((evalTwistHom_apply (P : ℤ_[p]⟦X⟧)).symm.trans_ne ((hne_iff j).mpr hj))).1
  have hfin_inv (j : ℤ) :
      Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
        (PowerSeries.X : ℤ_[p]⟦X⟧)) ↔ j ≠ -2 := by
    refine ⟨fun hfin hj ↦ ?_, fun hj ↦ ?_⟩
    · subst hj
      exact not_finite_iff_infinite.mpr h_inf_neg2.2 hfin
    · exact (finite_coinvariant_and_invariant_tateTwist u hu j hM_tor hM_char
        ((evalTwistHom_apply (P : ℤ_[p]⟦X⟧)).symm.trans_ne ((hne_iff j).mpr hj))).2.1
  refine ⟨inferInstance, hM_tor, hM_char, hPN_card, hM_fitt, hfin_coinv, hfin_inv, hfit_spec,
    fun j hj ↦ ?_⟩
  have hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) (P : ℤ_[p]⟦X⟧)) ≠ 0 :=
    (evalTwistHom_apply (P : ℤ_[p]⟦X⟧)).symm.trans_ne ((hne_iff j).mpr hj)
  have hnorm_eq : ‖PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) (P : ℤ_[p]⟦X⟧))‖ =
      ‖((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ := by
    rw [← evalTwistHom_apply (P : ℤ_[p]⟦X⟧), hev_P j, norm_mul, norm_neg,
      PadicInt.norm_units, one_mul]
  have hIpn_card : Nat.card (ℤ_[p] ⧸ (TauCeti.fittingIdeal ℤ_[p]⟦X⟧
      (pseudoNullSubmodule ℤ_[p]⟦X⟧ M) 0).map (evalTwistHom ℤ_[p] u hu j)) = p := by
    rw [TauCeti.fittingIdeal_congr ePN 0, TauCeti.fittingIdeal_quotient_zero,
      padicInt_span_evalTwist_p_X,
      PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      PadicInt.valuation_p, pow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (natCard_torsionBy_X_tateTwist_eq u hu j hM_tor hM_char hfj).trans hIpn_card
  · have h := padicInt_natCard_quotSMulTop_tateTwist_eq_mul_inv_norm p u hu j hM_tor hM_char hfj
    rwa [hIpn_card, hnorm_eq] at h
  · exact natCard_quotSMulTop_tateTwist_eq_natCard_quotient_fittingIdeal
      u hu j hM_tor hM_char hfj
  · have h := padicInt_herbrandRatio_tateTwist_eq p u hu j hM_tor hM_char hfj
    rwa [hnorm_eq] at h

/-- **Concrete level-$n$ ($\Gamma_n$, $\omega_{p,n}$) witness over $\mathbb{Z}_p\llbracket X
\rrbracket$**: for every prime $p$, $u = 1 + p \in \mathbb{Z}_p^\times$, and
$M_0 = \Lambda / (p) \times \Lambda / (p, X)$, for every twist $j \in \mathbb{Z}$ and every
level $n \in \mathbb{N}$:
1. Both $M_0(j)[\omega_{p,n}]$ and $M_0(j)/\omega_{p,n} M_0(j)$ are finite;
2. The boundary invariant factor is $\# M_0(j)[\omega_{p,n}] = p$;
3. $\#(M_0(j)/\omega_{p,n} M_0(j)) = p \cdot p^{p^n}$; and
4. The level-$n$ Herbrand ratio equals $p^{p^n} = |p^{p^n}|_p^{-1}$. -/
theorem padicInt_level_coinvariant_witness (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 1) (v := 1 + (p : ℤ_[p]))
      (by decide) ⟨1, by simp⟩ : ℤ_[p]ˣ)
    let hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] :=
      (padicInt_one_add_p_infinite_order p).1
    let M₀ : Type := (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}) ×
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X})
    Nontrivial M₀ ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ M₀ ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₀ = Ideal.span {PowerSeries.C (p : ℤ_[p])} ∧
      (∀ (j : ℤ) (n : ℕ),
        Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M₀)
          (omegaSeries p ℤ_[p] n)) ∧
        Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M₀)) ∧
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M₀)
          (omegaSeries p ℤ_[p] n)) = p ∧
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M₀)) =
          p * p ^ (p ^ n) ∧
        (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M₀)) : ℝ) /
            Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M₀)
              (omegaSeries p ℤ_[p] n)) =
          ‖(p : ℤ_[p]) ^ (p ^ n)‖⁻¹) := by
  intro u hu M₀
  let A := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}
  let B := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
    (mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hCp_ne : PowerSeries.C (p : ℤ_[p]) ≠ 0 :=
    (map_ne_zero_iff _ PowerSeries.C_injective).mpr hp_ne
  have hB_card : Nat.card B = p := padicInt_quotient_p_X_card p
  have hB_fin : Finite B := Nat.finite_of_card_ne_zero (hB_card ▸ (Fact.out : p.Prime).ne_zero)
  have hB_pn : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ B :=
    (isPseudoNull_iff_finite_powerSeries).mpr hB_fin
  have hA_nt : Nontrivial A := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
      PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
    exact PadicInt.irreducible_p.not_isUnit
  have hA_pnf : PseudoNullFree ℤ_[p]⟦X⟧ A := by
    have hCp_prime : Prime (PowerSeries.C (p : ℤ_[p])) :=
      (PowerSeries.prime_iff_of_isDiscreteValuationRing PadicInt.irreducible_p).mpr
        (Or.inl (Associated.refl _))
    have h1 := pseudoNullFree_quotient_span_prime_pow hCp_prime 1
    rwa [pow_one] at h1
  have hB_tor : Module.IsTorsion ℤ_[p]⟦X⟧ B := hB_pn.isTorsion
  have hM_tor : Module.IsTorsion ℤ_[p]⟦X⟧ M₀ := fun ⟨a, b⟩ ↦ by
    obtain ⟨⟨x₂, hx₂⟩, h₂⟩ := @hB_tor b
    have h₂' : x₂ • b = 0 := h₂
    refine ⟨⟨PowerSeries.C (p : ℤ_[p]) * x₂,
        mul_mem (mem_nonZeroDivisors_of_ne_zero hCp_ne) hx₂⟩, Prod.ext ?_ ?_⟩
    · change (PowerSeries.C (p : ℤ_[p]) * x₂) • a = 0
      rw [mul_comm, mul_smul, smul_idealQuotMk_zero_of_mem (Ideal.mem_span_singleton_self _) a,
        smul_zero]
    · change (PowerSeries.C (p : ℤ_[p]) * x₂) • b = 0
      rw [mul_smul, h₂', smul_zero]
  have hM_char : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₀ =
      Ideal.span {PowerSeries.C (p : ℤ_[p])} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM_tor
        (LinearMap.exact_iff.mpr (LinearMap.ker_fst _ A B)) LinearMap.inr_injective
        LinearMap.fst_surjective,
      hB_pn.charIdeal_eq_top, TauCeti.Iwasawa.charIdeal_quotient_span_singleton hCp_ne,
      Ideal.top_mul]
  have hM_pn : pseudoNullSubmodule ℤ_[p]⟦X⟧ M₀ =
      (⊥ : Submodule ℤ_[p]⟦X⟧ A).prod (⊤ : Submodule ℤ_[p]⟦X⟧ B) := by
    rw [pseudoNullSubmodule_prod, @pseudoNullSubmodule_eq_bot _ _ A _ _ hA_pnf,
      isPseudoNull_iff_pseudoNullSubmodule_eq_top.mp hB_pn]
  let ePN : pseudoNullSubmodule ℤ_[p]⟦X⟧ M₀ ≃ₗ[ℤ_[p]⟦X⟧] B :=
    { toFun x := x.1.2
      invFun b := ⟨(0, b), hM_pn.symm ▸ ⟨Submodule.zero_mem _, Submodule.mem_top⟩⟩
      left_inv x := by
        have hx2 : x.1 ∈ (⊥ : Submodule ℤ_[p]⟦X⟧ A).prod (⊤ : Submodule ℤ_[p]⟦X⟧ B) :=
          hM_pn ▸ x.2
        exact Subtype.ext <| Prod.ext ((Submodule.mem_bot _).mp hx2.1).symm rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨inferInstance, hM_tor, hM_char, fun j n ↦ ?_⟩
  have hnorm_val : Algebra.norm ℤ_[p] (TauCeti.Iwasawa.levelCoordinate hp n
      (tateTwistAlgEquiv ℤ_[p] u hu (-j) (PowerSeries.C (p : ℤ_[p])))) =
      (p : ℤ_[p]) ^ (p ^ n) := by
    rw [tateTwistAlgEquiv_C, TauCeti.Iwasawa.levelCoordinate_C,
      show MonoidAlgebra.single (1 : Multiplicative (ZMod (p ^ n))) (p : ℤ_[p]) =
        algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))) (p : ℤ_[p]) by
        rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]]
    have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    let bMA := MonoidAlgebra.basis (Multiplicative (ZMod (p ^ n))) ℤ_[p]
    have : Module.Free ℤ_[p] (MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))) :=
      Module.Free.of_basis bMA
    rw [Algebra.norm_algebraMap, Module.finrank_eq_card_basis bMA, Fintype.card_multiplicative,
      ZMod.card]
  have hnorm_ne : Algebra.norm ℤ_[p] (TauCeti.Iwasawa.levelCoordinate hp n
      (tateTwistAlgEquiv ℤ_[p] u hu (-j) (PowerSeries.C (p : ℤ_[p])))) ≠ 0 := by
    rw [hnorm_val]
    exact pow_ne_zero _ hp_ne
  have hfin_iff := finite_coinvariant_and_invariant_tateTwist_level_iff u hu j p hp hM_tor hM_char n
  have hfin_inv : Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M₀)
      (omegaSeries p ℤ_[p] n)) := hfin_iff.1.mpr hnorm_ne
  have hfin_coinv : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M₀)) :=
    hfin_iff.2.mpr hnorm_ne
  have hω_mem_B : tateTwistAlgEquiv ℤ_[p] u hu j (omegaSeries p ℤ_[p] n) ∈
      Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X} := by
    rw [← TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p,
      tateTwistAlgEquiv_mem_maximalIdeal_iff,
      TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_pow, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow, sub_self]
    exact zero_mem _
  have hPN_tor_top : Submodule.torsionBy ℤ_[p]⟦X⟧
      (TateTwist ℤ_[p] u hu j (pseudoNullSubmodule ℤ_[p]⟦X⟧ M₀)) (omegaSeries p ℤ_[p] n) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_torsionBy_iff]
    apply TateTwist.ext
    rw [ofTateTwist_smul, ofTateTwist_zero]
    have hval := ePN.injective (show ePN (tateTwistAlgEquiv ℤ_[p] u hu j
        (omegaSeries p ℤ_[p] n) • x.ofTateTwist) = ePN 0 by
      rw [map_smul, map_zero]
      exact smul_idealQuotMk_zero_of_mem hω_mem_B _)
    exact hval
  have hPN_tor_card : Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧
      (TateTwist ℤ_[p] u hu j (pseudoNullSubmodule ℤ_[p]⟦X⟧ M₀))
      (omegaSeries p ℤ_[p] n)) = p := by
    let eqv : Submodule.torsionBy ℤ_[p]⟦X⟧
          (TateTwist ℤ_[p] u hu j (pseudoNullSubmodule ℤ_[p]⟦X⟧ M₀))
          (omegaSeries p ℤ_[p] n) ≃ B :=
      ((LinearEquiv.ofEq _ _ hPN_tor_top).trans Submodule.topEquiv).toEquiv.trans
        ((toTateTwist ℤ_[p] u hu j).symm.toEquiv.trans ePN.toEquiv)
    exact (Nat.card_congr eqv).trans hB_card
  obtain ⟨-, e_tor, -⟩ :=
    torsionBy_omegaSeries_tateTwist_pseudoNullSubmodule_equiv u hu j p n hfin_inv
  have h_tor_card : Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M₀)
      (omegaSeries p ℤ_[p] n)) = p :=
    (Nat.card_congr e_tor.symm.toEquiv).trans hPN_tor_card
  have h_coinv_card :
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M₀)) =
        p * p ^ (p ^ n) := by
    have h := natCard_quotSMulTop_tateTwist_level_eq_boundary_mul
      u hu j p hp hM_tor hM_char n hfin_inv
    rw [hPN_tor_card, hnorm_val,
      PadicInt.natCard_quotient_span (pow_ne_zero _ hp_ne), PadicInt.valuation_pow,
      PadicInt.valuation_p, mul_one] at h
    exact h
  have h_ratio :
      (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (TateTwist ℤ_[p] u hu j M₀)) : ℝ) /
          Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M₀)
            (omegaSeries p ℤ_[p] n)) =
        ‖(p : ℤ_[p]) ^ (p ^ n)‖⁻¹ := by
    have h := padicInt_natCard_quotSMulTop_tateTwist_level_eq_boundary_mul
      p u hu j hM_tor hM_char n hfin_inv
    rw [hPN_tor_card, hnorm_val] at h
    have hp_real : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [h_tor_card, h]
    field_simp
  exact ⟨hfin_inv, hfin_coinv, h_tor_card, h_coinv_card, h_ratio⟩

end PadicWitnesses

end NumberTheory.IwasawaTateTwistFitting
