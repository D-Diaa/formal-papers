module

public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import TauCeti.NumberTheory.Padics.Measure.CharacterIntegral
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight

/-!
# Cyclotomic Differential Twists, $\Gamma$-Action, and Iwasawa Involution on
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$

This module develops the $\mathbb{Z}$-indexed cyclotomic differential calculus, the
$\Gamma = \mathbb{Z}_p^\times$-action, and the Iwasawa involution on the bounded
$\psi$-kernel $\Lambda_{\mathbb{Q}_p}^{\psi = 0} = \ker(\psi) \subseteq
\mathcal{H}_0(\mathbb{Q}_p)$:

* **Unit-measure embedding and $\mathbb{Q}_p$-linear lifting**: `ofUnitsMeasureKerPsi` embeds
  $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ injectively into `kerPsiBounded p`, every element scales by
  a power of $p$ into this image (`exists_pow_smul_eq_ofUnitsMeasureKerPsi`), and every
  $\mathbb{Z}_p$-linear endomorphism of $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ extends canonically
  to a $\mathbb{Q}_p$-linear endomorphism of `kerPsiBounded p` (`liftUnitsMeasureEndo`).
* **$\mathbb{Z}$-indexed cyclotomic twists $\partial^j$**: extending `AbstractMeasure.inverseWeight`
  $\mathbb{Q}_p$-linearly yields the canonical automorphism `partialEquivKerPsi p` and its
  $\mathbb{Z}$-action `zpowPartialKerPsi p j` ($j \in \mathbb{Z}$) agreeing with $\partial^k$ for
  $j = k \ge 0$ and interpolating unit moments $\int_{\mathbb{Z}_p^\times} u^j \, d\nu(u)$ for all
  $j \in \mathbb{Z}$.
* **Iwasawa involution $\iota$**: induced by $u \mapsto u^{-1}$ on $\mathbb{Z}_p^\times$
  (`iwasawaInvolutionMeasure`, `iwasawaInvolutionKerPsi`), satisfying $\iota^2 = \mathrm{id}$,
  $(\iota f)(0) = f(0)$, and $\iota \circ \partial^j = \partial^{-j} \circ \iota$.
* **$\Gamma = \mathbb{Z}_p^\times$-action**: pushforward along multiplication by $u \in
\mathbb{Z}_p^\times$
  (`gammaActUnitsMeasure`, `gammaActKerPsi`), satisfying the group-action laws, equivariance
  $\partial^j \circ \sigma_u = u^j \cdot \sigma_u \circ \partial^j$, evaluation at $X = 0$, and
  conjugation $\iota \circ \sigma_u = \sigma_{u^{-1}} \circ \iota$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* P. Colmez (1998), *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148, 485–571.
-/

public section

noncomputable section

open scoped PowerSeries
open AbstractMeasure PowerSeries

namespace SyntomicRegulator

/-! ### $\mathbb{Z}$-indexed cyclotomic differential twists $\partial^j$ on
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ -/

section KerPsiBounded

variable (p : ℕ) [hp : Fact p.Prime]

/-- The continuous integer-power character $u \mapsto u^j$ on $\mathbb{Z}_p^\times$ for
$j \in \mathbb{Z}$. -/
def unitsZPowCharacter (j : ℤ) : ℤ_[p]ˣ →ₜ* ℤ_[p] where
  toFun u := ((u ^ j : ℤ_[p]ˣ) : ℤ_[p])
  map_one' := by simp
  map_mul' u v := by simp [mul_zpow]
  continuous_toFun := Units.continuous_val.comp (continuous_zpow j)

@[simp]
theorem unitsZPowCharacter_apply (j : ℤ) (u : ℤ_[p]ˣ) :
    unitsZPowCharacter p j u = ((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) := by rfl

theorem unitsZPowCharacter_ofNat (k : ℕ) :
    unitsZPowCharacter p (k : ℤ) = PadicInt.unitsPowCharacter p k := by
  ext u
  simp [PadicInt.unitsPowCharacter_apply]

theorem unitsZPowCharacter_zero :
    unitsZPowCharacter p 0 = 1 := by
  ext u; simp

/-- The $\mathbb{Q}_p$-submodule $\Lambda_{\mathbb{Q}_p}^{\psi = 0} = \ker(\psi)$ inside the
bounded Iwasawa algebra $\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$. -/
def kerPsiBounded : Submodule ℚ_[p] (boundedSeriesSubalgebra ℚ_[p]) :=
  LinearMap.ker (psiSeriesBounded p)

@[simp]
theorem mem_kerPsiBounded_iff {f : boundedSeriesSubalgebra ℚ_[p]} :
    f ∈ kerPsiBounded p ↔ psiSeriesBounded p f = 0 := by rfl

theorem kerPsiBounded_ext {f g : kerPsiBounded p}
    (h : (f.1.1 : ℚ_[p]⟦X⟧) = (g.1.1 : ℚ_[p]⟦X⟧)) : f = g := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact h

/-- The cyclotomic differential operator $\partial = (1 + X)\frac{d}{dX}$ restricted to the bounded
Iwasawa algebra $\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$. -/
def mahlerDerivationBounded :
    boundedSeriesSubalgebra ℚ_[p] →ₗ[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] where
  toFun f :=
    have hf : HasLogGrowthOrder ℚ_[p] 0 (f.1 : ℚ_[p]⟦X⟧) :=
      (mem_boundedSeriesSubalgebra_iff (K := ℚ_[p])).mp f.2
    have hgrow : HasLogGrowthOrder ℚ_[p] 0
        (PowerSeries.mahlerDerivation ℚ_[p] (f.1 : ℚ_[p]⟦X⟧)) :=
      hf.mahlerDerivation (padic_norm_natCast_le_one p) le_rfl
    ⟨⟨PowerSeries.mahlerDerivation ℚ_[p] (f.1 : ℚ_[p]⟦X⟧),
      PowerSeries.OnOpenDisc.mem_subring.mpr hgrow.onOpenDisc⟩,
      (mem_boundedSeriesSubalgebra_iff (K := ℚ_[p])).mpr hgrow⟩
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add (PowerSeries.mahlerDerivation ℚ_[p]) (f.1 : ℚ_[p]⟦X⟧) (g.1 : ℚ_[p]⟦X⟧)
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext
    exact (PowerSeries.mahlerDerivation ℚ_[p]).map_smul c (f.1 : ℚ_[p]⟦X⟧)

@[simp]
theorem coe_mahlerDerivationBounded (f : boundedSeriesSubalgebra ℚ_[p]) :
    ((mahlerDerivationBounded p f : PowerSeries.OnOpenDisc.subring ℚ_[p] 1) : ℚ_[p]⟦X⟧) =
      PowerSeries.mahlerDerivation ℚ_[p] (f.1 : ℚ_[p]⟦X⟧) := by rfl

/-- Commutation $\psi(\partial f) = p \cdot \partial(\psi f)$ on $\Lambda_{\mathbb{Q}_p}$. -/
theorem psiSeriesBounded_mahlerDerivationBounded (f : boundedSeriesSubalgebra ℚ_[p]) :
    psiSeriesBounded p (mahlerDerivationBounded p f) =
      (p : ℚ_[p]) • mahlerDerivationBounded p (psiSeriesBounded p f) := by
  apply Subtype.ext; apply Subtype.ext
  have hf : HasLogGrowthOrder ℚ_[p] 0 (f.1 : ℚ_[p]⟦X⟧) :=
    (mem_boundedSeriesSubalgebra_iff (K := ℚ_[p])).mp f.2
  rcases exists_pow_smul_mem_padicInt p hf with ⟨k, g, hkg⟩
  have hderiv : ((p : ℚ_[p]) ^ k) • ((mahlerDerivationBounded p f).1 : ℚ_[p]⟦X⟧) =
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (PowerSeries.mahlerDerivation ℤ_[p] g) := by
    rw [coe_mahlerDerivationBounded, ← (PowerSeries.mahlerDerivation ℚ_[p]).map_smul, hkg,
      PowerSeries.map_mahlerDerivation]
  have hL : ((psiSeriesBounded p (mahlerDerivationBounded p f)).1 : ℚ_[p]⟦X⟧) =
      psiSeriesBoundedRaw p (mahlerDerivationBounded p f) := coe_psiSeriesBounded p _
  have hR : (((p : ℚ_[p]) • mahlerDerivationBounded p (psiSeriesBounded p f)).1 : ℚ_[p]⟦X⟧) =
      (p : ℚ_[p]) • PowerSeries.mahlerDerivation ℚ_[p] (psiSeriesBoundedRaw p f) := by
    change (p : ℚ_[p]) • ((mahlerDerivationBounded p (psiSeriesBounded p f)).1 : ℚ_[p]⟦X⟧) = _
    rw [coe_mahlerDerivationBounded, coe_psiSeriesBounded]
  rw [hL, hR, psiSeriesBoundedRaw_eq_of_scale p (mahlerDerivationBounded p f) hderiv,
    psiSeriesBoundedRaw_eq_of_scale p f hkg, psiSeries_mahlerDerivation,
    (PowerSeries.mahlerDerivation ℚ_[p]).map_smul, ← PowerSeries.map_mahlerDerivation]
  ext n
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, map_mul, map_natCast]
  ring

private theorem map_padicInt_inj :
    Function.Injective (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) := by
  intro f g hEq
  ext n
  simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hEq

private theorem map_padicInt_smul (c : ℤ_[p]) (g : ℤ_[p]⟦X⟧) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (c • g) =
      (c : ℚ_[p]) • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) g := by
  ext n; simp

private theorem constantCoeff_map_padicInt (g : ℤ_[p]⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) g) =
      ((PowerSeries.constantCoeff g : ℤ_[p]) : ℚ_[p]) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]
  rfl

/-- Canonical additive embedding of unit-group measures $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ into
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ via the Amice transform. -/
def ofUnitsMeasureKerPsi : D(ℤ_[p]ˣ, ℤ_[p]) →+ kerPsiBounded p where
  toFun ν :=
    let F : ℚ_[p]⟦X⟧ :=
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧)
    let hgrow : HasLogGrowthOrder ℚ_[p] 0 F := hasLogGrowthOrder_zero_map_padicInt p _
    let fB : boundedSeriesSubalgebra ℚ_[p] :=
      ⟨⟨F, PowerSeries.OnOpenDisc.mem_subring.mpr hgrow.onOpenDisc⟩,
        (mem_boundedSeriesSubalgebra_iff (K := ℚ_[p])).mpr hgrow⟩
    ⟨fB, by
      rw [mem_kerPsiBounded_iff]
      apply Subtype.ext; apply Subtype.ext
      have h0 : ((p : ℚ_[p]) ^ 0) • (fB.1 : ℚ_[p]⟦X⟧) =
          PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
            (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧) := by
        simp [fB, F]
      have hpsi : ((psiSeriesBounded p fB).1 : ℚ_[p]⟦X⟧) = psiSeriesBoundedRaw p fB :=
        coe_psiSeriesBounded p fB
      have hzero : ((0 : boundedSeriesSubalgebra ℚ_[p]).1 : ℚ_[p]⟦X⟧) = 0 := rfl
      rw [hpsi, hzero, psiSeriesBoundedRaw_eq_of_scale p fB h0,
        (AbstractMeasure.unitsMeasureAmiceEquiv ν).2, map_zero, smul_zero]⟩
  map_zero' := by
    apply kerPsiBounded_ext
    change PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
      (AbstractMeasure.unitsMeasureAmiceEquiv (0 : D(ℤ_[p]ˣ, ℤ_[p])) : ℤ_[p]⟦X⟧) = 0
    simp
  map_add' ν₁ ν₂ := by
    apply kerPsiBounded_ext
    change PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
      (AbstractMeasure.unitsMeasureAmiceEquiv (ν₁ + ν₂) : ℤ_[p]⟦X⟧) =
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (AbstractMeasure.unitsMeasureAmiceEquiv ν₁ : ℤ_[p]⟦X⟧) +
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (AbstractMeasure.unitsMeasureAmiceEquiv ν₂ : ℤ_[p]⟦X⟧)
    rw [map_add, Submodule.coe_add, map_add]

@[simp]
theorem coe_ofUnitsMeasureKerPsi (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    ((ofUnitsMeasureKerPsi p ν : boundedSeriesSubalgebra ℚ_[p]).1 : ℚ_[p]⟦X⟧) =
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧) := by rfl

theorem ofUnitsMeasureKerPsi_smul (c : ℤ_[p]) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    ofUnitsMeasureKerPsi p (c • ν) = (c : ℚ_[p]) • ofUnitsMeasureKerPsi p ν := by
  apply kerPsiBounded_ext
  change PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
    (AbstractMeasure.unitsMeasureAmiceEquiv (c • ν) : ℤ_[p]⟦X⟧) =
    (c : ℚ_[p]) • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
      (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧)
  rw [map_smul, SetLike.val_smul, map_padicInt_smul]

theorem ofUnitsMeasureKerPsi_injective : Function.Injective (ofUnitsMeasureKerPsi p) := by
  intro ν₁ ν₂ hEq
  apply AbstractMeasure.unitsMeasureAmiceEquiv.injective
  apply Subtype.ext
  apply map_padicInt_inj p
  exact congrArg (fun x : kerPsiBounded p ↦ (x.1.1 : ℚ_[p]⟦X⟧)) hEq

/-- Every element of $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ scales by a power of $p$ into the image of
unit-group measures $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$. -/
theorem exists_pow_smul_eq_ofUnitsMeasureKerPsi (f : kerPsiBounded p) :
    ∃ (k : ℕ) (ν : D(ℤ_[p]ˣ, ℤ_[p])),
      ((p : ℚ_[p]) ^ k) • f = ofUnitsMeasureKerPsi p ν := by
  have hf : HasLogGrowthOrder ℚ_[p] 0 (f.1.1 : ℚ_[p]⟦X⟧) :=
    (mem_boundedSeriesSubalgebra_iff (K := ℚ_[p])).mp f.1.2
  rcases exists_pow_smul_mem_padicInt p hf with ⟨k, g, hkg⟩
  have hpsi_f : psiSeriesBoundedRaw p f.1 = 0 := by
    have h0 : psiSeriesBounded p f.1 = 0 := (mem_kerPsiBounded_iff p).mp f.2
    have hval := congrArg (fun x : boundedSeriesSubalgebra ℚ_[p] ↦ (x.1 : ℚ_[p]⟦X⟧)) h0
    rw [coe_psiSeriesBounded] at hval
    exact hval
  rw [psiSeriesBoundedRaw_eq_of_scale p f.1 hkg] at hpsi_f
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hmap0 : PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (TauCeti.psiSeries p g) = 0 := by
    have := congrArg (fun s : ℚ_[p]⟦X⟧ ↦ ((p : ℚ_[p]) ^ k) • s) hpsi_f
    simpa [smul_smul, mul_inv_cancel₀ hpk] using this
  have hpsi_g : TauCeti.psiSeries p g = 0 := map_padicInt_inj p (by simpa using hmap0)
  let gKer : LinearMap.ker (TauCeti.psiSeries p) := ⟨g, hpsi_g⟩
  refine ⟨k, AbstractMeasure.unitsMeasureAmiceEquiv.symm gKer, ?_⟩
  apply kerPsiBounded_ext
  change ((p : ℚ_[p]) ^ k) • (f.1.1 : ℚ_[p]⟦X⟧) =
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
      (AbstractMeasure.unitsMeasureAmiceEquiv
        (AbstractMeasure.unitsMeasureAmiceEquiv.symm gKer) : ℤ_[p]⟦X⟧)
  rw [LinearEquiv.apply_symm_apply]
  exact hkg

private theorem liftUnitsMeasureEndo_wellDefined
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]))
    (f : kerPsiBounded p) {k₁ k₂ : ℕ} {ν₁ ν₂ : D(ℤ_[p]ˣ, ℤ_[p])}
    (h₁ : ((p : ℚ_[p]) ^ k₁) • f = ofUnitsMeasureKerPsi p ν₁)
    (h₂ : ((p : ℚ_[p]) ^ k₂) • f = ofUnitsMeasureKerPsi p ν₂) :
    ((p : ℚ_[p]) ^ k₁)⁻¹ • ofUnitsMeasureKerPsi p (T ν₁) =
      ((p : ℚ_[p]) ^ k₂)⁻¹ • ofUnitsMeasureKerPsi p (T ν₂) := by
  have hp1 : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp2 : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hν : ((p : ℤ_[p]) ^ k₂) • ν₁ = ((p : ℤ_[p]) ^ k₁) • ν₂ := by
    apply ofUnitsMeasureKerPsi_injective p
    rw [ofUnitsMeasureKerPsi_smul, ofUnitsMeasureKerPsi_smul]
    simp only [PadicInt.coe_pow, PadicInt.coe_natCast]
    rw [← h₁, ← h₂, smul_smul, smul_smul, mul_comm]
  have hT := congrArg (ofUnitsMeasureKerPsi p) (by simpa [map_smul] using congrArg T hν)
  rw [ofUnitsMeasureKerPsi_smul, ofUnitsMeasureKerPsi_smul] at hT
  simp only [PadicInt.coe_pow, PadicInt.coe_natCast] at hT
  calc
    ((p : ℚ_[p]) ^ k₁)⁻¹ • ofUnitsMeasureKerPsi p (T ν₁)
        = (((p : ℚ_[p]) ^ k₁)⁻¹ * ((p : ℚ_[p]) ^ k₂)⁻¹) •
            (((p : ℚ_[p]) ^ k₂) • ofUnitsMeasureKerPsi p (T ν₁)) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hp2, mul_one]
    _ = (((p : ℚ_[p]) ^ k₁)⁻¹ * ((p : ℚ_[p]) ^ k₂)⁻¹) •
            (((p : ℚ_[p]) ^ k₁) • ofUnitsMeasureKerPsi p (T ν₂)) := by rw [hT]
    _ = ((p : ℚ_[p]) ^ k₂)⁻¹ • ofUnitsMeasureKerPsi p (T ν₂) := by
          rw [smul_smul, mul_comm (((p : ℚ_[p]) ^ k₁)⁻¹), mul_assoc, inv_mul_cancel₀ hp1, mul_one]

private theorem exists_pow_gt_norm (c : ℚ_[p]) : ∃ m : ℕ, ‖c‖ < (p : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖c‖
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hm_le : (m : ℝ) ≤ (p : ℝ) ^ m :=
    (by exact_mod_cast Nat.lt_two_pow_self.le : (m : ℝ) ≤ (2 : ℝ) ^ m).trans
      (pow_le_pow_left₀ (by norm_num) hp_ge2 m)
  exact ⟨m, hm.trans_le hm_le⟩

private def liftUnitsMeasureEndoRaw
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]))
    (f : kerPsiBounded p) : kerPsiBounded p :=
  let h := exists_pow_smul_eq_ofUnitsMeasureKerPsi p f
  ((p : ℚ_[p]) ^ h.choose)⁻¹ • ofUnitsMeasureKerPsi p (T h.choose_spec.choose)

private theorem liftUnitsMeasureEndoRaw_eq_of_scale
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]))
    (f : kerPsiBounded p) {k : ℕ} {ν : D(ℤ_[p]ˣ, ℤ_[p])}
    (h : ((p : ℚ_[p]) ^ k) • f = ofUnitsMeasureKerPsi p ν) :
    liftUnitsMeasureEndoRaw p T f = ((p : ℚ_[p]) ^ k)⁻¹ • ofUnitsMeasureKerPsi p (T ν) :=
  liftUnitsMeasureEndo_wellDefined p T f
    (exists_pow_smul_eq_ofUnitsMeasureKerPsi p f).choose_spec.choose_spec h

private theorem scale_add_ofUnitsMeasureKerPsi {f₁ f₂ : kerPsiBounded p} {k₁ k₂ : ℕ}
    {ν₁ ν₂ : D(ℤ_[p]ˣ, ℤ_[p])}
    (h₁ : ((p : ℚ_[p]) ^ k₁) • f₁ = ofUnitsMeasureKerPsi p ν₁)
    (h₂ : ((p : ℚ_[p]) ^ k₂) • f₂ = ofUnitsMeasureKerPsi p ν₂) :
    ((p : ℚ_[p]) ^ (k₁ + k₂)) • (f₁ + f₂) =
      ofUnitsMeasureKerPsi p (((p : ℤ_[p]) ^ k₂) • ν₁ + ((p : ℤ_[p]) ^ k₁) • ν₂) := by
  have hL1 : ((p : ℚ_[p]) ^ k₂) • (((p : ℚ_[p]) ^ k₁) • f₁) =
      ((p : ℚ_[p]) ^ (k₁ + k₂)) • f₁ := by
    rw [smul_smul, pow_add, mul_comm]
  have hL2 : ((p : ℚ_[p]) ^ k₁) • (((p : ℚ_[p]) ^ k₂) • f₂) =
      ((p : ℚ_[p]) ^ (k₁ + k₂)) • f₂ := by
    rw [smul_smul, pow_add]
  rw [AddMonoidHom.map_add, ofUnitsMeasureKerPsi_smul, ofUnitsMeasureKerPsi_smul]
  simp only [PadicInt.coe_pow, PadicInt.coe_natCast]
  rw [← h₁, ← h₂, hL1, hL2, smul_add]

private theorem liftUnitsMeasureEndoRaw_add
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]))
    (f₁ f₂ : kerPsiBounded p) :
    liftUnitsMeasureEndoRaw p T (f₁ + f₂) =
      liftUnitsMeasureEndoRaw p T f₁ + liftUnitsMeasureEndoRaw p T f₂ := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f₁ with ⟨k₁, ν₁, h₁⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f₂ with ⟨k₂, ν₂, h₂⟩
  have hsum := scale_add_ofUnitsMeasureKerPsi p h₁ h₂
  rw [liftUnitsMeasureEndoRaw_eq_of_scale p T (f₁ + f₂) hsum,
    liftUnitsMeasureEndoRaw_eq_of_scale p T f₁ h₁,
    liftUnitsMeasureEndoRaw_eq_of_scale p T f₂ h₂]
  have hT : T (((p : ℤ_[p]) ^ k₂) • ν₁ + ((p : ℤ_[p]) ^ k₁) • ν₂) =
      ((p : ℤ_[p]) ^ k₂) • T ν₁ + ((p : ℤ_[p]) ^ k₁) • T ν₂ := by
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
  rw [hT, AddMonoidHom.map_add, ofUnitsMeasureKerPsi_smul, ofUnitsMeasureKerPsi_smul]
  simp only [PadicInt.coe_pow, PadicInt.coe_natCast]
  rw [smul_add, smul_smul, smul_smul]
  have hp1 : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp2 : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hcoef1 : ((p : ℚ_[p]) ^ (k₁ + k₂))⁻¹ * (p : ℚ_[p]) ^ k₂ = ((p : ℚ_[p]) ^ k₁)⁻¹ := by
    rw [pow_add, mul_inv]; field_simp [hp1, hp2]
  have hcoef2 : ((p : ℚ_[p]) ^ (k₁ + k₂))⁻¹ * (p : ℚ_[p]) ^ k₁ = ((p : ℚ_[p]) ^ k₂)⁻¹ := by
    rw [pow_add, mul_inv]; field_simp [hp1, hp2]
  rw [hcoef1, hcoef2]

private theorem liftUnitsMeasureEndoRaw_smul
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]))
    (c : ℚ_[p]) (f : kerPsiBounded p) :
    liftUnitsMeasureEndoRaw p T (c • f) = c • liftUnitsMeasureEndoRaw p T f := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : ((p : ℚ_[p]) ^ 0) • ((0 : ℚ_[p]) • f) = ofUnitsMeasureKerPsi p 0 := by simp
    rw [liftUnitsMeasureEndoRaw_eq_of_scale p T ((0 : ℚ_[p]) • f) h0]
    simp
  · obtain ⟨m, hm⟩ := exists_pow_gt_norm p c
    have hcnorm : ‖(p : ℚ_[p]) ^ m * c‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
      have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp.out.pos) m
      exact (mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr hpos.le)).trans_eq
        (inv_mul_cancel₀ hpos.ne')
    let cInt : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ m * c) hcnorm
    have hcInt : (cInt : ℚ_[p]) = (p : ℚ_[p]) ^ m * c := rfl
    have hsc : ((p : ℚ_[p]) ^ (m + k)) • (c • f) = ofUnitsMeasureKerPsi p (cInt • ν) := by
      rw [ofUnitsMeasureKerPsi_smul, hcInt, ← hν, smul_smul, smul_smul, pow_add]
      congr 1; ring
    rw [liftUnitsMeasureEndoRaw_eq_of_scale p T (c • f) hsc,
      liftUnitsMeasureEndoRaw_eq_of_scale p T f hν,
      map_smul, ofUnitsMeasureKerPsi_smul, hcInt, smul_smul, smul_smul]
    have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    congr 1
    rw [pow_add, mul_inv]; field_simp [hpm, hpk]

/-- Canonical $\mathbb{Q}_p$-linear extension of a $\mathbb{Z}_p$-linear endomorphism of
$D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ to $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def liftUnitsMeasureEndo (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p])) :
    kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p where
  toFun := liftUnitsMeasureEndoRaw p T
  map_add' := liftUnitsMeasureEndoRaw_add p T
  map_smul' c f := liftUnitsMeasureEndoRaw_smul p T c f

theorem liftUnitsMeasureEndo_eq_of_scale
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]))
    (f : kerPsiBounded p) {k : ℕ} {ν : D(ℤ_[p]ˣ, ℤ_[p])}
    (h : ((p : ℚ_[p]) ^ k) • f = ofUnitsMeasureKerPsi p ν) :
    liftUnitsMeasureEndo p T f = ((p : ℚ_[p]) ^ k)⁻¹ • ofUnitsMeasureKerPsi p (T ν) :=
  liftUnitsMeasureEndoRaw_eq_of_scale p T f h

@[simp]
theorem liftUnitsMeasureEndo_ofUnitsMeasureKerPsi
    (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p])) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    liftUnitsMeasureEndo p T (ofUnitsMeasureKerPsi p ν) = ofUnitsMeasureKerPsi p (T ν) := by
  have h0 : ((p : ℚ_[p]) ^ 0) • ofUnitsMeasureKerPsi p ν = ofUnitsMeasureKerPsi p ν := by simp
  simpa using liftUnitsMeasureEndo_eq_of_scale p T (ofUnitsMeasureKerPsi p ν) h0

theorem liftUnitsMeasureEndo_id :
    liftUnitsMeasureEndo p (LinearMap.id : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p])) =
      LinearMap.id := by
  ext1 f
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [liftUnitsMeasureEndo_eq_of_scale p _ f hν, LinearMap.id_apply, ← hν, inv_smul_smul₀ hpk,
    LinearMap.id_apply]

theorem liftUnitsMeasureEndo_comp
    (S T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p])) :
    liftUnitsMeasureEndo p (S ∘ₗ T) =
      liftUnitsMeasureEndo p S ∘ₗ liftUnitsMeasureEndo p T := by
  ext1 f
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  rw [LinearMap.comp_apply, liftUnitsMeasureEndo_eq_of_scale p (S ∘ₗ T) f hν,
    liftUnitsMeasureEndo_eq_of_scale p T f hν, map_smul,
    liftUnitsMeasureEndo_ofUnitsMeasureKerPsi, LinearMap.comp_apply]

theorem liftUnitsMeasureEndo_smul
    (c : ℤ_[p]) (T : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p])) :
    liftUnitsMeasureEndo p (c • T) = (c : ℚ_[p]) • liftUnitsMeasureEndo p T := by
  ext1 f
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  rw [LinearMap.smul_apply, liftUnitsMeasureEndo_eq_of_scale p (c • T) f hν,
    liftUnitsMeasureEndo_eq_of_scale p T f hν, LinearMap.smul_apply,
    ofUnitsMeasureKerPsi_smul, smul_comm]

/-- Multiplication by the coordinate $u \in \mathbb{Z}_p^\times$ on
$D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$, transported via pushforward along
$\mathbb{Z}_p^\times \hookrightarrow \mathbb{Z}_p$. -/
def partialUnitsMeasure : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]) :=
  AbstractMeasure.restrictUnits ∘ₗ
    AbstractMeasure.weight (ContinuousMap.id ℤ_[p]) ∘ₗ
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩

/-- Division by the coordinate $u \in \mathbb{Z}_p^\times$ on $D(\mathbb{Z}_p^\times,
\mathbb{Z}_p)$ via `AbstractMeasure.inverseWeight`. -/
def invPartialUnitsMeasure : D(ℤ_[p]ˣ, ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]) :=
  AbstractMeasure.restrictUnits ∘ₗ
    AbstractMeasure.inverseWeight ∘ₗ
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩

private theorem psiMeasure_map_unitsVal (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    AbstractMeasure.psiMeasure (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν) = 0 := by
  have hmem : (AbstractMeasure.unitsMeasureEquivKerPsi ν : D(ℤ_[p], ℤ_[p])) ∈
      LinearMap.ker (AbstractMeasure.psiMeasure : D(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] D(ℤ_[p], ℤ_[p])) :=
    (AbstractMeasure.unitsMeasureEquivKerPsi ν).2
  rw [LinearMap.mem_ker, AbstractMeasure.unitsMeasureEquivKerPsi_apply] at hmem
  exact hmem

private theorem psiMeasure_weight_id_map_unitsVal (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    AbstractMeasure.psiMeasure
      (AbstractMeasure.weight (ContinuousMap.id ℤ_[p])
        (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν)) = 0 := by
  apply AbstractMeasure.injective_amiceTransform
  rw [← TauCeti.psiSeries_amiceTransform, AbstractMeasure.amiceTransform_weight_id,
    psiSeries_mahlerDerivation, TauCeti.psiSeries_amiceTransform, psiMeasure_map_unitsVal,
    map_zero, map_zero, smul_zero]

private theorem map_unitsVal_partialUnitsMeasure (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (partialUnitsMeasure p ν) =
      AbstractMeasure.weight (ContinuousMap.id ℤ_[p])
        (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν) := by
  change AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩
    (AbstractMeasure.restrictUnits
      (AbstractMeasure.weight (ContinuousMap.id ℤ_[p])
        (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν))) = _
  rw [AbstractMeasure.map_unitsVal_restrictUnits,
    (AbstractMeasure.unitRestriction_eq_self_iff_psiMeasure_eq_zero _).mpr
      (psiMeasure_weight_id_map_unitsVal p ν)]

private theorem map_unitsVal_invPartialUnitsMeasure (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (invPartialUnitsMeasure p ν) =
      AbstractMeasure.inverseWeight
        (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν) := by
  change AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩
    (AbstractMeasure.restrictUnits
      (AbstractMeasure.inverseWeight
        (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν))) = _
  rw [AbstractMeasure.map_unitsVal_restrictUnits,
    (AbstractMeasure.unitRestriction_eq_self_iff_psiMeasure_eq_zero _).mpr
      ((AbstractMeasure.psiMeasure_eq_zero_iff_restrictMultiples_eq_zero _).mpr
        (AbstractMeasure.restrictMultiples_inverseWeight _))]

private theorem zeroExtendClopen_units_apply (f : C(ℤ_[p]ˣ, ℤ_[p])) (u : ℤ_[p]ˣ) :
    ContinuousMap.zeroExtendClopen ℤ_[p] (PadicInt.unitsClopen p)
        (f.comp (PadicInt.unitsHomeomorphIsUnit p).symm) (u : ℤ_[p]) = f u := by
  have hu : (u : ℤ_[p]) ∈ PadicInt.unitsClopen p := (PadicInt.mem_unitsClopen p).mpr u.isUnit
  rw [ContinuousMap.zeroExtendClopen_apply_mem _ _ hu, ContinuousMap.comp_apply]
  congr 1
  have hpair : (⟨(u : ℤ_[p]), hu⟩ : PadicInt.unitsClopen p) =
      PadicInt.unitsHomeomorphIsUnit p u := (PadicInt.unitsHomeomorphIsUnit_apply p u).symm
  rw [hpair]
  exact (PadicInt.unitsHomeomorphIsUnit p).symm_apply_apply u

theorem partialUnitsMeasure_apply (ν : D(ℤ_[p]ˣ, ℤ_[p])) (f : C(ℤ_[p]ˣ, ℤ_[p])) :
    partialUnitsMeasure p ν f =
      ν ⟨fun u ↦ (u : ℤ_[p]) * f u, Units.continuous_val.mul f.continuous⟩ := by
  have h1 : AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (partialUnitsMeasure p ν) =
      AbstractMeasure.weight (ContinuousMap.id ℤ_[p])
        (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν) :=
    map_unitsVal_partialUnitsMeasure p ν
  have h2 := congrArg (fun μ ↦ AbstractMeasure.restrictUnits μ f) h1
  rw [AbstractMeasure.restrictUnits_map_unitsVal] at h2
  rw [h2, AbstractMeasure.restrictUnits_apply, AbstractMeasure.weight_apply,
    AbstractMeasure.map_apply]
  congr 1; ext u
  simp only [ContinuousMap.comp_apply, ContinuousMap.mul_apply, ContinuousMap.id_apply,
    ContinuousMap.coe_mk]
  rw [zeroExtendClopen_units_apply]

theorem invPartialUnitsMeasure_apply (ν : D(ℤ_[p]ˣ, ℤ_[p])) (f : C(ℤ_[p]ˣ, ℤ_[p])) :
    invPartialUnitsMeasure p ν f =
      ν ⟨fun u ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * f u,
        (Units.continuous_val.comp continuous_inv).mul f.continuous⟩ := by
  have h1 : AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (invPartialUnitsMeasure p ν) =
      AbstractMeasure.inverseWeight (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν) :=
    map_unitsVal_invPartialUnitsMeasure p ν
  have h2 := congrArg (fun μ ↦ AbstractMeasure.restrictUnits μ f) h1
  rw [AbstractMeasure.restrictUnits_map_unitsVal] at h2
  rw [h2, AbstractMeasure.restrictUnits_apply, AbstractMeasure.inverseWeight_apply,
    AbstractMeasure.map_apply]
  congr 1; ext u
  simp only [ContinuousMap.comp_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  rw [AbstractMeasure.ringInverse_unit, zeroExtendClopen_units_apply]
  simp

theorem partialUnitsMeasure_comp_invPartialUnitsMeasure :
    partialUnitsMeasure p ∘ₗ invPartialUnitsMeasure p = LinearMap.id := by
  ext1 ν
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [partialUnitsMeasure_apply, invPartialUnitsMeasure_apply]
  congr 1; ext u
  simp only [ContinuousMap.coe_mk]
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem invPartialUnitsMeasure_comp_partialUnitsMeasure :
    invPartialUnitsMeasure p ∘ₗ partialUnitsMeasure p = LinearMap.id := by
  ext1 ν
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [invPartialUnitsMeasure_apply, partialUnitsMeasure_apply]
  congr 1; ext u
  simp only [ContinuousMap.coe_mk]
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- The cyclotomic differential operator $\partial$ restricted to
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def partialKerPsi : kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p where
  toFun f := ⟨mahlerDerivationBounded p f.1, by
    rw [mem_kerPsiBounded_iff, psiSeriesBounded_mahlerDerivationBounded,
      (mem_kerPsiBounded_iff p).mp f.2, map_zero, smul_zero]⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (mahlerDerivationBounded p) f.1 g.1
  map_smul' c f := by
    apply Subtype.ext
    exact (mahlerDerivationBounded p).map_smul c f.1

@[simp]
theorem coe_partialKerPsi (f : kerPsiBounded p) :
    ((partialKerPsi p f : boundedSeriesSubalgebra ℚ_[p]).1 : ℚ_[p]⟦X⟧) =
      PowerSeries.mahlerDerivation ℚ_[p] (f.1.1 : ℚ_[p]⟦X⟧) := by rfl

theorem partialKerPsi_ofUnitsMeasureKerPsi (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    partialKerPsi p (ofUnitsMeasureKerPsi p ν) =
      ofUnitsMeasureKerPsi p (partialUnitsMeasure p ν) := by
  apply kerPsiBounded_ext
  rw [coe_partialKerPsi, coe_ofUnitsMeasureKerPsi, coe_ofUnitsMeasureKerPsi,
    ← PowerSeries.map_mahlerDerivation, AbstractMeasure.unitsMeasureAmiceEquiv_apply,
    AbstractMeasure.unitsMeasureAmiceEquiv_apply, map_unitsVal_partialUnitsMeasure,
    AbstractMeasure.amiceTransform_weight_id]

theorem partialKerPsi_eq_liftUnitsMeasureEndo :
    partialKerPsi p = liftUnitsMeasureEndo p (partialUnitsMeasure p) := by
  ext1 f
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [liftUnitsMeasureEndo_eq_of_scale p (partialUnitsMeasure p) f hν,
    ← partialKerPsi_ofUnitsMeasureKerPsi, ← hν, map_smul, inv_smul_smul₀ hpk]

/-- The inverse cyclotomic differential operator $\partial^{-1}$ on
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$, obtained by $\mathbb{Q}_p$-linear extension of
`AbstractMeasure.inverseWeight`. -/
def invPartialKerPsi : kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p :=
  liftUnitsMeasureEndo p (invPartialUnitsMeasure p)

@[simp]
theorem invPartialKerPsi_ofUnitsMeasureKerPsi (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    invPartialKerPsi p (ofUnitsMeasureKerPsi p ν) =
      ofUnitsMeasureKerPsi p (invPartialUnitsMeasure p ν) :=
  liftUnitsMeasureEndo_ofUnitsMeasureKerPsi p (invPartialUnitsMeasure p) ν

theorem partial_comp_invPartialKerPsi :
    partialKerPsi p ∘ₗ invPartialKerPsi p = LinearMap.id := by
  rw [partialKerPsi_eq_liftUnitsMeasureEndo, invPartialKerPsi, ← liftUnitsMeasureEndo_comp,
    partialUnitsMeasure_comp_invPartialUnitsMeasure, liftUnitsMeasureEndo_id]

theorem invPartialKerPsi_comp_partial :
    invPartialKerPsi p ∘ₗ partialKerPsi p = LinearMap.id := by
  rw [partialKerPsi_eq_liftUnitsMeasureEndo, invPartialKerPsi, ← liftUnitsMeasureEndo_comp,
    invPartialUnitsMeasure_comp_partialUnitsMeasure, liftUnitsMeasureEndo_id]

/-- The canonical $\mathbb{Q}_p$-linear automorphism
$\partial : \Lambda_{\mathbb{Q}_p}^{\psi = 0} \xrightarrow{\sim} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$
with inverse $\partial^{-1}$ given by `invPartialKerPsi p`. -/
def partialEquivKerPsi : kerPsiBounded p ≃ₗ[ℚ_[p]] kerPsiBounded p :=
  LinearEquiv.ofLinearMap (partialKerPsi p) (invPartialKerPsi p)
    (partial_comp_invPartialKerPsi p) (invPartialKerPsi_comp_partial p)

@[simp]
theorem partialEquivKerPsi_apply (f : kerPsiBounded p) :
    partialEquivKerPsi p f = partialKerPsi p f := by rfl

@[simp]
theorem partialEquivKerPsi_symm_apply (f : kerPsiBounded p) :
    (partialEquivKerPsi p).symm f = invPartialKerPsi p f := by rfl

/-- The $\mathbb{Z}$-indexed cyclotomic differential twist $\partial^j$ ($j \in \mathbb{Z}$) on
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def zpowPartialKerPsi (j : ℤ) : kerPsiBounded p ≃ₗ[ℚ_[p]] kerPsiBounded p :=
  (partialEquivKerPsi p) ^ j

@[simp]
theorem zpowPartialKerPsi_zero : zpowPartialKerPsi p 0 = LinearEquiv.refl ℚ_[p] _ := by
  simp [zpowPartialKerPsi]; rfl

@[simp]
theorem zpowPartialKerPsi_one : zpowPartialKerPsi p 1 = partialEquivKerPsi p := by
  simp [zpowPartialKerPsi]

@[simp]
theorem zpowPartialKerPsi_neg_one : zpowPartialKerPsi p (-1) = (partialEquivKerPsi p).symm := by
  simp [zpowPartialKerPsi]; rfl

theorem zpowPartialKerPsi_add (j₁ j₂ : ℤ) :
    zpowPartialKerPsi p (j₁ + j₂) = zpowPartialKerPsi p j₁ * zpowPartialKerPsi p j₂ :=
  zpow_add (partialEquivKerPsi p) j₁ j₂

theorem zpowPartialKerPsi_add_apply (j₁ j₂ : ℤ) (f : kerPsiBounded p) :
    zpowPartialKerPsi p (j₁ + j₂) f = zpowPartialKerPsi p j₁ (zpowPartialKerPsi p j₂ f) := by
  rw [zpowPartialKerPsi_add]; rfl

theorem zpowPartialKerPsi_ofNat (k : ℕ) (f : kerPsiBounded p) :
    ((zpowPartialKerPsi p (k : ℤ) f : boundedSeriesSubalgebra ℚ_[p]).1 : ℚ_[p]⟦X⟧) =
      (PowerSeries.mahlerDerivation ℚ_[p])^[k] (f.1.1 : ℚ_[p]⟦X⟧) := by
  induction k with
  | zero => simp [zpowPartialKerPsi_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, zpowPartialKerPsi_add_apply, zpowPartialKerPsi_one,
      partialEquivKerPsi_apply, coe_partialKerPsi, ih, Function.iterate_succ_apply']

theorem zpowPartialKerPsi_neg_ofNat_ofUnitsMeasure (k : ℕ) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    zpowPartialKerPsi p (-(k : ℤ)) (ofUnitsMeasureKerPsi p ν) =
      ofUnitsMeasureKerPsi p ((invPartialUnitsMeasure p)^[k] ν) := by
  induction k with
  | zero => simp [zpowPartialKerPsi_zero]
  | succ k ih =>
    have hneg : -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) := by omega
    rw [hneg, zpowPartialKerPsi_add_apply, ih, zpowPartialKerPsi_neg_one,
      partialEquivKerPsi_symm_apply, invPartialKerPsi_ofUnitsMeasureKerPsi,
      Function.iterate_succ_apply']

private theorem iterate_partialUnitsMeasure_apply_one (k : ℕ) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    ((partialUnitsMeasure p)^[k] ν) 1 = ν (PadicInt.unitsPowCharacter p k) := by
  induction k generalizing ν with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    congr 1; ext u; simp [PadicInt.unitsPowCharacter_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rw [partialUnitsMeasure_apply]
    congr 1; ext u
    simp [PadicInt.unitsPowCharacter_apply, pow_succ']

private theorem iterate_invPartialUnitsMeasure_apply_one (k : ℕ) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    ((invPartialUnitsMeasure p)^[k] ν) 1 = ν (unitsZPowCharacter p (-(k : ℤ))) := by
  induction k generalizing ν with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero]
    congr 1; ext u; simp [unitsZPowCharacter_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, invPartialUnitsMeasure_apply]
    congr 1; ext u
    simp only [ContinuousMap.coe_mk, unitsZPowCharacter_apply]
    have hexp : (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, hexp]

private theorem constantCoeff_ofUnitsMeasureKerPsi (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    PowerSeries.constantCoeff ((ofUnitsMeasureKerPsi p ν).1.1 : ℚ_[p]⟦X⟧) = (ν 1 : ℚ_[p]) := by
  rw [coe_ofUnitsMeasureKerPsi, constantCoeff_map_padicInt,
    AbstractMeasure.unitsMeasureAmiceEquiv_apply, AbstractMeasure.constantCoeff_amiceTransform,
    AbstractMeasure.map_apply]
  rfl

/-- Exact $\mathbb{Z}$-indexed moment formula: for every unit-group measure
$\nu \in D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ and every $j \in \mathbb{Z}$, evaluating
$\partial^j(\mathcal{A}(\nu))$ at $X = 0$ yields the moment
$\int_{\mathbb{Z}_p^\times} u^j \, d\nu(u)$. -/
theorem constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi (j : ℤ) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    PowerSeries.constantCoeff
        ((zpowPartialKerPsi p j (ofUnitsMeasureKerPsi p ν)).1.1 : ℚ_[p]⟦X⟧) =
      (ν (unitsZPowCharacter p j) : ℚ_[p]) := by
  cases j with
  | ofNat k =>
    have hiter : zpowPartialKerPsi p (k : ℤ) (ofUnitsMeasureKerPsi p ν) =
        ofUnitsMeasureKerPsi p ((partialUnitsMeasure p)^[k] ν) := by
      induction k with
      | zero => simp [zpowPartialKerPsi_zero]
      | succ k ih =>
        rw [Nat.cast_succ, add_comm, zpowPartialKerPsi_add_apply, ih, zpowPartialKerPsi_one,
          partialEquivKerPsi_apply, partialKerPsi_ofUnitsMeasureKerPsi,
          Function.iterate_succ_apply']
    change PowerSeries.constantCoeff
      ((zpowPartialKerPsi p (k : ℤ) (ofUnitsMeasureKerPsi p ν)).1.1 : ℚ_[p]⟦X⟧) =
      (ν (unitsZPowCharacter p (k : ℤ)) : ℚ_[p])
    rw [hiter, constantCoeff_ofUnitsMeasureKerPsi, iterate_partialUnitsMeasure_apply_one,
      unitsZPowCharacter_ofNat]
  | negSucc k =>
    change PowerSeries.constantCoeff
      ((zpowPartialKerPsi p (-((k + 1 : ℕ) : ℤ)) (ofUnitsMeasureKerPsi p ν)).1.1 : ℚ_[p]⟦X⟧) =
      (ν (unitsZPowCharacter p (-((k + 1 : ℕ) : ℤ))) : ℚ_[p])
    rw [zpowPartialKerPsi_neg_ofNat_ofUnitsMeasure, constantCoeff_ofUnitsMeasureKerPsi,
      iterate_invPartialUnitsMeasure_apply_one]

theorem constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi_nat (k : ℕ) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    PowerSeries.constantCoeff
        ((zpowPartialKerPsi p (k : ℤ) (ofUnitsMeasureKerPsi p ν)).1.1 : ℚ_[p]⟦X⟧) =
      (ν (PadicInt.unitsPowCharacter p k) : ℚ_[p]) := by
  rw [constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi, unitsZPowCharacter_ofNat]

/-! ### Iwasawa involution $\iota$ on $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ and
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ -/

private def unitsInvHom : ℤ_[p]ˣ →ₜ* ℤ_[p]ˣ :=
  ContinuousMonoidHom.inv ℤ_[p]ˣ

private theorem unitsInvHom_comp_self :
    (unitsInvHom p).comp (unitsInvHom p) = ContinuousMonoidHom.id ℤ_[p]ˣ := by
  ext u; simp [unitsInvHom]

/-- The Iwasawa involution $\iota : D(\mathbb{Z}_p^\times, \mathbb{Z}_p) \xrightarrow{\sim}
D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ induced by inversion $u \mapsto u^{-1}$ on
$\mathbb{Z}_p^\times$. -/
def iwasawaInvolutionMeasure : D(ℤ_[p]ˣ, ℤ_[p]) ≃ₐ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]) :=
  AlgEquiv.ofAlgHom
    (ContinuousMonoidHom.mapAlgHom (unitsInvHom p))
    (ContinuousMonoidHom.mapAlgHom (unitsInvHom p))
    (by rw [← ContinuousMonoidHom.mapAlgHom_comp, unitsInvHom_comp_self,
      ContinuousMonoidHom.mapAlgHom_id])
    (by rw [← ContinuousMonoidHom.mapAlgHom_comp, unitsInvHom_comp_self,
      ContinuousMonoidHom.mapAlgHom_id])

theorem iwasawaInvolutionMeasure_apply (μ : D(ℤ_[p]ˣ, ℤ_[p])) (f : C(ℤ_[p]ˣ, ℤ_[p])) :
    iwasawaInvolutionMeasure p μ f = μ (f.comp ⟨Inv.inv, continuous_inv⟩) := by
  change ContinuousMonoidHom.mapAlgHom (unitsInvHom p) μ f = _
  rw [ContinuousMonoidHom.mapAlgHom_apply, AbstractMeasure.map_apply]
  rfl

@[simp]
theorem iwasawaInvolutionMeasure_involutive (μ : D(ℤ_[p]ˣ, ℤ_[p])) :
    iwasawaInvolutionMeasure p (iwasawaInvolutionMeasure p μ) = μ :=
  (iwasawaInvolutionMeasure p).left_inv μ

@[simp]
theorem iwasawaInvolutionMeasure_dirac (u : ℤ_[p]ˣ) :
    iwasawaInvolutionMeasure p (AbstractMeasure.dirac ℤ_[p] u) =
      AbstractMeasure.dirac ℤ_[p] u⁻¹ := by
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [iwasawaInvolutionMeasure_apply, AbstractMeasure.dirac_apply, AbstractMeasure.dirac_apply]
  rfl

theorem iwasawaInvolutionMeasure_apply_zpow (μ : D(ℤ_[p]ˣ, ℤ_[p])) (j : ℤ) :
    iwasawaInvolutionMeasure p μ (unitsZPowCharacter p j) =
      μ (unitsZPowCharacter p (-j)) := by
  rw [iwasawaInvolutionMeasure_apply]
  congr 1; ext u
  simp [unitsZPowCharacter_apply]

theorem iwasawaInvolutionMeasure_apply_pow (μ : D(ℤ_[p]ˣ, ℤ_[p])) (k : ℕ) :
    iwasawaInvolutionMeasure p μ (PadicInt.unitsPowCharacter p k) =
      μ (unitsZPowCharacter p (-(k : ℤ))) := by
  rw [← unitsZPowCharacter_ofNat, iwasawaInvolutionMeasure_apply_zpow]

private theorem iwasawaInvolutionMeasure_comp_partialUnitsMeasure :
    (iwasawaInvolutionMeasure p).toLinearMap ∘ₗ partialUnitsMeasure p =
      invPartialUnitsMeasure p ∘ₗ (iwasawaInvolutionMeasure p).toLinearMap := by
  ext1 ν
  apply AbstractMeasure.ext fun f ↦ ?_
  change iwasawaInvolutionMeasure p (partialUnitsMeasure p ν) f =
    invPartialUnitsMeasure p (iwasawaInvolutionMeasure p ν) f
  rw [iwasawaInvolutionMeasure_apply, partialUnitsMeasure_apply, invPartialUnitsMeasure_apply,
    iwasawaInvolutionMeasure_apply]
  congr 1

private theorem iwasawaInvolutionMeasure_comp_invPartialUnitsMeasure :
    (iwasawaInvolutionMeasure p).toLinearMap ∘ₗ invPartialUnitsMeasure p =
      partialUnitsMeasure p ∘ₗ (iwasawaInvolutionMeasure p).toLinearMap := by
  ext1 ν
  apply AbstractMeasure.ext fun f ↦ ?_
  change iwasawaInvolutionMeasure p (invPartialUnitsMeasure p ν) f =
    partialUnitsMeasure p (iwasawaInvolutionMeasure p ν) f
  rw [iwasawaInvolutionMeasure_apply, invPartialUnitsMeasure_apply, partialUnitsMeasure_apply,
    iwasawaInvolutionMeasure_apply]
  congr 1

/-- The Iwasawa involution $\iota : \Lambda_{\mathbb{Q}_p}^{\psi = 0} \xrightarrow{\sim}
\Lambda_{\mathbb{Q}_p}^{\psi =
  0}$ extending `iwasawaInvolutionMeasure p` $\mathbb{Q}_p$-linearly. -/
def iwasawaInvolutionKerPsi : kerPsiBounded p ≃ₗ[ℚ_[p]] kerPsiBounded p :=
  LinearEquiv.ofLinearMap
    (liftUnitsMeasureEndo p (iwasawaInvolutionMeasure p).toLinearMap)
    (liftUnitsMeasureEndo p (iwasawaInvolutionMeasure p).toLinearMap)
    (by
      rw [← liftUnitsMeasureEndo_comp]
      have hid : (iwasawaInvolutionMeasure p).toLinearMap ∘ₗ
          (iwasawaInvolutionMeasure p).toLinearMap = LinearMap.id := by
        ext1 μ; exact iwasawaInvolutionMeasure_involutive p μ
      rw [hid, liftUnitsMeasureEndo_id])
    (by
      rw [← liftUnitsMeasureEndo_comp]
      have hid : (iwasawaInvolutionMeasure p).toLinearMap ∘ₗ
          (iwasawaInvolutionMeasure p).toLinearMap = LinearMap.id := by
        ext1 μ; exact iwasawaInvolutionMeasure_involutive p μ
      rw [hid, liftUnitsMeasureEndo_id])

@[simp]
theorem iwasawaInvolutionKerPsi_ofUnitsMeasureKerPsi (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    iwasawaInvolutionKerPsi p (ofUnitsMeasureKerPsi p ν) =
      ofUnitsMeasureKerPsi p (iwasawaInvolutionMeasure p ν) :=
  liftUnitsMeasureEndo_ofUnitsMeasureKerPsi p (iwasawaInvolutionMeasure p).toLinearMap ν

@[simp]
theorem iwasawaInvolutionKerPsi_involutive (f : kerPsiBounded p) :
    iwasawaInvolutionKerPsi p (iwasawaInvolutionKerPsi p f) = f :=
  (iwasawaInvolutionKerPsi p).left_inv f

theorem constantCoeff_iwasawaInvolutionKerPsi (f : kerPsiBounded p) :
    PowerSeries.constantCoeff ((iwasawaInvolutionKerPsi p f).1.1 : ℚ_[p]⟦X⟧) =
      PowerSeries.constantCoeff (f.1.1 : ℚ_[p]⟦X⟧) := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hf : f = ((p : ℚ_[p]) ^ k)⁻¹ • ofUnitsMeasureKerPsi p ν := by
    rw [← hν, inv_smul_smul₀ hpk]
  rw [hf, LinearEquiv.map_smul]
  change PowerSeries.constantCoeff
      (((p : ℚ_[p]) ^ k)⁻¹ •
        ((iwasawaInvolutionKerPsi p (ofUnitsMeasureKerPsi p ν)).1.1 : ℚ_[p]⟦X⟧)) =
    PowerSeries.constantCoeff
      (((p : ℚ_[p]) ^ k)⁻¹ • ((ofUnitsMeasureKerPsi p ν).1.1 : ℚ_[p]⟦X⟧))
  rw [iwasawaInvolutionKerPsi_ofUnitsMeasureKerPsi, PowerSeries.constantCoeff_smul,
    PowerSeries.constantCoeff_smul, constantCoeff_ofUnitsMeasureKerPsi,
    constantCoeff_ofUnitsMeasureKerPsi, iwasawaInvolutionMeasure_apply]
  rfl

private theorem zpowPartialKerPsi_succ_nat (k : ℕ) (f : kerPsiBounded p) :
    zpowPartialKerPsi p ((k + 1 : ℕ) : ℤ) f = partialKerPsi p (zpowPartialKerPsi p (k : ℤ) f) := by
  have hpos : ((k + 1 : ℕ) : ℤ) = (1 : ℤ) + (k : ℤ) := by omega
  rw [hpos, zpowPartialKerPsi_add_apply, zpowPartialKerPsi_one, partialEquivKerPsi_apply]

private theorem zpowPartialKerPsi_neg_succ_nat (k : ℕ) (f : kerPsiBounded p) :
    zpowPartialKerPsi p (-((k + 1 : ℕ) : ℤ)) f =
      invPartialKerPsi p (zpowPartialKerPsi p (-(k : ℤ)) f) := by
  have hneg : -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) := by omega
  rw [hneg, zpowPartialKerPsi_add_apply, zpowPartialKerPsi_neg_one, partialEquivKerPsi_symm_apply]

/-- Commutation between the Iwasawa involution $\iota$ and cyclotomic differential twists
$\partial^j$: $\iota(\partial^j f) = \partial^{-j}(\iota f)$ for all $j \in \mathbb{Z}$. -/
theorem iwasawaInvolutionKerPsi_zpowPartial (j : ℤ) (f : kerPsiBounded p) :
    iwasawaInvolutionKerPsi p (zpowPartialKerPsi p j f) =
      zpowPartialKerPsi p (-j) (iwasawaInvolutionKerPsi p f) := by
  have h1 : ∀ g : kerPsiBounded p,
      iwasawaInvolutionKerPsi p (partialKerPsi p g) =
        invPartialKerPsi p (iwasawaInvolutionKerPsi p g) := by
    intro g
    have hcomp := congrArg (liftUnitsMeasureEndo p)
      (iwasawaInvolutionMeasure_comp_partialUnitsMeasure p)
    rw [liftUnitsMeasureEndo_comp, liftUnitsMeasureEndo_comp,
      ← partialKerPsi_eq_liftUnitsMeasureEndo] at hcomp
    exact LinearMap.congr_fun hcomp g
  have hm1 : ∀ g : kerPsiBounded p,
      iwasawaInvolutionKerPsi p (invPartialKerPsi p g) =
        partialKerPsi p (iwasawaInvolutionKerPsi p g) := by
    intro g
    have hcomp := congrArg (liftUnitsMeasureEndo p)
      (iwasawaInvolutionMeasure_comp_invPartialUnitsMeasure p)
    rw [liftUnitsMeasureEndo_comp, liftUnitsMeasureEndo_comp,
      ← partialKerPsi_eq_liftUnitsMeasureEndo] at hcomp
    exact LinearMap.congr_fun hcomp g
  cases j with
  | ofNat k =>
    change iwasawaInvolutionKerPsi p (zpowPartialKerPsi p (k : ℤ) f) =
      zpowPartialKerPsi p (-(k : ℤ)) (iwasawaInvolutionKerPsi p f)
    induction k with
    | zero => simp [zpowPartialKerPsi_zero]
    | succ k ih =>
      rw [zpowPartialKerPsi_succ_nat, h1, ih, ← zpowPartialKerPsi_neg_succ_nat]
  | negSucc k =>
    change iwasawaInvolutionKerPsi p (zpowPartialKerPsi p (-((k + 1 : ℕ) : ℤ)) f) =
      zpowPartialKerPsi p ((k + 1 : ℕ) : ℤ) (iwasawaInvolutionKerPsi p f)
    have hneg_all : ∀ n : ℕ,
        iwasawaInvolutionKerPsi p (zpowPartialKerPsi p (-(n : ℤ)) f) =
          zpowPartialKerPsi p (n : ℤ) (iwasawaInvolutionKerPsi p f) := by
      intro n
      induction n with
      | zero => simp [zpowPartialKerPsi_zero]
      | succ n ih =>
        rw [zpowPartialKerPsi_neg_succ_nat, hm1, ih, ← zpowPartialKerPsi_succ_nat]
    exact hneg_all (k + 1)

/-- Evaluation at $X = 0$ exchanges $\partial^j \circ \iota$ with $\partial^{-j}$:
$(\partial^j(\iota f))(0) = (\partial^{-j} f)(0)$ for all $j \in \mathbb{Z}$. -/
theorem constantCoeff_zpowPartialKerPsi_iwasawaInvolutionKerPsi (j : ℤ) (f : kerPsiBounded p) :
    PowerSeries.constantCoeff
        ((zpowPartialKerPsi p j (iwasawaInvolutionKerPsi p f)).1.1 : ℚ_[p]⟦X⟧) =
      PowerSeries.constantCoeff ((zpowPartialKerPsi p (-j) f).1.1 : ℚ_[p]⟦X⟧) := by
  have h := iwasawaInvolutionKerPsi_zpowPartial p (-j) f
  rw [neg_neg] at h
  rw [← h, constantCoeff_iwasawaInvolutionKerPsi]

/-! ### $\Gamma = \mathbb{Z}_p^\times$-action on $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$ and
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ -/

private theorem map_mulLeft_comp (u v : ℤ_[p]ˣ) :
    (AbstractMeasure.map (R := ℤ_[p]) (E := ℤ_[p]) (ContinuousMap.mulLeft u)) ∘ₗ
      (AbstractMeasure.map (R := ℤ_[p]) (E := ℤ_[p]) (ContinuousMap.mulLeft v)) =
      AbstractMeasure.map (R := ℤ_[p]) (E := ℤ_[p]) (ContinuousMap.mulLeft (u * v)) := by
  ext1 μ
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, AbstractMeasure.map_apply, AbstractMeasure.map_apply,
    AbstractMeasure.map_apply]
  congr 1; ext w
  simp [ContinuousMap.mulLeft, mul_assoc]

private theorem map_mulLeft_one :
    (AbstractMeasure.map (R := ℤ_[p]) (E := ℤ_[p]) (ContinuousMap.mulLeft (1 : ℤ_[p]ˣ))) =
      LinearMap.id := by
  ext1 μ
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [AbstractMeasure.map_apply, LinearMap.id_apply]
  congr 1; ext w
  simp [ContinuousMap.mulLeft]

/-- The $\Gamma = \mathbb{Z}_p^\times$-action on unit-group measures
$D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$, defined by pushforward along left multiplication
$v \mapsto u v$. -/
def gammaActUnitsMeasure (u : ℤ_[p]ˣ) :
    D(ℤ_[p]ˣ, ℤ_[p]) ≃ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p]) :=
  LinearEquiv.ofLinearMap
    (AbstractMeasure.map (ContinuousMap.mulLeft u))
    (AbstractMeasure.map (ContinuousMap.mulLeft u⁻¹))
    (by rw [map_mulLeft_comp, mul_inv_cancel, map_mulLeft_one])
    (by rw [map_mulLeft_comp, inv_mul_cancel, map_mulLeft_one])

@[simp]
theorem gammaActUnitsMeasure_apply (u : ℤ_[p]ˣ) (μ : D(ℤ_[p]ˣ, ℤ_[p])) (f : C(ℤ_[p]ˣ, ℤ_[p])) :
    gammaActUnitsMeasure p u μ f = μ (f.comp (ContinuousMap.mulLeft u)) := by
  change AbstractMeasure.map (ContinuousMap.mulLeft u) μ f = _
  rw [AbstractMeasure.map_apply]

@[simp]
theorem gammaActUnitsMeasure_dirac (u v : ℤ_[p]ˣ) :
    gammaActUnitsMeasure p u (AbstractMeasure.dirac ℤ_[p] v) =
      AbstractMeasure.dirac ℤ_[p] (u * v) := by
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [gammaActUnitsMeasure_apply, AbstractMeasure.dirac_apply, AbstractMeasure.dirac_apply]
  rfl

@[simp]
theorem gammaActUnitsMeasure_one (μ : D(ℤ_[p]ˣ, ℤ_[p])) :
    gammaActUnitsMeasure p 1 μ = μ := by
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [gammaActUnitsMeasure_apply]
  congr 1; ext v
  simp [ContinuousMap.mulLeft]

theorem gammaActUnitsMeasure_mul (u v : ℤ_[p]ˣ) (μ : D(ℤ_[p]ˣ, ℤ_[p])) :
    gammaActUnitsMeasure p (u * v) μ =
      gammaActUnitsMeasure p u (gammaActUnitsMeasure p v μ) := by
  apply AbstractMeasure.ext fun f ↦ ?_
  rw [gammaActUnitsMeasure_apply, gammaActUnitsMeasure_apply, gammaActUnitsMeasure_apply]
  congr 1; ext w
  simp [ContinuousMap.mulLeft, mul_assoc]

private theorem partialUnitsMeasure_comp_gammaActUnitsMeasure (u : ℤ_[p]ˣ) :
    partialUnitsMeasure p ∘ₗ (gammaActUnitsMeasure p u).toLinearMap =
      (u : ℤ_[p]) • ((gammaActUnitsMeasure p u).toLinearMap ∘ₗ partialUnitsMeasure p) := by
  ext1 ν
  apply AbstractMeasure.ext fun f ↦ ?_
  change partialUnitsMeasure p (gammaActUnitsMeasure p u ν) f =
    (u : ℤ_[p]) * gammaActUnitsMeasure p u (partialUnitsMeasure p ν) f
  rw [partialUnitsMeasure_apply, gammaActUnitsMeasure_apply, gammaActUnitsMeasure_apply,
    partialUnitsMeasure_apply, ← smul_eq_mul, ← map_smul]
  congr 1; ext v
  simp [ContinuousMap.mulLeft, mul_assoc]

private theorem invPartialUnitsMeasure_comp_gammaActUnitsMeasure (u : ℤ_[p]ˣ) :
    invPartialUnitsMeasure p ∘ₗ (gammaActUnitsMeasure p u).toLinearMap =
      ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
        ((gammaActUnitsMeasure p u).toLinearMap ∘ₗ invPartialUnitsMeasure p) := by
  ext1 ν
  apply AbstractMeasure.ext fun f ↦ ?_
  change invPartialUnitsMeasure p (gammaActUnitsMeasure p u ν) f =
    ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * gammaActUnitsMeasure p u (invPartialUnitsMeasure p ν) f
  rw [invPartialUnitsMeasure_apply, gammaActUnitsMeasure_apply, gammaActUnitsMeasure_apply,
    invPartialUnitsMeasure_apply, ← smul_eq_mul, ← map_smul]
  congr 1; ext v
  simp [ContinuousMap.mulLeft, mul_assoc, mul_left_comm]

private theorem iwasawaInvolutionMeasure_comp_gammaActUnitsMeasure (u : ℤ_[p]ˣ) :
    (iwasawaInvolutionMeasure p).toLinearMap ∘ₗ (gammaActUnitsMeasure p u).toLinearMap =
      (gammaActUnitsMeasure p u⁻¹).toLinearMap ∘ₗ (iwasawaInvolutionMeasure p).toLinearMap := by
  ext1 ν
  apply AbstractMeasure.ext fun f ↦ ?_
  change iwasawaInvolutionMeasure p (gammaActUnitsMeasure p u ν) f =
    gammaActUnitsMeasure p u⁻¹ (iwasawaInvolutionMeasure p ν) f
  rw [iwasawaInvolutionMeasure_apply, gammaActUnitsMeasure_apply, gammaActUnitsMeasure_apply,
    iwasawaInvolutionMeasure_apply]
  congr 1; ext v
  simp [ContinuousMap.mulLeft, mul_comm]

/-- The $\Gamma = \mathbb{Z}_p^\times$-action on $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ lifted
$\mathbb{Q}_p$-linearly from `gammaActUnitsMeasure p u`. -/
def gammaActKerPsi (u : ℤ_[p]ˣ) : kerPsiBounded p ≃ₗ[ℚ_[p]] kerPsiBounded p :=
  LinearEquiv.ofLinearMap
    (liftUnitsMeasureEndo p (gammaActUnitsMeasure p u).toLinearMap)
    (liftUnitsMeasureEndo p (gammaActUnitsMeasure p u⁻¹).toLinearMap)
    (by
      rw [← liftUnitsMeasureEndo_comp]
      have hid : (gammaActUnitsMeasure p u).toLinearMap ∘ₗ
          (gammaActUnitsMeasure p u⁻¹).toLinearMap = LinearMap.id := by
        ext1 μ
        change gammaActUnitsMeasure p u (gammaActUnitsMeasure p u⁻¹ μ) = μ
        rw [← gammaActUnitsMeasure_mul, mul_inv_cancel, gammaActUnitsMeasure_one]
      rw [hid, liftUnitsMeasureEndo_id])
    (by
      rw [← liftUnitsMeasureEndo_comp]
      have hid : (gammaActUnitsMeasure p u⁻¹).toLinearMap ∘ₗ
          (gammaActUnitsMeasure p u).toLinearMap = LinearMap.id := by
        ext1 μ
        change gammaActUnitsMeasure p u⁻¹ (gammaActUnitsMeasure p u μ) = μ
        rw [← gammaActUnitsMeasure_mul, inv_mul_cancel, gammaActUnitsMeasure_one]
      rw [hid, liftUnitsMeasureEndo_id])

@[simp]
theorem gammaActKerPsi_ofUnitsMeasureKerPsi (u : ℤ_[p]ˣ) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    gammaActKerPsi p u (ofUnitsMeasureKerPsi p ν) =
      ofUnitsMeasureKerPsi p (gammaActUnitsMeasure p u ν) :=
  liftUnitsMeasureEndo_ofUnitsMeasureKerPsi p (gammaActUnitsMeasure p u).toLinearMap ν

@[simp]
theorem gammaActKerPsi_one (f : kerPsiBounded p) :
    gammaActKerPsi p 1 f = f := by
  have hid : (gammaActUnitsMeasure p 1).toLinearMap = LinearMap.id := by
    ext1 μ; exact gammaActUnitsMeasure_one p μ
  change liftUnitsMeasureEndo p (gammaActUnitsMeasure p 1).toLinearMap f = f
  rw [hid, liftUnitsMeasureEndo_id, LinearMap.id_apply]

theorem gammaActKerPsi_mul (u v : ℤ_[p]ˣ) (f : kerPsiBounded p) :
    gammaActKerPsi p (u * v) f = gammaActKerPsi p u (gammaActKerPsi p v f) := by
  have hcomp : (gammaActUnitsMeasure p (u * v)).toLinearMap =
      (gammaActUnitsMeasure p u).toLinearMap ∘ₗ (gammaActUnitsMeasure p v).toLinearMap := by
    ext1 μ; exact gammaActUnitsMeasure_mul p u v μ
  change liftUnitsMeasureEndo p (gammaActUnitsMeasure p (u * v)).toLinearMap f =
    liftUnitsMeasureEndo p (gammaActUnitsMeasure p u).toLinearMap
      (liftUnitsMeasureEndo p (gammaActUnitsMeasure p v).toLinearMap f)
  rw [hcomp, liftUnitsMeasureEndo_comp, LinearMap.comp_apply]

theorem constantCoeff_gammaActKerPsi (u : ℤ_[p]ˣ) (f : kerPsiBounded p) :
    PowerSeries.constantCoeff ((gammaActKerPsi p u f).1.1 : ℚ_[p]⟦X⟧) =
      PowerSeries.constantCoeff (f.1.1 : ℚ_[p]⟦X⟧) := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k, ν, hν⟩
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hf : f = ((p : ℚ_[p]) ^ k)⁻¹ • ofUnitsMeasureKerPsi p ν := by
    rw [← hν, inv_smul_smul₀ hpk]
  rw [hf, LinearEquiv.map_smul]
  change PowerSeries.constantCoeff
      (((p : ℚ_[p]) ^ k)⁻¹ •
        ((gammaActKerPsi p u (ofUnitsMeasureKerPsi p ν)).1.1 : ℚ_[p]⟦X⟧)) =
    PowerSeries.constantCoeff
      (((p : ℚ_[p]) ^ k)⁻¹ • ((ofUnitsMeasureKerPsi p ν).1.1 : ℚ_[p]⟦X⟧))
  rw [gammaActKerPsi_ofUnitsMeasureKerPsi, PowerSeries.constantCoeff_smul,
    PowerSeries.constantCoeff_smul, constantCoeff_ofUnitsMeasureKerPsi,
    constantCoeff_ofUnitsMeasureKerPsi, gammaActUnitsMeasure_apply]
  rfl

private theorem padicInt_coe_unit_inv (u : ℤ_[p]ˣ) :
    (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p])⁻¹ := by
  have hu : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr u.ne_zero
  apply mul_left_cancel₀ hu
  rw [mul_inv_cancel₀ hu, ← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, PadicInt.coe_one]

private theorem partialKerPsi_gammaActKerPsi (u : ℤ_[p]ˣ) (g : kerPsiBounded p) :
    partialKerPsi p (gammaActKerPsi p u g) =
      ((u : ℤ_[p]) : ℚ_[p]) • gammaActKerPsi p u (partialKerPsi p g) := by
  have hcomp := congrArg (liftUnitsMeasureEndo p)
    (partialUnitsMeasure_comp_gammaActUnitsMeasure p u)
  rw [liftUnitsMeasureEndo_comp, liftUnitsMeasureEndo_smul, liftUnitsMeasureEndo_comp,
    ← partialKerPsi_eq_liftUnitsMeasureEndo] at hcomp
  exact LinearMap.congr_fun hcomp g

private theorem invPartialKerPsi_gammaActKerPsi (u : ℤ_[p]ˣ) (g : kerPsiBounded p) :
    invPartialKerPsi p (gammaActKerPsi p u g) =
      ((u : ℤ_[p]) : ℚ_[p])⁻¹ • gammaActKerPsi p u (invPartialKerPsi p g) := by
  have hcomp := congrArg (liftUnitsMeasureEndo p)
    (invPartialUnitsMeasure_comp_gammaActUnitsMeasure p u)
  rw [liftUnitsMeasureEndo_comp, liftUnitsMeasureEndo_smul, liftUnitsMeasureEndo_comp,
    padicInt_coe_unit_inv] at hcomp
  exact LinearMap.congr_fun hcomp g

private theorem gammaActKerPsi_zpowPartial_nat (u : ℤ_[p]ˣ) (k : ℕ) (f : kerPsiBounded p) :
    zpowPartialKerPsi p (k : ℤ) (gammaActKerPsi p u f) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ (k : ℤ) • gammaActKerPsi p u (zpowPartialKerPsi p (k : ℤ) f) := by
  induction k with
  | zero => simp [zpowPartialKerPsi_zero]
  | succ k ih =>
    have hu : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr u.ne_zero
    rw [zpowPartialKerPsi_succ_nat, ih, LinearMap.map_smul, partialKerPsi_gammaActKerPsi,
      smul_smul, ← zpowPartialKerPsi_succ_nat, Nat.cast_succ, zpow_add₀ hu, zpow_one, mul_comm]

private theorem gammaActKerPsi_zpowPartial_neg_nat (u : ℤ_[p]ˣ) (k : ℕ) (f : kerPsiBounded p) :
    zpowPartialKerPsi p (-(k : ℤ)) (gammaActKerPsi p u f) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ (-(k : ℤ)) •
        gammaActKerPsi p u (zpowPartialKerPsi p (-(k : ℤ)) f) := by
  induction k with
  | zero => simp [zpowPartialKerPsi_zero]
  | succ k ih =>
    have hu : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr u.ne_zero
    have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) := by omega
    rw [zpowPartialKerPsi_neg_succ_nat, ih, LinearMap.map_smul, invPartialKerPsi_gammaActKerPsi,
      smul_smul, ← zpowPartialKerPsi_neg_succ_nat, hexp, zpow_add₀ hu, zpow_neg_one, mul_comm]

/-- Equivariance of cyclotomic differential twists $\partial^j$ under the $\Gamma$-action:
$\partial^j(\sigma_u f) = u^j \cdot \sigma_u(\partial^j f)$ for all $u \in \mathbb{Z}_p^\times$
and $j \in \mathbb{Z}$. -/
theorem gammaActKerPsi_zpowPartial (u : ℤ_[p]ˣ) (j : ℤ) (f : kerPsiBounded p) :
    zpowPartialKerPsi p j (gammaActKerPsi p u f) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ j • gammaActKerPsi p u (zpowPartialKerPsi p j f) := by
  cases j with
  | ofNat k => exact gammaActKerPsi_zpowPartial_nat p u k f
  | negSucc k => exact gammaActKerPsi_zpowPartial_neg_nat p u (k + 1) f

/-- Evaluation at $X = 0$ of $\partial^j(\sigma_u f)$ scales by $u^j$:
$(\partial^j(\sigma_u f))(0) = u^j (\partial^j f)(0)$ for all $u \in \mathbb{Z}_p^\times$ and
$j \in \mathbb{Z}$. -/
theorem constantCoeff_zpowPartialKerPsi_gammaActKerPsi (u : ℤ_[p]ˣ) (j : ℤ)
    (f : kerPsiBounded p) :
    PowerSeries.constantCoeff
        ((zpowPartialKerPsi p j (gammaActKerPsi p u f)).1.1 : ℚ_[p]⟦X⟧) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ j *
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j f).1.1 : ℚ_[p]⟦X⟧) := by
  rw [gammaActKerPsi_zpowPartial]
  change PowerSeries.constantCoeff
      (((u : ℤ_[p]) : ℚ_[p]) ^ j •
        ((gammaActKerPsi p u (zpowPartialKerPsi p j f)).1.1 : ℚ_[p]⟦X⟧)) = _
  rw [PowerSeries.constantCoeff_smul, constantCoeff_gammaActKerPsi, smul_eq_mul]

/-- Conjugation of the $\Gamma$-action by the Iwasawa involution $\iota$:
$\iota(\sigma_u f) = \sigma_{u^{-1}}(\iota f)$ for all $u \in \mathbb{Z}_p^\times$. -/
theorem iwasawaInvolutionKerPsi_gammaAct (u : ℤ_[p]ˣ) (f : kerPsiBounded p) :
    iwasawaInvolutionKerPsi p (gammaActKerPsi p u f) =
      gammaActKerPsi p u⁻¹ (iwasawaInvolutionKerPsi p f) := by
  have hcomp := congrArg (liftUnitsMeasureEndo p)
    (iwasawaInvolutionMeasure_comp_gammaActUnitsMeasure p u)
  rw [liftUnitsMeasureEndo_comp, liftUnitsMeasureEndo_comp] at hcomp
  exact LinearMap.congr_fun hcomp f

/-! ### Non-vacuity witness on a Dirac unit measure -/

private theorem isUnit_one_add_p : IsUnit (1 + (p : ℤ_[p])) := by
  rw [PadicInt.isUnit_iff]
  have hp_norm : ‖(p : ℤ_[p])‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_one, PadicInt.norm_p]
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    exact inv_lt_one_of_one_lt₀ hp_gt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hp_norm),
    max_eq_left hp_norm.le, norm_one]

/-- Concrete non-vacuity witness for `zpowPartialKerPsi`, `gammaActKerPsi`, and
`iwasawaInvolutionKerPsi`: on the Dirac measure at $u = 1 + p \in \mathbb{Z}_p^\times$,
$(\partial^{-1} \delta_u)(0) = (\partial(\iota \delta_u))(0) = (1 + p)^{-1} \neq 0$ and
$(\partial(\sigma_u \delta_u))(0) = (1 + p)^2 \neq 0$ in $\mathbb{Q}_p$. -/
theorem kerPsiTwists_dirac_witness :
    ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      PowerSeries.constantCoeff ((zpowPartialKerPsi p (-1) f).1.1 : ℚ_[p]⟦X⟧) =
          (1 + (p : ℚ_[p]))⁻¹ ∧
        PowerSeries.constantCoeff
            ((zpowPartialKerPsi p 1 (iwasawaInvolutionKerPsi p f)).1.1 : ℚ_[p]⟦X⟧) =
          (1 + (p : ℚ_[p]))⁻¹ ∧
        PowerSeries.constantCoeff
            ((zpowPartialKerPsi p 1 (gammaActKerPsi p u f)).1.1 : ℚ_[p]⟦X⟧) =
          (1 + (p : ℚ_[p])) ^ 2 ∧
        (1 + (p : ℚ_[p]))⁻¹ ≠ 0 := by
  let u : ℤ_[p]ˣ := (isUnit_one_add_p p).unit
  have hu_int : (u : ℤ_[p]) = 1 + (p : ℤ_[p]) := (isUnit_one_add_p p).unit_spec
  have hu_val : ((u : ℤ_[p]) : ℚ_[p]) = 1 + (p : ℚ_[p]) := by
    rw [hu_int]; push_cast; rfl
  have hu_ne : (1 + (p : ℚ_[p])) ≠ 0 := by
    rw [← hu_val]
    exact PadicInt.coe_ne_zero.mpr u.ne_zero
  refine ⟨u, hu_int, ?_⟩
  dsimp only
  set f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
  have h1 : PowerSeries.constantCoeff ((zpowPartialKerPsi p (-1) f).1.1 : ℚ_[p]⟦X⟧) =
      (1 + (p : ℚ_[p]))⁻¹ := by
    rw [constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi, AbstractMeasure.dirac_apply]
    change (((unitsZPowCharacter p (-1) u : ℤ_[p]) : ℚ_[p])) = (1 + (p : ℚ_[p]))⁻¹
    rw [unitsZPowCharacter_apply, zpow_neg_one, padicInt_coe_unit_inv, hu_val]
  have h2 : PowerSeries.constantCoeff
        ((zpowPartialKerPsi p 1 (iwasawaInvolutionKerPsi p f)).1.1 : ℚ_[p]⟦X⟧) =
      (1 + (p : ℚ_[p]))⁻¹ := by
    rw [constantCoeff_zpowPartialKerPsi_iwasawaInvolutionKerPsi, h1]
  have h3 : PowerSeries.constantCoeff
        ((zpowPartialKerPsi p 1 (gammaActKerPsi p u f)).1.1 : ℚ_[p]⟦X⟧) =
      (1 + (p : ℚ_[p])) ^ 2 := by
    rw [constantCoeff_zpowPartialKerPsi_gammaActKerPsi,
      constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi, AbstractMeasure.dirac_apply]
    change ((u : ℤ_[p]) : ℚ_[p]) ^ (1 : ℤ) * ((unitsZPowCharacter p 1 u : ℤ_[p]) : ℚ_[p]) =
      (1 + (p : ℚ_[p])) ^ 2
    rw [unitsZPowCharacter_apply, zpow_one, zpow_one, hu_val, sq]
  exact ⟨h1, h2, h3, inv_ne_zero hu_ne⟩

end KerPsiBounded

end SyntomicRegulator
