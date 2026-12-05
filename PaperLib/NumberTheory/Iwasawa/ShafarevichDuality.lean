module

public import PaperLib.NumberTheory.Iwasawa.ModShafarevich

import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm

/-!
# Dual Shafarevich–Tate Torsion Finiteness from `ℓ`-Adic Degree-Two Finiteness

For a number field $F$, an odd prime $\ell \ne 2$, finite $S \supseteq S_\ell$, and $i \ge 2$,
building on finite-level Shafarevich–Tate Poitou–Tate annihilation,
    this module proves unconditionally
from standard Lean axioms that finiteness of $H^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i))$
implies finiteness of $\Sha^1(\mathcal{O}_{F, S}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(1 - i))$.

## Main declarations
* `Iwasawa.finite_unramifiedOutsideTateShafarevich_of_finite_h2`.
-/
public section
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ContCohomology
open scoped AdicCompletionExtension IntermediateField NumberField Pointwise
namespace PaperLib.NumberTheory.Iwasawa
universe u

section DualTorsionFiniteness

private def cyclotomicZpChar (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Field.absoluteGaloisGroup K →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((padicIntUnitsEquivZModUnitsProd p :
        ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p])).comp
      (continuousLocalCyclotomicCharacter p K))

private theorem cyclotomicZpChar_apply (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (σ : Field.absoluteGaloisGroup K) :
    cyclotomicZpChar p K σ =
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 := by
  simp [cyclotomicZpChar, continuousLocalCyclotomicCharacter_apply]

private theorem exists_cyclotomicZpChar_adicCompletion_ne_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ h : Field.absoluteGaloisGroup (v.adicCompletion F),
      cyclotomicZpChar ℓ (v.adicCompletion F) h ≠ 1 := by
  by_contra h_all
  push Not at h_all
  let K := v.adicCompletion F
  have h_inst1 : NeZero (ℓ ^ padicUnitsDepth ℓ) := ⟨(pow_pos hℓ.out.pos _).ne'⟩
  let M := Nat.card (ZMod (ℓ ^ padicUnitsDepth ℓ))ˣ
  obtain ⟨r, hr_dvd, _⟩ := ((IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion.{u}
    hℓ.out (M + 1) v).and (Filter.eventually_ge_atTop 1)).exists
  have hlr_pos : 0 < ℓ ^ r := pow_pos hℓ.out.pos r
  have h_inst2 : NeZero (ℓ ^ r) := ⟨hlr_pos.ne'⟩
  let ζbar : AlgebraicClosure F := (primRootTower ℓ F r).1
  have hζbar : IsPrimitiveRoot ζbar (ℓ ^ r) := (primRootTower ℓ F r).2
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζbar}
  have h_inst3 : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional ((hζbar.isIntegral hlr_pos).tower_top)
  have h_inst4 : NumberField E := NumberField.of_module_finite F E
  have h_inst5 : IsCyclotomicExtension {ℓ ^ r} F E :=
    hζbar.intermediateField_adjoin_isCyclotomicExtension F
  have h_inst6 : IsGalois F E := IsCyclotomicExtension.isGalois {ℓ ^ r} F E
  obtain ⟨w, hw_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) v
  have h_inst7 : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_under.symm⟩
  have hdvd_card : ℓ ^ (M + 1) ∣ Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) :=
    HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w ▸ hr_dvd E w
  have hM_lt : M < Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) :=
    lt_of_lt_of_le ((Nat.lt_succ_self M).trans_le (Nat.le_of_lt (Nat.lt_pow_self hℓ.out.one_lt)))
      (Nat.le_of_dvd Nat.card_pos hdvd_card)
  let κ_w : w.adicCompletion E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let x_inst8 : Algebra (w.adicCompletion E) (AlgebraicClosure K) := κ_w.toRingHom.toAlgebra
  have h_inst9 : IsScalarTower K (w.adicCompletion E) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (κ_w.commutes x).symm
  let ζ_E : E := ⟨ζbar, IntermediateField.mem_adjoin_simple_self F ζbar⟩
  have hζ_E_pow : ζ_E ^ ℓ ^ r = 1 := Subtype.ext hζbar.pow_eq_one
  let z_K : AlgebraicClosure K := κ_w (algebraMap E (w.adicCompletion E) ζ_E)
  have hz_K_pow : z_K ^ ℓ ^ r = 1 := by simp [z_K, ← map_pow, hζ_E_pow]
  let liftD (τ : MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) : Field.absoluteGaloisGroup K :=
    ((HeightOneSpectrum.decompositionHom v w τ).liftNormal (AlgebraicClosure K)).restrictScalars K
  let toZModUnit (τ : MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) :
      (ZMod (ℓ ^ padicUnitsDepth ℓ))ˣ :=
    (padicIntUnitsEquivZModUnitsProd ℓ (localCyclotomicCharacter ℓ K (liftD τ))).1
  have hinj : Function.Injective toZModUnit := fun τ₁ τ₂ h_eq ↦ by
    have hchar_eq : localCyclotomicCharacter ℓ K (liftD τ₁) =
        localCyclotomicCharacter ℓ K (liftD τ₂) :=
      (padicIntUnitsEquivZModUnitsProd ℓ).injective <| Prod.ext h_eq <| by
        have h21 := h_all (liftD τ₁)
        have h22 := h_all (liftD τ₂)
        rw [cyclotomicZpChar_apply] at h21 h22
        exact h21.trans h22.symm
    have hz_act : ∀ τ : MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal,
        κ_w (algebraMap E (w.adicCompletion E) (τ.1 ζ_E)) =
          z_K ^ (((localCyclotomicCharacter ℓ K (liftD τ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow r).val :=
      fun τ ↦ ((AlgEquiv.liftNormal_commutes _ _ _).trans
        (congrArg κ_w (HeightOneSpectrum.decompositionHom_algebraMap (v := v) τ ζ_E))).symm.trans
        (by
          rw [localCyclotomicCharacter_apply]
          exact cyclotomicCharacter.spec ℓ (galAut (liftD τ)).toRingEquiv z_K hz_K_pow)
    have hζ_eq : τ₁.1 ζ_E = τ₂.1 ζ_E := (algebraMap E (w.adicCompletion E)).injective
      (κ_w.injective ((hz_act τ₁).trans (hchar_eq ▸ (hz_act τ₂).symm)))
    refine Subtype.ext (AlgEquiv.ext fun x ↦ ?_)
    let eqField : IntermediateField F E :=
      { τ₁.1.toAlgHom.equalizer τ₂.1.toAlgHom with
        inv_mem' := fun y hy ↦ by simp [map_inv₀, show τ₁.1 y = τ₂.1 y from hy] }
    have hle : E ≤ eqField.map E.val :=
      (IntermediateField.adjoin_le_iff.trans Set.singleton_subset_iff).mpr ⟨ζ_E, hζ_eq, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  exact (not_le_of_gt hM_lt) (Nat.card_le_card_of_injective toZModUnit hinj)

private theorem exists_local_h0_pow_annihilator {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {j : ℤ} (hj : j ≠ 0) :
    ∃ a : ℕ, ∀ z : H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j),
      (ℓ ^ a) • z = 0 := by
  let K := v.adicCompletion F
  obtain ⟨h, hh_ne⟩ := exists_cyclotomicZpChar_adicCompletion_ne_one (ℓ := ℓ) v
  have hy_ne : ((cyclotomicZpChar ℓ K h).toAdd : ℤ_[ℓ]) ≠ 0 := fun h0 ↦
    hh_ne (Multiplicative.toAdd.injective h0)
  have hjy_ne : ((cyclotomicZpChar ℓ K (h ^ j)).toAdd : ℤ_[ℓ]) ≠ 0 := by
    rw [map_zpow, toAdd_zpow]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hj) hy_ne
  have hu_ne : continuousLocalCyclotomicCharacter ℓ K h ^ j ≠ 1 := fun hu1 ↦ hjy_ne <| by
    have hchar1 : localCyclotomicCharacter ℓ K (h ^ j) = 1 := by
      rwa [← continuousLocalCyclotomicCharacter_apply, map_zpow]
    rw [cyclotomicZpChar_apply, hchar1, map_one]
    rfl
  let c : ℤ_[ℓ] := ((continuousLocalCyclotomicCharacter ℓ K h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr (fun hv ↦ hu_ne (Units.ext hv))
  obtain ⟨q, hq⟩ := PadicInt.dvd_pow_valuation hc_ne
  refine ⟨c.valuation, fun z ↦ Subtype.ext (DivisiblePadicTateTwist.ext ?_)⟩
  have hz_fix : (h • z.1).val = z.1.val := congrArg DivisiblePadicTateTwist.val
    ((FixedPoints.mem_addSubgroup (Field.absoluteGaloisGroup K) _ z.1).mp z.2 h)
  rw [DivisiblePadicTateTwist.val_smul] at hz_fix
  have hc_kill : c • z.1.val = 0 := by
    dsimp only [c]
    rw [sub_smul, one_smul, hz_fix, sub_self]
  have hval_nsmul : ((ℓ ^ c.valuation) • z.1).val = ((ℓ : ℤ_[ℓ]) ^ c.valuation) • z.1.val := by
    change (ℓ ^ c.valuation) • z.1.val = _
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]
  change ((ℓ ^ c.valuation) • z.1).val = 0
  rw [hval_nsmul, hq, mul_comm c q, mul_smul, hc_kill, smul_zero]

/-- Canonical `G`-equivariant Bockstein inclusion
$(\mathbb{Z} / \ell^n \mathbb{Z})(j) \hookrightarrow \mathbb{Q}_\ell / \mathbb{Z}_\ell(j)$. -/
@[expose]
def divisibleModInclHom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) :
    ModPadicTateTwist χ n j →+[G] DivisiblePadicTateTwist χ j where
  toFun a := ⟨Submodule.Quotient.mk (((a.val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]))⟩
  map_zero' := DivisiblePadicTateTwist.ext (by simp [ModPadicTateTwist.val_zero])
  map_add' a₁ a₂ := DivisiblePadicTateTwist.ext <| by
    have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
    have hmod : a₁.val.val + a₂.val.val =
        (a₁ + a₂).val.val + ℓ ^ n * ((a₁.val.val + a₂.val.val) / ℓ ^ n) := by
      rw [ModPadicTateTwist.val_add, ZMod.val_add]
      exact (Nat.mod_add_div (a₁.val.val + a₂.val.val) (ℓ ^ n)).symm
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_span_singleton]
    let qNat : ℕ := (a₁.val.val + a₂.val.val) / ℓ ^ n
    refine ⟨-(qNat : ℤ_[ℓ]), ?_⟩
    have hcast : (((a₁ + a₂).val.val : ℕ) : ℚ_[ℓ]) =
        ((a₁.val.val : ℕ) : ℚ_[ℓ]) + ((a₂.val.val : ℕ) : ℚ_[ℓ]) -
          ((ℓ ^ n : ℕ) : ℚ_[ℓ]) * (qNat : ℚ_[ℓ]) := by
      have h1 := congrArg (Nat.cast (R := ℚ_[ℓ])) hmod
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul] at h1
      exact eq_sub_of_add_eq h1.symm
    rw [Algebra.smul_def, mul_one]
    change ((-(qNat : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (((a₁ + a₂).val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]) -
        (((a₁.val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]) +
          ((a₂.val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]))
    rw [hcast, PadicInt.coe_neg, PadicInt.coe_natCast, sub_div, add_div,
      mul_div_cancel_left₀ _ hln_ne]
    ring
  map_smul' g a := DivisiblePadicTateTwist.ext <| by
    have h_inst10 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
    have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
    let u : ℤ_[ℓ] := ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    have hu_ker : u * (a.val.val : ℤ_[ℓ]) - (((g • a).val.val : ℕ) : ℤ_[ℓ]) ∈
        RingHom.ker (PadicInt.toZModPow n) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ModPadicTateTwist.val_smul, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hu_ker
    obtain ⟨t, ht⟩ := hu_ker
    rw [MonoidHom.id_apply, DivisiblePadicTateTwist.val_smul]
    change Submodule.Quotient.mk _ = u • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    have ht_q : (((g • a).val.val : ℕ) : ℚ_[ℓ]) - (u : ℚ_[ℓ]) * ((a.val.val : ℕ) : ℚ_[ℓ]) =
        -((ℓ ^ n : ℕ) : ℚ_[ℓ]) * (t : ℚ_[ℓ]) := by
      have h1 := congrArg (Subtype.val : ℤ_[ℓ] → ℚ_[ℓ]) ht
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast,
        PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at h1
      rw [Nat.cast_pow, ← neg_sub, h1]
      ring
    rw [Algebra.smul_def, mul_one]
    change ((-t : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (((g • a).val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]) -
        (u : ℚ_[ℓ]) * (((a.val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]))
    rw [PadicInt.coe_neg, ← mul_div_assoc, ← sub_div, ht_q, neg_mul,
      neg_div, mul_div_cancel_left₀ _ hln_ne]

/-- Underlying quotient evaluation of `divisibleModInclHom`. -/
@[scoped simp]
theorem val_divisibleModInclHom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) (a : ModPadicTateTwist χ n j) :
    (divisibleModInclHom χ n j a).val =
      Submodule.Quotient.mk (((a.val.val : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ])) :=
  rfl

private theorem divisibleModInclHom_injective {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) :
    Function.Injective (divisibleModInclHom χ n j) := by
  have h_inst11 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h0 := congrArg DivisiblePadicTateTwist.val ha
  change Submodule.Quotient.mk _ = 0 at h0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
  obtain ⟨z, hz⟩ := h0
  have hz_int : ((a.val.val : ℕ) : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) ^ n * z := Subtype.ext <| by
    rw [Algebra.smul_def, mul_one] at hz
    have hmul : (z : ℚ_[ℓ]) * ((ℓ ^ n : ℕ) : ℚ_[ℓ]) = ((a.val.val : ℕ) : ℚ_[ℓ]) := by
      change (z : ℚ_[ℓ]) = _ at hz
      rw [hz, div_mul_cancel₀ _ hln_ne]
    rw [PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      ← hmul, Nat.cast_pow, mul_comm]
  have hker : ((a.val.val : ℕ) : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ⟨z, hz_int⟩
  rw [RingHom.mem_ker, map_natCast] at hker
  exact ModPadicTateTwist.ext (by rwa [ZMod.natCast_zmod_val] at hker)

private lemma quotient_mk_nsmul {ℓ : ℕ} [Fact ℓ.Prime] {P : Submodule ℤ_[ℓ] ℚ_[ℓ]}
    (k : ℕ) (q : ℚ_[ℓ]) :
    k • (Submodule.Quotient.mk q : ℚ_[ℓ] ⧸ P) = Submodule.Quotient.mk (k • q) :=
  ((Submodule.mkQ P).toAddMonoidHom.map_nsmul k q).symm

private theorem mem_range_divisibleModInclHom_iff {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ)
    (z : DivisiblePadicTateTwist χ j) :
    z ∈ Set.range (divisibleModInclHom χ n j) ↔ (ℓ ^ n) • z = 0 := by
  have h_inst12 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    ext1
    change (ℓ ^ n) • Submodule.Quotient.mk _ = 0
    rw [quotient_mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hln_ne, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton]
    refine ⟨((a.val.val : ℕ) : ℤ_[ℓ]), ?_⟩
    rw [Algebra.smul_def, mul_one]
    exact PadicInt.coe_natCast _
  · obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
    have h0 := congrArg DivisiblePadicTateTwist.val hz
    change (ℓ ^ n) • z.val = 0 at h0
    rw [← hq, quotient_mk_nsmul, nsmul_eq_mul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨w, hw⟩ := h0
    let rNat : ℕ := (w.toZModPow n).val
    have hker : w - (rNat : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    obtain ⟨t, ht⟩ := hker
    refine ⟨⟨w.toZModPow n⟩, DivisiblePadicTateTwist.ext ?_⟩
    rw [← hq]
    change Submodule.Quotient.mk (((rNat : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ])) =
      Submodule.Quotient.mk q
    rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    rw [Algebra.smul_def, mul_one] at hw ⊢
    have hw_q : (w : ℚ_[ℓ]) = ((ℓ ^ n : ℕ) : ℚ_[ℓ]) * q := hw
    have ht_q : ((rNat : ℕ) : ℚ_[ℓ]) = (w : ℚ_[ℓ]) - ((ℓ ^ n : ℕ) : ℚ_[ℓ]) * (t : ℚ_[ℓ]) := by
      have h1 := congrArg (Subtype.val : ℤ_[ℓ] → ℚ_[ℓ]) ht
      rw [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast, ← Nat.cast_pow] at h1
      exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm)
    change ((-t : ℤ_[ℓ]) : ℚ_[ℓ]) = ((rNat : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]) - q
    rw [PadicInt.coe_neg, ht_q, hw_q, sub_div, mul_div_cancel_left₀ _ hln_ne,
      mul_div_cancel_left₀ _ hln_ne]
    ring

private theorem exists_pow_nsmul_divisiblePadicTateTwist_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (z : DivisiblePadicTateTwist χ j) :
    ∃ k : ℕ, (ℓ ^ k) • z = 0 := by
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
  obtain ⟨k, hk⟩ := exists_nat_gt ‖q‖
  have hpow : (k : ℝ) < (ℓ : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self hℓ.out.one_lt
  have hlk_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hℓ.out.pos) k
  let x : ℚ_[ℓ] := ((ℓ ^ k : ℕ) : ℚ_[ℓ]) * q
  have hx_norm : ‖x‖ ≤ 1 := by
    dsimp only [x]
    rw [Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact (inv_mul_cancel₀ hlk_pos.ne' ▸
      mul_lt_mul_of_pos_left (hk.trans hpow) (inv_pos.mpr hlk_pos)).le
  refine ⟨k, DivisiblePadicTateTwist.ext ?_⟩
  change (ℓ ^ k) • z.val = 0
  rw [← hq, quotient_mk_nsmul, nsmul_eq_mul,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  let z_int : ℤ_[ℓ] := Padic.lift x hx_norm
  refine ⟨z_int, ?_⟩
  change (z_int : ℚ_[ℓ]) * 1 = x
  simp [z_int]

private theorem exists_pow_nsmul_divisibleH1_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (y : H1 G (DivisiblePadicTateTwist χ j)) :
    ∃ n : ℕ, 1 ≤ n ∧ (ℓ ^ n) • y = 0 := by
  classical
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨t, _, ht_fin, ht_cov⟩ :=
      (isCompact_range (mem_Z1_iff.mp c.2).1).elim_finite_subcover_image
        (c := fun z ↦ ({z} : Set (DivisiblePadicTateTwist χ j)))
        (fun z _ ↦ isOpen_discrete {z}) (fun z hz ↦ Set.mem_biUnion hz rfl)
    have hfin : (Set.range c.1).Finite := ht_fin.subset fun z hz ↦ by
      obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
      exact (Set.mem_singleton_iff.mp hwz) ▸ hw
    let kOf (z : DivisiblePadicTateTwist χ j) : ℕ :=
      Classical.choose (exists_pow_nsmul_divisiblePadicTateTwist_eq_zero χ j z)
    let n : ℕ := 1 + ∑ z ∈ hfin.toFinset, kOf z
    refine ⟨n, Nat.le_add_right 1 _, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    have hc0 : (ℓ ^ n) • c = 0 := Subtype.ext <| funext fun g ↦ by
      have hk_le : kOf (c.1 g) ≤ n := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (hfin.mem_toFinset.mpr ⟨g, rfl⟩)).trans (Nat.le_add_left _ 1)
      have hval : (((ℓ ^ n) • c : Z1 G _).1 g) = (ℓ ^ n) • c.1 g :=
        congrFun ((AddSubgroup.subtype (Z1 G _)).map_nsmul (ℓ ^ n) c) g
      rw [hval, ← Nat.sub_add_cancel hk_le, pow_add, mul_nsmul']
      dsimp only [kOf]
      rw [Classical.choose_spec (exists_pow_nsmul_divisiblePadicTateTwist_eq_zero χ j (c.1 g)),
        nsmul_zero]
      rfl
    rw [hc0, QuotientAddGroup.mk_zero]

private theorem exists_modCocycle_of_pow_nsmul_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ)
    (y : H1 G (DivisiblePadicTateTwist χ j)) (hy : (ℓ ^ n) • y = 0) :
    ∃ c_mod : Z1 G (ModPadicTateTwist χ n j),
      explicitCoeff1 G (ModPadicTateTwist χ n j) (divisibleModInclHom χ n j)
        continuous_of_discreteTopology (c_mod : H1 G (ModPadicTateTwist χ n j)) = y := by
  have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
  let cy : Z1 G (DivisiblePadicTateTwist χ j) := Quotient.out y
  have hcy_eq : (cy : H1 G (DivisiblePadicTateTwist χ j)) = y := Quotient.out_eq' y
  obtain ⟨d₀, hd₀⟩ := mem_B1_iff.mp <| H1pi_eq_zero_iff.mp <|
    ((H1pi G _).map_nsmul (ℓ ^ n) cy).trans ((congrArg ((ℓ ^ n) • ·) hcy_eq).trans hy)
  obtain ⟨qd, hqd⟩ := Submodule.Quotient.mk_surjective _ d₀.val
  let b₀ : DivisiblePadicTateTwist χ j := ⟨Submodule.Quotient.mk (qd / ((ℓ ^ n : ℕ) : ℚ_[ℓ]))⟩
  have hb₀ : (ℓ ^ n) • b₀ = d₀ := DivisiblePadicTateTwist.ext <| by
    change (ℓ ^ n) • Submodule.Quotient.mk _ = d₀.val
    rw [quotient_mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hln_ne, hqd]
  let bCoc : Z1 G (DivisiblePadicTateTwist χ j) :=
    ⟨d0 G _ b₀, B1_le_Z1 G _ (mem_B1_iff.mpr ⟨b₀, fun g ↦ (d0_apply b₀ g).symm⟩)⟩
  let cy' : Z1 G (DivisiblePadicTateTwist χ j) := cy - bCoc
  have hcy'_class : (cy' : H1 G (DivisiblePadicTateTwist χ j)) = y := by
    rw [QuotientAddGroup.mk_sub, hcy_eq,
      H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨b₀, fun g ↦ (d0_apply b₀ g).symm⟩), sub_zero]
  have hcy'_kill : ∀ g : G, (ℓ ^ n) • cy'.1 g = 0 := fun g ↦ by
    have hd₀_g : g • d₀ - d₀ = (ℓ ^ n) • cy.1 g :=
      (hd₀ g).trans (congrFun ((AddSubgroup.subtype (Z1 G _)).map_nsmul (ℓ ^ n) cy) g)
    change (ℓ ^ n) • (cy.1 g - d0 G _ b₀ g) = 0
    rw [d0_apply, nsmul_sub, ← hd₀_g, nsmul_sub, ← smul_comm g (ℓ ^ n) b₀, hb₀, sub_self]
  let f_mod (g : G) : ModPadicTateTwist χ n j :=
    Classical.choose ((mem_range_divisibleModInclHom_iff χ n j (cy'.1 g)).mpr (hcy'_kill g))
  have hf_mod : ∀ g : G, divisibleModInclHom χ n j (f_mod g) = cy'.1 g := fun g ↦
    Classical.choose_spec ((mem_range_divisibleModInclHom_iff χ n j (cy'.1 g)).mpr (hcy'_kill g))
  have hf_cont : Continuous f_mod := continuous_def.mpr fun U _ ↦ by
    rw [show f_mod ⁻¹' U = cy'.1 ⁻¹' (divisibleModInclHom χ n j '' U) from Set.ext fun g ↦ by
      simp only [Set.mem_preimage, ← hf_mod g, (divisibleModInclHom_injective χ n j).mem_set_image]]
    exact (mem_Z1_iff.mp cy'.2).1.isOpen_preimage _ (isOpen_discrete _)
  have hf_coc : groupCohomology.IsCocycle₁ f_mod := fun g₁ g₂ ↦
    (divisibleModInclHom_injective χ n j) (by
      rw [map_add, map_smul (divisibleModInclHom χ n j) g₁ (f_mod g₂), hf_mod, hf_mod,
        hf_mod]
      exact (mem_Z1_iff.mp cy'.2).2 g₁ g₂)
  refine ⟨⟨f_mod, mem_Z1_iff.mpr ⟨hf_cont, hf_coc⟩⟩, ?_⟩
  rw [explicitCoeff1_mk, ← hcy'_class]
  exact congrArg (H1pi G _) (Subtype.ext (funext fun g ↦
    (cocyclesMap1_apply G _ G _ (ContinuousMonoidHom.id G)
      (divisibleModInclHom χ n j).toAddMonoidHom continuous_of_discreteTopology
      (fun g' m ↦ map_smul (divisibleModInclHom χ n j) g' m) _ g).trans (hf_mod g)))

private theorem mem_modSha_of_local_h0_annihilator {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (j : ℤ) {f_S : ℕ}
    (hf_S : ∀ (v : S) (z₀ : H0 (Field.absoluteGaloisGroup (v.1.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) j)),
      f_S • z₀ = 0)
    {y : H1 (unramifiedOutsideGaloisGroup F S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) j)}
    (hy_sha : y ∈ unramifiedOutsideTateShafarevich ℓ F S hSℓ j)
    (c_mod : Z1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j))
    (hc_mod : explicitCoeff1 (unramifiedOutsideGaloisGroup F S) _
      (divisibleModInclHom (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)
      continuous_of_discreteTopology (c_mod : H1 _ _) = y) :
    f_S • (c_mod : H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)) ∈
      unramifiedOutsideModTateShafarevich ℓ F S hSℓ n j := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  rw [mem_unramifiedOutsideModTateShafarevich_iff]
  intro v
  let G_v := Field.absoluteGaloisGroup (v.1.adicCompletion F)
  let χ_v := continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)
  let ψ_v := (unramifiedOutsideMk F S).comp
    (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)))
  have hy_v := (mem_unramifiedOutsideTateShafarevich_iff ℓ F S hSℓ j y).mp hy_sha v
  rw [← hc_mod, explicitCoeff1_mk, explicitMap1_mk] at hy_v
  obtain ⟨d_v, hd_v⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp hy_v)
  have hd_val : ∀ h : G_v,
      h • d_v - d_v = divisibleModInclHom χ_v n j ⟨(c_mod.1 (ψ_v h)).val⟩ := fun h ↦ by
    refine (hd_v h).trans ((cocyclesMap1_apply G _ G_v _ ψ_v _ _ _ _ h).trans ?_)
    exact (congrArg
      ({ toFun := fun x : DivisiblePadicTateTwist χ j ↦ (⟨x.val⟩ : DivisiblePadicTateTwist χ_v j)
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : _ →+ _)
      (cocyclesMap1_apply G (ModPadicTateTwist χ n j) G (DivisiblePadicTateTwist χ j)
        (ContinuousMonoidHom.id G) (divisibleModInclHom χ n j) continuous_of_discreteTopology
        (fun g m ↦ (divisibleModInclHom χ n j).map_smul g m) c_mod (ψ_v h))).trans rfl
  have hd_fix : (ℓ ^ n) • d_v ∈ FixedPoints.addSubgroup G_v (DivisiblePadicTateTwist χ_v j) :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun h ↦ by
      rw [smul_comm h (ℓ ^ n) d_v, ← sub_eq_zero, ← nsmul_sub, hd_val h]
      exact (mem_range_divisibleModInclHom_iff χ_v n j _).mp ⟨⟨(c_mod.1 (ψ_v h)).val⟩, rfl⟩
  have hf_kill : (ℓ ^ n) • (f_S • d_v) = 0 :=
    (smul_comm (ℓ ^ n) f_S d_v).trans (congrArg Subtype.val (hf_S v ⟨(ℓ ^ n) • d_v, hd_fix⟩))
  obtain ⟨a_v, ha_v⟩ := (mem_range_divisibleModInclHom_iff χ_v n j (f_S • d_v)).mpr hf_kill
  rw [← QuotientAddGroup.mk_nsmul, explicitMap1_mk]
  refine H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨a_v, fun h ↦ ?_⟩)
  apply divisibleModInclHom_injective χ_v n j
  rw [map_sub, map_smul (divisibleModInclHom χ_v n j) h a_v, ha_v,
    smul_comm h f_S d_v, ← nsmul_sub, hd_val h, ← map_nsmul, cocyclesMap1_apply]
  congr 1

private theorem exists_pow_mul_coprime_of_pos {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ {m : ℕ}, 0 < m → ∃ a d : ℕ, m = ℓ ^ a * d ∧ Nat.Coprime ℓ d := fun {m} ↦ by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro hm
  by_cases hdvd : ℓ ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hm
    obtain ⟨a, d, hk_eq, hcop⟩ := ih k (lt_mul_of_one_lt_left hk_pos hℓ.one_lt) hk_pos
    exact ⟨a + 1, d, by rw [hk_eq, pow_succ', mul_assoc], hcop⟩
  · exact ⟨0, m, (one_mul m).symm, hℓ.coprime_iff_not_dvd.mpr hdvd⟩

private theorem nsmul_eq_zero_of_coprime_nsmul {M : Type*} [AddCommGroup M] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : M} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have hg : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) • x := by rw [← hg]
    _ = Nat.gcdA a b • ((a : ℤ) • x) + Nat.gcdB a b • ((b : ℤ) • x) := by
          rw [add_zsmul, mul_comm (a : ℤ), mul_zsmul, mul_comm (b : ℤ), mul_zsmul]
    _ = 0 := by simp [natCast_zsmul, ha, hb]

/-- If $H^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i))$ is finite for odd $\ell \ne 2$, finite
$S \supseteq S_\ell$, and $i \ge 2$, then
$\Sha^1(\mathcal{O}_{F, S}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(1 - i))$ is finite. -/
theorem finite_unramifiedOutsideTateShafarevich_of_finite_h2 {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) {i : ℤ} (hi : 2 ≤ i)
    (hfin_h2 : Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i))) :
    Finite (unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - i)) := by
  classical
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let j : ℤ := 1 - i
  have hj_ne : j ≠ 0 := by omega
  have h_inst13 : Finite (H2 G (PadicTateTwist χ i)) := hfin_h2
  let x_inst14 : Fintype (H2 G (PadicTateTwist χ i)) := Fintype.ofFinite _
  let e₀ : ℕ := Fintype.card (H2 G (PadicTateTwist χ i))
  have he₀_pos : 0 < e₀ := Fintype.card_pos
  have he_mod : ∀ (n : ℕ) (z : H2 G (ModPadicTateTwist χ n i)), e₀ • z = 0 := fun n z ↦ by
    obtain ⟨z_p, rfl⟩ := surjective_toModHom_h2_padicTateTwist hℓ2 F S hSℓ n i z
    rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
  let aLoc (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
    Classical.choose (exists_local_h0_pow_annihilator (ℓ := ℓ) v hj_ne)
  let A_S : ℕ := ∑ v ∈ hSfin.toFinset, aLoc v
  let f_S : ℕ := ℓ ^ A_S
  have hf_S : ∀ (v : S) (z₀ : H0 (Field.absoluteGaloisGroup (v.1.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) j)),
      f_S • z₀ = 0 := fun v z₀ ↦ by
    have hle : aLoc v.1 ≤ A_S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (hSfin.mem_toFinset.mpr v.2)
    dsimp only [f_S, aLoc]
    rw [← Nat.sub_add_cancel hle, pow_add, mul_nsmul',
      Classical.choose_spec (exists_local_h0_pow_annihilator (ℓ := ℓ) v.1 hj_ne) z₀, nsmul_zero]
  obtain ⟨a_e, d_e, he₀_eq, hcop_d⟩ := exists_pow_mul_coprime_of_pos hℓ.out he₀_pos
  let r_exp : ℕ := a_e + A_S
  have hsha_kill : ∀ y : unramifiedOutsideTateShafarevich ℓ F S hSℓ j, (ℓ ^ r_exp) • y.1 = 0 :=
    fun y ↦ by
      obtain ⟨n, _, hn_kill⟩ := exists_pow_nsmul_divisibleH1_eq_zero χ j y.1
      obtain ⟨c_mod, hc_mod⟩ := exists_modCocycle_of_pow_nsmul_eq_zero χ n j y.1 hn_kill
      have hx_sha := mem_modSha_of_local_h0_annihilator hSℓ n j hf_S y.2 c_mod hc_mod
      have he_x := nsmul_sha1_modPadicTateTwist_eq_zero_of_nsmul_h2 hℓ2 hSfin hSℓ n i e₀
        (he_mod n) hx_sha
      have hd_kill : d_e • ((ℓ ^ r_exp) • y.1) = 0 := by
        rw [← mul_nsmul', show d_e * ℓ ^ r_exp = e₀ * f_S by
          dsimp only [r_exp, f_S]
          rw [he₀_eq, pow_add]
          ring, mul_nsmul', ← hc_mod, ← map_nsmul, ← map_nsmul, he_x, map_zero]
      have hln_kill : (ℓ ^ n) • ((ℓ ^ r_exp) • y.1) = 0 := by
        rw [← mul_nsmul', mul_comm, mul_nsmul', hn_kill, nsmul_zero]
      exact nsmul_eq_zero_of_coprime_nsmul (hcop_d.pow_left n) hln_kill hd_kill
  let liftCoc (y : unramifiedOutsideTateShafarevich ℓ F S hSℓ j) :
      Z1 G (ModPadicTateTwist χ r_exp j) :=
    Classical.choose (exists_modCocycle_of_pow_nsmul_eq_zero χ r_exp j y.1 (hsha_kill y))
  let liftSha (y : unramifiedOutsideTateShafarevich ℓ F S hSℓ j) :
      H1 G (ModPadicTateTwist χ r_exp j) := (liftCoc y : H1 G (ModPadicTateTwist χ r_exp j))
  have hlift_spec : ∀ y : unramifiedOutsideTateShafarevich ℓ F S hSℓ j,
      explicitCoeff1 G _ (divisibleModInclHom χ r_exp j) continuous_of_discreteTopology
        (liftSha y) = y.1 := fun y ↦
    Classical.choose_spec (exists_modCocycle_of_pow_nsmul_eq_zero χ r_exp j y.1 (hsha_kill y))
  have h_inst15 : Finite (H1 G (ModPadicTateTwist χ r_exp j)) :=
    finite_H1_modPadicTateTwist ℓ hSfin hSℓ r_exp j
  exact Finite.of_injective liftSha fun y₁ y₂ h_eq ↦ Subtype.ext <|
    (hlift_spec y₁).symm.trans ((congrArg _ h_eq).trans (hlift_spec y₂))
end DualTorsionFiniteness
end PaperLib.NumberTheory.Iwasawa
end
