module

public import PaperLib.RingTheory.BigCohenMacaulay.BartijnStrooker
public import PaperLib.RingTheory.BigCohenMacaulay.PerfectoidTower
public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Ideal.Quotient.Radical
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Cohen Normalization for Complete Noetherian Local Domains

This file proves the Noether-normalization / Cohen-structure embedding for complete Noetherian
local domains:
* In equal characteristic (when `R` contains a field `K`), any system of parameters
  `x : Fin d → R` together with a coefficient field `s : ResidueField R →+* R` induces an
  injective, module-finite ring homomorphism
  `MvPowerSeries (Fin d) (ResidueField R) →+* R`.
* In mixed characteristic `(0, p)` with perfect residue field `k = ResidueField R`, `(p : R)`
  extends to a system of parameters `Fin.cons (p : R) x` (`x : Fin d → R`) and together with a
  Witt vector lift `s : WittVector p k →+* R` induces an injective, module-finite ring
  homomorphism `MvPowerSeries (Fin d) (WittVector p k) →+* R`.
-/

public section

namespace BigCohenMacaulay

open IsLocalRing

section MvPowerSeriesProps

/-- Krull dimension of `MvPowerSeries (Fin n) A` equals `ringKrullDim A + n` for any Noetherian
ring `A`. -/
theorem ringKrullDim_mvPowerSeries_fin (A : Type*) [CommRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) A) = ringKrullDim A + (n : WithBot ℕ∞) := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) A).toRingEquiv]
    simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv A n).toRingEquiv]
    have _ : IsNoetherianRing (MvPowerSeries (Fin n) A) := inferInstance
    rw [PowerSeries.ringKrullDim_of_isNoetherianRing, ih, add_assoc]
    congr 1

/-- Evaluating a coefficient map `s : A →+* R` and arguments `x : σ → R` inside an ideal `I`
for which `R` is `I`-adically complete produces a ring homomorphism `MvPowerSeries σ A →+* R`. -/
theorem exists_ringHom_mvPowerSeries_of_isAdicComplete {σ A R : Type*} [Finite σ] [CommRing A]
    [CommRing R] {I : Ideal R} [IsAdicComplete I R] (s : A →+* R) (x : σ → R)
    (hx : ∀ i, x i ∈ I) :
    ∃ φ : MvPowerSeries σ A →+* R,
      φ.comp MvPowerSeries.C = s ∧ ∀ i, φ (MvPowerSeries.X i) = x i := by
  let _ : WithIdeal R := ⟨I⟩
  let _ : UniformSpace A := ⊥
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹_›
  have hs' : Continuous s := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval x := MvPowerSeries.hasEval_of_mem hI hx
  refine ⟨MvPowerSeries.eval₂Hom hs' ha, ?_, fun i ↦ ?_⟩
  · ext a
    simp [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  · simp [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]

private lemma isPrecomplete_span_singleton_C_mvPowerSeries {σ W : Type*} [CommRing W] (π : W)
    [IsPrecomplete (Ideal.span {π}) W] :
    IsPrecomplete (Ideal.span {MvPowerSeries.C (σ := σ) π}) (MvPowerSeries σ W) := by
  refine IsPrecomplete.mk fun {f} hf ↦ ?_
  have hcauchy : ∀ m (α : σ →₀ ℕ),
      π ^ m ∣ MvPowerSeries.coeff α (f (m + 1)) - MvPowerSeries.coeff α (f m) := by
    intro m α
    have hsm := (hf (Nat.le_succ m)).symm
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hsm
    obtain ⟨q, hq⟩ := hsm
    refine ⟨MvPowerSeries.coeff α q, ?_⟩
    have hcoeff := congrArg (MvPowerSeries.coeff α) hq
    rw [map_sub, ← map_pow MvPowerSeries.C π m, MvPowerSeries.coeff_C_mul] at hcoeff
    exact hcoeff
  obtain ⟨L, hL⟩ := TauCeti.exists_forall_pow_dvd_sub π
    (fun m α ↦ MvPowerSeries.coeff α (f m)) hcauchy
  let L' : MvPowerSeries σ W := L
  refine ⟨L', fun m ↦ SModEq.sub_mem.mpr ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  choose q hq using hL m
  let q' : MvPowerSeries σ W := fun α ↦ -q α
  refine ⟨q', ?_⟩
  ext α
  rw [← map_pow MvPowerSeries.C π m, map_sub, MvPowerSeries.coeff_C_mul]
  change MvPowerSeries.coeff α (f m) - L α = π ^ m * (-q α)
  rw [← neg_sub (L α) _, hq α, mul_neg]

private lemma isAdicComplete_of_radical_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] {I : Ideal R}
    (hle : I ≤ maximalIdeal R) (hrad : I.radical = maximalIdeal R) :
    IsAdicComplete I R := by
  obtain ⟨N₁, hN₁⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge
    (IsNoetherian.noetherian (maximalIdeal R))
  have hpow : maximalIdeal R ^ max N₁ 1 ≤ I :=
    (Ideal.pow_le_pow_right (le_max_left N₁ 1)).trans hN₁
  have hk : max N₁ 1 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₁ 1))
  exact (BartijnStrooker.isAdicComplete_iff_of_le_of_pow_le (R := R) hk hle hpow).mpr ‹_›

private lemma isHausdorff_comap_of_isAdicComplete {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) {I_A : Ideal A} {I : Ideal R} (hmap : I_A.map φ = I) [IsAdicComplete I R] :
    let _ : Algebra A R := φ.toAlgebra
    IsHausdorff I_A R := by
  let _ : Algebra A R := φ.toAlgebra
  have hh : IsHausdorff I R := IsAdicComplete.toIsHausdorff
  refine IsHausdorff.mk fun r hr ↦ hh.haus' r fun n ↦ ?_
  have hrn := hr n
  rw [SModEq.zero] at hrn ⊢
  change r ∈ I_A ^ n • (⊤ : Submodule A R) at hrn
  rw [Ideal.smul_top_eq_map, show Ideal.map (algebraMap A R) (I_A ^ n) = (I_A ^ n).map φ from rfl,
    Ideal.map_pow, hmap] at hrn
  change r ∈ I ^ n • (⊤ : Submodule R R)
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact hrn

end MvPowerSeriesProps

section FiniteModuleCriteria

private lemma exists_fin_quotient_gen_over_residue {R k : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field k] (s : k →+* R)
    (hs : ∀ a : ResidueField R, ∃ c : k, IsLocalRing.residue R (s c) = a)
    {I : Ideal R} (_hle : I ≤ maximalIdeal R) (hrad : I.radical = maximalIdeal R) :
    ∃ (m : ℕ) (e : Fin m → R),
      ∀ r : R, ∃ c : Fin m → k, r - ∑ j, s (c j) * e j ∈ I := by
  let _ : Algebra k R := s.toAlgebra
  have hsurj_rad : Function.Surjective (Algebra.linearMap k (R ⧸ I.radical)) := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hs (IsLocalRing.residue R r)
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk I.radical (s c) = Ideal.Quotient.mk I.radical r
    rw [Ideal.Quotient.eq, hrad, ← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue R (s c - r) = 0
    rw [map_sub, hc, sub_self]
  have hfin_rad : Module.Finite k (R ⧸ I.radical) :=
    Module.Finite.of_surjective (Algebra.linearMap k (R ⧸ I.radical)) hsurj_rad
  have hnoeth_q : IsNoetherianRing (R ⧸ I) := inferInstance
  have hnil_fg : (nilradical (R ⧸ I)).FG := IsNoetherian.noetherian _
  have hfin_I : Module.Finite k (R ⧸ I) := Ideal.moduleFinite_quotient_of_radical I hnil_fg
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' k (R ⧸ I)
  choose e he using fun j : Fin m ↦ Ideal.Quotient.mk_surjective (f (Pi.single j 1))
  refine ⟨m, e, fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf (Ideal.Quotient.mk I r)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hc_sum : c = ∑ j : Fin m, c j • Pi.single j (1 : k) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hc]
  conv_lhs => rw [hc_sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← he j]
  change c j • Ideal.Quotient.mk I (e j) = Ideal.Quotient.mk I (s (c j) * e j)
  rw [map_mul, Algebra.smul_def]
  rfl

/-- Given a map `φ : MvPowerSeries (Fin d) k →+* R` over a field `k` sending coefficients via
a map `s` reaching all residue classes and `X i ↦ x i` for an ideal `I = span (range x)` with
`√I = 𝔪`, `R` is a finitely generated module over `MvPowerSeries (Fin d) k`. -/
theorem moduleFinite_mvPowerSeries_of_eval_of_radical_eq_maximalIdeal
    {R k : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Field k] {d : ℕ}
    (s : k →+* R) (hs : ∀ a : ResidueField R, ∃ c : k, IsLocalRing.residue R (s c) = a)
    (x : Fin d → R) (hx_mem : ∀ i, x i ∈ maximalIdeal R)
    (hx_rad : (Ideal.span (Set.range x)).radical = maximalIdeal R)
    (φ : MvPowerSeries (Fin d) k →+* R)
    (hφ_C : φ.comp MvPowerSeries.C = s) (hφ_X : ∀ i, φ (MvPowerSeries.X i) = x i) :
    @Module.Finite (MvPowerSeries (Fin d) k) R _ _ φ.toAlgebra.toModule := by
  let A := MvPowerSeries (Fin d) k
  let _ : Algebra A R := φ.toAlgebra
  let I : Ideal R := Ideal.span (Set.range x)
  have hle : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx_mem)
  have hcomp_I : IsAdicComplete I R :=
    isAdicComplete_of_radical_eq_maximalIdeal hle hx_rad
  let I_A : Ideal A := Ideal.span (Set.range (MvPowerSeries.X : Fin d → A))
  have hmap : I_A.map φ = I := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg Ideal.span (congrArg Set.range (funext hφ_X))
  have hhaus : IsHausdorff I_A R := isHausdorff_comap_of_isAdicComplete φ hmap
  have hprec_A : IsPrecomplete I_A A := IsAdicComplete.toIsPrecomplete
  obtain ⟨m, e, he⟩ := exists_fin_quotient_gen_over_residue s hs hle hx_rad
  let g : (Fin m → A) →ₗ[A] R := Fintype.linearCombination A e
  have hsurj_mkQ :
      Function.Surjective ((Submodule.mkQ (I_A • (⊤ : Submodule A R))).comp g) := by
    intro q
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨c, hc⟩ := he r
    refine ⟨fun j ↦ MvPowerSeries.C (c j), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hgv : g (fun j ↦ MvPowerSeries.C (c j)) = ∑ j : Fin m, s (c j) * e j := by
      simp only [g, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change φ (MvPowerSeries.C (c j)) * e j = s (c j) * e j
      rw [← RingHom.comp_apply φ MvPowerSeries.C (c j), hφ_C]
    rw [Ideal.smul_top_eq_map,
      show Ideal.map (algebraMap A R) I_A = I_A.map φ from rfl, hmap]
    change g (fun j ↦ MvPowerSeries.C (c j)) - r ∈ I
    rw [hgv, ← neg_mem_iff, neg_sub]
    exact hc
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective hsurj_mkQ)

end FiniteModuleCriteria

section EqualChar

/-- **Cohen Normalization in Equal Characteristic**: every complete Noetherian local domain
`(R, 𝔪)` containing a field `K` with a system of parameters `x : Fin d → R` admits a
coefficient field `s` and an injective, module-finite ring homomorphism
`MvPowerSeries (Fin d) (ResidueField R) →+* R` sending constants via `s` and `X i ↦ x i`. -/
theorem exists_injective_moduleFinite_mvPowerSeries_of_isSystemOfParameters
    {R K : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Field K] [Algebra K R]
    {d : ℕ} {x : Fin d → R} (hx : IsSystemOfParameters R x) :
    ∃ (s : ResidueField R →+* R) (φ : MvPowerSeries (Fin d) (ResidueField R) →+* R),
      (∀ a, IsLocalRing.residue R (s a) = a) ∧
      φ.comp MvPowerSeries.C = s ∧
      (∀ i, φ (MvPowerSeries.X i) = x i) ∧
      Function.Injective φ ∧
      @Module.Finite (MvPowerSeries (Fin d) (ResidueField R)) R _ _ φ.toAlgebra.toModule := by
  obtain ⟨s, hs⟩ := TauCeti.exists_residueFieldSection K R
  let I : Ideal R := Ideal.span (Set.range x)
  have hcomp_I : IsAdicComplete I R :=
    isAdicComplete_of_radical_eq_maximalIdeal hx.span_range_le_maximalIdeal
      hx.radical_span_range_eq_maximalIdeal
  obtain ⟨φ, hφ_C, hφ_X⟩ :=
    exists_ringHom_mvPowerSeries_of_isAdicComplete (I := I) s x fun i ↦
      Ideal.subset_span ⟨i, rfl⟩
  have hfin :
      @Module.Finite (MvPowerSeries (Fin d) (ResidueField R)) R _ _ φ.toAlgebra.toModule :=
    moduleFinite_mvPowerSeries_of_eval_of_radical_eq_maximalIdeal s (fun a ↦ ⟨a, hs a⟩) x
      hx.mem_maximalIdeal hx.radical_span_range_eq_maximalIdeal φ hφ_C hφ_X
  let A := MvPowerSeries (Fin d) (ResidueField R)
  have hinj : Function.Injective φ := by
    let P := RingHom.ker φ
    let _ : Algebra A R := φ.toAlgebra
    let _ : Algebra (A ⧸ P) R := (RingHom.kerLift φ).toAlgebra
    have hinj_lift : Function.Injective (RingHom.kerLift φ) := RingHom.kerLift_injective φ
    have hff : FaithfulSMul (A ⧸ P) R :=
      (faithfulSMul_iff_algebraMap_injective (A ⧸ P) R).mpr hinj_lift
    have hint_A : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
    have hint_q : Algebra.IsIntegral (A ⧸ P) R := by
      refine ⟨fun r ↦ ?_⟩
      obtain ⟨p, hp_monic, hp_eval⟩ := hint_A.isIntegral r
      refine ⟨p.map (Ideal.Quotient.mk P), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show (algebraMap (A ⧸ P) R).comp (Ideal.Quotient.mk P) = φ from
          RingHom.ext fun _ ↦ rfl]
      exact hp_eval
    have hdim_q : ringKrullDim (A ⧸ P) = ringKrullDim R :=
      (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul).symm
    have hdim_A : ringKrullDim A = (d : WithBot ℕ∞) := by
      rw [ringKrullDim_mvPowerSeries_fin, ringKrullDim_eq_zero_of_isField (Field.toIsField _),
        zero_add]
    have hfin_dim : FiniteRingKrullDim A := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hdim_A
    have hmk_inj : Function.Injective (Ideal.Quotient.mk P) :=
      (RingHom.injective_iff_ringKrullDim_le_of_surjective (Ideal.Quotient.mk P)
        Ideal.Quotient.mk_surjective).mpr (by rw [hdim_A, hdim_q, ← hx.natCast_eq_ringKrullDim])
    change Function.Injective ((RingHom.kerLift φ).comp (Ideal.Quotient.mk P))
    exact hinj_lift.comp hmk_inj
  exact ⟨s, φ, hs, hφ_C, hφ_X, hinj, hfin⟩

end EqualChar

section MixedChar

private lemma exists_witt_lift_and_residue_surj {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃ (s : WittVector p (ResidueField R) →+* R)
      (s₀ : ResidueField R →+* R ⧸ Ideal.span {(p : R)}),
      (∀ w, Ideal.Quotient.mk (Ideal.span {(p : R)}) (s w) =
        s₀ (WittVector.constantCoeff w)) ∧
      (∀ r₀ : R ⧸ Ideal.span {(p : R)}, ∃ c : ResidueField R,
        r₀ - s₀ c ∈ (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {(p : R)}))) := by
  let k := ResidueField R
  have hp_mem : (p : R) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h0 : IsLocalRing.residue R (p : R) = 0 := by
      rw [map_natCast, CharP.cast_eq_zero k p]
    exact not_isUnit_zero (h0 ▸ hunit.map (IsLocalRing.residue R))
  have hp_le : Ideal.span {(p : R)} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  let R₀ := R ⧸ Ideal.span {(p : R)}
  have hnt_R₀ : Nontrivial R₀ := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hp_le))
  have : IsLocalRing R₀ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {(p : R)}))
      Ideal.Quotient.mk_surjective
  have hfin_R₀ : Module.Finite R R₀ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective
  have hcomp_mR_R₀ : IsAdicComplete (maximalIdeal R) R₀ :=
    IsAdicComplete.of_finite (maximalIdeal R) R₀
  have hmax_R₀ : maximalIdeal R₀ = (maximalIdeal R).map (algebraMap R R₀) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hcomp_R₀ : IsAdicComplete (maximalIdeal R₀) R₀ := by
    rw [hmax_R₀]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) R₀).mpr hcomp_mR_R₀
  have hCharP_R₀ : CharP R₀ p :=
    CharP.quotient R p ((mem_maximalIdeal (p : R)).mp hp_mem)
  let _ : Algebra (ZMod p) R₀ := ZMod.algebra R₀ p
  obtain ⟨s₀', hs₀'⟩ := TauCeti.exists_residueFieldSection (ZMod p) R₀
  let q : R₀ →+* k := Ideal.Quotient.lift (Ideal.span {(p : R)}) (IsLocalRing.residue R)
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hp_le ha)
  have hq_surj : Function.Surjective q :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hq_ker : RingHom.ker q = maximalIdeal R₀ := by
    have hmax_ker : (RingHom.ker q).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
        (Field.toIsField k)
    exact IsLocalRing.eq_maximalIdeal hmax_ker
  let resEquiv : ResidueField R₀ ≃+* k :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  let s₀ : k →+* R₀ := s₀'.comp resEquiv.symm.toRingHom
  have hcomp_p : IsAdicComplete (Ideal.span {(p : R)}) R :=
    IsAdicComplete.span_singleton_of_mem hp_mem
  let s : WittVector p k →+* R := WittVector.liftPerfect s₀
  refine ⟨s, s₀, ?_, fun r₀ ↦ ⟨resEquiv (IsLocalRing.residue R₀ r₀), ?_⟩⟩
  · intro w
    exact WittVector.mk_liftPerfect s₀ w
  · rw [← Ideal.Quotient.algebraMap_eq, ← hmax_R₀, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, sub_eq_zero]
    change IsLocalRing.residue R₀ r₀ =
      IsLocalRing.residue R₀ (s₀' (resEquiv.symm (resEquiv (IsLocalRing.residue R₀ r₀))))
    rw [resEquiv.symm_apply_apply, hs₀']

private lemma exists_witt_eval_and_mod_p_abs {R R₀ k : Type*} [CommRing R] [CommRing R₀]
    [CommRing k] (p : ℕ) [Fact p.Prime] {d : ℕ} (mkp : R →+* R₀)
    {I : Ideal R} {I₀ : Ideal R₀} [IsAdicComplete I R] [IsAdicComplete I₀ R₀]
    (hfg : I.FG) (hrad : I.map mkp ≤ I₀.radical)
    (s : WittVector p k →+* R) (s₀ : k →+* R₀)
    (hs_mk : ∀ w, mkp (s w) = s₀ (WittVector.constantCoeff w))
    (x : Fin d → R) (hx : ∀ i, x i ∈ I) (hy_mem : ∀ i, mkp (x i) ∈ I₀) :
    ∃ (φ : MvPowerSeries (Fin d) (WittVector p k) →+* R)
      (φ₀ : MvPowerSeries (Fin d) k →+* R₀),
      φ.comp MvPowerSeries.C = s ∧ (∀ i, φ (MvPowerSeries.X i) = x i) ∧
      φ₀.comp MvPowerSeries.C = s₀ ∧ (∀ i, φ₀ (MvPowerSeries.X i) = mkp (x i)) ∧
      (∀ f, mkp (φ f) = φ₀ (f.map WittVector.constantCoeff)) := by
  let _ : WithIdeal R := ⟨I⟩
  let _ : WithIdeal R₀ := ⟨I₀⟩
  let _ : UniformSpace (WittVector p k) := ⊥
  let _ : UniformSpace k := ⊥
  open scoped MvPowerSeries.WithPiTopology in
  have hI : IsAdic I := rfl
  have hI₀ : IsAdic I₀ := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹_›
  obtain ⟨_, _⟩ := hI₀.isAdicComplete_iff.mp ‹_›
  have hs' : Continuous s := continuous_of_discreteTopology
  have hs₀' : Continuous s₀ := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval x := MvPowerSeries.hasEval_of_mem hI hx
  have ha₀ : MvPowerSeries.HasEval (fun i ↦ mkp (x i)) :=
    MvPowerSeries.hasEval_of_mem hI₀ hy_mem
  let φ : MvPowerSeries (Fin d) (WittVector p k) →+* R := MvPowerSeries.eval₂Hom hs' ha
  let φ₀ : MvPowerSeries (Fin d) k →+* R₀ := MvPowerSeries.eval₂Hom hs₀' ha₀
  refine ⟨φ, φ₀, ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun f ↦ ?_⟩
  · ext a
    simp [φ, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  · simp [φ, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
  · ext a
    simp [φ₀, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  · simp [φ₀, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
  · open scoped MvPowerSeries.WithPiTopology in
    have hmk_cont : Continuous mkp := IsAdic.continuous_of_map_le_radical hI hI₀ hfg hrad
    open scoped MvPowerSeries.WithPiTopology in
    have hcomp : (mkp ∘ MvPowerSeries.eval₂ s x) =
        MvPowerSeries.eval₂ (mkp.comp s) (mkp ∘ x) :=
      MvPowerSeries.comp_eval₂ hs' ha hmk_cont
    open scoped MvPowerSeries.WithPiTopology in
    have hmap_cont : Continuous
        (MvPowerSeries.map (σ := Fin d) (WittVector.constantCoeff (p := p) (R := k))) := by
      refine continuous_pi fun α ↦ ?_
      change Continuous fun a ↦ WittVector.constantCoeff (MvPowerSeries.coeff α a)
      exact Continuous.comp continuous_of_discreteTopology
        (MvPowerSeries.WithPiTopology.continuous_coeff _ α)
    open scoped MvPowerSeries.WithPiTopology in
    have huniq : (MvPowerSeries.eval₂ s₀ (fun i ↦ mkp (x i)) ∘
        MvPowerSeries.map (σ := Fin d) (WittVector.constantCoeff (p := p) (R := k))) =
        MvPowerSeries.eval₂ (mkp.comp s) (mkp ∘ x) := by
      refine MvPowerSeries.eval₂_unique continuous_of_discreteTopology (ha.map hmk_cont)
        ((MvPowerSeries.continuous_eval₂ hs₀' ha₀).comp hmap_cont) fun q ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← MvPowerSeries.coe_eval₂Hom hs₀' ha₀]
      change φ₀ (MvPowerSeries.map (WittVector.constantCoeff (p := p))
          (q : MvPowerSeries (Fin d) (WittVector p k))) =
        MvPolynomial.eval₂ (mkp.comp s) (mkp ∘ x) q
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.coe_C, MvPowerSeries.map_C, MvPolynomial.eval₂_C]
        dsimp only [φ₀]
        rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
        exact (hs_mk a).symm
      | add p₁ p₂ hp₁ hp₂ =>
        rw [MvPolynomial.coe_add, map_add, map_add, MvPolynomial.eval₂_add, hp₁, hp₂]
      | mul_X p₁ i hp₁ =>
        rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, MvPowerSeries.map_X, map_mul,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp₁]
        dsimp only [Function.comp_apply, φ₀]
        rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
    dsimp only [φ, φ₀]
    rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.coe_eval₂Hom]
    exact (congrFun hcomp f).trans (congrFun huniq f).symm

/-- **Cohen Normalization in Mixed Characteristic**: every complete Noetherian local domain
`(R, 𝔪)` of mixed characteristic `(0, p)` with perfect residue field `k = ResidueField R` has
`ringKrullDim R = d + 1` for some `d : ℕ`, admits elements `x : Fin d → R` such that
`Fin.cons (p : R) x` is a system of parameters of `R`, a Witt vector lift
`s : WittVector p k →+* R`, and an injective, module-finite ring homomorphism
`MvPowerSeries (Fin d) (WittVector p k) →+* R`. -/
theorem exists_injective_moduleFinite_wittMvPowerSeries
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃ (d : ℕ) (x : Fin d → R) (s : WittVector p (ResidueField R) →+* R)
      (φ : MvPowerSeries (Fin d) (WittVector p (ResidueField R)) →+* R),
      ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
      IsSystemOfParameters R (Fin.cons (p : R) x) ∧
      φ.comp MvPowerSeries.C = s ∧
      (∀ i, φ (MvPowerSeries.X i) = x i) ∧
      Function.Injective φ ∧
      @Module.Finite (MvPowerSeries (Fin d) (WittVector p (ResidueField R))) R _ _
        φ.toAlgebra.toModule := by
  let k := ResidueField R
  let W := WittVector p k
  have hp_mem : (p : R) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h0 : IsLocalRing.residue R (p : R) = 0 := by
      rw [map_natCast, CharP.cast_eq_zero k p]
    exact not_isUnit_zero (h0 ▸ hunit.map (IsLocalRing.residue R))
  have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_nzd : (p : R) ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hp_ne
  have hp_le : Ideal.span {(p : R)} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  let R₀ := R ⧸ Ideal.span {(p : R)}
  have hnt_R₀ : Nontrivial R₀ := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hp_le))
  have hloc_R₀ : IsLocalRing R₀ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {(p : R)}))
      Ideal.Quotient.mk_surjective
  have hnoeth_R₀ : IsNoetherianRing R₀ := inferInstance
  have hmax_R₀ : maximalIdeal R₀ = (maximalIdeal R).map (Ideal.Quotient.mk _) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  obtain ⟨d, y, hy⟩ := exists_isSystemOfParameters R₀
  choose x hx using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (y i)
  have hdim_drop : ringKrullDim R₀ + 1 = ringKrullDim R :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hp_nzd
      hp_mem
  have hdim_R : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hdim_drop, ← hy.natCast_eq_ringKrullDim]
    push_cast
    rfl
  have hx_mem : ∀ i, x i ∈ maximalIdeal R := fun i ↦ by
    have hyi := hy.mem_maximalIdeal i
    rw [hmax_R₀, ← hx i] at hyi
    obtain ⟨z, hz, hz_eq⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hyi
    have hzx : x i - z ∈ Ideal.span {(p : R)} := Ideal.Quotient.eq.mp hz_eq.symm
    have : x i = z + (x i - z) := (add_sub_cancel z (x i)).symm
    rw [this]
    exact Ideal.add_mem _ hz (hp_le hzx)
  let px : Fin (d + 1) → R := Fin.cons (p : R) x
  have hcons_mem : ∀ i : Fin (d + 1), px i ∈ maximalIdeal R :=
    Fin.cases hp_mem hx_mem
  let I : Ideal R := Ideal.span (Set.range px)
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.range_subset_iff.mpr hcons_mem)
  have hI_rad : I.radical = maximalIdeal R := by
    refine le_antisymm ((maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr hI_le) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hIP, hP⟩ ↦ ?_
    have hpP : Ideal.span {(p : R)} ≤ P :=
      (Ideal.span_singleton_le_iff_mem P).mpr (hIP (Ideal.subset_span ⟨0, rfl⟩))
    let P₀ : Ideal R₀ := P.map (Ideal.Quotient.mk _)
    have hP₀_prime : P₀.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpP
    have hy_P₀ : Ideal.span (Set.range y) ≤ P₀ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [← hx i]
      exact Ideal.mem_map_of_mem _ (hIP (Ideal.subset_span ⟨i.succ, rfl⟩))
    have hmax_le_P₀ : maximalIdeal R₀ ≤ P₀ := by
      rw [← hy.radical_span_range_eq_maximalIdeal]
      exact hP₀_prime.radical_le_iff.mpr hy_P₀
    intro z hz
    have hz₀ : Ideal.Quotient.mk (Ideal.span {(p : R)}) z ∈ P₀ :=
      hmax_le_P₀ (hmax_R₀ ▸ Ideal.mem_map_of_mem _ hz)
    obtain ⟨w, hwP, hwz⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz₀
    have hzw : z - w ∈ Ideal.span {(p : R)} := Ideal.Quotient.eq.mp hwz.symm
    have : z = w + (z - w) := (add_sub_cancel w z).symm
    rw [this]
    exact P.add_mem hwP (hpP hzw)
  have hsop : IsSystemOfParameters R px :=
    (isSystemOfParameters_iff_radical_and_le px).mpr ⟨hI_rad, by rw [hdim_R]⟩
  obtain ⟨s, s₀, hs_mk, hs₀_diff⟩ := exists_witt_lift_and_residue_surj (R := R) p
  have hfin_R₀ : Module.Finite R R₀ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective
  have hcomp_mR_R₀ : IsAdicComplete (maximalIdeal R) R₀ :=
    IsAdicComplete.of_finite (maximalIdeal R) R₀
  have hcomp_R₀ : IsAdicComplete (maximalIdeal R₀) R₀ := by
    rw [hmax_R₀, ← Ideal.Quotient.algebraMap_eq]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) R₀).mpr hcomp_mR_R₀
  let I₀ : Ideal R₀ := Ideal.span (Set.range y)
  have hcomp_I₀ : IsAdicComplete I₀ R₀ :=
    isAdicComplete_of_radical_eq_maximalIdeal hy.span_range_le_maximalIdeal
      hy.radical_span_range_eq_maximalIdeal
  obtain ⟨φ, φ₀, hφ_C, hφ_X, hφ₀_C, hφ₀_X, hmodp⟩ :=
    exists_witt_eval_and_mod_p_abs p
      (Ideal.Quotient.mk (Ideal.span {(p : R)})) (IsNoetherian.noetherian (maximalIdeal R))
      (by rw [← hmax_R₀, hy.radical_span_range_eq_maximalIdeal]) s s₀ hs_mk x hx_mem
      (fun i ↦ by rw [hx i]; exact Ideal.subset_span ⟨i, rfl⟩)
  let A := MvPowerSeries (Fin d) W
  have hfin_A : @Module.Finite A R _ _ φ.toAlgebra.toModule := by
    let _ : Algebra A R := φ.toAlgebra
    let mkp : R →+* R₀ := Ideal.Quotient.mk (Ideal.span {(p : R)})
    have hφ₀_X' : ∀ i, φ₀ (MvPowerSeries.X i) = y i := fun i ↦ (hφ₀_X i).trans (hx i)
    have hs₀_surj :
        ∀ a : ResidueField R₀, ∃ c : k, IsLocalRing.residue R₀ (s₀ c) = a := by
      intro a
      obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, hc⟩ := hs₀_diff r₀
      refine ⟨c, ?_⟩
      change IsLocalRing.residue R₀ (s₀ c) = IsLocalRing.residue R₀ r₀
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmax_R₀,
        ← neg_mem_iff, neg_sub]
      exact hc
    have hfin_R₀_k :
        @Module.Finite (MvPowerSeries (Fin d) k) R₀ _ _ φ₀.toAlgebra.toModule :=
      moduleFinite_mvPowerSeries_of_eval_of_radical_eq_maximalIdeal s₀ hs₀_surj y
        hy.mem_maximalIdeal hy.radical_span_range_eq_maximalIdeal φ₀ hφ₀_C hφ₀_X'
    let _ : Algebra (MvPowerSeries (Fin d) k) R₀ := φ₀.toAlgebra
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' (MvPowerSeries (Fin d) k) R₀
    choose e he using fun j : Fin m ↦ Ideal.Quotient.mk_surjective (f (Pi.single j 1))
    let I_pA : Ideal A := Ideal.span {MvPowerSeries.C (p : W)}
    let I_pR : Ideal R := Ideal.span {(p : R)}
    have hcomp_pR : IsAdicComplete I_pR R := IsAdicComplete.span_singleton_of_mem hp_mem
    have hmap_p : I_pA.map φ = I_pR := by
      rw [Ideal.map_span, Set.image_singleton, ← RingHom.comp_apply φ MvPowerSeries.C, hφ_C,
        map_natCast]
    have hhaus_p : IsHausdorff I_pA R := isHausdorff_comap_of_isAdicComplete φ hmap_p
    have hprec_pA : IsPrecomplete I_pA A := isPrecomplete_span_singleton_C_mvPowerSeries (p : W)
    let g : (Fin m → A) →ₗ[A] R := Fintype.linearCombination A e
    have hsurj_mkQ :
        Function.Surjective ((Submodule.mkQ (I_pA • (⊤ : Submodule A R))).comp g) := by
      intro q
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨c, hc⟩ := hf (mkp r)
      have hc_lift : ∀ j : Fin m, ∃ c' : A, c'.map WittVector.constantCoeff = c j :=
        fun j ↦ by
          refine ⟨fun α ↦
            (WittVector.constantCoeff_surjective (p := p)
              (MvPowerSeries.coeff α (c j))).choose, ?_⟩
          ext α
          exact (WittVector.constantCoeff_surjective (p := p)
            (MvPowerSeries.coeff α (c j))).choose_spec
      choose c' hc' using hc_lift
      refine ⟨c', ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        Ideal.smul_top_eq_map,
        show Ideal.map (algebraMap A R) I_pA = I_pA.map φ from rfl, hmap_p]
      change g c' - r ∈ I_pR
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change mkp (∑ j : Fin m, φ (c' j) * e j) = mkp r
      rw [map_sum, ← hc]
      have hc_sum : c = ∑ j : Fin m, c j • Pi.single j (1 : MvPowerSeries (Fin d) k) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hc_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_smul, hmodp (c' j), hc' j, he j]
      rfl
    exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective hsurj_mkQ)
  have hinj : Function.Injective φ := by
    let P := RingHom.ker φ
    let _ : Algebra A R := φ.toAlgebra
    let _ : Algebra (A ⧸ P) R := (RingHom.kerLift φ).toAlgebra
    have hinj_lift : Function.Injective (RingHom.kerLift φ) := RingHom.kerLift_injective φ
    have hff : FaithfulSMul (A ⧸ P) R :=
      (faithfulSMul_iff_algebraMap_injective (A ⧸ P) R).mpr hinj_lift
    have hint_A : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
    have hint_q : Algebra.IsIntegral (A ⧸ P) R := by
      refine ⟨fun r ↦ ?_⟩
      obtain ⟨q, hq_monic, hq_eval⟩ := hint_A.isIntegral r
      refine ⟨q.map (Ideal.Quotient.mk P), hq_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show (algebraMap (A ⧸ P) R).comp (Ideal.Quotient.mk P) = φ from
          RingHom.ext fun _ ↦ rfl]
      exact hq_eval
    have hdim_q : ringKrullDim (A ⧸ P) = ringKrullDim R :=
      (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul).symm
    have hdvr : IsDiscreteValuationRing W := WittVector.isDiscreteValuationRing
    have hdim_W : ringKrullDim W = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one W
    have hdim_A : ringKrullDim A = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_mvPowerSeries_fin, hdim_W, add_comm (1 : WithBot ℕ∞)]
      push_cast
      rfl
    have hfin_dim : FiniteRingKrullDim A := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hdim_A
    have hmk_inj : Function.Injective (Ideal.Quotient.mk P) :=
      (RingHom.injective_iff_ringKrullDim_le_of_surjective (Ideal.Quotient.mk P)
        Ideal.Quotient.mk_surjective).mpr (by rw [hdim_A, hdim_q, hdim_R])
    change Function.Injective ((RingHom.kerLift φ).comp (Ideal.Quotient.mk P))
    exact hinj_lift.comp hmk_inj
  exact ⟨d, x, s, φ, hdim_R, hsop, hφ_C, hφ_X, hinj, hfin_A⟩

end MixedChar

end BigCohenMacaulay
