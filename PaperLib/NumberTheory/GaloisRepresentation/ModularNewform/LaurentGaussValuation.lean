/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalLaurentField
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ResidueValuationExtension

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transcendental Gauss Valuations on Formal Laurent Fields and Rational Function Fields

This module constructs the transcendental Gauss valuation on `FormalLaurentCharZero L`, proves
freeness of finitely generated torsion-free modules over valuation rings, and builds the
rational-function Gauss valuation on `RatFunc K`, under standard Lean axioms:

1. **Transcendental Gauss valuation on `FormalLaurentCharZero L`** (Section 1):
   * Given a discrete valuation ring `W` with injective `φ_W : W →+* L` and residue embedding
     `ι_res : (W ⧸ 𝔪_W) →+* 𝔽̄_ℓ`, constructs the discrete Gauss valuation subring
     `laurentGaussDvr φ_W hφ_inj` on `laurentIntField φ_W ⊆ LaurentSeries L` with residue field
     `(W ⧸ 𝔪_W)⸨X⸩` (`laurentGaussDvrResidueEquiv`), and extends it via
     `exists_valuationSubring_dominating_isAlgebraic_residueField` to
     `V : ValuationSubring (FormalLaurentCharZero L)` equipped with a residue embedding
     `e_res : IsLocalRing.ResidueField V →+* FormalLaurentMod ℓ` compatible with coefficientwise
     reduction on `W⟦X⟧` and `W` (`exists_formalLaurentCharZero_gaussValSubring_of_hom`,
     `exists_formalLaurentCharZero_gaussValSubring`,
     `exists_formalLaurentCharZero_gaussValSubring_std`).
2. **Free modules over valuation rings** (Section 2):
   * Proves via Nakayama's lemma that every finitely generated torsion-free module over a valuation
     ring admits a finite basis (`exists_basis_of_finite_of_isTorsionFree_valuationRing`,
     `module_free_of_finite_of_isTorsionFree_valuationRing`).
3. **Polynomial and rational-function Gauss valuations** (Section 3):
   * Constructs `polyGaussValuation V` on `K[X]` and `ratFuncGaussValuation V` on `RatFunc K`
     with value group `V.ValueGroup` and residue field `RatFunc (IsLocalRing.ResidueField V)`
     (`ratFuncGaussValSubringResidueEquiv`).

## References

* N. Bourbaki, *Commutative Algebra*, Ch. VI (Valuations), Springer (1989).
* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* P. Roquette, *Zur Theorie der Konstantenreduktion algebraischer Mannigfaltigkeiten*,
  J. Reine Angew. Math. **200** (1958), 1–44.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open IsLocalRing Polynomial PowerSeries
open PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
open scoped BigOperators IntermediateField LaurentSeries TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

universe u v

/-! ### 1. Transcendental Gauss Valuation on `FormalLaurentCharZero L` -/

section FormalLaurentGaussValuation

/-- Wrapper around `IsAlgClosed.lift` avoiding local `let`-unfolding in typeclass synthesis. -/
private noncomputable def algClosedLift {F E M : Type*} [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra F M] [Algebra.IsAlgebraic F E] [IsAlgClosed M] : E →ₐ[F] M :=
  IsAlgClosed.lift

/-- Exposed canonical embedding `L⟦X⟧ →+* FormalLaurentCharZero L` agreeing with
`algebraMap L (FormalLaurentCharZero L)` on constants and intertwining `d⁄dX` with
`formalLaurentCharZeroDeriv L`. -/
@[expose] noncomputable def powerSeriesToFormalLaurentStd (L : Type u) [Field L] :
    L⟦X⟧ →+* FormalLaurentCharZero L :=
  (algebraMap (LaurentSeries L) (FormalLaurentCharZero L)).comp (HahnSeries.ofPowerSeries ℤ L)

theorem powerSeriesToFormalLaurentStd_injective (L : Type u) [Field L] :
    Function.Injective (powerSeriesToFormalLaurentStd L) :=
  (algebraMap (LaurentSeries L) (FormalLaurentCharZero L)).injective.comp
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := L))

@[simp]
theorem powerSeriesToFormalLaurentStd_C (L : Type u) [Field L] (c : L) :
    powerSeriesToFormalLaurentStd L (PowerSeries.C c) =
      algebraMap L (FormalLaurentCharZero L) c := by
  rw [powerSeriesToFormalLaurentStd, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply L (LaurentSeries L) (FormalLaurentCharZero L),
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self, RingHom.id_apply]

@[simp]
theorem formalLaurentCharZeroDeriv_powerSeriesStd (L : Type u) [Field L] [CharZero L]
    (P : L⟦X⟧) :
    formalLaurentCharZeroDeriv L (powerSeriesToFormalLaurentStd L P) =
      powerSeriesToFormalLaurentStd L (d⁄dX P) := by
  rw [powerSeriesToFormalLaurentStd, RingHom.comp_apply, RingHom.comp_apply,
    formalLaurentCharZeroDeriv_algebraMap, ← PowerSeries.coe_derivative]

/-- Coefficientwise ring homomorphism on formal Laurent series induced by `f : R →+* S`. -/
def laurentMapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_add' x y := by ext n; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

theorem laurentMapHom_ofPowerSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R⟦X⟧) :
    laurentMapHom f (HahnSeries.ofPowerSeries ℤ R P) =
      HahnSeries.ofPowerSeries ℤ S (PowerSeries.map f P) := by
  ext n
  change ((HahnSeries.ofPowerSeries ℤ R P).map f).coeff n = _
  rw [HahnSeries.map_coeff]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  | negSucc k =>
    have h1 : (HahnSeries.ofPowerSeries ℤ R P).coeff (Int.negSucc k) = 0 :=
      (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨P, rfl⟩) _ (Int.negSucc_lt_zero k)
    have h2 : (HahnSeries.ofPowerSeries ℤ S (PowerSeries.map f P)).coeff (Int.negSucc k) = 0 :=
      (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _ (Int.negSucc_lt_zero k)
    rw [h1, h2, map_zero]

theorem laurentMapHom_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    laurentMapHom f (HahnSeries.C a) = HahnSeries.C (f a) :=
  HahnSeries.map_C a f

/-- Subring `R₀ ⊆ LaurentSeries L` of formal Laurent series whose coefficients all lie in the
image of `φ_W : W →+* L`. -/
def laurentIntSubring {W L : Type*} [CommRing W] [Field L] (φ_W : W →+* L) :
    Subring (LaurentSeries L) where
  carrier := {f | ∀ n : ℤ, f.coeff n ∈ Set.range φ_W}
  zero_mem' _ := ⟨0, map_zero φ_W⟩
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    · exact ⟨1, map_one φ_W⟩
    · exact ⟨0, map_zero φ_W⟩
  add_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a + b, by rw [map_add, ha, hb, HahnSeries.coeff_add]⟩
  neg_mem' {f} hf n := by
    obtain ⟨a, ha⟩ := hf n
    exact ⟨-a, by rw [map_neg, ha, HahnSeries.coeff_neg]⟩
  mul_mem' {f g} hf hg n := by
    rw [HahnSeries.coeff_mul]
    refine Subring.sum_mem φ_W.range fun x _ ↦ ?_
    exact Subring.mul_mem φ_W.range (hf x.1) (hg x.2)

/-- Every power series over `W` maps into `laurentIntSubring φ_W`. -/
theorem ofPowerSeries_map_mem_laurentIntSubring {W L : Type*} [CommRing W] [Field L]
    (φ_W : W →+* L) (P : W⟦X⟧) :
    HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P) ∈ laurentIntSubring φ_W := by
  intro n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
    exact ⟨PowerSeries.coeff k P, rfl⟩
  | negSucc k =>
    have h0 : (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P)).coeff (Int.negSucc k) = 0 :=
      (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _ (Int.negSucc_lt_zero k)
    exact ⟨0, by rw [map_zero, h0]⟩

/-- Constant Laurent series coming from `W` lie in `laurentIntSubring φ_W`. -/
theorem C_mem_laurentIntSubring {W L : Type*} [CommRing W] [Field L] (φ_W : W →+* L) (w : W) :
    HahnSeries.C (φ_W w) ∈ laurentIntSubring φ_W := by
  intro n
  by_cases hn : n = 0
  · subst hn; exact ⟨w, by simp⟩
  · exact ⟨0, by simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]⟩

/-- Canonical `W`-valued lift of an element of `laurentIntSubring φ_W` when `φ_W` is injective. -/
private noncomputable def laurentIntLift {W L : Type*} [CommRing W] [Field L] (φ_W : W →+* L)
    (hφ_inj : Function.Injective φ_W) (f : laurentIntSubring φ_W) : LaurentSeries W where
  coeff n := (f.2 n).choose
  isPWO_support' := f.1.isPWO_support.mono fun n hn h0 ↦ hn <| by
    have hc : (f.2 n).choose = 0 :=
      hφ_inj ((f.2 n).choose_spec.trans (h0.trans (map_zero φ_W).symm))
    exact hc

private theorem laurentIntLift_map {W L : Type*} [CommRing W] [Field L] (φ_W : W →+* L)
    (hφ_inj : Function.Injective φ_W) (f : laurentIntSubring φ_W) :
    laurentMapHom φ_W (laurentIntLift φ_W hφ_inj f) = f.1 := by
  ext n
  exact (f.2 n).choose_spec

private theorem laurentMapHom_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (laurentMapHom f) := fun x y h ↦ by
  ext n
  apply hf
  exact congrArg (fun s : LaurentSeries S ↦ s.coeff n) h

/-- Coefficientwise reduction `laurentIntSubring φ_W →+* LaurentSeries (ResidueField W)` when `φ_W`
is injective. -/
noncomputable def laurentIntResidueHom {W L : Type*} [CommRing W] [IsLocalRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) :
    laurentIntSubring φ_W →+* LaurentSeries (ResidueField W) where
  toFun f := laurentMapHom (IsLocalRing.residue W) (laurentIntLift φ_W hφ_inj f)
  map_zero' := by
    have h0 : laurentIntLift φ_W hφ_inj 0 = 0 :=
      laurentMapHom_injective hφ_inj (by rw [laurentIntLift_map, map_zero]; rfl)
    rw [h0, map_zero]
  map_one' := by
    have h1 : laurentIntLift φ_W hφ_inj 1 = 1 :=
      laurentMapHom_injective hφ_inj (by rw [laurentIntLift_map, map_one]; rfl)
    rw [h1, map_one]
  map_add' f g := by
    have hadd : laurentIntLift φ_W hφ_inj (f + g) =
        laurentIntLift φ_W hφ_inj f + laurentIntLift φ_W hφ_inj g :=
      laurentMapHom_injective hφ_inj (by
        rw [laurentIntLift_map, map_add, laurentIntLift_map, laurentIntLift_map]; rfl)
    rw [hadd, map_add]
  map_mul' f g := by
    have hmul : laurentIntLift φ_W hφ_inj (f * g) =
        laurentIntLift φ_W hφ_inj f * laurentIntLift φ_W hφ_inj g :=
      laurentMapHom_injective hφ_inj (by
        rw [laurentIntLift_map, map_mul, laurentIntLift_map, laurentIntLift_map]; rfl)
    rw [hmul, map_mul]

theorem laurentIntResidueHom_surjective {W L : Type*} [CommRing W] [IsLocalRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) :
    Function.Surjective (laurentIntResidueHom φ_W hφ_inj) := by
  classical
  intro s
  let lift : ℤ → W := fun n ↦
    if s.coeff n = 0 then 0 else (IsLocalRing.residue_surjective (s.coeff n)).choose
  let fW : LaurentSeries W :=
    { coeff := lift
      isPWO_support' := s.isPWO_support.mono fun n hn hs0 ↦ hn (by simp [lift, hs0]) }
  let f : laurentIntSubring φ_W := ⟨laurentMapHom φ_W fW, fun n ↦ ⟨lift n, rfl⟩⟩
  refine ⟨f, ?_⟩
  have hlift_eq : laurentIntLift φ_W hφ_inj f = fW :=
    laurentMapHom_injective hφ_inj (laurentIntLift_map φ_W hφ_inj f)
  change laurentMapHom (IsLocalRing.residue W) (laurentIntLift φ_W hφ_inj f) = s
  rw [hlift_eq]
  ext n
  change IsLocalRing.residue W (lift n) = s.coeff n
  dsimp only [lift]
  split_ifs with hs0
  · rw [map_zero, hs0]
  · exact (IsLocalRing.residue_surjective (s.coeff n)).choose_spec

theorem laurentIntResidueHom_ofPowerSeries {W L : Type*} [CommRing W] [IsLocalRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) (P : W⟦X⟧) :
    laurentIntResidueHom φ_W hφ_inj
        ⟨HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P),
          ofPowerSeries_map_mem_laurentIntSubring φ_W P⟩ =
      HahnSeries.ofPowerSeries ℤ (ResidueField W) (PowerSeries.map (IsLocalRing.residue W) P) := by
  have hlift : laurentIntLift φ_W hφ_inj
      ⟨HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P),
        ofPowerSeries_map_mem_laurentIntSubring φ_W P⟩ = HahnSeries.ofPowerSeries ℤ W P :=
    laurentMapHom_injective hφ_inj (by
      rw [laurentIntLift_map, laurentMapHom_ofPowerSeries])
  change laurentMapHom (IsLocalRing.residue W) _ = _
  rw [hlift, laurentMapHom_ofPowerSeries]

theorem laurentIntResidueHom_C {W L : Type*} [CommRing W] [IsLocalRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) (w : W) :
    laurentIntResidueHom φ_W hφ_inj ⟨HahnSeries.C (φ_W w), C_mem_laurentIntSubring φ_W w⟩ =
      HahnSeries.C (IsLocalRing.residue W w) := by
  have hlift : laurentIntLift φ_W hφ_inj ⟨HahnSeries.C (φ_W w), C_mem_laurentIntSubring φ_W w⟩ =
      HahnSeries.C w :=
    laurentMapHom_injective hφ_inj (by rw [laurentIntLift_map, laurentMapHom_C])
  change laurentMapHom (IsLocalRing.residue W) _ = _
  rw [hlift, laurentMapHom_C]

/-- **DVR Content Extraction on `W⸨X⸩`**: in a discrete valuation ring `W` with uniformizer `ϖ`,
every nonzero `f ∈ laurentIntSubring φ_W` factors as `C(φ_W ϖ)^m * g` with `g ∈ laurentIntSubring`
having nonzero reduction modulo `𝔪_W`. -/
theorem exists_irred_pow_mul_not_mem_ker {W L : Type*} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field L] (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W)
    {ϖ : W} (hϖ : Irreducible ϖ) (f : laurentIntSubring φ_W) (hf0 : f ≠ 0) :
    ∃ (m : ℕ) (g : laurentIntSubring φ_W),
      laurentIntResidueHom φ_W hφ_inj g ≠ 0 ∧
      f.1 = HahnSeries.C (φ_W ϖ) ^ m * g.1 := by
  classical
  have hf1 : f.1 ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  have hex_k : ∃ k : ℕ, ∃ n : ℤ, (f.2 n).choose ≠ 0 ∧ ∃ u : Wˣ, (f.2 n).choose = u * ϖ ^ k := by
    have hne : ∃ n : ℤ, f.1.coeff n ≠ 0 := by
      by_contra hall; push Not at hall; exact hf1 (by ext n; exact hall n)
    obtain ⟨n, hn⟩ := hne
    have hc0 : (f.2 n).choose ≠ 0 := fun h0 ↦ hn (by rw [← (f.2 n).choose_spec, h0, map_zero])
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
    exact ⟨k, n, hc0, u, hu⟩
  let m : ℕ := Nat.find hex_k
  obtain ⟨n₀, _hn₀0, u₀, hu₀⟩ := Nat.find_spec hex_k
  have hdvd : ∀ n : ℤ, ϖ ^ m ∣ (f.2 n).choose := fun n ↦ by
    rcases eq_or_ne (f.2 n).choose 0 with h0 | h0
    · rw [h0]; exact dvd_zero _
    · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
      have hmk : m ≤ k := Nat.find_min' hex_k ⟨n, h0, u, hu⟩
      rw [hu]
      exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ hmk) (u : W)
  let g_coeff : ℤ → W := fun n ↦ (hdvd n).choose
  have hg_spec : ∀ n : ℤ, (f.2 n).choose = ϖ ^ m * g_coeff n := fun n ↦ (hdvd n).choose_spec
  let gW : LaurentSeries W :=
    { coeff := g_coeff
      isPWO_support' := f.1.isPWO_support.mono fun n hn hfn ↦ hn <| by
        have hc0 : (f.2 n).choose = 0 :=
          hφ_inj ((f.2 n).choose_spec.trans (hfn.trans (map_zero φ_W).symm))
        rw [hg_spec n] at hc0
        exact (mul_eq_zero.mp hc0).resolve_left (pow_ne_zero m hϖ.ne_zero) }
  let g : laurentIntSubring φ_W := ⟨laurentMapHom φ_W gW, fun n ↦ ⟨g_coeff n, rfl⟩⟩
  have hfac : f.1 = HahnSeries.C (φ_W ϖ) ^ m * g.1 := by
    ext n
    rw [← map_pow, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      ← (f.2 n).choose_spec, hg_spec n, map_mul, map_pow]
    rfl
  have hgnz : laurentIntResidueHom φ_W hφ_inj g ≠ 0 := by
    have hglift : laurentIntLift φ_W hφ_inj g = gW :=
      laurentMapHom_injective hφ_inj (laurentIntLift_map φ_W hφ_inj g)
    intro h0
    have hcn0 := congrArg (fun s : LaurentSeries (ResidueField W) ↦ s.coeff n₀) h0
    change (laurentMapHom (IsLocalRing.residue W) (laurentIntLift φ_W hφ_inj g)).coeff n₀ = 0
      at hcn0
    rw [hglift] at hcn0
    change IsLocalRing.residue W (g_coeff n₀) = 0 at hcn0
    rw [IsLocalRing.residue_eq_zero_iff] at hcn0
    have hgu : g_coeff n₀ = (u₀ : W) := by
      have h1 : ϖ ^ m * g_coeff n₀ = ϖ ^ m * (u₀ : W) := by
        rw [← hg_spec n₀, hu₀, mul_comm]
      exact mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) h1
    rw [hgu] at hcn0
    exact (IsLocalRing.mem_maximalIdeal _).mp hcn0 u₀.isUnit
  exact ⟨m, g, hgnz, hfac⟩

/-- Subfield of `LaurentSeries L` consisting of fractions `f / g` (`f, g ∈ laurentIntSubring`). -/
def laurentIntField {W L : Type*} [CommRing W] [Field L] (φ_W : W →+* L) :
    Subfield (LaurentSeries L) where
  carrier := {z | ∃ f g : laurentIntSubring φ_W, g.1 ≠ 0 ∧ z = f.1 / g.1}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := fun {a b} ⟨f₁, g₁, hg₁, ha⟩ ⟨f₂, g₂, hg₂, hb⟩ ↦
    ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, by
      change a + b = (f₁.1 * g₂.1 + f₂.1 * g₁.1) / (g₁.1 * g₂.1)
      rw [ha, hb, div_add_div _ _ hg₁ hg₂, mul_comm g₁.1 f₂.1]⟩
  neg_mem' := fun {a} ⟨f, g, hg, ha⟩ ↦ ⟨-f, g, hg, by
    change -a = (-f.1) / g.1; rw [ha, neg_div]⟩
  mul_mem' := fun {a b} ⟨f₁, g₁, hg₁, ha⟩ ⟨f₂, g₂, hg₂, hb⟩ ↦
    ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, by
      change a * b = (f₁.1 * f₂.1) / (g₁.1 * g₂.1)
      rw [ha, hb, div_mul_div_comm]⟩
  inv_mem' := fun {a} ⟨f, g, _hg, ha⟩ ↦ by
    rcases eq_or_ne f.1 0 with hf0 | hf0
    · exact ⟨0, 1, one_ne_zero, by rw [ha, hf0, zero_div, inv_zero]; simp⟩
    · exact ⟨g, f, hf0, by rw [ha, inv_div]⟩

/-- **Discrete Gauss Valuation Subring on `laurentIntField φ_W`**: consists of ratios `f / g`
with `f, g ∈ laurentIntSubring φ_W` and `laurentIntResidueHom g ≠ 0`. -/
noncomputable def laurentGaussDvr {W L : Type*} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field L] (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) :
    ValuationSubring (laurentIntField φ_W) where
  carrier := {z | ∃ f g : laurentIntSubring φ_W,
    laurentIntResidueHom φ_W hφ_inj g ≠ 0 ∧ (z : LaurentSeries L) = f.1 / g.1}
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := fun {a} ⟨f, g, hg, ha⟩ ↦ ⟨-f, g, hg, by
    change -(a : LaurentSeries L) = (-f.1) / g.1; rw [ha, neg_div]⟩
  add_mem' := fun {a b} ⟨f₁, g₁, hg₁, ha⟩ ⟨f₂, g₂, hg₂, hb⟩ ↦ by
    have hg₁0 : g₁.1 ≠ 0 := fun h ↦ hg₁ (by rw [show g₁ = 0 from Subtype.ext h, map_zero])
    have hg₂0 : g₂.1 ≠ 0 := fun h ↦ hg₂ (by rw [show g₂ = 0 from Subtype.ext h, map_zero])
    refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, by rw [map_mul]; exact mul_ne_zero hg₁ hg₂, ?_⟩
    change (a : LaurentSeries L) + (b : LaurentSeries L) =
      (f₁.1 * g₂.1 + f₂.1 * g₁.1) / (g₁.1 * g₂.1)
    rw [ha, hb, div_add_div _ _ hg₁0 hg₂0, mul_comm g₁.1 f₂.1]
  mul_mem' := fun {a b} ⟨f₁, g₁, hg₁, ha⟩ ⟨f₂, g₂, hg₂, hb⟩ ↦
    ⟨f₁ * f₂, g₁ * g₂, by rw [map_mul]; exact mul_ne_zero hg₁ hg₂, by
      change (a : LaurentSeries L) * (b : LaurentSeries L) = (f₁.1 * f₂.1) / (g₁.1 * g₂.1)
      rw [ha, hb, div_mul_div_comm]⟩
  mem_or_inv_mem' z := by
    obtain ⟨f, g, hg0, hz⟩ := z.2
    rcases eq_or_ne f 0 with rfl | hf0
    · left
      exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by
        change (z : LaurentSeries L) = 0 / 1; rw [hz]; simp⟩
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
      obtain ⟨m₁, f', hf', hfeq⟩ := exists_irred_pow_mul_not_mem_ker φ_W hφ_inj hϖ f hf0
      obtain ⟨m₂, g', hg', hgeq⟩ := exists_irred_pow_mul_not_mem_ker φ_W hφ_inj hϖ g
        (fun h ↦ hg0 (congrArg Subtype.val h))
      have hϖL : (HahnSeries.C (φ_W ϖ) : LaurentSeries L) ≠ 0 :=
        HahnSeries.C_ne_zero ((map_ne_zero_iff φ_W hφ_inj).mpr hϖ.ne_zero)
      let cϖ : laurentIntSubring φ_W := ⟨HahnSeries.C (φ_W ϖ), C_mem_laurentIntSubring φ_W ϖ⟩
      rcases le_total m₂ m₁ with hle | hle
      · left
        refine ⟨cϖ ^ (m₁ - m₂) * f', g', hg', ?_⟩
        rw [hz, hfeq, hgeq]
        have hm : m₁ = (m₁ - m₂) + m₂ := (Nat.sub_add_cancel hle).symm
        change (HahnSeries.C (φ_W ϖ) ^ m₁ * f'.1) / (HahnSeries.C (φ_W ϖ) ^ m₂ * g'.1) =
          (HahnSeries.C (φ_W ϖ) ^ (m₁ - m₂) * f'.1) / g'.1
        conv_lhs => rw [hm, pow_add]
        rw [mul_assoc, mul_comm (HahnSeries.C (φ_W ϖ) ^ m₂), ← mul_assoc,
          mul_comm (HahnSeries.C (φ_W ϖ) ^ m₂) g'.1,
          mul_div_mul_right _ _ (pow_ne_zero m₂ hϖL)]
      · right
        refine ⟨cϖ ^ (m₂ - m₁) * g', f', hf', ?_⟩
        change (z : LaurentSeries L)⁻¹ = (HahnSeries.C (φ_W ϖ) ^ (m₂ - m₁) * g'.1) / f'.1
        rw [hz, inv_div, hfeq, hgeq]
        have hm : m₂ = (m₂ - m₁) + m₁ := (Nat.sub_add_cancel hle).symm
        conv_lhs => rw [hm, pow_add]
        rw [mul_assoc, mul_comm (HahnSeries.C (φ_W ϖ) ^ m₁), ← mul_assoc,
          mul_comm (HahnSeries.C (φ_W ϖ) ^ m₁) f'.1,
          mul_div_mul_right _ _ (pow_ne_zero m₁ hϖL)]

/-- Residue-field isomorphism `ResidueField (laurentGaussDvr φ_W hφ_inj) ≃+* (W ⧸ 𝔪_W)⸨X⸩`. -/
noncomputable def laurentGaussDvrResidueEquiv {W L : Type*} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field L] (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) :
    ResidueField (laurentGaussDvr φ_W hφ_inj) ≃+* LaurentSeries (ResidueField W) := by
  let V₀ := laurentGaussDvr φ_W hφ_inj
  let hres := laurentIntResidueHom φ_W hφ_inj
  have hwd : ∀ (f₁ g₁ f₂ g₂ : laurentIntSubring φ_W),
      hres g₁ ≠ 0 → hres g₂ ≠ 0 → f₁.1 / g₁.1 = f₂.1 / g₂.1 →
      hres f₁ / hres g₁ = hres f₂ / hres g₂ := fun f₁ g₁ f₂ g₂ hg₁ hg₂ heq ↦ by
    have hg₁0 : g₁.1 ≠ 0 := fun h ↦ hg₁ (by rw [show g₁ = 0 from Subtype.ext h, map_zero])
    have hg₂0 : g₂.1 ≠ 0 := fun h ↦ hg₂ (by rw [show g₂ = 0 from Subtype.ext h, map_zero])
    have hmul : f₁ * g₂ = f₂ * g₁ := Subtype.ext ((div_eq_div_iff hg₁0 hg₂0).mp heq)
    have hmul' := congrArg hres hmul
    rw [map_mul, map_mul] at hmul'
    exact (div_eq_div_iff hg₁ hg₂).mpr hmul'
  let evalRes : V₀ →+* LaurentSeries (ResidueField W) :=
    { toFun := fun z ↦ hres z.2.choose / hres z.2.choose_spec.choose
      map_zero' := by
        have hspec := (0 : V₀).2.choose_spec.choose_spec
        have h1 := hwd _ _ 0 1 hspec.1 (by rw [map_one]; exact one_ne_zero)
          (hspec.2.symm.trans (by simp))
        simpa [map_zero, map_one] using h1
      map_one' := by
        have hspec := (1 : V₀).2.choose_spec.choose_spec
        have h1 := hwd _ _ 1 1 hspec.1 (by rw [map_one]; exact one_ne_zero)
          (hspec.2.symm.trans (by simp))
        simpa [map_one] using h1
      map_add' := fun a b ↦ by
        let f₁ := a.2.choose
        let g₁ := a.2.choose_spec.choose
        let f₂ := b.2.choose
        let g₂ := b.2.choose_spec.choose
        have ha : hres g₁ ≠ 0 ∧ (a.1 : LaurentSeries L) = f₁.1 / g₁.1 :=
          a.2.choose_spec.choose_spec
        have hb : hres g₂ ≠ 0 ∧ (b.1 : LaurentSeries L) = f₂.1 / g₂.1 :=
          b.2.choose_spec.choose_spec
        have hab := (a + b).2.choose_spec.choose_spec
        have hg10 : g₁.1 ≠ 0 := fun h ↦ ha.1 (by rw [show g₁ = 0 from Subtype.ext h, map_zero])
        have hg20 : g₂.1 ≠ 0 := fun h ↦ hb.1 (by rw [show g₂ = 0 from Subtype.ext h, map_zero])
        have hsum : ((a + b : V₀).1 : LaurentSeries L) =
            (f₁ * g₂ + f₂ * g₁).1 / (g₁ * g₂).1 := by
          change (a.1 : LaurentSeries L) + (b.1 : LaurentSeries L) =
            (f₁.1 * g₂.1 + f₂.1 * g₁.1) / (g₁.1 * g₂.1)
          rw [ha.2, hb.2, div_add_div _ _ hg10 hg20, mul_comm g₁.1 f₂.1]
        have h1 := hwd _ _ (f₁ * g₂ + f₂ * g₁) (g₁ * g₂) hab.1
          (by rw [map_mul]; exact mul_ne_zero ha.1 hb.1) (hab.2.symm.trans hsum)
        rw [h1, map_add, map_mul, map_mul, map_mul, div_add_div _ _ ha.1 hb.1,
          mul_comm (hres g₁) (hres f₂)]
      map_mul' := fun a b ↦ by
        let f₁ := a.2.choose
        let g₁ := a.2.choose_spec.choose
        let f₂ := b.2.choose
        let g₂ := b.2.choose_spec.choose
        have ha : hres g₁ ≠ 0 ∧ (a.1 : LaurentSeries L) = f₁.1 / g₁.1 :=
          a.2.choose_spec.choose_spec
        have hb : hres g₂ ≠ 0 ∧ (b.1 : LaurentSeries L) = f₂.1 / g₂.1 :=
          b.2.choose_spec.choose_spec
        have hab := (a * b).2.choose_spec.choose_spec
        have hprod : ((a * b : V₀).1 : LaurentSeries L) = (f₁ * f₂).1 / (g₁ * g₂).1 := by
          change (a.1 : LaurentSeries L) * (b.1 : LaurentSeries L) = (f₁.1 * f₂.1) / (g₁.1 * g₂.1)
          rw [ha.2, hb.2, div_mul_div_comm]
        have h1 := hwd _ _ (f₁ * f₂) (g₁ * g₂) hab.1
          (by rw [map_mul]; exact mul_ne_zero ha.1 hb.1) (hab.2.symm.trans hprod)
        rw [h1, map_mul, map_mul, div_mul_div_comm] }
  have hker : RingHom.ker evalRes = IsLocalRing.maximalIdeal V₀ := by
    ext z
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    refine ⟨fun hz hu ↦ ?_, fun hnu ↦ ?_⟩
    · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
      have h1 := congrArg evalRes hw
      rw [map_mul, map_one, hz, zero_mul] at h1
      exact zero_ne_one h1
    · by_contra hne
      apply hnu
      let f := z.2.choose
      let g := z.2.choose_spec.choose
      have hz : hres g ≠ 0 ∧ (z.1 : LaurentSeries L) = f.1 / g.1 := z.2.choose_spec.choose_spec
      have hfne : hres f ≠ 0 := fun h0 ↦ hne (by
        change hres f / hres g = 0; rw [h0, zero_div])
      have hf0 : f.1 ≠ 0 := fun h ↦ hfne (by rw [show f = 0 from Subtype.ext h, map_zero])
      have hg0 : g.1 ≠ 0 := fun h ↦ hz.1 (by rw [show g = 0 from Subtype.ext h, map_zero])
      let w : laurentIntField φ_W := ⟨g.1 / f.1, ⟨g, f, hf0, rfl⟩⟩
      have hw : w ∈ V₀ := ⟨g, f, hfne, rfl⟩
      refine isUnit_iff_exists_inv.mpr ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (z.1 : LaurentSeries L) * (g.1 / f.1) = 1
      rw [hz.2, div_mul_div_comm, mul_comm f.1 g.1, div_self (mul_ne_zero hg0 hf0)]
  have hsurj : Function.Surjective evalRes := fun s ↦ by
    obtain ⟨f, rfl⟩ := laurentIntResidueHom_surjective φ_W hφ_inj s
    let z : laurentIntField φ_W := ⟨f.1, ⟨f, 1, one_ne_zero, (div_one _).symm⟩⟩
    have hz : z ∈ V₀ := ⟨f, 1, by rw [map_one]; exact one_ne_zero, (div_one _).symm⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    have hsp := hz.choose_spec.choose_spec
    have h1 := hwd _ _ f 1 hsp.1 (by rw [map_one]; exact one_ne_zero)
      (hsp.2.symm.trans (div_one _).symm)
    simpa [evalRes, map_one] using h1
  let hom : ResidueField V₀ →+* LaurentSeries (ResidueField W) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V₀) evalRes fun x hx ↦
      RingHom.mem_ker.mp (hker.symm ▸ hx)
  exact RingEquiv.ofBijective hom ⟨hom.injective, fun s ↦ by
    obtain ⟨z, rfl⟩ := hsurj s
    exact ⟨IsLocalRing.residue V₀ z, rfl⟩⟩

/-- **Transcendental Gauss Valuation on `FormalLaurentCharZero L` (General Embedding Form)**:
given a DVR `W` with injective `φ_W : W →+* L`, any injective ring homomorphism
`embL : L⟦X⟧ →+* FormalLaurentCharZero L`, and a residue embedding
`ι_res : (W ⧸ 𝔪_W) →+* 𝔽̄_ℓ`, produces a valuation subring
`V : ValuationSubring (FormalLaurentCharZero L)` with algebraically closed residue field and an
embedding `e_res : ResidueField V →+* FormalLaurentMod ℓ` compatible with coefficientwise reduction
on `W⟦X⟧` and `W`. -/
theorem exists_formalLaurentCharZero_gaussValSubring_of_hom
    {W L : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W)
    (embL : L⟦X⟧ →+* FormalLaurentCharZero L) (hembL_inj : Function.Injective embL)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ)) :
    ∃ (V : ValuationSubring (FormalLaurentCharZero L))
      (e_res : ResidueField V →+* FormalLaurentMod ℓ),
      IsAlgClosed (ResidueField V) ∧
      (∀ P : W⟦X⟧, embL (PowerSeries.map φ_W P) ∈ V) ∧
      (∀ (P : W⟦X⟧) (hP : embL (PowerSeries.map φ_W P) ∈ V),
        e_res (IsLocalRing.residue V ⟨_, hP⟩) =
          algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
            (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
              (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) P))) ∧
      (∀ w : W, embL (PowerSeries.C (φ_W w)) ∈ V) ∧
      (∀ (w : W) (hw : embL (PowerSeries.C (φ_W w)) ∈ V),
        e_res (IsLocalRing.residue V ⟨_, hw⟩) =
          algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
            (ι_res (IsLocalRing.residue W w))) := by
  let emb : LaurentSeries L →+* FormalLaurentCharZero L :=
    IsFractionRing.lift (A := L⟦X⟧) (K := LaurentSeries L) hembL_inj
  have hemb_ofPS : ∀ P : L⟦X⟧, emb (HahnSeries.ofPowerSeries ℤ L P) = embL P := fun P ↦
    IsFractionRing.lift_algebraMap hembL_inj P
  have hemb_C : ∀ c : L, emb (HahnSeries.C c) = embL (PowerSeries.C c) := fun c ↦ by
    rw [← HahnSeries.ofPowerSeries_C, hemb_ofPS]
  let E₀ : Subfield (FormalLaurentCharZero L) := (laurentIntField φ_W).map emb
  let eE₀ : laurentIntField φ_W ≃+* E₀ := RingEquiv.ofBijective
    (emb.restrict (laurentIntField φ_W).toSubring E₀.toSubring fun x hx ↦ ⟨x, hx, rfl⟩)
    ⟨fun a b h ↦ Subtype.ext (emb.injective (congrArg (fun z : E₀ ↦ z.1) h)),
     fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let V₀ : ValuationSubring E₀ := (laurentGaussDvr φ_W hφ_inj).comap eE₀.symm.toRingHom
  obtain ⟨V, hcomap, halg⟩ :=
    exists_valuationSubring_dominating_isAlgebraic_residueField E₀ V₀
  let fV : V₀ →+* V := valSubringRestrict E₀.subtype V₀ V fun _ hx ↦ mem_of_comap_eq hcomap hx
  have _ : IsLocalHom fV := isLocalHom_restrict_of_comap_eq E₀.subtype V₀ V hcomap
  let _ : Algebra (ResidueField V₀) (ResidueField V) := (ResidueField.map fV).toAlgebra
  have _ : Algebra.IsAlgebraic (ResidueField V₀) (ResidueField V) := halg hcomap
  let eV₀ : laurentGaussDvr φ_W hφ_inj ≃+* V₀ := RingEquiv.ofBijective
    (valSubringRestrict eE₀.toRingHom (laurentGaussDvr φ_W hφ_inj) V₀ fun x hx ↦ by
      change eE₀.symm (eE₀ x) ∈ laurentGaussDvr φ_W hφ_inj; rwa [RingEquiv.symm_apply_apply])
    ⟨fun a b h ↦ Subtype.ext (eE₀.injective (congrArg (fun z : V₀ ↦ z.1) h)),
     fun ⟨y, hy⟩ ↦ ⟨⟨eE₀.symm y, hy⟩, Subtype.ext (RingEquiv.apply_symm_apply eE₀ y)⟩⟩
  let ψ₀ : ResidueField V₀ →+* FormalLaurentMod ℓ :=
    ((algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)).comp
      (laurentMapHom (R := ResidueField W) ι_res)).comp
      ((laurentGaussDvrResidueEquiv φ_W hφ_inj).toRingHom.comp
        (ResidueField.mapEquiv eV₀.symm).toRingHom)
  let _ : Algebra (ResidueField V₀) (FormalLaurentMod ℓ) := ψ₀.toAlgebra
  let e_res_alg : ResidueField V →ₐ[ResidueField V₀] FormalLaurentMod ℓ := algClosedLift
  let e_res : ResidueField V →+* FormalLaurentMod ℓ := e_res_alg.toRingHom
  have he_res_comm : ∀ x : ResidueField V₀, e_res (ResidueField.map fV x) = ψ₀ x := fun x ↦
    e_res_alg.commutes x
  have hmem_int : ∀ f : laurentIntSubring φ_W, emb f.1 ∈ V := fun f ↦ by
    let z : laurentIntField φ_W := ⟨f.1, ⟨f, 1, one_ne_zero, (div_one _).symm⟩⟩
    have hz : z ∈ laurentGaussDvr φ_W hφ_inj :=
      ⟨f, 1, by rw [map_one]; exact one_ne_zero, (div_one _).symm⟩
    have hmemV₀ : eE₀ z ∈ V₀ := by
      change eE₀.symm (eE₀ z) ∈ laurentGaussDvr φ_W hφ_inj
      rwa [RingEquiv.symm_apply_apply]
    exact mem_of_comap_eq hcomap hmemV₀
  have heval_int : ∀ (f : laurentIntSubring φ_W) (hf : emb f.1 ∈ V),
      e_res (IsLocalRing.residue V ⟨emb f.1, hf⟩) =
        algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
          (laurentMapHom (R := ResidueField W) ι_res (laurentIntResidueHom φ_W hφ_inj f)) := by
    intro f hf
    let z : laurentIntField φ_W := ⟨f.1, ⟨f, 1, one_ne_zero, (div_one _).symm⟩⟩
    have hz : z ∈ laurentGaussDvr φ_W hφ_inj :=
      ⟨f, 1, by rw [map_one]; exact one_ne_zero, (div_one _).symm⟩
    let z₀ : V₀ := eV₀ ⟨z, hz⟩
    have hfz : fV z₀ = ⟨emb f.1, hf⟩ := Subtype.ext rfl
    calc e_res (IsLocalRing.residue V ⟨emb f.1, hf⟩)
        = e_res (IsLocalRing.residue V (fV z₀)) := by rw [hfz]
      _ = e_res (ResidueField.map fV (IsLocalRing.residue V₀ z₀)) := by
          rw [ResidueField.map_residue]
      _ = ψ₀ (IsLocalRing.residue V₀ z₀) := he_res_comm _
      _ = algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
            (laurentMapHom (R := ResidueField W) ι_res
              (laurentGaussDvrResidueEquiv φ_W hφ_inj (IsLocalRing.residue _ ⟨z, hz⟩))) := by
          dsimp only [ψ₀, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          congr 2
          change laurentGaussDvrResidueEquiv φ_W hφ_inj
            (ResidueField.mapEquiv eV₀.symm (IsLocalRing.residue V₀ (eV₀ ⟨z, hz⟩))) = _
          rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]
          congr 2
          exact eV₀.symm_apply_apply ⟨z, hz⟩
      _ = algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
            (laurentMapHom (R := ResidueField W) ι_res (laurentIntResidueHom φ_W hφ_inj f)) := by
          congr 2
          let num := hz.choose
          let den := hz.choose_spec.choose
          have hsp : laurentIntResidueHom φ_W hφ_inj den ≠ 0 ∧ f.1 = num.1 / den.1 :=
            hz.choose_spec.choose_spec
          have hden0 : den.1 ≠ 0 :=
            fun h ↦ hsp.1 (by rw [show den = 0 from Subtype.ext h, map_zero])
          have hmul : num = f * den :=
            Subtype.ext (((eq_div_iff hden0).mp hsp.2).symm)
          change laurentIntResidueHom φ_W hφ_inj num / laurentIntResidueHom φ_W hφ_inj den = _
          rw [hmul, map_mul, mul_div_cancel_right₀ _ hsp.1]
  refine ⟨V, e_res, isAlgClosed_residueField_of_isAlgClosed V, ?_, ?_, ?_, ?_⟩
  · intro P
    rw [← hemb_ofPS]
    exact hmem_int ⟨HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P),
      ofPowerSeries_map_mem_laurentIntSubring φ_W P⟩
  · intro P hP
    have hP' : emb (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P)) ∈ V :=
      (hemb_ofPS _).symm ▸ hP
    have hsub : (⟨embL (PowerSeries.map φ_W P), hP⟩ : V) =
        ⟨emb (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P)), hP'⟩ :=
      Subtype.ext (hemb_ofPS _).symm
    rw [hsub, heval_int ⟨HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W P),
      ofPowerSeries_map_mem_laurentIntSubring φ_W P⟩ hP',
      laurentIntResidueHom_ofPowerSeries,
      laurentMapHom_ofPowerSeries (R := ResidueField W) ι_res]
    congr 2
  · intro w
    rw [← hemb_C]
    exact hmem_int ⟨HahnSeries.C (φ_W w), C_mem_laurentIntSubring φ_W w⟩
  · intro w hw
    have hw' : emb (HahnSeries.C (φ_W w)) ∈ V := (hemb_C _).symm ▸ hw
    have hsub : (⟨embL (PowerSeries.C (φ_W w)), hw⟩ : V) = ⟨emb (HahnSeries.C (φ_W w)), hw'⟩ :=
      Subtype.ext (hemb_C _).symm
    rw [hsub, heval_int ⟨HahnSeries.C (φ_W w), C_mem_laurentIntSubring φ_W w⟩ hw',
      laurentIntResidueHom_C]
    have hC : laurentMapHom (R := ResidueField W) ι_res (HahnSeries.C (IsLocalRing.residue W w)) =
        algebraMap (AlgebraicClosure (ZMod ℓ)) (LaurentSeries (AlgebraicClosure (ZMod ℓ)))
          (ι_res (IsLocalRing.residue W w)) := by
      rw [laurentMapHom_C (R := ResidueField W) ι_res, HahnSeries.algebraMap_apply',
        PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self,
        RingHom.id_apply]
      rfl
    rw [hC, ← IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
      (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)]

/-- **Transcendental Gauss Valuation on `FormalLaurentCharZero L` for
`powerSeriesToFormalLaurentCharZero L`**. -/
theorem exists_formalLaurentCharZero_gaussValSubring
    {W L : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ)) :
    ∃ (V : ValuationSubring (FormalLaurentCharZero L))
      (e_res : ResidueField V →+* FormalLaurentMod ℓ),
      IsAlgClosed (ResidueField V) ∧
      (∀ P : W⟦X⟧, powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W P) ∈ V) ∧
      (∀ (P : W⟦X⟧) (hP : powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W P) ∈ V),
        e_res (IsLocalRing.residue V ⟨_, hP⟩) =
          algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
            (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
              (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) P))) ∧
      (∀ w : W, powerSeriesToFormalLaurentCharZero L (PowerSeries.C (φ_W w)) ∈ V) ∧
      (∀ (w : W) (hw : powerSeriesToFormalLaurentCharZero L (PowerSeries.C (φ_W w)) ∈ V),
        e_res (IsLocalRing.residue V ⟨_, hw⟩) =
          algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
            (ι_res (IsLocalRing.residue W w))) :=
  exists_formalLaurentCharZero_gaussValSubring_of_hom φ_W hφ_inj
    (powerSeriesToFormalLaurentCharZero L) (powerSeriesToFormalLaurentCharZero_injective L)
    ℓ ι_res

/-- **Transcendental Gauss Valuation on `FormalLaurentCharZero L` for
`powerSeriesToFormalLaurentStd L`** (agreeing with `algebraMap L (FormalLaurentCharZero L)`). -/
theorem exists_formalLaurentCharZero_gaussValSubring_std
    {W L : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field L]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ)) :
    ∃ (V : ValuationSubring (FormalLaurentCharZero L))
      (e_res : ResidueField V →+* FormalLaurentMod ℓ),
      IsAlgClosed (ResidueField V) ∧
      (∀ P : W⟦X⟧, powerSeriesToFormalLaurentStd L (PowerSeries.map φ_W P) ∈ V) ∧
      (∀ (P : W⟦X⟧) (hP : powerSeriesToFormalLaurentStd L (PowerSeries.map φ_W P) ∈ V),
        e_res (IsLocalRing.residue V ⟨_, hP⟩) =
          algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
            (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
              (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) P))) ∧
      (∀ w : W, algebraMap L (FormalLaurentCharZero L) (φ_W w) ∈ V) ∧
      (∀ (w : W) (hw : algebraMap L (FormalLaurentCharZero L) (φ_W w) ∈ V),
        e_res (IsLocalRing.residue V ⟨_, hw⟩) =
          algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
            (ι_res (IsLocalRing.residue W w))) := by
  obtain ⟨V, e_res, hAC, hPmem, hPred, hwmem, hwred⟩ :=
    exists_formalLaurentCharZero_gaussValSubring_of_hom φ_W hφ_inj
      (powerSeriesToFormalLaurentStd L) (powerSeriesToFormalLaurentStd_injective L) ℓ ι_res
  refine ⟨V, e_res, hAC, hPmem, hPred,
    fun w ↦ (powerSeriesToFormalLaurentStd_C L (φ_W w)) ▸ hwmem w, fun w hw ↦ ?_⟩
  have hw' : powerSeriesToFormalLaurentStd L (PowerSeries.C (φ_W w)) ∈ V :=
    (powerSeriesToFormalLaurentStd_C L (φ_W w)).symm ▸ hw
  have hsub : (⟨algebraMap L (FormalLaurentCharZero L) (φ_W w), hw⟩ : V) =
      ⟨powerSeriesToFormalLaurentStd L (PowerSeries.C (φ_W w)), hw'⟩ :=
    Subtype.ext (powerSeriesToFormalLaurentStd_C L (φ_W w)).symm
  rw [hsub, hwred w hw']

end FormalLaurentGaussValuation

/-! ### 2. Free Modules Over Valuation Rings -/

section FreeValuationModule

/-- In a valuation ring, every nonempty finite family has a member dividing all others. -/
theorem valuationRing_exists_dvd_all {V ι : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → V) :
    ∃ j ∈ s, ∀ i ∈ s, f j ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_singleton_self a, fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]⟩
    · obtain ⟨j, hj, hjdvd⟩ := ih hs'
      rcases ValuationRing.dvd_total (f a) (f j) with haj | hja
      · refine ⟨a, Finset.mem_insert_self a s, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact dvd_rfl
        · exact haj.trans (hjdvd i his)
      · refine ⟨j, Finset.mem_insert_of_mem hj, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hja
        · exact hjdvd i his

/-- Every finitely generated torsion-free module over a valuation ring admits a finite basis. -/
theorem exists_basis_of_finite_of_isTorsionFree_valuationRing
    {V M : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M] [Module.Finite V M] [Module.IsTorsionFree V M] :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) V M) := by
  classical
  let 𝔪 : Ideal V := IsLocalRing.maximalIdeal V
  let Mbar := M ⧸ (𝔪 • (⊤ : Submodule V M))
  have hsmul_zero : ∀ r ∈ 𝔪, ∀ x : Mbar, r • x = 0 := fun r hr x ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (r • m) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ : Module (ResidueField V) Mbar :=
    { smul := fun c x ↦ (IsLocalRing.residue_surjective c).choose • x
      one_smul := fun x ↦ by
        have h : (IsLocalRing.residue_surjective (1 : ResidueField V)).choose - 1 ∈ 𝔪 := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one,
            (IsLocalRing.residue_surjective (1 : ResidueField V)).choose_spec, sub_self]
        have h0 := hsmul_zero _ h x
        rw [sub_smul, one_smul, sub_eq_zero] at h0
        exact h0
      mul_smul := fun c d x ↦ by
        have h : (IsLocalRing.residue_surjective (c * d)).choose -
            (IsLocalRing.residue_surjective c).choose *
              (IsLocalRing.residue_surjective d).choose ∈ 𝔪 := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul,
            (IsLocalRing.residue_surjective (c * d)).choose_spec,
            (IsLocalRing.residue_surjective c).choose_spec,
            (IsLocalRing.residue_surjective d).choose_spec, sub_self]
        have h0 := hsmul_zero _ h x
        rw [sub_smul, mul_smul, sub_eq_zero] at h0
        exact h0
      smul_zero := fun c ↦ smul_zero (IsLocalRing.residue_surjective c).choose
      smul_add := fun c x y ↦ smul_add (IsLocalRing.residue_surjective c).choose x y
      add_smul := fun c d x ↦ by
        have h : (IsLocalRing.residue_surjective (c + d)).choose -
            ((IsLocalRing.residue_surjective c).choose +
              (IsLocalRing.residue_surjective d).choose) ∈ 𝔪 := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_add,
            (IsLocalRing.residue_surjective (c + d)).choose_spec,
            (IsLocalRing.residue_surjective c).choose_spec,
            (IsLocalRing.residue_surjective d).choose_spec, sub_self]
        have h0 := hsmul_zero _ h x
        rw [sub_smul, add_smul, sub_eq_zero] at h0
        exact h0
      zero_smul := fun x ↦ by
        have h : (IsLocalRing.residue_surjective (0 : ResidueField V)).choose ∈ 𝔪 := by
          rw [← IsLocalRing.residue_eq_zero_iff,
            (IsLocalRing.residue_surjective (0 : ResidueField V)).choose_spec]
        exact hsmul_zero _ h x }
  have hsmul_res : ∀ (r : V) (x : Mbar), IsLocalRing.residue V r • x = r • x := fun r x ↦ by
    change (IsLocalRing.residue_surjective (IsLocalRing.residue V r)).choose • x = r • x
    have h : (IsLocalRing.residue_surjective (IsLocalRing.residue V r)).choose - r ∈ 𝔪 := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub,
        (IsLocalRing.residue_surjective (IsLocalRing.residue V r)).choose_spec, sub_self]
    have h0 := hsmul_zero _ h x
    rwa [sub_smul, sub_eq_zero] at h0
  have _ : IsScalarTower V (ResidueField V) Mbar :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ hsmul_res r x
  have _ : Module.Finite V Mbar :=
    Module.Finite.of_surjective (𝔪 • (⊤ : Submodule V M)).mkQ (Submodule.Quotient.mk_surjective _)
  have _ : Module.Finite (ResidueField V) Mbar :=
    Module.Finite.of_restrictScalars_finite V (ResidueField V) Mbar
  let bbar := Module.finBasis (ResidueField V) Mbar
  let n := Module.finrank (ResidueField V) Mbar
  let b : Fin n → M := fun i ↦ (Submodule.Quotient.mk_surjective _ (bbar i)).choose
  have hb_mk : ∀ i, Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule V M)) (b i) = bbar i :=
    fun i ↦ (Submodule.Quotient.mk_surjective _ (bbar i)).choose_spec
  have hspan : Submodule.span V (Set.range b) = ⊤ := by
    refine top_le_iff.mp ?_
    have hjac : 𝔪 ≤ Ring.jacobson V := by
      intro x hx
      rw [Ring.mem_jacobson_iff]
      intro y
      by_contra hnu
      have h1 : (1 : V) ∈ 𝔪 := by
        have hxy : x * y ∈ 𝔪 := 𝔪.mul_mem_right y hx
        have h1xy : x * y + 1 ∈ 𝔪 := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        simpa using 𝔪.sub_mem h1xy hxy
      exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hjac fun m _ ↦ ?_
    have hcomb := bbar.sum_repr (Submodule.Quotient.mk m)
    let lift_c : Fin n → V := fun i ↦
      (IsLocalRing.residue_surjective (bbar.repr (Submodule.Quotient.mk m) i)).choose
    have hlift_spec : ∀ i, IsLocalRing.residue V (lift_c i) =
        bbar.repr (Submodule.Quotient.mk m) i :=
      fun i ↦ (IsLocalRing.residue_surjective _).choose_spec
    let m₀ : M := ∑ i : Fin n, lift_c i • b i
    have hm₀_mem : m₀ ∈ Submodule.span V (Set.range b) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hdiff : m - m₀ ∈ 𝔪 • (⊤ : Submodule V M) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      have hmk_sum : Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule V M)) m₀ =
          ∑ i : Fin n, lift_c i • Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule V M)) (b i) := by
        change (𝔪 • (⊤ : Submodule V M)).mkQ m₀ = _
        dsimp only [m₀]; rw [map_sum]; rfl
      rw [hmk_sum]
      conv_lhs => rw [← hcomb]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hlift_spec i, ← hb_mk i, hsmul_res]
    rw [show m = m₀ + (m - m₀) by abel]
    exact Submodule.add_mem_sup hm₀_mem hdiff
  have hind : LinearIndependent V b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hsupp : (Finset.univ.filter fun i : Fin n ↦ g i ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; intro i
      by_contra hgi
      exact Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
    obtain ⟨j, hj_mem, hj_dvd⟩ := valuationRing_exists_dvd_all _ hsupp g
    have hgj0 : g j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hall_dvd : ∀ i : Fin n, g j ∣ g i := fun i ↦ by
      by_cases hi : g i = 0
      · rw [hi]; exact dvd_zero _
      · exact hj_dvd i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    let d : Fin n → V := fun i ↦ (hall_dvd i).choose
    have hd_spec : ∀ i, g i = g j * d i := fun i ↦ (hall_dvd i).choose_spec
    have hdj : d j = 1 := mul_left_cancel₀ hgj0 (by rw [← hd_spec j, mul_one])
    have hsum0 : g j • ∑ i : Fin n, d i • b i = 0 := by
      rw [Finset.smul_sum]
      convert hg using 2 with i
      rw [smul_smul, ← hd_spec i]
    have hcomb0 : ∑ i : Fin n, d i • b i = 0 :=
      (smul_eq_zero.mp hsum0).resolve_left hgj0
    have hbar0 : ∑ i : Fin n, IsLocalRing.residue V (d i) • bbar i = 0 := by
      have hq := congrArg (𝔪 • (⊤ : Submodule V M)).mkQ hcomb0
      rw [map_zero, map_sum] at hq
      rw [← hq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hb_mk i, hsmul_res]; rfl
    have hbarj := Fintype.linearIndependent_iff.mp bbar.linearIndependent _ hbar0 j
    rw [hdj, map_one] at hbarj
    exact one_ne_zero hbarj
  exact ⟨n, ⟨Module.Basis.mk hind hspan.ge⟩⟩

/-- Every finitely generated torsion-free module over a valuation ring is free. -/
theorem module_free_of_finite_of_isTorsionFree_valuationRing
    {V M : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M] [Module.Finite V M] [Module.IsTorsionFree V M] :
    Module.Free V M := by
  obtain ⟨_, ⟨B⟩⟩ := exists_basis_of_finite_of_isTorsionFree_valuationRing (V := V) (M := M)
  exact Module.Free.of_basis B

end FreeValuationModule

/-! ### 3. Polynomial and Rational-Function Gauss Valuations -/

section PolyRatFuncGaussValuation

/-- **Polynomial Gauss Valuation**: for a valuation subring `V : ValuationSubring K`, sends
`P ∈ K[X]` to `max_i V.valuation (P.coeff i)`. -/
noncomputable def polyGaussValuation {K : Type*} [Field K] (V : ValuationSubring K) :
    Valuation K[X] V.ValueGroup where
  toFun P := P.support.sup fun i ↦ V.valuation (P.coeff i)
  map_zero' := by rw [Polynomial.support_zero, Finset.sup_empty]; rfl
  map_one' := by
    rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton,
      Polynomial.coeff_C_zero, map_one]
  map_add_le_max' P Q := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Polynomial.coeff_add]
    refine (V.valuation.map_add _ _).trans (max_le_max ?_ ?_)
    · by_cases hi : i ∈ P.support
      · exact Finset.le_sup (f := fun k ↦ V.valuation (P.coeff k)) hi
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
    · by_cases hi : i ∈ Q.support
      · exact Finset.le_sup (f := fun k ↦ V.valuation (Q.coeff k)) hi
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
  map_mul' P Q := by
    classical
    rcases eq_or_ne P 0 with rfl | hP0
    · rw [zero_mul, Polynomial.support_zero, Finset.sup_empty]
      change (0 : V.ValueGroup) = 0 * _
      rw [zero_mul]
    rcases eq_or_ne Q 0 with rfl | hQ0
    · rw [mul_zero, Polynomial.support_zero, Finset.sup_empty]
      change (0 : V.ValueGroup) = _ * 0
      rw [mul_zero]
    let vP := P.support.sup fun i ↦ V.valuation (P.coeff i)
    let vQ := Q.support.sup fun i ↦ V.valuation (Q.coeff i)
    have hle_P : ∀ i, V.valuation (P.coeff i) ≤ vP := fun i ↦ by
      by_cases hi : i ∈ P.support
      · exact Finset.le_sup (f := fun k ↦ V.valuation (P.coeff k)) hi
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
    have hle_Q : ∀ j, V.valuation (Q.coeff j) ≤ vQ := fun j ↦ by
      by_cases hj : j ∈ Q.support
      · exact Finset.le_sup (f := fun k ↦ V.valuation (Q.coeff k)) hj
      · rw [Polynomial.notMem_support_iff.mp hj, map_zero]; exact zero_le
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun k _ ↦ ?_
      rw [Polynomial.coeff_mul]
      refine Valuation.map_sum_le V.valuation fun ij _ ↦ ?_
      rw [map_mul]
      exact mul_le_mul' (hle_P ij.1) (hle_Q ij.2)
    · obtain ⟨i₁, hi₁, hmaxP⟩ := Finset.exists_max_image P.support
        (fun i ↦ V.valuation (P.coeff i)) (Polynomial.support_nonempty.mpr hP0)
      have hvP_eq : vP = V.valuation (P.coeff i₁) :=
        le_antisymm (Finset.sup_le hmaxP) (Finset.le_sup (f := fun i ↦ V.valuation (P.coeff i)) hi₁)
      obtain ⟨j₁, hj₁, hmaxQ⟩ := Finset.exists_max_image Q.support
        (fun j ↦ V.valuation (Q.coeff j)) (Polynomial.support_nonempty.mpr hQ0)
      have hvQ_eq : vQ = V.valuation (Q.coeff j₁) :=
        le_antisymm (Finset.sup_le hmaxQ) (Finset.le_sup (f := fun j ↦ V.valuation (Q.coeff j)) hj₁)
      have hvP_pos : 0 < vP := by
        rw [hvP_eq]
        exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (Polynomial.mem_support_iff.mp hi₁))
      have hvQ_pos : 0 < vQ := by
        rw [hvQ_eq]
        exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (Polynomial.mem_support_iff.mp hj₁))
      let SP := P.support.filter fun i ↦ V.valuation (P.coeff i) = vP
      have hSP : SP.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, hvP_eq.symm⟩⟩
      let i₀ := SP.min' hSP
      have hi₀_val : V.valuation (P.coeff i₀) = vP :=
        (Finset.mem_filter.mp (Finset.min'_mem SP hSP)).2
      let SQ := Q.support.filter fun j ↦ V.valuation (Q.coeff j) = vQ
      have hSQ : SQ.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hvQ_eq.symm⟩⟩
      let j₀ := SQ.min' hSQ
      have hj₀_val : V.valuation (Q.coeff j₀) = vQ :=
        (Finset.mem_filter.mp (Finset.min'_mem SQ hSQ)).2
      have hcoeff_eq : V.valuation ((P * Q).coeff (i₀ + j₀)) = vP * vQ := by
        rw [Polynomial.coeff_mul]
        have hmem : (i₀, j₀) ∈ Finset.HasAntidiagonal.antidiagonal (i₀ + j₀) := by simp
        rw [V.valuation.map_sum_eq_of_lt hmem fun ij hij ↦ ?_]
        · rw [map_mul, hi₀_val, hj₀_val]
        · simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal,
            Finset.mem_singleton] at hij
          rw [map_mul, map_mul, hi₀_val, hj₀_val]
          have hlt_or : ij.1 < i₀ ∨ ij.2 < j₀ := by
            rcases lt_or_ge ij.1 i₀ with h | h
            · exact Or.inl h
            · rcases eq_or_lt_of_le h with hEq | hgt
              · exfalso; exact hij.2 (Prod.ext hEq.symm (by omega))
              · exact Or.inr (by omega)
          rcases hlt_or with h1 | h2
          · have hltP : V.valuation (P.coeff ij.1) < vP := by
              refine lt_of_le_of_ne (hle_P ij.1) fun hEq ↦ ?_
              have hne : P.coeff ij.1 ≠ 0 := by
                intro h0; rw [h0, map_zero] at hEq; exact hvP_pos.ne hEq
              have hmemSP : ij.1 ∈ SP :=
                Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, hEq⟩
              exact not_lt_of_ge (Finset.min'_le SP _ hmemSP) h1
            have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hle_Q ij.2) hltP zero_le hvQ_pos
            rwa [mul_comm (V.valuation (Q.coeff ij.2)), mul_comm vQ] at h
          · have hltQ : V.valuation (Q.coeff ij.2) < vQ := by
              refine lt_of_le_of_ne (hle_Q ij.2) fun hEq ↦ ?_
              have hne : Q.coeff ij.2 ≠ 0 := by
                intro h0; rw [h0, map_zero] at hEq; exact hvQ_pos.ne hEq
              have hmemSQ : ij.2 ∈ SQ :=
                Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, hEq⟩
              exact not_lt_of_ge (Finset.min'_le SQ _ hmemSQ) h2
            exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hle_P ij.1) hltQ zero_le hvP_pos
      have hnz : (P * Q).coeff (i₀ + j₀) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hcoeff_eq
        exact (mul_pos hvP_pos hvQ_pos).ne hcoeff_eq
      rw [← hcoeff_eq]
      exact Finset.le_sup (f := fun k ↦ V.valuation ((P * Q).coeff k))
        (Polynomial.mem_support_iff.mpr hnz)

theorem polyGaussValuation_eq_zero_iff {K : Type*} [Field K] (V : ValuationSubring K) (P : K[X]) :
    polyGaussValuation V P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  by_contra hP0
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP0
  have hle : V.valuation (P.coeff i) ≤ 0 :=
    h ▸ Finset.le_sup (f := fun k ↦ V.valuation (P.coeff k)) hi
  exact Polynomial.mem_support_iff.mp hi
    ((Valuation.zero_iff _).mp (le_antisymm hle zero_le))

theorem polyGaussValuation_le_one_iff {K : Type*} [Field K] (V : ValuationSubring K) (P : K[X]) :
    polyGaussValuation V P ≤ 1 ↔ ∀ i, P.coeff i ∈ V := by
  refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sup_le fun i _ ↦ (V.valuation_le_one_iff _).mpr (h i)⟩
  rw [← V.valuation_le_one_iff]
  by_cases hi : i ∈ P.support
  · exact (Finset.le_sup (f := fun k ↦ V.valuation (P.coeff k)) hi).trans h
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le

theorem le_polyGaussValuation_coeff {K : Type*} [Field K] (V : ValuationSubring K) (P : K[X])
    (i : ℕ) :
    V.valuation (P.coeff i) ≤ polyGaussValuation V P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun k ↦ V.valuation (P.coeff k)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le

theorem polyGaussValuation_C {K : Type*} [Field K] (V : ValuationSubring K) (c : K) :
    polyGaussValuation V (Polynomial.C c) = V.valuation c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · change (Polynomial.C c).support.sup (fun i ↦ V.valuation ((Polynomial.C c).coeff i)) = _
    rw [Polynomial.support_C hc0, Finset.sup_singleton, Polynomial.coeff_C_zero]

/-- **Rational-Function Gauss Valuation** on `RatFunc K` extending `V : ValuationSubring K`. -/
noncomputable def ratFuncGaussValuation {K : Type*} [Field K] (V : ValuationSubring K) :
    Valuation (RatFunc K) V.ValueGroup :=
  (polyGaussValuation V).extendToLocalization
    (fun p hp ↦ Set.mem_compl_singleton_iff.mpr
      ((polyGaussValuation_eq_zero_iff V p).not.mpr (nonZeroDivisors.ne_zero hp)))
    (RatFunc K)

/-- **Rational-Function Gauss Valuation Subring** `W_{K(X)} : ValuationSubring (RatFunc K)`. -/
noncomputable def ratFuncGaussValSubring {K : Type*} [Field K] (V : ValuationSubring K) :
    ValuationSubring (RatFunc K) :=
  (ratFuncGaussValuation V).valuationSubring

theorem mem_ratFuncGaussValSubring_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (z : RatFunc K) :
    z ∈ ratFuncGaussValSubring V ↔ ratFuncGaussValuation V z ≤ 1 :=
  Iff.rfl

theorem ratFuncGaussValuation_algebraMap_poly {K : Type*} [Field K] (V : ValuationSubring K)
    (P : K[X]) :
    ratFuncGaussValuation V (algebraMap K[X] (RatFunc K) P) = polyGaussValuation V P :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ P

theorem ratFuncGaussValuation_algebraMap_const {K : Type*} [Field K] (V : ValuationSubring K)
    (c : K) :
    ratFuncGaussValuation V (algebraMap K (RatFunc K) c) = V.valuation c := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  change ratFuncGaussValuation V (algebraMap K[X] (RatFunc K) (Polynomial.C c)) = V.valuation c
  rw [ratFuncGaussValuation_algebraMap_poly, polyGaussValuation_C]

theorem ratFuncGaussValSubring_comap {K : Type*} [Field K] (V : ValuationSubring K) :
    (ratFuncGaussValSubring V).comap (algebraMap K (RatFunc K)) = V := by
  ext c
  change ratFuncGaussValuation V (algebraMap K (RatFunc K) c) ≤ 1 ↔ c ∈ V
  rw [ratFuncGaussValuation_algebraMap_const, V.valuation_le_one_iff]

/-- Every element of `ratFuncGaussValSubring V` can be represented as `p / q` with `p, q ∈ V[X]`
and `q.map (residue V) ≠ 0`. -/
theorem exists_poly_rep_ratFuncGaussValSubring {K : Type*} [Field K] (V : ValuationSubring K)
    (z : ratFuncGaussValSubring V) :
    ∃ p q : V[X], q.map (IsLocalRing.residue V) ≠ 0 ∧
      (z : RatFunc K) =
        algebraMap K[X] (RatFunc K) (p.map V.subtype) /
          algebraMap K[X] (RatFunc K) (q.map V.subtype) := by
  obtain ⟨⟨P, Q, hQ⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K[X]) (z : RatFunc K)
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hz_eq : (z : RatFunc K) =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
    hz.symm.trans (IsFractionRing.mk'_eq_div (K := RatFunc K) ⟨Q, hQ⟩)
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image Q.support
    (fun i ↦ V.valuation (Q.coeff i)) (Polynomial.support_nonempty.mpr hQ0)
  let c : K := Q.coeff j
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
  have hvQ : polyGaussValuation V Q = V.valuation c :=
    le_antisymm (Finset.sup_le hj_max) (Finset.le_sup (f := fun i ↦ V.valuation (Q.coeff i)) hj_mem)
  have hvP_le : polyGaussValuation V P ≤ V.valuation c := by
    have hz1 : ratFuncGaussValuation V (z : RatFunc K) ≤ 1 := z.2
    rw [hz_eq, map_div₀, ratFuncGaussValuation_algebraMap_poly,
      ratFuncGaussValuation_algebraMap_poly, hvQ, div_le_one₀
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0))] at hz1
    exact hz1
  have hP_mem : ∀ i, P.coeff i / c ∈ V := fun i ↦ by
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0))]
    by_cases hi : i ∈ P.support
    · exact (Finset.le_sup (f := fun k ↦ V.valuation (P.coeff k)) hi).trans hvP_le
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
  have hQ_mem : ∀ i, Q.coeff i / c ∈ V := fun i ↦ by
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0))]
    by_cases hi : i ∈ Q.support
    · exact hj_max i hi
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
  let p : V[X] := ∑ i ∈ P.support, Polynomial.monomial i ⟨P.coeff i / c, hP_mem i⟩
  let q : V[X] := ∑ i ∈ Q.support, Polynomial.monomial i ⟨Q.coeff i / c, hQ_mem i⟩
  have hp_coeff : ∀ i, p.coeff i = ⟨P.coeff i / c, hP_mem i⟩ := fun i ↦ by
    change (Polynomial.lcoeff V i) p = _
    rw [map_sum]
    change ∑ b ∈ P.support, (Polynomial.monomial b (⟨P.coeff b / c, hP_mem b⟩ : V)).coeff i = _
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun h ↦ absurd hi h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)]]
      apply Subtype.ext; simp [Polynomial.notMem_support_iff.mp hi]
  have hq_coeff : ∀ i, q.coeff i = ⟨Q.coeff i / c, hQ_mem i⟩ := fun i ↦ by
    change (Polynomial.lcoeff V i) q = _
    rw [map_sum]
    change ∑ b ∈ Q.support, (Polynomial.monomial b (⟨Q.coeff b / c, hQ_mem b⟩ : V)).coeff i = _
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ Q.support
    · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun h ↦ absurd hi h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)]]
      apply Subtype.ext; simp [Polynomial.notMem_support_iff.mp hi]
  have hp_map : p.map V.subtype = Polynomial.C c⁻¹ * P := by
    ext i
    rw [Polynomial.coeff_map, hp_coeff, Polynomial.coeff_C_mul]
    change P.coeff i / c = c⁻¹ * P.coeff i; rw [div_eq_inv_mul]
  have hq_map : q.map V.subtype = Polynomial.C c⁻¹ * Q := by
    ext i
    rw [Polynomial.coeff_map, hq_coeff, Polynomial.coeff_C_mul]
    change Q.coeff i / c = c⁻¹ * Q.coeff i; rw [div_eq_inv_mul]
  have hq_bar : q.map (IsLocalRing.residue V) ≠ 0 := by
    intro h0
    have hcj := congrArg (fun r : (ResidueField V)[X] ↦ r.coeff j) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map, hq_coeff] at hcj
    have h1 : (⟨Q.coeff j / c, hQ_mem j⟩ : V) = 1 := Subtype.ext (div_self hc0)
    rw [h1, map_one] at hcj
    exact one_ne_zero hcj
  refine ⟨p, q, hq_bar, ?_⟩
  rw [hp_map, hq_map, map_mul, map_mul, hz_eq]
  have hc_inv : algebraMap K[X] (RatFunc K) (Polynomial.C c⁻¹) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
      (Polynomial.C_ne_zero.mpr (inv_ne_zero hc0))
  exact (mul_div_mul_left _ _ hc_inv).symm

/-- **Residue Field of the Rational-Function Gauss Valuation**:
`ResidueField (ratFuncGaussValSubring V) ≃+* RatFunc (ResidueField V)`. -/
noncomputable def ratFuncGaussValSubringResidueEquiv {K : Type*} [Field K]
    (V : ValuationSubring K) :
    ResidueField (ratFuncGaussValSubring V) ≃+* RatFunc (ResidueField V) := by
  let W := ratFuncGaussValSubring V
  let embK : V[X] →+* K[X] := Polynomial.mapRingHom V.subtype
  let redP : V[X] →+* (ResidueField V)[X] := Polynomial.mapRingHom (IsLocalRing.residue V)
  let toRat : (ResidueField V)[X] →+* RatFunc (ResidueField V) :=
    algebraMap (ResidueField V)[X] (RatFunc (ResidueField V))
  have hwd : ∀ (p₁ q₁ p₂ q₂ : V[X]), redP q₁ ≠ 0 → redP q₂ ≠ 0 →
      algebraMap K[X] (RatFunc K) (embK p₁) / algebraMap K[X] (RatFunc K) (embK q₁) =
        algebraMap K[X] (RatFunc K) (embK p₂) / algebraMap K[X] (RatFunc K) (embK q₂) →
      toRat (redP p₁) / toRat (redP q₁) = toRat (redP p₂) / toRat (redP q₂) :=
    fun p₁ q₁ p₂ q₂ hq₁ hq₂ heq ↦ by
      have hq₁K : embK q₁ ≠ 0 := fun h ↦ hq₁ (by
        have h0 : q₁ = 0 := Polynomial.map_injective V.subtype V.subtype_injective
          (h.trans (Polynomial.map_zero _).symm)
        rw [h0, map_zero])
      have hq₂K : embK q₂ ≠ 0 := fun h ↦ hq₂ (by
        have h0 : q₂ = 0 := Polynomial.map_injective V.subtype V.subtype_injective
          (h.trans (Polynomial.map_zero _).symm)
        rw [h0, map_zero])
      have hq₁' : algebraMap K[X] (RatFunc K) (embK q₁) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hq₁K
      have hq₂' : algebraMap K[X] (RatFunc K) (embK q₂) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hq₂K
      have hmulK : embK (p₁ * q₂) = embK (p₂ * q₁) := by
        apply IsFractionRing.injective K[X] (RatFunc K)
        rw [map_mul, map_mul, map_mul, map_mul]
        exact (div_eq_div_iff hq₁' hq₂').mp heq
      have hmulV : p₁ * q₂ = p₂ * q₁ :=
        Polynomial.map_injective V.subtype V.subtype_injective hmulK
      have hmulR := congrArg (toRat.comp redP) hmulV
      simp only [RingHom.comp_apply, map_mul] at hmulR
      have hq₁r : toRat (redP q₁) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq₁
      have hq₂r : toRat (redP q₂) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq₂
      exact (div_eq_div_iff hq₁r hq₂r).mpr hmulR
  let evalRes : W →+* RatFunc (ResidueField V) :=
    { toFun := fun z ↦
        let h := exists_poly_rep_ratFuncGaussValSubring V z
        toRat (redP h.choose) / toRat (redP h.choose_spec.choose)
      map_zero' := by
        have h := (exists_poly_rep_ratFuncGaussValSubring V 0).choose_spec.choose_spec
        have h1 := hwd _ _ 0 1 h.1 (by simp [redP]) (h.2.symm.trans (by simp [embK]))
        simpa [redP] using h1
      map_one' := by
        have h := (exists_poly_rep_ratFuncGaussValSubring V 1).choose_spec.choose_spec
        have h1 := hwd _ _ 1 1 h.1 (by simp [redP]) (h.2.symm.trans (by simp [embK]))
        simpa [redP] using h1
      map_add' := fun a b ↦ by
        let p₁ := (exists_poly_rep_ratFuncGaussValSubring V a).choose
        let q₁ := (exists_poly_rep_ratFuncGaussValSubring V a).choose_spec.choose
        let p₂ := (exists_poly_rep_ratFuncGaussValSubring V b).choose
        let q₂ := (exists_poly_rep_ratFuncGaussValSubring V b).choose_spec.choose
        have ha : redP q₁ ≠ 0 ∧ (a : RatFunc K) =
            algebraMap K[X] (RatFunc K) (embK p₁) / algebraMap K[X] (RatFunc K) (embK q₁) :=
          (exists_poly_rep_ratFuncGaussValSubring V a).choose_spec.choose_spec
        have hb : redP q₂ ≠ 0 ∧ (b : RatFunc K) =
            algebraMap K[X] (RatFunc K) (embK p₂) / algebraMap K[X] (RatFunc K) (embK q₂) :=
          (exists_poly_rep_ratFuncGaussValSubring V b).choose_spec.choose_spec
        have hab := (exists_poly_rep_ratFuncGaussValSubring V (a + b)).choose_spec.choose_spec
        have hq₁K : algebraMap K[X] (RatFunc K) (embK q₁) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr fun h ↦ ha.1 (by
            have h0 : q₁ = 0 := Polynomial.map_injective V.subtype V.subtype_injective
              (h.trans (Polynomial.map_zero _).symm)
            rw [h0, map_zero])
        have hq₂K : algebraMap K[X] (RatFunc K) (embK q₂) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr fun h ↦ hb.1 (by
            have h0 : q₂ = 0 := Polynomial.map_injective V.subtype V.subtype_injective
              (h.trans (Polynomial.map_zero _).symm)
            rw [h0, map_zero])
        have hsum : ((a + b : W) : RatFunc K) =
            algebraMap K[X] (RatFunc K) (embK (p₁ * q₂ + p₂ * q₁)) /
              algebraMap K[X] (RatFunc K) (embK (q₁ * q₂)) := by
          change (a : RatFunc K) + (b : RatFunc K) = _
          rw [ha.2, hb.2, div_add_div _ _ hq₁K hq₂K,
            mul_comm (algebraMap K[X] (RatFunc K) (embK q₁)), ← map_mul, ← map_mul, ← map_mul,
            ← map_mul, ← map_add, ← map_add, ← map_mul, ← map_mul]
        have h1 := hwd _ _ (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) hab.1
          (by rw [map_mul]; exact mul_ne_zero ha.1 hb.1) (hab.2.symm.trans hsum)
        have hq₁r : toRat (redP q₁) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha.1
        have hq₂r : toRat (redP q₂) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb.1
        change _ = toRat (redP p₁) / toRat (redP q₁) + toRat (redP p₂) / toRat (redP q₂)
        rw [h1, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ hq₁r hq₂r, mul_comm (toRat (redP q₁)) (toRat (redP p₂))]
      map_mul' := fun a b ↦ by
        let p₁ := (exists_poly_rep_ratFuncGaussValSubring V a).choose
        let q₁ := (exists_poly_rep_ratFuncGaussValSubring V a).choose_spec.choose
        let p₂ := (exists_poly_rep_ratFuncGaussValSubring V b).choose
        let q₂ := (exists_poly_rep_ratFuncGaussValSubring V b).choose_spec.choose
        have ha : redP q₁ ≠ 0 ∧ (a : RatFunc K) =
            algebraMap K[X] (RatFunc K) (embK p₁) / algebraMap K[X] (RatFunc K) (embK q₁) :=
          (exists_poly_rep_ratFuncGaussValSubring V a).choose_spec.choose_spec
        have hb : redP q₂ ≠ 0 ∧ (b : RatFunc K) =
            algebraMap K[X] (RatFunc K) (embK p₂) / algebraMap K[X] (RatFunc K) (embK q₂) :=
          (exists_poly_rep_ratFuncGaussValSubring V b).choose_spec.choose_spec
        have hab := (exists_poly_rep_ratFuncGaussValSubring V (a * b)).choose_spec.choose_spec
        have hprod : ((a * b : W) : RatFunc K) =
            algebraMap K[X] (RatFunc K) (embK (p₁ * p₂)) /
              algebraMap K[X] (RatFunc K) (embK (q₁ * q₂)) := by
          change (a : RatFunc K) * (b : RatFunc K) = _
          rw [ha.2, hb.2, div_mul_div_comm, map_mul, map_mul, map_mul, map_mul]
        have h1 := hwd _ _ (p₁ * p₂) (q₁ * q₂) hab.1
          (by rw [map_mul]; exact mul_ne_zero ha.1 hb.1) (hab.2.symm.trans hprod)
        change _ = (toRat (redP p₁) / toRat (redP q₁)) * (toRat (redP p₂) / toRat (redP q₂))
        rw [h1, map_mul, map_mul, map_mul, map_mul, div_mul_div_comm] }
  have hv_eq_one : ∀ r : V[X], redP r ≠ 0 → polyGaussValuation V (embK r) = 1 := fun r hr ↦ by
    refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun i ↦ by
      change (r.map V.subtype).coeff i ∈ V; rw [Polynomial.coeff_map]; exact (r.coeff i).2) ?_
    have hex : ∃ i, IsLocalRing.residue V (r.coeff i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hr (by
        ext i
        change (r.map (IsLocalRing.residue V)).coeff i = 0
        rw [Polynomial.coeff_map]; exact hall i)
    obtain ⟨i, hi⟩ := hex
    have hunit : IsUnit (r.coeff i) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi
    have hv1 : V.valuation ((embK r).coeff i) = 1 := by
      have hce : (embK r).coeff i = ((r.coeff i : V) : K) := by
        change (r.map V.subtype).coeff i = _; rw [Polynomial.coeff_map]; rfl
      rw [hce]
      exact (V.valuation_eq_one_iff (r.coeff i)).mp hunit
    have hnz : (embK r).coeff i ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    rw [← hv1]
    exact Finset.le_sup (f := fun k ↦ V.valuation ((embK r).coeff k))
      (Polynomial.mem_support_iff.mpr hnz)
  have hker : RingHom.ker evalRes = IsLocalRing.maximalIdeal W := by
    ext z
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    refine ⟨fun hz hu ↦ ?_, fun hnu ↦ ?_⟩
    · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
      have h1 := congrArg evalRes hw
      rw [map_mul, map_one, hz, zero_mul] at h1
      exact zero_ne_one h1
    · by_contra hne
      apply hnu
      let h := exists_poly_rep_ratFuncGaussValSubring V z
      have hsp := h.choose_spec.choose_spec
      have hpbar : redP h.choose ≠ 0 := fun h0 ↦ hne (by
        change toRat (redP h.choose) / toRat (redP h.choose_spec.choose) = 0
        rw [h0, map_zero, zero_div])
      have hz_val : ratFuncGaussValuation V (z : RatFunc K) = 1 := by
        rw [hsp.2, map_div₀, ratFuncGaussValuation_algebraMap_poly,
          ratFuncGaussValuation_algebraMap_poly]
        change polyGaussValuation V (embK h.choose) /
            polyGaussValuation V (embK h.choose_spec.choose) = 1
        rw [hv_eq_one _ hpbar, hv_eq_one _ hsp.1, div_one]
      have hz0 : (z : RatFunc K) ≠ 0 := by
        intro h0; rw [h0, map_zero] at hz_val; exact zero_ne_one hz_val
      have hinv_mem : (z : RatFunc K)⁻¹ ∈ W := by
        change ratFuncGaussValuation V (z : RatFunc K)⁻¹ ≤ 1
        rw [map_inv₀, hz_val, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨(z : RatFunc K)⁻¹, hinv_mem⟩,
        Subtype.ext (mul_inv_cancel₀ hz0)⟩
  have hsurj : Function.Surjective evalRes := fun s ↦ by
    obtain ⟨⟨Pbar, Qbar, hQbar⟩, hs⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (ResidueField V)[X]) s
    have hQbar0 : Qbar ≠ 0 := nonZeroDivisors.ne_zero hQbar
    have hlift_poly : ∀ r : (ResidueField V)[X], ∃ p : V[X], redP p = r := fun r ↦ by
      refine ⟨∑ i ∈ r.support, Polynomial.monomial i
        (IsLocalRing.residue_surjective (r.coeff i)).choose, ?_⟩
      ext i
      change (Polynomial.map (IsLocalRing.residue V) _).coeff i = r.coeff i
      rw [Polynomial.coeff_map]
      change IsLocalRing.residue V
        ((Polynomial.lcoeff V i) (∑ b ∈ r.support,
          Polynomial.monomial b (IsLocalRing.residue_surjective (r.coeff b)).choose)) = r.coeff i
      rw [map_sum]
      change IsLocalRing.residue V (∑ b ∈ r.support,
        (Polynomial.monomial b (IsLocalRing.residue_surjective (r.coeff b)).choose).coeff i) = _
      simp only [Polynomial.coeff_monomial]
      by_cases hi : i ∈ r.support
      · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun h ↦ absurd hi h),
          Finsupp.single_eq_same]
        exact (IsLocalRing.residue_surjective (r.coeff i)).choose_spec
      · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)],
          map_zero, Polynomial.notMem_support_iff.mp hi]
    obtain ⟨p, hp⟩ := hlift_poly Pbar
    obtain ⟨q, hq⟩ := hlift_poly Qbar
    have hvq : polyGaussValuation V (embK q) = 1 := hv_eq_one q (hq.symm ▸ hQbar0)
    have hvp : polyGaussValuation V (embK p) ≤ 1 :=
      (polyGaussValuation_le_one_iff V _).mpr fun i ↦ by
        change (p.map V.subtype).coeff i ∈ V; rw [Polynomial.coeff_map]; exact (p.coeff i).2
    let z : RatFunc K :=
      algebraMap K[X] (RatFunc K) (embK p) / algebraMap K[X] (RatFunc K) (embK q)
    have hz : z ∈ W := by
      change ratFuncGaussValuation V z ≤ 1
      rw [map_div₀, ratFuncGaussValuation_algebraMap_poly, ratFuncGaussValuation_algebraMap_poly,
        hvq, div_one]
      exact hvp
    refine ⟨⟨z, hz⟩, ?_⟩
    have hsp := (exists_poly_rep_ratFuncGaussValSubring V ⟨z, hz⟩).choose_spec.choose_spec
    have h1 := hwd _ _ p q hsp.1 (hq.symm ▸ hQbar0) hsp.2.symm
    change toRat (redP _) / toRat (redP _) = s
    rw [h1, hp, hq, ← hs]
    exact (IsFractionRing.mk'_eq_div (K := RatFunc (ResidueField V)) ⟨Qbar, hQbar⟩).symm
  let hom : ResidueField W →+* RatFunc (ResidueField V) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal W) evalRes fun x hx ↦
      RingHom.mem_ker.mp (hker.symm ▸ hx)
  exact RingEquiv.ofBijective hom ⟨hom.injective, fun s ↦ by
    obtain ⟨z, rfl⟩ := hsurj s
    exact ⟨IsLocalRing.residue W z, rfl⟩⟩

theorem ratFuncGaussValSubring_residueEquiv_poly {K : Type*} [Field K] (V : ValuationSubring K)
    (r : V[X])
    (hr : algebraMap K[X] (RatFunc K) (r.map V.subtype) ∈ ratFuncGaussValSubring V) :
    ratFuncGaussValSubringResidueEquiv V (IsLocalRing.residue _ ⟨_, hr⟩) =
      algebraMap (ResidueField V)[X] (RatFunc (ResidueField V))
        (r.map (IsLocalRing.residue V)) := by
  have hsp := (exists_poly_rep_ratFuncGaussValSubring V ⟨_, hr⟩).choose_spec.choose_spec
  set p₁ := (exists_poly_rep_ratFuncGaussValSubring V ⟨_, hr⟩).choose
  set q₁ := (exists_poly_rep_ratFuncGaussValSubring V ⟨_, hr⟩).choose_spec.choose
  have hq₁K : algebraMap K[X] (RatFunc K) (q₁.map V.subtype) ≠ 0 := by
    intro h0
    have hq₁0 : q₁ = 0 := Polynomial.map_injective V.subtype V.subtype_injective
      ((IsFractionRing.injective K[X] (RatFunc K)) (h0.trans (map_zero _).symm) |>.trans
        (Polynomial.map_zero _).symm)
    exact hsp.1 (by rw [hq₁0, Polynomial.map_zero])
  have heq_p : p₁ = r * q₁ := by
    apply Polynomial.map_injective V.subtype V.subtype_injective
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [Polynomial.map_mul, map_mul]
    have h2 : algebraMap K[X] (RatFunc K) (r.map V.subtype) =
        algebraMap K[X] (RatFunc K) (p₁.map V.subtype) /
          algebraMap K[X] (RatFunc K) (q₁.map V.subtype) := hsp.2
    exact ((eq_div_iff hq₁K).mp h2).symm
  have hred_eq := congrArg (fun t : V[X] ↦
    algebraMap (ResidueField V)[X] (RatFunc (ResidueField V))
      (t.map (IsLocalRing.residue V))) heq_p
  rw [Polynomial.map_mul, map_mul] at hred_eq
  have hq₁r : algebraMap (ResidueField V)[X] (RatFunc (ResidueField V))
      (q₁.map (IsLocalRing.residue V)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hsp.1
  change algebraMap (ResidueField V)[X] (RatFunc (ResidueField V))
      (p₁.map (IsLocalRing.residue V)) /
      algebraMap (ResidueField V)[X] (RatFunc (ResidueField V))
        (q₁.map (IsLocalRing.residue V)) = _
  rw [hred_eq, mul_div_cancel_right₀ _ hq₁r]

end PolyRatFuncGaussValuation

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
