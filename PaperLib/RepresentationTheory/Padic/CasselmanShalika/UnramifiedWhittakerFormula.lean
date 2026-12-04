module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.FundamentalHeckeCosets
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Unramified Whittaker Functions and the Casselman–Shalika Formula

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, residue field `𝓀[F]`,
maximal compact subgroup `K₀ = GL_n(𝒪[F])`, uniformizer `π ∈ Fˣ`, and unramified additive
character `ψ : AddChar F ℂ`, this module develops:
1. Unramified additive characters (`IsUnramifiedAddChar`), residue-field character orthogonality,
   and the concrete `p`-adic Tate character `padicUnramifiedAddChar p` on `ℚ_[p]`.
2. Identification of `AutomorphicForm.maxUnipotentSubgroup` with `TauCeti.upperUnitriangularGroup`,
   `genericUnipotentChar`, elementary transvections `transvectionUnit`, `IsSphericalWhittaker`, and
   vanishing on non-dominant Cartan elements.
3. The spherical Hecke action `heckeAction`, the fundamental Hecke = dual Pieri recursion, and
   Casselman–Shalika uniqueness and evaluation `casselmanShalika_of_heckeEigen`.
4. The unramified principal series `unramifiedPrincipalSeries`, canonical `K₀`-fixed vector
   `sphericalVector`, its exact Hecke eigenvalues, and `casselmanShalika_of_whittakerFunctional`.
5. Construction of `unramifiedWhittaker`, Hecke eigenfunction laws, regular Weyl-sum expansion,
   continuity in Satake parameters, and explicit `GL_2`/`GL_3` formulas with `ℚ_[2]` witnesses.

All proofs use standard Lean axioms only.
-/

public section
namespace PaperLib.CasselmanShalika

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Multiplicative (toAdd ofAdd)
open TauCeti (IsUniformizer normalizedValuation mem_integer_iff_toAdd_normalizedValuation_nonneg
  isUniformizer_def)
open Matrix.GeneralLinearGroup (integralSubgroup cartanDiag coweightHom coweightHom_apply
  exists_iwasawa_upper coe_cartanDiag cartanDiag_mul cartanDiag_one cartanDiag_inv
  mem_integralSubgroup_iff equivIntegralSubgroup equivIntegralSubgroup_apply_val
  integralSubgroup_le_ker_coweightHom)
open TauCeti.UpperTriangularGroup (diag diag_apply_val diagonalHom coe_diagonalHom diag_eq_one_iff
  upperUnitriangularGroup_le_upperTriangularGroup)
open HeckeCoset (smulOrbit mk_bot_mem_smulOrbit_iff mk_bot_eq_mk_bot)
open HeckeCosetModule (DominantCoweight iwasawaWeight)
open scoped HeckeCosetModule
private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
private abbrev UTG (n : ℕ) (R : Type*) [CommRing R] := TauCeti.upperTriangularGroup (Fin n) R
private abbrev UNG (n : ℕ) (R : Type*) [CommRing R] := TauCeti.upperUnitriangularGroup (Fin n) R
private noncomputable abbrev GLInt (n : ℕ) (F : Type*) [Field F] [ValuativeRel F] :=
  integralSubgroup (Fin n) 𝒪[F]
private abbrev topEl {G : Type*} [Monoid G] (g : G) : (⊤ : Submonoid G) := ⟨g, Submonoid.mem_top g⟩
private lemma zpow_uniformizer_mem_int {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : IsUniformizer (K := F) π) {k : ℤ}
    (hk : 0 ≤ k) : (π : F) ^ k ∈ 𝒪[F] := by
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, (isUniformizer_def π).mp hπ, toAdd_ofAdd]
    omega
  lift k to ℕ using hk; rw [zpow_natCast]; exact pow_mem hπ_int k
private lemma val_zpow_uniformizer {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : IsUniformizer (K := F) π) (k : ℤ) :
    (normalizedValuation F (π ^ k)).toAdd = k := by
  rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).mp hπ), toAdd_ofAdd]

/-! ### 1. Unramified Additive Characters and Concrete `p`-Adic Witness -/
section UnramifiedAddChar
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- An additive character `ψ : AddChar F ℂ` is unramified (conductor `𝒪[F]`) if it is trivial on
`𝒪[F]` and nontrivial on elements of normalized valuation `≥ -1`. -/
def IsUnramifiedAddChar (ψ : AddChar F ℂ) : Prop :=
  (∀ x : F, x ∈ 𝒪[F] → ψ x = 1) ∧
    ∃ x : Fˣ, (-1 : ℤ) ≤ toAdd (normalizedValuation F x) ∧ ψ (x : F) ≠ 1
variable {F}
/-- Explicit unfolding of `IsUnramifiedAddChar`. -/
@[grind =] theorem isUnramifiedAddChar_iff {ψ : AddChar F ℂ} :
    IsUnramifiedAddChar F ψ ↔ (∀ x : F, x ∈ 𝒪[F] → ψ x = 1) ∧
      ∃ x : Fˣ, (-1 : ℤ) ≤ toAdd (normalizedValuation F x) ∧ ψ (x : F) ≠ 1 := Iff.rfl
/-- Uniformizer characterization of an unramified additive character. -/
theorem isUnramifiedAddChar_iff_uniformizer {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} : IsUnramifiedAddChar F ψ ↔
      (∀ x : F, x ∈ 𝒪[F] → ψ x = 1) ∧ ∃ a ∈ 𝒪[F], ψ ((π : F)⁻¹ * a) ≠ 1 := by
  rw [isUnramifiedAddChar_iff]; refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hxval, hxne⟩
    refine ⟨(π : F) * (x : F), ?_, by rwa [inv_mul_cancel_left₀ π.ne_zero]⟩
    rw [show (π : F) * (x : F) = ((π * x : Fˣ) : F) from rfl,
      mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, toAdd_mul,
      (isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  · rintro ⟨a, ha, hne⟩
    have ha0 : a ≠ 0 := by
      rintro rfl; simp only [mul_zero, AddChar.map_zero_eq_one] at hne; exact hne rfl
    let ua : Fˣ := Units.mk0 a ha0
    refine ⟨π⁻¹ * ua, ?_, by simpa [ua, Units.val_mul, Units.val_inv_eq_inv_val] using hne⟩
    rw [map_mul, toAdd_mul, map_inv, toAdd_inv, (isUniformizer_def π).mp hπ, toAdd_ofAdd]
    have := (mem_integer_iff_toAdd_normalizedValuation_nonneg ua).mp ha; omega
/-- The negated (inverse) additive character `x ↦ ψ(-x)`. -/
def negAddChar {A C : Type*} [AddGroup A] [CommMonoid C] (ψ : AddChar A C) : AddChar A C where
  toFun x := ψ (-x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [neg_add_rev, AddChar.map_add_eq_mul, mul_comm]
/-- Evaluation of `negAddChar`. -/
@[simp, grind =] theorem negAddChar_apply {A C : Type*} [AddGroup A] [CommMonoid C]
    (ψ : AddChar A C) (x : A) : negAddChar ψ x = ψ (-x) := by rfl
/-- Pointwise inverse identity `ψ(x) * ψ(-x) = 1`. -/
theorem mul_negAddChar_apply {A C : Type*} [AddGroup A] [CommMonoid C] (ψ : AddChar A C) (x : A) :
    ψ x * negAddChar ψ x = 1 := by
  rw [negAddChar_apply, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
/-- Negating an unramified additive character preserves unramifiedness. -/
theorem isUnramifiedAddChar_negAddChar {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) :
    IsUnramifiedAddChar F (negAddChar ψ) := by
  rcases hψ with ⟨htriv, x, hxval, hxne⟩
  refine ⟨fun y hy => by rw [negAddChar_apply]; exact htriv (-y) (neg_mem hy), x, hxval,
    fun h => hxne ?_⟩
  have hmul := mul_negAddChar_apply ψ (x : F); rwa [h, mul_one] at hmul
private lemma residue_eq_iff_inv_mul_sub_mem {π : Fˣ} (hπ : IsUniformizer (K := F) π) (a b : 𝒪[F]) :
    IsLocalRing.residue 𝒪[F] a = IsLocalRing.residue 𝒪[F] b ↔
      (π : F)⁻¹ * ((a : F) - (b : F)) ∈ 𝒪[F] := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hdiv => ⟨⟨(π : F)⁻¹ * ((a : F) - (b : F)), hdiv⟩, Subtype.ext ?_⟩⟩
  · have hca : ((a : F) - (b : F)) = (π : F) * (c : F) := by
      simpa [hϖ_eq] using congrArg (fun x : 𝒪[F] => (x : F)) hc
    rw [hca, inv_mul_cancel_left₀ π.ne_zero]; exact c.2
  · change ((a : F) - (b : F)) = (ϖ : F) * ((π : F)⁻¹ * ((a : F) - (b : F)))
    rw [hϖ_eq, mul_inv_cancel_left₀ π.ne_zero]
/-- Character orthogonality over `𝓀[F]`: `∑_{x ∈ 𝓀[F]} ψ(π⁻¹ · σ(x)) = 0`. -/
theorem sum_residueSection_inv_uniformizer_eq_zero {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    [Fintype 𝓀[F]] :
    ∑ x : 𝓀[F], ψ ((π : F)⁻¹ * (residueSection F x : F)) = 0 := by
  obtain ⟨htriv, a, ha, hne⟩ := (isUnramifiedAddChar_iff_uniformizer hπ).mp hψ
  have hcongr : ∀ u v : 𝒪[F], IsLocalRing.residue 𝒪[F] u = IsLocalRing.residue 𝒪[F] v →
      ψ ((π : F)⁻¹ * (u : F)) = ψ ((π : F)⁻¹ * (v : F)) := fun u v huv => by
    rw [show (π : F)⁻¹ * (u : F) = (π : F)⁻¹ * (v : F) + (π : F)⁻¹ * ((u : F) - (v : F)) by ring,
      AddChar.map_add_eq_mul, htriv _ ((residue_eq_iff_inv_mul_sub_mem hπ u v).mp huv), mul_one]
  let y : 𝓀[F] := IsLocalRing.residue 𝒪[F] ⟨a, ha⟩
  have hy_ne : ψ ((π : F)⁻¹ * (residueSection F y : F)) ≠ 1 := by
    rwa [hcongr (residueSection F y) ⟨a, ha⟩ (residue_residueSection y)]
  have hstep : ∀ x : 𝓀[F], ψ ((π : F)⁻¹ * (residueSection F y : F)) *
      ψ ((π : F)⁻¹ * (residueSection F x : F)) =
      ψ ((π : F)⁻¹ * (residueSection F (y + x) : F)) := fun x => by
    rw [← AddChar.map_add_eq_mul, ← mul_add]
    exact (hcongr (residueSection F (y + x)) (residueSection F y + residueSection F x)
      (by simp)).symm
  have hmul : ψ ((π : F)⁻¹ * (residueSection F y : F)) *
      ∑ x : 𝓀[F], ψ ((π : F)⁻¹ * (residueSection F x : F)) =
      ∑ x : 𝓀[F], ψ ((π : F)⁻¹ * (residueSection F x : F)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => hstep x]
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left
    (sub_ne_zero.mpr hy_ne)
end UnramifiedAddChar

section PadicWitness
variable (p : ℕ) [Fact p.Prime]
private lemma padic_pow_mul_norm_le_one (x : ℚ_[p]) : ∃ N : ℕ, ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · refine ⟨(-x.valuation).toNat, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, inv_pow,
      ← zpow_natCast, ← _root_.zpow_neg,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
private lemma padic_pow_mul_norm_le_one_of_le {N M : ℕ} (hNM : N ≤ M) {x : ℚ_[p]}
    (hN : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1) : ‖(p : ℚ_[p]) ^ M * x‖ ≤ 1 := by
  rw [show (p : ℚ_[p]) ^ M * x = (p : ℚ_[p]) ^ (M - N) * ((p : ℚ_[p]) ^ N * x) by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNM], norm_mul, norm_pow, Padic.norm_p]
  exact (mul_le_mul (pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg p))
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)))
    hN (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
private noncomputable def padicTateEval (N : ℕ) (x : ℚ_[p])
    (hN : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1) : ℂ :=
  ZMod.stdAddChar (PadicInt.toZModPow N (⟨(p : ℚ_[p]) ^ N * x, hN⟩ : ℤ_[p]))
private lemma padicTateEval_congr {N M : ℕ} (h : N = M) (x : ℚ_[p])
    (hN : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1) (hM : ‖(p : ℚ_[p]) ^ M * x‖ ≤ 1) :
    padicTateEval p N x hN = padicTateEval p M x hM := by subst h; rfl
private lemma padicTateEval_succ (N : ℕ) (x : ℚ_[p]) (hN : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1)
    (hN1 : ‖(p : ℚ_[p]) ^ (N + 1) * x‖ ≤ 1) :
    padicTateEval p (N + 1) x hN1 = padicTateEval p N x hN := by
  let a : ℤ_[p] := ⟨(p : ℚ_[p]) ^ N * x, hN⟩; let b : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (N + 1) * x, hN1⟩
  have hb : b = (p : ℤ_[p]) * a := Subtype.ext (by
    change (p : ℚ_[p]) ^ (N + 1) * x = (p : ℚ_[p]) * ((p : ℚ_[p]) ^ N * x)
    rw [pow_succ', mul_assoc])
  let m : ℕ := (PadicInt.toZModPow N a).val
  have hdvd : (p : ℤ_[p]) ^ N ∣ (m : ℤ_[p]) - a :=
    (PadicInt.toZModPow_eq_iff_dvd_sub N).mp (by
      rw [map_natCast]; exact (ZMod.natCast_zmod_val _).symm)
  have hdvd1 : (p : ℤ_[p]) ^ (N + 1) ∣ ((p * m : ℕ) : ℤ_[p]) - b := by
    rcases hdvd with ⟨c, hc⟩
    exact ⟨c, by rw [hb, Nat.cast_mul, ← mul_sub, hc, pow_succ', mul_assoc]⟩
  have hb_mod : PadicInt.toZModPow (N + 1) b = (((p * m : ℕ) : ℤ) : ZMod (p ^ (N + 1))) := by
    rw [(PadicInt.toZModPow_eq_iff_dvd_sub (N + 1)).mpr hdvd1, map_natCast, Int.cast_natCast]
  have ha_mod : PadicInt.toZModPow N a = (((m : ℕ) : ℤ) : ZMod (p ^ N)) := by
    rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val _).symm
  change ZMod.stdAddChar (PadicInt.toZModPow (N + 1) b) = ZMod.stdAddChar (PadicInt.toZModPow N a)
  rw [hb_mod, ha_mod, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  push_cast; rw [pow_succ']; field_simp [hp0]
private lemma padicTateEval_eq (N₁ N₂ : ℕ) (x : ℚ_[p]) (h₁ : ‖(p : ℚ_[p]) ^ N₁ * x‖ ≤ 1)
    (h₂ : ‖(p : ℚ_[p]) ^ N₂ * x‖ ≤ 1) :
    padicTateEval p N₁ x h₁ = padicTateEval p N₂ x h₂ := by
  have hadd : ∀ N k hN hNk, padicTateEval p (N + k) x hNk = padicTateEval p N x hN := fun N k => by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hN hNk; have hmid := padic_pow_mul_norm_le_one_of_le p (Nat.le_add_right N k) hN
      have hNk' : ‖(p : ℚ_[p]) ^ ((N + k) + 1) * x‖ ≤ 1 := by simpa [Nat.add_assoc] using hNk
      exact (padicTateEval_congr p (Nat.add_assoc N k 1).symm x hNk hNk').trans
        ((padicTateEval_succ p (N + k) x hmid hNk').trans (ih hN hmid))
  let M := max N₁ N₂; have hM := padic_pow_mul_norm_le_one_of_le p (le_max_left N₁ N₂) h₁
  have hle : ∀ N (hN : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1), N ≤ M →
      padicTateEval p M x hM = padicTateEval p N x hN := fun N hN hNM => by
    have hk : M = N + (M - N) := (Nat.add_sub_of_le hNM).symm
    have hM' : ‖(p : ℚ_[p]) ^ (N + (M - N)) * x‖ ≤ 1 := by rwa [← hk]
    exact (padicTateEval_congr p hk x hM hM').trans (hadd N (M - N) hN hM')
  exact (hle N₁ h₁ (le_max_left _ _)).symm.trans (hle N₂ h₂ (le_max_right _ _))
private lemma toZModPow_zero_eq_zero (a : ℤ_[p]) : PadicInt.toZModPow 0 a = 0 := by
  rw [PadicInt.toZModPow_eq_zero_iff_dvd, pow_zero]; exact one_dvd a
/-- The standard unramified Tate additive character `x ↦ exp(2πi · {x}_p)` on `ℚ_[p]`. -/
noncomputable def padicUnramifiedAddChar : AddChar ℚ_[p] ℂ where
  toFun x := padicTateEval p (padic_pow_mul_norm_le_one p x).choose x
    (padic_pow_mul_norm_le_one p x).choose_spec
  map_zero_eq_one' := by
    have h0 : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
    rw [padicTateEval_eq p _ 0 0 _ h0]
    let a0 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ 0 * 0, h0⟩
    change ZMod.stdAddChar (PadicInt.toZModPow 0 a0) = 1
    rw [toZModPow_zero_eq_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    let Nx := (padic_pow_mul_norm_le_one p x).choose
    let Ny := (padic_pow_mul_norm_le_one p y).choose; let M := max Nx Ny
    have hMx := padic_pow_mul_norm_le_one_of_le p (le_max_left Nx Ny)
      (padic_pow_mul_norm_le_one p x).choose_spec
    have hMy := padic_pow_mul_norm_le_one_of_le p (le_max_right Nx Ny)
      (padic_pow_mul_norm_le_one p y).choose_spec
    have hMxy : ‖(p : ℚ_[p]) ^ M * (x + y)‖ ≤ 1 := by
      rw [mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hMx hMy)
    rw [padicTateEval_eq p _ M (x + y) _ hMxy, padicTateEval_eq p Nx M x _ hMx,
      padicTateEval_eq p Ny M y _ hMy]
    let ax : ℤ_[p] := ⟨(p : ℚ_[p]) ^ M * x, hMx⟩
    let ay : ℤ_[p] := ⟨(p : ℚ_[p]) ^ M * y, hMy⟩
    let axy : ℤ_[p] := ⟨(p : ℚ_[p]) ^ M * (x + y), hMxy⟩
    have hadd : axy = ax + ay :=
      Subtype.ext (by change (p : ℚ_[p]) ^ M * (x + y) = _; rw [mul_add]; rfl)
    change ZMod.stdAddChar (PadicInt.toZModPow M axy) =
      ZMod.stdAddChar (PadicInt.toZModPow M ax) * ZMod.stdAddChar (PadicInt.toZModPow M ay)
    rw [hadd, map_add, AddChar.map_add_eq_mul]
/-- Evaluation of `padicUnramifiedAddChar` at any valid denominator power `p^N`. -/
theorem padicUnramifiedAddChar_eq_toZModPow (N : ℕ) (x : ℚ_[p])
    (hN : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1) :
    padicUnramifiedAddChar p x =
      ZMod.stdAddChar (PadicInt.toZModPow N (⟨(p : ℚ_[p]) ^ N * x, hN⟩ : ℤ_[p])) :=
  padicTateEval_eq p _ N x _ hN
/-- `padicUnramifiedAddChar p` is trivial on `𝒪[ℚ_[p]]`. -/
theorem padicUnramifiedAddChar_of_mem_integers {x : ℚ_[p]} (hx : x ∈ 𝒪[ℚ_[p]]) :
    padicUnramifiedAddChar p x = 1 := by
  have hx' : ‖(p : ℚ_[p]) ^ 0 * x‖ ≤ 1 := by
    rw [pow_zero, one_mul]; rw [Padic.integerRing_eq_subring] at hx; exact hx
  rw [padicUnramifiedAddChar_eq_toZModPow p 0 x hx']
  let a : ℤ_[p] := ⟨(p : ℚ_[p]) ^ 0 * x, hx'⟩
  change ZMod.stdAddChar (PadicInt.toZModPow 0 a) = 1
  rw [toZModPow_zero_eq_zero, AddChar.map_zero_eq_one]
/-- Evaluation of `padicUnramifiedAddChar p` at `p⁻¹`: `exp(2πi / p)`. -/
theorem padicUnramifiedAddChar_inv_natCast :
    padicUnramifiedAddChar p ((p : ℚ_[p])⁻¹) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by rw [pow_one, mul_inv_cancel₀ hp0, norm_one]
  rw [padicUnramifiedAddChar_eq_toZModPow p 1 ((p : ℚ_[p])⁻¹) h1]
  have hone : (⟨(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹, h1⟩ : ℤ_[p]) = (1 : ℤ_[p]) :=
    Subtype.ext (by change (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ = 1; rw [pow_one, mul_inv_cancel₀ hp0])
  rw [hone, map_one (PadicInt.toZModPow 1),
    show (1 : ZMod (p ^ 1)) = ((1 : ℤ) : ZMod (p ^ 1)) by simp, ZMod.stdAddChar_coe]; simp
/-- The concrete `p`-adic Tate character `padicUnramifiedAddChar p` is unramified. -/
theorem isUnramifiedAddChar_padicUnramifiedAddChar :
    IsUnramifiedAddChar ℚ_[p] (padicUnramifiedAddChar p) := by
  rw [isUnramifiedAddChar_iff_uniformizer (TauCeti.Padic.isUniformizer_natCast_self p)]
  refine ⟨fun _ hx => padicUnramifiedAddChar_of_mem_integers p hx, 1, one_mem _, ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by rw [pow_one, mul_inv_cancel₀ hp0, norm_one]
  change padicUnramifiedAddChar p ((p : ℚ_[p])⁻¹ * 1) ≠ 1
  rw [mul_one, padicUnramifiedAddChar_eq_toZModPow p 1 ((p : ℚ_[p])⁻¹) h1]
  have hone : (⟨(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹, h1⟩ : ℤ_[p]) = (1 : ℤ_[p]) :=
    Subtype.ext (by change (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ = 1; rw [pow_one, mul_inv_cancel₀ hp0])
  rw [hone, map_one (PadicInt.toZModPow 1), ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N :=
    p ^ 1))]
  intro h; have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : p.Prime).one_lt⟩
  exact one_ne_zero (ZMod.injective_stdAddChar h)
end PadicWitness

/-! ### 2. Generic Unipotent Character, Transvections, and Spherical Whittaker Functions -/
section UnipotentAndTransvections
/-- Identification of `AutomorphicForm.maxUnipotentSubgroup` with
`TauCeti.upperUnitriangularGroup`. -/
theorem maxUnipotentSubgroup_eq_upperUnitriangularGroup (R : Type*) [CommRing R] (n : ℕ) :
    AutomorphicForm.maxUnipotentSubgroup R n = TauCeti.upperUnitriangularGroup (Fin n) R := by
  ext u; rw [AutomorphicForm.maxUnipotentSubgroup_def,
    AutomorphicForm.mem_blockUnipotentSubgroup_iff,
    TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun ⟨hd, hl, _, _⟩ => ⟨fun _ _ h => hl _ _ h, fun i => by simpa using hd i i rfl⟩,
    fun hu => ?_⟩
  have hinv := (Matrix.isUpperUnitriangular_def _).mp (TauCeti.UpperUnitriangularGroup.mem_iff.mp
    ((UNG n R).inv_mem (TauCeti.UpperUnitriangularGroup.mem_iff.mpr
      ((Matrix.isUpperUnitriangular_def _).mpr hu))))
  refine ⟨fun i j hij => ?_, fun _ _ h => hu.1 h, fun i j hij => ?_, fun _ _ h => hinv.1 h⟩
  · change i = j at hij; subst hij; simpa using hu.2 i
  · change i = j at hij; subst hij; simpa using hinv.2 i
/-- Generic unipotent character `ψ_U : U_n(R) →* C` defined by `u ↦ ψ(∑_i u_{i, i+1})`. -/
def genericUnipotentChar {R C : Type*} [CommRing R] [CommMonoid C] (n : ℕ) (ψ : AddChar R C) :
    TauCeti.upperUnitriangularGroup (Fin n) R →* C where
  toFun u := ψ (AutomorphicForm.superdiagSum ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R))
  map_one' := by
    change ψ (AutomorphicForm.superdiagSum (1 : Mat n R)) = 1
    rw [AutomorphicForm.superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    let u' : AutomorphicForm.maxUnipotentSubgroup R n :=
      ⟨u.1, (maxUnipotentSubgroup_eq_upperUnitriangularGroup R n).symm ▸ u.2⟩
    let v' : AutomorphicForm.maxUnipotentSubgroup R n :=
      ⟨v.1, (maxUnipotentSubgroup_eq_upperUnitriangularGroup R n).symm ▸ v.2⟩
    change ψ (AutomorphicForm.superdiagSum (u' * v').1.val) = _
    rw [AutomorphicForm.superdiagSum_mul, AddChar.map_add_eq_mul]
/-- Evaluation of `genericUnipotentChar`. -/
@[simp, grind =] theorem genericUnipotentChar_apply {R C : Type*} [CommRing R] [CommMonoid C]
    (n : ℕ) (ψ : AddChar R C) (u : TauCeti.upperUnitriangularGroup (Fin n) R) :
    genericUnipotentChar n ψ u =
      ψ (AutomorphicForm.superdiagSum ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) := by rfl
/-- Compatibility with `AutomorphicForm.genericUnipotentChar`. -/
theorem genericUnipotentChar_eq_automorphicForm {R C : Type*} [CommRing R] [CommGroup C] (n : ℕ)
    (ψ : AddChar R C) (u : AutomorphicForm.maxUnipotentSubgroup R n) :
    genericUnipotentChar n ψ ⟨u.1, (maxUnipotentSubgroup_eq_upperUnitriangularGroup R n) ▸ u.2⟩ =
      AutomorphicForm.genericUnipotentChar n ψ u := by rfl
private def transvectionMat {R : Type*} [Zero R] [One R] {n : ℕ} (i j : Fin n) (c : R) : Mat n R :=
  Matrix.of fun a b => if a = b then 1 else if a = i ∧ b = j then c else 0
private lemma transvectionMat_isUpperUnitriangular {R : Type*} [Zero R] [One R] {n : ℕ}
    {i j : Fin n} (hij : i < j) (c : R) : (transvectionMat i j c).IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).mpr ⟨fun a b hab => by
    have hne : a ≠ b := ne_of_gt hab
    have hnot : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => by subst h1 h2; exact lt_asymm hij hab
    simp [transvectionMat, hne, hnot], fun a => by simp [transvectionMat]⟩
/-- Elementary upper-unitriangular transvection `I_n + c · E_{i, j}` for `i < j`. -/
noncomputable def transvectionUnit {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hij : i < j) (c : R) : TauCeti.upperUnitriangularGroup (Fin n) R :=
  ⟨(transvectionMat_isUpperUnitriangular hij c).toGL,
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩
/-- Entrywise formula for `transvectionUnit`. -/
@[simp, grind =] theorem coe_transvectionUnit {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hij : i < j) (c : R) (a b : Fin n) :
    ((transvectionUnit hij c : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b =
      if a = b then 1 else if a = i ∧ b = j then c else 0 := by
  change ((transvectionMat_isUpperUnitriangular hij c).toGL : Mat n R) a b = _
  rw [Matrix.IsUpperUnitriangular.coe_toGL]; rfl
/-- Superdiagonal sum of an elementary transvection `I_n + c · E_{i, j}`. -/
theorem superdiagSum_transvectionUnit {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hij : i < j) (c : R) :
    AutomorphicForm.superdiagSum ((transvectionUnit hij c : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = if j.1 = i.1 + 1 then c else 0 := by
  simp only [AutomorphicForm.superdiagSum_def, coe_transvectionUnit]
  rw [Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun b hb => by
      have hne : a ≠ b := fun h => by subst h; have := (Finset.mem_filter.mp hb).2; omega
      simp [hne, hai]) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hji : j.1 = i.1 + 1
  · simp only [hji, ↓reduceIte]
    rw [Finset.sum_eq_single j
      (fun b hb hbj => absurd (Fin.ext ((Finset.mem_filter.mp hb).2.trans hji.symm)) hbj)
      (fun hj => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩) hj)]
    simp [ne_of_lt hij]
  · simp only [hji, ↓reduceIte]; refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b.1 = i.1 + 1 := (Finset.mem_filter.mp hb).2
    simp [show i ≠ b from fun h => by subst h; omega, show b ≠ j from fun h => hji (h ▸ hba)]
private lemma mem_integral_of_upperUnitri {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g : GL (Fin n) F} (hu : (g : Mat n F).IsUpperUnitriangular)
    (hi : ∀ i j, (g : Mat n F) i j ∈ 𝒪[F]) : g ∈ GLInt n F := by
  let M : Mat n 𝒪[F] := Matrix.of fun i j => ⟨(g : Mat n F) i j, hi i j⟩
  have hM : M.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun i j hij => Subtype.ext (hu.isUpperTriangular hij), fun i => Subtype.ext (hu.apply_diag i)⟩
  have heq : (equivIntegralSubgroup (Fin n) 𝒪[F] hM.toGL).1 = g := Units.ext (Matrix.ext fun i j =>
    by rw [equivIntegralSubgroup_apply_val]; change ((hM.toGL : Mat n 𝒪[F]) i j : F) = _
       rw [Matrix.IsUpperUnitriangular.coe_toGL]; rfl)
  exact heq ▸ (equivIntegralSubgroup (Fin n) 𝒪[F] hM.toGL).2
/-- An elementary transvection `I_n + c · E_{i, j}` lies in `GL_n(𝒪[F])` iff `c ∈ 𝒪[F]`. -/
theorem transvectionUnit_mem_integral_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {i j : Fin n} (hij : i < j) (c : F) :
    (transvectionUnit hij c : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] ↔ c ∈ 𝒪[F] := by
  refine ⟨fun h => ?_, fun hc =>
    mem_integral_of_upperUnitri (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular _)
      fun _ _ => by rw [coe_transvectionUnit]; split_ifs; exacts [one_mem _, hc, zero_mem _]⟩
  simpa [coe_transvectionUnit, ne_of_lt hij] using (mem_integralSubgroup_iff.mp h).1 i j
/-- Conjugating a transvection by `cartanDiag π μ` scales its entry by `π^{μ_i - μ_j}`. -/
theorem cartanDiag_conj_transvectionUnit {F : Type*} [Field F] {n : ℕ} (π : Fˣ)
    (μ : Multiplicative (Fin n → ℤ)) {i j : Fin n} (hij : i < j) (c : F) :
    cartanDiag π μ * (transvectionUnit hij c : GL (Fin n) F) * (cartanDiag π μ)⁻¹ =
      (transvectionUnit hij ((π : F) ^ (toAdd μ i - toAdd μ j) * c) : GL (Fin n) F) := by
  apply Units.ext; apply Matrix.ext; intro a b
  simp only [Units.val_mul, cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_mul,
    Matrix.mul_diagonal, toAdd_inv, Pi.neg_apply, coe_transvectionUnit]
  split_ifs with h1 h2
  · subst h1; rw [mul_one, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero]
  · rcases h2 with ⟨rfl, rfl⟩; rw [sub_eq_add_neg, zpow_add₀ π.ne_zero]; ring
  · simp
/-- A spherical Whittaker function for `ψ` is left `(U_n(F), ψ_U)`-equivariant and right
`GL_n(𝒪[F])`-invariant. -/
def IsSphericalWhittaker {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (ψ : AddChar F ℂ)
    (W : GL (Fin n) F → ℂ) : Prop :=
  (∀ (u : TauCeti.upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
    W ((u : GL (Fin n) F) * g) = genericUnipotentChar n ψ u * W g) ∧
  (∀ (g : GL (Fin n) F), ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], W (g * k) = W g)
/-- Equivalence characterization of `IsSphericalWhittaker`. -/
@[grind =] theorem isSphericalWhittaker_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {ψ : AddChar F ℂ} {W : GL (Fin n) F → ℂ} : IsSphericalWhittaker ψ W ↔
      (∀ (u : TauCeti.upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
        W ((u : GL (Fin n) F) * g) = genericUnipotentChar n ψ u * W g) ∧
      (∀ (g : GL (Fin n) F), ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], W (g * k) = W g) := Iff.rfl
private lemma exists_adjacent_lt_of_not_antitone {n : ℕ} {f : Fin n → ℤ} (h : ¬ Antitone f) :
    ∃ (i j : Fin n), i < j ∧ j.1 = i.1 + 1 ∧ f i < f j := by
  by_contra hall; push Not at hall; apply h; intro a b hab
  have hstep : ∀ k : ℕ, ∀ (ha : a.1 + k < n), f ⟨a.1 + k, ha⟩ ≤ f a := fun k => by
    induction k with
    | zero => intro ha; exact le_of_eq (congrArg f (Fin.ext (by simp)))
    | succ k ih =>
      intro ha; have hk : a.1 + k < n := by omega
      exact (hall ⟨a.1 + k, hk⟩ ⟨a.1 + (k + 1), ha⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (by dsimp; omega)).trans (ih hk)
  have hdiff : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_of_le hab
  exact (le_of_eq (congrArg f (Fin.ext hdiff.symm))).trans (hstep (b.1 - a.1) (hdiff.symm ▸ b.2))
/-- Vanishing on non-dominant weights: every spherical Whittaker function for an unramified `ψ`
vanishes on `cartanDiag π μ` whenever `μ` is not dominant. -/
theorem sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    {W : GL (Fin n) F → ℂ} (hW : IsSphericalWhittaker ψ W)
    {μ : Multiplicative (Fin n → ℤ)} (hnd : ¬ Antitone (toAdd μ)) :
    W (cartanDiag π μ) = 0 := by
  obtain ⟨i, j, hij, hji, hlt⟩ := exists_adjacent_lt_of_not_antitone hnd
  obtain ⟨_, a, ha, hne⟩ := (isUnramifiedAddChar_iff_uniformizer hπ).mp hψ
  let d : ℤ := toAdd μ j - toAdd μ i; let c : F := (π : F) ^ (d - 1) * a
  let t : UNG n F := transvectionUnit hij c
  have hR : W (cartanDiag π μ * (t : GL (Fin n) F)) = W (cartanDiag π μ) :=
    hW.2 _ _ ((transvectionUnit_mem_integral_iff hij c).mpr
      (mul_mem (zpow_uniformizer_mem_int hπ (by omega)) ha))
  have hconj : cartanDiag π μ * (t : GL (Fin n) F) =
      (transvectionUnit hij ((π : F)⁻¹ * a) : GL (Fin n) F) * cartanDiag π μ := by
    have h1 := cartanDiag_conj_transvectionUnit π μ hij c
    rw [show (π : F) ^ (toAdd μ i - toAdd μ j) * c = (π : F)⁻¹ * a by
      dsimp only [c, d]; rw [← mul_assoc, ← zpow_add₀ π.ne_zero,
        show toAdd μ i - toAdd μ j + (toAdd μ j - toAdd μ i - 1) = -1 by ring,
        _root_.zpow_neg_one]] at h1
    dsimp only [t]; rw [← h1]; group
  rw [hconj, hW.1, genericUnipotentChar_apply, superdiagSum_transvectionUnit,
    ite_eq_left_iff.mpr fun h => absurd hji h] at hR
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hR, sub_self])).resolve_left (sub_ne_zero.mpr hne)
end UnipotentAndTransvections

/-! ### 3. Spherical Hecke Algebra Action and Dual Pieri Recursion -/
section HeckeActionAndDualPieri
variable (F : Type*) [Field F] [ValuativeRel F]
/-- The `ℂ`-submodule of right-`GL_n(𝒪[F])`-invariant functions `GL_n(F) → ℂ`. -/
def rightKInvariantSubmodule (n : ℕ) : Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {W : GL (Fin n) F → ℂ | ∀ g, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], W (g * k) = W g}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb g k hk := by simp only [Pi.add_apply, ha g k hk, hb g k hk]
  smul_mem' _ _ ha g k hk := by simp only [Pi.smul_apply, ha g k hk]
variable {F}
/-- Membership characterization for `rightKInvariantSubmodule`. -/
@[grind =] theorem mem_rightKInvariantSubmodule_iff {n : ℕ} {W : GL (Fin n) F → ℂ} :
    W ∈ rightKInvariantSubmodule F n ↔
      ∀ g, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], W (g * k) = W g := Iff.rfl
private lemma heckeActionSingle_right_eq {n : ℕ} {W : GL (Fin n) F → ℂ}
    (hW : W ∈ rightKInvariantSubmodule F n)
    (z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (GLInt n F)) (x g : GL (Fin n) F)
    (hx : z = HeckeCoset.mk ⊥ (GLInt n F) (topEl x)) :
    W (g * (z.rep : GL (Fin n) F)) = W (g * x) := by
  have hk : x⁻¹ * (z.rep : GL (Fin n) F) ∈ GLInt n F :=
    mk_bot_eq_mk_bot.mp (hx.symm.trans (HeckeCoset.mk_rep z).symm)
  rw [show g * (z.rep : GL (Fin n) F) = (g * x) * (x⁻¹ * (z.rep : GL (Fin n) F)) by group]
  exact hW (g * x) _ hk

section LocalFieldHecke
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- Action of a single double coset `[K₀ h K₀]` on `W : GL_n(F) → ℂ`. -/
noncomputable def heckeActionSingle {n : ℕ} (h : GL (Fin n) F) (W : GL (Fin n) F → ℂ)
    (g : GL (Fin n) F) : ℂ :=
  ∑ z ∈ smulOrbit (integralSubgroup (Fin n) 𝒪[F]) ⟨h, Submonoid.mem_top h⟩ 1,
    W (g * (z.rep : GL (Fin n) F))
/-- Pointwise evaluation of `heckeActionSingle`. -/
theorem heckeActionSingle_apply {n : ℕ} (h : GL (Fin n) F) (W : GL (Fin n) F → ℂ)
    (g : GL (Fin n) F) : heckeActionSingle h W g =
      ∑ z ∈ smulOrbit (integralSubgroup (Fin n) 𝒪[F]) ⟨h, Submonoid.mem_top h⟩ 1,
        W (g * (z.rep : GL (Fin n) F)) := by rfl
/-- `heckeActionSingle` preserves right-`K₀`-invariance. -/
theorem heckeActionSingle_mem_rightKInvariant {n : ℕ} (h : GL (Fin n) F)
    {W : GL (Fin n) F → ℂ} (hW : W ∈ rightKInvariantSubmodule F n) :
    heckeActionSingle h W ∈ rightKInvariantSubmodule F n := by
  intro g k hk; simp only [heckeActionSingle]; let K₀ := GLInt n F; let S :=
    smulOrbit K₀ (topEl h) 1
  have hmem : ∀ (k' : GL (Fin n) F), k' ∈ K₀ →
      ∀ z ∈ S, HeckeCoset.mk ⊥ K₀ (topEl (k' * (z.rep : GL (Fin n) F))) ∈ S := fun k' hk' z hz => by
    rw [mk_bot_mem_smulOrbit_iff]; rw [← HeckeCoset.mk_rep z, mk_bot_mem_smulOrbit_iff] at hz
    obtain ⟨a, ha, b, hb, hzeq⟩ := DoubleCoset.mem_doubleCoset.mp (by simpa using hz)
    change (1 : GL (Fin n) F)⁻¹ * (k' * (z.rep : GL (Fin n) F)) ∈ _; rw [inv_one, one_mul, hzeq]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨k' * a, K₀.mul_mem hk' ha, b, hb, by group⟩
  have hinv_law : ∀ (k₁ k₂ : GL (Fin n) F), k₂ * k₁ = 1 →
      ∀ z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀,
      HeckeCoset.mk ⊥ K₀ (topEl (k₂ *
        ((HeckeCoset.mk ⊥ K₀ (topEl (k₁ * (z.rep : GL (Fin n) F)))).rep : GL (Fin n) F))) = z := by
    intro k₁ k₂ hk12 z; let z' := HeckeCoset.mk ⊥ K₀ (topEl (k₁ * (z.rep : GL (Fin n) F)))
    have hk1 : (k₁ * (z.rep : GL (Fin n) F))⁻¹ * (z'.rep : GL (Fin n) F) ∈ K₀ :=
      mk_bot_eq_mk_bot.mp (HeckeCoset.mk_rep z').symm
    conv_rhs => rw [← HeckeCoset.mk_rep z]
    rw [mk_bot_eq_mk_bot]
    exact (show (k₂ * (z'.rep : GL (Fin n) F))⁻¹ * (z.rep : GL (Fin n) F) =
      ((k₁ * (z.rep : GL (Fin n) F))⁻¹ * (z'.rep : GL (Fin n) F))⁻¹ by
        rw [show k₂ = k₁⁻¹ from eq_inv_of_mul_eq_one_left hk12]; group) ▸ K₀.inv_mem hk1
  refine Finset.sum_nbij'
    (fun z => HeckeCoset.mk ⊥ K₀ (topEl (k * (z.rep : GL (Fin n) F))))
    (fun z => HeckeCoset.mk ⊥ K₀ (topEl (k⁻¹ * (z.rep : GL (Fin n) F))))
    (fun z hz => hmem k hk z hz) (fun z hz => hmem k⁻¹ (K₀.inv_mem hk) z hz)
    (fun z _ => hinv_law k k⁻¹ (inv_mul_cancel k) z)
    (fun z _ => hinv_law k⁻¹ k (mul_inv_cancel k) z)
    (fun z _ => by rw [mul_assoc]; exact (heckeActionSingle_right_eq hW _ _ g rfl).symm)
private lemma heckeActionSingle_congr {n : ℕ} {h₁ h₂ : GL (Fin n) F}
    (heq : HeckeCoset.mk (GLInt n F) (GLInt n F) (topEl h₁) =
      HeckeCoset.mk (GLInt n F) (GLInt n F) (topEl h₂)) (W : GL (Fin n) F → ℂ) :
    heckeActionSingle h₁ W = heckeActionSingle h₂ W := by
  funext g; simp only [heckeActionSingle]
  rw [HeckeCoset.smulOrbit_congr_left (H := GLInt n F) (1 : (⊤ : Submonoid (GL (Fin n) F))) heq]
/-- `heckeActionSingle` preserves `IsSphericalWhittaker`. -/
theorem isSphericalWhittaker_heckeActionSingle {n : ℕ} (h : GL (Fin n) F) {ψ : AddChar F ℂ}
    {W : GL (Fin n) F → ℂ} (hW : IsSphericalWhittaker ψ W) :
    IsSphericalWhittaker ψ (heckeActionSingle h W) :=
  ⟨fun u g => by
    simp only [heckeActionSingle, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, hW.1],
   heckeActionSingle_mem_rightKInvariant h hW.2⟩
/-- The `ℂ`-linear action of `𝕋(GL_n(F), K₀)` on right-`K₀`-invariant functions. -/
noncomputable def heckeAction {n : ℕ}
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    rightKInvariantSubmodule F n →ₗ[ℂ] rightKInvariantSubmodule F n where
  toFun W :=
    T.sum fun D c => c • ⟨heckeActionSingle (D.rep : GL (Fin n) F) W.1,
      heckeActionSingle_mem_rightKInvariant (D.rep : GL (Fin n) F) W.2⟩
  map_add' W₁ W₂ := by
    rw [HeckeCosetModule.sum_def, HeckeCosetModule.sum_def, HeckeCosetModule.sum_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ext g; simp [heckeActionSingle, Finset.sum_add_distrib, mul_add]
  map_smul' r W := by
    rw [HeckeCosetModule.sum_def, HeckeCosetModule.sum_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ext g; simp [heckeActionSingle, Finset.mul_sum]; ring
private lemma heckeAction_apply_sum {n : ℕ}
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (GLInt n F) ℂ) (W : rightKInvariantSubmodule F n)
    (g : GL (Fin n) F) :
    (heckeAction T W).1 g =
      ∑ D ∈ T.support, T D * heckeActionSingle (D.rep : GL (Fin n) F) W.1 g := by
  change (T.sum fun D c => c • (⟨heckeActionSingle (D.rep : GL (Fin n) F) W.1,
      heckeActionSingle_mem_rightKInvariant (D.rep : GL (Fin n) F) W.2⟩ :
      rightKInvariantSubmodule F n)).1 g = _
  rw [HeckeCosetModule.sum_def]
  let f : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) (GLInt n F) (GLInt n F) →
      rightKInvariantSubmodule F n := fun D =>
    T D • ⟨heckeActionSingle (D.rep : GL (Fin n) F) W.1,
      heckeActionSingle_mem_rightKInvariant (D.rep : GL (Fin n) F) W.2⟩
  change (∑ D ∈ T.support, f D).1 g = ∑ D ∈ T.support, (f D).1 g
  induction T.support using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ _ => simp
private lemma heckeAction_zero {n : ℕ} (W : rightKInvariantSubmodule F n) :
    heckeAction (0 : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (GLInt n F) ℂ) W = 0 := by
  ext g; rw [heckeAction_apply_sum]
  exact Finset.sum_eq_zero fun D _ => by rw [HeckeCosetModule.zero_apply, zero_mul]
private lemma heckeAction_add {n : ℕ}
    (T₁ T₂ : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (GLInt n F) ℂ) (W : rightKInvariantSubmodule F n) :
    heckeAction (T₁ + T₂) W = heckeAction T₁ W + heckeAction T₂ W := by
  classical
  ext g
  rw [heckeAction_apply_sum, Submodule.coe_add, Pi.add_apply, heckeAction_apply_sum,
    heckeAction_apply_sum]
  let U := T₁.support ∪ T₂.support
  have hsub : ∀ S : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (GLInt n F) ℂ, S.support ⊆ U →
      ∑ D ∈ S.support, S D * heckeActionSingle (D.rep : GL (Fin n) F) W.1 g =
      ∑ D ∈ U, S D * heckeActionSingle (D.rep : GL (Fin n) F) W.1 g := fun S hS =>
    Finset.sum_subset hS fun D _ hnot => by
      rw [HeckeCosetModule.notMem_support_iff.mp hnot, zero_mul]
  rw [hsub (T₁ + T₂) (fun D hD => by
    rw [HeckeCosetModule.mem_support_iff, HeckeCosetModule.add_apply] at hD
    by_contra hnot; have hnot' : D ∉ T₁.support ∧ D ∉ T₂.support := by
      simpa [U, Finset.mem_union] using hnot
    rw [HeckeCosetModule.notMem_support_iff.mp hnot'.1,
      HeckeCosetModule.notMem_support_iff.mp hnot'.2, add_zero] at hD; exact hD rfl),
    hsub T₁ Finset.subset_union_left, hsub T₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun D _ => by rw [HeckeCosetModule.add_apply, add_mul]
/-- Action of a single double-coset basis element `single ℂ (mk K₀ K₀ h) c`. -/
theorem heckeAction_single_apply {n : ℕ} (h : GL (Fin n) F) (c : ℂ)
    (W : rightKInvariantSubmodule F n) (g : GL (Fin n) F) :
    (heckeAction (HeckeCosetModule.single ℂ
      (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
        ⟨h, Submonoid.mem_top h⟩) c) W).1 g = c * heckeActionSingle h W.1 g := by
  classical
  let D₀ := HeckeCoset.mk (GLInt n F) (GLInt n F) (topEl h)
  by_cases hc : c = 0
  · subst hc; rw [HeckeCosetModule.single_zero]; change (heckeAction 0 W).1 g = _
    rw [heckeAction_zero]; simp
  · rw [heckeAction_apply_sum]
    have hsupp : (HeckeCosetModule.single ℂ D₀ c).support = {D₀} := by
      ext D; rw [HeckeCosetModule.mem_support_iff, Finset.mem_singleton,
        HeckeCosetModule.single_apply]
      by_cases hD : D₀ = D
      · subst hD; simp [hc]
      · simp [hD, Ne.symm hD]
    rw [hsupp, Finset.sum_singleton, HeckeCosetModule.single_apply, ite_eq_left_iff.mpr fun h =>
      absurd rfl h]
    exact congrArg (c * ·) (congrFun (heckeActionSingle_congr (HeckeCoset.mk_rep D₀) W.1) g)
/-- Evaluation of the fundamental Hecke operator `T_r` on a right-`K₀`-invariant function. -/
theorem heckeAction_fundamentalHecke_apply {n : ℕ} (π : Fˣ) (r : ℕ)
    (W : rightKInvariantSubmodule F n) (g : GL (Fin n) F) :
    (heckeAction (fundamentalHeckeElem F π r) W).1 g =
      ∑ z ∈ smulOrbit (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π (fundamentalCoweight n r).val, Submonoid.mem_top _⟩ 1,
        W.1 (g * (z.rep : GL (Fin n) F)) := by
  rw [fundamentalHeckeElem_def, heckeAction_single_apply, one_mul, heckeActionSingle_apply]
/-- Evaluation of the central-inverse Hecke operator `T_n⁻¹` on a right-`K₀`-invariant function. -/
theorem heckeAction_centralInvHecke_apply {n : ℕ} (π : Fˣ) (W : rightKInvariantSubmodule F n)
    (g : GL (Fin n) F) :
    (heckeAction (centralInvHeckeElem F π) W).1 g =
      W.1 (g * cartanDiag π (ofAdd fun _ : Fin n => (-1 : ℤ))) := by
  rw [centralInvHeckeElem_def, heckeAction_single_apply, one_mul, heckeActionSingle_apply]
  let K₀ := GLInt n F; let c := cartanDiag π (ofAdd fun _ : Fin n => (-1 : ℤ))
  have hc_comm : ∀ x : GL (Fin n) F, c * x = x * c := fun x => Units.ext (Matrix.ext fun i j => by
    simp [c, Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm])
  have horbit : smulOrbit K₀ (topEl c) 1 = {HeckeCoset.mk ⊥ K₀ (topEl c)} := by
    ext z; rw [Finset.mem_singleton]; refine ⟨fun hz => ?_, by
      rintro rfl; rw [mk_bot_mem_smulOrbit_iff]; change (1 : GL (Fin n) F)⁻¹ * c ∈ _
      rw [inv_one, one_mul]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1, K₀.one_mem, 1, K₀.one_mem, by group⟩⟩
    rw [← HeckeCoset.mk_rep z] at hz ⊢; rw [mk_bot_mem_smulOrbit_iff] at hz; rw [mk_bot_eq_mk_bot]
    obtain ⟨k₁, hk₁, k₂, hk₂, hzeq⟩ := DoubleCoset.mem_doubleCoset.mp (by simpa using hz)
    change ((z.rep : GL (Fin n) F))⁻¹ * c ∈ K₀
    rw [hzeq, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_assoc, mul_assoc, ← hc_comm k₁⁻¹,
      ← mul_assoc c⁻¹, inv_mul_cancel, one_mul]
    exact K₀.mul_mem (K₀.inv_mem hk₂) (K₀.inv_mem hk₁)
  rw [horbit, Finset.sum_singleton]; exact heckeActionSingle_right_eq W.2 _ c g rfl
/-- The spherical Hecke action preserves `IsSphericalWhittaker`. -/
theorem isSphericalWhittaker_heckeAction {n : ℕ}
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
    {ψ : AddChar F ℂ} {W : rightKInvariantSubmodule F n} (hW : IsSphericalWhittaker ψ W.1) :
    IsSphericalWhittaker ψ (heckeAction T W).1 :=
  ⟨fun u g => by
    rw [heckeAction_apply_sum, heckeAction_apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [(isSphericalWhittaker_heckeActionSingle (D.rep : GL (Fin n) F) hW).1 u g]; ring,
   (heckeAction T W).2⟩
private lemma cartanDiag_conj_fundamentalCosetUnipotent_superdiag_mem_int {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (lam : DominantCoweight n) (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) :
    let u := (fundamentalCosetUnipotent F S c : GL (Fin n) F)
    let u' : GL (Fin n) F := cartanDiag π lam.val * u * (cartanDiag π lam.val)⁻¹
    u' ∈ TauCeti.upperUnitriangularGroup (Fin n) F ∧
      AutomorphicForm.superdiagSum (u' : Mat n F) ∈ 𝒪[F] := by
  intro u u'
  have hentry : ∀ i j : Fin n, (u' : Mat n F) i j =
      (π : F) ^ (toAdd lam.val i - toAdd lam.val j) * (u : Mat n F) i j := fun i j => by
    simp only [u', Units.val_mul, cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_mul,
      Matrix.mul_diagonal, toAdd_inv, Pi.neg_apply, sub_eq_add_neg, zpow_add₀ π.ne_zero]; ring
  refine ⟨TauCeti.UpperUnitriangularGroup.mem_iff.mpr ((Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun i j hij => by
      rw [hentry,
        TauCeti.UpperUnitriangularGroup.isUpperTriangular (fundamentalCosetUnipotent F S c) hij,
        mul_zero],
     fun i => by
      rw [hentry, sub_self, zpow_zero, one_mul,
        TauCeti.UpperUnitriangularGroup.apply_diag (fundamentalCosetUnipotent F S c)]⟩), ?_⟩
  rw [AutomorphicForm.superdiagSum_def]
  refine sum_mem fun i _ => sum_mem fun j hj => ?_
  have hlt : i < j := Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
  rw [hentry]
  refine mul_mem (zpow_uniformizer_mem_int hπ (sub_nonneg.mpr (lam.antitone hlt.le))) ?_
  rw [coe_fundamentalCosetUnipotent_apply]
  split_ifs <;> [exact one_mem _; exact (residueSection F _).2; exact zero_mem _]
/-- Fundamental Hecke recursion (Dual Pieri) for spherical Whittaker functions. -/
theorem heckeAction_fundamentalHecke_cartanDiag {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    {W : rightKInvariantSubmodule F n} (hW : IsSphericalWhittaker ψ W.1)
    (lam : DominantCoweight n) :
    (heckeAction (fundamentalHeckeElem F π r) W).1 (cartanDiag π lam.val) =
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S => Antitone (toAdd (addIndicatorCoweight lam.val S)))),
        ((Nat.card 𝓀[F] : ℂ) ^ (invCount S)) *
          W.1 (cartanDiag π (addIndicatorCoweight lam.val S)) := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; let e := fundamentalCosetEquiv hr hπ
  rw [heckeAction_fundamentalHecke_apply, ← Finset.sum_attach (smulOrbit (GLInt n F)
    ⟨cartanDiag π (fundamentalCoweight n r).val, Submonoid.mem_top _⟩ 1)]
  change ∑ z : {z // z ∈ smulOrbit (GLInt n F)
      ⟨cartanDiag π (fundamentalCoweight n r).val, Submonoid.mem_top _⟩ 1},
      W.1 (cartanDiag π lam.val * (z.1.rep : GL (Fin n) F)) = _
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sigma]
  have hterm : ∀ (S : {S : Finset (Fin n) // S.card = r}) (c : invPairs S.1 → 𝓀[F]),
      W.1 (cartanDiag π lam.val * ((e ⟨S, c⟩).1.rep : GL (Fin n) F)) =
        W.1 (cartanDiag π (addIndicatorCoweight lam.val S.1)) := fun S c => by
    rw [heckeActionSingle_right_eq W.2 (e ⟨S, c⟩).1 (fundamentalCosetRep π S.1 c)
      (cartanDiag π lam.val) (fundamentalCosetEquiv_apply hr hπ ⟨S, c⟩), fundamentalCosetRep_def]
    obtain ⟨hu', hsup⟩ := cartanDiag_conj_fundamentalCosetUnipotent_superdiag_mem_int hπ lam S.1 c
    let u' : UNG n F := ⟨cartanDiag π lam.val *
      (fundamentalCosetUnipotent F S.1 c : GL (Fin n) F) * (cartanDiag π lam.val)⁻¹, hu'⟩
    rw [show cartanDiag π lam.val * ((fundamentalCosetUnipotent F S.1 c : GL (Fin n) F) *
        cartanDiag π (indicatorCoweight S.1)) =
        (u' : GL (Fin n) F) * cartanDiag π (addIndicatorCoweight lam.val S.1) by
          rw [addIndicatorCoweight_eq_mul, cartanDiag_mul]; simp only [u']; group,
      hW.1 u', genericUnipotentChar_apply, (isUnramifiedAddChar_iff.mp hψ).1 _ hsup, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Nat.card_eq_fintype_card, ← invCount_def, nsmul_eq_mul, Nat.cast_pow]
  rw [show (∑ S : {S : Finset (Fin n) // S.card = r},
      ((Fintype.card 𝓀[F] : ℂ) ^ invCount S.1) *
        W.1 (cartanDiag π (addIndicatorCoweight lam.val S.1))) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ((Fintype.card 𝓀[F] : ℂ) ^ invCount S) *
          W.1 (cartanDiag π (addIndicatorCoweight lam.val S)) from
    Finset.sum_bij (fun S _ => S.1)
      (fun S _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)]
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_
  simp only [Finset.mem_filter, hS, true_and] at hnot
  rw [sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hπ hψ hW hnot, mul_zero]
private lemma casselmanShalika_of_heckeEigen_unnormalized {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    (α : Fin n → ℂˣ) {W : rightKInvariantSubmodule F n} (hW : IsSphericalWhittaker ψ W.1)
    (heigen : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ lam : DominantCoweight n,
      (heckeAction (fundamentalHeckeElem F π r) W).1 (cartanDiag π lam.val) =
        glSatakeChar F α (fundamentalHeckeElem F π r) * W.1 (cartanDiag π lam.val)) :
    ∀ lam : DominantCoweight n, W.1 (cartanDiag π lam.val) =
        W.1 1 * (modularHalfChar F n lam.val : ℂ) * laurentSchurEval α lam := by
  let f : DominantCoweight n → ℂ := fun lam =>
    (((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) * W.1 (cartanDiag π lam.val)
  have hfpieri : ∀ (lam : DominantCoweight n) (r : ℕ), 1 ≤ r → r ≤ n →
      MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * f lam =
        ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
            (fun S => Antitone (toAdd (addIndicatorCoweight lam.val S)))).attach,
          f ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩ := by
    intro lam r hr1 hrn; let sq : ℂ := (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))
    apply mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr Nat.card_pos)).ne') : sq ≠ 0)
    have hrec := heigen r hr1 hrn lam
    rw [heckeAction_fundamentalHecke_cartanDiag hrn hπ hψ hW lam,
      satakeChar_fundamentalHecke α hrn hπ] at hrec
    have hmul := congrArg ((((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) * ·) hrec
    rw [show (((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) *
        (sq * MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
          W.1 (cartanDiag π lam.val)) =
        sq * (MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * f lam) by
      dsimp only [f]; ring] at hmul
    rw [← hmul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hScard : S.1.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
    have hcancel := card_pow_mul_modularHalfChar_indicatorCoweight F S.1; rw [hScard] at hcancel
    have hmod : (((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) =
        (modularHalfChar F n (indicatorCoweight S.1) : ℂ) *
          (((modularHalfChar F n (addIndicatorCoweight lam.val S.1))⁻¹ : ℂˣ) : ℂ) := by
      rw [addIndicatorCoweight_eq_mul, map_mul, mul_inv, Units.val_mul]
      calc (((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ)
          = ((modularHalfChar F n (indicatorCoweight S.1) *
              (modularHalfChar F n (indicatorCoweight S.1))⁻¹ : ℂˣ) : ℂ) *
            (((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) := by
              rw [mul_inv_cancel, Units.val_one, one_mul]
        _ = _ := by rw [Units.val_mul]; ring
    calc (((modularHalfChar F n lam.val)⁻¹ : ℂˣ) : ℂ) *
            ((Nat.card 𝓀[F] : ℂ) ^ invCount S.1 *
              W.1 (cartanDiag π (addIndicatorCoweight lam.val S.1)))
        = ((Nat.card 𝓀[F] : ℂ) ^ invCount S.1 *
            (modularHalfChar F n (indicatorCoweight S.1) : ℂ)) *
          f ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩ := by
            dsimp only [f]; rw [hmod]; ring
      _ = sq * f ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩ := by rw [hcancel]
  let g : DominantCoweight n → ℂ := fun lam => f lam + (1 - W.1 1) * laurentSchurEval α lam
  have hgpieri : ∀ (lam : DominantCoweight n) (r : ℕ), 1 ≤ r → r ≤ n →
      MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) * g lam =
        ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
            (fun S => Antitone (toAdd (addIndicatorCoweight lam.val S)))).attach,
          g ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩ :=
            fun lam r hr1 hrn => by
    dsimp only [g]
    rw [mul_add, hfpieri lam r hr1 hrn, ← mul_assoc, mul_comm _ (1 - W.1 1), mul_assoc,
      esymm_mul_laurentSchurEval α lam r, Finset.mul_sum, ← Finset.sum_add_distrib]
  intro lam
  have hflam : f lam = W.1 1 * laurentSchurEval α lam := by
    have hglam := eq_laurentSchurEval_of_dualPieri α g (by simp [g, f, cartanDiag_one]) hgpieri lam
    dsimp only [g] at hglam; linear_combination hglam
  have hmul := congrArg ((modularHalfChar F n lam.val : ℂ) * ·) hflam
  rw [show (modularHalfChar F n lam.val : ℂ) * f lam = W.1 (cartanDiag π lam.val) by
    dsimp only [f]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]] at hmul
  rw [hmul]; ring
/-- Casselman–Shalika Uniqueness and Evaluation Theorem: any normalized (`W(1) = 1`) spherical
Whittaker eigenfunction of `T_1, …, T_n` satisfies `W(π^λ) = δ_B^{1/2}(λ) · s_λ(α)`. -/
theorem casselmanShalika_of_heckeEigen {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin n → ℂˣ)
    {W : rightKInvariantSubmodule F n} (hW : IsSphericalWhittaker ψ W.1) (h1 : W.1 1 = 1)
    (heigen : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ lam : DominantCoweight n,
      (heckeAction (fundamentalHeckeElem F π r) W).1 (cartanDiag π lam.val) =
        glSatakeChar F α (fundamentalHeckeElem F π r) * W.1 (cartanDiag π lam.val)) :
    ∀ lam : DominantCoweight n,
      W.1 (cartanDiag π lam.val) = (modularHalfChar F n lam.val : ℂ) * laurentSchurEval α lam :=
  fun lam => by
    have h := casselmanShalika_of_heckeEigen_unnormalized hπ hψ α hW heigen lam
    rwa [h1, one_mul] at h
end LocalFieldHecke
end HeckeActionAndDualPieri

/-! ### 4. Unramified Principal Series, Spherical Vector, and Whittaker Functional Bridge -/
section PrincipalSeriesBridge
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- `GL_n(𝒪[F])` is an open subgroup of `GL_n(F)`. -/
theorem isOpen_integralSubgroup (n : ℕ) :
    IsOpen (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) :=
  Matrix.GeneralLinearGroup.isOpen_integralSubgroup n
/-- `GL_n(𝒪[F])` packaged as an `OpenSubgroup (GL (Fin n) F)`. -/
noncomputable def integralOpenSubgroup (n : ℕ) : OpenSubgroup (GL (Fin n) F) :=
  Matrix.GeneralLinearGroup.integralOpenSubgroup F n
/-- One-dimensional coweight representation `χ_α : ℤⁿ → GL(ℂ)` attached to `α : Fin n → ℂˣ`. -/
def satakeCoweightRep {n : ℕ} (α : Fin n → ℂˣ) :
    Representation ℂ (Multiplicative (Fin n → ℤ)) ℂ where
  toFun μ := (satakeCoweightChar α μ : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [map_mul, Units.val_mul, mul_comm]
/-- Evaluation of `satakeCoweightRep`. -/
@[simp, grind =] theorem satakeCoweightRep_apply {n : ℕ} (α : Fin n → ℂˣ)
    (μ : Multiplicative (Fin n → ℤ)) (z : ℂ) :
    satakeCoweightRep α μ z = (satakeCoweightChar α μ : ℂ) * z := by rfl
/-- Underlying submodule of the normalized smooth unramified principal series `I(χ_α)`. -/
noncomputable def unramifiedPrincipalSeriesSubmodule (n : ℕ) (α : Fin n → ℂˣ) :
    Submodule ℂ (GL (Fin n) F → ℂ) :=
  Representation.smoothParabolicIndSubmodule (TauCeti.upperTriangularGroup (Fin n) F)
    (coweightHom F n) (modularHalfChar F n) (satakeCoweightRep α)
/-- Normalized smooth unramified principal series representation `I(χ_α)` of `GL_n(F)`. -/
noncomputable def unramifiedPrincipalSeries (n : ℕ) (α : Fin n → ℂˣ) :
    Representation ℂ (GL (Fin n) F) (unramifiedPrincipalSeriesSubmodule F n α) :=
  Representation.smoothParabolicInd (TauCeti.upperTriangularGroup (Fin n) F)
    (coweightHom F n) (modularHalfChar F n) (satakeCoweightRep α)
/-- Definitional identity for `unramifiedPrincipalSeriesSubmodule`. -/
theorem unramifiedPrincipalSeriesSubmodule_def (n : ℕ) (α : Fin n → ℂˣ) :
    unramifiedPrincipalSeriesSubmodule F n α =
      Representation.smoothParabolicIndSubmodule (TauCeti.upperTriangularGroup (Fin n) F)
        (coweightHom F n) (modularHalfChar F n) (satakeCoweightRep α) := by rfl
/-- Membership characterization for `unramifiedPrincipalSeriesSubmodule`. -/
theorem mem_unramifiedPrincipalSeriesSubmodule_iff {n : ℕ} {α : Fin n → ℂˣ}
    {f : GL (Fin n) F → ℂ} :
    f ∈ unramifiedPrincipalSeriesSubmodule F n α ↔
      (∀ (p : TauCeti.upperTriangularGroup (Fin n) F) (g : GL (Fin n) F),
        f ((p : GL (Fin n) F) * g) = (modularHalfChar F n (coweightHom F n p) : ℂ) *
          (satakeCoweightChar α (coweightHom F n p) : ℂ) * f g) ∧
      ∃ K : OpenSubgroup (GL (Fin n) F), ∀ k ∈ K, ∀ g : GL (Fin n) F, f (g * k) = f g := by
  change f ∈ Representation.smoothParabolicIndSubmodule _ _ _ _ ↔ _
  rw [Representation.mem_smoothParabolicIndSubmodule_iff]
  simp [satakeCoweightRep_apply, Units.smul_def, mul_assoc]
/-- Pointwise right-translation formula for `unramifiedPrincipalSeries`. -/
@[simp] theorem coe_unramifiedPrincipalSeries_apply {n : ℕ} {α : Fin n → ℂˣ}
    (g₀ : GL (Fin n) F) (f : unramifiedPrincipalSeriesSubmodule F n α) (g : GL (Fin n) F) :
    (unramifiedPrincipalSeries F n α g₀ f : GL (Fin n) F → ℂ) g = f.1 (g * g₀) := by rfl
/-- The canonical normalized `K₀`-fixed spherical vector `f₀ ∈ I(χ_α)`. -/
noncomputable def sphericalVector (n : ℕ) (α : Fin n → ℂˣ) :
    unramifiedPrincipalSeriesSubmodule F n α :=
  ⟨fun g =>
    let μ := iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)
    (modularHalfChar F n μ : ℂ) * (satakeCoweightChar α μ : ℂ),
   ⟨fun p g => by
      simp only [satakeCoweightRep_apply, Units.smul_def, smul_eq_mul]
      rw [HeckeCosetModule.iwasawaWeight_mk_left_mul (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) p g, map_mul, map_mul,
        Units.val_mul, Units.val_mul]; ring,
    integralOpenSubgroup F n, fun k hk g => by
      dsimp only
      have hk' := (Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n k).mp hk
      have heq : HeckeCoset.mk ⊥ (GLInt n F) (topEl (g * k)) =
          HeckeCoset.mk ⊥ (GLInt n F) (topEl g) := by
        rw [mk_bot_eq_mk_bot]; change (g * k)⁻¹ * g ∈ GLInt n F
        rw [show (g * k)⁻¹ * g = k⁻¹ by group]; exact (GLInt n F).inv_mem hk'
      rw [heq]⟩⟩
/-- Pointwise evaluation of `sphericalVector`. -/
theorem sphericalVector_apply (n : ℕ) (α : Fin n → ℂˣ) (g : GL (Fin n) F) :
    (sphericalVector F n α).1 g =
      (modularHalfChar F n (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
        (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)) : ℂ) *
      (satakeCoweightChar α (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
        (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)) : ℂ) := by rfl
/-- Normalization `f₀(1) = 1`. -/
@[simp] theorem sphericalVector_one (n : ℕ) (α : Fin n → ℂˣ) : (sphericalVector F n α).1 1 = 1 := by
  rw [sphericalVector_apply, ← HeckeCoset.one_bot_def,
    HeckeCosetModule.iwasawaWeight_one (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n)]; simp
/-- Right `K₀`-invariance of `sphericalVector`. -/
theorem sphericalVector_mul_integral (n : ℕ) (α : Fin n → ℂˣ) (g : GL (Fin n) F)
    {k : GL (Fin n) F} (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    (sphericalVector F n α).1 (g * k) = (sphericalVector F n α).1 g := by
  simp only [sphericalVector_apply]
  have heq : HeckeCoset.mk ⊥ (GLInt n F) (topEl (g * k)) =
      HeckeCoset.mk ⊥ (GLInt n F) (topEl g) := by
    rw [mk_bot_eq_mk_bot]; change (g * k)⁻¹ * g ∈ GLInt n F
    rw [show (g * k)⁻¹ * g = k⁻¹ by group]; exact (GLInt n F).inv_mem hk
  rw [heq]
/-- Left `B_n(F)`-equivariance of `sphericalVector`. -/
theorem sphericalVector_upperTriangular_mul (n : ℕ) (α : Fin n → ℂˣ)
    (b : TauCeti.upperTriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    (sphericalVector F n α).1 ((b : GL (Fin n) F) * g) =
      (modularHalfChar F n (coweightHom F n b) : ℂ) *
        (satakeCoweightChar α (coweightHom F n b) : ℂ) * (sphericalVector F n α).1 g := by
  simpa [satakeCoweightRep_apply, Units.smul_def, mul_assoc] using (sphericalVector F n α).2.1 b g
/-- `sphericalVector` belongs to `rightKInvariantSubmodule`. -/
theorem sphericalVector_mem_rightKInvariant (n : ℕ) (α : Fin n → ℂˣ) :
    (sphericalVector F n α).1 ∈ rightKInvariantSubmodule F n :=
  fun g _ hk => sphericalVector_mul_integral F n α g hk
/-- Spherical Hecke eigenvalue theorem for `sphericalVector`: `T · f₀ = χ_α(T) · f₀` for all `T`. -/
theorem heckeAction_sphericalVector {n : ℕ} (α : Fin n → ℂˣ)
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    heckeAction T ⟨(sphericalVector F n α).1, sphericalVector_mem_rightKInvariant F n α⟩ =
      glSatakeChar F α T •
        ⟨(sphericalVector F n α).1, sphericalVector_mem_rightKInvariant F n α⟩ := by
  let f₀ : rightKInvariantSubmodule F n :=
    ⟨(sphericalVector F n α).1, sphericalVector_mem_rightKInvariant F n α⟩
  change heckeAction T f₀ = glSatakeChar F α T • f₀
  induction T using HeckeCosetModule.induction_linear with
  | h0 => rw [heckeAction_zero, map_zero, zero_smul]
  | hadd T₁ T₂ h₁ h₂ => rw [heckeAction_add, h₁, h₂, map_add, add_smul]
  | hsingle D c =>
    ext g; obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F n g
    rw [(heckeAction _ f₀).2 b k hk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      f₀.2 b k hk, ← HeckeCoset.mk_rep D, heckeAction_single_apply, heckeActionSingle_apply,
      glSatakeChar_apply, glSatakeTransform_def, HeckeCosetModule.satakeTransform_single_smulOrbit,
      map_smul, smul_eq_mul, map_sum]
    have hb1 : f₀.1 b = (modularHalfChar F n (coweightHom F n ⟨b, hb⟩) : ℂ) *
        (satakeCoweightChar α (coweightHom F n ⟨b, hb⟩) : ℂ) := by
      have h := sphericalVector_upperTriangular_mul F n α ⟨b, hb⟩ 1
      rwa [mul_one, sphericalVector_one, mul_one] at h
    have hleft : ∀ z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (GLInt n F),
        f₀.1 (b * (z.rep : GL (Fin n) F)) =
          (modularHalfChar F n (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) : ℂ)
            * (satakeCoweightChar α (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z)
              : ℂ) * f₀.1 b := fun z => by
      change (sphericalVector F n α).1 ((⟨b, hb⟩ : UTG n F) * (z.rep : GL (Fin n) F)) = _
      rw [sphericalVector_upperTriangular_mul, ← hb1]
      have hz : (sphericalVector F n α).1 (z.rep : GL (Fin n) F) =
          (modularHalfChar F n (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) : ℂ) *
          (satakeCoweightChar α (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z)
            : ℂ) := by rw [sphericalVector_apply, HeckeCoset.mk_rep z]
      rw [hz]; ring
    simp_rw [hleft, ← Finset.sum_mul]; rw [mul_assoc]; congr 2
    exact Finset.sum_congr rfl fun _ _ => by simp [MonoidAlgebra.lift_single]
variable {F}
/-- A `ψ`-Whittaker functional on `I(χ_α)` is a `(U_n(F), ψ_U)`-equivariant linear functional. -/
def IsWhittakerFunctional {n : ℕ} (ψ : AddChar F ℂ) (α : Fin n → ℂˣ)
    (Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ) : Prop :=
  ∀ (u : TauCeti.upperUnitriangularGroup (Fin n) F)
    (f : unramifiedPrincipalSeriesSubmodule F n α),
    Λ (unramifiedPrincipalSeries F n α (u : GL (Fin n) F) f) = genericUnipotentChar n ψ u * Λ f
/-- Equivalence characterization of `IsWhittakerFunctional`. -/
@[grind =] theorem isWhittakerFunctional_iff {n : ℕ} {ψ : AddChar F ℂ} {α : Fin n → ℂˣ}
    {Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ} : IsWhittakerFunctional ψ α Λ ↔
      ∀ (u : TauCeti.upperUnitriangularGroup (Fin n) F)
        (f : unramifiedPrincipalSeriesSubmodule F n α),
        Λ (unramifiedPrincipalSeries F n α (u : GL (Fin n) F) f) =
          genericUnipotentChar n ψ u * Λ f := Iff.rfl
/-- Matrix coefficient `g ↦ Λ(π(g) f₀)` attached to a linear functional `Λ` on `I(χ_α)`. -/
noncomputable def whittakerOfFunctional {n : ℕ} {α : Fin n → ℂˣ}
    (Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ) (g : GL (Fin n) F) : ℂ :=
  Λ (unramifiedPrincipalSeries F n α g (sphericalVector F n α))
/-- Evaluation of `whittakerOfFunctional`. -/
@[simp] theorem whittakerOfFunctional_apply {n : ℕ} {α : Fin n → ℂˣ}
    (Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ) (g : GL (Fin n) F) :
    whittakerOfFunctional Λ g = Λ (unramifiedPrincipalSeries F n α g (sphericalVector F n α)) := by
  rfl
/-- `whittakerOfFunctional Λ` is right-`K₀`-invariant for every linear functional `Λ`. -/
theorem whittakerOfFunctional_mem_rightKInvariant {n : ℕ} {α : Fin n → ℂˣ}
    (Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ) :
    whittakerOfFunctional Λ ∈ rightKInvariantSubmodule F n := fun g k hk => by
  simp only [whittakerOfFunctional_apply, map_mul, mul_apply_eq_comp]
  congr 2; exact Subtype.ext (funext fun x => sphericalVector_mul_integral F n α x hk)
/-- For any `ψ`-Whittaker functional `Λ`, `whittakerOfFunctional Λ` is a spherical Whittaker
function. -/
theorem isSphericalWhittaker_whittakerOfFunctional {n : ℕ} {ψ : AddChar F ℂ} {α : Fin n → ℂˣ}
    {Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ}
    (hΛ : IsWhittakerFunctional ψ α Λ) : IsSphericalWhittaker ψ (whittakerOfFunctional Λ) :=
  ⟨fun u g => by simp only [whittakerOfFunctional_apply, map_mul, mul_apply_eq_comp, hΛ u],
   whittakerOfFunctional_mem_rightKInvariant Λ⟩
/-- For every `Λ` and every `T ∈ 𝕋(GL_n(F), K₀)`, `T · W_Λ = χ_α(T) · W_Λ`. -/
theorem heckeAction_whittakerOfFunctional {n : ℕ} {α : Fin n → ℂˣ}
    (Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ)
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    heckeAction T ⟨whittakerOfFunctional Λ, whittakerOfFunctional_mem_rightKInvariant Λ⟩ =
      glSatakeChar F α T •
        ⟨whittakerOfFunctional Λ, whittakerOfFunctional_mem_rightKInvariant Λ⟩ := by
  let W : rightKInvariantSubmodule F n :=
    ⟨whittakerOfFunctional Λ, whittakerOfFunctional_mem_rightKInvariant Λ⟩
  change heckeAction T W = glSatakeChar F α T • W
  induction T using HeckeCosetModule.induction_linear with
  | h0 => rw [heckeAction_zero, map_zero, zero_smul]
  | hadd T₁ T₂ h₁ h₂ => rw [heckeAction_add, h₁, h₂, map_add, add_smul]
  | hsingle D c =>
    ext g
    rw [← HeckeCoset.mk_rep D, heckeAction_single_apply, heckeActionSingle_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    let orb := smulOrbit (GLInt n F) D.rep 1
    let gvec : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (GLInt n F) →
        unramifiedPrincipalSeriesSubmodule F n α :=
      fun z => unramifiedPrincipalSeries F n α (z.rep : GL (Fin n) F) (sphericalVector F n α)
    let v : unramifiedPrincipalSeriesSubmodule F n α := c • ∑ z ∈ orb, gvec z
    have hv_eq : v = glSatakeChar F α (HeckeCosetModule.single ℂ
        (HeckeCoset.mk (GLInt n F) (GLInt n F) D.rep) c) • sphericalVector F n α := by
      have hf := congrArg (fun x : rightKInvariantSubmodule F n => x.1)
        (heckeAction_sphericalVector F α (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (GLInt n F) (GLInt n F) D.rep) c))
      ext x; have hfx := congrFun hf x
      rw [heckeAction_single_apply, heckeActionSingle_apply] at hfx
      have hsum : (∑ z ∈ orb, gvec z).1 x =
          ∑ z ∈ orb, (sphericalVector F n α).1 (x * (z.rep : GL (Fin n) F)) := by
        induction orb using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Submodule.coe_add, Pi.add_apply, ih, Finset.sum_cons]; rfl
      change c * (∑ z ∈ orb, gvec z).1 x = _; rw [hsum, hfx]; rfl
    calc c * ∑ z ∈ orb, W.1 (g * (z.rep : GL (Fin n) F))
        = Λ (unramifiedPrincipalSeries F n α g v) := by
          simp only [v, gvec, map_smul, map_sum, smul_eq_mul, W, whittakerOfFunctional_apply,
            map_mul, mul_apply_eq_comp]
      _ = glSatakeChar F α (HeckeCosetModule.single ℂ
            (HeckeCoset.mk (GLInt n F) (GLInt n F) D.rep) c) * W.1 g := by
          rw [hv_eq, map_smul, map_smul, smul_eq_mul]; rfl
/-- Casselman–Shalika Formula for Whittaker Functionals on `I(χ_α)`. -/
theorem casselmanShalika_of_whittakerFunctional {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α : Fin n → ℂˣ}
    {Λ : unramifiedPrincipalSeriesSubmodule F n α →ₗ[ℂ] ℂ}
    (hΛ : IsWhittakerFunctional ψ α Λ) :
    (∀ lam : DominantCoweight n,
      whittakerOfFunctional Λ (cartanDiag π lam.val) =
        Λ (sphericalVector F n α) * (modularHalfChar F n lam.val : ℂ) * laurentSchurEval α lam) ∧
    (∀ μ : Multiplicative (Fin n → ℤ), ¬ Antitone (toAdd μ) →
      whittakerOfFunctional Λ (cartanDiag π μ) = 0) := by
  have hW := isSphericalWhittaker_whittakerOfFunctional hΛ
  refine ⟨fun lam => ?_,
    fun _ hnd => sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hπ hψ hW hnd⟩
  have hmain := casselmanShalika_of_heckeEigen_unnormalized hπ hψ α hW
    (fun r _ _ ν => by rw [heckeAction_whittakerOfFunctional]; rfl) lam
  simpa [whittakerOfFunctional_apply] using hmain
end PrincipalSeriesBridge

/-! ### 5. Canonical Normalized Unramified Whittaker Function and Explicit Witnesses -/
section CanonicalUnramifiedWhittaker
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
private lemma diagGL_mem_integral_of_val_zero {n : ℕ} (u : Fin n → Fˣ)
    (hu : ∀ i, (normalizedValuation F (u i)).toAdd = 0) : TauCeti.diagGL u ∈ GLInt n F := by
  have hdiag : ∀ v : Fin n → Fˣ, (∀ i, (normalizedValuation F (v i)).toAdd = 0) →
      ∀ i j, (TauCeti.diagGL v : Mat n F) i j ∈ 𝒪[F] := fun v hv i j => by
    rw [TauCeti.diagGL_coe, Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, hv i]
    · exact zero_mem _
  exact mem_integralSubgroup_iff.mpr ⟨hdiag u hu, by
    rw [show (TauCeti.diagGL u)⁻¹ = TauCeti.diagGL (fun k => (u k)⁻¹) from
      (map_inv TauCeti.diagGL u).symm]
    exact hdiag _ fun i => by rw [map_inv, toAdd_inv, hu i, neg_zero]⟩
/-- Iwasawa factorization `g = u * π^μ * k` with `u ∈ U_n(F)` and `k ∈ GL_n(𝒪[F])`. -/
theorem exists_iwasawa_unipotent_cartanDiag {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (g : GL (Fin n) F) : ∃ (u : TauCeti.upperUnitriangularGroup (Fin n) F)
      (μ : Multiplicative (Fin n → ℤ)) (k : GL (Fin n) F),
      k ∈ integralSubgroup (Fin n) 𝒪[F] ∧ g = (u : GL (Fin n) F) * cartanDiag π μ * k := by
  obtain ⟨b, hb, k₁, hk₁, rfl⟩ := exists_iwasawa_upper F n g
  let bB : UTG n F := ⟨b, hb⟩; let d : Fin n → Fˣ := diag bB
  let Dinv : GL (Fin n) F := (TauCeti.diagGL d)⁻¹
  have hDinv_tri : Dinv ∈ UTG n F := Subgroup.inv_mem _ (by
    rw [← coe_diagonalHom d]; exact (diagonalHom d).2)
  have hu_mem : b * Dinv ∈ UNG n F := by
    let xB : UTG n F := bB * ⟨Dinv, hDinv_tri⟩; change (xB : GL (Fin n) F) ∈ UNG n F
    rw [← diag_eq_one_iff]; funext i; rw [map_mul, Pi.mul_apply]
    have hdi : diag ⟨Dinv, hDinv_tri⟩ i = (d i)⁻¹ := Units.ext (by
      rw [diag_apply_val]; change (Dinv : Mat n F) i i = _
      rw [show Dinv = TauCeti.diagGL (fun j => (d j)⁻¹) from (map_inv TauCeti.diagGL d).symm,
        TauCeti.diagGL_coe, Matrix.diagonal_apply_eq])
    rw [hdi]; exact mul_inv_cancel (d i)
  let μ : Multiplicative (Fin n → ℤ) := ofAdd fun i => (normalizedValuation F (d i)).toAdd
  let ε : Fin n → Fˣ := fun i => π ^ (-toAdd μ i) * d i
  have hεK : TauCeti.diagGL ε ∈ GLInt n F := diagGL_mem_integral_of_val_zero F ε fun i => by
    simp only [ε, map_mul, toAdd_mul, val_zpow_uniformizer hπ, μ, toAdd_ofAdd, neg_add_cancel]
  have hd_eq : TauCeti.diagGL d = cartanDiag π μ * TauCeti.diagGL ε :=
    Units.ext (Matrix.ext fun i j => by
    simp only [TauCeti.diagGL_coe, Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp only [ε, Units.val_mul, Units.val_zpow_eq_zpow_val, ← mul_assoc,
        ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]
    · rfl)
  refine ⟨⟨b * Dinv, hu_mem⟩, μ, TauCeti.diagGL ε * k₁, (GLInt n F).mul_mem hεK hk₁, ?_⟩
  change b * k₁ = b * Dinv * cartanDiag π μ * (TauCeti.diagGL ε * k₁)
  rw [show b * Dinv * cartanDiag π μ * (TauCeti.diagGL ε * k₁) =
      b * (Dinv * (cartanDiag π μ * TauCeti.diagGL ε)) * k₁ by group,
    ← hd_eq, show Dinv * TauCeti.diagGL d = 1 from inv_mul_cancel _, mul_one]
/-- The canonical normalized unramified Whittaker function `W₀ : GL_n(F) → ℂ`, defined via
`g = u · π^μ · k` by `ψ_U(u) · δ_B^{1/2}(μ) · s_μ(α)` for dominant `μ` and `0` otherwise. -/
noncomputable def unramifiedWhittaker {n : ℕ} (π : Fˣ) (ψ : AddChar F ℂ) (α : Fin n → ℂˣ)
    (g : GL (Fin n) F) : ℂ := by
  classical
  exact if h : ∃ (u : TauCeti.upperUnitriangularGroup (Fin n) F)
      (μ : Multiplicative (Fin n → ℤ)) (k : GL (Fin n) F),
      k ∈ integralSubgroup (Fin n) 𝒪[F] ∧ g = (u : GL (Fin n) F) * cartanDiag π μ * k then
    if hdom : Antitone (toAdd h.choose_spec.choose) then
      genericUnipotentChar n ψ h.choose * (modularHalfChar F n h.choose_spec.choose : ℂ) *
        laurentSchurEval α ⟨h.choose_spec.choose, hdom⟩
    else 0
  else 0
variable {F}
private lemma iwasawaWeight_unipotent_cartanDiag {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (u : UNG n F) (μ : Multiplicative (Fin n → ℤ)) {k : GL (Fin n) F} (hk : k ∈ GLInt n F) :
    iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (GLInt n F) (topEl ((u : GL (Fin n) F) * cartanDiag π μ * k))) = μ := by
  have hd_tri : cartanDiag π μ ∈ UTG n F := TauCeti.UpperTriangularGroup.mem_iff.mpr fun _ _ hij =>
    coe_cartanDiag π μ ▸ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  let uB : UTG n F := ⟨u.1, upperUnitriangularGroup_le_upperTriangularGroup u.2⟩
  let dB : UTG n F := ⟨cartanDiag π μ, hd_tri⟩
  rw [HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (hBK := _)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (Subgroup.mul_mem _ uB.2 dB.2) hk rfl]
  change coweightHom F n (uB * dB) = μ; rw [map_mul]; apply toAdd.injective; ext i
  rw [toAdd_mul, Pi.add_apply, coweightHom_apply, coweightHom_apply,
    show diag uB i = 1 from congrFun ((diag_eq_one_iff (g := uB)).mpr u.2) i,
    map_one, toAdd_one, zero_add,
    show diag dB i = π ^ (toAdd μ i) from Units.ext (by
      rw [diag_apply_val]; change (cartanDiag π μ : Mat n F) i i = _
      rw [coe_cartanDiag, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]),
    val_zpow_uniformizer hπ]
/-- Well-definedness and explicit Iwasawa evaluation of `unramifiedWhittaker`. -/
theorem unramifiedWhittaker_mul_iwasawa {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (α : Fin n → ℂˣ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) (μ : Multiplicative (Fin n → ℤ))
    {k : GL (Fin n) F} (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    unramifiedWhittaker F π ψ α ((u : GL (Fin n) F) * cartanDiag π μ * k) =
      if h : Antitone (toAdd μ) then
        genericUnipotentChar n ψ u * (modularHalfChar F n μ : ℂ) * laurentSchurEval α ⟨μ, h⟩
      else 0 := by
  classical
  have hex : ∃ (u' : UNG n F) (μ' : Multiplicative (Fin n → ℤ)) (k' : GL (Fin n) F),
      k' ∈ GLInt n F ∧ (u : GL (Fin n) F) * cartanDiag π μ * k =
        (u' : GL (Fin n) F) * cartanDiag π μ' * k' := ⟨u, μ, k, hk, rfl⟩
  simp only [unramifiedWhittaker, hex, ↓reduceDIte]
  set u₀ := hex.choose; set μ₀ := hex.choose_spec.choose
  obtain ⟨k₀, hk₀, hgeq⟩ := hex.choose_spec.choose_spec
  have hgeq' : (u : GL (Fin n) F) * cartanDiag π μ * k =
      (u₀ : GL (Fin n) F) * cartanDiag π μ₀ * k₀ := hgeq
  have hμeq : μ₀ = μ := by
    have h1 := iwasawaWeight_unipotent_cartanDiag hπ u μ hk
    have h2 := iwasawaWeight_unipotent_cartanDiag hπ u₀ μ₀ hk₀
    rwa [hgeq', h2] at h1
  rw [hμeq] at hgeq' ⊢
  by_cases hdom : Antitone (toAdd μ)
  · simp only [hdom, ↓reduceDIte]
    have hconjK : (cartanDiag π μ)⁻¹ * ((u : GL (Fin n) F)⁻¹ * (u₀ : GL (Fin n) F)) *
        cartanDiag π μ ∈ GLInt n F := by
      rw [show (cartanDiag π μ)⁻¹ * ((u : GL (Fin n) F)⁻¹ * (u₀ : GL (Fin n) F)) *
          cartanDiag π μ = k * k₀⁻¹ by
        calc (cartanDiag π μ)⁻¹ * ((u : GL (Fin n) F)⁻¹ * (u₀ : GL (Fin n) F)) * cartanDiag π μ
            = ((u : GL (Fin n) F) * cartanDiag π μ)⁻¹ *
                ((u₀ : GL (Fin n) F) * cartanDiag π μ * k₀) * k₀⁻¹ := by group
          _ = ((u : GL (Fin n) F) * cartanDiag π μ)⁻¹ *
                ((u : GL (Fin n) F) * cartanDiag π μ * k) * k₀⁻¹ := by rw [← hgeq']
          _ = k * k₀⁻¹ := by group]
      exact (GLInt n F).mul_mem hk ((GLInt n F).inv_mem hk₀)
    have hsup : AutomorphicForm.superdiagSum (((u⁻¹ * u₀ : UNG n F) : GL (Fin n) F) : Mat n F) ∈
        𝒪[F] := by
      rw [AutomorphicForm.superdiagSum_def]
      refine sum_mem fun i _ => sum_mem fun j hj => ?_
      have hlt : i < j := Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
      have hentry := (mem_integralSubgroup_iff.mp hconjK).1 i j
      simp only [Units.val_mul, cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_mul,
        Matrix.mul_diagonal, toAdd_inv, Pi.neg_apply] at hentry
      have hprod := mul_mem (zpow_uniformizer_mem_int hπ (sub_nonneg.mpr (hdom hlt.le))) hentry
      have hval : (π : F) ^ (toAdd μ i - toAdd μ j) *
          ((π : F) ^ (-toAdd μ i) *
            (((u : GL (Fin n) F)⁻¹ * (u₀ : GL (Fin n) F) : GL (Fin n) F) : Mat n F) i j *
            (π : F) ^ toAdd μ j) =
          (((u⁻¹ * u₀ : UNG n F) : GL (Fin n) F) : Mat n F) i j := by
        rw [show (π : F) ^ (toAdd μ i - toAdd μ j) = (π : F) ^ toAdd μ i * (π : F) ^ (-toAdd μ j)
            by rw [sub_eq_add_neg, zpow_add₀ π.ne_zero]]
        have h1 : (π : F) ^ toAdd μ i * (π : F) ^ (-toAdd μ i) = 1 := by
          rw [← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero]
        have h2 : (π : F) ^ (-toAdd μ j) * (π : F) ^ toAdd μ j = 1 := by
          rw [← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero]
        calc (π : F) ^ toAdd μ i * (π : F) ^ (-toAdd μ j) * _
            = ((π : F) ^ toAdd μ i * (π : F) ^ (-toAdd μ i)) *
              ((π : F) ^ (-toAdd μ j) * (π : F) ^ toAdd μ j) *
              (((u : GL (Fin n) F)⁻¹ * (u₀ : GL (Fin n) F) : GL (Fin n) F) : Mat n F) i j := by ring
          _ = (((u⁻¹ * u₀ : UNG n F) : GL (Fin n) F) : Mat n F) i j := by
              rw [h1, h2, one_mul, one_mul]; rfl
      rw [← Units.val_mul] at hprod; rwa [hval] at hprod
    have hchar : genericUnipotentChar n ψ u₀ = genericUnipotentChar n ψ u := by
      have h1 : genericUnipotentChar n ψ (u⁻¹ * u₀) = 1 := hψ _ hsup
      rw [← mul_one (genericUnipotentChar n ψ u), ← h1, ← map_mul, mul_inv_cancel_left]
    rw [hchar]
  · simp [hdom]
/-- Normalization `W₀(1) = 1`. -/
theorem unramifiedWhittaker_one {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (α : Fin n → ℂˣ) :
    unramifiedWhittaker F π ψ α 1 = 1 := by
  have h := unramifiedWhittaker_mul_iwasawa hπ hψ α 1 1 (GLInt n F).one_mem
  have hanti : Antitone (toAdd (1 : Multiplicative (Fin n → ℤ))) := fun _ _ _ => le_rfl
  simp only [Subgroup.coe_one, cartanDiag_one, mul_one, hanti, ↓reduceDIte, map_one, Units.val_one,
    laurentSchurEval_one] at h
  exact h
/-- Evaluation of `unramifiedWhittaker` on a dominant Cartan element `π^λ`. -/
theorem unramifiedWhittaker_cartanDiag_dominant {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (α : Fin n → ℂˣ)
    (lam : DominantCoweight n) :
    unramifiedWhittaker F π ψ α (cartanDiag π lam.val) =
      (modularHalfChar F n lam.val : ℂ) * laurentSchurEval α lam := by
  have h := unramifiedWhittaker_mul_iwasawa hπ hψ α 1 lam.val (GLInt n F).one_mem
  simp only [Subgroup.coe_one, one_mul, mul_one, map_one, lam.antitone, ↓reduceDIte] at h
  exact h
/-- Vanishing of `unramifiedWhittaker` on non-dominant Cartan elements `π^μ`. -/
theorem unramifiedWhittaker_cartanDiag_not_dominant {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (α : Fin n → ℂˣ) {μ : Multiplicative (Fin n → ℤ)} (hnd : ¬ Antitone (toAdd μ)) :
    unramifiedWhittaker F π ψ α (cartanDiag π μ) = 0 := by
  have h := unramifiedWhittaker_mul_iwasawa hπ hψ α 1 μ (GLInt n F).one_mem
  simp only [Subgroup.coe_one, one_mul, mul_one, hnd, ↓reduceDIte] at h
  exact h
/-- `unramifiedWhittaker` is a spherical Whittaker function. -/
theorem isSphericalWhittaker_unramifiedWhittaker {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (α : Fin n → ℂˣ) :
    IsSphericalWhittaker ψ (unramifiedWhittaker F π ψ α) := by
  refine ⟨fun u g => ?_, fun g k hk => ?_⟩
  · obtain ⟨u₀, μ, k₀, hk₀, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
    rw [show (u : GL (Fin n) F) * ((u₀ : GL (Fin n) F) * cartanDiag π μ * k₀) =
        ((u * u₀ : UNG n F) : GL (Fin n) F) * cartanDiag π μ * k₀ by
          simp only [Subgroup.coe_mul, mul_assoc],
      unramifiedWhittaker_mul_iwasawa hπ hψ α (u * u₀) μ hk₀,
      unramifiedWhittaker_mul_iwasawa hπ hψ α u₀ μ hk₀]
    split_ifs <;> simp [map_mul, mul_assoc]
  · obtain ⟨u₀, μ, k₀, hk₀, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
    rw [mul_assoc, unramifiedWhittaker_mul_iwasawa hπ hψ α u₀ μ ((GLInt n F).mul_mem hk₀ hk),
      unramifiedWhittaker_mul_iwasawa hπ hψ α u₀ μ hk₀]
/-- `unramifiedWhittaker` lies in `rightKInvariantSubmodule`. -/
theorem unramifiedWhittaker_mem_rightKInvariant {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin n → ℂˣ) :
    unramifiedWhittaker F π ψ α ∈ rightKInvariantSubmodule F n :=
  (isSphericalWhittaker_unramifiedWhittaker hπ hψ.1 α).2
/-- `unramifiedWhittaker` is an eigenfunction of each fundamental Hecke operator `T_r` (`r ≤ n`). -/
theorem heckeAction_fundamentalHecke_unramifiedWhittaker {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    (α : Fin n → ℂˣ) :
    heckeAction (fundamentalHeckeElem F π r)
      ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩ =
    glSatakeChar F α (fundamentalHeckeElem F π r) •
      ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩ := by
  let hW := isSphericalWhittaker_unramifiedWhittaker hπ hψ.1 α
  let W : rightKInvariantSubmodule F n :=
    ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩
  let hTW := isSphericalWhittaker_heckeAction (W := W) (fundamentalHeckeElem F π r) hW
  ext g; obtain ⟨u, μ, k, hk, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
  rw [hTW.2 _ k hk, hTW.1 u, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  change _ = _ * unramifiedWhittaker F π ψ α ((u : GL (Fin n) F) * cartanDiag π μ * k)
  rw [hW.2 _ k hk, hW.1 u]
  by_cases hdom : Antitone (toAdd μ)
  · let lam : DominantCoweight n := ⟨μ, hdom⟩
    suffices hcart : (heckeAction (fundamentalHeckeElem F π r) W).1 (cartanDiag π lam.val) =
        glSatakeChar F α (fundamentalHeckeElem F π r) * W.1 (cartanDiag π lam.val) by
      change genericUnipotentChar n ψ u * (heckeAction (fundamentalHeckeElem F π r) W).1
          (cartanDiag π lam.val) =
        glSatakeChar F α (fundamentalHeckeElem F π r) *
          (genericUnipotentChar n ψ u * W.1 (cartanDiag π lam.val)); rw [hcart]; ring
    rw [heckeAction_fundamentalHecke_cartanDiag hr hπ hψ hW lam,
      satakeChar_fundamentalHecke α hr hπ]
    change _ = _ * unramifiedWhittaker F π ψ α (cartanDiag π lam.val)
    rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ.1 α lam,
      show ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))) *
          MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
          ((modularHalfChar F n lam.val : ℂ) * laurentSchurEval α lam) =
        ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))) *
          (modularHalfChar F n lam.val : ℂ) *
          (MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
            laurentSchurEval α lam) by ring,
      esymm_mul_laurentSchurEval α lam r, Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hScard : S.1.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
    have hcancel := card_pow_mul_modularHalfChar_indicatorCoweight F S.1; rw [hScard] at hcancel
    let lamS : DominantCoweight n :=
      ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩
    change (Nat.card 𝓀[F] : ℂ) ^ invCount S.1 *
        unramifiedWhittaker F π ψ α (cartanDiag π lamS.val) = _
    rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ.1 α lamS,
      show (modularHalfChar F n lamS.val : ℂ) =
        (modularHalfChar F n lam.val : ℂ) * (modularHalfChar F n (indicatorCoweight S.1) : ℂ) by
          dsimp only [lamS]; rw [addIndicatorCoweight_eq_mul, map_mul, Units.val_mul],
      ← hcancel]; ring
  · rw [sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hπ hψ hTW hdom,
      sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hπ hψ hW hdom, mul_zero, mul_zero]
/-- `unramifiedWhittaker` is an eigenfunction of `T_n⁻¹` with eigenvalue `∏_i α_i⁻¹`. -/
theorem heckeAction_centralInvHecke_unramifiedWhittaker {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    (α : Fin n → ℂˣ) :
    heckeAction (centralInvHeckeElem F π)
      ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩ =
    glSatakeChar F α (centralInvHeckeElem F π) •
      ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩ := by
  let hW := isSphericalWhittaker_unramifiedWhittaker hπ hψ.1 α
  let W : rightKInvariantSubmodule F n :=
    ⟨unramifiedWhittaker F π ψ α, unramifiedWhittaker_mem_rightKInvariant hπ hψ α⟩
  let hTW := isSphericalWhittaker_heckeAction (W := W) (centralInvHeckeElem F π) hW
  ext g; obtain ⟨u, μ, k, hk, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
  rw [hTW.2 _ k hk, hTW.1 u, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  change _ = _ * unramifiedWhittaker F π ψ α ((u : GL (Fin n) F) * cartanDiag π μ * k)
  rw [hW.2 _ k hk, hW.1 u]
  by_cases hdom : Antitone (toAdd μ)
  · let lam : DominantCoweight n := ⟨μ, hdom⟩
    change genericUnipotentChar n ψ u *
        (heckeAction (centralInvHeckeElem F π) W).1 (cartanDiag π lam.val) =
      glSatakeChar F α (centralInvHeckeElem F π) *
        (genericUnipotentChar n ψ u * unramifiedWhittaker F π ψ α (cartanDiag π lam.val))
    rw [heckeAction_centralInvHecke_apply, ← cartanDiag_mul,
      show lam.val * ofAdd (fun _ : Fin n => (-1 : ℤ)) = (shiftDominant lam (-1)).val from
        toAdd.injective (funext fun i => by simp [toAdd_mul, toAdd_shiftDominant])]
    change genericUnipotentChar n ψ u *
        unramifiedWhittaker F π ψ α (cartanDiag π (shiftDominant lam (-1)).val) = _
    rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ.1 α (shiftDominant lam (-1)),
      unramifiedWhittaker_cartanDiag_dominant hπ hψ.1 α lam,
      laurentSchurEval_shift, satakeChar_centralInvHecke α hπ,
      show (modularHalfChar F n (shiftDominant lam (-1)).val : ℂ) =
          (modularHalfChar F n lam.val : ℂ) by
        rw [modularHalfChar_apply, modularHalfChar_apply]; congr 2
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          simp [toAdd_shiftDominant],
      show (∏ i : Fin n, (((α i) ^ (-1 : ℤ) : ℂˣ) : ℂ)) =
        ∏ i : Fin n, (((α i)⁻¹ : ℂˣ) : ℂ) from Finset.prod_congr rfl fun _ _ => by simp]
    ring
  · rw [sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hπ hψ hTW hdom,
      sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hπ hψ hW hdom, mul_zero, mul_zero]
/-- Regular Weyl-sum form of the Casselman–Shalika formula for injective `α : Fin n → ℂˣ`. -/
theorem unramifiedWhittaker_cartanDiag_eq_weylSum {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) {α : Fin n → ℂˣ}
    (hα : Function.Injective α) (lam : DominantCoweight n) :
    unramifiedWhittaker F π ψ α (cartanDiag π lam.val) =
      (modularHalfChar F n lam.val : ℂ) *
        ∑ w : Equiv.Perm (Fin n),
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            (1 - (α (w j) : ℂ) / (α (w i) : ℂ))⁻¹) *
          ∏ i : Fin n, ((α (w i) ^ (toAdd lam.val i) : ℂˣ) : ℂ) := by
  rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ α lam, laurentSchurEval_eq_weylSum hα lam]
/-- Continuity of `unramifiedWhittaker` in the Satake parameters `α : Fin n → ℂˣ`. -/
theorem continuous_unramifiedWhittaker {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (g : GL (Fin n) F) :
    Continuous (fun α : Fin n → ℂˣ => unramifiedWhittaker F π ψ α g) := by
  obtain ⟨u, μ, k, hk, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
  rw [show (fun α : Fin n → ℂˣ =>
      unramifiedWhittaker F π ψ α ((u : GL (Fin n) F) * cartanDiag π μ * k)) =
      fun α => if h : Antitone (toAdd μ) then
        genericUnipotentChar n ψ u * (modularHalfChar F n μ : ℂ) * laurentSchurEval α ⟨μ, h⟩
      else 0 from funext fun α => unramifiedWhittaker_mul_iwasawa hπ hψ α u μ hk]
  by_cases hdom : Antitone (toAdd μ)
  · simp only [hdom, ↓reduceDIte]; exact continuous_const.mul (continuous_laurentSchurEval ⟨μ,
    hdom⟩)
  · simp only [hdom, ↓reduceDIte]; exact continuous_const

/-! ### 6. Explicit `GL_2` / `GL_3` Formulas and Concrete `ℚ_[2]` Witness -/
private lemma modularHalfChar_fin_two_row (k : ℕ) :
    (modularHalfChar F 2 (rowWeightTwo k).toDominantCoweight.val : ℂ) =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-(k : ℤ)) := by
  rw [modularHalfChar_apply]; congr 1
  have h01 : (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ := by decide
  rw [Fin.sum_univ_two, h01, h1]; simp [rowWeightTwo_val]
/-- Explicit regular `GL_2` Casselman–Shalika formula (`α 0 ≠ α 1`). -/
theorem unramifiedWhittaker_gl2_regular {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) {α : Fin 2 → ℂˣ} (hα : α 0 ≠ α 1)
    (k : ℕ) :
    unramifiedWhittaker F π ψ α (cartanDiag π (rowWeightTwo k).toDominantCoweight.val) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-(k : ℤ))) *
        (((α 0 : ℂ) ^ (k + 1) - (α 1 : ℂ) ^ (k + 1)) / ((α 0 : ℂ) - (α 1 : ℂ))) := by
  rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ α, modularHalfChar_fin_two_row,
    laurentSchurEval_toDominantCoweight,
    nonnegSchurEval_fin_two_row_div (fun h => hα (Units.ext h)) k]
/-- Explicit degenerate `GL_2` Casselman–Shalika formula (`α = ![a, a]`). -/
theorem unramifiedWhittaker_gl2_degenerate {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (a : ℂˣ) (k : ℕ) :
    unramifiedWhittaker F π ψ ![a, a] (cartanDiag π (rowWeightTwo k).toDominantCoweight.val) =
      ((k + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-(k : ℤ))) * (a : ℂ) ^ k := by
  rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ ![a, a], modularHalfChar_fin_two_row,
    laurentSchurEval_toDominantCoweight,
    show (fun i : Fin 2 => ((![a, a] : Fin 2 → ℂˣ) i : ℂ)) = ![(a : ℂ), (a : ℂ)] from
      funext fun i => by fin_cases i <;> rfl,
    nonnegSchurEval_fin_two_row_eq (a : ℂ) k]; ring
/-- Explicit `GL_3` Casselman–Shalika formula at `(2, 1, 0)`. -/
theorem unramifiedWhittaker_gl3_two_one_zero {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (α : Fin 3 → ℂˣ) :
    unramifiedWhittaker F π ψ α (cartanDiag π staircaseWeightThree.toDominantCoweight.val) =
      ((Nat.card 𝓀[F] : ℂ)⁻¹) ^ 2 *
        (((α 0 : ℂ) + (α 1 : ℂ)) * ((α 0 : ℂ) + (α 2 : ℂ)) * ((α 1 : ℂ) + (α 2 : ℂ))) := by
  rw [unramifiedWhittaker_cartanDiag_dominant hπ hψ α, laurentSchurEval_toDominantCoweight,
    nonnegSchurEval_fin_three_two_one_zero]; congr 1
  rw [modularHalfChar_apply]
  have hsum : (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
      (toAdd staircaseWeightThree.toDominantCoweight.val i -
        toAdd staircaseWeightThree.toDominantCoweight.val j)) = 4 := by
    have h0 : (Finset.univ : Finset (Fin 3)).filter ((0 : Fin 3) < ·) = {1, 2} := by decide
    have h1 : (Finset.univ : Finset (Fin 3)).filter ((1 : Fin 3) < ·) = {2} := by decide
    have h2 : (Finset.univ : Finset (Fin 3)).filter ((2 : Fin 3) < ·) = ∅ := by decide
    rw [Fin.sum_univ_three, h0, h1, h2]
    simp [DominantNonnegWeight.toAdd_toDominantCoweight, staircaseWeightThree_val]
  rw [hsum, show (-4 : ℤ) = (2 : ℤ) * (-2 : ℤ) by norm_num, _root_.zpow_mul]
  have hsq : ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 : ℤ)) = (Nat.card 𝓀[F] : ℂ) := by
    rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [hsq, _root_.zpow_neg, zpow_two, mul_inv, pow_two]
end CanonicalUnramifiedWhittaker
/-- Concrete `ℚ_[2]` Casselman–Shalika witness using `padicUnramifiedAddChar 2` and `π = 2`. -/
private theorem gl2_gl3_casselmanShalika_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    let ψ₂ := padicUnramifiedAddChar 2
    IsUnramifiedAddChar ℚ_[2] ψ₂ ∧
    unramifiedWhittaker ℚ_[2] π₂ ψ₂ ![1, 1]
      (cartanDiag π₂ (rowWeightTwo 2).toDominantCoweight.val) = (3 / 2 : ℂ) ∧
    unramifiedWhittaker ℚ_[2] π₂ ψ₂ ![1, 1, 1]
      (cartanDiag π₂ staircaseWeightThree.toDominantCoweight.val) = (2 : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hψ₂ := isUnramifiedAddChar_padicUnramifiedAddChar 2
  refine ⟨hψ₂, ?_, ?_⟩
  · rw [unramifiedWhittaker_gl2_degenerate hπ₂ hψ₂.1 (1 : ℂˣ) 2, Padic.natCard_residueField]
    have hsq : (Real.sqrt (2 : ℝ) : ℂ) ^ (-(2 : ℤ)) = (2 : ℂ)⁻¹ := by
      rw [_root_.zpow_neg, zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
        Complex.ofReal_ofNat]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((2 : ℕ) : ℤ) = 2 by norm_num, hsq]; norm_num
  · rw [unramifiedWhittaker_gl3_two_one_zero hπ₂ hψ₂.1, Padic.natCard_residueField]; norm_num
end PaperLib.CasselmanShalika
