module

public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.UnramifiedWhittakerFormula
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.FundamentalHeckeCosets
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.SchurDualCauchy
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# Stabilized Jacquet Whittaker Functional on `GL_2(F)`

Constructs the stabilized Jacquet Whittaker functional `Λ_α : I(χ_α) →ₗ[ℂ] ℂ` on the normalized
smooth unramified principal series `I(χ_α)` of `GL_2(F)` over a nonarchimedean local field `F` for
all Satake parameters `α ∈ (ℂˣ)²`, evaluates `Λ_α(f₀) = 1 - q⁻¹ α₀ α₁⁻¹`, proves the all-`g`
Casselman–Shalika factorization `W_{Λ_α}(g) = (1 - q⁻¹ α₀ α₁⁻¹) W₀(g)`, and exhibits a concrete
`ℚ_[2]` non-vacuity witness. All proofs use standard Lean axioms only.
-/

public section
namespace PaperLib.CasselmanShalika

open Matrix ValuativeRel IsNonarchimedeanLocalField Filter
open Multiplicative (toAdd ofAdd)
open TauCeti (IsUniformizer normalizedValuation mem_integer_iff_toAdd_normalizedValuation_nonneg
  isUniformizer_def)
open Matrix.GeneralLinearGroup (integralSubgroup cartanDiag coweightHom coweightHom_apply
  mem_integralSubgroup_iff)
open TauCeti.UpperTriangularGroup (diag diag_apply_val)
open scoped Topology

private abbrev Mat2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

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

private lemma residue_eq_iff_inv_mul_sub_mem {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (a b : 𝒪[F]) :
    IsLocalRing.residue 𝒪[F] a = IsLocalRing.residue 𝒪[F] b ↔
      (π : F)⁻¹ * ((a : F) - (b : F)) ∈ 𝒪[F] := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hdiv => ⟨⟨(π : F)⁻¹ * ((a : F) - (b : F)), hdiv⟩, Subtype.ext ?_⟩⟩
  · rw [show (a : F) - (b : F) = (π : F) * (c : F) by
      simpa [hϖ_eq] using congrArg (fun x : 𝒪[F] => (x : F)) hc, inv_mul_cancel_left₀ π.ne_zero]
    exact c.2
  · change (a : F) - (b : F) = (ϖ : F) * ((π : F)⁻¹ * ((a : F) - (b : F)))
    rw [hϖ_eq, mul_inv_cancel_left₀ π.ne_zero]

/-! ### 1. Explicit `GL_2(F)` Weyl, Unipotent, and Bruhat–Iwasawa Factorization -/
section GL2Bruhat
variable (F : Type*) [Field F]
/-- The long Weyl element `w = !![0, -1; 1, 0]` in `GL_2(F)`. -/
def weylLongGL2 : GL (Fin 2) F where
  val := !![0, -1; 1, 0]; inv := !![0, 1; -1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `weylLongGL2 F`. -/
@[simp] theorem coe_weylLongGL2 : (weylLongGL2 F : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] :=
  by rfl

/-- `weylLongGL2 F` lies in `GL_2(𝒪[F])`. -/
theorem weylLongGL2_mem_integral [ValuativeRel F] :
    weylLongGL2 F ∈ integralSubgroup (Fin 2) 𝒪[F] := by
  rw [mem_integralSubgroup_iff]; refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change (!![0, -1; 1, 0] : Mat2 F) i j ∈ 𝒪[F]; fin_cases i <;> fin_cases j <;> simp
  · change (!![0, 1; -1, 0] : Mat2 F) i j ∈ 𝒪[F]; fin_cases i <;> fin_cases j <;> simp

/-- The upper-unitriangular matrix `u(x) = !![1, x; 0, 1]` in `U_2(F)`. -/
noncomputable def unipGL2 (x : F) : TauCeti.upperUnitriangularGroup (Fin 2) F :=
  transvectionUnit (by decide : (0 : Fin 2) < 1) x

/-- Matrix entries of `unipGL2 F x`. -/
@[simp] theorem coe_unipGL2 (x : F) :
    ((unipGL2 F x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, x; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unipGL2, coe_transvectionUnit]

/-- `unipGL2 F 0 = 1`. -/
@[simp] theorem unipGL2_zero : unipGL2 F 0 = 1 := by
  apply Subtype.ext; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_unipGL2]

/-- Additivity `unipGL2 F (x + y) = unipGL2 F x * unipGL2 F y`. -/
theorem unipGL2_add (x y : F) : unipGL2 F (x + y) = unipGL2 F x * unipGL2 F y := by
  apply Subtype.ext; apply Units.ext; ext i j
  rw [Subgroup.coe_mul, Units.val_mul, coe_unipGL2, coe_unipGL2, coe_unipGL2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma unipGL2_neg (x : F) : unipGL2 F (-x) = (unipGL2 F x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← unipGL2_add, neg_add_cancel, unipGL2_zero])

/-- Continuity of `x ↦ (unipGL2 F x : GL (Fin 2) F)`. -/
theorem continuous_unipGL2 [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (fun x : F => (unipGL2 F x : GL (Fin 2) F)) := by
  rw [Units.continuous_iff]; refine ⟨continuous_matrix fun i j => ?_, ?_⟩
  · simp only [Function.comp_apply, coe_unipGL2]
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id'
  · rw [show (fun x : F => (((unipGL2 F x : GL (Fin 2) F)⁻¹ : GL (Fin 2) F) : Mat2 F)) =
        fun x : F => !![1, -x; 0, 1] from
      funext fun x => by rw [← Subgroup.coe_inv, ← unipGL2_neg, coe_unipGL2]]
    exact continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_neg]

/-- The lower-unitriangular matrix `l(y) = !![1, 0; y, 1]` in `GL_2(F)`. -/
def lowerUnipGL2 (y : F) : GL (Fin 2) F where
  val := !![1, 0; y, 1]; inv := !![1, 0; -y, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `lowerUnipGL2 F y`. -/
@[simp] theorem coe_lowerUnipGL2 (y : F) :
    (lowerUnipGL2 F y : Matrix (Fin 2) (Fin 2) F) = !![1, 0; y, 1] := by rfl

/-- `lowerUnipGL2 F 0 = 1`. -/
@[simp] theorem lowerUnipGL2_zero : lowerUnipGL2 F 0 = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Continuity of `y ↦ lowerUnipGL2 F y`. -/
theorem continuous_lowerUnipGL2 [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (lowerUnipGL2 F) := by
  rw [Units.continuous_iff]; refine ⟨continuous_matrix fun i j => ?_,
    continuous_matrix fun i j => ?_⟩
  · simp only [Function.comp_apply, coe_lowerUnipGL2]
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id'
  · change Continuous fun y : F => (!![1, 0; -y, 1] : Mat2 F) i j
    fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_neg]
variable {F}
/-- Every element of `U_2(F)` has the form `unipGL2 F x`. -/
theorem eq_unipGL2 (u : TauCeti.upperUnitriangularGroup (Fin 2) F) :
    u = unipGL2 F (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) := by
  apply Subtype.ext; apply Units.ext; ext i j; rw [coe_unipGL2]; fin_cases i <;> fin_cases j
  · exact TauCeti.UpperUnitriangularGroup.apply_diag u 0
  · rfl
  · exact TauCeti.UpperUnitriangularGroup.isUpperTriangular u (by decide : (0 : Fin 2) < 1)
  · exact TauCeti.UpperUnitriangularGroup.apply_diag u 1

/-- Evaluation of `genericUnipotentChar` on `unipGL2 F x`. -/
theorem genericUnipotentChar_unipGL2 (ψ : AddChar F ℂ) (x : F) :
    genericUnipotentChar 2 ψ (unipGL2 F x) = ψ x := by
  rw [genericUnipotentChar_apply, unipGL2, superdiagSum_transvectionUnit]; simp

/-- `unipGL2 F x ∈ GL_2(𝒪[F])` iff `x ∈ 𝒪[F]`. -/
theorem unipGL2_mem_integral_iff [ValuativeRel F] (x : F) :
    (unipGL2 F x : GL (Fin 2) F) ∈ integralSubgroup (Fin 2) 𝒪[F] ↔ x ∈ 𝒪[F] :=
  transvectionUnit_mem_integral_iff (by decide : (0 : Fin 2) < 1) x

/-- `lowerUnipGL2 F y ∈ GL_2(𝒪[F])` iff `y ∈ 𝒪[F]`. -/
theorem lowerUnipGL2_mem_integral_iff [ValuativeRel F] (y : F) :
    lowerUnipGL2 F y ∈ integralSubgroup (Fin 2) 𝒪[F] ↔ y ∈ 𝒪[F] := by
  rw [mem_integralSubgroup_iff]
  refine ⟨fun h => by simpa using h.1 1 0, fun hy => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · change (!![1, 0; y, 1] : Mat2 F) i j ∈ 𝒪[F]; fin_cases i <;> fin_cases j <;> simp [hy]
  · change (!![1, 0; -y, 1] : Mat2 F) i j ∈ 𝒪[F]; fin_cases i <;> fin_cases j <;> simp [hy]

/-- The upper-triangular Bruhat factor `!![x⁻¹, -1; 0, x]` in `B_2(F)` for `x ≠ 0`. -/
def upperBruhatGL2 (x : F) (hx : x ≠ 0) : TauCeti.upperTriangularGroup (Fin 2) F :=
  ⟨⟨!![x⁻¹, -1; 0, x], !![x, 1; 0, x⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]⟩,
   TauCeti.UpperTriangularGroup.mem_iff.mpr fun i j hij => by fin_cases i <;> fin_cases j <;>
     simp_all⟩

/-- Matrix entries of `upperBruhatGL2 x hx`. -/
@[simp] theorem coe_upperBruhatGL2 (x : F) (hx : x ≠ 0) :
    ((upperBruhatGL2 x hx : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![x⁻¹, -1; 0, x] := by
  rfl

/-- Exact Bruhat–Iwasawa factorization `w · u(x) = upperBruhatGL2(x) · lowerUnipGL2(x⁻¹)`. -/
theorem weylLongGL2_mul_unipGL2_eq (x : F) (hx : x ≠ 0) :
    weylLongGL2 F * (unipGL2 F x : GL (Fin 2) F) =
      (upperBruhatGL2 x hx : GL (Fin 2) F) * lowerUnipGL2 F x⁻¹ := by
  apply Units.ext; ext i j
  simp only [Units.val_mul, coe_weylLongGL2, coe_unipGL2, coe_upperBruhatGL2, coe_lowerUnipGL2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
section BruhatVal
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- Coweight of the Bruhat factor `upperBruhatGL2 x hx`: `(-v(x), v(x))`. -/
theorem coweightHom_upperBruhatGL2 (x : F) (hx : x ≠ 0) :
    coweightHom F 2 (upperBruhatGL2 x hx) =
      ofAdd ![-(normalizedValuation F (Units.mk0 x hx)).toAdd,
        (normalizedValuation F (Units.mk0 x hx)).toAdd] := by
  apply toAdd.injective; ext i; rw [coweightHom_apply, toAdd_ofAdd]; fin_cases i
  · change (normalizedValuation F (diag (upperBruhatGL2 x hx) 0)).toAdd = _
    rw [show diag (upperBruhatGL2 x hx) 0 = (Units.mk0 x hx)⁻¹ from
      Units.ext (by rw [diag_apply_val]; simp [Units.val_inv_eq_inv_val]), map_inv, toAdd_inv]; rfl
  · change (normalizedValuation F (diag (upperBruhatGL2 x hx) 1)).toAdd = _
    rw [show diag (upperBruhatGL2 x hx) 1 = Units.mk0 x hx from
      Units.ext (by rw [diag_apply_val]; simp)]; rfl

/-- Evaluation of any `f ∈ I(χ_α)` at `w · u(x)` whenever `l(x⁻¹)` right-stabilizes `f`. -/
theorem principalSeries_weyl_mul_unip_eq {α : Fin 2 → ℂˣ}
    (f : unramifiedPrincipalSeriesSubmodule F 2 α) {x : F} (hx : x ≠ 0)
    (hstab : ∀ g : GL (Fin 2) F, f.1 (g * lowerUnipGL2 F x⁻¹) = f.1 g) :
    f.1 (weylLongGL2 F * (unipGL2 F x : GL (Fin 2) F)) =
      ((Nat.card 𝓀[F] : ℂ)⁻¹ * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) ^
        (-(normalizedValuation F (Units.mk0 x hx)).toAdd) * f.1 1 := by
  have hf := ((mem_unramifiedPrincipalSeriesSubmodule_iff F).mp f.2).1
  rw [weylLongGL2_mul_unipGL2_eq x hx, hstab,
    show (upperBruhatGL2 x hx : GL (Fin 2) F) = (upperBruhatGL2 x hx : GL (Fin 2) F) * 1 by
      rw [mul_one], hf (upperBruhatGL2 x hx) 1]; congr 1
  set v : ℤ := (normalizedValuation F (Units.mk0 x hx)).toAdd
  rw [coweightHom_upperBruhatGL2, modularHalfChar_apply, satakeCoweightChar_apply,
    show -(∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·),
        (toAdd (ofAdd ![-v, v]) i - toAdd (ofAdd ![-v, v]) j)) = 2 * v by
      rw [Fin.sum_univ_two, show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} by
        decide, show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ by decide]
      simp; ring, _root_.zpow_mul,
    show ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 : ℤ)) = (Nat.card 𝓀[F] : ℂ) by
      rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast],
    Fin.prod_univ_two, toAdd_ofAdd, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, _root_.zpow_neg, mul_zpow,
    _root_.inv_zpow, mul_inv, inv_inv]; ring
end BruhatVal
end GL2Bruhat

/-! ### 2. Fractional-Ideal Balls, Digit Expansions, and Exact Ball Haar Integrals -/
section BallHaarIntegral
/-- The fractional ideal `π^m 𝒪[F]` as an additive subgroup of `F`. -/
def ballSubgroup (F : Type*) [Field F] [ValuativeRel F] (π : Fˣ) (m : ℤ) : AddSubgroup F where
  carrier := {x : F | (π : F) ^ (-m) * x ∈ 𝒪[F]}
  zero_mem' := by simp [zero_mem]
  add_mem' ha hb := by change (π : F) ^ (-m) * (_ + _) ∈ 𝒪[F]; rw [mul_add]; exact add_mem ha hb
  neg_mem' ha := by change (π : F) ^ (-m) * (-_) ∈ 𝒪[F]; rw [mul_neg]; exact neg_mem ha

/-- Membership characterization for `ballSubgroup`. -/
@[simp, grind =] theorem mem_ballSubgroup_iff {F : Type*} [Field F] [ValuativeRel F]
    (π : Fˣ) (m : ℤ) {x : F} : x ∈ ballSubgroup F π m ↔ (π : F) ^ (-m) * x ∈ 𝒪[F] := Iff.rfl

/-- Existential characterization `x ∈ π^m 𝒪[F] ↔ ∃ a ∈ 𝒪[F], x = π^m · a`. -/
theorem mem_ballSubgroup_iff_exists {F : Type*} [Field F] [ValuativeRel F]
    (π : Fˣ) (m : ℤ) {x : F} : x ∈ ballSubgroup F π m ↔ ∃ a ∈ 𝒪[F], x = (π : F) ^ m * a :=
  ⟨fun hx => ⟨(π : F) ^ (-m) * x, hx, by
     rw [← mul_assoc, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]⟩,
   fun ⟨a, ha, hx⟩ => by
     rw [mem_ballSubgroup_iff, hx, ← mul_assoc, ← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero,
       one_mul]; exact ha⟩

section LocalFieldBall
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
private lemma mem_ballSubgroup_zero_iff (π : Fˣ) {x : F} : x ∈ ballSubgroup F π 0 ↔ x ∈ 𝒪[F] := by
  simp [mem_ballSubgroup_iff]

/-- Monotonicity of fractional ideals: `m ≤ n → π^n 𝒪[F] ≤ π^m 𝒪[F]`. -/
theorem ballSubgroup_antitone {π : Fˣ} (hπ : IsUniformizer (K := F) π) {m n : ℤ} (hmn : m ≤ n) :
    ballSubgroup F π n ≤ ballSubgroup F π m := fun x hx => by
  rw [mem_ballSubgroup_iff] at hx ⊢
  rw [show (π : F) ^ (-m) * x = (π : F) ^ (n - m) * ((π : F) ^ (-n) * x) by
    rw [← mul_assoc, ← zpow_add₀ π.ne_zero, show n - m + -n = -m by ring]]
  exact mul_mem (zpow_uniformizer_mem_int hπ (sub_nonneg.mpr hmn)) hx

/-- Valuation characterization of `ballSubgroup F π m` for nonzero `x`. -/
theorem mem_ballSubgroup_iff_valuation {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {x : F} (hx : x ≠ 0) (m : ℤ) :
    x ∈ ballSubgroup F π m ↔ m ≤ (normalizedValuation F (Units.mk0 x hx)).toAdd := by
  rw [mem_ballSubgroup_iff, show (π : F) ^ (-m) * x = ((π ^ (-m) * Units.mk0 x hx : Fˣ) : F) by
      simp [Units.val_mul, Units.val_zpow_eq_zpow_val],
    mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, toAdd_mul, val_zpow_uniformizer hπ]
  omega

private lemma exists_mem_ballSubgroup_neg {π : Fˣ} (hπ : IsUniformizer (K := F) π) (x : F) :
    ∃ M : ℕ, x ∈ ballSubgroup F π (-(M : ℤ)) := by
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ (ballSubgroup F π 0).zero_mem⟩
  · exact ⟨(-(normalizedValuation F (Units.mk0 x hx)).toAdd).toNat,
      (mem_ballSubgroup_iff_valuation hπ hx _).mpr (by omega)⟩

private lemma exists_ballSubgroup_subset_nhds_zero {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {U : Set F} (hU : U ∈ 𝓝 (0 : F)) : ∃ r : ℕ, (ballSubgroup F π (r : ℤ) : Set F) ⊆ U := by
  obtain ⟨γ, _, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero (R := F)).mem_iff.mp hU
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  obtain ⟨n, hn⟩ := TauCeti.exists_eq_valuation_zpow_of_irreducible hϖ_irr γ
  have hπ_lt : ValuativeRel.valuation F (π : F) < 1 := lt_of_le_of_ne
    (by simpa using (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1 π).mp (by
      rw [map_one, toAdd_one, (isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega))
    fun h => absurd (congrArg toAdd (((isUniformizer_def π).mp hπ).symm.trans
      ((TauCeti.normalizedValuation_eq_one_iff π).mpr h))) (by decide)
  refine ⟨(max 0 (n + 1)).toNat, fun x hx => hγU ?_⟩
  change ValuativeRel.valuation F x < (γ : ValueGroupWithZero F)
  by_cases hx0 : x = 0
  · subst hx0; simp only [map_zero]; exact lt_of_le_of_ne zero_le γ.ne_zero.symm
  · have hxr := (mem_ballSubgroup_iff_valuation hπ hx0 _).mp hx
    have hπ_ne : ValuativeRel.valuation F (π : F) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact π.ne_zero
    exact lt_of_le_of_lt ((TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow
      ((isUniformizer_def π).mp hπ) (n + 1) (Units.mk0 x hx0)).mp (by omega))
      ((by simpa [hϖ_eq] using hn : (γ : ValueGroupWithZero F) = _) ▸ by
        rw [zpow_add_one₀ hπ_ne]
        exact (mul_lt_mul_of_pos_left hπ_lt (lt_of_le_of_ne zero_le
          (zpow_ne_zero n hπ_ne).symm)).trans_eq (mul_one _))
variable (F)
/-- Finite residue-digit expansion `∑_{j=0}^{M+r-1} π^{j - M} · σ(c_j)` in `π^{-M} 𝒪[F]`. -/
noncomputable def digitRep (π : Fˣ) (M r : ℕ) (c : Fin (M + r) → 𝓀[F]) : F :=
  ∑ j : Fin (M + r), (π : F) ^ ((j : ℤ) - (M : ℤ)) * (residueSection F (c j) : F)
variable {F}
/-- Every `digitRep π M r c` lies in `π^{-M} 𝒪[F]`. -/
theorem digitRep_mem_ball {π : Fˣ} (hπ : IsUniformizer (K := F) π) (M r : ℕ)
    (c : Fin (M + r) → 𝓀[F]) : digitRep F π M r c ∈ ballSubgroup F π (-(M : ℤ)) :=
  sum_mem fun j _ => by
    rw [mem_ballSubgroup_iff, neg_neg, ← mul_assoc, ← zpow_add₀ π.ne_zero,
      show (M : ℤ) + ((j : ℤ) - (M : ℤ)) = (j : ℤ) by ring]
    exact mul_mem (zpow_uniformizer_mem_int hπ (Int.natCast_nonneg j)) (residueSection F (c j)).2

private lemma digitRep_sub_mem_ball_iff {π : Fˣ} (hπ : IsUniformizer (K := F) π) (M r : ℕ)
    (c₁ c₂ : Fin (M + r) → 𝓀[F]) :
    digitRep F π M r c₁ - digitRep F π M r c₂ ∈ ballSubgroup F π (r : ℤ) ↔ c₁ = c₂ := by
  classical
  refine ⟨fun hdiff => ?_, fun h => by rw [h, sub_self]; exact (ballSubgroup F π (r : ℤ)).zero_mem⟩
  by_contra hne
  let S := Finset.univ.filter fun j : Fin (M + r) => c₁ j ≠ c₂ j
  have hS : S.Nonempty := by
    by_contra he; apply hne; funext j; by_contra hj
    exact he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin (M + r) := S.min' hS
  have hj₀_min : ∀ j : Fin (M + r), j < j₀ → c₁ j = c₂ j := fun j hj => by
    by_contra hcj; exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      hcj⟩)) hj
  have hscaled : (π : F) ^ ((M : ℤ) - (j₀ : ℤ) - 1) *
      (digitRep F π M r c₁ - digitRep F π M r c₂) ∈ 𝒪[F] := by
    rw [show (π : F) ^ ((M : ℤ) - (j₀ : ℤ) - 1) * (digitRep F π M r c₁ - digitRep F π M r c₂) =
        (π : F) ^ ((M : ℤ) + (r : ℤ) - (j₀ : ℤ) - 1) *
          ((π : F) ^ (-(r : ℤ)) * (digitRep F π M r c₁ - digitRep F π M r c₂)) by
      rw [← mul_assoc, ← zpow_add₀ π.ne_zero]; congr 2; ring]
    exact mul_mem (zpow_uniformizer_mem_int hπ (by have := j₀.isLt; omega))
      ((mem_ballSubgroup_iff π (r : ℤ)).mp hdiff)
  have hexpand : (π : F) ^ ((M : ℤ) - (j₀ : ℤ) - 1) *
      (digitRep F π M r c₁ - digitRep F π M r c₂) =
      (π : F)⁻¹ * ((residueSection F (c₁ j₀) : F) - (residueSection F (c₂ j₀) : F)) +
      ∑ j ∈ Finset.univ.erase j₀, (π : F) ^ ((j : ℤ) - (j₀ : ℤ) - 1) *
        ((residueSection F (c₁ j) : F) - (residueSection F (c₂ j) : F)) := by
    rw [digitRep, digitRep, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; congr 1
    · rw [← mul_sub, ← mul_assoc, ← zpow_add₀ π.ne_zero,
        show (M : ℤ) - (j₀ : ℤ) - 1 + ((j₀ : ℤ) - (M : ℤ)) = -1 by ring, _root_.zpow_neg_one]
    · exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_sub, ← mul_assoc, ← zpow_add₀ π.ne_zero]; congr 2; ring
  have htail : ∑ j ∈ Finset.univ.erase j₀, (π : F) ^ ((j : ℤ) - (j₀ : ℤ) - 1) *
      ((residueSection F (c₁ j) : F) - (residueSection F (c₂ j) : F)) ∈ 𝒪[F] :=
    sum_mem fun j hj => by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
      · rw [hj₀_min j hlt, sub_self, mul_zero]; exact zero_mem _
      · exact mul_mem (zpow_uniformizer_mem_int hπ (by have : (j₀ : ℕ) < (j : ℕ) := hgt; omega))
          (sub_mem (residueSection F (c₁ j)).2 (residueSection F (c₂ j)).2)
  have hres := (residue_eq_iff_inv_mul_sub_mem hπ (residueSection F (c₁ j₀))
    (residueSection F (c₂ j₀))).mpr (by
      have hsub := sub_mem (hexpand ▸ hscaled) htail; simpa only [add_sub_cancel_right] using hsub)
  rw [residue_residueSection, residue_residueSection] at hres
  exact (Finset.mem_filter.mp (S.min'_mem hS)).2 hres

private lemma exists_general_digitRep {π : Fˣ} (hπ : IsUniformizer (K := F) π) :
    ∀ (k : ℕ) (m : ℤ) (x : F), x ∈ ballSubgroup F π m →
      ∃ c : Fin k → 𝓀[F],
        x - ∑ j : Fin k, (π : F) ^ (m + (j : ℤ)) * (residueSection F (c j) : F) ∈
          ballSubgroup F π (m + (k : ℤ))
  | 0, _, _, hx => ⟨Fin.elim0, by simpa using hx⟩
  | k + 1, m, x, hx => by
    let a : 𝒪[F] := ⟨(π : F) ^ (-m) * x, (mem_ballSubgroup_iff π m).mp hx⟩
    let d₀ : 𝓀[F] := IsLocalRing.residue 𝒪[F] a
    have hstep : x - (π : F) ^ m * (residueSection F d₀ : F) ∈ ballSubgroup F π (m + 1) := by
      have hdiv := (residue_eq_iff_inv_mul_sub_mem hπ a (residueSection F d₀)).mp
        (residue_residueSection d₀).symm
      rw [mem_ballSubgroup_iff]
      rwa [show (π : F) ^ (-(m + 1)) * (x - (π : F) ^ m * (residueSection F d₀ : F)) =
          (π : F)⁻¹ * ((a : F) - (residueSection F d₀ : F)) by
        change _ = (π : F)⁻¹ * ((π : F) ^ (-m) * x - (residueSection F d₀ : F))
        rw [show -(m + 1 : ℤ) = -1 + -m by ring, zpow_add₀ π.ne_zero, _root_.zpow_neg_one,
          mul_sub, mul_assoc, mul_assoc, ← mul_assoc ((π : F) ^ (-m)),
          ← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero, one_mul, mul_sub]]
    obtain ⟨c', hc'⟩ := exists_general_digitRep hπ k (m + 1) _ hstep
    refine ⟨Fin.cons (α := fun _ => 𝓀[F]) d₀ c', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, Int.ofNat_zero, add_zero,
      show (∑ i : Fin k, (π : F) ^ (m + ((i.succ : ℕ) : ℤ)) *
          (residueSection F (Fin.cons (α := fun _ => 𝓀[F]) d₀ c' i.succ) : F)) =
          ∑ i : Fin k, (π : F) ^ (m + 1 + (i : ℤ)) * (residueSection F (c' i) : F) from
        Finset.sum_congr rfl fun i _ => by
          rw [Fin.cons_succ]; congr 2; simp only [Fin.val_succ]; push_cast; ring, ← sub_sub]
    rwa [show m + ((k + 1 : ℕ) : ℤ) = m + 1 + (k : ℤ) by push_cast; ring]
variable (F)
/-- Bijection between digit vectors `Fin (M + r) → 𝓀[F]` and `π^{-M} 𝒪[F] / π^r 𝒪[F]`. -/
noncomputable def digitRepQuotEquiv {π : Fˣ} (hπ : IsUniformizer (K := F) π) (M r : ℕ) :
    (Fin (M + r) → 𝓀[F]) ≃
      (ballSubgroup F π (-(M : ℤ)) ⧸
        (ballSubgroup F π (r : ℤ)).addSubgroupOf (ballSubgroup F π (-(M : ℤ)))) :=
  Equiv.ofBijective
    (fun c => QuotientAddGroup.mk ⟨digitRep F π M r c, digitRep_mem_ball hπ M r c⟩)
    ⟨fun c₁ c₂ h => by
      rw [QuotientAddGroup.eq] at h
      exact ((digitRep_sub_mem_ball_iff hπ M r c₂ c₁).mp (by
        change -(digitRep F π M r c₁) + digitRep F π M r c₂ ∈ ballSubgroup F π (r : ℤ) at h
        rwa [show -(digitRep F π M r c₁) + digitRep F π M r c₂ =
          digitRep F π M r c₂ - digitRep F π M r c₁ by ring] at h)).symm,
     fun q => QuotientAddGroup.induction_on q fun x => by
      obtain ⟨c, hc⟩ := exists_general_digitRep hπ (M + r) (-(M : ℤ)) x.1 x.2
      rw [show (∑ j : Fin (M + r), (π : F) ^ (-(M : ℤ) + (j : ℤ)) * (residueSection F (c j) : F)) =
          digitRep F π M r c from Finset.sum_congr rfl fun j _ => by
            rw [show -(M : ℤ) + (j : ℤ) = (j : ℤ) - (M : ℤ) by ring],
        show -(M : ℤ) + ((M + r : ℕ) : ℤ) = (r : ℤ) by push_cast; ring] at hc
      refine ⟨c, ?_⟩; rw [QuotientAddGroup.eq]
      change -(digitRep F π M r c) + (x : F) ∈ ballSubgroup F π (r : ℤ)
      rwa [show -(digitRep F π M r c) + (x : F) = (x : F) - digitRep F π M r c by ring]⟩

/-- Normalized Haar integral of `φ : F → ℂ` over `π^{-M} 𝒪[F]` at resolution `π^r 𝒪[F]`. -/
noncomputable def ballIntegral (π : Fˣ) (M r : ℕ) (φ : F → ℂ) : ℂ :=
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  ((Nat.card 𝓀[F] : ℂ)⁻¹) ^ r * ∑ c : Fin (M + r) → 𝓀[F], φ (digitRep F π M r c)
variable {F}
/-- Additivity of `ballIntegral`. -/
theorem ballIntegral_add (π : Fˣ) (M r : ℕ) (φ₁ φ₂ : F → ℂ) :
    ballIntegral F π M r (fun x => φ₁ x + φ₂ x) =
      ballIntegral F π M r φ₁ + ballIntegral F π M r φ₂ := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; simp only [ballIntegral, Finset.sum_add_distrib,
    mul_add]

/-- Scalar linearity of `ballIntegral`. -/
theorem ballIntegral_smul (π : Fˣ) (M r : ℕ) (a : ℂ) (φ : F → ℂ) :
    ballIntegral F π M r (fun x => a * φ x) = a * ballIntegral F π M r φ := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; simp only [ballIntegral, ← Finset.mul_sum]; ring

/-- Step-resolution refinement invariance for `π^r 𝒪[F]`-periodic functions. -/
theorem ballIntegral_step_succ (π : Fˣ) (M r : ℕ) {φ : F → ℂ}
    (hper : ∀ x t : F, t ∈ ballSubgroup F π (r : ℤ) → φ (x + t) = φ x) :
    ballIntegral F π M (r + 1) φ = ballIntegral F π M r φ := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; simp only [ballIntegral]
  let e : (Fin (M + r) → 𝓀[F]) × 𝓀[F] ≃ (Fin (M + (r + 1)) → 𝓀[F]) :=
    { toFun p := Fin.snoc (α := fun _ => 𝓀[F]) p.1 p.2
      invFun c := (Fin.init (n := M + r) c, c (Fin.last (M + r)))
      left_inv _ := Prod.ext (by simp) (by simp)
      right_inv c := Fin.snoc_init_self c }
  have hrep : ∀ p : (Fin (M + r) → 𝓀[F]) × 𝓀[F], digitRep F π M (r + 1) (e p) =
      digitRep F π M r p.1 + (π : F) ^ (r : ℤ) * (residueSection F p.2 : F) := fun p => by
    change (∑ j : Fin ((M + r) + 1), (π : F) ^ ((j : ℤ) - (M : ℤ)) *
        (residueSection F (Fin.snoc (α := fun _ => 𝓀[F]) p.1 p.2 j) : F)) = _
    rw [Fin.sum_univ_castSucc]
    simp only [digitRep, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    congr 1; rw [show ((M + r : ℕ) : ℤ) - (M : ℤ) = (r : ℤ) by push_cast; ring]
  have hsum : (∑ c : Fin (M + (r + 1)) → 𝓀[F], φ (digitRep F π M (r + 1) c)) =
      (Nat.card 𝓀[F] : ℂ) * ∑ c : Fin (M + r) → 𝓀[F], φ (digitRep F π M r c) := by
    rw [← Fintype.sum_equiv e (fun p => φ (digitRep F π M (r + 1) (e p))) _ fun _ => rfl,
      Fintype.sum_prod_type]
    simp_rw [show ∀ c : Fin (M + r) → 𝓀[F],
        (∑ a : 𝓀[F], φ (digitRep F π M (r + 1) (e (c, a)))) =
          (Nat.card 𝓀[F] : ℂ) * φ (digitRep F π M r c) from fun c => by
      have hc : ∀ a : 𝓀[F], φ (digitRep F π M (r + 1) (e (c, a))) = φ (digitRep F π M r c) :=
        fun a => hrep (c, a) ▸ hper _ _ ((mem_ballSubgroup_iff_exists π (r : ℤ)).mpr
          ⟨_, (residueSection F a).2, rfl⟩)
      simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card],
      ← Finset.mul_sum]
  rw [hsum, pow_succ, mul_assoc, ← mul_assoc ((Nat.card 𝓀[F] : ℂ)⁻¹),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'), one_mul]

/-- Step-resolution independence for any `r ≥ r₀`. -/
theorem ballIntegral_eq_of_le_step {π : Fˣ} (hπ : IsUniformizer (K := F) π) (M : ℕ) {r₀ r : ℕ}
    (hr : r₀ ≤ r) {φ : F → ℂ}
    (hper : ∀ x t : F, t ∈ ballSubgroup F π (r₀ : ℤ) → φ (x + t) = φ x) :
    ballIntegral F π M r φ = ballIntegral F π M r₀ φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ballIntegral_step_succ π M (r₀ + k)
      (fun x t ht => hper x t (ballSubgroup_antitone hπ (by omega) ht)), ih]

/-- Translation invariance of `ballIntegral` under shifts `y ∈ π^{-M} 𝒪[F]`. -/
theorem ballIntegral_translate {π : Fˣ} (hπ : IsUniformizer (K := F) π) (M r : ℕ) {φ : F → ℂ}
    (hper : ∀ x t : F, t ∈ ballSubgroup F π (r : ℤ) → φ (x + t) = φ x)
    {y : F} (hy : y ∈ ballSubgroup F π (-(M : ℤ))) :
    ballIntegral F π M r (fun x => φ (x + y)) = ballIntegral F π M r φ := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; simp only [ballIntegral]; congr 1
  let e := digitRepQuotEquiv F hπ M r
  let qy := QuotientAddGroup.mk (s := (ballSubgroup F π (r : ℤ)).addSubgroupOf
    (ballSubgroup F π (-(M : ℤ)))) ⟨y, hy⟩
  let σ := e.trans ((Equiv.addRight qy).trans e.symm)
  refine Fintype.sum_equiv σ _ _ fun c => ?_
  have heq : e (σ c) = e c + qy := by simp [σ]
  have hq : QuotientAddGroup.mk (s := (ballSubgroup F π (r : ℤ)).addSubgroupOf
      (ballSubgroup F π (-(M : ℤ)))) ⟨digitRep F π M r (σ c), digitRep_mem_ball hπ M r (σ c)⟩ =
      QuotientAddGroup.mk ⟨digitRep F π M r c + y,
        (ballSubgroup F π (-(M : ℤ))).add_mem (digitRep_mem_ball hπ M r c) hy⟩ := heq
  rw [QuotientAddGroup.eq] at hq
  rw [show digitRep F π M r c + y =
      digitRep F π M r (σ c) + (digitRep F π M r c + y - digitRep F π M r (σ c)) by ring]
  exact hper _ _ (by
    change -(digitRep F π M r (σ c)) + (digitRep F π M r c + y) ∈ ballSubgroup F π (r : ℤ) at hq
    rwa [show -(digitRep F π M r (σ c)) + (digitRep F π M r c + y) =
      digitRep F π M r c + y - digitRep F π M r (σ c) by ring] at hq)

private lemma digitRep_valuation_of_head_ne_zero {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (M r : ℕ) (c : Fin (M + 1 + r) → 𝓀[F]) (hc0 : c 0 ≠ 0) :
    ∃ hx : digitRep F π (M + 1) r c ≠ 0,
      (normalizedValuation F (Units.mk0 (digitRep F π (M + 1) r c) hx)).toAdd =
        -((M + 1 : ℕ) : ℤ) := by
  let x := digitRep F π (M + 1) r c; let j0 : Fin (M + 1 + r) := ⟨0, by omega⟩
  have hscaled : (π : F) ^ ((M + 1 : ℕ) : ℤ) * x = (residueSection F (c 0) : F) +
      ∑ j ∈ Finset.univ.erase j0, (π : F) ^ (j : ℤ) * (residueSection F (c j) : F) := by
    change (π : F) ^ ((M + 1 : ℕ) : ℤ) * ∑ j : Fin (M + 1 + r),
      (π : F) ^ ((j : ℤ) - ((M + 1 : ℕ) : ℤ)) * (residueSection F (c j) : F) = _
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]; congr 1
    · simp only [j0, Int.ofNat_zero, zero_sub, ← mul_assoc, ← zpow_add₀ π.ne_zero,
        add_neg_cancel, zpow_zero, one_mul]; rfl
    · exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, ← zpow_add₀ π.ne_zero,
          show ((M + 1 : ℕ) : ℤ) + ((j : ℤ) - ((M + 1 : ℕ) : ℤ)) = (j : ℤ) by ring]
  have htail : ∑ j ∈ Finset.univ.erase j0, (π : F) ^ (j : ℤ) * (residueSection F (c j) : F) ∈
      ballSubgroup F π 1 :=
    sum_mem fun j hj => by
      have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rw [mem_ballSubgroup_iff, ← mul_assoc, ← zpow_add₀ π.ne_zero]
      exact mul_mem (zpow_uniformizer_mem_int hπ (by omega)) (residueSection F _).2
  have hu_int : (π : F) ^ ((M + 1 : ℕ) : ℤ) * x ∈ 𝒪[F] := hscaled ▸
    add_mem (residueSection F (c 0)).2
      ((mem_ballSubgroup_zero_iff π).mp (ballSubgroup_antitone hπ (by omega : (0 : ℤ) ≤ 1) htail))
  let u : 𝒪[F] := ⟨(π : F) ^ ((M + 1 : ℕ) : ℤ) * x, hu_int⟩
  have hu_not1 : (u : F) ∉ ballSubgroup F π 1 := fun hu1 => by
    have hres_eq := (residue_eq_iff_inv_mul_sub_mem hπ u (residueSection F (c 0))).mpr (by
      rw [show (u : F) - (residueSection F (c 0) : F) = ∑ j ∈ Finset.univ.erase j0,
          (π : F) ^ (j : ℤ) * (residueSection F (c j) : F) by
        change (π : F) ^ ((M + 1 : ℕ) : ℤ) * x - _ = _; rw [hscaled, add_sub_cancel_left]]
      simpa [mem_ballSubgroup_iff, _root_.zpow_neg_one] using htail)
    have hres0 := (residue_eq_iff_inv_mul_sub_mem hπ u 0).mpr (by
      simpa [mem_ballSubgroup_iff, _root_.zpow_neg_one] using hu1)
    rw [residue_residueSection] at hres_eq; rw [map_zero] at hres0
    exact hc0 (hres_eq.symm.trans hres0)
  have hu_ne : (u : F) ≠ 0 := fun h0 => hu_not1 (h0 ▸ (ballSubgroup F π 1).zero_mem)
  have hx : x ≠ 0 := fun hx0 => hu_ne (by change (π : F) ^ ((M + 1 : ℕ) : ℤ) * x = 0; simp [hx0])
  refine ⟨hx, ?_⟩
  have hge := (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 (u : F) hu_ne)).mp hu_int
  have hlt := mt (mem_ballSubgroup_iff_valuation hπ hu_ne 1).mpr hu_not1
  have hu_eq : Units.mk0 (u : F) hu_ne = π ^ ((M + 1 : ℕ) : ℤ) * Units.mk0 x hx :=
    Units.ext (by simp [u, Units.val_zpow_eq_zpow_val])
  rw [hu_eq, map_mul, toAdd_mul, val_zpow_uniformizer hπ] at hge hlt
  change (normalizedValuation F (Units.mk0 x hx)).toAdd = _; omega

/-- Shell vanishing lemma: for `M ≥ 1`, if `φ(x) = C · ψ(-x)` on the shell `v(x) = -(M + 1)`,
then the integral over `π^{-(M+1)} 𝒪[F]` equals the integral over `π^{-M} 𝒪[F]`. -/
theorem ballIntegral_succ_eq_of_const_on_shell {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {M : ℕ} (hM : 1 ≤ M) (r : ℕ)
    {φ : F → ℂ} {C : ℂ}
    (hshell : ∀ (x : F) (hx : x ≠ 0),
      (normalizedValuation F (Units.mk0 x hx)).toAdd = -((M + 1 : ℕ) : ℤ) →
        φ x = C * ψ (-x)) :
    ballIntegral F π (M + 1) r φ = ballIntegral F π M r φ := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; simp only [ballIntegral]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun c : Fin (M + 1 + r) → 𝓀[F] => c 0 = 0)]
  have hzero : (∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1 + r) → 𝓀[F] => c 0 = 0),
      φ (digitRep F π (M + 1) r c)) = ∑ c' : Fin (M + r) → 𝓀[F], φ (digitRep F π M r c') := by
    symm
    refine Finset.sum_nbij'
      (fun c' => fun j : Fin (M + 1 + r) => if h : (j : ℕ) = 0 then 0 else c' ⟨(j : ℕ) - 1,
        by have := j.isLt; omega⟩)
      (fun c => fun i : Fin (M + r) => c ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => funext fun _ => by simp)
      (fun c hc => funext fun ⟨j, hj⟩ => by
        cases j with | zero => exact ((Finset.mem_filter.mp hc).2).symm | succ k => simp)
      (fun c' _ => congrArg φ <| by
        rw [digitRep, digitRep]; let j0 : Fin (M + 1 + r) := ⟨0, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
          show (π : F) ^ ((j0 : ℤ) - ((M + 1 : ℕ) : ℤ)) * (residueSection F (if h : (j0 : ℕ) = 0
            then (0 : 𝓀[F]) else c' ⟨(j0 : ℕ) - 1, by omega⟩) : F) = 0 by simp [j0], zero_add]
        refine Finset.sum_nbij'
          (fun i : Fin (M + r) => (⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (M + 1 + r)))
          (fun j => ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩)
          (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; simp [j0] at this, Finset.mem_univ _⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Fin.ext (by simp))
          (fun j hj => Fin.ext (by
            have hj0 : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp; omega))
          (fun _ _ => by
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel]; congr 2; push_cast; ring))
  rw [hzero]; suffices hnz : ∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1 + r) → 𝓀[F] =>
      ¬ c 0 = 0), φ (digitRep F π (M + 1) r c) = 0 by rw [hnz, add_zero]
  let jM : Fin (M + 1 + r) := ⟨M, by omega⟩
  have hjM0 : (0 : Fin (M + 1 + r)) ≠ jM := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_zero, jM] at this; omega
  let e : (Fin (M + 1 + r) → 𝓀[F]) ≃ ({j : Fin (M + 1 + r) // j ≠ jM} → 𝓀[F]) × 𝓀[F] :=
    { toFun c := (fun j => c j.1, c jM)
      invFun p := fun j => if h : j = jM then p.2 else p.1 ⟨j, h⟩
      left_inv c := funext fun j => by by_cases h : j = jM <;> simp [h]
      right_inv p := by
        ext
        · rename_i j; simp [j.2]
        · simp }
  let S := Finset.univ.filter (fun rest : {j : Fin (M + 1 + r) // j ≠ jM} → 𝓀[F] =>
    rest ⟨0, hjM0⟩ ≠ 0)
  have hbij : ∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1 + r) → 𝓀[F] => ¬ c 0 = 0),
      φ (digitRep F π (M + 1) r c) =
      ∑ rest ∈ S, ∑ b : 𝓀[F], φ (digitRep F π (M + 1) r (e.symm (rest, b))) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun c => e c) (fun p => e.symm p)
      (fun c hc => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _⟩)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [e, hjM0] using (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩)
      (fun c _ => e.left_inv c) (fun p _ => e.right_inv p)
      (fun c _ => congrArg (fun d => φ (digitRep F π (M + 1) r d)) (e.left_inv c).symm)
  rw [hbij]; refine Finset.sum_eq_zero fun rest hrest => ?_
  have hrest0 : rest ⟨0, hjM0⟩ ≠ 0 := (Finset.mem_filter.mp hrest).2
  let base : F := digitRep F π (M + 1) r (e.symm (rest, 0))
  have hshift : ∀ b : 𝓀[F], digitRep F π (M + 1) r (e.symm (rest, b)) =
      base + (π : F)⁻¹ * (residueSection F b : F) := fun b => by
    dsimp only [base, digitRep]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jM),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ jM),
      show ∑ j ∈ Finset.univ.erase jM, (π : F) ^ ((j : ℤ) - ((M + 1 : ℕ) : ℤ)) *
          (residueSection F (e.symm (rest, b) j) : F) = ∑ j ∈ Finset.univ.erase jM,
          (π : F) ^ ((j : ℤ) - ((M + 1 : ℕ) : ℤ)) * (residueSection F (e.symm (rest, 0) j) : F)
        from Finset.sum_congr rfl fun j hj => by simp [e, (Finset.mem_erase.mp hj).1],
      show e.symm (rest, 0) jM = 0 by simp [e], show e.symm (rest, b) jM = b by simp [e],
      residueSection_zero, ZeroMemClass.coe_zero, mul_zero, zero_add,
      show ((jM : ℕ) : ℤ) - ((M + 1 : ℕ) : ℤ) = -1 by dsimp only [jM]; push_cast; ring,
      _root_.zpow_neg_one, add_comm]
  have hterm : ∀ b : 𝓀[F], φ (digitRep F π (M + 1) r (e.symm (rest, b))) =
      (C * ψ (-base)) * negAddChar ψ ((π : F)⁻¹ * (residueSection F b : F)) := fun b => by
    have hc0 : e.symm (rest, b) 0 ≠ 0 := by simpa [e, hjM0] using hrest0
    obtain ⟨hx, hval⟩ := digitRep_valuation_of_head_ne_zero hπ M r _ hc0
    rw [hshell _ hx hval, hshift b, neg_add, AddChar.map_add_eq_mul, negAddChar_apply, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_residueSection_inv_uniformizer_eq_zero hπ (isUnramifiedAddChar_negAddChar hψ), mul_zero]
end LocalFieldBall
end BallHaarIntegral

/-! ### 3. Stabilized Jacquet Whittaker Functional on `I(χ_α)` and `ℚ_[2]` Witness -/
section StabilizedJacquetFunctional
/-- The Jacquet integrand `x ↦ f(w · u(x)) · ψ(-x)` for `f : GL_2(F) → ℂ`. -/
noncomputable def jacquetIntegrand {F : Type*} [Field F] (ψ : AddChar F ℂ)
    (f : GL (Fin 2) F → ℂ) (x : F) : ℂ :=
  f (weylLongGL2 F * (unipGL2 F x : GL (Fin 2) F)) * ψ (-x)

/-- Pointwise evaluation of `jacquetIntegrand`. -/
@[simp, grind =] theorem jacquetIntegrand_apply {F : Type*} [Field F] (ψ : AddChar F ℂ)
    (f : GL (Fin 2) F → ℂ) (x : F) :
    jacquetIntegrand ψ f x = f (weylLongGL2 F * (unipGL2 F x : GL (Fin 2) F)) * ψ (-x) := by rfl

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- Admissibility of `(M, r)` for evaluating the stabilized Jacquet integral of `f ∈ I(χ_α)`. -/
def IsJacquetAdmissible (π : Fˣ) (ψ : AddChar F ℂ) {α : Fin 2 → ℂˣ}
    (f : unramifiedPrincipalSeriesSubmodule F 2 α) (M r : ℕ) : Prop :=
  1 ≤ M ∧
    (∀ x t : F, t ∈ ballSubgroup F π (r : ℤ) →
      jacquetIntegrand ψ f.1 (x + t) = jacquetIntegrand ψ f.1 x) ∧
    (∀ y : F, y ∈ ballSubgroup F π (M : ℤ) → ∀ g : GL (Fin 2) F,
      f.1 (g * lowerUnipGL2 F y) = f.1 g)

/-- Equivalence characterization of `IsJacquetAdmissible`. -/
@[grind =] theorem isJacquetAdmissible_iff (π : Fˣ) (ψ : AddChar F ℂ) {α : Fin 2 → ℂˣ}
    (f : unramifiedPrincipalSeriesSubmodule F 2 α) (M r : ℕ) :
    IsJacquetAdmissible π ψ f M r ↔ 1 ≤ M ∧
      (∀ x t : F, t ∈ ballSubgroup F π (r : ℤ) →
        jacquetIntegrand ψ f.1 (x + t) = jacquetIntegrand ψ f.1 x) ∧
      (∀ y : F, y ∈ ballSubgroup F π (M : ℤ) → ∀ g : GL (Fin 2) F,
        f.1 (g * lowerUnipGL2 F y) = f.1 g) := Iff.rfl

/-- Every `f ∈ I(χ_α)` admits an admissible stabilization pair `(M, r)`. -/
theorem exists_isJacquetAdmissible {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α : Fin 2 → ℂˣ}
    (f : unramifiedPrincipalSeriesSubmodule F 2 α) :
    ∃ M r : ℕ, IsJacquetAdmissible π ψ f M r := by
  obtain ⟨K, hK⟩ := ((mem_unramifiedPrincipalSeriesSubmodule_iff F).mp f.2).2
  have hψ_int := (isUnramifiedAddChar_iff.mp hψ).1
  have hK_nhds : (K : Set (GL (Fin 2) F)) ∈ 𝓝 (1 : GL (Fin 2) F) := K.isOpen.mem_nhds K.one_mem
  obtain ⟨r, hr⟩ := exists_ballSubgroup_subset_nhds_zero hπ (by
    have h := (continuous_unipGL2 F).continuousAt (x := (0 : F))
    rw [ContinuousAt, unipGL2_zero, Subgroup.coe_one] at h; exact h hK_nhds)
  obtain ⟨M₀, hM₀⟩ := exists_ballSubgroup_subset_nhds_zero hπ (by
    have h := (continuous_lowerUnipGL2 F).continuousAt (x := (0 : F))
    rw [ContinuousAt, lowerUnipGL2_zero] at h; exact h hK_nhds)
  refine ⟨max 1 M₀, r, le_max_left 1 M₀, fun x t ht => ?_, fun y hy g =>
    hK _ (hM₀ (ballSubgroup_antitone hπ (by omega) hy)) g⟩
  have ht_int := (mem_ballSubgroup_zero_iff π).mp (ballSubgroup_antitone hπ
    (Int.natCast_nonneg r) ht)
  simp only [jacquetIntegrand_apply, unipGL2_add, Subgroup.coe_mul, ← mul_assoc,
    hK _ (hr ht), neg_add, AddChar.map_add_eq_mul, hψ_int (-t) (neg_mem ht_int), mul_one]

private lemma isJacquetAdmissible_mono {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} {α : Fin 2 → ℂˣ} {f : unramifiedPrincipalSeriesSubmodule F 2 α}
    {M₁ M₂ r₁ r₂ : ℕ} (hM : M₁ ≤ M₂) (hr : r₁ ≤ r₂) (h : IsJacquetAdmissible π ψ f M₁ r₁) :
    IsJacquetAdmissible π ψ f M₂ r₂ :=
  ⟨h.1.trans hM, fun x t ht => h.2.1 x t (ballSubgroup_antitone hπ (by omega) ht),
   fun y hy g => h.2.2 y (ballSubgroup_antitone hπ (by omega) hy) g⟩

/-- Stabilization independence: any two admissible pairs yield the same ball integral. -/
theorem ballIntegral_jacquetIntegrand_eq {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α : Fin 2 → ℂˣ}
    (f : unramifiedPrincipalSeriesSubmodule F 2 α) {M₁ r₁ M₂ r₂ : ℕ}
    (h₁ : IsJacquetAdmissible π ψ f M₁ r₁) (h₂ : IsJacquetAdmissible π ψ f M₂ r₂) :
    ballIntegral F π M₁ r₁ (jacquetIntegrand ψ f.1) =
      ballIntegral F π M₂ r₂ (jacquetIntegrand ψ f.1) := by
  let M := max M₁ M₂; let r := max r₁ r₂
  have hgrow : ∀ {M₀ r₀ : ℕ}, M₀ ≤ M → r₀ ≤ r → IsJacquetAdmissible π ψ f M₀ r₀ →
      ballIntegral F π M r (jacquetIntegrand ψ f.1) =
        ballIntegral F π M₀ r₀ (jacquetIntegrand ψ f.1) := fun {M₀ r₀} hMM hrr h₀ => by
    rw [← ballIntegral_eq_of_le_step hπ M₀ hrr h₀.2.1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hMM; have hM₀1 : 1 ≤ M₀ := h₀.1; rw [hk]; clear hk hMM
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      refine (ballIntegral_succ_eq_of_const_on_shell hπ hψ (by omega) r
        (C := ((Nat.card 𝓀[F] : ℂ)⁻¹ * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) ^
          ((M₀ + k + 1 : ℕ) : ℤ) * f.1 1) fun x hx hval => ?_).trans ih
      have hinv : x⁻¹ ∈ ballSubgroup F π (M₀ : ℤ) := by
        rw [mem_ballSubgroup_iff_valuation hπ (inv_ne_zero hx),
          show Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ from Units.ext rfl,
          map_inv, toAdd_inv, hval]; omega
      simp only [jacquetIntegrand_apply]
      rw [principalSeries_weyl_mul_unip_eq f hx (h₀.2.2 x⁻¹ hinv), hval, neg_neg]
  exact (hgrow (le_max_left M₁ M₂) (le_max_left r₁ r₂) h₁).symm.trans
    (hgrow (le_max_right M₁ M₂) (le_max_right r₁ r₂) h₂)
variable (F)
/-- The stabilized Jacquet Whittaker linear functional `Λ_α : I(χ_α) →ₗ[ℂ] ℂ` on the normalized
smooth unramified principal series of `GL_2(F)`, valid for all Satake parameters `α ∈ (ℂˣ)²`. -/
noncomputable def jacquetFunctional (π : Fˣ) (ψ : AddChar F ℂ) (α : Fin 2 → ℂˣ) :
    unramifiedPrincipalSeriesSubmodule F 2 α →ₗ[ℂ] ℂ := by
  classical
  exact if h : IsUniformizer (K := F) π ∧ IsUnramifiedAddChar F ψ then
    { toFun f :=
        let hM := exists_isJacquetAdmissible h.1 h.2 f
        ballIntegral F π hM.choose hM.choose_spec.choose (jacquetIntegrand ψ f.1)
      map_add' f₁ f₂ := by
        have h1 := exists_isJacquetAdmissible h.1 h.2 f₁
        have h2 := exists_isJacquetAdmissible h.1 h.2 f₂
        have h12 := exists_isJacquetAdmissible h.1 h.2 (f₁ + f₂)
        let M := max h1.choose h2.choose; let r := max h1.choose_spec.choose h2.choose_spec.choose
        have hadm1 : IsJacquetAdmissible π ψ f₁ M r := isJacquetAdmissible_mono h.1
          (le_max_left _ _) (le_max_left _ _) h1.choose_spec.choose_spec
        have hadm2 : IsJacquetAdmissible π ψ f₂ M r := isJacquetAdmissible_mono h.1
          (le_max_right _ _) (le_max_right _ _) h2.choose_spec.choose_spec
        have hadm12 : IsJacquetAdmissible π ψ (f₁ + f₂) M r :=
          ⟨hadm1.1, fun x t ht => by
             simp only [jacquetIntegrand_apply, Submodule.coe_add, Pi.add_apply, add_mul]
             exact congrArg₂ (· + ·) (hadm1.2.1 x t ht) (hadm2.2.1 x t ht),
           fun y hy g => congrArg₂ (· + ·) (hadm1.2.2 y hy g) (hadm2.2.2 y hy g)⟩
        rw [ballIntegral_jacquetIntegrand_eq h.1 h.2 (f₁ + f₂) h12.choose_spec.choose_spec hadm12,
          ballIntegral_jacquetIntegrand_eq h.1 h.2 f₁ h1.choose_spec.choose_spec hadm1,
          ballIntegral_jacquetIntegrand_eq h.1 h.2 f₂ h2.choose_spec.choose_spec hadm2,
          ← ballIntegral_add]; congr 1; funext x; simp [jacquetIntegrand_apply, add_mul]
      map_smul' c f := by
        have hf := exists_isJacquetAdmissible h.1 h.2 f
        have hcf := exists_isJacquetAdmissible h.1 h.2 (c • f)
        have hadm := hf.choose_spec.choose_spec
        have hadm_c : IsJacquetAdmissible π ψ (c • f) hf.choose hf.choose_spec.choose :=
          ⟨hadm.1, fun x t ht => by
             simp only [jacquetIntegrand_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
               mul_assoc]; exact congrArg (c * ·) (hadm.2.1 x t ht),
           fun y hy g => congrArg (c * ·) (hadm.2.2 y hy g)⟩
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [ballIntegral_jacquetIntegrand_eq h.1 h.2 (c • f) hcf.choose_spec.choose_spec hadm_c,
          ← ballIntegral_smul]; congr 1; funext x; simp [jacquetIntegrand_apply, mul_assoc] }
  else 0
variable {F}
/-- Explicit evaluation of `jacquetFunctional` at any admissible `(M, r)`. -/
theorem jacquetFunctional_eq_ballIntegral {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α : Fin 2 → ℂˣ}
    (f : unramifiedPrincipalSeriesSubmodule F 2 α) {M r : ℕ}
    (hadm : IsJacquetAdmissible π ψ f M r) :
    jacquetFunctional F π ψ α f = ballIntegral F π M r (jacquetIntegrand ψ f.1) := by
  classical
  have _ : IsUniformizer (K := F) π ∧ IsUnramifiedAddChar F ψ := ⟨hπ, hψ⟩
  simp only [jacquetFunctional]; split_ifs
  exact ballIntegral_jacquetIntegrand_eq hπ hψ f
    (exists_isJacquetAdmissible hπ hψ f).choose_spec.choose_spec hadm

/-- `jacquetFunctional F π ψ α` is a `ψ`-Whittaker functional on `I(χ_α)` for all `α ∈ (ℂˣ)²`. -/
theorem isWhittakerFunctional_jacquetFunctional {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin 2 → ℂˣ) :
    IsWhittakerFunctional ψ α (jacquetFunctional F π ψ α) := by
  rw [isWhittakerFunctional_iff]; intro u f
  set y : F := ((u : GL (Fin 2) F) : Mat2 F) 0 1; have hu : u = unipGL2 F y := eq_unipGL2 u
  let f' := unramifiedPrincipalSeries F 2 α (u : GL (Fin 2) F) f
  obtain ⟨M₁, r₁, h₁⟩ := exists_isJacquetAdmissible hπ hψ f
  obtain ⟨M₂, r₂, h₂⟩ := exists_isJacquetAdmissible hπ hψ f'
  obtain ⟨M₀, hM₀⟩ := exists_mem_ballSubgroup_neg hπ y
  let M := max (max M₁ M₂) M₀; let r := max r₁ r₂
  have hadm1 : IsJacquetAdmissible π ψ f M r := isJacquetAdmissible_mono hπ
    ((le_max_left M₁ M₂).trans (le_max_left _ _)) (le_max_left r₁ r₂) h₁
  have hadm2 : IsJacquetAdmissible π ψ f' M r := isJacquetAdmissible_mono hπ
    ((le_max_right M₁ M₂).trans (le_max_left _ _)) (le_max_right r₁ r₂) h₂
  change jacquetFunctional F π ψ α f' = genericUnipotentChar 2 ψ u * jacquetFunctional F π ψ α f
  rw [jacquetFunctional_eq_ballIntegral hπ hψ f' hadm2,
    jacquetFunctional_eq_ballIntegral hπ hψ f hadm1, hu, genericUnipotentChar_unipGL2,
    show jacquetIntegrand ψ f'.1 = fun x => ψ y * jacquetIntegrand ψ f.1 (x + y) from
      funext fun x => by
        simp only [jacquetIntegrand_apply, f', coe_unramifiedPrincipalSeries_apply, hu, unipGL2_add,
          Subgroup.coe_mul, mul_assoc]
        rw [show ψ (-x) = ψ y * ψ (-(x + y)) by
          rw [← AddChar.map_add_eq_mul, show y + -(x + y) = -x by ring]]; ring,
    ballIntegral_smul,
    ballIntegral_translate hπ M r hadm1.2.1 (ballSubgroup_antitone hπ (by omega) hM₀)]

/-- Exact evaluation on the spherical vector:
`Λ_α(f₀) = 1 - q⁻¹ α₀ α₁⁻¹` (Casselman–Shalika 1980, Theorem 5.4 for `GL_2`). -/
theorem jacquetFunctional_sphericalVector {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin 2 → ℂˣ) :
    jacquetFunctional F π ψ α (sphericalVector F 2 α) =
      1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (α 0 : ℂ) * (α 1 : ℂ)⁻¹ := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  have hψ_int := (isUnramifiedAddChar_iff.mp hψ).1
  have hadm : IsJacquetAdmissible π ψ (sphericalVector F 2 α) 1 0 :=
    ⟨le_rfl, fun x t ht => by
      have ht_int := (mem_ballSubgroup_zero_iff π).mp ht
      simp only [jacquetIntegrand_apply, unipGL2_add, Subgroup.coe_mul, ← mul_assoc,
        sphericalVector_mul_integral F 2 α _ ((unipGL2_mem_integral_iff t).mpr ht_int),
        neg_add, AddChar.map_add_eq_mul, hψ_int (-t) (neg_mem ht_int), mul_one],
     fun y hy g => sphericalVector_mul_integral F 2 α g ((lowerUnipGL2_mem_integral_iff y).mpr
      ((mem_ballSubgroup_zero_iff π).mp (ballSubgroup_antitone hπ (by omega) hy)))⟩
  rw [jacquetFunctional_eq_ballIntegral hπ hψ (sphericalVector F 2 α) hadm, ballIntegral,
    pow_zero, one_mul]
  let e1 : 𝓀[F] ≃ (Fin (1 + 0) → 𝓀[F]) :=
    { toFun a := fun _ => a, invFun c := c 0, left_inv _ := rfl,
      right_inv c := funext fun i => by fin_cases i; rfl }
  rw [← Fintype.sum_equiv e1 (fun a => jacquetIntegrand ψ (sphericalVector F 2 α).1
    (digitRep F π 1 0 (e1 a))) _ fun _ => rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : 𝓀[F]))]
  have hrep : ∀ a : 𝓀[F], digitRep F π 1 0 (e1 a) = (π : F)⁻¹ * (residueSection F a : F) :=
    fun a => by simp [digitRep, e1]
  have h0 : jacquetIntegrand ψ (sphericalVector F 2 α).1 (digitRep F π 1 0 (e1 0)) = 1 := by
    rw [hrep 0, residueSection_zero, ZeroMemClass.coe_zero, mul_zero, jacquetIntegrand_apply,
      unipGL2_zero, Subgroup.coe_one, mul_one, neg_zero, AddChar.map_zero_eq_one, mul_one,
      show weylLongGL2 F = 1 * weylLongGL2 F from (one_mul _).symm,
      sphericalVector_mul_integral F 2 α 1 (weylLongGL2_mem_integral F), sphericalVector_one]
  have hrest : ∀ a ∈ Finset.univ.erase (0 : 𝓀[F]),
      jacquetIntegrand ψ (sphericalVector F 2 α).1 (digitRep F π 1 0 (e1 a)) =
        ((Nat.card 𝓀[F] : ℂ)⁻¹ * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) *
          negAddChar ψ ((π : F)⁻¹ * (residueSection F a : F)) := fun a ha => by
    obtain ⟨hx, hval⟩ := digitRep_valuation_of_head_ne_zero hπ 0 0 (e1 a) (Finset.mem_erase.mp ha).1
    have hinv_int : (digitRep F π 1 0 (e1 a))⁻¹ ∈ 𝒪[F] := by
      rw [← mem_ballSubgroup_zero_iff π, mem_ballSubgroup_iff_valuation hπ (inv_ne_zero hx),
        show Units.mk0 _ (inv_ne_zero hx) = (Units.mk0 _ hx)⁻¹ from Units.ext rfl,
        map_inv, toAdd_inv, hval]; omega
    rw [jacquetIntegrand_apply, principalSeries_weyl_mul_unip_eq (sphericalVector F 2 α) hx
      (fun g => sphericalVector_mul_integral F 2 α g ((lowerUnipGL2_mem_integral_iff _).mpr
        hinv_int)), hval, sphericalVector_one, mul_one, hrep a, negAddChar_apply]; simp
  have hsum_erase : ∑ a ∈ Finset.univ.erase (0 : 𝓀[F]),
      negAddChar ψ ((π : F)⁻¹ * (residueSection F a : F)) = -1 := by
    have hfull := sum_residueSection_inv_uniformizer_eq_zero hπ (isUnramifiedAddChar_negAddChar hψ)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : 𝓀[F])), residueSection_zero,
      ZeroMemClass.coe_zero, mul_zero, AddChar.map_zero_eq_one] at hfull
    linear_combination hfull
  rw [h0, Finset.sum_congr rfl hrest, ← Finset.mul_sum, hsum_erase]; ring

/-- Nonvanishing of `Λ_α(f₀)` away from the reducibility locus `α₀ / α₁ = q`. -/
theorem jacquetFunctional_sphericalVector_ne_zero {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α : Fin 2 → ℂˣ}
    (hα : (α 0 : ℂ) * (α 1 : ℂ)⁻¹ ≠ (Nat.card 𝓀[F] : ℂ)) :
    jacquetFunctional F π ψ α (sphericalVector F 2 α) ≠ 0 := by
  rw [jacquetFunctional_sphericalVector hπ hψ α]; intro h0; apply hα
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have h1 : (Nat.card 𝓀[F] : ℂ)⁻¹ * ((α 0 : ℂ) * (α 1 : ℂ)⁻¹) = 1 := by linear_combination -h0
  calc (α 0 : ℂ) * (α 1 : ℂ)⁻¹
      = (Nat.card 𝓀[F] : ℂ) * ((Nat.card 𝓀[F] : ℂ)⁻¹ * ((α 0 : ℂ) * (α 1 : ℂ)⁻¹)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    _ = (Nat.card 𝓀[F] : ℂ) := by rw [h1, mul_one]

/-- All-`g` Casselman–Shalika identity for the stabilized Jacquet Whittaker functional on `GL_2(F)`:
`W_{Λ_α}(g) = (1 - q⁻¹ α₀ α₁⁻¹) · W₀(g)` for every `g ∈ GL_2(F)`. -/
theorem whittakerOfFunctional_jacquetFunctional_eq_smul {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α : Fin 2 → ℂˣ) (g : GL (Fin 2) F) :
    whittakerOfFunctional (jacquetFunctional F π ψ α) g =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (α 0 : ℂ) * (α 1 : ℂ)⁻¹) *
        unramifiedWhittaker F π ψ α g := by
  have hψ_int := (isUnramifiedAddChar_iff.mp hψ).1
  have hΛ := isWhittakerFunctional_jacquetFunctional hπ hψ α
  have hWΛ := isSphericalWhittaker_iff.mp (isSphericalWhittaker_whittakerOfFunctional hΛ)
  have hW0 := isSphericalWhittaker_iff.mp (isSphericalWhittaker_unramifiedWhittaker hπ hψ_int α)
  obtain ⟨u, μ, k, hk, rfl⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
  rw [hWΛ.2 _ k hk, hWΛ.1 u, hW0.2 _ k hk, hW0.1 u]
  by_cases hdom : Antitone (toAdd μ)
  · rw [(casselmanShalika_of_whittakerFunctional hπ hψ hΛ).1 ⟨μ, hdom⟩,
      jacquetFunctional_sphericalVector hπ hψ α,
      unramifiedWhittaker_cartanDiag_dominant hπ hψ_int α ⟨μ, hdom⟩]; ring
  · rw [(casselmanShalika_of_whittakerFunctional hπ hψ hΛ).2 μ hdom,
      unramifiedWhittaker_cartanDiag_not_dominant hπ hψ_int α hdom, mul_zero, mul_zero]
end StabilizedJacquetFunctional

/-- Concrete `ℚ_[2]` non-vacuity witness for the stabilized `GL_2` Jacquet Whittaker functional. -/
private theorem gl2_jacquetFunctional_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    let ψ₂ := padicUnramifiedAddChar 2
    let Λ := jacquetFunctional ℚ_[2] π₂ ψ₂ ![1, 1]
    IsWhittakerFunctional ψ₂ ![1, 1] Λ ∧
    Λ (sphericalVector ℚ_[2] 2 ![1, 1]) = (1 / 2 : ℂ) ∧
    Λ (sphericalVector ℚ_[2] 2 ![1, 1]) ≠ 0 ∧
    whittakerOfFunctional Λ
      (cartanDiag π₂ (rowWeightTwo 2).toDominantCoweight.val) = (3 / 4 : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  let ψ₂ := padicUnramifiedAddChar 2
  have hπ₂ : IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hψ₂ : IsUnramifiedAddChar ℚ_[2] ψ₂ := isUnramifiedAddChar_padicUnramifiedAddChar 2
  have hsph : jacquetFunctional ℚ_[2] π₂ ψ₂ ![1, 1] (sphericalVector ℚ_[2] 2 ![1, 1]) =
      (1 / 2 : ℂ) := by
    rw [jacquetFunctional_sphericalVector hπ₂ hψ₂ ![1, 1], Padic.natCard_residueField]; norm_num
  refine ⟨isWhittakerFunctional_jacquetFunctional hπ₂ hψ₂ ![1, 1], hsph, by rw [hsph]; norm_num, ?_⟩
  have hw0 : unramifiedWhittaker ℚ_[2] π₂ ψ₂ ![1, 1]
      (cartanDiag π₂ (rowWeightTwo 2).toDominantCoweight.val) = (3 / 2 : ℂ) := by
    rw [unramifiedWhittaker_gl2_degenerate hπ₂ (isUnramifiedAddChar_iff.mp hψ₂).1 (1 : ℂˣ) 2,
      Padic.natCard_residueField]
    have hsq : (Real.sqrt (2 : ℝ) : ℂ) ^ (-(2 : ℤ)) = (2 : ℂ)⁻¹ := by
      rw [_root_.zpow_neg, zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
        Complex.ofReal_ofNat]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((2 : ℕ) : ℤ) = 2 by norm_num, hsq]; norm_num
  rw [whittakerOfFunctional_jacquetFunctional_eq_smul hπ₂ hψ₂ ![1, 1],
    Padic.natCard_residueField, hw0]; norm_num

end PaperLib.CasselmanShalika
