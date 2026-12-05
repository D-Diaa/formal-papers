module

public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.FundamentalHeckeCosets
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.SchurDualCauchy
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.UnramifiedWhittakerFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unramified Rankin–Selberg Euler Factors for `GL_n × GL_m`

Over a nonarchimedean local field `F`, this module proves the unramified JPSS Rankin–Selberg
Euler factor evaluations via the Casselman–Shalika formula and the analytic Schur–Cauchy identity:
1. Determinant power character `absDetPow`, modular character `modularChar`, and `δ_B`-cancellation.
2. Uniformizer-independent Iwasawa double-coset coordinates and `iwasawaQuotientIntegral`.
3. Epstein–Mirabolic Schwartz indicator `schwartzIndicatorIntegers` and `GL_n × GL_n` JPSS integral.
4. Upper-left block embedding `embedUpperLeft`, modular shift, and `GL_n × GL_m` (`m < n`) integral.
5. `GL_2 × GL_2` projective Whittaker sum, Eisenstein / `ζ_F(2s)` cancellation, and `ℚ_[2]` witness.
All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.CasselmanShalika

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Multiplicative (toAdd ofAdd)
open TauCeti (IsUniformizer normalizedValuation mem_integer_iff_toAdd_normalizedValuation_nonneg
  isUniformizer_def)
open Matrix.GeneralLinearGroup (integralSubgroup cartanDiag coweightHom coweightHom_apply
  exists_iwasawa_upper coe_cartanDiag mem_integralSubgroup_iff equivIntegralSubgroup
  equivIntegralSubgroup_symm_apply_val integralSubgroup_le_ker_coweightHom)
open TauCeti.UpperTriangularGroup (diag diag_apply_val diag_eq_one_iff
  upperUnitriangularGroup_le_upperTriangularGroup)
open HeckeCosetModule (DominantCoweight iwasawaWeight)
private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private abbrev UTG (n : ℕ) (R : Type*) [CommRing R] := TauCeti.upperTriangularGroup (Fin n) R

private abbrev UNG (n : ℕ) (R : Type*) [CommRing R] := TauCeti.upperUnitriangularGroup (Fin n) R

private noncomputable abbrev GLInt (n : ℕ) (F : Type*) [Field F] [ValuativeRel F] :=
  integralSubgroup (Fin n) 𝒪[F]

private abbrev topEl {G : Type*} [Monoid G] (g : G) : (⊤ : Submonoid G) := ⟨g, Submonoid.mem_top g⟩

private lemma dominantCoweight_ext {n : ℕ} {a b : DominantCoweight n} (h : a.val = b.val) :
    a = b := by cases a; cases b; congr 1

private lemma sum_fin_eq_of_zero {α : Type*} [AddCommMonoid α] {m n : ℕ} (hmn : m ≤ n)
    (f : Fin n → α) (hf : ∀ i : Fin n, ¬ (i : ℕ) < m → f i = 0) :
    ∑ i : Fin n, f i = ∑ i : Fin m, f ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩ := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m))
    (Finset.subset_univ _) (fun i _ hnot => hf i (by simpa using hnot))]
  exact Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.isLt hmn⟩, by simp [i.isLt], Fin.ext rfl⟩) (fun _ _ => rfl)
section LocalFieldHelpers
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma residueCard_ne_zero : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma residueCard_cpow_ne_zero (s : ℂ) : (Nat.card 𝓀[F] : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (residueCard_ne_zero F))

private lemma sqrt_residueCard_ne_zero : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'

private lemma sqrt_residueCard_sq :
    (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 : ℤ) = (Nat.card 𝓀[F] : ℂ) := by
  rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

private lemma cpow_neg_two_mul (s : ℂ) :
    (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s)) = ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ 2 := by
  rw [show -(2 * s) = (-s) + (-s) by ring, Complex.cpow_add _ _ (residueCard_ne_zero F), sq]
variable {F}
private lemma val_zpow_unif_local {π : Fˣ} (hπ : IsUniformizer (K := F) π) (k : ℤ) :
    (normalizedValuation F (π ^ k)).toAdd = k := by
  rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).mp hπ), toAdd_ofAdd]

private lemma cpow_mul_laurentSchurEval {m : ℕ} (β : Fin m → ℂˣ) (s : ℂ)
    (lam : DominantNonnegWeight m) :
    ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (∑ i : Fin m, toAdd lam.toDominantCoweight.val i) *
        laurentSchurEval β lam.toDominantCoweight =
      nonnegSchurEval (fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) lam := by
  let qS : ℂˣ := Units.mk0 ((Nat.card 𝓀[F] : ℂ) ^ (-s)) (residueCard_cpow_ne_zero F (-s))
  have h1 := laurentSchurEval_smul qS β lam.toDominantCoweight
  rw [laurentSchurEval_toDominantCoweight,
    show (fun j : Fin m => ((qS * β j : ℂˣ) : ℂ)) =
      fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s) from
      funext fun j => by simp [qS, mul_comm]] at h1
  rw [h1]; congr 1; rw [Units.val_zpow_eq_zpow_val]; rfl

private lemma uw_left {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ}
    (hψ : IsUnramifiedAddChar F ψ) (α : Fin n → ℂˣ) (u : UNG n F) (g : GL (Fin n) F) :
    unramifiedWhittaker F π ψ α ((u : GL (Fin n) F) * g) =
      genericUnipotentChar n ψ u * unramifiedWhittaker F π ψ α g :=
  (isSphericalWhittaker_iff.mp
    (isSphericalWhittaker_unramifiedWhittaker hπ (isUnramifiedAddChar_iff.mp hψ).1 α)).1 u g

private lemma uw_right {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ}
    (hψ : IsUnramifiedAddChar F ψ) (α : Fin n → ℂˣ) (g : GL (Fin n) F) {k : GL (Fin n) F}
    (hk : k ∈ GLInt n F) : unramifiedWhittaker F π ψ α (g * k) = unramifiedWhittaker F π ψ α g :=
  (isSphericalWhittaker_iff.mp
    (isSphericalWhittaker_unramifiedWhittaker hπ (isUnramifiedAddChar_iff.mp hψ).1 α)).2 g k hk
end LocalFieldHelpers

/-! ### 1. Determinant Character and Modular Character -/
section DetAndModularChar
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- Unramified determinant power character `g ↦ |det g|_F^s = (q^{-s})^{v(det g)}` on `GL_n(F)`. -/
noncomputable def absDetPow {n : ℕ} (s : ℂ) (g : GL (Fin n) F) : ℂ :=
  ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (toAdd (normalizedValuation F (Matrix.GeneralLinearGroup.det g)))

/-- Pointwise evaluation of `absDetPow`. -/
theorem absDetPow_apply {n : ℕ} (s : ℂ) (g : GL (Fin n) F) : absDetPow F s g =
    ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (toAdd (normalizedValuation F (Matrix.GeneralLinearGroup.det g)))
    := by rfl

/-- Multiplicativity of `absDetPow`. -/
theorem absDetPow_mul {n : ℕ} (s : ℂ) (g₁ g₂ : GL (Fin n) F) :
    absDetPow F s (g₁ * g₂) = absDetPow F s g₁ * absDetPow F s g₂ := by
  simp only [absDetPow, map_mul, toAdd_mul]; exact zpow_add₀ (residueCard_cpow_ne_zero F (-s)) _ _

/-- Value of `absDetPow` at the identity matrix. -/
@[simp, grind =] theorem absDetPow_one {n : ℕ} (s : ℂ) : absDetPow F s (1 : GL (Fin n) F) = 1 :=
  by simp [absDetPow]

/-- `absDetPow` is trivial on the upper-unitriangular subgroup `U_n(F)`. -/
theorem absDetPow_of_mem_upperUnitriangular {n : ℕ} (s : ℂ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) : absDetPow F s (u : GL (Fin n) F) = 1 := by
  have hdet : Matrix.GeneralLinearGroup.det (u : GL (Fin n) F) = 1 := Units.ext (by
    change ((u : GL (Fin n) F) : Mat n F).det = 1
    rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperUnitriangularGroup.isUpperTriangular u)]
    exact Finset.prod_eq_one fun i _ => TauCeti.UpperUnitriangularGroup.apply_diag u i)
  rw [absDetPow, hdet, map_one, toAdd_one, zpow_zero]

/-- `absDetPow` is trivial on the maximal compact subgroup `GL_n(𝒪[F])`. -/
theorem absDetPow_of_mem_integralSubgroup {n : ℕ} (s : ℂ) {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) : absDetPow F s k = 1 := by
  let k0 := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  have hval : normalizedValuation F (Matrix.GeneralLinearGroup.det k) = 1 := by
    rw [show (Matrix.GeneralLinearGroup.det k : Fˣ) =
        Units.map (algebraMap 𝒪[F] F).toMonoidHom (Matrix.GeneralLinearGroup.det k0) from
      Units.ext (by
        have hk0 : (k : Mat n F) = (k0 : Mat n 𝒪[F]).map (algebraMap 𝒪[F] F) :=
          Matrix.ext fun i j =>
          (equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j).symm
        change (k : Mat n F).det = _; rw [hk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl),
      TauCeti.normalizedValuation_eq_one_iff]
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).mp (Matrix.GeneralLinearGroup.det k0).isUnit
  rw [absDetPow, hval, toAdd_one, zpow_zero]

/-- Evaluation of `absDetPow` on a Cartan diagonal element `π^μ`. -/
theorem absDetPow_cartanDiag {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π) (s : ℂ)
    (μ : Multiplicative (Fin n → ℤ)) :
    absDetPow F s (cartanDiag π μ) = ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (∑ i : Fin n, toAdd μ i) := by
  have hdet : Matrix.GeneralLinearGroup.det (cartanDiag π μ : GL (Fin n) F) =
      ∏ i : Fin n, π ^ (toAdd μ i) := Units.ext (by
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
    change (cartanDiag π μ : Mat n F).det = _; rw [coe_cartanDiag, Matrix.det_diagonal])
  rw [absDetPow, hdet, map_prod, toAdd_prod]
  congr 1; exact Finset.sum_congr rfl fun _ _ => val_zpow_unif_local hπ _

/-- Bridge between `((q : ℂ) ^ (-s)) ^ k` and `((q ^ (-k) : ℝ) : ℂ) ^ s`. -/
theorem absDetPow_eq_cpow_norm (s : ℂ) (k : ℤ) :
    ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ k = (((Nat.card 𝓀[F] : ℝ) ^ (-k) : ℝ) : ℂ) ^ s := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hqk : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) ^ (-k) := zpow_pos hq (-k)
  rw [show (Nat.card 𝓀[F] : ℂ) = ((Nat.card 𝓀[F] : ℝ) : ℂ) by simp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqk.ne'), ← Complex.exp_int_mul,
    ← Complex.ofReal_log hq.le, ← Complex.ofReal_log hqk.le, Real.log_zpow]
  congr 1; push_cast; ring

/-- The modular character `δ_B = (δ_B^{1/2})²` on coweights `ℤⁿ`. -/
noncomputable def modularChar (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ :=
  modularHalfChar F n * modularHalfChar F n

/-- `modularChar` is the pointwise square of `modularHalfChar`. -/
theorem modularChar_eq_sq_modularHalfChar (n : ℕ) (μ : Multiplicative (Fin n → ℤ)) :
    (modularChar F n μ : ℂ) = (modularHalfChar F n μ : ℂ) ^ 2 := by
  change ((modularHalfChar F n μ * modularHalfChar F n μ : ℂˣ) : ℂ) = _; rw [Units.val_mul, sq]

/-- Explicit complex evaluation of `modularChar F n μ`. -/
theorem modularChar_apply (n : ℕ) (μ : Multiplicative (Fin n → ℤ)) :
    (modularChar F n μ : ℂ) = (Nat.card 𝓀[F] : ℂ) ^
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (toAdd μ i - toAdd μ j)) := by
  rw [modularChar_eq_sq_modularHalfChar, modularHalfChar_apply, ← zpow_natCast,
    ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, Nat.cast_ofNat, sqrt_residueCard_sq]

/-- Exact `δ_B`-cancellation law: `δ_B(μ)⁻¹ · δ_B^{1/2}(μ) · δ_B^{1/2}(μ) = 1`. -/
theorem modularChar_inv_mul_half_mul_half (n : ℕ) (μ : Multiplicative (Fin n → ℤ)) :
    ((modularChar F n μ : ℂ)⁻¹) * (modularHalfChar F n μ : ℂ) * (modularHalfChar F n μ : ℂ) = 1 :=
  by rw [mul_assoc, ← sq, ← modularChar_eq_sq_modularHalfChar,
    inv_mul_cancel₀ (modularChar F n μ).ne_zero]
end DetAndModularChar

/-! ### 2. Iwasawa Double-Coset Coordinates and Discrete Quotient Integral -/
section IwasawaCoordinates
/-- A left-`U_m(F)`- and right-`K₀`-invariant function depends only on its Cartan coordinate. -/
theorem eq_cartanDiag_of_left_unipotent_right_integral {F : Type*} [Field F] [ValuativeRel F]
    {m : ℕ} (π : Fˣ) {f : GL (Fin m) F → ℂ}
    (hU : ∀ (u : TauCeti.upperUnitriangularGroup (Fin m) F) (g : GL (Fin m) F),
      f ((u : GL (Fin m) F) * g) = f g)
    (hK : ∀ (g : GL (Fin m) F), ∀ k ∈ integralSubgroup (Fin m) 𝒪[F], f (g * k) = f g)
    {g : GL (Fin m) F} {u : TauCeti.upperUnitriangularGroup (Fin m) F}
    {μ : Multiplicative (Fin m → ℤ)} {k : GL (Fin m) F}
    (hk : k ∈ integralSubgroup (Fin m) 𝒪[F]) (hg : g = (u : GL (Fin m) F) * cartanDiag π μ * k) :
    f g = f (cartanDiag π μ) := by rw [hg, hK _ k hk, hU u]
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma iwasawaWeight_decomp {m : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π) (u : UNG m F)
    (μ : Multiplicative (Fin m → ℤ)) {k : GL (Fin m) F} (hk : k ∈ GLInt m F) :
    iwasawaWeight (exists_iwasawa_upper F m) (coweightHom F m)
      (HeckeCoset.mk ⊥ (GLInt m F) (topEl ((u : GL (Fin m) F) * cartanDiag π μ * k))) = μ := by
  let uB : UTG m F := ⟨u.1, upperUnitriangularGroup_le_upperTriangularGroup u.2⟩
  let dB : UTG m F := ⟨cartanDiag π μ, TauCeti.UpperTriangularGroup.mem_iff.mpr fun _ _ hij =>
    coe_cartanDiag π μ ▸ Matrix.diagonal_apply_ne _ (ne_of_gt hij)⟩
  rw [HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (hBK := _)
    (integralSubgroup_le_ker_coweightHom (F := F) m) (Subgroup.mul_mem _ uB.2 dB.2) hk rfl]
  change coweightHom F m (uB * dB) = μ; rw [map_mul]; apply toAdd.injective; ext i
  rw [toAdd_mul, Pi.add_apply, coweightHom_apply, coweightHom_apply,
    show diag uB i = 1 from congrFun ((diag_eq_one_iff (g := uB)).mpr u.2) i, map_one, toAdd_one,
    zero_add, show diag dB i = π ^ (toAdd μ i) from Units.ext (by
      rw [diag_apply_val]; change (cartanDiag π μ : Mat m F) i i = _
      rw [coe_cartanDiag, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]),
    val_zpow_unif_local hπ]
variable {F}
/-- Every `g ∈ GL_m(F)` has a unique Iwasawa weight `μ` such that `g ∈ U_m(F) · π^μ · K₀`. -/
theorem existsUnique_iwasawa_doubleCoset {m : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (g : GL (Fin m) F) : ∃! μ : Multiplicative (Fin m → ℤ),
      ∃ (u : TauCeti.upperUnitriangularGroup (Fin m) F) (k : GL (Fin m) F),
        k ∈ integralSubgroup (Fin m) 𝒪[F] ∧ g = (u : GL (Fin m) F) * cartanDiag π μ * k := by
  obtain ⟨u, μ, k, hk, hgeq⟩ := exists_iwasawa_unipotent_cartanDiag F hπ g
  refine ⟨μ, ⟨u, k, hk, hgeq⟩, fun μ' ⟨u', k', hk', hgeq'⟩ => ?_⟩
  have h1 := iwasawaWeight_decomp F hπ u μ hk
  rw [← hgeq, hgeq'] at h1; exact (iwasawaWeight_decomp F hπ u' μ' hk').symm.trans h1

/-- Uniformizer independence of `f (cartanDiag π μ)` for right-`K₀`-invariant functions. -/
theorem cartanDiag_uniformizer_indep {m : ℕ} {π₁ π₂ : Fˣ}
    (hπ₁ : IsUniformizer (K := F) π₁) (hπ₂ : IsUniformizer (K := F) π₂) {f : GL (Fin m) F → ℂ}
    (hK : ∀ (g : GL (Fin m) F), ∀ k ∈ integralSubgroup (Fin m) 𝒪[F], f (g * k) = f g)
    (μ : Multiplicative (Fin m → ℤ)) : f (cartanDiag π₁ μ) = f (cartanDiag π₂ μ) := by
  let ε : Fin m → Fˣ := fun i => (π₁⁻¹ * π₂) ^ (toAdd μ i)
  have hε0 : ∀ i, (normalizedValuation F (ε i)).toAdd = 0 := fun i => by
    have hval1 : normalizedValuation F (π₁⁻¹ * π₂) = 1 := toAdd.injective (by
      rw [map_mul, toAdd_mul, map_inv, toAdd_inv, (isUniformizer_def π₁).mp hπ₁,
        (isUniformizer_def π₂).mp hπ₂, toAdd_ofAdd, neg_add_cancel, toAdd_one])
    simp only [ε, map_zpow, hval1, _root_.one_zpow, toAdd_one]
  have hdiag : ∀ v : Fin m → Fˣ, (∀ i, (normalizedValuation F (v i)).toAdd = 0) →
      ∀ i j, (TauCeti.diagGL v : Mat m F) i j ∈ 𝒪[F] := fun v hv i j => by
    rw [TauCeti.diagGL_coe, Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, hv i]
    · exact zero_mem _
  have hεK : TauCeti.diagGL ε ∈ GLInt m F := mem_integralSubgroup_iff.mpr ⟨hdiag ε hε0, by
    rw [← map_inv]; exact hdiag _ fun i => by simp [Pi.inv_apply, hε0 i]⟩
  have hmul : cartanDiag π₂ μ = cartanDiag π₁ μ * TauCeti.diagGL ε := Units.ext (Matrix.ext fun i
    j => by
    simp only [coe_cartanDiag, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp only [ε, mul_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_inv_eq_inv_val, _root_.inv_zpow, ← mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ π₁.ne_zero), one_mul]
    · rfl)
  rw [hmul, hK _ _ hεK]
variable (F)
/-- The `μ`-th Iwasawa quotient summand `δ_B(μ)⁻¹ · f(π^μ)` on `U_m(F) \ GL_m(F) / K₀`. -/
noncomputable def iwasawaQuotientTerm {m : ℕ} (π : Fˣ) (f : GL (Fin m) F → ℂ)
    (μ : Multiplicative (Fin m → ℤ)) : ℂ := ((modularChar F m μ : ℂ)⁻¹) * f (cartanDiag π μ)

/-- Pointwise evaluation of `iwasawaQuotientTerm`. -/
@[simp, grind =] theorem iwasawaQuotientTerm_apply {m : ℕ} (π : Fˣ) (f : GL (Fin m) F → ℂ)
    (μ : Multiplicative (Fin m → ℤ)) :
    iwasawaQuotientTerm F π f μ = ((modularChar F m μ : ℂ)⁻¹) * f (cartanDiag π μ) := by rfl

/-- The discrete Iwasawa quotient integral `∑'_{μ ∈ ℤ^m} δ_B(μ)⁻¹ · f(π^μ)`. -/
noncomputable def iwasawaQuotientIntegral {m : ℕ} (π : Fˣ) (f : GL (Fin m) F → ℂ) : ℂ :=
  ∑' μ : Multiplicative (Fin m → ℤ), iwasawaQuotientTerm F π f μ

/-- Unfolding of `iwasawaQuotientIntegral`. -/
theorem iwasawaQuotientIntegral_def {m : ℕ} (π : Fˣ) (f : GL (Fin m) F → ℂ) :
    iwasawaQuotientIntegral F π f = ∑' μ, iwasawaQuotientTerm F π f μ := by rfl
variable {F}
/-- Uniformizer independence of `iwasawaQuotientTerm` for right-`K₀`-invariant functions. -/
theorem iwasawaQuotientTerm_uniformizer_indep {m : ℕ} {π₁ π₂ : Fˣ}
    (hπ₁ : IsUniformizer (K := F) π₁) (hπ₂ : IsUniformizer (K := F) π₂) {f : GL (Fin m) F → ℂ}
    (hK : ∀ (g : GL (Fin m) F), ∀ k ∈ integralSubgroup (Fin m) 𝒪[F], f (g * k) = f g)
    (μ : Multiplicative (Fin m →
      ℤ)) : iwasawaQuotientTerm F π₁ f μ = iwasawaQuotientTerm F π₂ f μ :=
  by simp only [iwasawaQuotientTerm, cartanDiag_uniformizer_indep hπ₁ hπ₂ hK μ]

/-- Uniformizer independence of `iwasawaQuotientIntegral` for right-`K₀`-invariant functions. -/
theorem iwasawaQuotientIntegral_uniformizer_indep {m : ℕ} {π₁ π₂ : Fˣ}
    (hπ₁ : IsUniformizer (K := F) π₁) (hπ₂ : IsUniformizer (K := F) π₂) {f : GL (Fin m) F → ℂ}
    (hK : ∀ (g : GL (Fin m) F), ∀ k ∈ integralSubgroup (Fin m) 𝒪[F], f (g * k) = f g) :
    iwasawaQuotientIntegral F π₁ f = iwasawaQuotientIntegral F π₂ f :=
  tsum_congr fun μ => iwasawaQuotientTerm_uniformizer_indep hπ₁ hπ₂ hK μ
end IwasawaCoordinates

/-! ### 3. Epstein–Mirabolic Schwartz Section and `GL_n × GL_n` JPSS Euler Factor -/
section GLnRankinSelberg
private lemma vecMul_single_one {R : Type*} [Semiring R] {n : ℕ} (e : Fin n) (M : Mat n R)
    (j : Fin n) : Matrix.vecMul (Pi.single e (1 : R)) M j = M e j := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single e
    (fun i _ hie => by simp [Pi.single_eq_of_ne hie]) (by simp)]; simp

/-- The unramified Schwartz indicator `Φ₀ = 1_{𝒪[F]^n} : F^n → ℂ`. -/
noncomputable def schwartzIndicatorIntegers (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (v : Fin n → F) : ℂ := by classical exact if ∀ i : Fin n, v i ∈ 𝒪[F] then 1 else 0

/-- Pointwise evaluation of `schwartzIndicatorIntegers`. -/
theorem schwartzIndicatorIntegers_apply (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (v : Fin n → F) [Decidable (∀ i : Fin n, v i ∈ 𝒪[F])] :
    schwartzIndicatorIntegers F n v = if ∀ i : Fin n, v i ∈ 𝒪[F] then 1 else 0 := by
  classical simp [schwartzIndicatorIntegers]

/-- The last standard basis row vector `e_n = (0, …, 0, 1) ∈ F^n` for `n > 0`. -/
def lastBasisRow (F : Type*) [Semiring F] {n : ℕ} (hn : 0 < n) : Fin n → F :=
  Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1

/-- Unfolding of `lastBasisRow`. -/
theorem lastBasisRow_def (F : Type*) [Semiring F] {n : ℕ} (hn : 0 < n) :
    lastBasisRow F hn = Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 := by rfl

/-- Right-multiplication by an upper-unitriangular matrix fixes the last standard basis row. -/
theorem vecMul_lastBasisRow_upperUnitriangular {F : Type*} [CommRing F] {n : ℕ} (hn : 0 < n)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    Matrix.vecMul (lastBasisRow F hn) ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      lastBasisRow F hn := by
  let e : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  funext j; rw [lastBasisRow_def, vecMul_single_one]; by_cases hje : j = e
  · subst hje; rw [Pi.single_eq_same]; exact TauCeti.UpperUnitriangularGroup.apply_diag u e
  · rw [Pi.single_eq_of_ne hje]; exact TauCeti.UpperUnitriangularGroup.isUpperTriangular u
      (Fin.lt_def.mpr (by
        have := j.isLt; have : j.1 ≠ n - 1 := fun h => hje (Fin.ext h); dsimp [e]; omega))

/-- The Schwartz indicator `1_{𝒪[F]^n}` is right-invariant under `GL_n(𝒪[F])`. -/
theorem schwartzIndicatorIntegers_vecMul_integral {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (v : Fin n → F) {k : GL (Fin n) F} (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    schwartzIndicatorIntegers F n (Matrix.vecMul v (k : Matrix (Fin n) (Fin n) F)) =
      schwartzIndicatorIntegers F n v := by
  classical
  have hiff : (∀ j : Fin n, Matrix.vecMul v (k : Mat n F) j ∈ 𝒪[F]) ↔ ∀ i : Fin n, v i ∈ 𝒪[F] :=
    ⟨fun h i => by
      have hinv : Matrix.vecMul (Matrix.vecMul v (k : Mat n F)) (↑k⁻¹ : Mat n F) = v := by
        rw [Matrix.vecMul_vecMul, show (k : Mat n F) * (↑k⁻¹ : Mat n F) = 1 from
          congrArg Units.val (mul_inv_cancel k), Matrix.vecMul_one]
      rw [← hinv, Matrix.vecMul, dotProduct]
      exact sum_mem fun j _ => mul_mem (h j) ((mem_integralSubgroup_iff.mp hk).2 j i),
    (fun hv j => by
      rw [Matrix.vecMul, dotProduct]
      exact sum_mem fun i _ => mul_mem (hv i) ((mem_integralSubgroup_iff.mp hk).1 i j))⟩
  simp only [schwartzIndicatorIntegers, hiff]
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- Local unramified Rankin–Selberg Euler factor `∏_{i, j} (1 - α_i β_j q^{-s})⁻¹`. -/
noncomputable def rankinSelbergEulerFactor {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) :
    ℂ := ∏ i : Fin n, ∏ j : Fin m, (1 - (α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹

/-- Unfolding of `rankinSelbergEulerFactor`. -/
theorem rankinSelbergEulerFactor_def {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) :
    rankinSelbergEulerFactor F α β s = ∏ i : Fin n, ∏ j : Fin m,
      (1 - (α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by rfl

/-- Local unramified zeta factor `ζ_F(s) = (1 - q^{-s})⁻¹`. -/
noncomputable def localZetaFactor (s : ℂ) : ℂ := (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹

/-- Unfolding of `localZetaFactor`. -/
theorem localZetaFactor_def (s : ℂ) :
    localZetaFactor F s = (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by rfl

/-- The `GL_n × GL_n` JPSS unramified Rankin–Selberg integrand. -/
noncomputable def glnRankinSelbergIntegrand {n : ℕ} (π : Fˣ) (ψ : AddChar F ℂ) (hn : 0 < n)
    (α β : Fin n → ℂˣ) (s : ℂ) (g : GL (Fin n) F) : ℂ :=
  unramifiedWhittaker F π ψ α g * unramifiedWhittaker F π (negAddChar ψ) β g *
    schwartzIndicatorIntegers F n (Matrix.vecMul (lastBasisRow F hn) (g : Mat n F)) *
    absDetPow F s g

/-- Pointwise evaluation of `glnRankinSelbergIntegrand`. -/
theorem glnRankinSelbergIntegrand_apply {n : ℕ} (π : Fˣ) (ψ : AddChar F ℂ) (hn : 0 < n)
    (α β : Fin n → ℂˣ) (s : ℂ) (g : GL (Fin n) F) :
    glnRankinSelbergIntegrand F π ψ hn α β s g =
      unramifiedWhittaker F π ψ α g * unramifiedWhittaker F π (negAddChar ψ) β g *
        schwartzIndicatorIntegers F n
          (Matrix.vecMul (lastBasisRow F hn) (g : Matrix (Fin n) (Fin n) F)) *
        absDetPow F s g := by rfl
variable {F}
/-- Evaluation of `Φ₀(e_n · π^μ)`: equals `1` if `μ_{n-1} ≥ 0` and `0` otherwise. -/
theorem schwartzIndicatorIntegers_lastBasisRow_cartanDiag {n : ℕ} (hn : 0 < n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (μ : Multiplicative (Fin n → ℤ)) :
    schwartzIndicatorIntegers F n
        (Matrix.vecMul (lastBasisRow F hn) (cartanDiag π μ : Matrix (Fin n) (Fin n) F)) =
      if 0 ≤ toAdd μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 1 else 0 := by
  classical
  let e : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hvec : ∀ j : Fin n, Matrix.vecMul (lastBasisRow F hn) (cartanDiag π μ : Mat n F) j =
      if e = j then (π : F) ^ (toAdd μ e) else 0 := fun j => by
    rw [lastBasisRow_def, vecMul_single_one, coe_cartanDiag, Matrix.diagonal_apply]
  have hmem : ((π : F) ^ (toAdd μ e) ∈ 𝒪[F]) ↔ 0 ≤ toAdd μ e := by
    rw [← Units.val_zpow_eq_zpow_val, mem_integer_iff_toAdd_normalizedValuation_nonneg,
      val_zpow_unif_local hπ]
  have hiff : (∀ j : Fin n, Matrix.vecMul (lastBasisRow F hn) (cartanDiag π μ : Mat n F) j ∈ 𝒪[F]) ↔
      0 ≤ toAdd μ e :=
    ⟨fun h => by have he := h e; rw [hvec e, ite_eq_left_iff.mpr fun h => absurd rfl h] at he
                 exact hmem.mp he,
      fun h0 j => by rw [hvec j]; split_ifs; exacts [hmem.mpr h0, zero_mem _]⟩
  simp only [schwartzIndicatorIntegers, hiff]; rfl

/-- Left `U_n(F)`-invariance of `glnRankinSelbergIntegrand`. -/
theorem glnRankinSelbergIntegrand_left_unipotent {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (hn : 0 < n) (α β : Fin n → ℂˣ) (s : ℂ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    glnRankinSelbergIntegrand F π ψ hn α β s ((u : GL (Fin n) F) * g) =
      glnRankinSelbergIntegrand F π ψ hn α β s g := by
  have hchar : genericUnipotentChar n ψ u * genericUnipotentChar n (negAddChar ψ) u = 1 := by
    rw [genericUnipotentChar_apply, genericUnipotentChar_apply, mul_negAddChar_apply]
  simp only [glnRankinSelbergIntegrand, uw_left hπ hψ,
    uw_left hπ (isUnramifiedAddChar_negAddChar hψ), Units.val_mul, ← Matrix.vecMul_vecMul,
    vecMul_lastBasisRow_upperUnitriangular hn u, absDetPow_mul,
    absDetPow_of_mem_upperUnitriangular F s u, one_mul]
  linear_combination (unramifiedWhittaker F π ψ α g * unramifiedWhittaker F π (negAddChar ψ) β g *
    schwartzIndicatorIntegers F n (Matrix.vecMul (lastBasisRow F hn) (g : Mat n F)) *
    absDetPow F s g) * hchar

/-- Right `GL_n(𝒪[F])`-invariance of `glnRankinSelbergIntegrand`. -/
theorem glnRankinSelbergIntegrand_right_integral {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (hn : 0 < n) (α β : Fin n → ℂˣ) (s : ℂ)
    (g : GL (Fin n) F) {k : GL (Fin n) F} (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    glnRankinSelbergIntegrand F π ψ hn α β s (g * k) =
      glnRankinSelbergIntegrand F π ψ hn α β s g := by
  simp only [glnRankinSelbergIntegrand, uw_right hπ hψ α g hk,
    uw_right hπ (isUnramifiedAddChar_negAddChar hψ) β g hk, Units.val_mul, ← Matrix.vecMul_vecMul,
    schwartzIndicatorIntegers_vecMul_integral _ hk, absDetPow_mul,
    absDetPow_of_mem_integralSubgroup F s hk, mul_one]

private lemma padZero_refl {n : ℕ} (lam : DominantNonnegWeight n) : lam.padZero le_rfl = lam := by
  ext i; exact DominantNonnegWeight.padZero_val_of_lt le_rfl lam i i.isLt

private lemma padZero_padZero {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (lam : DominantNonnegWeight a) :
    (lam.padZero hab).padZero hbc = lam.padZero (hab.trans hbc) := by
  ext i; by_cases hb : (i : ℕ) < b
  · rw [DominantNonnegWeight.padZero_val_of_lt hbc _ i hb]; by_cases ha : (i : ℕ) < a
    · rw [DominantNonnegWeight.padZero_val_of_lt hab lam ⟨i.1, hb⟩ ha,
        DominantNonnegWeight.padZero_val_of_lt (hab.trans hbc) lam i ha]
    · rw [DominantNonnegWeight.padZero_val_of_ge hab lam ⟨i.1, hb⟩ (not_lt.mp ha),
        DominantNonnegWeight.padZero_val_of_ge (hab.trans hbc) lam i (not_lt.mp ha)]
  · rw [DominantNonnegWeight.padZero_val_of_ge hbc _ i (not_lt.mp hb),
      DominantNonnegWeight.padZero_val_of_ge (hab.trans hbc) lam i (by omega)]

private lemma hasSum_cauchy_nonnegSchur_of_le {m n : ℕ} (hmn : m ≤ n)
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hαβ : ∀ i j, ‖α i * β j‖ < 1) :
    HasSum (fun lam : DominantNonnegWeight m =>
        nonnegSchurEval α (lam.padZero hmn) * nonnegSchurEval β lam)
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j)⁻¹) := by
  let e : DominantNonnegWeight (min n m) ≃ DominantNonnegWeight m :=
    ⟨fun lam => lam.padZero (min_le_right n m), fun lam => lam.padZero (le_min hmn le_rfl),
      fun lam => by dsimp only; rw [padZero_padZero, padZero_refl],
      fun lam => by dsimp only; rw [padZero_padZero, padZero_refl]⟩
  exact e.hasSum_iff.mp (by
    simpa only [Function.comp_def, e, Equiv.coe_fn_mk, padZero_padZero] using
      hasSum_cauchy_nonnegSchur hαβ)

private lemma hasSum_euler_of_dom_terms {m n : ℕ} (hmn : m ≤ n) {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    {s : ℂ} (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1)
    {t : Multiplicative (Fin m → ℤ) → ℂ}
    (hzero : ∀ μ, μ ∉ Set.range (fun lam : DominantNonnegWeight m => lam.toDominantCoweight.val) →
      t μ = 0)
    (hterm : ∀ lam : DominantNonnegWeight m, t lam.toDominantCoweight.val =
      nonnegSchurEval (fun i => (α i : ℂ)) (lam.padZero hmn) *
        nonnegSchurEval (fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) lam) :
    HasSum t (rankinSelbergEulerFactor F α β s) := by
  have hinj : Function.Injective (fun lam : DominantNonnegWeight m => lam.toDominantCoweight.val) :=
    fun _ _ h => DominantNonnegWeight.toDominantCoweight_injective m (dominantCoweight_ext h)
  rw [← hinj.hasSum_iff hzero]; simp only [Function.comp_def, hterm]
  convert hasSum_cauchy_nonnegSchur_of_le hmn (α := fun i => (α i : ℂ))
    (β := fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))
    (fun i j => by simpa [mul_assoc] using hconv i j) using 1
  simp only [rankinSelbergEulerFactor, mul_assoc]

/-- `GL_n × GL_n` JPSS Rankin–Selberg Euler factor (`HasSum` form). -/
theorem hasSum_gln_rankinSelberg_euler {n : ℕ} (hn : 0 < n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    {α β : Fin n → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    HasSum (iwasawaQuotientTerm F π (glnRankinSelbergIntegrand F π ψ hn α β s))
      (rankinSelbergEulerFactor F α β s) := by
  have hψ1 := (isUnramifiedAddChar_iff.mp hψ).1
  have hψ2 := (isUnramifiedAddChar_iff.mp (isUnramifiedAddChar_negAddChar hψ)).1
  refine hasSum_euler_of_dom_terms (le_refl n) hconv (fun μ hnot => ?_) (fun lam => ?_)
  · by_cases hdom : Antitone (toAdd μ)
    · have hneg : ¬ (0 ≤ toAdd μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := fun h0 => hnot
        ⟨⟨fun i => (toAdd μ i).toNat, fun _ _ hij => Int.toNat_le_toNat (hdom hij)⟩,
          toAdd.injective (funext fun i => by
            simpa using Int.toNat_of_nonneg (le_trans h0 (hdom (Fin.le_def.mpr (by
              have := i.isLt; dsimp; omega)))))⟩
      simp only [iwasawaQuotientTerm, glnRankinSelbergIntegrand,
        schwartzIndicatorIntegers_lastBasisRow_cartanDiag hn hπ μ,
        ite_eq_right_iff.mpr fun h => absurd h hneg, mul_zero, zero_mul]
    · simp only [iwasawaQuotientTerm, glnRankinSelbergIntegrand,
        unramifiedWhittaker_cartanDiag_not_dominant hπ hψ1 α hdom, zero_mul, mul_zero]
  · have hlast : 0 ≤ toAdd lam.toDominantCoweight.val ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      rw [DominantNonnegWeight.toAdd_toDominantCoweight]; exact Int.natCast_nonneg _
    rw [iwasawaQuotientTerm, glnRankinSelbergIntegrand,
      unramifiedWhittaker_cartanDiag_dominant hπ hψ1 α lam.toDominantCoweight,
      unramifiedWhittaker_cartanDiag_dominant hπ hψ2 β lam.toDominantCoweight,
      schwartzIndicatorIntegers_lastBasisRow_cartanDiag hn hπ lam.toDominantCoweight.val,
      ite_eq_left_iff.mpr fun h => absurd hlast h, mul_one,
      absDetPow_cartanDiag F hπ s lam.toDominantCoweight.val, ← cpow_mul_laurentSchurEval β s lam,
      padZero_refl, ← laurentSchurEval_toDominantCoweight]
    linear_combination (laurentSchurEval α lam.toDominantCoweight *
      laurentSchurEval β lam.toDominantCoweight *
      ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (∑ i : Fin n, toAdd lam.toDominantCoweight.val i)) *
      modularChar_inv_mul_half_mul_half F n lam.toDominantCoweight.val

/-- `GL_n × GL_n` JPSS Rankin–Selberg Euler factor (`tsum` form). -/
theorem iwasawaQuotientIntegral_gln_rankinSelberg {n : ℕ} (hn : 0 < n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    {α β : Fin n → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    iwasawaQuotientIntegral F π (glnRankinSelbergIntegrand F π ψ hn α β s) =
      rankinSelbergEulerFactor F α β s :=
  (hasSum_gln_rankinSelberg_euler hn hπ hψ hconv).tsum_eq
end GLnRankinSelberg

/-! ### 4. Upper-Left Block Embedding and `GL_n × GL_m` (`m < n`) JPSS Euler Factor -/
section GLnmRankinSelberg
/-- Pad an integer coweight `μ ∈ ℤ^m` with trailing zeros to `ℤ^n` for `m ≤ n`. -/
def padZeroInt {m n : ℕ} (_hmn : m ≤ n) :
    Multiplicative (Fin m → ℤ) →* Multiplicative (Fin n → ℤ) where
  toFun μ := ofAdd fun i : Fin n => if h : (i : ℕ) < m then toAdd μ ⟨i, h⟩ else 0
  map_one' := toAdd.injective <| funext fun i => by simp
  map_mul' a b := toAdd.injective <| funext fun i => by simp; split_ifs <;> simp

/-- Coordinate evaluation of `padZeroInt`. -/
@[simp, grind =] theorem toAdd_padZeroInt {m n : ℕ} (hmn : m ≤ n)
    (μ : Multiplicative (Fin m → ℤ)) (i : Fin n) :
    toAdd (padZeroInt hmn μ) i = if h : (i : ℕ) < m then toAdd μ ⟨i, h⟩ else 0 := by rfl

private def embedUpperLeftMatHom (R : Type*) [Semiring R] {m n : ℕ} (hmn : m ≤ n) :
    Mat m R →* Mat n R where
  toFun A := Matrix.of fun i j =>
    if hi : (i : ℕ) < m then if hj : (j : ℕ) < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0
  map_one' := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.one_apply]; by_cases hi : (i : ℕ) < m
    · by_cases hj : (j : ℕ) < m
      · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
      · simp [hi, hj, show i ≠ j from fun h => hj (h ▸ hi)]
    · simp [hi]
  map_mul' A B := by
    ext i j; conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]; by_cases hi : (i : ℕ) < m
    · by_cases hj : (j : ℕ) < m
      · simp only [hi, hj, ↓reduceDIte, Matrix.mul_apply]; symm
        rw [sum_fin_eq_of_zero hmn _ (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]
      · simp only [hi, hj, ↓reduceDIte]; symm
        exact Finset.sum_eq_zero fun k _ => by by_cases hk : (k : ℕ) < m <;> simp [hk]
    · simp only [hi, ↓reduceDIte]; symm
      rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki]) (by simp)]; simp [hi]

/-- Upper-left block embedding `ι_{m, n} : GL_m(R) →* GL_n(R)` sending `h ↦ diag(h, I_{n-m})`. -/
def embedUpperLeft {R : Type*} [CommRing R] {m n : ℕ} (hmn : m ≤ n) :
    GL (Fin m) R →* GL (Fin n) R := Units.map (embedUpperLeftMatHom R hmn)

/-- Entrywise evaluation of `embedUpperLeft`. -/
theorem embedUpperLeft_apply {R : Type*} [CommRing R] {m n : ℕ} (hmn : m ≤ n)
    (h : GL (Fin m) R) (i j : Fin n) :
    ((embedUpperLeft hmn h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then (h : Matrix (Fin m) (Fin m) R) ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then 1 else 0 := by rfl

/-- `embedUpperLeft` maps `U_m(R)` into `U_n(R)`. -/
theorem embedUpperLeft_mem_upperUnitriangular {R : Type*} [CommRing R] {m n : ℕ} (hmn : m ≤ n)
    (u : TauCeti.upperUnitriangularGroup (Fin m) R) :
    embedUpperLeft hmn (u : GL (Fin m) R) ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij => by
    rw [embedUpperLeft_apply]; split_ifs with hi hj heq
    · exact TauCeti.UpperUnitriangularGroup.isUpperTriangular u hij
    · rfl
    · exact absurd heq (ne_of_gt hij)
    · rfl, fun i => by
    rw [embedUpperLeft_apply]; split_ifs with hi
    · exact TauCeti.UpperUnitriangularGroup.apply_diag u ⟨i, hi⟩
    · rfl
    · exact absurd rfl ‹_›⟩

/-- Compatibility of `genericUnipotentChar` with `embedUpperLeft`. -/
theorem genericUnipotentChar_embedUpperLeft {R C : Type*} [CommRing R] [CommMonoid C]
    {m n : ℕ} (hmn : m ≤ n) (ψ : AddChar R C) (u : TauCeti.upperUnitriangularGroup (Fin m) R) :
    genericUnipotentChar n ψ
        ⟨embedUpperLeft hmn (u : GL (Fin m) R), embedUpperLeft_mem_upperUnitriangular hmn u⟩ =
      genericUnipotentChar m ψ u := by
  simp only [genericUnipotentChar_apply]; congr 1
  simp only [AutomorphicForm.superdiagSum_def, embedUpperLeft_apply]
  rw [sum_fin_eq_of_zero hmn _ (fun i hi => Finset.sum_eq_zero fun j hj => by
    have : (j : ℕ) = (i : ℕ) + 1 := (Finset.mem_filter.mp hj).2
    simp [hi, show i ≠ j from fun h => by subst h; omega])]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte, Finset.sum_filter]
  rw [sum_fin_eq_of_zero hmn _ (fun j hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]

/-- `embedUpperLeft` maps `GL_m(𝒪[F])` into `GL_n(𝒪[F])`. -/
theorem embedUpperLeft_mem_integralSubgroup {F : Type*} [Field F] [ValuativeRel F]
    {m n : ℕ} (hmn : m ≤ n) {k : GL (Fin m) F} (hk : k ∈ integralSubgroup (Fin m) 𝒪[F]) :
    embedUpperLeft hmn k ∈ integralSubgroup (Fin n) 𝒪[F] := by
  have hstep : ∀ g : GL (Fin m) F, (∀ a b, (g : Mat m F) a b ∈ 𝒪[F]) →
      ∀ i j : Fin n, ((embedUpperLeft hmn g : GL (Fin n) F) : Mat n F) i j ∈ 𝒪[F] :=
    fun g hg i j => by
      rw [embedUpperLeft_apply]; split_ifs; exacts [hg _ _, zero_mem _, one_mem _, zero_mem _]
  rw [mem_integralSubgroup_iff] at hk ⊢
  exact ⟨hstep k hk.1, by rw [← map_inv]; exact hstep k⁻¹ hk.2⟩

/-- `embedUpperLeft` sends `cartanDiag π μ` to `cartanDiag π (padZeroInt hmn μ)`. -/
theorem embedUpperLeft_cartanDiag {F : Type*} [Field F] {m n : ℕ} (hmn : m ≤ n)
    (π : Fˣ) (μ : Multiplicative (Fin m → ℤ)) :
    embedUpperLeft hmn (cartanDiag π μ) = cartanDiag π (padZeroInt hmn μ) := by
  apply Units.ext; apply Matrix.ext; intro i j; rw [embedUpperLeft_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · simp only [hi, hj, ↓reduceDIte, coe_cartanDiag, Matrix.diagonal_apply, Fin.mk.injEq,
        ← Fin.ext_iff, toAdd_padZeroInt]
    · simp [hi, hj, show i ≠ j from fun h => hj (h ▸ hi), coe_cartanDiag]
  · simp [hi, coe_cartanDiag, Matrix.diagonal_apply, toAdd_padZeroInt]
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- Exact modular half-character shift under zero-padding `m ≤ n`. -/
theorem modularHalfChar_padZeroInt {m n : ℕ} (hmn : m ≤ n) (μ : Multiplicative (Fin m → ℤ)) :
    (modularHalfChar F n (padZeroInt hmn μ) : ℂ) = (modularHalfChar F m μ : ℂ) *
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-(((n - m : ℕ) : ℤ) * ∑ i : Fin m, toAdd μ i))) := by
  rw [modularHalfChar_apply, modularHalfChar_apply, ← zpow_add₀ (sqrt_residueCard_ne_zero F)]
  congr 1; rw [← neg_add]; congr 1
  rw [sum_fin_eq_of_zero hmn _ (fun i hi => Finset.sum_eq_zero fun j hj => by
    have : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
    simp [toAdd_padZeroInt, hi, show ¬ (j : ℕ) < m by omega]),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcard : (Finset.univ.filter (fun j : Fin n => m ≤ (j : ℕ))).card = n - m := by
    conv_rhs => rw [← Finset.card_range (n - m)]
    exact Finset.card_bij (fun j _ => (j : ℕ) - m)
      (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun a ha b hb h => Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      (fun k hk => ⟨⟨m + k, by have := Finset.mem_range.mp hk; omega⟩, by simp, by dsimp; omega⟩)
  refine Finset.sum_congr rfl fun i _ => ?_
  let ii : Fin n := ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (ii < ·))
    (fun j : Fin n => (j : ℕ) < m)]
  congr 1
  · simp only [Finset.sum_filter]; rw [sum_fin_eq_of_zero hmn _ (fun j hj => by simp [hj])]
    exact Finset.sum_congr rfl fun j _ => by
      have hlt : ii < ⟨j.1, lt_of_lt_of_le j.isLt hmn⟩ ↔ i < j := Iff.rfl
      simp [hlt, i.isLt, j.isLt, toAdd_padZeroInt]
  · have hset : (Finset.univ.filter (ii < ·)).filter (fun j : Fin n => ¬ (j : ℕ) < m) =
        Finset.univ.filter (fun j : Fin n => m ≤ (j : ℕ)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun h => h.2, fun h => ⟨Fin.lt_def.mpr (by dsimp [ii]; omega), h⟩⟩
    rw [hset, Finset.sum_congr rfl (g := fun _ => toAdd μ i) fun j hj => by
      simp [toAdd_padZeroInt, i.isLt, not_lt.mpr (Finset.mem_filter.mp hj).2],
      Finset.sum_const, hcard, nsmul_eq_mul]

/-- The `GL_n × GL_m` (`m ≤ n`) JPSS unramified Rankin–Selberg integrand. -/
noncomputable def glnmRankinSelbergIntegrand {m n : ℕ} (π : Fˣ) (ψ : AddChar F ℂ)
    (hmn : m ≤ n) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) (h : GL (Fin m) F) : ℂ :=
  unramifiedWhittaker F π ψ α (embedUpperLeft hmn h) *
    unramifiedWhittaker F π (negAddChar ψ) β h * absDetPow F (s - ((n - m : ℕ) : ℂ) / 2) h

/-- Pointwise evaluation of `glnmRankinSelbergIntegrand`. -/
theorem glnmRankinSelbergIntegrand_apply {m n : ℕ} (π : Fˣ) (ψ : AddChar F ℂ)
    (hmn : m ≤ n) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) (h : GL (Fin m) F) :
    glnmRankinSelbergIntegrand F π ψ hmn α β s h =
      unramifiedWhittaker F π ψ α (embedUpperLeft hmn h) *
        unramifiedWhittaker F π (negAddChar ψ) β h *
        absDetPow F (s - ((n - m : ℕ) : ℂ) / 2) h := by rfl
variable {F}
/-- Left `U_m(F)`-invariance of `glnmRankinSelbergIntegrand`. -/
theorem glnmRankinSelbergIntegrand_left_unipotent {m n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    (hmn : m ≤ n) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ)
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) (h : GL (Fin m) F) :
    glnmRankinSelbergIntegrand F π ψ hmn α β s ((u : GL (Fin m) F) * h) =
      glnmRankinSelbergIntegrand F π ψ hmn α β s h := by
  let u' : UNG n F := ⟨embedUpperLeft hmn (u : GL (Fin m) F),
    embedUpperLeft_mem_upperUnitriangular hmn u⟩
  have hchar : genericUnipotentChar n ψ u' * genericUnipotentChar m (negAddChar ψ) u = 1 := by
    rw [genericUnipotentChar_embedUpperLeft hmn ψ u, genericUnipotentChar_apply,
      genericUnipotentChar_apply, mul_negAddChar_apply]
  simp only [glnmRankinSelbergIntegrand, map_mul, uw_left hπ (isUnramifiedAddChar_negAddChar hψ),
    absDetPow_mul, absDetPow_of_mem_upperUnitriangular F _ u, one_mul]
  change unramifiedWhittaker F π ψ α ((u' : GL (Fin n) F) * embedUpperLeft hmn h) * _ * _ = _
  rw [uw_left hπ hψ]
  linear_combination (unramifiedWhittaker F π ψ α (embedUpperLeft hmn h) *
    unramifiedWhittaker F π (negAddChar ψ) β h * absDetPow F (s - ((n - m : ℕ) : ℂ) / 2) h) * hchar

/-- Right `GL_m(𝒪[F])`-invariance of `glnmRankinSelbergIntegrand`. -/
theorem glnmRankinSelbergIntegrand_right_integral {m n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    (hmn : m ≤ n) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) (h : GL (Fin m) F)
    {k : GL (Fin m) F} (hk : k ∈ integralSubgroup (Fin m) 𝒪[F]) :
    glnmRankinSelbergIntegrand F π ψ hmn α β s (h * k) =
      glnmRankinSelbergIntegrand F π ψ hmn α β s h := by
  simp only [glnmRankinSelbergIntegrand, map_mul,
    uw_right hπ hψ α (embedUpperLeft hmn h) (embedUpperLeft_mem_integralSubgroup hmn hk),
    uw_right hπ (isUnramifiedAddChar_negAddChar hψ) β h hk, absDetPow_mul,
    absDetPow_of_mem_integralSubgroup F _ hk, mul_one]

/-- `GL_n × GL_m` (`m < n`) JPSS Rankin–Selberg Euler factor (`HasSum` form). -/
theorem hasSum_glnm_rankinSelberg_euler {m n : ℕ} (hmn : m < n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    {α : Fin n → ℂˣ} {β : Fin m → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    HasSum (iwasawaQuotientTerm F π (glnmRankinSelbergIntegrand F π ψ hmn.le α β s))
      (rankinSelbergEulerFactor F α β s) := by
  have hψ1 := (isUnramifiedAddChar_iff.mp hψ).1
  have hψ2 := (isUnramifiedAddChar_iff.mp (isUnramifiedAddChar_negAddChar hψ)).1
  refine hasSum_euler_of_dom_terms hmn.le hconv (fun μ hnot => ?_) (fun lam => ?_)
  · by_cases hdom : Antitone (toAdd (padZeroInt hmn.le μ))
    · exfalso; apply hnot
      refine ⟨⟨fun i => (toAdd μ i).toNat, fun i j hij => Int.toNat_le_toNat (by
        simpa [toAdd_padZeroInt, i.isLt, j.isLt] using
          hdom (a := ⟨i.1, lt_of_lt_of_le i.isLt hmn.le⟩)
            (b := ⟨j.1, lt_of_lt_of_le j.isLt hmn.le⟩) hij)⟩,
        toAdd.injective (funext fun i => by
          simpa using Int.toNat_of_nonneg (by
            simpa [toAdd_padZeroInt, i.isLt] using
              hdom (a := ⟨i.1, lt_of_lt_of_le i.isLt hmn.le⟩) (b := ⟨m, hmn⟩)
                (Fin.le_def.mpr (le_of_lt i.isLt))))⟩
    · simp only [iwasawaQuotientTerm, glnmRankinSelbergIntegrand, embedUpperLeft_cartanDiag,
        unramifiedWhittaker_cartanDiag_not_dominant hπ hψ1 α hdom, zero_mul, mul_zero]
  · have hpad_eq : padZeroInt hmn.le lam.toDominantCoweight.val =
        (lam.padZero hmn.le).toDominantCoweight.val := toAdd.injective (funext fun i => by
      rw [toAdd_padZeroInt, DominantNonnegWeight.toAdd_toDominantCoweight]
      by_cases hi : (i : ℕ) < m
      · simp [hi, DominantNonnegWeight.padZero_val_of_lt hmn.le lam i hi]
      · simp [hi, DominantNonnegWeight.padZero_val_of_ge hmn.le lam i (not_lt.mp hi)])
    rw [iwasawaQuotientTerm, glnmRankinSelbergIntegrand, embedUpperLeft_cartanDiag, hpad_eq,
      unramifiedWhittaker_cartanDiag_dominant hπ hψ1 α (lam.padZero hmn.le).toDominantCoweight,
      unramifiedWhittaker_cartanDiag_dominant hπ hψ2 β lam.toDominantCoweight, ← hpad_eq,
      modularHalfChar_padZeroInt F hmn.le lam.toDominantCoweight.val,
      absDetPow_cartanDiag F hπ (s - ((n - m : ℕ) : ℂ) / 2) lam.toDominantCoweight.val,
      ← cpow_mul_laurentSchurEval β s lam, ← laurentSchurEval_toDominantCoweight]
    set S : ℤ := ∑ i : Fin m, toAdd lam.toDominantCoweight.val i
    set sq := (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)
    have hhalf : (Nat.card 𝓀[F] : ℂ) ^ (((n - m : ℕ) : ℂ) / 2) = sq ^ ((n - m : ℕ) : ℤ) := by
      have hq : (0 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) := Nat.cast_nonneg _
      rw [show (Nat.card 𝓀[F] : ℂ) = ((Nat.card 𝓀[F] : ℝ) : ℂ) by simp,
        show ((n - m : ℕ) : ℂ) / 2 = ((((n - m : ℕ) : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hq, show ((n - m : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) * (n - m : ℕ) by ring,
        Real.rpow_mul hq, ← Real.sqrt_eq_rpow, Real.rpow_natCast, Complex.ofReal_pow, zpow_natCast]
    rw [show -(s - ((n - m : ℕ) : ℂ) / 2) = (-s) + ((n - m : ℕ) : ℂ) / 2 by ring,
      Complex.cpow_add _ _ (residueCard_ne_zero F), mul_zpow, hhalf, ← _root_.zpow_mul]
    have hsq : sq ^ (-(((n - m : ℕ) : ℤ) * S)) * sq ^ (((n - m : ℕ) : ℤ) * S) = 1 := by
      rw [← zpow_add₀ (sqrt_residueCard_ne_zero F), neg_add_cancel, zpow_zero]
    linear_combination (laurentSchurEval α (lam.padZero hmn.le).toDominantCoweight *
      laurentSchurEval β lam.toDominantCoweight * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ S) *
      ((sq ^ (-(((n - m : ℕ) : ℤ) * S)) * sq ^ (((n - m : ℕ) : ℤ) * S)) *
        modularChar_inv_mul_half_mul_half F m lam.toDominantCoweight.val + hsq)

/-- `GL_n × GL_m` (`m < n`) JPSS Rankin–Selberg Euler factor (`tsum` form). -/
theorem iwasawaQuotientIntegral_glnm_rankinSelberg {m n : ℕ} (hmn : m < n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ)
    {α : Fin n → ℂˣ} {β : Fin m → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    iwasawaQuotientIntegral F π (glnmRankinSelbergIntegrand F π ψ hmn.le α β s) =
      rankinSelbergEulerFactor F α β s :=
  (hasSum_glnm_rankinSelberg_euler hmn hπ hψ hconv).tsum_eq
end GLnmRankinSelberg

/-! ### 5. `GL_2 × GL_2` Projective Sum, Eisenstein / `ζ_F(2s)` Cancellation, and `ℚ_[2]` Witness -/
section GL2ProjectiveAndWitness
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- The `k`-th projective `GL_2 × GL_2` Rankin–Selberg Whittaker summand at `(k, 0)`. -/
noncomputable def gl2ProjectiveTerm (π : Fˣ) (ψ : AddChar F ℂ) (α β : Fin 2 → ℂˣ) (s : ℂ)
    (k : ℕ) : ℂ :=
  let μ := (rowWeightTwo k).toDominantCoweight.val
  ((modularChar F 2 μ : ℂ)⁻¹) * unramifiedWhittaker F π ψ α (cartanDiag π μ) *
    unramifiedWhittaker F π (negAddChar ψ) β (cartanDiag π μ) * absDetPow F s (cartanDiag π μ)
variable {F}
/-- Schur evaluation of `gl2ProjectiveTerm`. -/
theorem gl2ProjectiveTerm_eq_schur {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) (α β : Fin 2 → ℂˣ) (s : ℂ) (k : ℕ) :
    gl2ProjectiveTerm F π ψ α β s k = nonnegSchurEval (fun i => (α i : ℂ)) (rowWeightTwo k) *
      nonnegSchurEval (fun j => (β j : ℂ)) (rowWeightTwo k) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ k := by
  have hψ1 := (isUnramifiedAddChar_iff.mp hψ).1
  have hψ2 := (isUnramifiedAddChar_iff.mp (isUnramifiedAddChar_negAddChar hψ)).1
  rw [gl2ProjectiveTerm,
    unramifiedWhittaker_cartanDiag_dominant hπ hψ1 α (rowWeightTwo k).toDominantCoweight,
    unramifiedWhittaker_cartanDiag_dominant hπ hψ2 β (rowWeightTwo k).toDominantCoweight,
    absDetPow_cartanDiag F hπ s (rowWeightTwo k).toDominantCoweight.val,
    show (∑ i : Fin 2, toAdd (rowWeightTwo k).toDominantCoweight.val i) = (k : ℤ) by
      rw [Fin.sum_univ_two]; simp [rowWeightTwo_val], zpow_natCast,
    ← laurentSchurEval_toDominantCoweight, ← laurentSchurEval_toDominantCoweight]
  linear_combination (laurentSchurEval α (rowWeightTwo k).toDominantCoweight *
    laurentSchurEval β (rowWeightTwo k).toDominantCoweight * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ k) *
    modularChar_inv_mul_half_mul_half F 2 (rowWeightTwo k).toDominantCoweight.val

private def equivDominantTwo : DominantNonnegWeight 2 ≃ ℕ × ℕ where
  toFun lam := (lam.val 0 - lam.val 1, lam.val 1)
  invFun p := ⟨![p.1 + p.2, p.2], fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  left_inv lam := by
    have hle : lam.val 1 ≤ lam.val 0 := lam.antitone (by decide : (0 : Fin 2) ≤ 1)
    ext i; fin_cases i <;> simp [Nat.sub_add_cancel hle]
  right_inv p := by ext <;> simp

private lemma gl2_central_bounds {α β : Fin 2 → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    let r : ℂ := (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s))
    ‖r‖ < 1 ∧ 1 - r ≠ 0 := by
  intro r
  have hr : ‖r‖ < 1 := by
    rw [show r = ((α 0 : ℂ) * (β 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        ((α 1 : ℂ) * (β 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) by
          dsimp only [r]; rw [cpow_neg_two_mul F s]; ring, norm_mul]
    nlinarith [norm_nonneg ((α 0 : ℂ) * (β 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)),
      norm_nonneg ((α 1 : ℂ) * (β 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)), hconv 0 0, hconv 1 1]
  exact ⟨hr, sub_ne_zero.mpr fun h => hr.ne (by rw [← h, norm_one])⟩

/-- Projective `GL_2 × GL_2` Rankin–Selberg sum. -/
theorem hasSum_gl2_x_gl2_projective {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α β : Fin 2 → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    HasSum (gl2ProjectiveTerm F π ψ α β s)
      ((1 - (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ) *
        (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s))) * rankinSelbergEulerFactor F α β s) := by
  set r : ℂ := (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s))
  obtain ⟨hr_norm, h1r_ne⟩ := gl2_central_bounds hconv
  have hcauchy : HasSum (fun lam : DominantNonnegWeight 2 =>
      nonnegSchurEval (fun i => (α i : ℂ)) lam *
        nonnegSchurEval (fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) lam)
      (rankinSelbergEulerFactor F α β s) := by
    convert hasSum_cauchy_nonnegSchur_of_le (le_refl 2) (α := fun i => (α i : ℂ))
      (β := fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))
      (fun i j => by simpa [mul_assoc] using hconv i j) using 1
    · funext lam; rw [padZero_refl]
    · simp only [rankinSelbergEulerFactor, mul_assoc]
  have hprod : HasSum (fun p : ℕ × ℕ => r ^ p.2 * gl2ProjectiveTerm F π ψ α β s p.1)
      (rankinSelbergEulerFactor F α β s) := by
    refine (equivDominantTwo.symm.hasSum_iff.mpr hcauchy).congr_fun fun ⟨k, m⟩ => ?_
    have hschur : ∀ γ : Fin 2 → ℂˣ, nonnegSchurEval (fun i => (γ i : ℂ))
        (equivDominantTwo.symm (k, m)) = ((γ 0 : ℂ) * (γ 1 : ℂ)) ^ m *
          nonnegSchurEval (fun i => (γ i : ℂ)) (rowWeightTwo k) := fun γ => by
      have hcw : (equivDominantTwo.symm (k, m)).toDominantCoweight =
          shiftDominant (rowWeightTwo k).toDominantCoweight (m : ℤ) :=
        dominantCoweight_ext (toAdd.injective (funext fun i => by
          fin_cases i <;> simp [equivDominantTwo, rowWeightTwo_val]))
      rw [← laurentSchurEval_toDominantCoweight, hcw, laurentSchurEval_shift,
        laurentSchurEval_toDominantCoweight, Fin.prod_univ_two]; simp [zpow_natCast, mul_pow]
    symm
    change nonnegSchurEval (fun i => (α i : ℂ)) (equivDominantTwo.symm (k, m)) *
      nonnegSchurEval (fun j => (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))
        (equivDominantTwo.symm (k, m)) = _
    rw [← cpow_mul_laurentSchurEval, laurentSchurEval_toDominantCoweight,
      show (∑ i : Fin 2, toAdd (equivDominantTwo.symm (k, m)).toDominantCoweight.val i) =
        ((k + 2 * m : ℕ) : ℤ) by rw [Fin.sum_univ_two]; simp [equivDominantTwo]; omega,
      zpow_natCast, hschur α, hschur β, gl2ProjectiveTerm_eq_schur hπ hψ α β s k]
    dsimp only [r]; rw [cpow_neg_two_mul F s, pow_add, pow_mul]; ring
  have hsumm_k : Summable (gl2ProjectiveTerm F π ψ α β s) := by
    simpa only [Function.comp_def, pow_zero, one_mul] using
      hprod.summable.comp_injective (i := fun k : ℕ => (k, 0)) (fun _ _ h => (Prod.mk.inj h).1)
  let eSwap : (Σ _m : ℕ, ℕ) ≃ ℕ × ℕ :=
    ⟨fun x => (x.2, x.1), fun p => ⟨p.2, p.1⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have h1 := (eSwap.hasSum_iff.mpr hprod).sigma fun m => hsumm_k.hasSum.mul_left (r ^ m)
  have h2 := (hasSum_geometric_of_norm_lt_one hr_norm).mul_right
    (∑' k : ℕ, gl2ProjectiveTerm F π ψ α β s k)
  exact (show ∑' k, gl2ProjectiveTerm F π ψ α β s k = (1 - r) * rankinSelbergEulerFactor F α β s by
    rw [← h2.unique h1, mul_inv_cancel_left₀ h1r_ne]) ▸ hsumm_k.hasSum

/-- Eisenstein cancellation for `GL_2 × GL_2`. -/
theorem gl2_x_gl2_eisenstein_cancellation {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α β : Fin 2 → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (1 - (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s)))⁻¹ *
      (∑' k : ℕ, gl2ProjectiveTerm F π ψ α β s k) = rankinSelbergEulerFactor F α β s := by
  rw [(hasSum_gl2_x_gl2_projective hπ hψ hconv).tsum_eq,
    inv_mul_cancel_left₀ (gl2_central_bounds hconv).2]

/-- Trivial-central-character `ζ_F(2s)` cancellation for `GL_2 × GL_2`. -/
theorem gl2_x_gl2_trivialCentral_zeta_cancellation {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    {ψ : AddChar F ℂ} (hψ : IsUnramifiedAddChar F ψ) {α β : Fin 2 → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1)
    (hcent : (α 0 : ℂ) * (α 1 : ℂ) * (β 0 : ℂ) * (β 1 : ℂ) = 1) :
    localZetaFactor F (2 * s) * (∑' k : ℕ, gl2ProjectiveTerm F π ψ α β s k) =
      rankinSelbergEulerFactor F α β s := by
  simpa only [localZetaFactor, hcent, one_mul] using gl2_x_gl2_eisenstein_cancellation hπ hψ hconv

/-- Concrete `ℚ_[2]` witness for `GL_2 × GL_2` and `GL_3 × GL_2` at `s = 1`, `α = β = 1`. -/
private theorem gl2_x_gl2_and_gl3_x_gl2_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    let ψ₂ := padicUnramifiedAddChar 2
    localZetaFactor ℚ_[2] 2 = (4 / 3 : ℂ) ∧
    (∑' k : ℕ, gl2ProjectiveTerm ℚ_[2] π₂ ψ₂ ![1, 1] ![1, 1] 1 k) = (12 : ℂ) ∧
    iwasawaQuotientIntegral ℚ_[2] π₂
      (glnRankinSelbergIntegrand ℚ_[2] π₂ ψ₂ (by decide : 0 < 2) ![1, 1] ![1, 1] 1) = (16 : ℂ) ∧
    iwasawaQuotientIntegral ℚ_[2] π₂
      (glnmRankinSelbergIntegrand ℚ_[2] π₂ ψ₂ (by decide : 2 ≤ 3) ![1, 1, 1] ![1, 1] 1) =
      (64 : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hψ₂ := isUnramifiedAddChar_padicUnramifiedAddChar 2
  have h2m1 : ((2 : ℂ) ^ (-(1 : ℂ))) = 1 / 2 := by rw [Complex.cpow_neg, Complex.cpow_one]; norm_num
  have h2m2 : ((2 : ℂ) ^ (-(2 : ℂ))) = 1 / 4 := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  have h1₂ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℂˣ) i = 1 := fun i => by fin_cases i <;> rfl
  have h1₃ : ∀ i : Fin 3, (![1, 1, 1] : Fin 3 → ℂˣ) i = 1 := fun i => by fin_cases i <;> rfl
  have hconv : ∀ {a b : ℕ} {α : Fin a → ℂˣ} {β : Fin b → ℂˣ}, (∀ i, α i = 1) → (∀ j, β j = 1) →
      ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(1 : ℂ))‖ < 1 :=
    fun hα hβ i j => by rw [hα i, hβ j, Padic.natCard_residueField]; simp [h2m1]; norm_num
  have he22 : rankinSelbergEulerFactor ℚ_[2] ![1, 1] ![1, 1] 1 = 16 := by
    simp only [rankinSelbergEulerFactor, Padic.natCard_residueField, Nat.cast_ofNat, h2m1,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one]; norm_num
  have he32 : rankinSelbergEulerFactor ℚ_[2] ![1, 1, 1] ![1, 1] 1 = 64 := by
    simp only [rankinSelbergEulerFactor, Padic.natCard_residueField, Nat.cast_ofNat, h2m1,
      Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Units.val_one]; norm_num
  exact ⟨by simp only [localZetaFactor, Padic.natCard_residueField, Nat.cast_ofNat, h2m2]; norm_num,
    by rw [(hasSum_gl2_x_gl2_projective hπ₂ hψ₂ (hconv h1₂ h1₂)).tsum_eq, he22,
         Padic.natCard_residueField]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Nat.cast_ofNat, mul_one,
         one_mul, h2m2]; norm_num,
    by rw [iwasawaQuotientIntegral_gln_rankinSelberg (by decide : 0 < 2) hπ₂ hψ₂
         (hconv h1₂ h1₂), he22],
    by rw [iwasawaQuotientIntegral_glnm_rankinSelberg (by decide : 2 < 3) hπ₂ hψ₂
         (hconv h1₃ h1₂), he32]⟩
end GL2ProjectiveAndWitness
end PaperLib.CasselmanShalika
