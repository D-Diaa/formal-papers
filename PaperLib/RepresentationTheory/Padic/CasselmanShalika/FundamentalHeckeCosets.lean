module

public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.SchurDualCauchy
public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.Reductive.Satake
public import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.Analysis.Real.Sqrt
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Fundamental Hecke Cosets and Elementary-Symmetric Satake Transforms

Exact left-coset decomposition (`fundamentalCosetEquiv`), inversion-count modular half-character
cancellation, elementary-symmetric Satake transforms, central invertibility, and concrete `ℚ_[2]`
witnesses for the fundamental spherical Hecke operators `T_r = [K₀ · π^{ϖ_r} · K₀]` and
`T_n⁻¹ = [K₀ · π^{(-1, …, -1)} · K₀]` on `GL_n(F)` over a nonarchimedean local field `F`.
All proofs use standard Lean axioms only.
-/

public section
namespace PaperLib.CasselmanShalika

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Multiplicative (toAdd ofAdd)
open TauCeti (IsUniformizer normalizedValuation mem_integer_iff_toAdd_normalizedValuation_nonneg
  isUniformizer_def)
open Matrix.GeneralLinearGroup (integralSubgroup cartanDiag coweightHom coweightHom_apply
  exists_iwasawa_upper exists_cartan_decomp coe_cartanDiag cartanDiag_inv mem_integralSubgroup_iff
  equivIntegralSubgroup equivIntegralSubgroup_apply_val equivIntegralSubgroup_symm_apply_val
  integralSubgroup_le_ker_coweightHom cartanBasis satakeTransform_coeff_mem_le
  isUnit_satakeTransform_coeff_self)
open TauCeti.UpperTriangularGroup (diag diag_apply_val diagonalHom coe_diagonalHom diag_eq_one_iff
  upperUnitriangularGroup_le_upperTriangularGroup)
open HeckeCoset (smulOrbit mk_bot_mem_smulOrbit_iff mk_bot_eq_mk_bot)
open HeckeCosetModule (DominantCoweight iwasawaWeight wInvariantSubalgebra wOrbitAlgHom
  wOrbitAlgHom_apply)
open scoped HeckeCosetModule Pointwise

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private abbrev UTG (n : ℕ) (R : Type*) [CommRing R] := TauCeti.upperTriangularGroup (Fin n) R

private noncomputable abbrev GLInt (n : ℕ) (F : Type*) [Field F] [ValuativeRel F] :=
  integralSubgroup (Fin n) 𝒪[F]

private abbrev topEl {G : Type*} [Monoid G] (g : G) : (⊤ : Submonoid G) := ⟨g, Submonoid.mem_top g⟩

private noncomputable def sqrtResidueUnit (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : ℂˣ :=
  Units.mk0 (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne')

/-- Modular half-character `δ_B^{1/2}(λ) = (√q)^{- ∑_{i < j} (λ_i - λ_j)}` in `ℂˣ`, where
`q = Nat.card 𝓀[F]` is the residue field cardinality of the nonarchimedean local field `F`. -/
noncomputable def modularHalfChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun lam := (sqrtResidueUnit F) ^ (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    (toAdd lam i - toAdd lam j))
  map_one' := by simp
  map_mul' a b := by
    rw [show (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (toAdd (a * b) i - toAdd (a * b) j)) =
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (toAdd a i - toAdd a j)) +
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (toAdd b i - toAdd b j)) by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.sum_add_distrib, ← neg_add]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_)
        ring, _root_.zpow_add]

/-- Explicit complex value of `modularHalfChar F n lam`. -/
theorem modularHalfChar_apply (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (lam : Multiplicative (Fin n → ℤ)) :
    (modularHalfChar F n lam : ℂ) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (toAdd lam i - toAdd lam j))) := by
  dsimp [modularHalfChar]; rw [Units.val_zpow_eq_zpow_val]; rfl

/-- The spherical Satake transform on `GL_n(F)` with values in `MonoidAlgebra ℂ (ℤⁿ)`. -/
noncomputable def glSatakeTransform (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) :=
  HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)

theorem glSatakeTransform_def (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    glSatakeTransform F n = HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) := by rfl

/-- Injectivity of the spherical Satake transform on `GL_n(F)`. -/
theorem glSatakeTransform_injective (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    Function.Injective (glSatakeTransform F n) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  let _ := HeckeCosetModule.dominancePartialOrder n
  exact HeckeCosetModule.satakeTransform_injective (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
    (cartanBasis n ℂ hπ)
    (isUnit_satakeTransform_coeff_self (fun m hm => (Nat.cast_ne_zero.mpr hm.ne').isUnit) hπ
      (modularHalfChar F n))
    (satakeTransform_coeff_mem_le hπ (modularHalfChar F n))

/-- Commutativity of the spherical Hecke algebra of `GL_n(F)`. -/
theorem glHecke_mul_comm (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    (f₁ f₂ : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    f₁ * f₂ = f₂ * f₁ :=
  glSatakeTransform_injective F n (by rw [map_mul, map_mul, mul_comm])

/-- The Satake character `𝕋(GL_n(F), K₀) →ₐ[ℂ] ℂ` attached to Satake parameters `α : Fin n → ℂˣ`. -/
noncomputable def glSatakeChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (α : Fin n → ℂˣ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] ℂ :=
  (MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
    ((Units.coeHom ℂ).comp (satakeCoweightChar α))).comp (glSatakeTransform F n)

theorem glSatakeChar_apply (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (α : Fin n → ℂˣ)
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    glSatakeChar F α T = MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
      ((Units.coeHom ℂ).comp (satakeCoweightChar α)) (glSatakeTransform F n T) := by rfl

theorem glSatakeChar_eq_wOrbitAlgHom (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (α : Fin n → ℂˣ)
    (T : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
    (hT : glSatakeTransform F n T ∈
      wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ))) :
    glSatakeChar F α T = wOrbitAlgHom ℂ (W := Equiv.Perm (Fin n)) (satakeCoweightChar α)
      ⟨glSatakeTransform F n T, hT⟩ := by
  rw [wOrbitAlgHom_apply, glSatakeChar_apply]

/-! ### 1. Fundamental and Indicator Coweights -/

/-- The indicator coweight `1_S ∈ ℤⁿ` (viewed multiplicatively) of a subset `S ⊆ Fin n`. -/
def indicatorCoweight {n : ℕ} (S : Finset (Fin n)) : Multiplicative (Fin n → ℤ) :=
  ofAdd (fun i => if i ∈ S then 1 else 0)

theorem indicatorCoweight_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorCoweight S = ofAdd (fun i => if i ∈ S then 1 else 0) := by rfl

@[simp] theorem toAdd_indicatorCoweight {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    toAdd (indicatorCoweight S) i = if i ∈ S then 1 else 0 := by rfl

@[simp] theorem indicatorCoweight_empty (n : ℕ) : indicatorCoweight (∅ : Finset (Fin n)) = 1 :=
  toAdd.injective <| funext fun _ => by simp

@[simp] theorem indicatorCoweight_univ (n : ℕ) :
    indicatorCoweight (Finset.univ : Finset (Fin n)) = ofAdd (fun _ : Fin n => (1 : ℤ)) :=
  toAdd.injective <| funext fun _ => by simp

theorem indicatorCoweight_injective {n : ℕ} :
    Function.Injective (indicatorCoweight (n := n)) := fun S T h => by
  ext i; have hi := congrFun (congrArg toAdd h) i; simp only [toAdd_indicatorCoweight] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

theorem addIndicatorCoweight_eq_mul {n : ℕ} (lam : Multiplicative (Fin n → ℤ))
    (S : Finset (Fin n)) : addIndicatorCoweight lam S = lam * indicatorCoweight S :=
  toAdd.injective <| funext fun i => by simp [toAdd_addIndicatorCoweight, toAdd_mul]

/-- The `r`-th fundamental dominant coweight `ϖ_r = (1, …, 1, 0, …, 0)` (`r` ones) of rank `n`. -/
def fundamentalCoweight (n r : ℕ) : DominantCoweight n where
  val := ofAdd (fun i => if (i : ℕ) < r then 1 else 0)
  antitone i j hij := by
    change (if (j : ℕ) < r then (1 : ℤ) else 0) ≤ if (i : ℕ) < r then 1 else 0
    have : (i : ℕ) ≤ (j : ℕ) := hij; split_ifs <;> omega

@[simp] theorem toAdd_fundamentalCoweight (n r : ℕ) (i : Fin n) :
    toAdd (fundamentalCoweight n r).val i = if (i : ℕ) < r then 1 else 0 := by rfl

/-- The `r`-th fundamental spherical Hecke operator `T_r = [K₀ · π^{ϖ_r} · K₀]` on `GL_n(F)`. -/
noncomputable def fundamentalHeckeElem (F : Type*) [Field F] [ValuativeRel F]
    {n : ℕ} (π : Fˣ) (r : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ :=
  HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F])
    (integralSubgroup (Fin n) 𝒪[F]) ⟨cartanDiag π (fundamentalCoweight n r).val, ⟨⟩⟩) 1

theorem fundamentalHeckeElem_def (F : Type*) [Field F] [ValuativeRel F]
    {n : ℕ} (π : Fˣ) (r : ℕ) :
    fundamentalHeckeElem F π r = HeckeCosetModule.single ℂ (HeckeCoset.mk
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
      ⟨cartanDiag π (fundamentalCoweight n r).val, Submonoid.mem_top _⟩) 1 := by rfl

/-- The inverse central spherical Hecke operator `[K₀ · π^{(-1, …, -1)} · K₀]` on `GL_n(F)`. -/
noncomputable def centralInvHeckeElem (F : Type*) [Field F] [ValuativeRel F]
    {n : ℕ} (π : Fˣ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ :=
  HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F])
    (integralSubgroup (Fin n) 𝒪[F]) ⟨cartanDiag π (ofAdd fun _ : Fin n => (-1 : ℤ)), ⟨⟩⟩) 1

theorem centralInvHeckeElem_def (F : Type*) [Field F] [ValuativeRel F]
    {n : ℕ} (π : Fˣ) :
    centralInvHeckeElem F π = HeckeCosetModule.single ℂ (HeckeCoset.mk
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
      ⟨cartanDiag π (ofAdd fun _ : Fin n => (-1 : ℤ)), Submonoid.mem_top _⟩) 1 := by rfl

/-! ### 2. Inversion Counts and Modular Half-Character Cancellation -/
/-- The finite set of inversion pairs `(i, j)` of `S ⊆ Fin n` with `i < j`, `i ∈ S`, `j ∉ S`. -/
def invPairs {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)

theorem invPairs_def {n : ℕ} (S : Finset (Fin n)) : invPairs S =
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S) := by rfl

@[simp] theorem mem_invPairs {n : ℕ} {S : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ invPairs S ↔ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S := by simp [invPairs]

/-- The number of inversion pairs `(i, j)` of `S` with `i < j`, `i ∈ S`, `j ∉ S`. -/
def invCount {n : ℕ} (S : Finset (Fin n)) : ℕ := (invPairs S).card

theorem invCount_def {n : ℕ} (S : Finset (Fin n)) : invCount S = (invPairs S).card := by rfl

/-- The number of non-inversion pairs `(i, j)` of `S` with `i < j`, `i ∉ S`, `j ∈ S`. -/
def nonInvCount {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S)).card

theorem nonInvCount_def {n : ℕ} (S : Finset (Fin n)) : nonInvCount S =
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S)).card := by rfl

theorem invCount_add_nonInvCount {n : ℕ} (S : Finset (Fin n)) :
    invCount S + nonInvCount S = S.card * (n - S.card) := by
  have hA : invPairs S = (S ×ˢ Sᶜ).filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    ext p; simp [Finset.mem_product, Finset.mem_compl]; tauto
  have hB : nonInvCount S = ((S ×ˢ Sᶜ).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).card :=
    Finset.card_bij (fun p _ => p.swap)
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                      simp [Finset.mem_product, Finset.mem_compl, hp.2.1, hp.2.2, le_of_lt hp.1])
      (fun _ _ _ _ h => Prod.swap_injective h)
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
                      exact ⟨p.swap, by simp [hp.1.1, hp.1.2, lt_of_le_of_ne (not_lt.mp hp.2)
                        (fun h => hp.1.2 (h.symm ▸ hp.1.1))], Prod.swap_swap p⟩)
  rw [invCount, hA, hB, Finset.card_filter_add_card_filter_not, Finset.card_product,
    Finset.card_compl, Fintype.card_fin]

theorem sum_sub_indicatorCoweight {n : ℕ} (S : Finset (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      (toAdd (indicatorCoweight S) i - toAdd (indicatorCoweight S) j)) =
      (invCount S : ℤ) - (nonInvCount S : ℤ) := by
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      (toAdd (indicatorCoweight S) i - toAdd (indicatorCoweight S) j)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        ((if p.1 ∈ S then (1 : ℤ) else 0) - (if p.2 ∈ S then 1 else 0)) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]; simp
  rw [h1, Finset.sum_congr rfl fun p _ => show ((if p.1 ∈ S then (1 : ℤ) else 0) -
      (if p.2 ∈ S then 1 else 0)) = (if p.1 ∈ S ∧ p.2 ∉ S then (1 : ℤ) else 0) -
      (if p.1 ∉ S ∧ p.2 ∈ S then (1 : ℤ) else 0) by
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2],
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, Finset.filter_filter,
    Finset.filter_filter, invCount, invPairs, nonInvCount]

theorem card_pow_mul_modularHalfChar_indicatorCoweight (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (S : Finset (Fin n)) :
    ((Nat.card 𝓀[F] : ℂ) ^ (invCount S)) * (modularHalfChar F n (indicatorCoweight S) : ℂ) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (S.card * (n - S.card))) := by
  set s : ℂ := (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)
  have hs_ne : s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have hs_sq : s ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
    simp only [s, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [modularHalfChar_apply, sum_sub_indicatorCoweight, ← hs_sq, ← pow_mul, ← zpow_natCast,
    ← zpow_add₀ hs_ne, show ((2 * invCount S : ℕ) : ℤ) + -((invCount S : ℤ) - (nonInvCount S : ℤ)) =
      ((S.card * (n - S.card) : ℕ) : ℤ) by have := invCount_add_nonInvCount S; omega, zpow_natCast]

/-! ### 3. Residue Section, Canonical Unipotent Representatives, and Left-Coset Bijection -/
private def invPairMat {R : Type*} [Zero R] [One R] {n : ℕ} (S : Finset (Fin n))
    (a : invPairs S → R) : Mat n R :=
  Matrix.of fun i j => if i = j then 1 else if h : (i, j) ∈ invPairs S then a ⟨(i, j), h⟩ else 0

private lemma invPairMat_isUpperUnitriangular {R : Type*} [Zero R] [One R] {n : ℕ}
    (S : Finset (Fin n)) (a : invPairs S → R) : (invPairMat S a).IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij => by
    have hne : i ≠ j := ne_of_gt hij
    have hnot : (i, j) ∉ invPairs S := fun h => not_lt_of_gt hij (mem_invPairs.mp h).1
    simp only [invPairMat, Matrix.of_apply, hne, hnot, ↓reduceIte, ↓reduceDIte],
    fun i => by simp [invPairMat]⟩

private lemma invPairMat_mul {R : Type*} [Ring R] {n : ℕ} (S : Finset (Fin n))
    (a b : invPairs S → R) : invPairMat S a * invPairMat S b = invPairMat S (a + b) := by
  ext i j; rw [Matrix.mul_apply]; conv_rhs => rw [invPairMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single i (fun k _ hki => by
      simp only [invPairMat, Matrix.of_apply, Ne.symm hki, hki, ↓reduceIte]; split_ifs with h1 h2
      · exact absurd (mem_invPairs.mp h2).1 (lt_asymm (mem_invPairs.mp h1).1)
      all_goals simp) (by simp)]; simp [invPairMat]
  · simp only [hij, ↓reduceIte]
    have hterm : ∀ k : Fin n, invPairMat S a i k * invPairMat S b k j =
        (if k = i then (if h : (i, j) ∈ invPairs S then b ⟨(i, j), h⟩ else 0) else 0) +
        (if k = j then (if h : (i, j) ∈ invPairs S then a ⟨(i, j), h⟩ else 0) else 0) := fun k => by
      simp only [invPairMat, Matrix.of_apply]; by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij, Ne.symm hij]
        · simp only [hki, Ne.symm hki, hkj, ↓reduceIte, add_zero]; split_ifs with h1 h2
          · exact absurd (mem_invPairs.mp h2).2.1 (mem_invPairs.mp h1).2.2
          all_goals simp
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, Pi.add_apply]
    split_ifs <;> simp [add_comm]

private lemma card_filter_fin_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m)).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  exact Finset.card_bij (fun i _ => (i : ℕ))
    (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
      by simp [Finset.mem_range.mp hk], rfl⟩)

private lemma eq_indicator_of_zero_one {n : ℕ} (f : Fin n → ℤ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (i : Fin n) :
    f i = toAdd (indicatorCoweight (Finset.univ.filter fun j => f j = 1)) i := by
  have := h0 i; have := h1 i; rw [toAdd_indicatorCoweight]; split_ifs with h
  · exact (Finset.mem_filter.mp h).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega

private lemma dominantCoweight_eq_fundamental_of_zero_one {n r : ℕ} (lam : DominantCoweight n)
    (h0 : ∀ i : Fin n, 0 ≤ toAdd lam.val i) (h1 : ∀ i : Fin n, toAdd lam.val i ≤ 1)
    (hsum : ∑ i : Fin n, toAdd lam.val i = (r : ℤ)) : lam = fundamentalCoweight n r := by
  let T : Finset (Fin n) := Finset.univ.filter (fun i => toAdd lam.val i = 1)
  have hval : ∀ i, toAdd lam.val i = if i ∈ T then 1 else 0 := eq_indicator_of_zero_one _ h0 h1
  have hcard : T.card = r := by
    have : ∑ i : Fin n, toAdd lam.val i = (T.card : ℤ) := by simp_rw [hval, Finset.sum_boole]; simp
    omega
  have hdown : ∀ {i j : Fin n}, i ≤ j → j ∈ T → i ∈ T := fun {i j} hij hj => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := lam.antitone hij; have := h1 i; omega
  have hT_eq : ∀ i : Fin n, i ∈ T ↔ (i : ℕ) < r := fun i => ⟨fun hi => by
    have hle := Finset.card_le_card (show Finset.univ.filter (fun j : Fin n => (j : ℕ) < i + 1) ⊆ T
      from fun j hj => hdown (Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2) hi)
    rw [card_filter_fin_lt (Nat.succ_le_of_lt i.isLt)] at hle; omega,
   fun hi => by_contra fun hni => by
    have hle := Finset.card_le_card (show T ⊆ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i)
      from fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by_contra fun hge => hni (hdown (not_lt.mp hge) hj)⟩)
    rw [card_filter_fin_lt (le_of_lt i.isLt)] at hle; omega⟩
  cases lam; congr 1; apply toAdd.injective; ext i; rw [hval i]; simp [hT_eq i]

private lemma sum_subtype_powersetCard {α : Type*} [AddCommMonoid α] {n r : ℕ}
    (f : Finset (Fin n) → α) : ∑ S : {S : Finset (Fin n) // S.card = r}, f S.1 =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, f S :=
  Finset.sum_bij (fun S _ => S.1)
    (fun S _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun S hS => ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

private lemma eval_esymm_eq_sum_powersetCard {n r : ℕ} (u : Fin n → ℂ) :
    MvPolynomial.eval u (MvPolynomial.esymm (Fin n) ℂ r) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, u i := by
  rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]; simp_rw [map_prod, MvPolynomial.eval_X]
  exact sum_subtype_powersetCard (fun S => ∏ i ∈ S, u i)

private lemma cartanDiag_mem_upperTriangular {F : Type*} [Field F] {n : ℕ} (π : Fˣ)
    (lam : Multiplicative (Fin n → ℤ)) : cartanDiag π lam ∈ UTG n F :=
  TauCeti.UpperTriangularGroup.mem_iff.mpr fun _ _ hij =>
    coe_cartanDiag π lam ▸ Matrix.diagonal_apply_ne _ (ne_of_gt hij)

/-- A section `𝓀[F] → 𝒪[F]` of the residue map sending `0` to `0`. -/
noncomputable def residueSection (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x : 𝓀[F]) : 𝒪[F] := by
  classical exact if x = 0 then 0 else
    Classical.choose (IsLocalRing.residue_surjective (R := 𝒪[F]) x)

@[simp] theorem residueSection_zero (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : residueSection F 0 = 0 := by classical simp [residueSection]

/-- The canonical upper-unitriangular matrix `1 + N_c` indexed by `c : invPairs S → 𝓀[F]`, where
`(N_c)_{i, j} = residueSection F (c (i, j))` for `(i, j) ∈ invPairs S` and `0` otherwise. -/
noncomputable def fundamentalCosetUnipotent (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) : TauCeti.upperUnitriangularGroup (Fin n) F :=
  ⟨(invPairMat_isUpperUnitriangular S (fun p => ((residueSection F (c p) : 𝒪[F]) : F))).toGL,
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩
section ValuativeHelpers
variable {F : Type*} [Field F] [ValuativeRel F]
private lemma mat_mul_mem_integers {n : ℕ} {A B : Mat n F} (hA : ∀ i j, A i j ∈ 𝒪[F])
    (hB : ∀ i j, B i j ∈ 𝒪[F]) : ∀ i j, (A * B) i j ∈ 𝒪[F] := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

private lemma smul_mat_mul_mem_integers {n : ℕ} {c : F} {A B : Mat n F}
    (hA : ∀ i j, c * A i j ∈ 𝒪[F]) (hB : ∀ i j, B i j ∈ 𝒪[F]) : ∀ i j, c * (A * B) i j ∈ 𝒪[F] :=
  fun i j => by simpa [Matrix.smul_mul] using mat_mul_mem_integers (A := c • A) hA hB i j

private lemma mat_mul_smul_mem_integers {n : ℕ} {c : F} {A B : Mat n F}
    (hA : ∀ i j, A i j ∈ 𝒪[F]) (hB : ∀ i j, c * B i j ∈ 𝒪[F]) : ∀ i j, c * (A * B) i j ∈ 𝒪[F] :=
  fun i j => by simpa [Matrix.mul_smul] using mat_mul_mem_integers (B := c • B) hA hB i j

private lemma doubleCoset_int_bounds {n : ℕ} {π : Fˣ} {g d k₁ k₂ : GL (Fin n) F}
    (hk₁ : k₁ ∈ GLInt n F) (hk₂ : k₂ ∈ GLInt n F) (hgeq : g = k₁ * d * k₂)
    (hd : ∀ i j : Fin n, (d : Mat n F) i j ∈ 𝒪[F])
    (hdinv : ∀ i j : Fin n, (π : F) * (↑d⁻¹ : Mat n F) i j ∈ 𝒪[F]) :
    (∀ i j : Fin n, (g : Mat n F) i j ∈ 𝒪[F]) ∧
    (∀ i j : Fin n, (π : F) * (↑g⁻¹ : Mat n F) i j ∈ 𝒪[F]) :=
  ⟨by rw [hgeq, Units.val_mul, Units.val_mul]
      exact mat_mul_mem_integers (mat_mul_mem_integers (mem_integralSubgroup_iff.mp hk₁).1 hd)
        (mem_integralSubgroup_iff.mp hk₂).1,
   by rw [show g⁻¹ = k₂⁻¹ * d⁻¹ * k₁⁻¹ by rw [hgeq]; group, Units.val_mul, Units.val_mul]
      exact smul_mat_mul_mem_integers (mat_mul_smul_mem_integers
        (mem_integralSubgroup_iff.mp hk₂).2 hdinv) (mem_integralSubgroup_iff.mp hk₁).2⟩

private lemma mem_integral_of_isUpperUnitriangular_mem {n : ℕ} {g : GL (Fin n) F}
    (hu : (g : Mat n F).IsUpperUnitriangular) (hi : ∀ i j, (g : Mat n F) i j ∈ 𝒪[F]) :
    g ∈ GLInt n F := by
  let M : Mat n 𝒪[F] := Matrix.of fun i j => ⟨(g : Mat n F) i j, hi i j⟩
  have hM : M.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun i j hij => Subtype.ext (hu.isUpperTriangular hij), fun i => Subtype.ext (hu.apply_diag i)⟩
  have heq : (equivIntegralSubgroup (Fin n) 𝒪[F] hM.toGL).1 = g := Units.ext (Matrix.ext fun i j =>
    by rw [equivIntegralSubgroup_apply_val]; change ((hM.toGL : Mat n 𝒪[F]) i j : F) = _
       rw [Matrix.IsUpperUnitriangular.coe_toGL]; rfl)
  exact heq ▸ (equivIntegralSubgroup (Fin n) 𝒪[F] hM.toGL).2

private lemma inv_mul_mem_integers_of_upper_bounds {n : ℕ} {π : Fˣ} (S : Finset (Fin n))
    {M : GL (Fin n) F} (hM_tri : M ∈ UTG n F)
    (hMinv_int : ∀ i j : Fin n, (π : F) * (↑M⁻¹ : Mat n F) i j ∈ 𝒪[F])
    (hM_diag : ∀ i : Fin n, (M : Mat n F) i i = (π : F) ^ (toAdd (indicatorCoweight S) i))
    (hM_invPair : ∀ {i j : Fin n}, (i, j) ∈ invPairs S → (π : F)⁻¹ * (M : Mat n F) i j ∈ 𝒪[F]) :
    ∀ (d : ℕ) (i j : Fin n), i ∈ S → (j : ℕ) - (i : ℕ) = d →
      (π : F)⁻¹ * (M : Mat n F) i j ∈ 𝒪[F] := by
  let uM : UTG n F := ⟨M, hM_tri⟩; let MM : Mat n F := M; let Q : Mat n F := (π : F) • (↑M⁻¹)
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hiS hdiff; by_cases hji : j < i
    · rw [TauCeti.UpperTriangularGroup.isUpperTriangular uM hji, mul_zero]; exact zero_mem _
    · by_cases hij : i = j
      · subst hij; rw [hM_diag i, toAdd_indicatorCoweight,
          ite_eq_left_iff.mpr fun h => absurd hiS h, zpow_one, inv_mul_cancel₀ π.ne_zero]
        exact one_mem _
      · have hlt : i < j := lt_of_le_of_ne (not_lt.mp hji) hij; by_cases hjS : j ∈ S
        · let R := Finset.univ.filter (fun k : Fin n => k < j)
          have hMQ : (MM * Q) i j = 0 := by
            rw [show MM * Q = (π : F) • 1 by simp only [MM, Q, Matrix.mul_smul,
                show (M : Mat n F) * (↑M⁻¹ : Mat n F) =
                  1 from congrArg Units.val (mul_inv_cancel M)],
              Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
          have hQ_jj : Q j j = 1 := by
            have h1 := diag_apply_val uM⁻¹ j
            rw [map_inv, Pi.inv_apply, show diag uM j = π from Units.ext (by
              rw [diag_apply_val, hM_diag j, toAdd_indicatorCoweight,
                ite_eq_left_iff.mpr fun h => absurd hjS h, zpow_one])] at h1
            change (π : F) * ((↑M⁻¹ : Mat n F) j j) = 1
            rw [show (↑M⁻¹ : Mat n F) j j = (π : F)⁻¹ by
              simpa [Units.val_inv_eq_inv_val] using h1.symm, mul_inv_cancel₀ π.ne_zero]
          have hsum_zero : MM i j + ∑ k ∈ R, MM i k * Q k j = 0 := by
            rw [← hMQ, Matrix.mul_apply, ← Finset.add_sum_erase (s := (Finset.univ : Finset _))
              (f := fun k => MM i k * Q k j) (Finset.mem_univ j), hQ_jj, mul_one]
            congr 1; refine Finset.sum_subset (fun k hk => Finset.mem_erase.mpr
              ⟨ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩) fun k hk hnot => ?_
            have h0 : (↑M⁻¹ : Mat n F) k j = 0 := TauCeti.UpperTriangularGroup.isUpperTriangular
              uM⁻¹ (lt_of_le_of_ne (not_lt.mp fun h => hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_univ k, h⟩)) (Finset.mem_erase.mp hk).1.symm)
            change MM i k * ((π : F) * (↑M⁻¹ : Mat n F) k j) = 0; simp [h0]
          rw [show (π : F)⁻¹ * MM i j = -(∑ k ∈ R, ((π : F)⁻¹ * MM i k) * Q k j) by
            rw [eq_neg_of_add_eq_zero_left hsum_zero, mul_neg, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun k _ => by ring]
          refine neg_mem (sum_mem fun k hk => mul_mem ?_ (hMinv_int k j))
          have hkj : k < j := (Finset.mem_filter.mp hk).2; by_cases hki : k < i
          · dsimp only [MM]; rw [TauCeti.UpperTriangularGroup.isUpperTriangular uM hki, mul_zero]
            exact zero_mem _
          · exact ih ((k : ℕ) - (i : ℕ)) (by omega) i k hiS rfl
        · exact hM_invPair (mem_invPairs.mpr ⟨hlt, hiS, hjS⟩)
end ValuativeHelpers
section LocalFieldTheory
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
@[simp] theorem residue_residueSection (x : 𝓀[F]) :
    IsLocalRing.residue 𝒪[F] (residueSection F x) = x := by
  classical by_cases hx : x = 0
  · subst hx; simp [residueSection]
  · simp only [residueSection, hx, ↓reduceIte]
    exact Classical.choose_spec (IsLocalRing.residue_surjective (R := 𝒪[F]) x)

private lemma uniformizer_mem_integers {π : Fˣ} (hπ : IsUniformizer (K := F) π) :
    (π : F) ∈ 𝒪[F] := by
  rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, (isUniformizer_def π).mp hπ, toAdd_ofAdd]
  omega

private lemma residue_eq_iff_inv_mul_sub_mem {π : Fˣ} (hπ : IsUniformizer (K := F) π) (a b : 𝒪[F]) :
    IsLocalRing.residue 𝒪[F] a = IsLocalRing.residue 𝒪[F] b ↔
      (π : F)⁻¹ * ((a : F) - (b : F)) ∈ 𝒪[F] := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hmax : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr
  rw [hmax, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hdiv => ?_⟩
  · have hca : ((a : F) - (b : F)) = (π : F) * (c : F) := by
      have := congrArg (fun x : 𝒪[F] => (x : F)) hc
      simpa [hϖ_eq] using this
    rw [hca, inv_mul_cancel_left₀ π.ne_zero]; exact c.2
  · refine ⟨⟨(π : F)⁻¹ * ((a : F) - (b : F)), hdiv⟩, Subtype.ext ?_⟩
    change ((a : F) - (b : F)) = (ϖ : F) * ((π : F)⁻¹ * ((a : F) - (b : F)))
    rw [hϖ_eq, mul_inv_cancel_left₀ π.ne_zero]

private lemma fundamentalCosetUnipotent_coe {n : ℕ} (S : Finset (Fin n)) (c : invPairs S → 𝓀[F]) :
    ((fundamentalCosetUnipotent F S c : GL (Fin n) F) : Mat n F) =
      invPairMat S (fun p => ((residueSection F (c p) : 𝒪[F]) : F)) :=
  Matrix.IsUpperUnitriangular.coe_toGL _

theorem coe_fundamentalCosetUnipotent_apply {n : ℕ} (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) (i j : Fin n) :
    ((fundamentalCosetUnipotent F S c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      if i = j then 1
      else if h : (i, j) ∈ invPairs S then ((residueSection F (c ⟨(i, j), h⟩) : 𝒪[F]) : F)
      else 0 := by rw [fundamentalCosetUnipotent_coe]; rfl

private lemma fundamentalCosetUnipotent_inv_coe {n : ℕ} (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) :
    (((fundamentalCosetUnipotent F S c)⁻¹ : GL (Fin n) F) : Mat n F) =
      invPairMat S (-(fun p => ((residueSection F (c p) : 𝒪[F]) : F))) := by
  let a : invPairs S → F := fun p => ((residueSection F (c p) : 𝒪[F]) : F)
  have hUV : invPairMat S a * invPairMat S (-a) = 1 := by
    rw [invPairMat_mul]; ext p q; simp [invPairMat, Matrix.one_apply]
  have hUinv : (((fundamentalCosetUnipotent F S c)⁻¹ : GL (Fin n) F) : Mat n F) * invPairMat S a =
      1 := fundamentalCosetUnipotent_coe S c ▸
    congrArg Units.val (inv_mul_cancel (fundamentalCosetUnipotent F S c : GL (Fin n) F))
  simpa [Matrix.mul_assoc, hUV] using congrArg (· * invPairMat S (-a)) hUinv

theorem coe_fundamentalCosetUnipotent_inv_apply {n : ℕ} (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) (i j : Fin n) :
    (((fundamentalCosetUnipotent F S c)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      if i = j then 1
      else if h : (i, j) ∈ invPairs S then -((residueSection F (c ⟨(i, j), h⟩) : 𝒪[F]) : F)
      else 0 := by rw [fundamentalCosetUnipotent_inv_coe]; rfl

theorem fundamentalCosetUnipotent_mul_inv {n : ℕ} (S : Finset (Fin n))
    (c c' : invPairs S → 𝓀[F]) (i j : Fin n) :
    (((fundamentalCosetUnipotent F S c : GL (Fin n) F)⁻¹ *
        (fundamentalCosetUnipotent F S c' : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F) i j =
      if i = j then 1
      else if h : (i, j) ∈ invPairs S then
        ((residueSection F (c' ⟨(i, j), h⟩) : 𝒪[F]) : F) -
          ((residueSection F (c ⟨(i, j), h⟩) : 𝒪[F]) : F)
      else 0 := by
  change ((((fundamentalCosetUnipotent F S c)⁻¹ : GL (Fin n) F) : Mat n F) *
      ((fundamentalCosetUnipotent F S c' : GL (Fin n) F) : Mat n F)) i j = _
  rw [fundamentalCosetUnipotent_inv_coe, fundamentalCosetUnipotent_coe, invPairMat_mul, invPairMat,
    Matrix.of_apply]; simp only [Pi.add_apply, Pi.neg_apply]; split_ifs <;> ring

private lemma unipotent_mem_GLInt {n : ℕ} (S : Finset (Fin n)) (c : invPairs S → 𝓀[F]) :
    (fundamentalCosetUnipotent F S c : GL (Fin n) F) ∈ GLInt n F :=
  mem_integral_of_isUpperUnitriangular_mem
    (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular _) fun i j => by
      rw [coe_fundamentalCosetUnipotent_apply]; split_ifs
      exacts [one_mem _, (residueSection F _).2, zero_mem _]

private lemma cartanDiag_bool_mem_integers {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (P : Fin n → Prop) [DecidablePred P] :
    let lam : Multiplicative (Fin n → ℤ) := ofAdd (fun i => if P i then 1 else 0)
    (∀ i j : Fin n, (cartanDiag π lam : Mat n F) i j ∈ 𝒪[F]) ∧
    (∀ i j : Fin n, (π : F) * (↑(cartanDiag π lam)⁻¹ : Mat n F) i j ∈ 𝒪[F]) := by
  have hπ_int := uniformizer_mem_integers hπ; refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [coe_cartanDiag, Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [toAdd_ofAdd]; split_ifs <;> simp [hπ_int, one_mem]
    · exact zero_mem _
  · rw [cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [toAdd_inv, Pi.neg_apply, toAdd_ofAdd]; split_ifs <;> simp [one_mem, hπ_int]
    · simp [zero_mem]

/-- The canonical upper-triangular left-coset representative `u_c · π^{1_S} ∈ GL_n(F)`. -/
noncomputable def fundamentalCosetRep {n : ℕ} (π : Fˣ) (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) : GL (Fin n) F :=
  (fundamentalCosetUnipotent F S c : GL (Fin n) F) * cartanDiag π (indicatorCoweight S)

theorem fundamentalCosetRep_def {n : ℕ} (π : Fˣ) (S : Finset (Fin n)) (c : invPairs S → 𝓀[F]) :
    fundamentalCosetRep π S c =
      (fundamentalCosetUnipotent F S c : GL (Fin n) F) * cartanDiag π (indicatorCoweight S) := by
  rfl

theorem fundamentalCosetRep_mem_upperTriangular {n : ℕ} (π : Fˣ) (S : Finset (Fin n))
    (c : invPairs S → 𝓀[F]) : fundamentalCosetRep π S c ∈ TauCeti.upperTriangularGroup (Fin n) F :=
  Subgroup.mul_mem _
    (upperUnitriangularGroup_le_upperTriangularGroup (fundamentalCosetUnipotent F S c).2)
    (cartanDiag_mem_upperTriangular π (indicatorCoweight S))

theorem iwasawaWeight_fundamentalCosetRep {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (S : Finset (Fin n)) (c : invPairs S → 𝓀[F]) :
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
        ⟨fundamentalCosetRep π S c, Submonoid.mem_top _⟩) = indicatorCoweight S := by
  rw [HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (hBK := _)
    (integralSubgroup_le_ker_coweightHom (F := F) n)
    (fundamentalCosetRep_mem_upperTriangular π S c) (Subgroup.one_mem _) (mul_one _).symm]
  let uB : UTG n F :=
    ⟨_, upperUnitriangularGroup_le_upperTriangularGroup (fundamentalCosetUnipotent F S c).2⟩
  let dB : UTG n F :=
    ⟨cartanDiag π (indicatorCoweight S), cartanDiag_mem_upperTriangular π (indicatorCoweight S)⟩
  change coweightHom F n (uB * dB) = _; rw [map_mul]; apply toAdd.injective; ext i
  rw [toAdd_mul, Pi.add_apply, coweightHom_apply, coweightHom_apply,
    show diag uB i = 1 from congrFun ((diag_eq_one_iff (g := uB)).mpr
      (fundamentalCosetUnipotent F S c).2) i, map_one, toAdd_one, zero_add,
    show diag dB i = π ^ (toAdd (indicatorCoweight S) i) from Units.ext (by
      rw [diag_apply_val]; change (cartanDiag π (indicatorCoweight S) : Mat n F) i i = _
      rw [coe_cartanDiag, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]),
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).mp hπ), toAdd_ofAdd]

private lemma val_zpow_unif {π : Fˣ} (hπ : IsUniformizer (K := F) π) (k : ℤ) :
    (normalizedValuation F (π ^ k)).toAdd = k := by
  rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).mp hπ), toAdd_ofAdd]

private lemma normalizedValuation_det_integral_local {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ GLInt n F) : normalizedValuation F (Matrix.GeneralLinearGroup.det k) = 1 := by
  let k0 : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  rw [show (Matrix.GeneralLinearGroup.det k : Fˣ) =
      Units.map (algebraMap 𝒪[F] F).toMonoidHom (Matrix.GeneralLinearGroup.det k0) from
    Units.ext (by
      have hk0 : (k : Mat n F) = (k0 : Mat n 𝒪[F]).map (algebraMap 𝒪[F] F) := Matrix.ext fun i j =>
        (equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j).symm
      change (k : Mat n F).det = _; rw [hk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl),
    TauCeti.normalizedValuation_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).mp (Matrix.GeneralLinearGroup.det k0).isUnit

private lemma normalizedValuation_det_cartanDiag_local {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (lam : Multiplicative (Fin n → ℤ)) :
    normalizedValuation F (Matrix.GeneralLinearGroup.det (cartanDiag π lam : GL (Fin n) F)) =
      ofAdd (∑ i : Fin n, toAdd lam i) := by
  rw [show Matrix.GeneralLinearGroup.det (cartanDiag π lam : GL (Fin n) F) =
      ∏ i : Fin n, π ^ (toAdd lam i) from Units.ext (by
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
    change (cartanDiag π lam : Mat n F).det = _; rw [coe_cartanDiag, Matrix.det_diagonal]),
    map_prod]
  apply toAdd.injective; rw [toAdd_prod, toAdd_ofAdd]
  exact Finset.sum_congr rfl fun i _ => val_zpow_unif hπ _

private lemma det_val_doubleCoset {n : ℕ} {g d k₁ k₂ : GL (Fin n) F}
    (hk₁ : k₁ ∈ GLInt n F) (hk₂ : k₂ ∈ GLInt n F) (hgeq : g = k₁ * d * k₂) :
    normalizedValuation F (Matrix.GeneralLinearGroup.det g) =
      normalizedValuation F (Matrix.GeneralLinearGroup.det d) := by
  rw [hgeq, map_mul, map_mul, map_mul, map_mul, normalizedValuation_det_integral_local hk₁,
    normalizedValuation_det_integral_local hk₂, one_mul, mul_one]

private lemma mem_doubleCoset_fundamental_of_bounds {n r : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) {g : GL (Fin n) F}
    (hg_int : ∀ i j : Fin n, (g : Mat n F) i j ∈ 𝒪[F])
    (hginv_int : ∀ i j : Fin n, (π : F) * (↑g⁻¹ : Mat n F) i j ∈ 𝒪[F])
    (hdet : normalizedValuation F (Matrix.GeneralLinearGroup.det g) = ofAdd (r : ℤ)) :
    g ∈ DoubleCoset.doubleCoset (cartanDiag π (fundamentalCoweight n r).val : GL (Fin n) F)
      (GLInt n F) (GLInt n F) := by
  obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ g
  obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ := DoubleCoset.mem_doubleCoset.mp hlam
  obtain ⟨hdiag_int, hdiag_inv_int⟩ := doubleCoset_int_bounds (GLInt n F |>.inv_mem hk₁)
    (GLInt n F |>.inv_mem hk₂) (show cartanDiag π lam.val = k₁⁻¹ * g * k₂⁻¹ by rw [hgeq]; group)
    hg_int hginv_int
  have h0 : ∀ i : Fin n, 0 ≤ toAdd lam.val i := fun i => by
    have hi := hdiag_int i i; rw [coe_cartanDiag, Matrix.diagonal_apply_eq] at hi
    have hv := (mem_integer_iff_toAdd_normalizedValuation_nonneg (π ^ toAdd lam.val i)).mp
      (by simpa [Units.val_zpow_eq_zpow_val] using hi)
    rwa [val_zpow_unif hπ] at hv
  have h1 : ∀ i : Fin n, toAdd lam.val i ≤ 1 := fun i => by
    have hi := hdiag_inv_int i i
    rw [cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_apply_eq, toAdd_inv, Pi.neg_apply,
      show (π : F) * (π : F) ^ (-toAdd lam.val i) = ((π ^ (1 - toAdd lam.val i) : Fˣ) : F) by
        rw [Units.val_zpow_eq_zpow_val, sub_eq_add_neg, zpow_add₀ π.ne_zero, zpow_one]] at hi
    have hv := (mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hi
    rw [val_zpow_unif hπ] at hv; omega
  have hsum : ∑ i : Fin n, toAdd lam.val i = (r : ℤ) := by
    simpa using congrArg toAdd ((normalizedValuation_det_cartanDiag_local hπ lam.val).symm.trans
      ((det_val_doubleCoset hk₁ hk₂ hgeq).symm.trans hdet))
  simpa [dominantCoweight_eq_fundamental_of_zero_one lam h0 h1 hsum] using hlam

private lemma fundamentalCosetRep_mem_smulOrbit {n r : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (S : Finset (Fin n)) (hS : S.card = r) (c : invPairs S → 𝓀[F]) :
    HeckeCoset.mk ⊥ (GLInt n F) (topEl (fundamentalCosetRep π S c)) ∈
      smulOrbit (GLInt n F) (topEl (cartanDiag π (fundamentalCoweight n r).val)) 1 := by
  rw [mk_bot_mem_smulOrbit_iff]; change (1 : GL (Fin n) F)⁻¹ * fundamentalCosetRep π S c ∈ _
  rw [inv_one, one_mul]; obtain ⟨hd_int, hpi_dinv⟩ := cartanDiag_bool_mem_integers hπ (· ∈ S)
  have heq : fundamentalCosetRep π S c = (fundamentalCosetUnipotent F S c : GL (Fin n) F) *
      cartanDiag π (indicatorCoweight S) * 1 := by simp [fundamentalCosetRep]
  obtain ⟨h1, h2⟩ := doubleCoset_int_bounds (unipotent_mem_GLInt S c) (GLInt n F).one_mem heq
    hd_int hpi_dinv
  refine mem_doubleCoset_fundamental_of_bounds hπ h1 h2 ?_
  rw [det_val_doubleCoset (unipotent_mem_GLInt S c) (GLInt n F).one_mem heq,
    normalizedValuation_det_cartanDiag_local hπ]; congr 1; simp [hS]

private lemma fundamentalCosetRep_injective {n r : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π) :
    Function.Injective (fun x : Σ S : {S : Finset (Fin n) // S.card = r}, (invPairs S.1 → 𝓀[F]) =>
      HeckeCoset.mk ⊥ (GLInt n F) (topEl (fundamentalCosetRep π x.1.1 x.2))) := by
  rintro ⟨⟨S, hS⟩, c⟩ ⟨⟨S', hS'⟩, c'⟩ heq
  have hwt := congrArg (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)) heq
  rw [iwasawaWeight_fundamentalCosetRep hπ, iwasawaWeight_fundamentalCosetRep hπ] at hwt
  obtain rfl : S = S' := indicatorCoweight_injective hwt; congr 1; funext ⟨⟨i, j⟩, hp⟩
  have hentry := (mem_integralSubgroup_iff.mp (mk_bot_eq_mk_bot.mp heq)).1 i j
  rw [show (fundamentalCosetRep π S c)⁻¹ * fundamentalCosetRep π S c' =
      (cartanDiag π (indicatorCoweight S))⁻¹ * ((fundamentalCosetUnipotent F S c : GL (Fin n) F)⁻¹ *
        (fundamentalCosetUnipotent F S c' : GL (Fin n) F)) * cartanDiag π (indicatorCoweight S) by
    simp only [fundamentalCosetRep, _root_.mul_inv_rev, mul_assoc]] at hentry
  obtain ⟨hlt, hiS, hjS⟩ := mem_invPairs.mp hp
  simp only [Units.val_mul, cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_mul,
    Matrix.mul_diagonal, toAdd_inv, Pi.neg_apply, toAdd_indicatorCoweight, hiS, hjS, ↓reduceIte,
    _root_.zpow_neg_one, zpow_zero, mul_one] at hentry
  rw [fundamentalCosetUnipotent_mul_inv] at hentry
  simp only [ne_of_lt hlt, hp, ↓reduceIte, ↓reduceDIte] at hentry
  simpa only [residue_residueSection] using ((residue_eq_iff_inv_mul_sub_mem hπ
    (residueSection F (c' ⟨(i, j), hp⟩)) (residueSection F (c ⟨(i, j), hp⟩))).mpr hentry).symm

private noncomputable def buildCosetTupleAux {n : ℕ} (S : Finset (Fin n)) (M : Mat n F)
    (hM : ∀ i j, M i j ∈ 𝒪[F]) (i : Fin n) (j : ℕ) : 𝓀[F] :=
  if hj : j < n then if (i, ⟨j, hj⟩) ∈ invPairs S then
    IsLocalRing.residue 𝒪[F] ⟨M i ⟨j, hj⟩ -
      ∑ k ∈ (Finset.univ.filter (fun k : Fin n => (k : ℕ) < j ∧ (i, k) ∈ invPairs S)).attach,
        ((residueSection F (buildCosetTupleAux S M hM i k.1.1) : 𝒪[F]) : F) * M k.1 ⟨j, hj⟩,
      sub_mem (hM i ⟨j, hj⟩) (sum_mem fun k _ => mul_mem (residueSection F _).2 (hM _ _))⟩
  else 0 else 0
termination_by j
decreasing_by all_goals exact (Finset.mem_filter.mp k.2).2.1

private lemma inv_fundamentalUnipotent_mul_div_of_invPair {n : ℕ} {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (S : Finset (Fin n)) {b₁ : GL (Fin n) F}
    (hb₁_tri : b₁ ∈ UTG n F) (hb₁_int : ∀ i j : Fin n, (b₁ : Mat n F) i j ∈ 𝒪[F])
    (hb₁_diag : ∀ i : Fin n, (b₁ : Mat n F) i i = (π : F) ^ (toAdd (indicatorCoweight S) i))
    {i j : Fin n} (hp : (i, j) ∈ invPairs S) :
    let c : invPairs S → 𝓀[F] := fun p => buildCosetTupleAux S (b₁ : Mat n F) hb₁_int p.1.1 p.1.2
    (π : F)⁻¹ * ((((fundamentalCosetUnipotent F S c : GL (Fin n) F)⁻¹ * b₁ : GL (Fin n) F) :
      Mat n F) i j) ∈ 𝒪[F] := by
  intro c; obtain ⟨hlt, _, hjS⟩ := mem_invPairs.mp hp
  let bM : Mat n F := b₁; let g : ℕ → 𝓀[F] := buildCosetTupleAux S bM hb₁_int i
  have hb₁_jj : bM j j = 1 := by
    rw [show bM j j = _ from hb₁_diag j, toAdd_indicatorCoweight,
      ite_eq_right_iff.mpr fun h => absurd h hjS, zpow_zero]
  let idx := Finset.univ.filter (fun k : Fin n => (k : ℕ) < (j : ℕ) ∧ (i, k) ∈ invPairs S)
  let tailSum : F := ∑ k ∈ idx.attach, ((residueSection F (g k.1.1) : 𝒪[F]) : F) * bM k.1 j
  have hM_ij : ((((fundamentalCosetUnipotent F S c : GL (Fin n) F)⁻¹ * b₁ : GL (Fin n) F) :
      Mat n F) i j) = (bM i j - tailSum) - ((residueSection F (c ⟨(i, j), hp⟩) : 𝒪[F]) : F) := by
    rw [Units.val_mul, Matrix.mul_apply]
    have hstep : ∀ k : Fin n, (((fundamentalCosetUnipotent F S c)⁻¹ : GL (Fin n) F) : Mat n F) i k *
        bM k j = (if k = i then bM i j else 0) +
        (if k = j then -((residueSection F (c ⟨(i, j), hp⟩) : 𝒪[F]) : F) else 0) +
        (if (k : ℕ) < (j : ℕ) ∧ (i, k) ∈ invPairs S then
          -(((residueSection F (g k) : 𝒪[F]) : F) * bM k j) else 0) := fun k => by
      rw [coe_fundamentalCosetUnipotent_inv_apply]; by_cases hki : k = i
      · subst hki; simp [ne_of_lt hlt, show (k, k) ∉ invPairs S from fun h =>
          lt_irrefl _ (mem_invPairs.mp h).1]
      · by_cases hkj : k = j
        · subst hkj; simp [ne_of_lt hlt, Ne.symm (ne_of_lt hlt), hp, hb₁_jj]
        · simp only [hki, Ne.symm hki, hkj, ↓reduceIte, zero_add]; by_cases hkj_lt : (k : ℕ) < j
          · by_cases hik : (i, k) ∈ invPairs S <;> simp [hik, hkj_lt, c, g, bM]
          · have h0 : bM k j = 0 := TauCeti.UpperTriangularGroup.isUpperTriangular ⟨b₁, hb₁_tri⟩
              (lt_of_le_of_ne (not_lt.mp hkj_lt) (Ne.symm hkj))
            simp [h0, hkj_lt]
    rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_filter, Finset.sum_neg_distrib]
    simp only [Finset.mem_univ, ↓reduceIte]; change _ + _ + -(∑ k ∈ idx, _) = _
    rw [(Finset.sum_attach idx _).symm]; ring
  rw [hM_ij]
  let r_elem : 𝒪[F] := ⟨bM i j - tailSum,
    sub_mem (hb₁_int i j) (sum_mem fun k _ => mul_mem (residueSection F _).2 (hb₁_int _ _))⟩
  exact (residue_eq_iff_inv_mul_sub_mem hπ r_elem (residueSection F (c ⟨(i, j), hp⟩))).mp (by
    rw [residue_residueSection]; symm; change buildCosetTupleAux S bM hb₁_int i j.1 = _
    rw [buildCosetTupleAux]; simp only [j.isLt, ↓reduceDIte, hp, ↓reduceIte]; rfl)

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

private lemma fundamentalCosetRep_surjective {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (GLInt n F))
    (hz : z ∈ smulOrbit (GLInt n F) (topEl (cartanDiag π (fundamentalCoweight n r).val)) 1) :
    ∃ (S : {S : Finset (Fin n) // S.card = r}) (c : invPairs S.1 → 𝓀[F]),
      HeckeCoset.mk ⊥ (GLInt n F) (topEl (fundamentalCosetRep π S.1 c)) = z := by
  let K₀ := GLInt n F; obtain ⟨b, hb_tri, k₀, hk₀, hrep⟩ := exists_iwasawa_upper F n z.rep
  have hz_eq_b : z = HeckeCoset.mk ⊥ K₀ (topEl b) := by
    rw [← HeckeCoset.mk_rep z, mk_bot_eq_mk_bot]; change ((z.rep : GL (Fin n) F))⁻¹ * b ∈ K₀
    rw [show ((z.rep : GL (Fin n) F))⁻¹ * b = k₀⁻¹ by rw [hrep]; group]; exact K₀.inv_mem hk₀
  rw [hz_eq_b] at hz
  obtain ⟨k₁, hk₁, k₂, hk₂, hbeq⟩ :=
    DoubleCoset.mem_doubleCoset.mp (by simpa using mk_bot_mem_smulOrbit_iff.mp hz)
  obtain ⟨hfund_int, hfund_inv⟩ := cartanDiag_bool_mem_integers hπ (fun i : Fin n => (i : ℕ) < r)
  obtain ⟨hb_int, hbinv_int⟩ := doubleCoset_int_bounds hk₁ hk₂ hbeq hfund_int hfund_inv
  have hdet_b : normalizedValuation F (Matrix.GeneralLinearGroup.det b) = ofAdd (r : ℤ) := by
    rw [det_val_doubleCoset hk₁ hk₂ hbeq, normalizedValuation_det_cartanDiag_local hπ]
    congr 1; simp [toAdd_fundamentalCoweight, Finset.sum_boole, card_filter_fin_lt hr]
  let bB : UTG n F := ⟨b, hb_tri⟩; let d : Fin n → Fˣ := diag bB
  have hd_val0 : ∀ i, 0 ≤ (normalizedValuation F (d i)).toAdd := fun i =>
    (mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp
      ((diag_apply_val bB i).symm ▸ hb_int i i)
  have hd_val1 : ∀ i, (normalizedValuation F (d i)).toAdd ≤ 1 := fun i => by
    have h := hbinv_int i i
    rw [show (↑b⁻¹ : Mat n F) i i = ((d i)⁻¹ : Fˣ) by
      have h1 := diag_apply_val bB⁻¹ i; rw [map_inv] at h1; exact h1.symm] at h
    have hv := (mem_integer_iff_toAdd_normalizedValuation_nonneg (π * (d i)⁻¹)).mp
      (by simpa [Units.val_mul] using h)
    rw [map_mul, toAdd_mul, (isUniformizer_def π).mp hπ, toAdd_ofAdd, map_inv, toAdd_inv] at hv
    omega
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (normalizedValuation F (d i)).toAdd = 1)
  let μ := indicatorCoweight S
  have hd_val_eq : ∀ i, (normalizedValuation F (d i)).toAdd = toAdd μ i :=
    eq_indicator_of_zero_one _ hd_val0 hd_val1
  have hS_card : S.card = r := by
    have hdet_prod : Matrix.GeneralLinearGroup.det b = ∏ i : Fin n, d i := Units.ext (by
      simp only [Units.coe_prod]; change (b : Mat n F).det = _
      rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperTriangularGroup.isUpperTriangular bB)]
      exact Finset.prod_congr rfl fun i _ => (diag_apply_val bB i).symm)
    have hsum := congrArg toAdd (hdet_b.symm.trans (by rw [hdet_prod, map_prod]))
    rw [toAdd_ofAdd, toAdd_prod] at hsum; simp_rw [hd_val_eq, μ, toAdd_indicatorCoweight] at hsum
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum; omega
  let u : Fin n → Fˣ := fun i => (d i)⁻¹ * π ^ (toAdd μ i); let D : GL (Fin n) F := TauCeti.diagGL u
  have hD_mem : D ∈ K₀ := diagGL_mem_integral_of_val_zero u fun i => by
    simp only [u, map_mul, toAdd_mul, map_inv, toAdd_inv, val_zpow_unif hπ, hd_val_eq i,
      neg_add_cancel]
  let b₁ : GL (Fin n) F := b * D
  have hb₁_tri : b₁ ∈ UTG n F := Subgroup.mul_mem _ hb_tri (by
    change TauCeti.diagGL u ∈ _; rw [← coe_diagonalHom u]; exact (diagonalHom u).2)
  obtain ⟨hb₁_int, hb₁inv_int⟩ :=
    doubleCoset_int_bounds (g := b₁) K₀.one_mem hD_mem (by simp [b₁]) hb_int hbinv_int
  have hb₁_diag : ∀ i, (b₁ : Mat n F) i i = (π : F) ^ (toAdd μ i) := fun i => by
    rw [show (b₁ : Mat n F) = (b : Mat n F) * Matrix.diagonal fun k => (u k : F) by
      rw [Units.val_mul, TauCeti.diagGL_coe], Matrix.mul_diagonal]
    change ((bB : GL (Fin n) F) : Mat n F) i i * (u i : F) = _; rw [← diag_apply_val bB i]
    dsimp only [u]; rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      mul_inv_cancel_left₀ (d i).ne_zero]
  let c : invPairs S → 𝓀[F] := fun p => buildCosetTupleAux S (b₁ : Mat n F) hb₁_int p.1.1 p.1.2
  let uc := fundamentalCosetUnipotent F S c; let M : GL (Fin n) F := (uc : GL (Fin n) F)⁻¹ * b₁
  have hM_tri : M ∈ UTG n F := Subgroup.mul_mem _ (Subgroup.inv_mem _
    (upperUnitriangularGroup_le_upperTriangularGroup uc.2)) hb₁_tri
  obtain ⟨hM_int, hMinv_int⟩ := doubleCoset_int_bounds (g := M)
    (K₀.inv_mem (unipotent_mem_GLInt S c)) K₀.one_mem (by simp [M, uc]) hb₁_int hb₁inv_int
  have hM_diag : ∀ i, (M : Mat n F) i i = (π : F) ^ (toAdd μ i) := fun i => by
    let uinv : TauCeti.upperUnitriangularGroup (Fin n) F := uc⁻¹
    change (((uinv : GL (Fin n) F) : Mat n F) *
      (((⟨b₁, hb₁_tri⟩ : UTG n F) : GL (Fin n) F) : Mat n F)) i i = _
    rw [Matrix.mul_apply_diag_of_isUpperTriangular
        (TauCeti.UpperUnitriangularGroup.isUpperTriangular uinv)
        (TauCeti.UpperTriangularGroup.isUpperTriangular ⟨b₁, hb₁_tri⟩),
      TauCeti.UpperUnitriangularGroup.apply_diag, one_mul, hb₁_diag i]
  have hM_div := inv_mul_mem_integers_of_upper_bounds S hM_tri hMinv_int hM_diag
    (fun hp => inv_fundamentalUnipotent_mul_div_of_invPair hπ S hb₁_tri hb₁_int hb₁_diag hp)
  let K : GL (Fin n) F := (fundamentalCosetRep π S c)⁻¹ * b₁
  have hK_entry : ∀ i j, (K : Mat n F) i j = (π : F) ^ (-toAdd μ i) * (M : Mat n F) i j :=
    fun i j =>
    by rw [show K = (cartanDiag π μ)⁻¹ * M by
        simp only [K, M, uc, μ, fundamentalCosetRep, _root_.mul_inv_rev, mul_assoc],
      Units.val_mul, cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_mul, toAdd_inv, Pi.neg_apply]
  have hK_mem : K ∈ K₀ := mem_integral_of_isUpperUnitriangular_mem
    ((Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij => by
      rw [hK_entry, TauCeti.UpperTriangularGroup.isUpperTriangular ⟨M, hM_tri⟩ hij, mul_zero],
     fun i => by rw [hK_entry, hM_diag i, ← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero]⟩)
    (fun i j => by
      rw [hK_entry, toAdd_indicatorCoweight]; split_ifs with hiS
      · rw [_root_.zpow_neg_one]; exact hM_div ((j : ℕ) - (i : ℕ)) i j hiS rfl
      · rw [neg_zero, zpow_zero, one_mul]; exact hM_int i j)
  refine ⟨⟨S, hS_card⟩, c, ?_⟩; rw [hz_eq_b, mk_bot_eq_mk_bot]
  change (fundamentalCosetRep π S c)⁻¹ * b ∈ K₀
  rw [show (fundamentalCosetRep π S c)⁻¹ * b = K * D⁻¹ by simp [K, b₁, mul_assoc]]
  exact K₀.mul_mem hK_mem (K₀.inv_mem hD_mem)

/-- Exact left-coset bijection for the `r`-th fundamental Hecke double coset `K₀ · π^{ϖ_r} · K₀`:
left cosets `z ∈ K₀ · π^{ϖ_r} · K₀ / K₀` are parameterized bijectively by pairs `(S, c)` with
`S ⊆ Fin n`, `|S| = r`, and `c : invPairs S → 𝓀[F]`. -/
noncomputable def fundamentalCosetEquiv {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) :
    (Σ S : {S : Finset (Fin n) // S.card = r}, (invPairs S.1 → 𝓀[F])) ≃
      {z // z ∈ smulOrbit (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π (fundamentalCoweight n r).val, Submonoid.mem_top _⟩ 1} :=
  Equiv.ofBijective
    (fun x => ⟨HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
      (topEl (fundamentalCosetRep π x.1.1 x.2)),
      fundamentalCosetRep_mem_smulOrbit hπ x.1.1 x.1.2 x.2⟩)
    ⟨fun _ _ h => fundamentalCosetRep_injective hπ (congrArg Subtype.val h),
      fun ⟨z, hz⟩ => let ⟨S, c, hc⟩ := fundamentalCosetRep_surjective hr hπ z hz
        ⟨⟨S, c⟩, Subtype.ext hc⟩⟩

@[simp] theorem fundamentalCosetEquiv_apply {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π)
    (x : Σ S : {S : Finset (Fin n) // S.card = r}, (invPairs S.1 → 𝓀[F])) :
    (fundamentalCosetEquiv hr hπ x :
      HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])) =
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
        ⟨fundamentalCosetRep π x.1.1 x.2, Submonoid.mem_top _⟩ := by rfl

theorem card_smulOrbit_fundamentalHecke {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) :
    (smulOrbit (integralSubgroup (Fin n) 𝒪[F])
      ⟨cartanDiag π (fundamentalCoweight n r).val, Submonoid.mem_top _⟩ 1).card =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (Nat.card 𝓀[F]) ^ (invCount S) := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  rw [← Fintype.card_coe, ← Fintype.card_congr (fundamentalCosetEquiv hr hπ), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, Nat.card_eq_fintype_card, ← invCount_def]
  exact sum_subtype_powersetCard (fun S => (Fintype.card 𝓀[F]) ^ invCount S)

/-! ### 4. Exact Satake Transform of Fundamental and Central-Inverse Hecke Operators -/

private lemma card_filter_smulOrbit_indicatorCoweight {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (S : Finset (Fin n)) (hScard : S.card = r) :
    (Finset.filter (fun z => iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
        indicatorCoweight S)
      (smulOrbit (GLInt n F) (topEl (cartanDiag π (fundamentalCoweight n r).val)) 1)).card =
      (Nat.card 𝓀[F]) ^ (invCount S) := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]; let e := fundamentalCosetEquiv hr hπ
  let A := Finset.filter (fun z => iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
    indicatorCoweight S)
    (smulOrbit (GLInt n F) (topEl (cartanDiag π (fundamentalCoweight n r).val)) 1)
  let f : (invPairs S → 𝓀[F]) → {z // z ∈ A} := fun c => ⟨(e ⟨⟨S, hScard⟩, c⟩).1,
    Finset.mem_filter.mpr ⟨(e ⟨⟨S, hScard⟩, c⟩).2,
      by rw [fundamentalCosetEquiv_apply, iwasawaWeight_fundamentalCosetRep hπ]⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun c₁ c₂ h => eq_of_heq (Sigma.mk.inj (e.injective (Subtype.ext
      (show (e ⟨⟨S, hScard⟩, c₁⟩).1 = (e ⟨⟨S, hScard⟩, c₂⟩).1 from congrArg (fun x => x.1) h)))).2,
     fun ⟨z, hz⟩ => by
      have hz' := Finset.mem_filter.mp hz; obtain ⟨⟨⟨S', hS'⟩, c⟩, hc⟩ := e.surjective ⟨z, hz'.1⟩
      have h1 : (e ⟨⟨S', hS'⟩, c⟩).1 = z := congrArg Subtype.val hc
      obtain rfl : S' = S := indicatorCoweight_injective (by
        rw [← hz'.2, ← h1, fundamentalCosetEquiv_apply, iwasawaWeight_fundamentalCosetRep hπ])
      exact ⟨c, Subtype.ext h1⟩⟩
  change A.card = _; rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective f hf_bij),
    Fintype.card_fun, Fintype.card_coe, Nat.card_eq_fintype_card, invCount_def]

private lemma glSatakeTransform_single_coeff_eq {n : ℕ} (g : (⊤ : Submonoid (GL (Fin n) F)))
    (μ : Multiplicative (Fin n → ℤ)) :
    (glSatakeTransform F n (HeckeCosetModule.single ℂ
      (HeckeCoset.mk (GLInt n F) (GLInt n F) g) 1)).coeff μ =
      ((Finset.filter (fun z => iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = μ)
        (smulOrbit (GLInt n F) g 1)).card : ℂ) * (modularHalfChar F n μ : ℂ) := by
  classical
  rw [glSatakeTransform_def, HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hcongr : ∀ z ∈ smulOrbit (GLInt n F) g 1,
      (MonoidAlgebra.single (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z)
        (modularHalfChar F n (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z) : ℂ)
        : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))).coeff μ =
      if iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = μ
      then (modularHalfChar F n μ : ℂ) else 0 := fun z _ => by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact congrArg (fun x => (modularHalfChar F n x : ℂ)) h
    · rfl
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

/-- Satake transform of the `r`-th fundamental spherical Hecke operator `T_r`. -/
theorem satakeTransform_fundamentalHecke {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) :
    glSatakeTransform F n (fundamentalHeckeElem F π r) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          MonoidAlgebra.single (indicatorCoweight S) (1 : ℂ) := by
  classical ext μ
  rw [fundamentalHeckeElem_def, glSatakeTransform_single_coeff_eq,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]; simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hμ : ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, indicatorCoweight S = μ
  · rcases hμ with ⟨S, hS, rfl⟩; have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_eq_single S (fun _ _ h => ite_eq_right_iff.mpr fun h' =>
      absurd (indicatorCoweight_injective h') h) (fun h => absurd hS h)]
    simp only [↓reduceIte, mul_one]
    rw [card_filter_smulOrbit_indicatorCoweight hr hπ S hScard, Nat.cast_pow,
      card_pow_mul_modularHalfChar_indicatorCoweight F S, hScard]
  · rw [Finset.sum_eq_zero fun T hT => ite_eq_right_iff.mpr fun h => absurd ⟨T, hT, h⟩ hμ, mul_zero,
      Finset.filter_eq_empty_iff.mpr fun z hz hwt => by
        obtain ⟨⟨⟨S, hS⟩, c⟩, hc⟩ := (fundamentalCosetEquiv hr hπ).surjective ⟨z, hz⟩
        have h1 : (fundamentalCosetEquiv hr hπ ⟨⟨S, hS⟩, c⟩).1 = z := congrArg Subtype.val hc
        rw [← h1, fundamentalCosetEquiv_apply, iwasawaWeight_fundamentalCosetRep hπ] at hwt
        exact hμ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, hwt⟩,
      Finset.card_empty, Nat.cast_zero, zero_mul]

/-- The Satake transform of `T_r` lies in the `S_n`-invariant subalgebra `ℂ[ℤⁿ]^{S_n}`. -/
theorem satakeTransform_fundamentalHecke_mem_wInvariant {n r : ℕ} (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) :
    glSatakeTransform F n (fundamentalHeckeElem F π r) ∈
      wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ)) := by
  classical
  rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]
  intro w ν
  rw [satakeTransform_fundamentalHecke hr hπ]
  simp_rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1
  refine Finset.sum_bij (fun S _ => S.map w.symm.toEmbedding)
    (fun S hS => Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2]⟩)
    (fun S₁ _ S₂ _ h => by
      ext i; have hi := Finset.ext_iff.mp h (w.symm i)
      simpa using hi)
    (fun T hT => ⟨T.map w.toEmbedding,
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩,
      by ext i; simp⟩)
    (fun S _ => by
      have hact : w • indicatorCoweight (S.map w.symm.toEmbedding) = indicatorCoweight S := by
        apply toAdd.injective; ext i
        rw [HeckeCosetModule.perm_smul_multiplicative_apply, toAdd_indicatorCoweight,
          toAdd_indicatorCoweight]; simp
      have hiff : indicatorCoweight S = w • ν ↔ indicatorCoweight (S.map w.symm.toEmbedding) = ν :=
        ⟨fun h => by
          have := congrArg (fun x => w⁻¹ • x) h
          rw [inv_smul_smul, ← hact, inv_smul_smul] at this; exact this,
         fun h => by rw [← hact, h]⟩
      simp [hiff])

/-- Satake eigenvalue of `T_r` at Satake parameters `α : Fin n → ℂˣ`. -/
theorem satakeChar_fundamentalHecke {n r : ℕ} (α : Fin n → ℂˣ) (hr : r ≤ n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) :
    glSatakeChar F α (fundamentalHeckeElem F π r) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r))) *
        MvPolynomial.eval (fun i => (α i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) := by
  rw [glSatakeChar_apply, satakeTransform_fundamentalHecke hr hπ, map_smul, smul_eq_mul, map_sum,
    eval_esymm_eq_sum_powersetCard]; congr 1; refine Finset.sum_congr rfl fun S _ => ?_
  simp only [MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, Units.coeHom_apply,
    satakeCoweightChar_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, toAdd_indicatorCoweight]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
    show ∏ i ∈ Finset.univ.filter (· ∉ S), (α i : ℂ) ^ (if i ∈ S then (1 : ℤ) else 0) = 1 from
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2],
    mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

private lemma satakeTransform_central_diag {n : ℕ} (π : Fˣ) (k : ℤ) :
    let μ : Multiplicative (Fin n → ℤ) := ofAdd (fun _ : Fin n => k); let c := cartanDiag π μ
    let ν := ofAdd (fun _ : Fin n => k * (normalizedValuation F π).toAdd)
    glSatakeTransform F n (HeckeCosetModule.single ℂ (HeckeCoset.mk (GLInt n F) (GLInt n F)
      (topEl c)) 1) = MonoidAlgebra.single ν (1 : ℂ) := by
  intro μ c ν; let K₀ := GLInt n F
  have hc_comm : ∀ g : GL (Fin n) F, c * g = g * c := fun g => Units.ext (Matrix.ext fun i j => by
    simp [c, Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, μ, mul_comm])
  have horbit : smulOrbit K₀ (topEl c) 1 = {HeckeCoset.mk ⊥ K₀ (topEl c)} := by
    ext z; rw [Finset.mem_singleton]; refine ⟨fun hz => ?_, by
      rintro rfl; rw [mk_bot_mem_smulOrbit_iff]; change (1 : GL (Fin n) F)⁻¹ * c ∈ _
      rw [inv_one, one_mul]; exact DoubleCoset.mem_doubleCoset.mpr ⟨1, K₀.one_mem, 1, K₀.one_mem,
        by group⟩⟩
    rw [← HeckeCoset.mk_rep z] at hz ⊢; rw [mk_bot_mem_smulOrbit_iff] at hz; rw [mk_bot_eq_mk_bot]
    obtain ⟨k₁, hk₁, k₂, hk₂, hzeq⟩ := DoubleCoset.mem_doubleCoset.mp (by simpa using hz)
    change ((z.rep : GL (Fin n) F))⁻¹ * c ∈ K₀
    rw [hzeq, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_assoc, mul_assoc, ← hc_comm k₁⁻¹,
      ← mul_assoc c⁻¹, inv_mul_cancel, one_mul]; exact K₀.mul_mem (K₀.inv_mem hk₂) (K₀.inv_mem hk₁)
  have hwt : iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ K₀ (topEl c)) = ν := by
    rw [HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (hBK := _)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (cartanDiag_mem_upperTriangular π μ)
      (Subgroup.one_mem _) (mul_one _).symm]
    apply toAdd.injective; ext i; rw [coweightHom_apply,
      show diag ⟨c, cartanDiag_mem_upperTriangular π μ⟩ i = π ^ k from Units.ext (by
        rw [diag_apply_val]; change (c : Mat n F) i i = _
        rw [coe_cartanDiag, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]; rfl),
      map_zpow, toAdd_zpow, smul_eq_mul]; rfl
  rw [glSatakeTransform_def, HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul,
    horbit, Finset.sum_singleton, hwt, show (modularHalfChar F n ν : ℂ) = 1 by
      rw [modularHalfChar_apply]; simp [ν]]

/-- Satake transform of the inverse central spherical Hecke operator `T_n⁻¹`. -/
theorem satakeTransform_centralInvHecke {n : ℕ} {π : Fˣ} (hπ : IsUniformizer (K := F) π) :
    glSatakeTransform F n (centralInvHeckeElem F π) =
      MonoidAlgebra.single (ofAdd (fun _ : Fin n => (-1 : ℤ))) (1 : ℂ) := by
  have hv : (normalizedValuation F π).toAdd = 1 := by rw [(isUniformizer_def π).mp hπ, toAdd_ofAdd]
  simpa [centralInvHeckeElem_def, hv] using satakeTransform_central_diag (F := F) (n := n) π (-1)

/-- Satake eigenvalue of `T_n⁻¹` at Satake parameters `α : Fin n → ℂˣ`. -/
theorem satakeChar_centralInvHecke {n : ℕ} (α : Fin n → ℂˣ) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) :
    glSatakeChar F α (centralInvHeckeElem F π) = ∏ i : Fin n, (((α i)⁻¹ : ℂˣ) : ℂ) := by
  rw [glSatakeChar_apply, satakeTransform_centralInvHecke hπ, MonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, Units.coeHom_apply, satakeCoweightChar_apply, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Central invertibility `T_n⁻¹ · T_n = 1` in the spherical Hecke algebra of `GL_n(F)`. -/
theorem centralInvHeckeElem_mul_fundamentalHeckeElem {n : ℕ} (π : Fˣ) :
    centralInvHeckeElem (n := n) F π * fundamentalHeckeElem F π n = 1 := by
  apply glSatakeTransform_injective F n
  rw [map_mul, map_one, centralInvHeckeElem_def, fundamentalHeckeElem_def,
    show (fundamentalCoweight n n).val = ofAdd (fun _ : Fin n => (1 : ℤ)) from
      toAdd.injective (funext fun i => by simp [i.isLt]),
    satakeTransform_central_diag (F := F) (n := n) π (-1),
    satakeTransform_central_diag (F := F) (n := n) π 1, MonoidAlgebra.single_mul_single, mul_one,
    show ofAdd (fun _ : Fin n => (-1 : ℤ) * (normalizedValuation F π).toAdd) *
      ofAdd (fun _ : Fin n => (1 : ℤ) * (normalizedValuation F π).toAdd) = 1 from
      toAdd.injective (funext fun _ => by simp [toAdd_mul])]; rfl
end LocalFieldTheory

/-! ### 5. Concrete `2`-Adic Witnesses -/

/-- In `GL_2(ℚ_[2])` (`π = 2`), `T_1` has `3` left cosets and Satake eigenvalue `√2 · (α₀ + α₁)`. -/
private theorem gl2_fundamentalHecke_one_witness :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    (smulOrbit (integralSubgroup (Fin 2) 𝒪[ℚ_[2]])
      ⟨cartanDiag π₂ (fundamentalCoweight 2 1).val, Submonoid.mem_top _⟩ 1).card = 3 ∧
    ∀ α : Fin 2 → ℂˣ, glSatakeChar ℚ_[2] α (fundamentalHeckeElem ℚ_[2] π₂ 1) =
      (Real.sqrt 2 : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  refine ⟨?_, fun α => ?_⟩
  · rw [card_smulOrbit_fundamentalHecke (by decide : 1 ≤ 2) hπ₂, Padic.natCard_residueField,
      hpow, Finset.sum_pair (by decide), show invCount ({0} : Finset (Fin 2)) = 1 by decide,
      show invCount ({1} : Finset (Fin 2)) = 0 by decide]; norm_num
  · rw [satakeChar_fundamentalHecke α (by decide : 1 ≤ 2) hπ₂, Padic.natCard_residueField,
      eval_esymm_eq_sum_powersetCard, hpow, Finset.sum_pair (by decide)]; simp

/-- In `GL_3(ℚ_[2])` (`π = 2`), `T_1` has `7` left cosets and eigenvalue `2 · (α₀ + α₁ + α₂)`. -/
private theorem gl3_fundamentalHecke_one_witness :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    (smulOrbit (integralSubgroup (Fin 3) 𝒪[ℚ_[2]])
      ⟨cartanDiag π₂ (fundamentalCoweight 3 1).val, Submonoid.mem_top _⟩ 1).card = 7 ∧
    ∀ α : Fin 3 → ℂˣ, glSatakeChar ℚ_[2] α (fundamentalHeckeElem ℚ_[2] π₂ 1) =
      (2 : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ) + (α 2 : ℂ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  refine ⟨?_, fun α => ?_⟩
  · rw [card_smulOrbit_fundamentalHecke (by decide : 1 ≤ 3) hπ₂, Padic.natCard_residueField,
      hpow, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show invCount ({0} : Finset (Fin 3)) = 2 by decide,
      show invCount ({1} : Finset (Fin 3)) = 1 by decide,
      show invCount ({2} : Finset (Fin 3)) = 0 by decide]; norm_num
  · rw [satakeChar_fundamentalHecke α (by decide : 1 ≤ 3) hπ₂, Padic.natCard_residueField,
      eval_esymm_eq_sum_powersetCard, hpow, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), Nat.cast_ofNat,
      show ((Real.sqrt (2 : ℝ) : ℂ) ^ (1 * (3 - 1))) = (2 : ℂ) by
        rw [show 1 * (3 - 1) = 2 from rfl, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num),
          Complex.ofReal_ofNat]]; simp [add_assoc]
end PaperLib.CasselmanShalika
