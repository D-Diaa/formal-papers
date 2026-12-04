module

public import PaperLib.Geometry.Kahler.LinearHodge.KahlerBidegree
public import TauCeti.Analysis.InnerProductSpace.Comass
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Wirtinger Calibration Inequality and Complex Plane Rigidity

Pointwise calibration theory for normalized exterior powers of the Kähler form on a
finite-dimensional Kähler vector space `(V, g, ω, J)`:

1. **Normalized Kähler exterior powers (`kahlerPowerBivector`, `kahlerPowerForm`)**:
   defines `ω^[m] := ω^{∧ m} / m! ∈ ⋀[ℝ]^(2 * m) V` and the associated continuous alternating
   `2m`-form, together with its explicit expansion on any adapted orthonormal basis and its
   Hilbert–Schmidt norm `‖ω^[m]‖² = binom(dim_ℂ V, m)`.
2. **Sharp Wirtinger inequality and comass (`wirtinger_inequality`, `wirtinger_comass_eq_one`)**:
   proves `|⟨ω^[m], v₁ ∧ ⋯ ∧ v_{2m}⟩| ≤ ‖v₁ ∧ ⋯ ∧ v_{2m}‖` for all `2m`-tuples of vectors,
   deducing comass `‖ω^[m]‖ ≤ 1` in all degrees and `‖ω^[m]‖ = 1` for `m ≤ dim_ℂ V`.
3. **Wirtinger equality characterization (`wirtinger_equality_iff_complex`)**:
   proves that a nonzero simple `2m`-vector `v₁ ∧ ⋯ ∧ v_{2m}` saturates the Wirtinger inequality
   if and only if its spanned `2m`-plane is `J`-invariant (a complex `m`-plane).
4. **Canonical standard Kähler witness (`stdKahlerVectorSpace`,
   `stdKahlerVectorSpace_wirtinger_witness`)**:
   constructs the standard Kähler structure on `EuclideanSpace ℝ (Fin (2 * n))` via
   `TauCeti.complexEuclideanRealLinearIsometryEquiv` and exhibits both a calibrated complex
   `2`-plane and a non-calibrated Lagrangian `2`-plane in `ℝ⁴`.

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.kahlerPowerBivector`, `kahlerPowerForm`,
  `kahlerPowerBivector_eq_sum_adapted`, `norm_sq_kahlerPowerBivector`:
  normalized exterior powers of the Kähler form and their Hilbert–Schmidt norms.
- `Geometry.Kahler.LinearHodge.wirtinger_inequality`, `wirtinger_comass_le_one`,
  `wirtinger_comass_eq_one`, `wirtinger_equality_iff_complex`:
  Wirtinger inequality, exact comass `1`, and complex-plane rigidity.
- `Geometry.Kahler.LinearHodge.stdKahlerVectorSpace`,
  `stdKahlerVectorSpace_wirtinger_witness`: canonical `ℝ^{2n}` Kähler witness.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped InnerProductSpace RealInnerProductSpace

namespace Geometry.Kahler.LinearHodge

/-! ### 1. Normalized Kähler Powers -/

section KahlerPowers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The `m`-th normalized exterior power `ω^{∧ m} / m! ∈ ⋀[ℝ]^(2 * m) V` of the Kähler bivector,
defined recursively with `kahlerPowerBivector K 0 = 1` and
`kahlerPowerBivector K (m + 1) = (m + 1)⁻¹ • (ω ∧ kahlerPowerBivector K m)`. -/
def kahlerPowerBivector (K : KahlerVectorSpace V) : (m : ℕ) → ⋀[ℝ]^(2 * m) V
  | 0 => (exteriorPower.zeroEquiv ℝ V).symm 1
  | m + 1 =>
    ((m + 1 : ℝ)⁻¹) •
      LinearEquiv.ofEq (⋀[ℝ]^(2 + 2 * m) V) (⋀[ℝ]^(2 * (m + 1)) V)
        (congrArg (fun d ↦ ⋀[ℝ]^d V) (by omega))
        (exteriorPower.wedge ℝ V 2 (2 * m) K.kahlerBivector (kahlerPowerBivector K m))

/-- The `0`-th normalized Kähler power is the unit scalar `(zeroEquiv ℝ V).symm 1`. -/
@[simp]
theorem kahlerPowerBivector_zero (K : KahlerVectorSpace V) :
    kahlerPowerBivector K 0 = (exteriorPower.zeroEquiv ℝ V).symm 1 := by
  rfl

/-- Recursive definition of `kahlerPowerBivector K (m + 1)`. -/
theorem kahlerPowerBivector_succ (K : KahlerVectorSpace V) (m : ℕ) :
    kahlerPowerBivector K (m + 1) =
      ((m + 1 : ℝ)⁻¹) •
        LinearEquiv.ofEq (⋀[ℝ]^(2 + 2 * m) V) (⋀[ℝ]^(2 * (m + 1)) V)
          (congrArg (fun d ↦ ⋀[ℝ]^d V) (by omega))
          (exteriorPower.wedge ℝ V 2 (2 * m) K.kahlerBivector (kahlerPowerBivector K m)) := by
  rfl

omit [FiniteDimensional ℝ V] in
private lemma coe_ofEq_exteriorPower {a b : ℕ} (h : a = b) (x : ⋀[ℝ]^a V) :
    ((LinearEquiv.ofEq (⋀[ℝ]^a V) (⋀[ℝ]^b V) (congrArg (fun d ↦ ⋀[ℝ]^d V) h) x :
        ⋀[ℝ]^b V) : ExteriorAlgebra ℝ V) = (x : ExteriorAlgebra ℝ V) := by
  subst h
  rfl

private lemma inner_ofEq_ιMulti {a b : ℕ} (h : a = b) (x : ⋀[ℝ]^a V) (v : Fin b → V) :
    ⟪LinearEquiv.ofEq (⋀[ℝ]^a V) (⋀[ℝ]^b V) (congrArg (fun d ↦ ⋀[ℝ]^d V) h) x,
      exteriorPower.ιMulti ℝ b v⟫_ℝ =
      ⟪x, exteriorPower.ιMulti ℝ a (v ∘ Fin.cast h)⟫_ℝ := by
  subst h
  rfl

/-- Coercion of `kahlerPowerBivector K 0` to `ExteriorAlgebra ℝ V` is `1`. -/
theorem coe_kahlerPowerBivector_zero (K : KahlerVectorSpace V) :
    (kahlerPowerBivector K 0 : ExteriorAlgebra ℝ V) = 1 := by
  rw [kahlerPowerBivector_zero]
  have h1 : (exteriorPower.zeroEquiv ℝ V).symm (1 : ℝ) = exteriorPower.ιMulti ℝ 0 Fin.elim0 := by
    apply (exteriorPower.zeroEquiv ℝ V).injective
    simp [exteriorPower.zeroEquiv_ιMulti]
  rw [h1, exteriorPower.ιMulti_apply_coe]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- Coercion of `kahlerPowerBivector K (m + 1)` to `ExteriorAlgebra ℝ V`. -/
theorem coe_kahlerPowerBivector_succ (K : KahlerVectorSpace V) (m : ℕ) :
    (kahlerPowerBivector K (m + 1) : ExteriorAlgebra ℝ V) =
      ((m + 1 : ℝ)⁻¹) •
        ((K.kahlerBivector : ExteriorAlgebra ℝ V) *
          (kahlerPowerBivector K m : ExteriorAlgebra ℝ V)) := by
  rw [kahlerPowerBivector_succ, Submodule.coe_smul_of_tower,
    coe_ofEq_exteriorPower (show 2 + 2 * m = 2 * (m + 1) by omega), exteriorPower.coe_wedge]

/-- The `1`-st normalized Kähler power equals `K.kahlerBivector`. -/
@[simp]
theorem kahlerPowerBivector_one (K : KahlerVectorSpace V) :
    kahlerPowerBivector K 1 = K.kahlerBivector := by
  apply Subtype.ext
  rw [coe_kahlerPowerBivector_succ, coe_kahlerPowerBivector_zero]
  simp

/-- The normalized `m`-th Kähler `2m`-form `ω^{∧ m} / m!` as a continuous alternating form. -/
def kahlerPowerForm (K : KahlerVectorSpace V) (m : ℕ) : V [⋀^Fin (2 * m)]→L[ℝ] ℝ :=
  TauCeti.alternatingFormEquiv V (2 * m) (kahlerPowerBivector K m)

/-- Unfolding identity for `kahlerPowerForm`. -/
theorem kahlerPowerForm_def (K : KahlerVectorSpace V) (m : ℕ) :
    kahlerPowerForm K m = TauCeti.alternatingFormEquiv V (2 * m) (kahlerPowerBivector K m) := by
  rfl

/-- Evaluating `kahlerPowerForm K m` on a `2m`-tuple equals the exterior inner product with
`kahlerPowerBivector K m`. -/
@[simp]
theorem kahlerPowerForm_apply (K : KahlerVectorSpace V) (m : ℕ) (v : Fin (2 * m) → V) :
    kahlerPowerForm K m v = ⟪kahlerPowerBivector K m, exteriorPower.ιMulti ℝ (2 * m) v⟫_ℝ := by
  rw [kahlerPowerForm_def, TauCeti.alternatingFormEquiv_apply]

/-- Evaluating the `0`-th Kähler form on any empty tuple gives `1`. -/
theorem kahlerPowerForm_zero (K : KahlerVectorSpace V) (v : Fin (2 * 0) → V) :
    kahlerPowerForm K 0 v = 1 := by
  rw [kahlerPowerForm_apply, kahlerPowerBivector_zero]
  have h1 : (exteriorPower.zeroEquiv ℝ V).symm (1 : ℝ) = exteriorPower.ιMulti ℝ 0 v := by
    apply (exteriorPower.zeroEquiv ℝ V).injective
    simp [exteriorPower.zeroEquiv_ιMulti]
  rw [h1, exteriorPower.inner_ιMulti_self]
  simp

/-- Evaluating the `1`-st Kähler form on `![u, v]` recovers `K.ω u v`. -/
theorem kahlerPowerForm_one (K : KahlerVectorSpace V) (u v : V) :
    kahlerPowerForm K 1 ![u, v] = K.ω u v := by
  rw [kahlerPowerForm_apply, kahlerPowerBivector_one, K.inner_kahlerBivector_ιMulti]

/-- Recursive evaluation identity for `kahlerPowerForm K (m + 1)`. -/
theorem kahlerPowerForm_succ_apply (K : KahlerVectorSpace V) (m : ℕ) (v : Fin (2 * (m + 1)) → V) :
    kahlerPowerForm K (m + 1) v =
      ((m + 1 : ℝ)⁻¹) *
        (K.kahlerTwoForm.wedge (kahlerPowerForm K m))
          (v ∘ Fin.cast (show 2 + 2 * m = 2 * (m + 1) by omega)) := by
  rw [kahlerPowerForm_apply, kahlerPowerBivector_succ, real_inner_smul_left,
    inner_ofEq_ιMulti (show 2 + 2 * m = 2 * (m + 1) by omega),
    ← TauCeti.alternatingFormEquiv_apply, TauCeti.alternatingFormEquiv_wedge,
    ← K.kahlerTwoForm_def, ← kahlerPowerForm_def]

omit [FiniteDimensional ℝ V] in
private lemma wedge_eq_of_right_eq_cast {k a b : ℕ} (h : a = b)
    (φ : V [⋀^Fin k]→L[ℝ] ℝ) (ψ₁ : V [⋀^Fin a]→L[ℝ] ℝ) (ψ₂ : V [⋀^Fin b]→L[ℝ] ℝ)
    (hψ : ∀ w : Fin b → V, ψ₂ w = ψ₁ (w ∘ Fin.cast h)) (v : Fin (k + b) → V) :
    (φ.wedge ψ₂) v = (φ.wedge ψ₁) (v ∘ Fin.cast (by omega)) := by
  subst h
  have h1 : ψ₂ = ψ₁ := by ext w; exact hψ w
  subst h1
  rfl

omit [FiniteDimensional ℝ V] in
private lemma wedge_eq_of_left_eq_cast {a b l : ℕ} (h : a = b)
    (φ₁ : V [⋀^Fin a]→L[ℝ] ℝ) (φ₂ : V [⋀^Fin b]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ)
    (hφ : ∀ w : Fin b → V, φ₂ w = φ₁ (w ∘ Fin.cast h)) (v : Fin (b + l) → V) :
    (φ₂.wedge ψ) v = (φ₁.wedge ψ) (v ∘ Fin.cast (by omega)) := by
  subst h
  have h1 : φ₂ = φ₁ := by ext w; exact hφ w
  subst h1
  rfl

/-- Interior product (contraction) of `kahlerPowerForm K (m + 1)` with a vector `u`:
`ι_u (ω^{∧ (m + 1)} / (m + 1)!) = (ι_u ω) ∧ (ω^{∧ m} / m!)`. -/
theorem curryLeft_kahlerPowerForm_succ (K : KahlerVectorSpace V) (m : ℕ) (u : V)
    (w : Fin (2 * m + 1) → V) :
    (kahlerPowerForm K (m + 1)).curryLeft u w =
      ((K.kahlerTwoForm.curryLeft u).wedge (kahlerPowerForm K m))
        (w ∘ Fin.cast (show 1 + 2 * m = 2 * m + 1 by omega)) := by
  induction m with
  | zero =>
    have h1 : (kahlerPowerForm K 1).curryLeft u w = K.kahlerTwoForm.curryLeft u w := by
      simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
      rw [kahlerPowerForm_apply, kahlerPowerBivector_one, K.kahlerTwoForm_def,
        TauCeti.alternatingFormEquiv_apply]
    rw [h1, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply']
    have h0 : kahlerPowerForm K 0 0 = 1 := kahlerPowerForm_zero K 0
    rw [h0, mul_one]
    congr 1
  | succ m ih =>
    have hcast :
        Matrix.vecCons u w ∘ Fin.cast (show 2 + 2 * (m + 1) = 2 * (m + 2) by omega) =
          Matrix.vecCons u
            (w ∘ Fin.cast (show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp [Matrix.vecCons]
    have hstep :
        (kahlerPowerForm K (m + 2)).curryLeft u w =
          (((m + 1 : ℕ) + 1 : ℝ)⁻¹) *
            ((K.kahlerTwoForm.wedge (kahlerPowerForm K (m + 1))).curryLeft u
              (w ∘ Fin.cast (show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega))) := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply,
        kahlerPowerForm_succ_apply K (m + 1), hcast,
        ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [hstep, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.curryLeft_pairedWedge]
    simp only [← ContinuousAlternatingMap.wedge_def]
    have hpow : (-1 : ℝ) ^ (1 + 1) = 1 := by norm_num
    rw [hpow, one_smul]
    set α : V [⋀^Fin 1]→L[ℝ] ℝ := K.kahlerTwoForm.curryLeft u
    have hfirst :
        (α.wedge (kahlerPowerForm K (m + 1)))
            ((w ∘ Fin.cast (show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega)) ∘
              Fin.cast (show 1 + 2 * (m + 1) = 2 + (2 * m + 1) by omega)) =
          (α.wedge (kahlerPowerForm K (m + 1)))
            (w ∘ Fin.cast (show 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by omega)) := by
      congr 1
    have hsecond :
        (K.kahlerTwoForm.wedge ((kahlerPowerForm K (m + 1)).curryLeft u))
            (w ∘ Fin.cast (show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega)) =
          ((m + 1 : ℝ)) *
            (α.wedge (kahlerPowerForm K (m + 1)))
              (w ∘ Fin.cast (show 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by omega)) := by
      rw [wedge_eq_of_right_eq_cast (show 1 + 2 * m = 2 * m + 1 by omega)
        K.kahlerTwoForm (α.wedge (kahlerPowerForm K m))
        ((kahlerPowerForm K (m + 1)).curryLeft u) ih]
      have hassoc1 := (ContinuousAlternatingMap.wedge_assoc K.kahlerTwoForm α
        (kahlerPowerForm K m) (w ∘ Fin.cast (show 2 + 1 + 2 * m = 2 * (m + 1) + 1 by omega))).symm
      have harg1 :
          (w ∘ Fin.cast (show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega)) ∘
              Fin.cast (show 2 + (1 + 2 * m) = 2 + (2 * m + 1) by omega) =
            (w ∘ Fin.cast (show 2 + 1 + 2 * m = 2 * (m + 1) + 1 by omega)) ∘
              Fin.cast (Nat.add_assoc 2 1 (2 * m)).symm := by
        ext i; rfl
      rw [harg1, hassoc1]
      have hcomm : ∀ z : Fin (2 + 1) → V,
          (K.kahlerTwoForm.wedge α) z =
            (α.wedge K.kahlerTwoForm) (z ∘ Fin.cast (show 1 + 2 = 2 + 1 by omega)) := by
        intro z
        rw [ContinuousAlternatingMap.wedge_comm]
        simp
      rw [wedge_eq_of_left_eq_cast (show 1 + 2 = 2 + 1 by omega)
        (α.wedge K.kahlerTwoForm) (K.kahlerTwoForm.wedge α) (kahlerPowerForm K m) hcomm,
        ContinuousAlternatingMap.wedge_assoc]
      have hsucc : ∀ z : Fin (2 + 2 * m) → V,
          (K.kahlerTwoForm.wedge (kahlerPowerForm K m)) z =
            ((m + 1 : ℝ) • kahlerPowerForm K (m + 1))
              (z ∘ Fin.cast (show 2 * (m + 1) = 2 + 2 * m by omega)) := by
        intro z
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          kahlerPowerForm_succ_apply K m]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hcomp :
            (z ∘ Fin.cast (show 2 * (m + 1) = 2 + 2 * m by omega)) ∘
                Fin.cast (show 2 + 2 * m = 2 * (m + 1) by omega) = z := by
          ext i; rfl
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hm1, one_mul]
      rw [wedge_eq_of_right_eq_cast (show 2 * (m + 1) = 2 + 2 * m by omega)
        α ((m + 1 : ℝ) • kahlerPowerForm K (m + 1))
        (K.kahlerTwoForm.wedge (kahlerPowerForm K m)) hsucc,
        ContinuousAlternatingMap.wedge_smul_right,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      congr 2
    rw [hfirst, hsecond]
    have hpos : ((m + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
    ring

/-- For `S : Finset (Fin n)`, the doubled subset `{2k, 2k + 1 | k ∈ S}` of `Fin (2 * n)`. -/
def pairedFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.biUnion fun k ↦ {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}

theorem pairedFinset_def {n : ℕ} (S : Finset (Fin n)) :
    pairedFinset S = S.biUnion fun k ↦ {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} := by
  rfl

/-- Cardinality of `pairedFinset S` is `2 * S.card`. -/
@[simp]
theorem card_pairedFinset {n : ℕ} (S : Finset (Fin n)) : (pairedFinset S).card = 2 * S.card := by
  rw [pairedFinset_def, Finset.card_biUnion]
  · have hpair (k : Fin n) :
        ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * n))).card = 2 :=
      Finset.card_pair (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
    rw [Finset.sum_congr rfl fun k _ ↦ hpair k, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h <;>
      · have hv := congrArg Fin.val h
        dsimp at hv
        exact hij (Fin.ext (by omega))

/-- Map `Set.powersetCard (Fin n) m` into `Set.powersetCard (Fin (2 * n)) (2 * m)` by replacing
each index `k` with the adjacent pair `{2k, 2k + 1}`. -/
def pairedPowersetCard {n m : ℕ} (S : Set.powersetCard (Fin n) m) :
    Set.powersetCard (Fin (2 * n)) (2 * m) :=
  ⟨pairedFinset S.val, by
    change (pairedFinset S.val).card = 2 * m
    rw [card_pairedFinset]
    have hS : S.val.card = m := S.property
    omega⟩

theorem pairedPowersetCard_val {n m : ℕ} (S : Set.powersetCard (Fin n) m) :
    (pairedPowersetCard S).val = pairedFinset S.val := by
  rfl

/-- `pairedPowersetCard` is injective. -/
theorem pairedPowersetCard_injective {n m : ℕ} :
    Function.Injective (pairedPowersetCard (n := n) (m := m)) := by
  intro S T hST
  apply Subtype.ext
  ext k
  have hmem : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ∈ pairedFinset S.val ↔
      (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ∈ pairedFinset T.val := by
    rw [← pairedPowersetCard_val, hST, pairedPowersetCard_val]
  have hiff : ∀ U : Finset (Fin n),
      (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ∈ pairedFinset U ↔ k ∈ U := by
    intro U
    simp only [pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, h | h⟩ <;>
        · have hv := congrArg Fin.val h
          dsimp at hv
          have : k = j := Fin.ext (by omega)
          rwa [this]
    · intro hk
      exact ⟨k, hk, Or.inl rfl⟩
  rw [hiff, hiff] at hmem
  exact hmem

omit [FiniteDimensional ℝ V] in
/-- Any two simple `2`-vectors commute in `ExteriorAlgebra ℝ V`. -/
theorem commute_ιMulti_two (a b u w : V) :
    Commute (exteriorPower.ιMulti ℝ 2 ![a, b] : ExteriorAlgebra ℝ V)
      (exteriorPower.ιMulti ℝ 2 ![u, w] : ExteriorAlgebra ℝ V) := by
  change (exteriorPower.ιMulti ℝ 2 ![a, b] : ExteriorAlgebra ℝ V) *
      (exteriorPower.ιMulti ℝ 2 ![u, w] : ExteriorAlgebra ℝ V) =
    (exteriorPower.ιMulti ℝ 2 ![u, w] : ExteriorAlgebra ℝ V) *
      (exteriorPower.ιMulti ℝ 2 ![a, b] : ExteriorAlgebra ℝ V)
  simp only [exteriorPower.ιMulti_apply_coe]
  rw [TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
  norm_num

omit [FiniteDimensional ℝ V] in
private lemma ιMulti_two_mul_self (a b : V) :
    (exteriorPower.ιMulti ℝ 2 ![a, b] : ExteriorAlgebra ℝ V) *
      (exteriorPower.ιMulti ℝ 2 ![a, b] : ExteriorAlgebra ℝ V) = 0 := by
  have h2 : ∀ x y : V,
      (exteriorPower.ιMulti ℝ 2 ![x, y] : ExteriorAlgebra ℝ V) =
        ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y := by
    intro x y
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simp
  have hswap : ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a =
      -(ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) := by
    have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (a + b)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
      ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [h2 a b]
  calc
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b *
        (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b)
      = ExteriorAlgebra.ι ℝ a * (ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a) *
          ExteriorAlgebra.ι ℝ b := by noncomm_ring
    _ = ExteriorAlgebra.ι ℝ a * (-(ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b)) *
          ExteriorAlgebra.ι ℝ b := by rw [hswap]
    _ = -(ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ a) *
          (ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ b) := by noncomm_ring
    _ = 0 := by simp

/-- On any `J`-adapted orthonormal basis `b` of `V`, the Kähler bivector expands as
`ω = ∑ k, b_{2k} ∧ b_{2k + 1}`. -/
theorem kahlerBivector_eq_sum_adapted (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ k : Fin K.complexDim,
      b ⟨2 * k.val + 1, by omega⟩ = K.J (b ⟨2 * k.val, by omega⟩)) :
    K.kahlerBivector =
      ∑ k : Fin K.complexDim,
        exteriorPower.ιMulti ℝ 2 ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] := by
  apply exteriorPower.ext_inner_ιMulti_two
  intro u w
  rw [K.inner_kahlerBivector_ιMulti, ← K.inner_J_left, sum_inner]
  simp_rw [exteriorPower.inner_ιMulti_two]
  rw [← b.sum_inner_mul_inner (K.J u) w]
  have hsplit : ∀ f : Fin (2 * K.complexDim) → ℝ,
      ∑ r : Fin (2 * K.complexDim), f r =
        ∑ k : Fin K.complexDim,
          (f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩) := by
    intro f
    let e : Fin K.complexDim × Fin 2 ≃ Fin (2 * K.complexDim) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm K.complexDim 2))
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    congr 1 <;>
      · congr 1
        ext
        simp [e, finProdFinEquiv, add_comm]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ⟪K.J u, b ⟨2 * k.val, by omega⟩⟫_ℝ = -⟪u, b ⟨2 * k.val + 1, by omega⟩⟫_ℝ := by
    rw [hb k, K.inner_J_left, K.inner_J_right, neg_neg]
  have h2 : ⟪K.J u, b ⟨2 * k.val + 1, by omega⟩⟫_ℝ = ⟪u, b ⟨2 * k.val, by omega⟩⟫_ℝ := by
    rw [hb k, K.inner_J_J]
  rw [h1, h2]
  simp only [real_inner_comm (b _)]
  ring

/-- Coercion of `kahlerPowerBivector K m` to `ExteriorAlgebra ℝ V` on a `J`-adapted orthonormal
basis `b` equals the sum over `m`-element subsets `S` of `∏_{k ∈ S} (b_{2k} ∧ b_{2k+1})`. -/
theorem coe_kahlerPowerBivector_eq_sum_noncommProd (K : KahlerVectorSpace V) (m : ℕ)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ k : Fin K.complexDim,
      b ⟨2 * k.val + 1, by omega⟩ = K.J (b ⟨2 * k.val, by omega⟩)) :
    (kahlerPowerBivector K m : ExteriorAlgebra ℝ V) =
      ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K.complexDim)),
        S.noncommProd
          (fun k ↦ (exteriorPower.ιMulti ℝ 2
            ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] : ExteriorAlgebra ℝ V))
          (fun _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _) := by
  set α : Fin K.complexDim → ExteriorAlgebra ℝ V := fun k ↦
    (exteriorPower.ιMulti ℝ 2 ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] :
      ExteriorAlgebra ℝ V)
  have hcomm : ∀ {U : Finset (Fin K.complexDim)},
      (U : Set (Fin K.complexDim)).Pairwise (Function.onFun Commute α) :=
    fun {_} _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _
  have hω : (K.kahlerBivector : ExteriorAlgebra ℝ V) = ∑ k : Fin K.complexDim, α k := by
    rw [kahlerBivector_eq_sum_adapted K b hb]
    simp [α]
  induction m with
  | zero =>
    rw [coe_kahlerPowerBivector_zero]
    simp
  | succ m ih =>
    rw [coe_kahlerPowerBivector_succ, hω, ih, Finset.sum_mul]
    have hmul :
        ∑ k : Fin K.complexDim,
            α k * ∑ S ∈ Finset.powersetCard m Finset.univ, S.noncommProd α hcomm =
          ((m + 1 : ℕ) : ℝ) •
            ∑ T ∈ Finset.powersetCard (m + 1) Finset.univ, T.noncommProd α hcomm := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner (S : Finset (Fin K.complexDim)) :
          ∑ k : Fin K.complexDim, α k * S.noncommProd α hcomm =
            ∑ k ∈ Sᶜ, (insert k S).noncommProd α hcomm := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have hzero :
            ∑ k ∈ Finset.univ.filter (· ∈ S), α k * S.noncommProd α hcomm = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkS : k ∈ S := (Finset.mem_filter.mp hk).2
          have hS : S.noncommProd α hcomm =
              α k * (S.erase k).noncommProd α hcomm := by
            conv_lhs => rw [← Finset.insert_erase hkS]
            exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase k S)
          rw [hS, ← mul_assoc, ιMulti_two_mul_self, zero_mul]
        rw [hzero, zero_add]
        refine Finset.sum_congr (by ext k; simp) fun k hk ↦ ?_
        have hkS : k ∉ S := by simpa using hk
        exact (Finset.noncommProd_insert_of_notMem _ _ _ _ hkS).symm
      simp_rw [hinner]
      rw [Finset.sum_sigma']
      have hright :
          ((m + 1 : ℕ) : ℝ) •
              ∑ T ∈ Finset.powersetCard (m + 1) Finset.univ, T.noncommProd α hcomm =
            ∑ T ∈ Finset.powersetCard (m + 1) Finset.univ, ∑ _k ∈ T,
              T.noncommProd α hcomm := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hcard : T.card = m + 1 := (Finset.mem_powersetCard.mp hT).2
        rw [Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]
      rw [hright, Finset.sum_sigma']
      refine Finset.sum_bij
        (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun q hq ↦ ?_)
        (fun p _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl,
          Finset.subset_univ, true_and] at hp ⊢
        exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self _ _⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl,
          Finset.subset_univ, true_and] at hp₁ hp₂
        have hk : p₁.2 = p₂.2 := congrArg Sigma.snd h
        have hT : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst h
        have hS : p₁.1 = p₂.1 := by
          have := congrArg (·.erase p₁.2) hT
          rw [Finset.erase_insert hp₁.2, hk, Finset.erase_insert hp₂.2] at this
          exact this
        exact Sigma.ext hS (heq_of_eq hk)
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl,
          Finset.subset_univ, true_and] at hq ⊢
        refine ⟨⟨q.1.erase q.2, q.2⟩, ⟨?_, Finset.notMem_erase q.2 q.1⟩, ?_⟩
        · rw [Finset.card_erase_of_mem hq.2, hq.1]; omega
        · exact Sigma.ext (Finset.insert_erase hq.2) HEq.rfl
    rw [hmul, smul_smul]
    have hpos : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    rw [inv_mul_cancel₀ hpos, one_smul]

private lemma ofFinEmbEquiv_symm_eq_of_strictMono {ι : Type*} [LinearOrder ι] {k : ℕ}
    (s : Set.powersetCard ι k) (f : Fin k → ι) (hf : StrictMono f)
    (hrange : ∀ i, f i ∈ s.val) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = f := by
  ext i
  exact (Finset.orderEmbOfFin_unique (s := s.val) (h := s.property) hrange hf).symm ▸ rfl

private lemma coe_exteriorPower_pairedPowersetCard {n m : ℕ}
    (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (S : Set.powersetCard (Fin n) m) :
    (b.exteriorPower (2 * m) (pairedPowersetCard S) : ExteriorAlgebra ℝ V) =
      S.val.noncommProd
        (fun k ↦ (exteriorPower.ιMulti ℝ 2
          ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] : ExteriorAlgebra ℝ V))
        (fun _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _) := by
  have hbasis : (b.exteriorPower (2 * m) (pairedPowersetCard S) : ExteriorAlgebra ℝ V) =
      ExteriorAlgebra.ιMulti ℝ (2 * m)
        (b ∘ Set.powersetCard.ofFinEmbEquiv.symm (pairedPowersetCard S)) := by
    have h1 : (b.exteriorPower (2 * m)) (pairedPowersetCard S) =
        b.toBasis.exteriorPower (2 * m) (pairedPowersetCard S) := by
      rw [← OrthonormalBasis.toBasis_exteriorPower]
      rfl
    rw [h1, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]
    rfl
  rw [hbasis]
  clear hbasis
  obtain ⟨U, hU⟩ := S
  change ExteriorAlgebra.ιMulti ℝ (2 * m)
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨pairedFinset U, _⟩) =
    U.noncommProd
      (fun k ↦ (exteriorPower.ιMulti ℝ 2
        ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] : ExteriorAlgebra ℝ V))
      (fun _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _)
  induction m generalizing U with
  | zero =>
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hU
    subst hU0
    simp [ExteriorAlgebra.ιMulti_apply]
  | succ m ih =>
    have hUcard : U.card = m + 1 := hU
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    let k := U.min' hne
    have hkU : k ∈ U := Finset.min'_mem U hne
    let U' := U.erase k
    have hU'card : U'.card = m := by rw [Finset.card_erase_of_mem hkU, hUcard]; omega
    have hkU' : k ∉ U' := Finset.notMem_erase k U
    have hUeq : insert k U' = U := Finset.insert_erase hkU
    let sU : Set.powersetCard (Fin (2 * n)) (2 * (m + 1)) :=
      ⟨pairedFinset U, by
        change (pairedFinset U).card = 2 * (m + 1); rw [card_pairedFinset, hUcard]⟩
    let sU' : Set.powersetCard (Fin (2 * n)) (2 * m) :=
      ⟨pairedFinset U', by
        change (pairedFinset U').card = 2 * m; rw [card_pairedFinset, hU'card]⟩
    let f1 : Fin 2 → Fin (2 * n) := ![⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩]
    let f2 : Fin (2 * m) → Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm sU'
    have hf2_mem (j : Fin (2 * m)) : f2 j ∈ pairedFinset U' :=
      Finset.orderEmbOfFin_mem (pairedFinset U') sU'.property j
    have hf_app_strict : StrictMono (Fin.append f1 f2) := by
      intro a b hab
      cases a using Fin.addCases with
      | left ia =>
        cases b using Fin.addCases with
        | left ib =>
          rw [Fin.append_left, Fin.append_left]
          have hlt : ia.val < ib.val := hab
          fin_cases ia <;> fin_cases ib <;> simp_all [f1]
        | right jb =>
          rw [Fin.append_left, Fin.append_right]
          have hmem := hf2_mem jb
          simp only [pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with ⟨j, hjU', hfj⟩
          have hkj : k < j :=
            lt_of_le_of_ne (Finset.min'_le U j (Finset.mem_of_mem_erase hjU'))
              (fun h ↦ hkU' (h ▸ hjU'))
          have hkj_val : k.val < j.val := hkj
          fin_cases ia <;> rcases hfj with h | h <;> rw [h] <;>
            exact Fin.mk_lt_mk.mpr (by omega)
      | right ja =>
        cases b using Fin.addCases with
        | left ib =>
          exfalso
          have hlt : (Fin.natAdd 2 ja).val < (Fin.castAdd (2 * m) ib).val := hab
          simp at hlt
          omega
        | right jb =>
          rw [Fin.append_right, Fin.append_right]
          have hlt : ja < jb := by
            have h' : (Fin.natAdd 2 ja).val < (Fin.natAdd 2 jb).val := hab
            exact Fin.mk_lt_mk.mpr (by simpa using h')
          exact (Set.powersetCard.ofFinEmbEquiv.symm sU').strictMono hlt
    have hf_strict :
        StrictMono (Fin.append f1 f2 ∘ Fin.cast (show 2 * (m + 1) = 2 + 2 * m by omega)) :=
      hf_app_strict.comp (fun _ _ h ↦ h)
    have hf_app_range (j : Fin (2 + 2 * m)) : Fin.append f1 f2 j ∈ pairedFinset U := by
      cases j using Fin.addCases with
      | left ia =>
        rw [Fin.append_left]
        simp only [pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨k, hkU, ?_⟩
        fin_cases ia
        · exact Or.inl rfl
        · exact Or.inr rfl
      | right ja =>
        rw [Fin.append_right]
        have hmem := hf2_mem ja
        simp only [pairedFinset_def, Finset.mem_biUnion] at hmem ⊢
        rcases hmem with ⟨j, hj, hxj⟩
        exact ⟨j, Finset.mem_of_mem_erase hj, hxj⟩
    have hfun := ofFinEmbEquiv_symm_eq_of_strictMono sU _ hf_strict (fun i ↦ hf_app_range _)
    have hcomp :
        (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm sU)) =
          (b ∘ Fin.append f1 f2) ∘ Fin.cast (show 2 * (m + 1) = 2 + 2 * m by omega) := by
      rw [hfun]
      rfl
    change ExteriorAlgebra.ιMulti ℝ (2 * (m + 1))
        (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm sU)) = _
    rw [hcomp, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
    have hcomp_append : (b ∘ Fin.append f1 f2) = Fin.append (b ∘ f1) (b ∘ f2) := by
      ext i
      cases i using Fin.addCases with
      | left ia => simp [Fin.append_left]
      | right ja => simp [Fin.append_right]
    have hleft :
        ExteriorAlgebra.ιMulti ℝ (2 + 2 * m) (b ∘ Fin.append f1 f2) =
          ExteriorAlgebra.ιMulti ℝ 2 (b ∘ f1) * ExteriorAlgebra.ιMulti ℝ (2 * m) (b ∘ f2) := by
      rw [hcomp_append]
      exact TauCeti.ExteriorAlgebra.ιMulti_comp_append
        (R := ℝ) (M := V) (N := V) LinearMap.id (b ∘ f1) (b ∘ f2)
    have hι1 : ExteriorAlgebra.ιMulti ℝ 2 (b ∘ f1) =
        (exteriorPower.ιMulti ℝ 2
          ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] : ExteriorAlgebra ℝ V) := by
      rw [exteriorPower.ιMulti_apply_coe]
      congr 1; ext i; fin_cases i <;> rfl
    have hι2 : ExteriorAlgebra.ιMulti ℝ (2 * m) (b ∘ f2) =
        U'.noncommProd
          (fun k ↦ (exteriorPower.ιMulti ℝ 2
            ![b ⟨2 * k.val, by omega⟩, b ⟨2 * k.val + 1, by omega⟩] : ExteriorAlgebra ℝ V))
          (fun _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _) := ih U' hU'card
    rw [hleft, hι1, hι2]
    set α : Fin n → ExteriorAlgebra ℝ V := fun j ↦
      (exteriorPower.ιMulti ℝ 2 ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] :
        ExteriorAlgebra ℝ V)
    have hcomm : ∀ {W : Finset (Fin n)}, (W : Set (Fin n)).Pairwise (Function.onFun Commute α) :=
      fun {_} _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _
    change α k * U'.noncommProd α hcomm = U.noncommProd α hcomm
    conv_rhs => rw [← hUeq]
    exact (Finset.noncommProd_insert_of_notMem _ _ _ _ hkU').symm

/-- On any `J`-adapted orthonormal basis `b` of `V`, `kahlerPowerBivector K m` is the sum of the
orthonormal basis elements `b_{2i_1} ∧ b_{2i_1+1} ∧ ⋯ ∧ b_{2i_m} ∧ b_{2i_m+1}`. -/
theorem kahlerPowerBivector_eq_sum_adapted (K : KahlerVectorSpace V) (m : ℕ)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ k : Fin K.complexDim,
      b ⟨2 * k.val + 1, by omega⟩ = K.J (b ⟨2 * k.val, by omega⟩)) :
    kahlerPowerBivector K m =
      ∑ S : Set.powersetCard (Fin K.complexDim) m,
        b.exteriorPower (2 * m) (pairedPowersetCard S) := by
  apply Subtype.ext
  rw [coe_kahlerPowerBivector_eq_sum_noncommProd K m b hb, Submodule.coe_sum]
  simp_rw [coe_exteriorPower_pairedPowersetCard b]
  rw [← Finset.sum_attach (Finset.powersetCard m (Finset.univ : Finset (Fin K.complexDim)))]
  let e : {x // x ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K.complexDim))} ≃
      Set.powersetCard (Fin K.complexDim) m :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩
      invFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Squared Hilbert–Schmidt norm of the normalized `m`-th Kähler power:
`‖ω^{∧ m} / m!‖² = binom(dim_ℂ V, m)`. -/
@[simp]
theorem norm_sq_kahlerPowerBivector (K : KahlerVectorSpace V) (m : ℕ) :
    ‖kahlerPowerBivector K m‖ ^ 2 = ((K.complexDim).choose m : ℝ) := by
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  rw [kahlerPowerBivector_eq_sum_adapted K m b hb, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, orthonormal_iff_ite.mp (b.exteriorPower (2 * m)).orthonormal,
    pairedPowersetCard_injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  let e : Set.powersetCard (Fin K.complexDim) m ≃
      {x // x ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K.complexDim))} :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

end KahlerPowers

/-! ### 2. Sharp Wirtinger Inequality, Comass, and Equality Characterization -/

section WirtingerInequality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma norm_ιMulti_orthonormal {k : ℕ} {e : Fin k → V} (he : Orthonormal ℝ e) :
    ‖exteriorPower.ιMulti ℝ k e‖ = 1 := by
  have hgram : Matrix.gram ℝ e = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp [Matrix.gram_apply, Matrix.one_apply, orthonormal_iff_ite.mp he]
  have hsq : ‖exteriorPower.ιMulti ℝ k e‖ ^ 2 = 1 := by
    rw [exteriorPower.norm_ιMulti_sq, hgram, Matrix.det_one]
  nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ k e)]

private lemma exists_scale_ιMulti_of_orthonormalBasis {k : ℕ} (v : Fin k → V)
    (e : OrthonormalBasis (Fin k) ℝ (Submodule.span ℝ (Set.range v))) :
    ∃ c : ℝ, |c| = ‖exteriorPower.ιMulti ℝ k v‖ ∧
      exteriorPower.ιMulti ℝ k v = c • exteriorPower.ιMulti ℝ k (Subtype.val ∘ e) := by
  let W := Submodule.span ℝ (Set.range v)
  let vW : Fin k → W := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hval : exteriorPower.ιMulti ℝ k v =
      (e.toBasis.det vW) • exteriorPower.ιMulti ℝ k (Subtype.val ∘ e) := by
    apply ext_inner_left ℝ
    intro x
    let f : W [⋀^Fin k]→ₗ[ℝ] ℝ :=
      (innerₗ (⋀[ℝ]^k V) x).compAlternatingMap
        ((exteriorPower.ιMulti ℝ k).compLinearMap W.subtype)
    have hdet := AlternatingMap.eq_smul_basis_det e.toBasis f
    have h1 := congrFun (congrArg DFunLike.coe hdet) vW
    simpa [f, vW, real_inner_smul_right, mul_comm, Function.comp_def] using h1
  refine ⟨e.toBasis.det vW, ?_, hval⟩
  have he_orth : Orthonormal ℝ (Subtype.val ∘ e : Fin k → V) :=
    e.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  rw [hval, norm_smul, Real.norm_eq_abs, norm_ιMulti_orthonormal he_orth, mul_one]

private lemma abs_kahlerPowerForm_orthonormalBasis_eq (K : KahlerVectorSpace V) (m : ℕ)
    (W : Submodule ℝ V) (e₁ e₂ : OrthonormalBasis (Fin (2 * m)) ℝ W) :
    |kahlerPowerForm K m (Subtype.val ∘ e₁)| = |kahlerPowerForm K m (Subtype.val ∘ e₂)| := by
  let v : Fin (2 * m) → V := Subtype.val ∘ e₁
  have hspan : Submodule.span ℝ (Set.range v) = W := by
    have h1 : Submodule.span ℝ (Set.range e₁) = ⊤ := e₁.toBasis.span_eq
    have h2 : Set.range v = W.subtype '' Set.range e₁ := Set.range_comp _ _
    rw [h2, ← Submodule.map_span, h1, Submodule.map_top, Submodule.range_subtype]
  let e₂' : OrthonormalBasis (Fin (2 * m)) ℝ (Submodule.span ℝ (Set.range v)) :=
    e₂.map (LinearIsometryEquiv.ofEq W (Submodule.span ℝ (Set.range v)) hspan.symm)
  obtain ⟨c, hc_abs, hscale⟩ := exists_scale_ιMulti_of_orthonormalBasis v e₂'
  have hc1 : |c| = 1 :=
    hc_abs.trans (norm_ιMulti_orthonormal (e₁.orthonormal.comp_linearIsometry W.subtypeₗᵢ))
  have he₂' : (Subtype.val ∘ e₂' : Fin (2 * m) → V) = Subtype.val ∘ e₂ := rfl
  rw [kahlerPowerForm_apply, kahlerPowerForm_apply]
  change |⟪kahlerPowerBivector K m, exteriorPower.ιMulti ℝ (2 * m) v⟫_ℝ| = _
  rw [hscale, he₂', real_inner_smul_right, abs_mul, hc1, one_mul]

private lemma finrank_span_pair_of_orthonormal {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {u v : W}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set W)) = 2 := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  have ho : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;> simp [hu, hv, huv, hvu]
  have hrange : Set.range ![u, v] = ({u, v} : Set W) := by ext x; simp; tauto
  rw [← hrange, finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]

private lemma orthonormalBasis_of_orthonormal_fin {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {n : ℕ} {g : Fin n → W}
    (hg : Orthonormal ℝ g) (hdim : Module.finrank ℝ W = n) :
    ∃ e : OrthonormalBasis (Fin n) ℝ W, ∀ i, e i = g i := by
  have hsp : Submodule.span ℝ (Set.range g) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hg.linearIndependent, Fintype.card_fin, hdim])
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range g) := by rw [hsp]
  exact ⟨OrthonormalBasis.mk hg htop, fun i ↦ congrFun (OrthonormalBasis.coe_mk hg htop) i⟩

private lemma orthonormalBasis_cons {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {k : ℕ} (u : W) (hu : ‖u‖ = 1)
    (f : OrthonormalBasis (Fin k) ℝ (Submodule.span ℝ ({u} : Set W))ᗮ) :
    ∃ e : OrthonormalBasis (Fin (k + 1)) ℝ W,
      e 0 = u ∧ ∀ j : Fin k, e j.succ = (f j : W) := by
  let g : Fin (k + 1) → W := Fin.cons u (fun j ↦ (f j : W))
  have hmem (j : Fin k) : ⟪u, (f j : W)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (f j).property u (Submodule.subset_span rfl)
  have hg_orth : Orthonormal ℝ g := by
    rw [orthonormal_iff_ite]; intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [g, hu]
      | succ j' => simp [g, hmem j', (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero => rw [real_inner_comm]; simp [g, hmem i', Fin.succ_ne_zero i']
      | succ j' =>
        simp only [g, Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp f.orthonormal i' j'
  have hdim : Module.finrank ℝ W = k + 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set W))
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set W)) = 1 :=
      finrank_span_singleton (by intro h; simp [h] at hu)
    have hfdim : Module.finrank ℝ (Submodule.span ℝ ({u} : Set W))ᗮ = k := by
      rw [finrank_eq_card_basis f.toBasis, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := orthonormalBasis_of_orthonormal_fin hg_orth hdim
  exact ⟨e, by simp [he, g], fun j ↦ by simp [he, g]⟩

private lemma orthonormalBasis_cons_cons {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ} (u v : W)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (f : OrthonormalBasis (Fin k) ℝ (Submodule.span ℝ ({u, v} : Set W))ᗮ) :
    ∃ e : OrthonormalBasis (Fin (k + 2)) ℝ W,
      e 0 = u ∧ e 1 = v ∧ ∀ j : Fin k, e j.succ.succ = (f j : W) := by
  let g : Fin (k + 2) → W := Fin.cons u (Fin.cons v (fun j ↦ (f j : W)))
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  have hmu (j : Fin k) : ⟪u, (f j : W)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (f j).property u (Submodule.subset_span (by simp))
  have hmv (j : Fin k) : ⟪v, (f j : W)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (f j).property v (Submodule.subset_span (by simp))
  have hmu' (j : Fin k) : ⟪(f j : W), u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hmu j
  have hmv' (j : Fin k) : ⟪(f j : W), v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hmv j
  have h0ss (j : Fin k) : (0 : Fin (k + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero j.succ).symm
  have h1ss (j : Fin k) : (1 : Fin (k + 2)) ≠ j.succ.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hg_orth : Orthonormal ℝ g := by
    rw [orthonormal_iff_ite]; intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [g, hu]
      | succ j1 =>
        cases j1 using Fin.cases with
        | zero => simp [g, huv]
        | succ j2 => simp [g, hmu j2, h0ss j2]
    | succ i1 =>
      cases i1 using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [g, hvu]
        | succ j1 =>
          cases j1 using Fin.cases with
          | zero => simp [g, hv]
          | succ j2 => simp [g, hmv j2, h1ss j2]
      | succ i2 =>
        cases j using Fin.cases with
        | zero => simp [g, hmu' i2, (h0ss i2).symm]
        | succ j1 =>
          cases j1 using Fin.cases with
          | zero => simp [g, hmv' i2, (h1ss i2).symm]
          | succ j2 =>
            simp only [g, Fin.cons_succ, Fin.succ_inj]
            exact orthonormal_iff_ite.mp f.orthonormal i2 j2
  have hdim : Module.finrank ℝ W = k + 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u, v} : Set W))
    have h2 := finrank_span_pair_of_orthonormal hu hv huv
    have hfdim : Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set W))ᗮ = k := by
      rw [finrank_eq_card_basis f.toBasis, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := orthonormalBasis_of_orthonormal_fin hg_orth hdim
  exact ⟨e, by simp [he, g], by simp [he, g], fun j ↦ by simp [he, g]⟩

private lemma norm_orthogonalProjectionOnto_J_eq_iff (K : KahlerVectorSpace V)
    (W : Submodule ℝ V) (w : W) :
    ‖W.orthogonalProjectionOnto (K.J (w : V))‖ = ‖w‖ ↔ K.J (w : V) ∈ W := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_projection (K.J (w : V)) W
  constructor
  · intro hnorm
    have hperp : ‖Wᗮ.orthogonalProjectionOnto (K.J (w : V))‖ = 0 := by
      have hsq : ‖W.orthogonalProjectionOnto (K.J (w : V))‖ ^ 2 = ‖K.J (w : V)‖ ^ 2 := by
        rw [K.norm_J]; exact congrArg (· ^ 2) hnorm
      nlinarith [norm_nonneg (Wᗮ.orthogonalProjectionOnto (K.J (w : V)))]
    simpa using norm_eq_zero.mp hperp
  · intro hmem
    have hproj : (W.orthogonalProjectionOnto (K.J (w : V)) : V) = K.J (w : V) :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨K.J w, hmem⟩)
    change ‖(W.orthogonalProjectionOnto (K.J (w : V)) : V)‖ = ‖(w : V)‖
    rw [hproj, K.norm_J]

private lemma wirtinger_subspace_orthonormalBasis (K : KahlerVectorSpace V) (m : ℕ) :
    ∀ (W : Submodule ℝ V) (_ : Module.finrank ℝ W = 2 * m)
      (e : OrthonormalBasis (Fin (2 * m)) ℝ W),
      |kahlerPowerForm K m (Subtype.val ∘ e)| ≤ 1 ∧
        (|kahlerPowerForm K m (Subtype.val ∘ e)| = 1 ↔ ∀ w ∈ W, K.J w ∈ W) := by
  induction m with
  | zero =>
    intro W hdim e
    rw [kahlerPowerForm_zero, abs_one]
    refine ⟨le_rfl, ⟨fun _ w hw ↦ ?_, fun _ ↦ rfl⟩⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hdim)
    subst hbot; simp only [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]
  | succ m ih =>
    intro W hdim e
    let T : W →ₗ[ℝ] W :=
      W.orthogonalProjectionOnto.toLinearMap.comp (K.J.toLinearMap.comp W.subtype)
    have hT_inner (a b : W) : ⟪T a, b⟫_ℝ = K.ω (a : V) (b : V) := by
      change ⟪W.orthogonalProjectionOnto (K.J (a : V)), b⟫_ℝ = K.ω (a : V) (b : V)
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, K.inner_J_left]
    have hT_skew (a b : W) : ⟪T a, b⟫_ℝ = -⟪a, T b⟫_ℝ := by
      rw [hT_inner, real_inner_comm, hT_inner, K.ω.neg_eq]
    have hT_norm_le (w : W) : ‖T w‖ ≤ ‖w‖ := by
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_projection (K.J (w : V)) W
      have hsq : ‖T w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        change ‖W.orthogonalProjectionOnto (K.J (w : V))‖ ^ 2 ≤ ‖(w : V)‖ ^ 2
        rw [← K.norm_J (w : V), hpyth]
        nlinarith [sq_nonneg ‖Wᗮ.orthogonalProjectionOnto (K.J (w : V))‖]
      nlinarith [norm_nonneg (T w), norm_nonneg w]
    have hT_norm_eq_iff (w : W) : ‖T w‖ = ‖w‖ ↔ K.J (w : V) ∈ W :=
      norm_orthogonalProjectionOnto_J_eq_iff K W w
    let S : W →ₗ[ℝ] W := -(T.comp T)
    have hS_symm : S.IsSymmetric := fun a b ↦ by
      simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right]
      rw [hT_skew (T a) b, hT_skew a (T b), neg_neg]
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let u : W := hS_symm.eigenvectorBasis hdim i0
    have hu_norm : ‖u‖ = 1 := (hS_symm.eigenvectorBasis hdim).orthonormal.1 i0
    by_cases hTu : T u = 0
    · have hU_dim : Module.finrank ℝ (Submodule.span ℝ ({u} : Set W))ᗮ = 2 * m + 1 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set W))
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set W)) = 1 :=
          finrank_span_singleton (by intro h; simp [h] at hu_norm)
        omega
      let f : OrthonormalBasis (Fin (2 * m + 1)) ℝ (Submodule.span ℝ ({u} : Set W))ᗮ :=
        (stdOrthonormalBasis ℝ _).reindex (finCongr hU_dim)
      obtain ⟨e', he'0, he'succ⟩ := orthonormalBasis_cons u hu_norm f
      have hval_zero : kahlerPowerForm K (m + 1) (Subtype.val ∘ e') = 0 := by
        have hcons : (Subtype.val ∘ e' : Fin (2 * (m + 1)) → V) =
            Matrix.vecCons (u : V) (fun j : Fin (2 * m + 1) ↦ ((f j : W) : V)) := by
          ext i; cases i using Fin.cases with
          | zero => simp [he'0]
          | succ j => simp [he'succ]
        rw [hcons, ← ContinuousAlternatingMap.curryLeft_apply_apply,
          curryLeft_kahlerPowerForm_succ, ContinuousAlternatingMap.wedge_def]
        refine ContinuousAlternatingMap.pairedWedge_apply_eq_zero_of_forall _ _ _ _ _ fun i ↦ ?_
        simp only [Function.comp_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
        have h2 : Matrix.vecCons (u : V) ![((f (Fin.cast (show 1 + 2 * m = 2 * m + 1 by omega) i) :
            W) : V)] = ![(u : V), ((f (Fin.cast (show 1 + 2 * m = 2 * m + 1 by omega) i) :
            W) : V)] := by ext a; fin_cases a <;> rfl
        rw [h2, K.kahlerTwoForm_apply, ← hT_inner, hTu, inner_zero_left]
      rw [abs_kahlerPowerForm_orthonormalBasis_eq K (m + 1) W e e', hval_zero, abs_zero]
      refine ⟨by norm_num, ⟨by norm_num, fun hinv ↦ ?_⟩⟩
      exfalso
      have hnorm1 : ‖T u‖ = 1 := by
        rw [(hT_norm_eq_iff u).mpr (hinv (u : V) u.property), hu_norm]
      simp [hTu] at hnorm1
    · set lam : ℝ := ‖T u‖
      have hlam_pos : 0 < lam := norm_pos_iff.mpr hTu
      have hlam_le : lam ≤ 1 := by simpa [lam, hu_norm] using hT_norm_le u
      let v' : W := lam⁻¹ • T u
      have hv'_norm : ‖v'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam_pos,
          inv_mul_cancel₀ hlam_pos.ne']
      have huv' : ⟪u, v'⟫_ℝ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, hT_inner, K.ω.self_eq_zero, mul_zero]
      have hTu_eq : T u = lam • v' := by simp [v', smul_smul, mul_inv_cancel₀ hlam_pos.ne']
      let P : Submodule ℝ W := Submodule.span ℝ ({u, v'} : Set W)
      let W' : Submodule ℝ V := Pᗮ.map W.subtype
      have hP_perp_dim : Module.finrank ℝ Pᗮ = 2 * m := by
        have hadd := Submodule.finrank_add_finrank_orthogonal P
        have hP2 : Module.finrank ℝ P = 2 :=
          finrank_span_pair_of_orthonormal hu_norm hv'_norm huv'
        omega
      let iso : Pᗮ ≃ₗᵢ[ℝ] W' :=
        { toLinearEquiv := LinearEquiv.ofInjective (W.subtype.comp Pᗮ.subtype)
            (W.injective_subtype.comp Pᗮ.injective_subtype) |>.trans
              (LinearEquiv.ofEq _ _ (by ext x; simp [W', LinearMap.mem_range]))
          norm_map' := fun _ ↦ rfl }
      have hW'_dim : Module.finrank ℝ W' = 2 * m := by
        rw [← iso.toLinearEquiv.finrank_eq, hP_perp_dim]
      let f : OrthonormalBasis (Fin (2 * m)) ℝ Pᗮ :=
        (stdOrthonormalBasis ℝ Pᗮ).reindex (finCongr hP_perp_dim)
      let fV : OrthonormalBasis (Fin (2 * m)) ℝ W' := f.map iso
      obtain ⟨e', he'0, he'1, he'succ⟩ := orthonormalBasis_cons_cons u v' hu_norm hv'_norm huv' f
      have hval_eq : kahlerPowerForm K (m + 1) (Subtype.val ∘ e') =
          lam * kahlerPowerForm K m (Subtype.val ∘ fV) := by
        have hcons : (Subtype.val ∘ e' : Fin (2 * (m + 1)) → V) =
            Matrix.vecCons (u : V) (Matrix.vecCons (v' : V) (Subtype.val ∘ fV)) := by
          ext i; cases i using Fin.cases with
          | zero => simp [he'0]
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => simp [he'1]
            | succ j => simp [he'succ]; rfl
        rw [hcons, ← ContinuousAlternatingMap.curryLeft_apply_apply,
          curryLeft_kahlerPowerForm_succ, ContinuousAlternatingMap.wedge_def]
        have hkill (j : Fin (2 * m)) :
            (K.kahlerTwoForm.curryLeft (u : V)) ![(Subtype.val ∘ fV) j] = 0 := by
          simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
          have h2 : Matrix.vecCons (u : V) ![(Subtype.val ∘ fV) j] =
              ![(u : V), ((f j : W) : V)] := by ext a; fin_cases a <;> rfl
          rw [h2, K.kahlerTwoForm_apply, ← hT_inner, hTu_eq, real_inner_smul_left,
            (Submodule.mem_orthogonal _ _).mp (f j).property v'
              (Submodule.subset_span (by simp)), mul_zero]
        have hpw := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
          (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (K.kahlerTwoForm.curryLeft (u : V)) (kahlerPowerForm K m) (v' : V)
          (Subtype.val ∘ fV) hkill
        have hcast_eq :
            Matrix.vecCons (v' : V) (Subtype.val ∘ fV) ∘
                Fin.cast (show 1 + 2 * m = 2 * m + 1 by omega) =
              Matrix.vecCons (v' : V) (Subtype.val ∘ fV) ∘ Fin.cast (Nat.add_comm 1 (2 * m)) := rfl
        rw [hcast_eq, hpw]
        simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.curryLeft_apply_apply]
        have h2 : Matrix.vecCons (u : V) ![(v' : V)] = ![(u : V), (v' : V)] := by
          ext a; fin_cases a <;> rfl
        rw [h2, K.kahlerTwoForm_apply, ← hT_inner, hTu_eq, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv'_norm, one_pow, mul_one]
      have habs : |kahlerPowerForm K (m + 1) (Subtype.val ∘ e)| =
          lam * |kahlerPowerForm K m (Subtype.val ∘ fV)| := by
        rw [abs_kahlerPowerForm_orthonormalBasis_eq K (m + 1) W e e', hval_eq, abs_mul,
          abs_of_pos hlam_pos]
      obtain ⟨hih_le, hih_eq⟩ := ih W' hW'_dim fV
      rw [habs]
      constructor
      · nlinarith [abs_nonneg (kahlerPowerForm K m (Subtype.val ∘ fV))]
      · have hprod_eq :
            lam * |kahlerPowerForm K m (Subtype.val ∘ fV)| = 1 ↔
              lam = 1 ∧ |kahlerPowerForm K m (Subtype.val ∘ fV)| = 1 :=
          ⟨fun h ↦ ⟨by nlinarith [abs_nonneg (kahlerPowerForm K m (Subtype.val ∘ fV))],
            by nlinarith [abs_nonneg (kahlerPowerForm K m (Subtype.val ∘ fV))]⟩,
           fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩
        rw [hprod_eq, hih_eq]
        have hJu_of_lam1 (hlam1 : lam = 1) :
            K.J (u : V) = (v' : V) ∧ K.J (v' : V) = -(u : V) := by
          have hJu_mem : K.J (u : V) ∈ W := (hT_norm_eq_iff u).mp (by rw [hu_norm]; exact hlam1)
          have hproj : (W.orthogonalProjectionOnto (K.J (u : V)) : V) = K.J (u : V) :=
            congrArg Subtype.val
              (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨K.J u, hJu_mem⟩)
          have hTuv : (T u : V) = (v' : V) := by rw [hTu_eq, hlam1, one_smul]
          have hJu_eq : K.J (u : V) = (v' : V) := hproj.symm.trans hTuv
          exact ⟨hJu_eq, by rw [← hJu_eq, K.J.apply_apply]⟩
        constructor
        · rintro ⟨hlam1, hW'inv⟩ w hw
          obtain ⟨hJu_eq, hJv'_eq⟩ := hJu_of_lam1 hlam1
          have hP_inv : ∀ p ∈ P, K.J (p : V) ∈ W := by
            intro p hp
            rw [Submodule.mem_span_pair] at hp
            rcases hp with ⟨a, b, rfl⟩
            simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, hJu_eq, hJv'_eq]
            exact W.add_mem (W.smul_mem a v'.property) (W.smul_mem b (W.neg_mem u.property))
          let wW : W := ⟨w, hw⟩
          have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := P) wW
          have h1 : K.J ((P.starProjection wW : W) : V) ∈ W :=
            hP_inv _ (P.starProjection_apply_mem wW)
          have h2 : K.J ((Pᗮ.starProjection wW : W) : V) ∈ W := by
            have hJW' := hW'inv _ ⟨Pᗮ.starProjection wW, Pᗮ.starProjection_apply_mem wW, rfl⟩
            rcases hJW' with ⟨y, _, hy⟩
            change K.J (W.subtype (Pᗮ.starProjection wW)) ∈ W
            rw [← hy]; exact y.property
          have hsum : w = ((P.starProjection wW : W) : V) + ((Pᗮ.starProjection wW : W) : V) := by
            rw [← Submodule.coe_add, hdecomp]
          rw [hsum, map_add]
          exact W.add_mem h1 h2
        · intro hWinv
          have hlam1 : lam = 1 := by
            have := (hT_norm_eq_iff u).mpr (hWinv (u : V) u.property)
            rwa [hu_norm] at this
          obtain ⟨hJu_eq, hJv'_eq⟩ := hJu_of_lam1 hlam1
          refine ⟨hlam1, fun w hw ↦ ?_⟩
          rcases hw with ⟨x, hx, rfl⟩
          have hJx_mem : K.J (x : V) ∈ W := hWinv (x : V) x.property
          refine ⟨⟨K.J (x : V), hJx_mem⟩, ?_, rfl⟩
          simp only [SetLike.mem_coe] at hx ⊢
          rw [Submodule.mem_orthogonal] at hx ⊢
          intro p hp
          rw [Submodule.mem_span_pair] at hp
          rcases hp with ⟨a, b, rfl⟩
          have hu0 : ⟪u, x⟫_ℝ = 0 := hx u (Submodule.subset_span (by simp))
          have hv0 : ⟪v', x⟫_ℝ = 0 := hx v' (Submodule.subset_span (by simp))
          change ⟪a • (u : V) + b • (v' : V), K.J (x : V)⟫_ℝ = 0
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            K.inner_J_right, K.inner_J_right, ← K.inner_J_left, ← K.inner_J_left,
            hJu_eq, hJv'_eq, inner_neg_left]
          change a * -⟪v', x⟫_ℝ + b * -(-⟪u, x⟫_ℝ) = 0
          rw [hu0, hv0]; ring

/-- **Sharp Wirtinger inequality** for bivector pairing: for any `2m`-tuple `v` of vectors in a
Kähler vector space `K`, `|⟨ω^{∧ m} / m!, v₁ ∧ ⋯ ∧ v_{2m}⟩| ≤ ‖v₁ ∧ ⋯ ∧ v_{2m}‖`. -/
theorem wirtinger_inequality (K : KahlerVectorSpace V) (m : ℕ) (v : Fin (2 * m) → V) :
    |⟪kahlerPowerBivector K m, exteriorPower.ιMulti ℝ (2 * m) v⟫_ℝ| ≤
      ‖exteriorPower.ιMulti ℝ (2 * m) v‖ := by
  by_cases hv : exteriorPower.ιMulti ℝ (2 * m) v = 0
  · simp [hv]
  · have hli : LinearIndependent ℝ v := (exteriorPower.ιMulti_ne_zero_iff v).mp hv
    let W := Submodule.span ℝ (Set.range v)
    have hdim : Module.finrank ℝ W = 2 * m := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    let e : OrthonormalBasis (Fin (2 * m)) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
    obtain ⟨c, hc_abs, hscale⟩ := exists_scale_ιMulti_of_orthonormalBasis v e
    conv_lhs => rw [hscale]
    rw [real_inner_smul_right, abs_mul, hc_abs, ← kahlerPowerForm_apply]
    have hle := (wirtinger_subspace_orthonormalBasis K m W hdim e).1
    nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ (2 * m) v)]

/-- **Sharp Wirtinger inequality** for the alternating `2m`-form `kahlerPowerForm K m`:
`|ω^{∧ m}/m!(v₁, …, v_{2m})| ≤ ‖v₁ ∧ ⋯ ∧ v_{2m}‖`. -/
theorem wirtinger_inequality_form (K : KahlerVectorSpace V) (m : ℕ) (v : Fin (2 * m) → V) :
    |kahlerPowerForm K m v| ≤ ‖exteriorPower.ιMulti ℝ (2 * m) v‖ := by
  rw [kahlerPowerForm_apply]; exact wirtinger_inequality K m v

/-- Comass upper bound: `‖kahlerPowerForm K m‖ ≤ 1` for all `m : ℕ`. -/
theorem wirtinger_comass_le_one (K : KahlerVectorSpace V) (m : ℕ) :
    ‖kahlerPowerForm K m‖ ≤ 1 := by
  rw [ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti zero_le_one]
  intro v; simpa only [Real.norm_eq_abs, one_mul] using wirtinger_inequality_form K m v

/-- Sharp comass identity: `‖kahlerPowerForm K m‖ = 1` whenever `m ≤ K.complexDim`. -/
theorem wirtinger_comass_eq_one (K : KahlerVectorSpace V) {m : ℕ} (hm : m ≤ K.complexDim) :
    ‖kahlerPowerForm K m‖ = 1 := by
  apply le_antisymm (wirtinger_comass_le_one K m)
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  let S₀ : Finset (Fin K.complexDim) := Finset.univ.filter (fun k : Fin K.complexDim ↦ k.val < m)
  have hS₀_card : S₀.card = m := by
    let e : Fin m ≃ {k : Fin K.complexDim // k ∈ S₀} :=
      { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, by simp [S₀]⟩
        invFun := fun x ↦ ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  let S : Set.powersetCard (Fin K.complexDim) m := ⟨S₀, hS₀_card⟩
  let v : Fin (2 * m) → V :=
    b ∘ Set.powersetCard.ofFinEmbEquiv.symm (pairedPowersetCard S)
  have hv_eq : exteriorPower.ιMulti ℝ (2 * m) v =
      b.exteriorPower (2 * m) (pairedPowersetCard S) := by
    have h1 : b.exteriorPower (2 * m) (pairedPowersetCard S) =
        b.toBasis.exteriorPower (2 * m) (pairedPowersetCard S) := by
      rw [← OrthonormalBasis.toBasis_exteriorPower]; rfl
    rw [h1, exteriorPower.basis_apply]; rfl
  have hval : kahlerPowerForm K m v = 1 := by
    rw [kahlerPowerForm_apply, kahlerPowerBivector_eq_sum_adapted K m b hb, hv_eq, sum_inner]
    simp_rw [orthonormal_iff_ite.mp (b.exteriorPower (2 * m)).orthonormal,
      pairedPowersetCard_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnorm_v : ‖exteriorPower.ιMulti ℝ (2 * m) v‖ = 1 := by
    rw [hv_eq]; exact (b.exteriorPower (2 * m)).orthonormal.1 (pairedPowersetCard S)
  have hle := ContinuousAlternatingMap.le_opNorm_mul_norm_ιMulti (kahlerPowerForm K m) v
  rw [hval, hnorm_v, Real.norm_eq_abs, abs_one, mul_one] at hle
  exact hle

/-- **Wirtinger equality characterization**: a nonzero simple `2m`-vector `v₁ ∧ ⋯ ∧ v_{2m}`
achieves equality `|⟨ω^{∧ m} / m!, v₁ ∧ ⋯ ∧ v_{2m}⟩| = ‖v₁ ∧ ⋯ ∧ v_{2m}‖` if and only if the
`2m`-plane `span{v₁, …, v_{2m}}` is `J`-invariant (a complex `m`-plane). -/
theorem wirtinger_equality_iff_complex (K : KahlerVectorSpace V) (m : ℕ) {v : Fin (2 * m) → V}
    (hv : exteriorPower.ιMulti ℝ (2 * m) v ≠ 0) :
    |⟪kahlerPowerBivector K m, exteriorPower.ιMulti ℝ (2 * m) v⟫_ℝ| =
        ‖exteriorPower.ιMulti ℝ (2 * m) v‖ ↔
      ∀ w ∈ Submodule.span ℝ (Set.range v), K.J w ∈ Submodule.span ℝ (Set.range v) := by
  have hli : LinearIndependent ℝ v := (exteriorPower.ιMulti_ne_zero_iff v).mp hv
  let W := Submodule.span ℝ (Set.range v)
  have hdim : Module.finrank ℝ W = 2 * m := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  let e : OrthonormalBasis (Fin (2 * m)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  obtain ⟨c, hc_abs, hscale⟩ := exists_scale_ιMulti_of_orthonormalBasis v e
  have hpos : 0 < ‖exteriorPower.ιMulti ℝ (2 * m) v‖ := norm_pos_iff.mpr hv
  conv_lhs => lhs; rw [hscale]
  rw [real_inner_smul_right, abs_mul, hc_abs, ← kahlerPowerForm_apply]
  have hcancel :
      ‖exteriorPower.ιMulti ℝ (2 * m) v‖ * |kahlerPowerForm K m (Subtype.val ∘ e)| =
          ‖exteriorPower.ιMulti ℝ (2 * m) v‖ ↔
        |kahlerPowerForm K m (Subtype.val ∘ e)| = 1 :=
    ⟨fun h ↦ mul_left_cancel₀ hpos.ne' (by simpa [mul_one] using h),
     fun h ↦ by rw [h, mul_one]⟩
  rw [hcancel]
  exact (wirtinger_subspace_orthonormalBasis K m W hdim e).2

/-- Form-level statement of the Wirtinger equality characterization. -/
theorem wirtinger_form_equality_iff_complex (K : KahlerVectorSpace V) (m : ℕ)
    {v : Fin (2 * m) → V} (hv : exteriorPower.ιMulti ℝ (2 * m) v ≠ 0) :
    |kahlerPowerForm K m v| = ‖exteriorPower.ιMulti ℝ (2 * m) v‖ ↔
      ∀ w ∈ Submodule.span ℝ (Set.range v), K.J w ∈ Submodule.span ℝ (Set.range v) := by
  rw [kahlerPowerForm_apply]; exact wirtinger_equality_iff_complex K m hv

end WirtingerInequality

/-! ### 3. Canonical Standard Kähler Vector Space Witness -/

section StandardKahlerWitness

private def stdAlmostComplex (n : ℕ) :
    TauCeti.AlmostComplexStructure (EuclideanSpace ℝ (Fin (2 * n))) :=
  let e := TauCeti.complexEuclideanRealLinearIsometryEquiv n
  let mulI : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    DistribSMul.toLinearMap ℝ (EuclideanSpace ℂ (Fin n)) Complex.I
  { toLinearMap := e.toLinearEquiv.toLinearMap.comp (mulI.comp e.symm.toLinearEquiv.toLinearMap)
    square_neg := by
      apply LinearMap.ext; intro v
      change e (Complex.I • e.symm (e (Complex.I • e.symm v))) = -v
      rw [e.symm_apply_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
        e.apply_symm_apply] }

private lemma stdAlmostComplex_inner (n : ℕ) (u v : EuclideanSpace ℝ (Fin (2 * n))) :
    ⟪stdAlmostComplex n u, stdAlmostComplex n v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hnorm (x : EuclideanSpace ℝ (Fin (2 * n))) : ‖stdAlmostComplex n x‖ = ‖x‖ := by
    let e := TauCeti.complexEuclideanRealLinearIsometryEquiv n
    change ‖e (Complex.I • e.symm x)‖ = ‖x‖
    rw [e.norm_map, norm_smul, Complex.norm_I, one_mul, e.symm.norm_map]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, hnorm (u + v), hnorm u, hnorm v]

/-- The canonical standard Kähler vector space structure on
`ℝ^{2n} = EuclideanSpace ℝ (Fin (2 * n))`, obtained by transporting complex multiplication by `i`
on `ℂ^n` along `TauCeti.complexEuclideanRealLinearIsometryEquiv n`. -/
def stdKahlerVectorSpace (n : ℕ) : KahlerVectorSpace (EuclideanSpace ℝ (Fin (2 * n))) :=
  KahlerVectorSpace.mkOfMetricJInvariant (stdAlmostComplex n) (stdAlmostComplex_inner n)

/-- The complex dimension of `stdKahlerVectorSpace n` is `n`. -/
@[simp]
theorem stdKahlerVectorSpace_complexDim (n : ℕ) : (stdKahlerVectorSpace n).complexDim = n := by
  have h := (stdKahlerVectorSpace n).finrank_eq
  rw [finrank_euclideanSpace_fin] at h; omega

private lemma finProdFinEquiv_zero_val {n : ℕ} (k : Fin n) :
    (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (k, (0 : Fin 2))) : Fin (2 * n)) =
      ⟨2 * k.val, by omega⟩ := by
  ext; simp [finProdFinEquiv, mul_comm]

private lemma finProdFinEquiv_one_val {n : ℕ} (k : Fin n) :
    (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (k, (1 : Fin 2))) : Fin (2 * n)) =
      ⟨2 * k.val + 1, by omega⟩ := by
  ext; simp [finProdFinEquiv]; omega

/-- Even coordinate of `(stdKahlerVectorSpace n).J u`: `(J u)_{2k} = -u_{2k + 1}`. -/
@[simp]
theorem stdKahlerVectorSpace_J_apply_even (n : ℕ) (u : EuclideanSpace ℝ (Fin (2 * n)))
    (k : Fin n) :
    (stdKahlerVectorSpace n).J u ⟨2 * k.val, by omega⟩ = -u ⟨2 * k.val + 1, by omega⟩ := by
  change TauCeti.complexEuclideanRealLinearIsometryEquiv n
      (Complex.I • (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm u)
      ⟨2 * k.val, by omega⟩ = -u ⟨2 * k.val + 1, by omega⟩
  rw [← finProdFinEquiv_zero_val k, TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re,
    PiLp.smul_apply, smul_eq_mul, TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply,
    finProdFinEquiv_zero_val k, finProdFinEquiv_one_val k]
  simp

/-- Odd coordinate of `(stdKahlerVectorSpace n).J u`: `(J u)_{2k + 1} = u_{2k}`. -/
@[simp]
theorem stdKahlerVectorSpace_J_apply_odd (n : ℕ) (u : EuclideanSpace ℝ (Fin (2 * n)))
    (k : Fin n) :
    (stdKahlerVectorSpace n).J u ⟨2 * k.val + 1, by omega⟩ = u ⟨2 * k.val, by omega⟩ := by
  change TauCeti.complexEuclideanRealLinearIsometryEquiv n
      (Complex.I • (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm u)
      ⟨2 * k.val + 1, by omega⟩ = u ⟨2 * k.val, by omega⟩
  rw [← finProdFinEquiv_one_val k, TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im,
    PiLp.smul_apply, smul_eq_mul, TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply,
    finProdFinEquiv_zero_val k, finProdFinEquiv_one_val k]
  simp

/-- Action of `(stdKahlerVectorSpace n).J` on the even standard basis vector `e_{2k}`:
`J e_{2k} = e_{2k + 1}`. -/
theorem stdKahlerVectorSpace_J_basisFun_even (n : ℕ) (k : Fin n) :
    (stdKahlerVectorSpace n).J (EuclideanSpace.basisFun (Fin (2 * n)) ℝ ⟨2 * k.val, by omega⟩) =
      EuclideanSpace.basisFun (Fin (2 * n)) ℝ ⟨2 * k.val + 1, by omega⟩ := by
  ext r
  by_cases hr : r.val % 2 = 0
  · let j : Fin n := ⟨r.val / 2, by omega⟩
    have hrj : r = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hrj, stdKahlerVectorSpace_J_apply_even]
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hne1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k.val, by omega⟩ := by
      intro h; have hv := Fin.mk.inj h; omega
    have hne2 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k.val + 1, by omega⟩ := by
      intro h; have hv := Fin.mk.inj h; omega
    simp [hne1, hne2]
  · let j : Fin n := ⟨r.val / 2, by omega⟩
    have hrj : r = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hrj, stdKahlerVectorSpace_J_apply_odd]
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hiff : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) = ⟨2 * k.val, by omega⟩ ↔
        (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * k.val + 1, by omega⟩ := by
      simp only [Fin.mk.injEq]; omega
    simp [hiff]

/-- Action of `(stdKahlerVectorSpace n).J` on the odd standard basis vector `e_{2k + 1}`:
`J e_{2k + 1} = -e_{2k}`. -/
theorem stdKahlerVectorSpace_J_basisFun_odd (n : ℕ) (k : Fin n) :
    (stdKahlerVectorSpace n).J
        (EuclideanSpace.basisFun (Fin (2 * n)) ℝ ⟨2 * k.val + 1, by omega⟩) =
      -EuclideanSpace.basisFun (Fin (2 * n)) ℝ ⟨2 * k.val, by omega⟩ := by
  rw [← stdKahlerVectorSpace_J_basisFun_even n k, (stdKahlerVectorSpace n).J.apply_apply]

/-- Coordinate formula for the standard Kähler symplectic form on `ℝ^{2n}`:
`ω(u, v) = ∑ k, (u_{2k} v_{2k + 1} - u_{2k + 1} v_{2k})`. -/
theorem stdKahlerVectorSpace_omega_apply (n : ℕ) (u v : EuclideanSpace ℝ (Fin (2 * n))) :
    (stdKahlerVectorSpace n).ω u v =
      ∑ k : Fin n,
        (u ⟨2 * k.val, by omega⟩ * v ⟨2 * k.val + 1, by omega⟩ -
          u ⟨2 * k.val + 1, by omega⟩ * v ⟨2 * k.val, by omega⟩) := by
  rw [← (stdKahlerVectorSpace n).inner_J_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : e (k, 0) = ⟨2 * k.val, by omega⟩ := finProdFinEquiv_zero_val k
  have h1 : e (k, 1) = ⟨2 * k.val + 1, by omega⟩ := finProdFinEquiv_one_val k
  rw [h0, h1, stdKahlerVectorSpace_J_apply_even, stdKahlerVectorSpace_J_apply_odd]; ring

/-- Value of the standard Kähler form on an adapted pair `(e_{2k}, e_{2k + 1})`. -/
theorem stdKahlerVectorSpace_omega_basisFun_even_odd (n : ℕ) (k : Fin n) :
    (stdKahlerVectorSpace n).ω
        (EuclideanSpace.basisFun (Fin (2 * n)) ℝ ⟨2 * k.val, by omega⟩)
        (EuclideanSpace.basisFun (Fin (2 * n)) ℝ ⟨2 * k.val + 1, by omega⟩) = 1 := by
  rw [← (stdKahlerVectorSpace n).inner_J_left, stdKahlerVectorSpace_J_basisFun_even,
    real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).orthonormal.1, one_pow]

/-- Sharp positive and negative Wirtinger calibration witness in `ℝ⁴ = ℂ²`:
the complex `2`-plane `span{e₀, e₁}` achieves Wirtinger equality `|⟨ω, e₀ ∧ e₁⟩| = 1 = ‖e₀ ∧ e₁‖`
and is `J`-invariant, whereas the Lagrangian `2`-plane `span{e₀, e₂}` satisfies
`|⟨ω, e₀ ∧ e₂⟩| = 0 < 1 = ‖e₀ ∧ e₂‖` and is not `J`-invariant. -/
theorem stdKahlerVectorSpace_wirtinger_witness :
    let K := stdKahlerVectorSpace 2
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    (exteriorPower.ιMulti ℝ 2 ![e 0, e 1] ≠ 0 ∧
      |⟪kahlerPowerBivector K 1, exteriorPower.ιMulti ℝ 2 ![e 0, e 1]⟫_ℝ| = 1 ∧
      ‖exteriorPower.ιMulti ℝ 2 ![e 0, e 1]‖ = 1 ∧
      (∀ w ∈ Submodule.span ℝ (Set.range ![e 0, e 1]),
        K.J w ∈ Submodule.span ℝ (Set.range ![e 0, e 1]))) ∧
    (exteriorPower.ιMulti ℝ 2 ![e 0, e 2] ≠ 0 ∧
      |⟪kahlerPowerBivector K 1, exteriorPower.ιMulti ℝ 2 ![e 0, e 2]⟫_ℝ| = 0 ∧
      ‖exteriorPower.ιMulti ℝ 2 ![e 0, e 2]‖ = 1 ∧
      ¬ ∀ w ∈ Submodule.span ℝ (Set.range ![e 0, e 2]),
        K.J w ∈ Submodule.span ℝ (Set.range ![e 0, e 2])) := by
  dsimp only
  set K := stdKahlerVectorSpace 2
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  have horth (i j : Fin 4) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal i j
  have hnorm01 : ‖exteriorPower.ιMulti ℝ 2 ![e 0, e 1]‖ = 1 := by
    refine norm_ιMulti_orthonormal ?_
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp [horth]
  have hnorm02 : ‖exteriorPower.ιMulti ℝ 2 ![e 0, e 2]‖ = 1 := by
    refine norm_ιMulti_orthonormal ?_
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp [horth]
  have hne01 : exteriorPower.ιMulti ℝ 2 ![e 0, e 1] ≠ 0 := by intro h; simp [h] at hnorm01
  have hne02 : exteriorPower.ιMulti ℝ 2 ![e 0, e 2] ≠ 0 := by intro h; simp [h] at hnorm02
  have hval01 : |⟪kahlerPowerBivector K 1, exteriorPower.ιMulti ℝ 2 ![e 0, e 1]⟫_ℝ| = 1 := by
    rw [kahlerPowerBivector_one, K.inner_kahlerBivector_ιMulti]
    have h := stdKahlerVectorSpace_omega_basisFun_even_odd 2 0
    simpa [K, e] using congrArg abs h
  have hval02 : |⟪kahlerPowerBivector K 1, exteriorPower.ιMulti ℝ 2 ![e 0, e 2]⟫_ℝ| = 0 := by
    rw [kahlerPowerBivector_one, K.inner_kahlerBivector_ιMulti, ← K.inner_J_left]
    have hJ0 : K.J (e 0) = e 1 := stdKahlerVectorSpace_J_basisFun_even 2 0
    rw [hJ0, horth 1 2]; norm_num
  refine ⟨⟨hne01, hval01, hnorm01, ?_⟩, ⟨hne02, hval02, hnorm02, ?_⟩⟩
  · exact (wirtinger_equality_iff_complex K 1 hne01).mp (by rw [hval01, hnorm01])
  · intro hinv
    have heq := (wirtinger_equality_iff_complex K 1 hne02).mpr hinv
    rw [hval02, hnorm02] at heq; norm_num at heq

end StandardKahlerWitness

end Geometry.Kahler.LinearHodge
