/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import PaperLib.RingTheory.FilteredAlgebra.Gabber.Slopes

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Gabber's Critical Slope Analysis: Localized Algebra and Case 1

This module establishes the commutative `R_K`-algebra structure on the localization
`polySubmonoid⁻¹ (GrRing p q)` at `κ[T] \ {0}` for `2 * q < p`, its action on `WK p q`, homogeneity
of `Ann(GrMod p q)`, length preservation under localization, the degree lower bound
`p ≤ dim_K(R_K / 𝔪)`, separability over `κ[T]` in characteristic zero, and the Case-1
critical-slope conclusion `LocalDeformation.case1_of_minimalPrime`.

## References

* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103**
  (1981), no. 3, 445--468, Theorem I & §II (DOI: `10.2307/2374101`).
-/

public section

namespace PaperLib.Gabber

universe u

/-! ### 1. Homogeneity and Localized `R_K`-Algebra Structure (`2 * q < p`) -/

namespace LocalDeformation

variable (L : LocalDeformation.{u})

/-- The annihilator of `GrMod p q` in `GrRing p q` is a homogeneous ideal when `2 * q < p`. -/
theorem ann_GrMod_isHomogeneous {p q : ℕ} (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    ∀ x ∈ Module.annihilator (L.GrRing p q) (L.GrMod p q), ∀ n : ℕ,
      DirectSum.of (L.GrR p q) n (x n) ∈ Module.annihilator (L.GrRing p q) (L.GrMod p q) := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  dsimp only
  intro x hx n
  rw [Module.mem_annihilator] at hx ⊢
  intro m
  induction m using DirectSum.induction_on with
  | zero => exact smul_zero _
  | add m₁ m₂ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
  | of k y =>
    have hxm : (x • DirectSum.of (L.GrM p q) k y) (n + k) = 0 := by rw [hx]; rfl
    have hdecomp : x = ∑ i ∈ DFinsupp.support x, DirectSum.of (L.GrR p q) i (x i) :=
      (DirectSum.sum_support_of x).symm
    have heq_comp : (x • DirectSum.of (L.GrM p q) k y) (n + k) =
        (DirectSum.of (L.GrR p q) n (x n) • DirectSum.of (L.GrM p q) k y) (n + k) := by
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_smul, DFinsupp.finsetSum_apply]
      by_cases hn : n ∈ DFinsupp.support x
      · rw [Finset.sum_eq_single n]
        · intro i _ hin
          rw [L.grMod_of_smul_of]
          exact DirectSum.of_eq_of_ne (i + k) (n + k) _ (by omega)
        · intro h; exact absurd hn h
      · have hxn0 : x n = 0 := DFinsupp.notMem_support_iff.mp hn
        rw [hxn0, map_zero, zero_smul, DFinsupp.zero_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
        rw [L.grMod_of_smul_of]
        exact DirectSum.of_eq_of_ne (i + k) (n + k) _ (by omega)
    rw [heq_comp, L.grMod_of_smul_of, DirectSum.of_eq_same] at hxm
    rw [L.grMod_of_smul_of, hxm, map_zero]

/-- Multiplicative subset `polySubmonoid = polyToGrRing (nonZeroDivisors κ[T])` of `GrRing p q`. -/
@[expose] noncomputable def polySubmonoid (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    Submonoid (L.GrRing p q) :=
  (nonZeroDivisors (Polynomial L.κ)).map
    (L.polyToGrRing p q hq
      ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)).toMonoidHom

/-- Localized graded ring `R_K = polySubmonoid⁻¹ (GrRing p q)` when `1 ≤ q` and `2 * q < p`. -/
abbrev RK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) : Type u :=
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  Localization (L.polySubmonoid p q hq hpq)

/-- `CommRing` structure on `RK p q hq hpq`. -/
noncomputable abbrev commRingRK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    CommRing (L.RK p q hq hpq) :=
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  inferInstance

/-- Canonical ring homomorphism `GrRing p q →+* RK p q hq hpq`. -/
noncomputable abbrev toRK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    L.GrRing p q →+* L.RK p q hq hpq :=
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  algebraMap (L.GrRing p q) (Localization (L.polySubmonoid p q hq hpq))

/-- Canonical `RatFuncK`-algebra structure on `RK p q hq hpq`. -/
@[expose, instance_reducible]
noncomputable def algebraRatFuncKRK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    Algebra L.RatFuncK (L.RK p q hq hpq) :=
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let φ : L.RatFuncK →+* L.RK p q hq hpq :=
    IsLocalization.map (L.RK p q hq hpq)
      (L.polyToGrRing p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))
      (M := nonZeroDivisors (Polynomial L.κ)) (T := L.polySubmonoid p q hq hpq)
      (fun y hy ↦ ⟨y, hy, rfl⟩)
  φ.toAlgebra

/-- Action ring homomorphism `RK p q hq hpq →+* End_{RatFuncK}(WK)`. -/
@[expose] noncomputable def mulEndRKHom (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    L.RK p q hq hpq →+* Module.End L.RatFuncK
      (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
    L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
  let g : L.GrRing p q →+* Module.End L.RatFuncK
      (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
    { toFun := L.mulEndWKHom hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _ }
  have hg_unit :
      ∀ y : L.polySubmonoid p q hq hpq,
        IsUnit (g.toMonoidHom.domRestrict (L.polySubmonoid p q hq hpq) y) := by
    have hqp : q < p := by omega
    rintro ⟨_, ⟨P, hP, rfl⟩⟩
    have hu : algebraMap (Polynomial L.κ) L.RatFuncK P ≠ 0 := by
      intro h0
      have hP0 : P = 0 := IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by rwa [map_zero])
      exact nonZeroDivisors.ne_zero hP hP0
    let c : L.RatFuncK := algebraMap (Polynomial L.κ) L.RatFuncK P
    let f : Module.End L.RatFuncK (L.WK p q hq hqp) :=
      L.mulEndWKHom hq hqp (L.polyToGrRing p q hq hqp P)
    let hinv : Module.End L.RatFuncK (L.WK p q hq hqp) := c⁻¹ • LinearMap.id
    have hf_eq : ∀ x, f x = c • x := fun x ↦ by
      induction x using LocalizedModule.induction_on with
      | h m s =>
        dsimp only [f, c]
        rw [← Localization.mk_one_eq_algebraMap, L.mulEndWKHom_apply, L.mulEndWK_mk,
          LocalizedModule.mk_smul_mk, one_mul]
        rfl
    refine isUnit_iff_exists.mpr ⟨hinv, ?_, ?_⟩
    · ext x
      change (f * hinv) x = x
      rw [mul_apply_eq_comp]
      simp only [hf_eq, hinv, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      rw [mul_inv_cancel₀ hu, one_smul]
    · ext x
      change (hinv * f) x = x
      rw [mul_apply_eq_comp]
      simp only [hf_eq, hinv, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      rw [inv_mul_cancel₀ hu, one_smul]
  OreLocalization.universalHom g
    (IsUnit.liftRight (g.toMonoidHom.domRestrict (L.polySubmonoid p q hq hpq))
    hg_unit) (fun s ↦ (IsUnit.coe_liftRight _ hg_unit s).symm)

/-- Value of `mulEndRKHom` on `toRK r`. -/
@[simp]
theorem mulEndRKHom_toRK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) (r : L.GrRing p q) :
    L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq r) =
      L.mulEndWKHom hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq) r := by
  have hqp : q < p := by omega
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  dsimp only [mulEndRKHom, toRK]
  exact OreLocalization.universalHom_commutes _ _ _

/-- Action of `mulEndRKHom (toRK r)` on `LocalizedModule.mk m s`. -/
theorem mulEndRKHom_toRK_mk (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) (r : L.GrRing p q)
    (m : L.GrMod p q) (s : nonZeroDivisors (Polynomial L.κ)) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq r) (LocalizedModule.mk m s) =
      LocalizedModule.mk (r • m) s := by
  have hqp : q < p := by omega
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  rw [L.mulEndRKHom_toRK, L.mulEndWKHom_apply]
  exact L.mulEndWK_mk hq hqp r m s

/-- `RK`-module structure on `WK` when `1 ≤ q` and `2 * q < p`. -/
@[expose, instance_reducible]
noncomputable def moduleRKWK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    Module (L.RK p q hq hpq)
      (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
  let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
    L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  Module.compHom (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))
    (L.mulEndRKHom p q hq hpq)

/-- Compatibility `IsScalarTower RatFuncK (RK p q) (WK p q)`. -/
theorem isScalarTower_RK_WK (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
    let _ : Module (L.RK p q hq hpq)
        (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
      L.moduleRKWK p q hq hpq
    IsScalarTower L.RatFuncK (L.RK p q hq hpq)
      (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) := by
  have hqp : q < p := by omega
  dsimp only
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  let _ : Module (L.RK p q hq hpq) (L.WK p q hq hqp) := L.moduleRKWK p q hq hpq
  refine ⟨fun c r w ↦ ?_⟩
  rw [Algebra.smul_def]
  change L.mulEndRKHom p q hq hpq (algebraMap L.RatFuncK (L.RK p q hq hpq) c * r) w =
    c • (L.mulEndRKHom p q hq hpq r w)
  rw [map_mul, mul_apply_eq_comp]
  suffices h : ∀ u : L.WK p q hq hqp,
      L.mulEndRKHom p q hq hpq (algebraMap L.RatFuncK (L.RK p q hq hpq) c) u = c • u from h _
  intro u
  induction c using Localization.induction_on with
  | H P_t =>
    rcases P_t with ⟨P, t⟩
    have hmap : algebraMap L.RatFuncK (L.RK p q hq hpq) (Localization.mk P t) =
        Localization.mk (L.polyToGrRing p q hq hqp P)
          (⟨L.polyToGrRing p q hq hqp t.1, ⟨t.1, t.2, rfl⟩⟩ :
            L.polySubmonoid p q hq hpq) := by
      rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
      change IsLocalization.map (L.RK p q hq hpq) (L.polyToGrRing p q hq hqp)
        (M := nonZeroDivisors (Polynomial L.κ)) (T := L.polySubmonoid p q hq hpq)
        (fun y hy ↦ ⟨y, hy, rfl⟩) (IsLocalization.mk' L.RatFuncK P t) = _
      exact IsLocalization.map_mk' (S := L.RatFuncK) (T := L.polySubmonoid p q hq hpq)
        (fun y hy ↦ ⟨y, hy, rfl⟩) P t
    rw [hmap]
    have hmul : L.mulEndRKHom p q hq hpq
          (Localization.mk (L.polyToGrRing p q hq hqp P)
            (⟨L.polyToGrRing p q hq hqp t.1, ⟨t.1, t.2, rfl⟩⟩ :
              L.polySubmonoid p q hq hpq)) u =
        Localization.mk P t • u := by
      have ht_ne : algebraMap (Polynomial L.κ) L.RatFuncK t.1 ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero t.2
          (IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by rwa [map_zero]))
      have hscale : algebraMap (Polynomial L.κ) L.RatFuncK t.1 •
          L.mulEndRKHom p q hq hpq
            (Localization.mk (L.polyToGrRing p q hq hqp P)
            (⟨L.polyToGrRing p q hq hqp t.1, ⟨t.1, t.2, rfl⟩⟩ :
              L.polySubmonoid p q hq hpq)) u =
          algebraMap (Polynomial L.κ) L.RatFuncK t.1 • (Localization.mk P t • u) := by
        have hLHS : algebraMap (Polynomial L.κ) L.RatFuncK t.1 •
            L.mulEndRKHom p q hq hpq
              (Localization.mk (L.polyToGrRing p q hq hqp P)
            (⟨L.polyToGrRing p q hq hqp t.1, ⟨t.1, t.2, rfl⟩⟩ :
              L.polySubmonoid p q hq hpq)) u =
            L.mulEndRKHom p q hq hpq
              (L.toRK p q hq hpq (L.polyToGrRing p q hq hqp P)) u := by
          have h1 : ∀ v : L.WK p q hq hqp,
              algebraMap (Polynomial L.κ) L.RatFuncK t.1 • v =
              L.mulEndRKHom p q hq hpq
                (L.toRK p q hq hpq (L.polyToGrRing p q hq hqp t.1)) v := fun v ↦ by
            induction v using LocalizedModule.induction_on with
            | h m s =>
              rw [L.mulEndRKHom_toRK_mk, ← Localization.mk_one_eq_algebraMap,
                LocalizedModule.mk_smul_mk, one_mul]
              rfl
          rw [h1, ← mul_apply_eq_comp, ← map_mul]
          congr 2
          change Localization.mk (L.polyToGrRing p q hq hqp t.1) 1 *
              Localization.mk (L.polyToGrRing p q hq hqp P)
                (⟨L.polyToGrRing p q hq hqp t.1, ⟨t.1, t.2, rfl⟩⟩ :
                  L.polySubmonoid p q hq hpq) =
            Localization.mk (L.polyToGrRing p q hq hqp P) 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk']
          rw [IsLocalization.eq]
          exact ⟨1, by simp [mul_comm]⟩
        rw [hLHS, smul_smul]
        have hct : algebraMap (Polynomial L.κ) L.RatFuncK t.1 * Localization.mk P t =
            algebraMap (Polynomial L.κ) L.RatFuncK P := by
          rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
            Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
          exact ⟨1, by simp [mul_comm]⟩
        rw [hct]
        induction u using LocalizedModule.induction_on with
        | h m s =>
          rw [L.mulEndRKHom_toRK_mk, ← Localization.mk_one_eq_algebraMap,
            LocalizedModule.mk_smul_mk, one_mul]
          rfl
      exact (smul_right_injective _ ht_ne) hscale
    exact hmul

/-! ### 2. Disjointness, Length Preservation, and Case-1 Criterion -/

/-- Homogeneous degree of `kappaToGrRing c * grS^i * grGen t^k` in `GrRing p q`. -/
private theorem monomial_gen_pow_deg (p q : ℕ) (hq : 1 ≤ q) (i k : ℕ) (c : L.κ)
    (t : Fin L.numGen) :
    ∃ w : L.GrR p q (p * i + q * k),
      L.kappaToGrRing (p := p) hq c * L.grS p q ^ i * L.grGen p q t ^ k =
        DirectSum.of (L.GrR p q) (p * i + q * k) w := by
  have hof : ∀ {a b : ℕ} (h : a = b) (x : L.GrR p q a),
      DirectSum.of (L.GrR p q) a x = DirectSum.of (L.GrR p q) b (h ▸ x) := by
    rintro a _ rfl x; rfl
  have hgen_pow : ∀ k : ℕ, ∃ v : L.GrR p q (q * k),
      L.grGen p q t ^ k = DirectSum.of (L.GrR p q) (q * k) v := by
    intro k; induction k with
    | zero =>
      simp only [Nat.mul_zero, pow_zero]
      exact ⟨L.mkGrR p q 0 ⟨1, by simp⟩, rfl⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      rw [pow_succ, hv, L.grGen_def, L.grRing_of_mul_of]
      exact ⟨_, hof (by ring : q * k + q = q * (k + 1)) _⟩
  obtain ⟨v, hv⟩ := hgen_pow k
  rw [← (L.ρ_surj c).choose_spec, L.kappaToGrRing_rho hq, L.grS_pow, hv,
    L.grRing_of_mul_of, L.grRing_of_mul_of]
  exact ⟨_, hof (by ring : 0 + p * i + q * k = p * i + q * k) _⟩

/-- If `𝔮` is a homogeneous prime ideal of `GrRing p q` (`1 ≤ q`, `2 * q < p`) with
`grS p q ∉ 𝔮`, then `𝔮` is disjoint from `polySubmonoid p q hq hpq`. -/
theorem disjoint_polySubmonoid_of_grS_notMem {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)), 𝔮.IsPrime →
      (∀ x ∈ 𝔮, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮) →
      L.grS p q ∉ 𝔮 →
      Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q)) := by
  classical
  have hqp : q < p := by omega
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  dsimp only
  intro 𝔮 h𝔮 hhom hgrS
  rw [Set.disjoint_left]
  rintro _ ⟨P, hP, rfl⟩ hmem
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  let d := P.natDegree
  have hc_ne : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hPsum : L.polyToGrRing p q hq hqp P =
      ∑ i ∈ P.support, L.kappaToGrRing (p := p) hq (P.coeff i) * L.grS p q ^ i := by
    conv_lhs => rw [P.as_sum_support]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.polyToGrRing_monomial p q hq hqp i (P.coeff i)
  have hmon_deg : ∀ i c, ∃ w : L.GrR p q (p * i),
      L.kappaToGrRing (p := p) hq c * L.grS p q ^ i = DirectSum.of (L.GrR p q) (p * i) w := by
    intro i c
    have hof : ∀ {a b : ℕ} (h : a = b) (x : L.GrR p q a),
        DirectSum.of (L.GrR p q) a x = DirectSum.of (L.GrR p q) b (h ▸ x) := by
      rintro a _ rfl x; rfl
    rw [← (L.ρ_surj c).choose_spec, L.kappaToGrRing_rho hq, L.grS_pow, L.grRing_of_mul_of]
    exact ⟨_, hof (zero_add (p * i)) _⟩
  have hcomp : DirectSum.of (L.GrR p q) (p * d)
      ((L.polyToGrRing p q hq hqp P) (p * d)) =
      L.kappaToGrRing (p := p) hq (P.coeff d) * L.grS p q ^ d := by
    rw [hPsum, DFinsupp.finsetSum_apply, map_sum]
    have hd_mem : d ∈ P.support := Polynomial.natDegree_mem_support_of_ne_zero hP0
    rw [Finset.sum_eq_single d]
    · obtain ⟨w, hw⟩ := hmon_deg d (P.coeff d)
      rw [hw, DirectSum.of_eq_same]
    · intro i _ hid
      obtain ⟨w, hw⟩ := hmon_deg i (P.coeff i)
      have hne : p * d ≠ p * i := by
        intro heq; exact hid (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) heq.symm)
      rw [hw, DirectSum.of_eq_of_ne (p * i) (p * d) w hne, map_zero]
    · intro h; exact absurd hd_mem h
  have htop_mem : L.kappaToGrRing (p := p) hq (P.coeff d) * L.grS p q ^ d ∈ 𝔮 := by
    rw [← hcomp]; exact hhom _ hmem (p * d)
  have hpow_mem : L.grS p q ^ d ∈ 𝔮 := by
    have h1 := 𝔮.mul_mem_left (L.kappaToGrRing (p := p) hq (P.coeff d)⁻¹) htop_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h1
  cases hd : d with
  | zero =>
    rw [hd, pow_zero] at hpow_mem
    exact h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hpow_mem isUnit_one)
  | succ d' =>
    rw [hd] at hpow_mem
    exact hgrS (h𝔮.mem_of_pow_mem (d' + 1) hpow_mem)

/-- `RK ⧸ 𝔪` is a finite-dimensional field extension of `RatFuncK` whenever `Ann_{RK}(WK) ≤ 𝔪`
and `𝔪` is prime. -/
private theorem finite_and_maximal_of_ann_le {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
    let _ : Module (L.RK p q hq hpq)
        (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
      L.moduleRKWK p q hq hpq
    ∀ (𝔪 : Ideal (L.RK p q hq hpq)), 𝔪.IsPrime →
      Module.annihilator (L.RK p q hq hpq)
        (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) ≤ 𝔪 →
      Module.Finite L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) ∧ 𝔪.IsMaximal := by
  have hqp : q < p := by omega
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  let _ : Module (L.RK p q hq hpq) (L.WK p q hq hqp) := L.moduleRKWK p q hq hpq
  have _ : IsScalarTower L.RatFuncK (L.RK p q hq hpq) (L.WK p q hq hqp) :=
    L.isScalarTower_RK_WK p q hq hpq
  dsimp only
  intro 𝔪 h𝔪 hann
  obtain ⟨hfinWK, _⟩ := L.finite_and_finrank_WK_le (p := p) (q := q) hq hqp
  let J_K := Module.annihilator (L.RK p q hq hpq) (L.WK p q hq hqp)
  -- `RK ⧸ J_K` embeds `RatFuncK`-linearly into `End_{RatFuncK}(WK)`, hence is `RatFuncK`-finite.
  have hfin_end :
      Module.Finite L.RatFuncK (Module.End L.RatFuncK (L.WK p q hq hqp)) :=
    inferInstance
  let fRing : (L.RK p q hq hpq ⧸ J_K) →+* Module.End L.RatFuncK (L.WK p q hq hqp) :=
    Ideal.Quotient.lift J_K (L.mulEndRKHom p q hq hpq) fun r hr ↦ by
      ext w; exact Module.mem_annihilator.mp hr w
  let fQ : (L.RK p q hq hpq ⧸ J_K) →ₗ[L.RatFuncK] Module.End L.RatFuncK (L.WK p q hq hqp) :=
    { toFun := fRing
      map_add' := map_add fRing
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext w
        simp only [RingHom.id_apply, LinearMap.smul_apply]
        have hsmul : c • Ideal.Quotient.mk J_K r =
            Ideal.Quotient.mk J_K (algebraMap L.RatFuncK (L.RK p q hq hpq) c * r) := by
          rw [Algebra.smul_def]
          change Ideal.Quotient.mk J_K (algebraMap L.RatFuncK (L.RK p q hq hpq) c) *
              Ideal.Quotient.mk J_K r = _
          rw [← map_mul]
        rw [hsmul]
        change L.mulEndRKHom p q hq hpq (algebraMap L.RatFuncK (L.RK p q hq hpq) c * r) w = _
        have hsc := (L.isScalarTower_RK_WK p q hq hpq).smul_assoc c r w
        rwa [Algebra.smul_def] at hsc }
  have hfin_quot_JK : Module.Finite L.RatFuncK (L.RK p q hq hpq ⧸ J_K) := by
    have hinj : Function.Injective fQ := by
      intro x y hxy
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, Module.mem_annihilator]
      intro w
      have h0 : L.mulEndRKHom p q hq hpq r₁ w = L.mulEndRKHom p q hq hpq r₂ w :=
        congrArg (fun φ ↦ φ w) hxy
      change L.mulEndRKHom p q hq hpq (r₁ - r₂) w = 0
      rw [map_sub, LinearMap.sub_apply, h0, sub_self]
    exact Module.Finite.of_injective fQ hinj
  let factLin : (L.RK p q hq hpq ⧸ J_K) →ₗ[L.RatFuncK] (L.RK p q hq hpq ⧸ 𝔪) :=
    { toFun := Ideal.Quotient.factor hann
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        rfl }
  have hfin_quot : Module.Finite L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) :=
    Module.Finite.of_surjective factLin (Ideal.Quotient.factor_surjective hann)
  -- A finite-dimensional integral domain over a field is a field, so `𝔪` is maximal.
  have hdom : IsDomain (L.RK p q hq hpq ⧸ 𝔪) := Ideal.Quotient.isDomain 𝔪
  have hfield : IsField (L.RK p q hq hpq ⧸ 𝔪) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
    let lmul : (L.RK p q hq hpq ⧸ 𝔪) →ₗ[L.RatFuncK] (L.RK p q hq hpq ⧸ 𝔪) :=
      LinearMap.mulLeft L.RatFuncK x
    have hinj : Function.Injective lmul := fun a b hab ↦
      mul_left_cancel₀ hx hab
    have hsurj : Function.Surjective lmul :=
      LinearMap.surjective_of_injective hinj
    obtain ⟨y, hy⟩ := hsurj 1
    exact ⟨y, hy⟩
  exact ⟨hfin_quot, (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪).mpr hfield⟩

/-- Degree lower bound `p ≤ dim_{RatFuncK}(RK ⧸ 𝔪)` when `Nat.Coprime p q`, `𝔮` is homogeneous
prime, `grS p q ∉ 𝔮`, and `grGen p q t ∉ 𝔮`. -/
private theorem p_le_finrank_quot_RK {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p)
    (hcop : Nat.Coprime p q) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)), 𝔮.IsPrime →
      (∀ x ∈ 𝔮, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮) →
      L.grS p q ∉ 𝔮 → (∃ t : Fin L.numGen, L.grGen p q t ∉ 𝔮) →
      let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
      Module.Finite L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) →
      p ≤ Module.finrank L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  dsimp only
  intro 𝔮 h𝔮 hhom hgrS ⟨t, hgt⟩ hfin
  let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
  have hdisj :
      Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q)) :=
    L.disjoint_polySubmonoid_of_grS_notMem hq hpq 𝔮 h𝔮 hhom hgrS
  let v : Fin p → (L.RK p q hq hpq ⧸ 𝔪) :=
    fun i ↦ Ideal.Quotient.mk 𝔪 (L.toRK p q hq hpq (L.grGen p q t ^ i.1))
  have hli : LinearIndependent L.RatFuncK v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Write each `c i = Localization.mk (P i) (D i)` and clear denominators by `D = ∏ D i`.
    have hrep : ∀ i : Fin p, ∃ (P : Polynomial L.κ) (d : nonZeroDivisors (Polynomial L.κ)),
        c i = Localization.mk P d := fun i ↦
      Localization.induction_on (c i) (fun x ↦ ⟨x.1, x.2, rfl⟩)
    choose P d hcd using hrep
    let D : nonZeroDivisors (Polynomial L.κ) := ∏ i : Fin p, d i
    let Q : Fin p → Polynomial L.κ := fun i ↦
      P i * ∏ j ∈ Finset.univ.erase i, (d j : Polynomial L.κ)
    have hDQ : ∀ i : Fin p,
        algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ) * c i =
        algebraMap (Polynomial L.κ) L.RatFuncK (Q i) := by
      intro i
      rw [hcd i]
      change Localization.mk (D : Polynomial L.κ) 1 * Localization.mk (P i) (d i) =
        Localization.mk (Q i) 1
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
      refine ⟨1, ?_⟩
      simp only [one_mul, Submonoid.coe_one]
      have hDsplit : (D : Polynomial L.κ) =
          (d i : Polynomial L.κ) * ∏ j ∈ Finset.univ.erase i, (d j : Polynomial L.κ) := by
        have hcoe : (D : Polynomial L.κ) = ∏ i : Fin p, (d i : Polynomial L.κ) :=
          map_prod (nonZeroDivisors (Polynomial L.κ)).subtype d Finset.univ
        rw [hcoe]
        exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (d j : Polynomial L.κ))
          (Finset.mem_univ i)).symm
      dsimp only [Q]
      rw [hDsplit]; ring
    have hsumQ :
        (∑ i : Fin p, L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1) ∈ 𝔮 := by
      have h0 : algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ) •
          (∑ i : Fin p, c i • v i) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      have hterm : ∀ i : Fin p,
          algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ) • (c i • v i) =
          Ideal.Quotient.mk 𝔪 (L.toRK p q hq hpq
            (L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1)) := by
        intro i
        rw [smul_smul, hDQ i]
        dsimp only [v]
        rw [Algebra.smul_def]
        change Ideal.Quotient.mk 𝔪 (algebraMap L.RatFuncK (L.RK p q hq hpq)
            (algebraMap (Polynomial L.κ) L.RatFuncK (Q i))) *
          Ideal.Quotient.mk 𝔪 (L.toRK p q hq hpq (L.grGen p q t ^ i.1)) = _
        rw [← map_mul]
        congr 1
        have halg : algebraMap L.RatFuncK (L.RK p q hq hpq)
            (algebraMap (Polynomial L.κ) L.RatFuncK (Q i)) =
            L.toRK p q hq hpq (L.polyToGrRing p q hq (by omega) (Q i)) := by
          change IsLocalization.map (L.RK p q hq hpq)
            (L.polyToGrRing p q hq (by omega))
            (M := nonZeroDivisors (Polynomial L.κ)) (T := L.polySubmonoid p q hq hpq)
            (fun y hy ↦ ⟨y, hy, rfl⟩) (algebraMap _ _ (Q i)) = _
          exact IsLocalization.map_eq _ _
        rw [halg, ← map_mul]
      simp_rw [hterm] at h0
      rw [← map_sum, ← map_sum] at h0
      have hmem_m : L.toRK p q hq hpq
          (∑ i : Fin p, L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1) ∈ 𝔪 :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hcomap : 𝔪.comap (L.toRK p q hq hpq) = 𝔮 :=
        IsLocalization.under_map_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq)
          h𝔮 hdisj
      rw [← hcomap]
      exact hmem_m
    -- Extract every coefficient `(Q i₀).coeff k = 0` by degree `p * k + q * i₀.1`!
    have hQ0 : ∀ i₀ : Fin p, Q i₀ = 0 := by
      intro i₀
      ext k
      rw [Polynomial.coeff_zero]
      by_contra hne
      let deg : ℕ := p * k + q * i₀.1
      have hcomp_mem : DirectSum.of (L.GrR p q) deg
          ((∑ i : Fin p, L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1) deg) ∈ 𝔮 :=
        hhom _ hsumQ deg
      have hcomp_eq : DirectSum.of (L.GrR p q) deg
          ((∑ i : Fin p, L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1) deg) =
          L.kappaToGrRing (p := p) hq ((Q i₀).coeff k) * L.grS p q ^ k * L.grGen p q t ^ i₀.1 := by
        rw [DFinsupp.finsetSum_apply, map_sum]
        have hterm_eq : ∀ i : Fin p,
            DirectSum.of (L.GrR p q) deg
              ((L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1) deg) =
            if i = i₀ then
              L.kappaToGrRing (p := p) hq ((Q i₀).coeff k) * L.grS p q ^ k * L.grGen p q t ^ i₀.1
            else 0 := by
          intro i
          have hQi : L.polyToGrRing p q hq (by omega) (Q i) * L.grGen p q t ^ i.1 =
              ∑ j ∈ (Q i).support, L.kappaToGrRing (p := p) hq ((Q i).coeff j) *
                L.grS p q ^ j * L.grGen p q t ^ i.1 := by
            conv_lhs => rw [(Q i).as_sum_support, map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [L.polyToGrRing_monomial p q hq (by omega) j ((Q i).coeff j)]
          rw [hQi, DFinsupp.finsetSum_apply, map_sum]
          by_cases hii : i = i₀
          · subst hii
            simp only [↓reduceIte]
            have hk_mem : k ∈ (Q i).support := Polynomial.mem_support_iff.mpr hne
            rw [Finset.sum_eq_single k]
            · obtain ⟨w, hw⟩ := L.monomial_gen_pow_deg p q hq k i.1 ((Q i).coeff k) t
              rw [hw, DirectSum.of_eq_same]
            · intro j _ hjk
              obtain ⟨w, hw⟩ := L.monomial_gen_pow_deg p q hq j i.1 ((Q i).coeff j) t
              have hdeg_ne : deg ≠ p * j + q * i.1 := by
                intro heq; dsimp only [deg] at heq
                have : p * k = p * j := by omega
                exact hjk (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) this).symm
              rw [hw, DirectSum.of_eq_of_ne _ deg w hdeg_ne, map_zero]
            · intro h; exact absurd hk_mem h
          · simp only [hii, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            obtain ⟨w, hw⟩ := L.monomial_gen_pow_deg p q hq j i.1 ((Q i).coeff j) t
            have hdeg_ne : deg ≠ p * j + q * i.1 := by
              intro heq; dsimp only [deg] at heq
              have hmod : (p * k + q * i₀.1) % p = (p * j + q * i.1) % p :=
                congrArg (· % p) heq
              rw [Nat.mul_add_mod, Nat.mul_add_mod] at hmod
              have hmodEq : q * i₀.1 ≡ q * i.1 [MOD p] := hmod
              have hi_mod : i₀.1 ≡ i.1 [MOD p] :=
                Nat.ModEq.cancel_left_of_coprime hcop hmodEq
              have hi_eq : i₀.1 = i.1 := by
                rw [Nat.ModEq, Nat.mod_eq_of_lt i₀.2, Nat.mod_eq_of_lt i.2] at hi_mod
                exact hi_mod
              exact hii (Fin.ext hi_eq.symm)
            rw [hw, DirectSum.of_eq_of_ne _ deg w hdeg_ne, map_zero]
        simp_rw [hterm_eq]
        simp
      rw [hcomp_eq] at hcomp_mem
      have hprod_mem : L.grS p q ^ k * L.grGen p q t ^ i₀.1 ∈ 𝔮 := by
        have h1 := 𝔮.mul_mem_left (L.kappaToGrRing (p := p) hq ((Q i₀).coeff k)⁻¹) hcomp_mem
        rwa [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h1
      rcases h𝔮.mem_or_mem hprod_mem with hs_pow | hg_pow
      · cases k with
        | zero => exact h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hs_pow isUnit_one)
        | succ k' => exact hgrS (h𝔮.mem_of_pow_mem (k' + 1) hs_pow)
      · cases hi0 : i₀.1 with
        | zero =>
          rw [hi0, pow_zero] at hg_pow
          exact h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hg_pow isUnit_one)
        | succ m =>
          rw [hi0] at hg_pow
          exact hgt (h𝔮.mem_of_pow_mem (m + 1) hg_pow)
    intro i
    have hD_ne : algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero D.2
        (IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by rwa [map_zero]))
    have h1 := hDQ i
    rw [hQ0 i, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hD_ne
  simpa using hli.fintype_card_le_finrank

/-- Generic length equality induced by an `eR`-semilinear bijection between modules. -/
private theorem length_eq_of_semilinear_bijection {R S M N : Type*}
    [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (eR : R ≃+* S) (f : M → N) (g : N → M)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (a : R) (x : M), f (a • x) = eR a • f x)
    (hlr : ∀ x, g (f x) = x) (hrl : ∀ y, f (g y) = y) :
    Module.length R M = Module.length S N := by
  have hf_zero : f 0 = 0 := by simpa only [zero_smul, map_zero] using hf_smul 0 0
  let fwdSub : Submodule R M → Submodule S N := fun U ↦
    { carrier := f '' U
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, U.add_mem hx hy, hf_add x y⟩
      zero_mem' := ⟨0, U.zero_mem, hf_zero⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        exact ⟨eR.symm c • x, U.smul_mem (eR.symm c) hx, by rw [hf_smul, eR.apply_symm_apply]⟩ }
  let bwdSub : Submodule S N → Submodule R M := fun V ↦
    { carrier := f ⁻¹' V
      add_mem' := fun hx hy ↦ by change f (_ + _) ∈ V; rw [hf_add]; exact V.add_mem hx hy
      zero_mem' := by change f 0 ∈ V; rw [hf_zero]; exact V.zero_mem
      smul_mem' := fun c _ hx ↦ by change f (c • _) ∈ V; rw [hf_smul]; exact V.smul_mem (eR c) hx }
  let eSub : Submodule R M ≃o Submodule S N :=
    { toFun := fwdSub
      invFun := bwdSub
      left_inv := fun U ↦ by
        ext x; constructor
        · rintro ⟨y, hy, hxy⟩
          have : y = x := by rw [← hlr y, hxy, hlr x]
          exact this ▸ hy
        · intro hx; exact ⟨x, hx, rfl⟩
      right_inv := fun V ↦ by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy; exact ⟨g y, by change f (g y) ∈ V; rwa [hrl], hrl y⟩
      map_rel_iff' := fun {U₁ U₂} ↦ by
        constructor
        · intro h x hx
          rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hxy⟩
          have : y = x := by rw [← hlr y, hxy, hlr x]
          exact this ▸ hy
        · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso eSub

/-- Ring isomorphism between `Localization.AtPrime 𝔮` and `Localization.AtPrime 𝔪` when `𝔮` is
disjoint from `polySubmonoid`. -/
private theorem exists_ringEquiv_atPrime_RK {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)) (h𝔮 : 𝔮.IsPrime)
      (hdisj : Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q))),
      have _ : 𝔮.IsPrime := h𝔮
      let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
      have _ : 𝔪.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq)
          𝔮 h𝔮 hdisj
      ∃ (eR : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime 𝔪)
        (rkToQ : L.RK p q hq hpq →+* Localization.AtPrime 𝔮),
        (∀ r, eR (algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) r) =
          algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) (L.toRK p q hq hpq r)) ∧
        (∀ z, eR.symm (algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) z) = rkToQ z) ∧
        (∀ r, rkToQ (L.toRK p q hq hpq r) =
          algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) r) := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  dsimp only
  intro 𝔮 h𝔮 hdisj
  let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
  have _ : 𝔪.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (L.polySubmonoid p q hq hpq)
      (L.RK p q hq hpq) 𝔮 h𝔮 hdisj
  have hcomap : 𝔪.comap (L.toRK p q hq hpq) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (L.polySubmonoid p q hq hpq)
      (L.RK p q hq hpq) h𝔮 hdisj
  have hSR_sub : L.polySubmonoid p q hq hpq ≤ 𝔮.primeCompl := fun x hx hmem ↦
    Set.disjoint_left.mp hdisj hx hmem
  let toM : L.GrRing p q →+* Localization.AtPrime 𝔪 :=
    (algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪)).comp (L.toRK p q hq hpq)
  let eR_fwd : Localization.AtPrime 𝔮 →+* Localization.AtPrime 𝔪 :=
    IsLocalization.lift (M := 𝔮.primeCompl) (g := toM) (fun y ↦ by
      have hy : L.toRK p q hq hpq y.1 ∈ 𝔪.primeCompl := by
        intro hmem
        have hm' : y.1 ∈ 𝔪.comap (L.toRK p q hq hpq) := hmem; rw [hcomap] at hm'; exact y.2 hm'
      exact IsLocalization.map_units (Localization.AtPrime 𝔪) ⟨_, hy⟩)
  let rkToQ : L.RK p q hq hpq →+* Localization.AtPrime 𝔮 :=
    IsLocalization.lift (M := L.polySubmonoid p q hq hpq) (g := algebraMap (L.GrRing p q)
      (Localization.AtPrime 𝔮)) (fun y ↦
        IsLocalization.map_units (Localization.AtPrime 𝔮) ⟨y.1, hSR_sub y.2⟩)
  let eR_bwd : Localization.AtPrime 𝔪 →+* Localization.AtPrime 𝔮 :=
    IsLocalization.lift (M := 𝔪.primeCompl) (g := rkToQ) (fun y ↦ by
      obtain ⟨r, s, hrs⟩ : ∃ r s, Localization.mk r s = y.1 :=
        Localization.induction_on y.1 fun z ↦ ⟨z.1, z.2, rfl⟩
      have hr : r ∈ 𝔮.primeCompl := by
        intro hr𝔮
        apply y.2
        rw [← hrs]
        have : Localization.mk r s = L.toRK p q hq hpq r * Localization.mk 1 s := by
          change Localization.mk r s = Localization.mk r 1 * Localization.mk 1 s
          rw [Localization.mk_mul, mul_one, one_mul]
        rw [this]
        exact 𝔪.mul_mem_right _ (Ideal.mem_map_of_mem _ hr𝔮)
      have hval : rkToQ y.1 = algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) r *
          (IsLocalization.map_units (Localization.AtPrime 𝔮) ⟨s.1, hSR_sub s.2⟩).unit⁻¹ := by
        rw [← hrs, Localization.mk_eq_mk']
        refine (IsLocalization.lift_mk'_spec _ r _ s).mpr ?_
        rw [← mul_assoc, mul_comm (algebraMap _ _ s.1), mul_assoc]
        change _ = algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) r *
          ((IsLocalization.map_units (Localization.AtPrime 𝔮) ⟨s.1, hSR_sub s.2⟩).unit *
            (IsLocalization.map_units (Localization.AtPrime 𝔮) ⟨s.1, hSR_sub s.2⟩).unit⁻¹)
        rw [Units.mul_inv, mul_one]
      rw [hval]
      exact (IsLocalization.map_units (Localization.AtPrime 𝔮) ⟨r, hr⟩).mul (Units.isUnit _))
  have heR_lr : ∀ x, eR_bwd (eR_fwd x) = x := by
    have hcomp : eR_bwd.comp eR_fwd = RingHom.id _ :=
      IsLocalization.ringHom_ext 𝔮.primeCompl (RingHom.ext fun r ↦ by
        change eR_bwd (eR_fwd (algebraMap _ _ r)) = algebraMap _ _ r
        dsimp only [eR_fwd, eR_bwd, toM, rkToQ]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq,
          IsLocalization.lift_eq])
    exact fun x ↦ RingHom.congr_fun hcomp x
  have heR_rl : ∀ x, eR_fwd (eR_bwd x) = x := by
    have hcomp : eR_fwd.comp eR_bwd = RingHom.id _ :=
      IsLocalization.ringHom_ext 𝔪.primeCompl (RingHom.ext fun z ↦ by
        change eR_fwd (eR_bwd (algebraMap _ _ z)) = algebraMap _ _ z
        have hcomp2 : (eR_fwd.comp rkToQ) = algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) :=
          IsLocalization.ringHom_ext (L.polySubmonoid p q hq hpq) (RingHom.ext fun r ↦ by
            change eR_fwd (rkToQ (algebraMap _ _ r)) = toM r
            dsimp only [rkToQ, eR_fwd]
            rw [IsLocalization.lift_eq, IsLocalization.lift_eq])
        dsimp only [eR_bwd]
        rw [IsLocalization.lift_eq]
        exact RingHom.congr_fun hcomp2 z)
    exact fun x ↦ RingHom.congr_fun hcomp x
  refine ⟨RingEquiv.ofRingHom eR_fwd eR_bwd (RingHom.ext heR_rl) (RingHom.ext heR_lr), rkToQ,
    ?_, ?_, ?_⟩
  · intro r
    change eR_fwd (algebraMap _ _ r) = toM r
    dsimp only [eR_fwd]; exact IsLocalization.lift_eq _ r
  · intro z
    change eR_bwd (algebraMap _ _ z) = rkToQ z
    dsimp only [eR_bwd]; exact IsLocalization.lift_eq _ z
  · intro r
    change rkToQ (algebraMap _ _ r) = algebraMap _ _ r
    dsimp only [rkToQ]; exact IsLocalization.lift_eq _ r

/-- Semilinear map from `WK` to `LocalizedModule 𝔮.primeCompl (GrMod p q)` along `rkToQ`. -/
private theorem exists_wkToLoc_atPrime {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    let _ : Module (L.RK p q hq hpq)
        (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
      L.moduleRKWK p q hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)) (_h𝔮 : 𝔮.IsPrime)
      (_hdisj : Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q)))
      (rkToQ : L.RK p q hq hpq →+* Localization.AtPrime 𝔮),
      (∀ r, rkToQ (L.toRK p q hq hpq r) =
        algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) r) →
      ∃ wkToLoc :
          L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq) →
          LocalizedModule 𝔮.primeCompl (L.GrMod p q),
        (∀ (m : L.GrMod p q) (s : nonZeroDivisors (Polynomial L.κ))
            (hs : L.polyToGrRing p q hq
                ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq) s.1 ∈ 𝔮.primeCompl),
          wkToLoc (LocalizedModule.mk m s) = LocalizedModule.mk m ⟨_, hs⟩) ∧
        (∀ (c : L.RK p q hq hpq)
            (w : L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)),
          wkToLoc (c • w) = rkToQ c • wkToLoc w) := by
  have hqp : q < p := by omega
  dsimp only
  intro 𝔮 h𝔮 hdisj rkToQ hrk_toRK
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Module (L.RK p q hq hpq) (L.WK p q hq hqp) := L.moduleRKWK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  have _ : IsScalarTower L.RatFuncK (L.RK p q hq hpq) (L.WK p q hq hqp) :=
    L.isScalarTower_RK_WK p q hq hpq
  have hSR_sub : L.polySubmonoid p q hq hpq ≤ 𝔮.primeCompl := fun x hx hmem ↦
    Set.disjoint_left.mp hdisj hx hmem
  let wkToLoc : L.WK p q hq hqp → LocalizedModule 𝔮.primeCompl (L.GrMod p q) := fun x ↦
    LocalizedModule.liftOn x
      (fun a ↦ LocalizedModule.mk a.1 ⟨L.polyToGrRing p q hq hqp a.2.1,
        hSR_sub ⟨a.2.1, a.2.2, rfl⟩⟩)
      (fun ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h ↦ by
        rw [LocalizedModule.mk_eq]
        rcases h with ⟨u, hu⟩
        exact ⟨⟨L.polyToGrRing p q hq hqp u.1, hSR_sub ⟨u.1, u.2, rfl⟩⟩, hu⟩)
  refine ⟨wkToLoc, fun m s hs ↦ rfl, fun c w ↦ ?_⟩
  induction c using Localization.induction_on with
  | H r_t =>
    rcases r_t with ⟨r, t⟩
    rcases t.2 with ⟨P, hP, hPt⟩
    induction w using LocalizedModule.induction_on with
    | h m s =>
      have hcw : Localization.mk r t • LocalizedModule.mk m s =
          LocalizedModule.mk (r • m) (⟨P, hP⟩ * s) := by
        have hmulP : algebraMap (Polynomial L.κ) L.RatFuncK P •
            (Localization.mk r t • LocalizedModule.mk m s) =
            algebraMap (Polynomial L.κ) L.RatFuncK P •
              LocalizedModule.mk (r • m) (⟨P, hP⟩ * s) := by
          have hsc := (L.isScalarTower_RK_WK p q hq hpq).smul_assoc
            (algebraMap (Polynomial L.κ) L.RatFuncK P) (Localization.mk r t)
            (LocalizedModule.mk m s)
          rw [← hsc]
          have h1 : algebraMap L.RatFuncK (L.RK p q hq hpq)
              (algebraMap (Polynomial L.κ) L.RatFuncK P) * Localization.mk r t =
              L.toRK p q hq hpq r := by
            have hPmap : algebraMap L.RatFuncK (L.RK p q hq hpq)
                (algebraMap (Polynomial L.κ) L.RatFuncK P) =
                L.toRK p q hq hpq t.1 := by
              rw [← hPt]
              change IsLocalization.map (L.RK p q hq hpq) (L.polyToGrRing p q hq hqp)
                (M := nonZeroDivisors (Polynomial L.κ)) (T := L.polySubmonoid p q hq hpq)
                (fun y hy ↦ ⟨y, hy, rfl⟩) (algebraMap _ _ P) = _
              exact IsLocalization.map_eq _ _
            rw [hPmap]
            change Localization.mk t.1 1 * Localization.mk r t = Localization.mk r 1
            rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
            exact ⟨1, by simp [mul_comm]⟩
          rw [Algebra.smul_def, h1]
          change L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq r) (LocalizedModule.mk m s) =
            algebraMap (Polynomial L.κ) L.RatFuncK P •
              LocalizedModule.mk (r • m) (⟨P, hP⟩ * s)
          rw [L.mulEndRKHom_toRK_mk, ← Localization.mk_one_eq_algebraMap,
            LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, one_mul, mul_smul]
          exact smul_comm P s.1 (r • m)
        have hPne : algebraMap (Polynomial L.κ) L.RatFuncK P ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero hP
            (IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by rwa [map_zero]))
        exact (smul_right_injective _ hPne) hmulP
      rw [hcw]
      change LocalizedModule.mk (r • m) ⟨L.polyToGrRing p q hq hqp (P * s.1), _⟩ =
        rkToQ (Localization.mk r t) •
          LocalizedModule.mk m ⟨L.polyToGrRing p q hq hqp s.1, _⟩
      have hrk : rkToQ (Localization.mk r t) = Localization.mk r ⟨t.1, hSR_sub t.2⟩ := by
        have hspec : L.toRK p q hq hpq t.1 * Localization.mk r t = L.toRK p q hq hpq r := by
          change Localization.mk t.1 1 * Localization.mk r t = Localization.mk r 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
          exact ⟨1, by simp [mul_comm]⟩
        have hmap := congrArg rkToQ hspec
        rw [map_mul, hrk_toRK, hrk_toRK] at hmap
        obtain ⟨U, hU⟩ := IsLocalization.map_units (Localization.AtPrime 𝔮) ⟨t.1, hSR_sub t.2⟩
        apply (Units.mul_right_inj U).mp
        have hU' : (U : Localization.AtPrime 𝔮) =
            algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) t.1 := hU
        rw [hU', hmap,
          ← Localization.mk_one_eq_algebraMap (M := 𝔮.primeCompl) r,
          ← Localization.mk_one_eq_algebraMap (M := 𝔮.primeCompl) t.1,
          Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
        exact ⟨1, by simp [mul_comm]⟩
      rw [hrk, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, map_mul]
      have hPt' : L.polyToGrRing p q hq hqp P = t.1 := hPt
      rw [hPt']

/-- Length preservation between `GrMod_𝔮` and `WK_𝔪` for `𝔮` prime disjoint from `polySubmonoid`. -/
private theorem length_atPrime_eq_length_WK {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : Module (Polynomial L.κ) (L.GrMod p q) :=
      L.polyModGrMod p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    let _ : Module (L.RK p q hq hpq)
        (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq)) :=
      L.moduleRKWK p q hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)) (h𝔮 : 𝔮.IsPrime)
      (hdisj : Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q))),
      have _ : 𝔮.IsPrime := h𝔮
      let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
      have _ : 𝔪.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq)
          𝔮 h𝔮 hdisj
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) =
        Module.length (Localization.AtPrime 𝔪)
          (LocalizedModule 𝔪.primeCompl
            (L.WK p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))) := by
  have hqp : q < p := by omega
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Module (L.RK p q hq hpq) (L.WK p q hq hqp) := L.moduleRKWK p q hq hpq
  dsimp only
  intro 𝔮 h𝔮 hdisj
  let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
  have _ : 𝔪.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (L.polySubmonoid p q hq hpq)
      (L.RK p q hq hpq) 𝔮 h𝔮 hdisj
  have hcomap : 𝔪.comap (L.toRK p q hq hpq) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (L.polySubmonoid p q hq hpq)
      (L.RK p q hq hpq) h𝔮 hdisj
  have hSR_sub : L.polySubmonoid p q hq hpq ≤ 𝔮.primeCompl := fun x hx hmem ↦
    Set.disjoint_left.mp hdisj hx hmem
  obtain ⟨eR, rkToQ, heR_alg, heR_symm_alg, hrk_toRK⟩ :=
    L.exists_ringEquiv_atPrime_RK hq hpq 𝔮 h𝔮 hdisj
  obtain ⟨wkToLoc, hwkToLoc_mk, hwkToLoc_smul⟩ :=
    L.exists_wkToLoc_atPrime hq hpq 𝔮 h𝔮 hdisj rkToQ hrk_toRK
  have htoRK_mem : ∀ s : 𝔮.primeCompl, L.toRK p q hq hpq s.1 ∈ 𝔪.primeCompl := fun s hmem ↦ by
    have hmem' : s.1 ∈ 𝔪.comap (L.toRK p q hq hpq) := hmem
    rw [hcomap] at hmem'
    exact s.2 hmem'
  let fwdFun : LocalizedModule 𝔮.primeCompl (L.GrMod p q) →
      LocalizedModule 𝔪.primeCompl (L.WK p q hq hqp) := fun x ↦
    LocalizedModule.liftOn x
      (fun a ↦ LocalizedModule.mk (LocalizedModule.mk a.1 1)
        ⟨L.toRK p q hq hpq a.2.1, htoRK_mem a.2⟩)
      (fun ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h ↦ by
        rw [LocalizedModule.mk_eq]
        rcases h with ⟨u, hu⟩
        refine ⟨⟨L.toRK p q hq hpq u.1, htoRK_mem u⟩, ?_⟩
        have hact : ∀ (r : L.GrRing p q) (m : L.GrMod p q),
            L.toRK p q hq hpq r • LocalizedModule.mk m (1 : nonZeroDivisors (Polynomial L.κ)) =
            LocalizedModule.mk (r • m) 1 := fun r m ↦
          L.mulEndRKHom_toRK_mk p q hq hpq r m 1
        simp only [Submonoid.smul_def]
        rw [hact, hact, hact, hact]
        exact congrArg (fun y ↦ LocalizedModule.mk y 1) hu)
  let bwdFun : LocalizedModule 𝔪.primeCompl (L.WK p q hq hqp) →
      LocalizedModule 𝔮.primeCompl (L.GrMod p q) := fun x ↦
    LocalizedModule.liftOn x
      (fun a ↦ eR.symm (Localization.mk 1 a.2) • wkToLoc a.1)
      (fun ⟨w₁, s₁⟩ ⟨w₂, s₂⟩ h ↦ by
        rcases h with ⟨u, hu⟩
        have hunit : ∀ t : 𝔪.primeCompl, IsUnit (rkToQ t.1) := fun t ↦ by
          have h1 := (IsLocalization.map_units (Localization.AtPrime 𝔪) t).map eR.symm.toRingHom
          change IsUnit (eR.symm (algebraMap _ _ t.1)) at h1
          rwa [heR_symm_alg] at h1
        have hspec : ∀ t : 𝔪.primeCompl,
            rkToQ t.1 * eR.symm (Localization.mk 1 t) = 1 := fun t ↦ by
          have : algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) t.1 *
              Localization.mk 1 t = 1 := by
            rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
              Localization.mk_self]
          have hmap := congrArg eR.symm this
          rw [map_mul, map_one, heR_symm_alg] at hmap
          exact hmap
        have hkill : (rkToQ u.1 * rkToQ s₁.1 * rkToQ s₂.1) •
            (eR.symm (Localization.mk 1 s₁) • wkToLoc w₁) =
            (rkToQ u.1 * rkToQ s₁.1 * rkToQ s₂.1) •
            (eR.symm (Localization.mk 1 s₂) • wkToLoc w₂) := by
          have hL : rkToQ u.1 * rkToQ s₁.1 * rkToQ s₂.1 * eR.symm (Localization.mk 1 s₁) =
              rkToQ u.1 * rkToQ s₂.1 := by
            calc rkToQ u.1 * rkToQ s₁.1 * rkToQ s₂.1 * eR.symm (Localization.mk 1 s₁)
                = rkToQ u.1 * rkToQ s₂.1 * (rkToQ s₁.1 * eR.symm (Localization.mk 1 s₁)) := by ring
              _ = rkToQ u.1 * rkToQ s₂.1 := by rw [hspec s₁, mul_one]
          have hR : rkToQ u.1 * rkToQ s₁.1 * rkToQ s₂.1 * eR.symm (Localization.mk 1 s₂) =
              rkToQ u.1 * rkToQ s₁.1 := by
            calc rkToQ u.1 * rkToQ s₁.1 * rkToQ s₂.1 * eR.symm (Localization.mk 1 s₂)
                = rkToQ u.1 * rkToQ s₁.1 * (rkToQ s₂.1 * eR.symm (Localization.mk 1 s₂)) := by ring
              _ = rkToQ u.1 * rkToQ s₁.1 := by rw [hspec s₂, mul_one]
          rw [smul_smul, smul_smul, hL, hR, ← smul_smul, ← smul_smul,
            ← hwkToLoc_smul, ← hwkToLoc_smul, ← hwkToLoc_smul, ← hwkToLoc_smul]
          exact congrArg wkToLoc hu
        obtain ⟨U, hU⟩ := ((hunit u).mul (hunit s₁)).mul (hunit s₂)
        rw [← hU] at hkill
        have := congrArg (fun x ↦
          ((U⁻¹ : Units (Localization.AtPrime 𝔮)) : Localization.AtPrime 𝔮) • x) hkill
        simpa [smul_smul] using this)
  have hlr : ∀ x, bwdFun (fwdFun x) = x := fun x ↦ by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change eR.symm (Localization.mk 1 ⟨L.toRK p q hq hpq s.1, htoRK_mem s⟩) •
          wkToLoc (LocalizedModule.mk m 1) = LocalizedModule.mk m s
      rw [hwkToLoc_mk m 1 (hSR_sub ⟨1, (1 : nonZeroDivisors _).2, rfl⟩)]
      have heq1 :
          eR.symm (Localization.mk 1 ⟨L.toRK p q hq hpq s.1, htoRK_mem s⟩) =
          Localization.mk 1 s := by
        apply eR.injective
        rw [eR.apply_symm_apply]
        have hs_spec : algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) s.1 *
            Localization.mk 1 s = 1 := by
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
            Localization.mk_self]
        have hmap := congrArg eR hs_spec
        rw [map_mul, map_one, heR_alg] at hmap
        obtain ⟨U, hU⟩ := IsLocalization.map_units (Localization.AtPrime 𝔪)
          ⟨L.toRK p q hq hpq s.1, htoRK_mem s⟩
        apply (Units.mul_right_inj U).mp
        rw [hU]
        calc algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) (L.toRK p q hq hpq s.1) *
              Localization.mk 1 ⟨L.toRK p q hq hpq s.1, htoRK_mem s⟩
            = 1 := by
              rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
              exact Localization.mk_self ⟨L.toRK p q hq hpq s.1, htoRK_mem s⟩
          _ = algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) (L.toRK p q hq hpq s.1) *
              eR (Localization.mk 1 s) := hmap.symm
      rw [heq1, LocalizedModule.mk_smul_mk, one_smul]
      congr 1
      apply Subtype.ext
      simp only [Submonoid.coe_mul, Submonoid.coe_one, map_one, mul_one]
  have hfwd_smul : ∀ (a : Localization.AtPrime 𝔮)
      (x : LocalizedModule 𝔮.primeCompl (L.GrMod p q)),
      fwdFun (a • x) = eR a • fwdFun x := fun a x ↦ by
    induction a using Localization.induction_on with
    | H r_t =>
      rcases r_t with ⟨r, t⟩
      induction x using LocalizedModule.induction_on with
      | h m s =>
        rw [LocalizedModule.mk_smul_mk]
        have heR_rt : eR (Localization.mk r t) =
            Localization.mk (L.toRK p q hq hpq r)
              ⟨L.toRK p q hq hpq t.1, htoRK_mem t⟩ := by
          have hspec : algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) t.1 *
              Localization.mk r t = algebraMap (L.GrRing p q) (Localization.AtPrime 𝔮) r := by
            rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
            exact ⟨1, by simp [mul_comm]⟩
          have hmap := congrArg eR hspec
          rw [map_mul, heR_alg, heR_alg] at hmap
          obtain ⟨U, hU⟩ := IsLocalization.map_units (Localization.AtPrime 𝔪)
            ⟨L.toRK p q hq hpq t.1, htoRK_mem t⟩
          apply (Units.mul_right_inj U).mp
          have hU' : (U : Localization.AtPrime 𝔪) =
              algebraMap (L.RK p q hq hpq) (Localization.AtPrime 𝔪) (L.toRK p q hq hpq t.1) := hU
          rw [hU', hmap,
            ← Localization.mk_one_eq_algebraMap (M := 𝔪.primeCompl) (L.toRK p q hq hpq r),
            ← Localization.mk_one_eq_algebraMap (M := 𝔪.primeCompl) (L.toRK p q hq hpq t.1),
            Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
          exact ⟨1, by simp [mul_comm]⟩
        rw [heR_rt]
        change LocalizedModule.mk (LocalizedModule.mk (r • m) 1)
            ⟨L.toRK p q hq hpq (t.1 * s.1), _⟩ =
          Localization.mk (L.toRK p q hq hpq r) ⟨L.toRK p q hq hpq t.1, htoRK_mem t⟩ •
            LocalizedModule.mk (LocalizedModule.mk m 1) ⟨L.toRK p q hq hpq s.1, htoRK_mem s⟩
        rw [LocalizedModule.mk_smul_mk]
        have hrm : L.toRK p q hq hpq r •
            LocalizedModule.mk m (1 : nonZeroDivisors (Polynomial L.κ)) =
            LocalizedModule.mk (r • m) 1 :=
          L.mulEndRKHom_toRK_mk p q hq hpq r m 1
        rw [hrm]
        congr 1
        exact Subtype.ext ((L.toRK p q hq hpq).map_mul t.1 s.1)
  have hrl : ∀ y, fwdFun (bwdFun y) = y := fun y ↦ by
    induction y using LocalizedModule.induction_on with
    | h w s =>
      change fwdFun (eR.symm (Localization.mk 1 s) • wkToLoc w) = LocalizedModule.mk w s
      rw [hfwd_smul, eR.apply_symm_apply]
      induction w using LocalizedModule.induction_on with
      | h m P =>
        rw [hwkToLoc_mk m P (hSR_sub ⟨P.1, P.2, rfl⟩)]
        change Localization.mk 1 s • LocalizedModule.mk (LocalizedModule.mk m 1)
            ⟨L.toRK p q hq hpq (L.polyToGrRing p q hq hqp P.1), _⟩ =
          LocalizedModule.mk (LocalizedModule.mk m P) s
        rw [LocalizedModule.mk_smul_mk, one_smul, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, mul_smul]
        congr 1
        change LocalizedModule.mk m 1 =
          L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq (L.polyToGrRing p q hq hqp P.1))
            (LocalizedModule.mk m P)
        rw [L.mulEndRKHom_toRK_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp only [one_smul, Submonoid.smul_def]; rfl⟩
  have hfwd_add : ∀ x₁ x₂, fwdFun (x₁ + x₂) = fwdFun x₁ + fwdFun x₂ := fun x₁ x₂ ↦ by
    induction x₁ using LocalizedModule.induction_on with
    | h m₁ s₁ =>
      induction x₂ using LocalizedModule.induction_on with
      | h m₂ s₂ =>
        rw [LocalizedModule.mk_add_mk]
        change LocalizedModule.mk (LocalizedModule.mk (s₂.1 • m₁ + s₁.1 • m₂) 1)
            ⟨L.toRK p q hq hpq (s₁.1 * s₂.1), _⟩ =
          LocalizedModule.mk (LocalizedModule.mk m₁ 1) ⟨L.toRK p q hq hpq s₁.1, htoRK_mem s₁⟩ +
          LocalizedModule.mk (LocalizedModule.mk m₂ 1) ⟨L.toRK p q hq hpq s₂.1, htoRK_mem s₂⟩
        rw [LocalizedModule.mk_add_mk]
        have hact : ∀ (r : L.GrRing p q) (m : L.GrMod p q),
            L.toRK p q hq hpq r • LocalizedModule.mk m (1 : nonZeroDivisors (Polynomial L.κ)) =
            LocalizedModule.mk (r • m) 1 := fun r m ↦
          L.mulEndRKHom_toRK_mk p q hq hpq r m 1
        simp only [Submonoid.smul_def, hact]
        rw [LocalizedModule.mk_add_mk]
        congr 1
        · rw [LocalizedModule.mk_eq]
          exact ⟨1, by simp only [one_smul, one_mul]⟩
        · exact Subtype.ext ((L.toRK p q hq hpq).map_mul s₁.1 s₂.1)
  exact length_eq_of_semilinear_bijection eR fwdFun bwdFun hfwd_add hfwd_smul hlr hrl

/-- Separability of every element of `GrRing p q` over `κ[T]` modulo `𝔮`, when `RK ⧸ 𝔪` is a
finite field extension of `RatFuncK` and `CharZero L.κ`. -/
private theorem separable_over_poly_mod_prime {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
    let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)), 𝔮.IsPrime →
      Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q)) →
      let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
      𝔪.IsMaximal → Module.Finite L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) →
      ∀ x : L.GrRing p q, ∃ P : Polynomial (Polynomial L.κ),
        P.eval₂
          (L.polyToGrRing p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))
          x ∈ 𝔮 ∧
        P.derivative.eval₂
          (L.polyToGrRing p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))
          x ∉ 𝔮 := by
  classical
  have hqp : q < p := by omega
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  dsimp only
  intro 𝔮 h𝔮 hdisj h𝔪_max hfin x
  let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
  let _ : Field (L.RK p q hq hpq ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : CharZero L.RatFuncK := ⟨fun m n h ↦ by
    have hpoly : (m : Polynomial L.κ) = (n : Polynomial L.κ) :=
      IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by simpa using h)
    exact Nat.cast_injective hpoly⟩
  have hcomap : 𝔪.comap (L.toRK p q hq hpq) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (L.polySubmonoid p q hq hpq)
      (L.RK p q hq hpq) h𝔮 hdisj
  let xbar : L.RK p q hq hpq ⧸ 𝔪 := Ideal.Quotient.mk 𝔪 (L.toRK p q hq hpq x)
  have hint : IsIntegral L.RatFuncK xbar := Algebra.IsIntegral.isIntegral xbar
  let Q : Polynomial L.RatFuncK := minpoly L.RatFuncK xbar
  have hQ_irr : Irreducible Q := minpoly.irreducible hint
  have hQ_sep : Q.Separable := PerfectField.separable_iff_squarefree.mpr hQ_irr.squarefree
  have hQ_zero : Polynomial.aeval xbar Q = 0 := minpoly.aeval L.RatFuncK xbar
  have hQ_deriv : Polynomial.aeval xbar Q.derivative ≠ 0 :=
    hQ_sep.aeval_derivative_ne_zero hQ_zero
  -- Clear denominators of the coefficients of `Q` using a common `D ∈ nonZeroDivisors κ[T]`.
  have hcoeff_rep : ∀ i ∈ Q.support, ∃ (a : Polynomial L.κ)
      (d : nonZeroDivisors (Polynomial L.κ)), Q.coeff i = Localization.mk a d := fun i _ ↦
    Localization.induction_on (Q.coeff i) (fun z ↦ ⟨z.1, z.2, rfl⟩)
  let num : ℕ → Polynomial L.κ := fun i ↦
    if h : i ∈ Q.support then (hcoeff_rep i h).choose else 0
  let den : ℕ → nonZeroDivisors (Polynomial L.κ) := fun i ↦
    if h : i ∈ Q.support then (hcoeff_rep i h).choose_spec.choose else 1
  have hrep_eq : ∀ i ∈ Q.support, Q.coeff i = Localization.mk (num i) (den i) := fun i hi ↦ by
    simp only [num, den, hi, ↓reduceDIte]
    exact (hcoeff_rep i hi).choose_spec.choose_spec
  let D : nonZeroDivisors (Polynomial L.κ) := ∏ i ∈ Q.support, den i
  let P : Polynomial (Polynomial L.κ) :=
    ∑ i ∈ Q.support, Polynomial.monomial i
      (num i * ∏ j ∈ Q.support.erase i, (den j : Polynomial L.κ))
  have hP_map : P.map (algebraMap (Polynomial L.κ) L.RatFuncK) =
      Polynomial.C (algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ)) * Q := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hcoeffP : P.coeff n = ∑ i ∈ Q.support,
        (Polynomial.monomial i
          (num i * ∏ j ∈ Q.support.erase i, (den j : Polynomial L.κ))).coeff n :=
      map_sum (Polynomial.lcoeff (Polynomial L.κ) n) _ _
    rw [hcoeffP]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n]
      · simp only [Polynomial.coeff_monomial_same, hrep_eq n hn]
        change Localization.mk _ 1 = Localization.mk (D : Polynomial L.κ) 1 *
          Localization.mk (num n) (den n)
        rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
        refine ⟨1, ?_⟩
        simp only [one_mul, Submonoid.coe_one]
        have hDsplit : (D : Polynomial L.κ) =
            (den n : Polynomial L.κ) * ∏ j ∈ Q.support.erase n, (den j : Polynomial L.κ) := by
          have hcoe : (D : Polynomial L.κ) = ∏ i ∈ Q.support, (den i : Polynomial L.κ) :=
            map_prod (nonZeroDivisors (Polynomial L.κ)).subtype den Q.support
          rw [hcoe]
          exact (Finset.mul_prod_erase Q.support (fun j ↦ (den j : Polynomial L.κ)) hn).symm
        simp only [Algebra.algebraMap_self, RingHom.id_apply, hDsplit]; ring
      · intro i _ hin; simp [Polynomial.coeff_monomial, hin]
      · intro h; exact absurd hn h
    · have hQn : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hQn, mul_zero]
      rw [Finset.sum_eq_zero, map_zero]
      intro i hi
      have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
      simp [Polynomial.coeff_monomial, hin]
  -- Evaluate `P` and `P.derivative` in `RK ⧸ 𝔪` via `Ideal.Quotient.mk 𝔪 ∘ toRK`.
  let π : L.GrRing p q →+* L.RK p q hq hpq ⧸ 𝔪 :=
    (Ideal.Quotient.mk 𝔪).comp (L.toRK p q hq hpq)
  have hπ_comp : π.comp (L.polyToGrRing p q hq hqp) =
      (algebraMap L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪)).comp
        (algebraMap (Polynomial L.κ) L.RatFuncK) := by
    ext c
    · simp only [RingHom.comp_apply, π]
      change Ideal.Quotient.mk 𝔪 (L.toRK p q hq hpq (L.polyToGrRing p q hq hqp
          (Polynomial.C c))) =
        Ideal.Quotient.mk 𝔪 (algebraMap L.RatFuncK (L.RK p q hq hpq)
          (algebraMap (Polynomial L.κ) L.RatFuncK (Polynomial.C c)))
      congr 1
      change _ = IsLocalization.map (L.RK p q hq hpq) (L.polyToGrRing p q hq hqp)
        (M := nonZeroDivisors (Polynomial L.κ)) (T := L.polySubmonoid p q hq hpq)
        (fun y hy ↦ ⟨y, hy, rfl⟩)
        (algebraMap _ _ (Polynomial.C c))
      exact (IsLocalization.map_eq _ _).symm
    · simp only [RingHom.comp_apply, π]
      change Ideal.Quotient.mk 𝔪 (L.toRK p q hq hpq (L.polyToGrRing p q hq hqp
          Polynomial.X)) =
        Ideal.Quotient.mk 𝔪 (algebraMap L.RatFuncK (L.RK p q hq hpq)
          (algebraMap (Polynomial L.κ) L.RatFuncK Polynomial.X))
      congr 1
      change _ = IsLocalization.map (L.RK p q hq hpq) (L.polyToGrRing p q hq hqp)
        (M := nonZeroDivisors (Polynomial L.κ)) (T := L.polySubmonoid p q hq hpq)
        (fun y hy ↦ ⟨y, hy, rfl⟩)
        (algebraMap _ _ Polynomial.X)
      exact (IsLocalization.map_eq _ _).symm
  have hπ_eval : ∀ R : Polynomial (Polynomial L.κ),
      π (R.eval₂ (L.polyToGrRing p q hq hqp) x) =
      Polynomial.aeval xbar (R.map (algebraMap (Polynomial L.κ) L.RatFuncK)) := fun R ↦ by
    rw [Polynomial.hom_eval₂, hπ_comp, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  refine ⟨P, ?_, ?_⟩
  · have h0 : π (P.eval₂ (L.polyToGrRing p q hq hqp) x) = 0 := by
      rw [hπ_eval P, hP_map, map_mul, hQ_zero, mul_zero]
    have hmem_m : L.toRK p q hq hpq (P.eval₂ (L.polyToGrRing p q hq hqp) x) ∈ 𝔪 :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [← hcomap]; exact hmem_m
  · intro hmem
    have h0 : π (P.derivative.eval₂ (L.polyToGrRing p q hq hqp) x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hmem)
    rw [hπ_eval P.derivative, ← Polynomial.derivative_map, hP_map, Polynomial.derivative_C_mul,
      map_mul, Polynomial.aeval_C] at h0
    have hD_ne : algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ) ≠ 0 := by
      intro hd0
      exact nonZeroDivisors.ne_zero D.2
        (IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by rwa [map_zero]))
    have hD_quot : algebraMap L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪)
        (algebraMap (Polynomial L.κ) L.RatFuncK (D : Polynomial L.κ)) ≠ 0 :=
      (map_ne_zero_iff _
        (RingHom.injective (algebraMap L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪)))).mpr hD_ne
    exact hQ_deriv ((mul_eq_zero.mp h0).resolve_left hD_quot)

/-- Case 1 of the critical slope analysis: if `𝔮` is a minimal prime of `Ann(GrMod p q)` with
`grS p q ∉ 𝔮` and `∃ t, grGen p q t ∉ 𝔮` (`1 ≤ q`, `2 * q < p`, `Nat.Coprime p q`), then
`𝔮` is homogeneous, has finite positive length `Lq` satisfying `Lq * p ≤ L.ℓ`, and satisfies
separability over `κ[T]`. -/
theorem case1_of_minimalPrime {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) (hcop : Nat.Coprime p q) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    ∀ (𝔮 : Ideal (L.GrRing p q))
      (h𝔮 : 𝔮 ∈ (Module.annihilator (L.GrRing p q) (L.GrMod p q)).minimalPrimes),
      have _ : 𝔮.IsPrime := h𝔮.1.1
      L.grS p q ∉ 𝔮 → (∃ t : Fin L.numGen, L.grGen p q t ∉ 𝔮) →
      (∀ x ∈ 𝔮, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮) ∧
      (∃ Lq : ℕ, 1 ≤ Lq ∧ Lq * p ≤ L.ℓ ∧
        Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) = Lq) ∧
      (∀ x : L.GrRing p q, ∃ P : Polynomial (Polynomial L.κ),
        P.eval₂
          (L.polyToGrRing p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))
          x ∈ 𝔮 ∧
        P.derivative.eval₂
          (L.polyToGrRing p q hq ((Nat.le_mul_of_pos_left q Nat.zero_lt_two).trans_lt hpq))
          x ∉ 𝔮) := by
  classical
  have hqp : q < p := by omega
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let _ : CommRing (L.RK p q hq hpq) := L.commRingRK p q hq hpq
  let _ : Algebra L.RatFuncK (L.RK p q hq hpq) := L.algebraRatFuncKRK p q hq hpq
  let _ : Module (L.RK p q hq hpq) (L.WK p q hq hqp) := L.moduleRKWK p q hq hpq
  have _ : IsScalarTower L.RatFuncK (L.RK p q hq hpq) (L.WK p q hq hqp) :=
    L.isScalarTower_RK_WK p q hq hpq
  dsimp only
  intro 𝔮 h𝔮 hgrS hgen
  have h𝔮_prime : 𝔮.IsPrime := h𝔮.1.1
  have hhom : ∀ x ∈ 𝔮, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮 :=
    L.isHomogeneous_of_mem_minimalPrimes hpq _ (L.ann_GrMod_isHomogeneous hpq) 𝔮 h𝔮
  have hdisj :
      Disjoint (L.polySubmonoid p q hq hpq : Set (L.GrRing p q)) (𝔮 : Set (L.GrRing p q)) :=
    L.disjoint_polySubmonoid_of_grS_notMem hq hpq 𝔮 h𝔮_prime hhom hgrS
  let 𝔪 : Ideal (L.RK p q hq hpq) := 𝔮.map (L.toRK p q hq hpq)
  have h𝔪_prime : 𝔪.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq) 𝔮
      h𝔮_prime hdisj
  have hcomap : 𝔪.comap (L.toRK p q hq hpq) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (L.polySubmonoid p q hq hpq) (L.RK p q hq hpq)
      h𝔮_prime hdisj
  -- Show `Ann_{RK}(WK) ≤ 𝔪`.
  have hann_le : Module.annihilator (L.RK p q hq hpq) (L.WK p q hq hqp) ≤ 𝔪 := by
    intro a ha
    obtain ⟨r, s, rfl⟩ : ∃ r s, Localization.mk r s = a :=
      Localization.induction_on a fun z ↦ ⟨z.1, z.2, rfl⟩
    have hr_wk : ∀ m : L.GrMod p q, LocalizedModule.mk (r • m)
        (1 : nonZeroDivisors (Polynomial L.κ)) = 0 := fun m ↦ by
      have h0 : Localization.mk r s • LocalizedModule.mk m
          (1 : nonZeroDivisors (Polynomial L.κ)) = 0 := Module.mem_annihilator.mp ha _
      have h1 : L.toRK p q hq hpq s.1 • (Localization.mk r s •
          LocalizedModule.mk m (1 : nonZeroDivisors (Polynomial L.κ))) = 0 := by
        rw [h0, smul_zero]
      rw [smul_smul] at h1
      have hs_mul : L.toRK p q hq hpq s.1 * Localization.mk r s = L.toRK p q hq hpq r := by
        change Localization.mk s.1 1 * Localization.mk r s = Localization.mk r 1
        rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', IsLocalization.eq]
        exact ⟨1, by simp [mul_comm]⟩
      rw [hs_mul] at h1
      change L.mulEndRKHom p q hq hpq (L.toRK p q hq hpq r) (LocalizedModule.mk m 1) = 0 at h1
      rw [L.mulEndRKHom_toRK_mk] at h1
      exact h1
    -- `GrMod p q` is f.g. over `GrRing p q`, so some `P ∈ polySubmonoid` kills `r • GrMod`.
    have _ : Module.Finite (L.GrRing p q) (L.GrMod p q) := L.moduleFinite_grMod p q
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.GrRing p q) (M := L.GrMod p q)
    have hkill_gen : ∀ z ∈ S, ∃ P : nonZeroDivisors (Polynomial L.κ),
        L.polyToGrRing p q hq hqp P.1 • (r • z) = 0 := fun z _ ↦ by
      have h0 := hr_wk z
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
      obtain ⟨P, hP⟩ := h0
      simp only [one_smul, smul_zero, Submonoid.smul_def] at hP
      change L.polyToGrRing p q hq hqp P.1 • (r • z) = 0 at hP
      exact ⟨P, hP⟩
    choose P hP using hkill_gen
    let Pprod : nonZeroDivisors (Polynomial L.κ) := ∏ z ∈ S.attach, P z.1 z.2
    have hPr_ann : L.polyToGrRing p q hq hqp Pprod.1 * r ∈
        Module.annihilator (L.GrRing p q) (L.GrMod p q) := by
      rw [Module.mem_annihilator]
      intro m
      have hm : m ∈ Submodule.span (L.GrRing p q) (S : Set (L.GrMod p q)) := by rw [hS]; trivial
      refine Submodule.span_induction
        (p := fun m _ ↦ (L.polyToGrRing p q hq hqp Pprod.1 * r) • m = 0)
        ?_ ?_ ?_ ?_ hm
      · intro z hz
        have hdiv : P z hz ∣ Pprod :=
          Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} ↦ P x.1 x.2) (Finset.mem_attach S ⟨z, hz⟩)
        obtain ⟨Q, hQ⟩ := hdiv
        rw [hQ, mul_comm (P z hz) Q, Submonoid.coe_mul, map_mul, mul_assoc, mul_smul, mul_smul,
          hP z hz, smul_zero]
      · exact smul_zero _
      · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_smul, mul_comm _ a, ← smul_smul, hx, smul_zero]
    have hPr_mem : L.polyToGrRing p q hq hqp Pprod.1 * r ∈ 𝔮 := h𝔮.1.2 hPr_ann
    have hr_mem : r ∈ 𝔮 := (h𝔮_prime.mem_or_mem hPr_mem).resolve_left (fun hPm ↦
      Set.disjoint_left.mp hdisj ⟨Pprod.1, Pprod.2, rfl⟩ hPm)
    have : Localization.mk r s = L.toRK p q hq hpq r * Localization.mk 1 s := by
      change Localization.mk r s = Localization.mk r 1 * Localization.mk 1 s
      rw [Localization.mk_mul, mul_one, one_mul]
    rw [this]
    exact 𝔪.mul_mem_right _ (Ideal.mem_map_of_mem _ hr_mem)
  obtain ⟨hfin_quot, h𝔪_max⟩ := L.finite_and_maximal_of_ann_le hq hpq 𝔪 h𝔪_prime hann_le
  obtain ⟨hfinWK, hdimWK⟩ := L.finite_and_finrank_WK_le (p := p) (q := q) hq hqp
  have hp_le : p ≤ Module.finrank L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) :=
    L.p_le_finrank_quot_RK hq hpq hcop 𝔮 h𝔮_prime hhom hgrS hgen hfin_quot
  have hlen_bound :
      Module.length (Localization.AtPrime 𝔪)
          (LocalizedModule 𝔪.primeCompl (L.WK p q hq hqp)) *
        (Module.finrank L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) : ℕ∞) ≤
      (Module.finrank L.RatFuncK (L.WK p q hq hqp) : ℕ∞) :=
    length_mul_finrank_le (K := L.RatFuncK) (B := L.RK p q hq hpq)
      (W := L.WK p q hq hqp) 𝔪
  have hlen_eq :
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) =
      Module.length (Localization.AtPrime 𝔪)
        (LocalizedModule 𝔪.primeCompl (L.WK p q hq hqp)) :=
    L.length_atPrime_eq_length_WK hq hpq 𝔮 h𝔮_prime hdisj
  -- Show `LocalizedModule 𝔮.primeCompl (GrMod p q)` is nontrivial (since `Ann ≤ 𝔮` and `GrMod` fg).
  have hnt : Nontrivial (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) := by
    by_contra hnot
    have hsub : Subsingleton (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) :=
      not_nontrivial_iff_subsingleton.mp hnot
    have _ : Module.Finite (L.GrRing p q) (L.GrMod p q) := L.moduleFinite_grMod p q
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.GrRing p q) (M := L.GrMod p q)
    have hkill : ∀ z ∈ S, ∃ s : 𝔮.primeCompl, s.1 • z = 0 := fun z _ ↦ by
      have h0 : LocalizedModule.mk z (1 : 𝔮.primeCompl) = LocalizedModule.mk 0 1 :=
        Subsingleton.elim _ _
      rw [LocalizedModule.mk_eq] at h0
      obtain ⟨s, hs⟩ := h0
      exact ⟨s, by simpa [Submonoid.smul_def] using hs⟩
    choose s hs using hkill
    let sprod : 𝔮.primeCompl := ∏ z ∈ S.attach, s z.1 z.2
    have hs_ann : sprod.1 ∈ Module.annihilator (L.GrRing p q) (L.GrMod p q) := by
      rw [Module.mem_annihilator]
      intro m
      have hm : m ∈ Submodule.span (L.GrRing p q) (S : Set (L.GrMod p q)) := by rw [hS]; trivial
      refine Submodule.span_induction (p := fun m _ ↦ sprod.1 • m = 0) ?_ ?_ ?_ ?_ hm
      · intro z hz
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} ↦ s x.1 x.2)
          (Finset.mem_attach S ⟨z, hz⟩)
        dsimp only [sprod]; rw [ht, Submonoid.coe_mul, mul_comm, mul_smul, hs z hz, smul_zero]
      · exact smul_zero _
      · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_smul, mul_comm _ a, ← smul_smul, hx, smul_zero]
    exact sprod.2 (h𝔮.1.2 hs_ann)
  have hlen_pos :
      0 < Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) :=
    Module.length_pos
  have hp_pos : (0 : ℕ∞) < (p : ℕ∞) := by exact_mod_cast (by omega : 0 < p)
  have hlen_p_le :
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) *
        (p : ℕ∞) ≤ (L.ℓ : ℕ∞) := by
    rw [hlen_eq]
    let lenM : ℕ∞ := Module.length (Localization.AtPrime 𝔪)
      (LocalizedModule 𝔪.primeCompl (L.WK p q hq hqp))
    have h1 : lenM * (p : ℕ∞) ≤
        lenM * (Module.finrank L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) : ℕ∞) :=
      mul_le_mul_right (by exact_mod_cast hp_le) lenM
    have h2 : lenM * (Module.finrank L.RatFuncK (L.RK p q hq hpq ⧸ 𝔪) : ℕ∞) ≤
        (Module.finrank L.RatFuncK (L.WK p q hq hqp) : ℕ∞) := hlen_bound
    have h3 : (Module.finrank L.RatFuncK (L.WK p q hq hqp) : ℕ∞) ≤
        (L.ℓ : ℕ∞) := by exact_mod_cast hdimWK
    exact h1.trans (h2.trans h3)
  have hlen_ne_top :
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) ≠ ⊤ := by
    intro htop
    rw [htop, ENat.top_mul hp_pos.ne'] at hlen_p_le
    exact (ENat.natCast_lt_top L.ℓ).not_ge hlen_p_le
  lift Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) to ℕ
    using hlen_ne_top with Lq hLq
  have hLq_pos : 1 ≤ Lq := by
    have : (0 : ℕ∞) < (Lq : ℕ∞) := hlen_pos
    exact_mod_cast this
  have hLq_p : Lq * p ≤ L.ℓ := by
    have : ((Lq * p : ℕ) : ℕ∞) ≤ (L.ℓ : ℕ∞) := by simpa [Nat.cast_mul] using hlen_p_le
    exact_mod_cast this
  refine ⟨hhom, ⟨Lq, hLq_pos, hLq_p, rfl⟩, ?_⟩
  exact L.separable_over_poly_mod_prime hq hpq 𝔮 h𝔮_prime hdisj h𝔪_max hfin_quot


end LocalDeformation

end PaperLib.Gabber
