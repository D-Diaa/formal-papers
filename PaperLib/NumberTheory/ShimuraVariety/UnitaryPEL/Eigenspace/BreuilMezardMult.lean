/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert–Samuel Multiplicities and Breuil–Mézard Cycle Expansion

This module formalizes Hilbert–Samuel multiplicities of filtered modules over commutative rings
and the numerical and geometric (cycle-level) Breuil–Mézard framework for potentially crystalline
deformation rings and patched modules:

1. **Hilbert–Samuel length sequences and exact-sequence additivity**:
   `hilbertSamuelLen` (`Module.length R (M ⧸ (I ^ n • ⊤))`), `HasHilbertSamuelMult` (asymptotic
   limit `d! * ℓ_R(M / I^n M) / n^d → e`), uniqueness, linear-equivalence invariance,
   non-vanishing (`0 < e → Nontrivial M`), dimension-zero Artinian length formula, direct-sum and
   finite-product additivity, full short-exact-sequence additivity under the Artin–Rees bound
   (`hasHilbertSamuelMult_add_of_exact_artinRees`), and finite-filtration additivity
   (`hasHilbertSamuelMult_filtration_sum`).
2. **Effective cycles, Breuil–Mézard systems, and patched-module multiplicities**:
   `cycleMult` on the non-negative cycle monoid `ι →₀ ℕ`, `IsNumericalBreuilMezard`,
   `IsGeometricBreuilMezard`, derivation of numerical multiplicities from geometric cycles
   (`numerical_breuilMezard_of_geometric`), additivity over inertial types and Jordan–Hölder
   constituents (`breuilMezard_add_of_jh_add`), non-vanishing and weight-elimination dichotomy
   (`breuilMezard_support_nonvanishing_and_elimination`), uniqueness from singleton types
   (`breuilMezard_unique_of_singleton_types`), and the Kisin / Emerton–Gee / Gee–Kisin
   patching-to-Breuil–Mézard theorem (`breuilMezard_of_exact_patching_functor`).
3. **Concrete non-vacuity witness**: an explicit `d = 0` Artinian Hilbert–Samuel multiplicity
   verification over `ZMod 5` together with a two-weight geometric and numerical Breuil–Mézard
   system.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1987, Ch. 14.
* M. Kisin, *Potentially semi-stable deformation rings*, J. Amer. Math. Soc. 21 (2008),
  513–546.
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) 170 (2009),
  1085–1180.
* Y. Hu and F. Tan, *The Breuil–Mézard conjecture for non-scalar split residual representations*,
  Ann. Sci. ÉNS 48 (2015), 1383–1421.
* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras*, J. Éc. polytech. Math. 7 (2020), 337–371.
-/

public section

namespace PaperLib.BreuilMezardMult

open Filter
open scoped BigOperators Topology

/-! ## Section 1: Hilbert–Samuel Length Sequences, Multiplicity, and Exact-Sequence Additivity -/

section HilbertSamuel

/-- The `n`-th Hilbert–Samuel quotient length `ℓ_R(M / I^n M)` of an `R`-module `M` with respect
to an ideal `I ≤ R`. -/
noncomputable def hilbertSamuelLen (R : Type*) [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ∞ :=
  Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M)))

/-- Explicit formula for `hilbertSamuelLen`. -/
lemma hilbertSamuelLen_apply (R : Type*) [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    hilbertSamuelLen R I M n = Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) := by
  rfl

/-- Every subsingleton module has zero Hilbert–Samuel lengths. -/
@[simp]
lemma hilbertSamuelLen_subsingleton (R : Type*) [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] (n : ℕ) :
    hilbertSamuelLen R I M n = 0 := by
  rw [hilbertSamuelLen_apply]
  exact Module.length_eq_zero

private lemma ideal_smul_top_map {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (I : Ideal R) (f : M₁ →ₗ[R] M₂)
    (hf : Function.Surjective f) :
    (I • (⊤ : Submodule R M₁)).map f = I • (⊤ : Submodule R M₂) := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]

private def quotEquivOfMapEq {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {K₁ : Submodule R M₁} {K₂ : Submodule R M₂}
    (e : M₁ ≃ₗ[R] M₂) (hmap : K₁.map e.toLinearMap = K₂) :
    (M₁ ⧸ K₁) ≃ₗ[R] (M₂ ⧸ K₂) := by
  have h1 : K₁ ≤ K₂.comap e.toLinearMap := by
    rw [← Submodule.map_le_iff_le_comap, hmap]
  have h2 : K₂ ≤ K₁.comap e.symm.toLinearMap := by
    rw [← Submodule.map_le_iff_le_comap, ← hmap]
    intro x hx
    rcases hx with ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  exact
    { toLinearMap := Submodule.mapQ K₁ K₂ e.toLinearMap h1
      invFun := Submodule.mapQ K₂ K₁ e.symm.toLinearMap h2
      left_inv := fun x ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁ x
        change Submodule.Quotient.mk (e.symm (e a)) = Submodule.Quotient.mk a
        rw [e.symm_apply_apply]
      right_inv := fun y ↦ by
        obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective K₂ y
        change Submodule.Quotient.mk (e (e.symm b)) = Submodule.Quotient.mk b
        rw [e.apply_symm_apply] }

/-- `R`-linearly isomorphic modules have identical Hilbert–Samuel length sequences. -/
theorem hilbertSamuelLen_congr {R : Type*} [CommRing R] (I : Ideal R)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (n : ℕ) :
    hilbertSamuelLen R I M₁ n = hilbertSamuelLen R I M₂ n := by
  rw [hilbertSamuelLen_apply, hilbertSamuelLen_apply]
  have hmap : (I ^ n • (⊤ : Submodule R M₁)).map e.toLinearMap = I ^ n • (⊤ : Submodule R M₂) :=
    ideal_smul_top_map (I ^ n) e.toLinearMap e.surjective
  exact (quotEquivOfMapEq e hmap).length_eq

/-- Monotonicity of the Hilbert–Samuel length sequence: `m ≤ n → ℓ(M / I^m M) ≤ ℓ(M / I^n M)`. -/
lemma hilbertSamuelLen_mono {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] {m n : ℕ} (hmn : m ≤ n) :
    hilbertSamuelLen R I M m ≤ hilbertSamuelLen R I M n := by
  rw [hilbertSamuelLen_apply, hilbertSamuelLen_apply]
  have hle : I ^ n • (⊤ : Submodule R M) ≤ I ^ m • (⊤ : Submodule R M) :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)
  exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

private lemma ideal_smul_top_prod {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (I : Ideal R) :
    I • (⊤ : Submodule R (M₁ × M₂)) =
      (I • (⊤ : Submodule R M₁)).prod (I • (⊤ : Submodule R M₂)) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr x _
    change (r • x.1, r • x.2) ∈ (I • (⊤ : Submodule R M₁)).prod (I • (⊤ : Submodule R M₂))
    exact ⟨Submodule.smul_mem_smul hr trivial, Submodule.smul_mem_smul hr trivial⟩
  · intro x hx
    have hx1 : (x.1, (0 : M₂)) ∈ I • (⊤ : Submodule R (M₁ × M₂)) := by
      have hmem : x.1 ∈ I • (⊤ : Submodule R M₁) := hx.1
      have hmap : (I • (⊤ : Submodule R M₁)).map (LinearMap.inl R M₁ M₂) ≤
          I • (⊤ : Submodule R (M₁ × M₂)) := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      exact hmap ⟨x.1, hmem, rfl⟩
    have hx2 : ((0 : M₁), x.2) ∈ I • (⊤ : Submodule R (M₁ × M₂)) := by
      have hmem : x.2 ∈ I • (⊤ : Submodule R M₂) := hx.2
      have hmap : (I • (⊤ : Submodule R M₂)).map (LinearMap.inr R M₁ M₂) ≤
          I • (⊤ : Submodule R (M₁ × M₂)) := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      exact hmap ⟨x.2, hmem, rfl⟩
    have hsum : x = (x.1, (0 : M₂)) + ((0 : M₁), x.2) := by ext <;> simp
    rw [hsum]
    exact Submodule.add_mem _ hx1 hx2

/-- Direct-sum additivity of Hilbert–Samuel length sequences. -/
@[simp]
theorem hilbertSamuelLen_prod (R : Type*) [CommRing R] (I : Ideal R)
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (n : ℕ) :
    hilbertSamuelLen R I (M₁ × M₂) n = hilbertSamuelLen R I M₁ n + hilbertSamuelLen R I M₂ n := by
  rw [hilbertSamuelLen_apply, hilbertSamuelLen_apply, hilbertSamuelLen_apply,
    ideal_smul_top_prod (I ^ n)]
  let q1 := (I ^ n • (⊤ : Submodule R M₁)).mkQ
  let q2 := (I ^ n • (⊤ : Submodule R M₂)).mkQ
  let f : M₁ × M₂ →ₗ[R] (M₁ ⧸ (I ^ n • (⊤ : Submodule R M₁))) ×
      (M₂ ⧸ (I ^ n • (⊤ : Submodule R M₂))) := q1.prodMap q2
  have hsurj : Function.Surjective f := fun p ↦ by
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ p.1
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ p.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hker : LinearMap.ker f =
      (I ^ n • (⊤ : Submodule R M₁)).prod (I ^ n • (⊤ : Submodule R M₂)) := by
    ext x
    simp only [LinearMap.mem_ker, f, LinearMap.prodMap_apply, Prod.mk_eq_zero, q1, q2,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_prod]
  have heq : ((M₁ × M₂) ⧸ ((I ^ n • (⊤ : Submodule R M₁)).prod (I ^ n • (⊤ : Submodule R M₂))))
      ≃ₗ[R] (M₁ ⧸ (I ^ n • (⊤ : Submodule R M₁))) × (M₂ ⧸ (I ^ n • (⊤ : Submodule R M₂))) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  rw [heq.length_eq, Module.length_prod]

/-- Finite-product scaling of Hilbert–Samuel length sequences. -/
theorem hilbertSamuelLen_pi_fin (R : Type*) [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] (r n : ℕ) :
    hilbertSamuelLen R I (Fin r → M) n = (r : ℕ∞) * hilbertSamuelLen R I M n := by
  induction r with
  | zero =>
    rw [hilbertSamuelLen_subsingleton, Nat.cast_zero, zero_mul]
  | succ r ih =>
    let e : (Fin (r + 1) → M) ≃ₗ[R] M × (Fin r → M) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext <;> simp }
    rw [hilbertSamuelLen_congr I e n, hilbertSamuelLen_prod, ih, Nat.cast_succ, add_mul,
      one_mul, add_comm]

/-- A module `M` over `R` has **Hilbert–Samuel multiplicity `e` in dimension `d`** with respect
to an ideal `I ≤ R` if every quotient `M / I^n M` has finite length and
`d! * ℓ_R(M / I^n M) / n^d → e` as `n → ∞`. -/
def HasHilbertSamuelMult (R : Type*) [CommRing R] (I : Ideal R) (d : ℕ)
    (M : Type*) [AddCommGroup M] [Module R M] (e : ℕ) : Prop :=
  (∀ n : ℕ, hilbertSamuelLen R I M n < ⊤) ∧
  Tendsto
    (fun n : ℕ ↦ ((d.factorial : ℝ) * ((hilbertSamuelLen R I M n).toNat : ℝ)) / ((n : ℝ) ^ d))
    atTop (nhds (e : ℝ))

/-- Definitional unfolding of `HasHilbertSamuelMult`. -/
lemma hasHilbertSamuelMult_iff (R : Type*) [CommRing R] (I : Ideal R) (d : ℕ)
    (M : Type*) [AddCommGroup M] [Module R M] (e : ℕ) :
    HasHilbertSamuelMult R I d M e ↔
      (∀ n : ℕ, hilbertSamuelLen R I M n < ⊤) ∧
      Tendsto
        (fun n : ℕ ↦ ((d.factorial : ℝ) * ((hilbertSamuelLen R I M n).toNat : ℝ)) / ((n : ℝ) ^ d))
        atTop (nhds (e : ℝ)) := by
  rfl

/-- Uniqueness of Hilbert–Samuel multiplicity. -/
theorem hasHilbertSamuelMult_unique {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {e₁ e₂ : ℕ}
    (h₁ : HasHilbertSamuelMult R I d M e₁) (h₂ : HasHilbertSamuelMult R I d M e₂) :
    e₁ = e₂ := by
  have heq : (e₁ : ℝ) = (e₂ : ℝ) := tendsto_nhds_unique h₁.2 h₂.2
  exact Nat.cast_injective heq

/-- Linear-equivalence invariance of `HasHilbertSamuelMult`. -/
theorem hasHilbertSamuelMult_congr {R : Type*} [CommRing R] (I : Ideal R) (d : ℕ)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (m : ℕ) :
    HasHilbertSamuelMult R I d M₁ m ↔ HasHilbertSamuelMult R I d M₂ m := by
  have hlen : ∀ n : ℕ, hilbertSamuelLen R I M₁ n = hilbertSamuelLen R I M₂ n :=
    fun n ↦ hilbertSamuelLen_congr I e n
  simp only [hasHilbertSamuelMult_iff, hlen]

/-- Every subsingleton module has Hilbert–Samuel multiplicity `0` in every dimension `d`. -/
theorem hasHilbertSamuelMult_zero_of_subsingleton (R : Type*) [CommRing R] (I : Ideal R) (d : ℕ)
    (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    HasHilbertSamuelMult R I d M 0 := by
  refine ⟨fun n ↦ by simp, ?_⟩
  simp only [hilbertSamuelLen_subsingleton, ENat.toNat_zero, Nat.cast_zero, mul_zero, zero_div]
  exact tendsto_const_nhds

/-- Positive Hilbert–Samuel multiplicity forces `M` to be nontrivial (essential for
patched-module modularity non-vanishing). -/
theorem nontrivial_of_hasHilbertSamuelMult_pos {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {e : ℕ}
    (h : HasHilbertSamuelMult R I d M e) (hpos : 0 < e) :
    Nontrivial M := by
  by_contra hnot
  have hsub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnot
  have h0 : HasHilbertSamuelMult R I d M 0 :=
    @hasHilbertSamuelMult_zero_of_subsingleton R _ I d M _ _ hsub
  have he0 : e = 0 := hasHilbertSamuelMult_unique h h0
  omega

/-- Dimension-`0` Artinian Hilbert–Samuel multiplicity: if `M` has finite length and `I ^ N • ⊤ = ⊥`
for some `N`, then `HasHilbertSamuelMult R I 0 M (Module.length R M).toNat`. -/
theorem hasHilbertSamuelMult_dim_zero_of_nilpotent {R : Type*} [CommRing R] {I : Ideal R}
    {M : Type*} [AddCommGroup M] [Module R M] (hfin : Module.length R M < ⊤)
    (hnil : ∃ N : ℕ, I ^ N • (⊤ : Submodule R M) = ⊥) :
    HasHilbertSamuelMult R I 0 M (Module.length R M).toNat := by
  rcases hnil with ⟨N, hN⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hilbertSamuelLen_apply]
    exact lt_of_le_of_lt
      (Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)) hfin
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hbot : I ^ n • (⊤ : Submodule R M) = ⊥ := by
      rw [eq_bot_iff, ← hN]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hn)
    have hlen : hilbertSamuelLen R I M n = Module.length R M := by
      rw [hilbertSamuelLen_apply, hbot]
      exact (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq
    simp [hlen]

/-- Direct-sum additivity of Hilbert–Samuel multiplicities. -/
theorem hasHilbertSamuelMult_prod {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {e₁ e₂ : ℕ} (h₁ : HasHilbertSamuelMult R I d M₁ e₁) (h₂ : HasHilbertSamuelMult R I d M₂ e₂) :
    HasHilbertSamuelMult R I d (M₁ × M₂) (e₁ + e₂) := by
  refine ⟨fun n ↦ by
    rw [hilbertSamuelLen_prod]
    exact WithTop.add_lt_top.mpr ⟨h₁.1 n, h₂.1 n⟩, ?_⟩
  have heq : (fun n : ℕ ↦
      ((d.factorial : ℝ) * ((hilbertSamuelLen R I (M₁ × M₂) n).toNat : ℝ)) / ((n : ℝ) ^ d)) =
      fun n : ℕ ↦
        ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ n).toNat : ℝ)) / ((n : ℝ) ^ d) +
        ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₂ n).toNat : ℝ)) / ((n : ℝ) ^ d) := by
    funext n
    rw [hilbertSamuelLen_prod, ENat.toNat_add (ne_of_lt (h₁.1 n)) (ne_of_lt (h₂.1 n)),
      Nat.cast_add, mul_add, add_div]
  rw [heq, Nat.cast_add]
  exact h₁.2.add h₂.2

/-- Finite-product scaling of Hilbert–Samuel multiplicities: `e(M^r) = r * e(M)`. -/
theorem hasHilbertSamuelMult_pi_fin {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {e : ℕ} (h : HasHilbertSamuelMult R I d M e)
    (r : ℕ) :
    HasHilbertSamuelMult R I d (Fin r → M) (r * e) := by
  induction r with
  | zero =>
    rw [zero_mul]
    exact hasHilbertSamuelMult_zero_of_subsingleton R I d (Fin 0 → M)
  | succ r ih =>
    let eqv : (Fin (r + 1) → M) ≃ₗ[R] M × (Fin r → M) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext <;> simp }
    rw [hasHilbertSamuelMult_congr I d eqv, Nat.succ_mul, add_comm]
    exact hasHilbertSamuelMult_prod h ih

private lemma length_quotient_exact_of_ses {R : Type*} [CommRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Module.length R (M₂ ⧸ (I • (⊤ : Submodule R M₂))) =
      Module.length R (M₁ ⧸ ((I • (⊤ : Submodule R M₂)).comap f)) +
      Module.length R (M₃ ⧸ (I • (⊤ : Submodule R M₃))) := by
  let K₂ : Submodule R M₂ := I • (⊤ : Submodule R M₂)
  let K₁ : Submodule R M₁ := K₂.comap f
  let K₃ : Submodule R M₃ := I • (⊤ : Submodule R M₃)
  have hf_le : K₁ ≤ K₂.comap f := le_rfl
  have hg_le : K₂ ≤ K₃.comap g := by
    rw [← Submodule.map_le_iff_le_comap, ideal_smul_top_map I g hg]
  let fbar : (M₁ ⧸ K₁) →ₗ[R] (M₂ ⧸ K₂) := Submodule.mapQ K₁ K₂ f hf_le
  let gbar : (M₂ ⧸ K₂) →ₗ[R] (M₃ ⧸ K₃) := Submodule.mapQ K₂ K₃ g hg_le
  have hfbar_inj : Function.Injective fbar := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁ x
    rw [LinearMap.mem_ker] at hx
    change Submodule.Quotient.mk (f a) = (0 : M₂ ⧸ K₂) at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx
  have hgbar_surj : Function.Surjective gbar := by
    intro z
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective K₃ z
    obtain ⟨b, rfl⟩ := hg c
    exact ⟨Submodule.Quotient.mk b, rfl⟩
  have hex_bar : Function.Exact fbar gbar := by
    rw [LinearMap.exact_iff]
    ext y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective K₂ y
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      change Submodule.Quotient.mk (g b) = (0 : M₃ ⧸ K₃) at h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      have hmap : K₂.map g = K₃ := ideal_smul_top_map I g hg
      rw [← hmap] at h0
      rcases h0 with ⟨k, hk, hgk⟩
      have hdiff : g (b - k) = 0 := by rw [map_sub, hgk, sub_self]
      obtain ⟨a, ha⟩ := (LinearMap.exact_iff.mp hex).le (LinearMap.mem_ker.mpr hdiff)
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      change Submodule.Quotient.mk (f a) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq, ha]
      have hsub : b - k - b = -k := by abel
      rw [hsub]
      exact Submodule.neg_mem K₂ hk
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K₁ x
      rw [← hx]
      change Submodule.Quotient.mk (g (f a)) = (0 : M₃ ⧸ K₃)
      have hgf : g (f a) = 0 := hex.apply_apply_eq_zero a
      rw [hgf]
      rfl
  exact Module.length_eq_add_of_exact fbar gbar hfbar_inj hgbar_surj hex_bar

private lemma tendsto_ratio_sub_pow (c d : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n - c : ℕ) : ℝ) / (n : ℝ)) ^ d) atTop (nhds (1 : ℝ)) := by
  have hbase : Tendsto (fun n : ℕ ↦ ((n - c : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (c : ℝ) / (n : ℝ)) atTop (nhds ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (c + 1)] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self hne]
  simpa using hbase.pow d

/-- **Exact-sequence additivity of Hilbert–Samuel multiplicity** (Serre / Matsumura Theorem 14.6):
given a short exact sequence `0 → M₁ →[f] M₂ →[g] M₃ → 0` satisfying the Artin–Rees bound
`∃ c, ∀ n ≥ c, (I^n • ⊤_M₂).comap f ≤ I^(n-c) • ⊤_M₁`, if `M₁` and `M₃` have Hilbert–Samuel
multiplicities `e₁` and `e₃` in dimension `d`, then `M₂` has Hilbert–Samuel multiplicity
`e₁ + e₃` in dimension `d`. -/
theorem hasHilbertSamuelMult_add_of_exact_artinRees {R : Type*} [CommRing R] {I : Ideal R}
    {d : ℕ} {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hg : Function.Surjective g) (hex : Function.Exact f g)
    (har : ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
      (I ^ n • (⊤ : Submodule R M₂)).comap f ≤ I ^ (n - c) • (⊤ : Submodule R M₁))
    {e₁ e₃ : ℕ} (h₁ : HasHilbertSamuelMult R I d M₁ e₁) (h₃ : HasHilbertSamuelMult R I d M₃ e₃) :
    HasHilbertSamuelMult R I d M₂ (e₁ + e₃) := by
  rcases har with ⟨c, hc⟩
  have hle_comap : ∀ n : ℕ, I ^ n • (⊤ : Submodule R M₁) ≤ (I ^ n • (⊤ : Submodule R M₂)).comap f :=
    fun n ↦ by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
  have hlen_upper : ∀ n : ℕ,
      hilbertSamuelLen R I M₂ n ≤ hilbertSamuelLen R I M₁ n + hilbertSamuelLen R I M₃ n := by
    intro n
    rw [hilbertSamuelLen_apply, length_quotient_exact_of_ses (I ^ n) f g hg hex,
      hilbertSamuelLen_apply, hilbertSamuelLen_apply]
    have hmid : Module.length R (M₁ ⧸ (I ^ n • (⊤ : Submodule R M₂)).comap f) ≤
        Module.length R (M₁ ⧸ (I ^ n • (⊤ : Submodule R M₁))) :=
      Module.length_le_of_surjective (Submodule.factor (hle_comap n))
        (Submodule.factor_surjective (hle_comap n))
    exact add_le_add hmid le_rfl
  have hlen_lower : ∀ n : ℕ, c ≤ n →
      hilbertSamuelLen R I M₁ (n - c) + hilbertSamuelLen R I M₃ n ≤
        hilbertSamuelLen R I M₂ n := by
    intro n hn
    rw [hilbertSamuelLen_apply, hilbertSamuelLen_apply, hilbertSamuelLen_apply,
      length_quotient_exact_of_ses (I ^ n) f g hg hex]
    have hmid : Module.length R (M₁ ⧸ (I ^ (n - c) • (⊤ : Submodule R M₁))) ≤
        Module.length R (M₁ ⧸ (I ^ n • (⊤ : Submodule R M₂)).comap f) :=
      Module.length_le_of_surjective (Submodule.factor (hc n hn))
        (Submodule.factor_surjective (hc n hn))
    exact add_le_add hmid le_rfl
  have hfin₂ : ∀ n : ℕ, hilbertSamuelLen R I M₂ n < ⊤ := fun n ↦
    lt_of_le_of_lt (hlen_upper n) (WithTop.add_lt_top.mpr ⟨h₁.1 n, h₃.1 n⟩)
  refine ⟨hfin₂, ?_⟩
  let seq : ℕ → ℝ := fun n ↦
    ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₂ n).toNat : ℝ)) / ((n : ℝ) ^ d)
  let up : ℕ → ℝ := fun n ↦
    ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ n).toNat : ℝ)) / ((n : ℝ) ^ d) +
    ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₃ n).toNat : ℝ)) / ((n : ℝ) ^ d)
  let lo : ℕ → ℝ := fun n ↦
    ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ (n - c)).toNat : ℝ)) / ((n : ℝ) ^ d) +
    ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₃ n).toNat : ℝ)) / ((n : ℝ) ^ d)
  have hup_tend : Tendsto up atTop (nhds ((e₁ + e₃ : ℕ) : ℝ)) := by
    rw [Nat.cast_add]; exact h₁.2.add h₃.2
  have hlo_tend : Tendsto lo atTop (nhds ((e₁ + e₃ : ℕ) : ℝ)) := by
    have hshift : Tendsto (fun n : ℕ ↦ n - c) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun n hn ↦ by omega⟩
    have h1_shift : Tendsto
        (fun n : ℕ ↦ ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ (n - c)).toNat : ℝ)) /
          (((n - c : ℕ) : ℝ) ^ d)) atTop (nhds (e₁ : ℝ)) :=
      h₁.2.comp hshift
    have hmul : Tendsto (fun n : ℕ ↦
        (((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ (n - c)).toNat : ℝ)) /
          (((n - c : ℕ) : ℝ) ^ d)) *
        ((((n - c : ℕ) : ℝ) / (n : ℝ)) ^ d)) atTop (nhds ((e₁ : ℝ) * 1)) :=
      h1_shift.mul (tendsto_ratio_sub_pow c d)
    rw [mul_one] at hmul
    have hlo1 : Tendsto
        (fun n : ℕ ↦ ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ (n - c)).toNat : ℝ)) /
          ((n : ℝ) ^ d)) atTop (nhds (e₁ : ℝ)) := by
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (c + 1)] with n hn
      have hne : ((n - c : ℕ) : ℝ) ^ d ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      rw [div_pow]
      field_simp [hne]
    rw [Nat.cast_add]
    exact hlo1.add h₃.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hup_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (c + 1)] with n hn
    have hnat : (hilbertSamuelLen R I M₁ (n - c)).toNat + (hilbertSamuelLen R I M₃ n).toNat ≤
        (hilbertSamuelLen R I M₂ n).toNat := by
      have h1 := hlen_lower n (by omega)
      have h2 := ENat.toNat_le_toNat h1 (ne_of_lt (hfin₂ n))
      rwa [ENat.toNat_add (ne_of_lt (h₁.1 (n - c))) (ne_of_lt (h₃.1 n))] at h2
    have hreal : ((hilbertSamuelLen R I M₁ (n - c)).toNat : ℝ) +
        ((hilbertSamuelLen R I M₃ n).toNat : ℝ) ≤ ((hilbertSamuelLen R I M₂ n).toNat : ℝ) := by
      exact_mod_cast hnat
    have hfac : (0 : ℝ) ≤ (d.factorial : ℝ) := by positivity
    have hden : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
    change ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ (n - c)).toNat : ℝ)) / ((n : ℝ) ^ d) +
      ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₃ n).toNat : ℝ)) / ((n : ℝ) ^ d) ≤
      ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₂ n).toNat : ℝ)) / ((n : ℝ) ^ d)
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreal hfac) hden
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hnat : (hilbertSamuelLen R I M₂ n).toNat ≤
        (hilbertSamuelLen R I M₁ n).toNat + (hilbertSamuelLen R I M₃ n).toNat := by
      have h1 := hlen_upper n
      have htop : hilbertSamuelLen R I M₁ n + hilbertSamuelLen R I M₃ n ≠ ⊤ :=
        ne_of_lt (WithTop.add_lt_top.mpr ⟨h₁.1 n, h₃.1 n⟩)
      have h2 := ENat.toNat_le_toNat h1 htop
      rwa [ENat.toNat_add (ne_of_lt (h₁.1 n)) (ne_of_lt (h₃.1 n))] at h2
    have hreal : ((hilbertSamuelLen R I M₂ n).toNat : ℝ) ≤
        ((hilbertSamuelLen R I M₁ n).toNat : ℝ) + ((hilbertSamuelLen R I M₃ n).toNat : ℝ) := by
      exact_mod_cast hnat
    have hfac : (0 : ℝ) ≤ (d.factorial : ℝ) := by positivity
    have hden : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
    change ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₂ n).toNat : ℝ)) / ((n : ℝ) ^ d) ≤
      ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₁ n).toNat : ℝ)) / ((n : ℝ) ^ d) +
      ((d.factorial : ℝ) * ((hilbertSamuelLen R I M₃ n).toNat : ℝ)) / ((n : ℝ) ^ d)
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreal hfac) hden

/-- **Finite-filtration additivity of Hilbert–Samuel multiplicity**: for an ascending filtration
`⊥ = F 0 ≤ F 1 ≤ ⋯ ≤ F k = ⊤` on `M` with Artin–Rees on each step `F i ↪ F (i + 1)`, if the
`i`-th graded quotient `F (i + 1) ⧸ (F i).comap (F (i + 1)).subtype` has multiplicity `e i`, then
`M` has multiplicity `∑ i : Fin k, e i`. -/
theorem hasHilbertSamuelMult_filtration_sum {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (k : ℕ) (F : Fin (k + 1) → Submodule R M) (hF0 : F 0 = ⊥) (hFtop : F (Fin.last k) = ⊤)
    (hmono : Monotone F)
    (har : ∀ i : Fin k, ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
      (I ^ n • (⊤ : Submodule R (F i.succ))).comap
        (Submodule.inclusion (hmono (Fin.castSucc_le_succ i))) ≤
        I ^ (n - c) • (⊤ : Submodule R (F i.castSucc)))
    (e : Fin k → ℕ)
    (hgr : ∀ i : Fin k, HasHilbertSamuelMult R I d
      (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) (e i)) :
    HasHilbertSamuelMult R I d M (∑ i : Fin k, e i) := by
  revert M F hF0 hFtop hmono har e hgr
  induction k with
  | zero =>
    intro M _ _ F hF0 hFtop _ _ e _
    have hbot_top : (⊥ : Submodule R M) = ⊤ := hF0.symm.trans hFtop
    have hsub : Subsingleton M := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : Submodule R M) := hbot_top.symm ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule R M) := hbot_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact @hasHilbertSamuelMult_zero_of_subsingleton R _ I d M _ _ hsub
  | succ k ih =>
    intro M _ _ F hF0 hFtop hmono har e hgr
    let Mprev := F (Fin.last k).castSucc
    let F' : Fin (k + 1) → Submodule R Mprev :=
      fun j ↦ (F j.castSucc).comap Mprev.subtype
    have hF'0 : F' 0 = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_bot]
      have hx0 : x.1 ∈ F 0 := hx
      rw [hF0, Submodule.mem_bot] at hx0
      exact Subtype.ext hx0
    have hF'top : F' (Fin.last k) = ⊤ := by
      rw [eq_top_iff]; intro x _
      exact x.2
    have hF'mono : Monotone F' := fun i j hij ↦
      Submodule.comap_mono (hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
    let hstep_eqv : ∀ j : Fin (k + 1), F' j ≃ₗ[R] F j.castSucc := fun j ↦
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)) y.2⟩,
          y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have har' : ∀ i : Fin k, ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
        (I ^ n • (⊤ : Submodule R (F' i.succ))).comap
          (Submodule.inclusion (hF'mono (Fin.castSucc_le_succ i))) ≤
          I ^ (n - c) • (⊤ : Submodule R (F' i.castSucc)) := by
      intro i
      rcases har i.castSucc with ⟨c, hc⟩
      refine ⟨c, fun n hn x hx ↦ ?_⟩
      have hmap_succ : (I ^ n • (⊤ : Submodule R (F' i.succ))).map (hstep_eqv i.succ).toLinearMap =
          I ^ n • (⊤ : Submodule R (F i.castSucc.succ)) :=
        ideal_smul_top_map (I ^ n) (hstep_eqv i.succ).toLinearMap (hstep_eqv i.succ).surjective
      have hmap_cast : (I ^ (n - c) • (⊤ : Submodule R (F' i.castSucc))).map
            (hstep_eqv i.castSucc).toLinearMap =
          I ^ (n - c) • (⊤ : Submodule R (F i.castSucc.castSucc)) :=
        ideal_smul_top_map (I ^ (n - c)) (hstep_eqv i.castSucc).toLinearMap
          (hstep_eqv i.castSucc).surjective
      have hx' : Submodule.inclusion (hmono (Fin.castSucc_le_succ i.castSucc))
            (hstep_eqv i.castSucc x) ∈ I ^ n • (⊤ : Submodule R (F i.castSucc.succ)) := by
        rw [← hmap_succ]
        exact ⟨Submodule.inclusion (hF'mono (Fin.castSucc_le_succ i)) x, hx, Subtype.ext rfl⟩
      have hres := hc n hn hx'
      rw [← hmap_cast] at hres
      rcases hres with ⟨y, hy, hyx⟩
      have hy_eq : y = x := (hstep_eqv i.castSucc).injective hyx
      rwa [← hy_eq]
    have hgr' : ∀ i : Fin k, HasHilbertSamuelMult R I d
        (F' i.succ ⧸ (F' i.castSucc).comap (F' i.succ).subtype) (e i.castSucc) := by
      intro i
      have hmap_sub : ((F' i.castSucc).comap (F' i.succ).subtype).map
            (hstep_eqv i.succ).toLinearMap =
          (F i.castSucc.castSucc).comap (F i.castSucc.succ).subtype := by
        ext z
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz
          exact ⟨(hstep_eqv i.succ).symm z, hz, (hstep_eqv i.succ).apply_symm_apply z⟩
      have heqv_q := quotEquivOfMapEq (hstep_eqv i.succ) hmap_sub
      exact (hasHilbertSamuelMult_congr I d heqv_q (e i.castSucc)).mpr (hgr i.castSucc)
    have hprev : HasHilbertSamuelMult R I d Mprev (∑ i : Fin k, e i.castSucc) :=
      ih F' hF'0 hF'top hF'mono har' (fun i ↦ e i.castSucc) hgr'
    let iLast : Fin (k + 1) := Fin.last k
    have hLast_succ : F iLast.succ = ⊤ := hFtop
    let fLast : Mprev →ₗ[R] F iLast.succ :=
      Submodule.inclusion (hmono (Fin.castSucc_le_succ iLast))
    let gLast : F iLast.succ →ₗ[R]
        (F iLast.succ ⧸ (F iLast.castSucc).comap (F iLast.succ).subtype) :=
      ((F iLast.castSucc).comap (F iLast.succ).subtype).mkQ
    have hgLast_surj : Function.Surjective gLast := Submodule.mkQ_surjective _
    have hexLast : Function.Exact fLast gLast := by
      rw [LinearMap.exact_iff]
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, gLast, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩; exact y.2
    have htop_mult : HasHilbertSamuelMult R I d (F iLast.succ)
        ((∑ i : Fin k, e i.castSucc) + e iLast) :=
      hasHilbertSamuelMult_add_of_exact_artinRees fLast gLast hgLast_surj hexLast
        (har iLast) hprev (hgr iLast)
    have heqv_M : (F iLast.succ) ≃ₗ[R] M :=
      (LinearEquiv.ofEq _ _ hLast_succ).trans Submodule.topEquiv
    rw [Fin.sum_univ_castSucc]
    exact (hasHilbertSamuelMult_congr I d heqv_M _).mp htop_mult

end HilbertSamuel

/-! ## Section 2: Effective Cycles, Breuil–Mézard Systems, and Patched-Module Multiplicities -/

section BreuilMezardCycles

/-- The Hilbert–Samuel multiplicity `∑_i c_i * e_i` of an effective cycle `cyc : ι →₀ ℕ` with
respect to component multiplicities `eComp : ι → ℕ`. -/
def cycleMult {ι : Type*} (eComp : ι → ℕ) (cyc : ι →₀ ℕ) : ℕ :=
  cyc.sum fun i c ↦ c * eComp i

/-- Explicit evaluation of `cycleMult`. -/
lemma cycleMult_apply {ι : Type*} (eComp : ι → ℕ) (cyc : ι →₀ ℕ) :
    cycleMult eComp cyc = cyc.sum fun i c ↦ c * eComp i := by
  rfl

/-- `cycleMult` vanishes on the zero cycle. -/
@[simp]
lemma cycleMult_zero {ι : Type*} (eComp : ι → ℕ) : cycleMult eComp 0 = 0 := by
  rw [cycleMult_apply, Finsupp.sum_zero_index]

/-- `cycleMult` on a singleton cycle `c • [i]`. -/
@[simp]
lemma cycleMult_single {ι : Type*} (eComp : ι → ℕ) (i : ι) (c : ℕ) :
    cycleMult eComp (Finsupp.single i c) = c * eComp i := by
  rw [cycleMult_apply, Finsupp.sum_single_index (zero_mul _)]

/-- Additivity of `cycleMult` on effective cycles. -/
@[simp]
lemma cycleMult_add {ι : Type*} (eComp : ι → ℕ) (cyc₁ cyc₂ : ι →₀ ℕ) :
    cycleMult eComp (cyc₁ + cyc₂) = cycleMult eComp cyc₁ + cycleMult eComp cyc₂ := by
  rw [cycleMult_apply, cycleMult_apply, cycleMult_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Natural-number scalar linearity of `cycleMult`. -/
@[simp]
lemma cycleMult_smul {ι : Type*} (eComp : ι → ℕ) (m : ℕ) (cyc : ι →₀ ℕ) :
    cycleMult eComp (m • cyc) = m * cycleMult eComp cyc := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, cycleMult_add, ih, Nat.succ_mul]

/-- Characterization of vanishing of `cycleMult`. -/
lemma cycleMult_eq_zero_iff {ι : Type*} (eComp : ι → ℕ) (cyc : ι →₀ ℕ) :
    cycleMult eComp cyc = 0 ↔ ∀ i ∈ cyc.support, eComp i = 0 := by
  rw [cycleMult_apply, Finsupp.sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have hci : cyc i ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact (mul_eq_zero.mp (h i hi)).resolve_left hci
  · intro h i hi
    rw [h i hi, mul_zero]

/-- Positivity of `cycleMult` produces a component in the support with positive multiplicity. -/
lemma exists_mem_support_pos_of_cycleMult_pos {ι : Type*} {eComp : ι → ℕ} {cyc : ι →₀ ℕ}
    (hpos : 0 < cycleMult eComp cyc) :
    ∃ i ∈ cyc.support, 0 < eComp i := by
  by_contra hall
  push Not at hall
  have hzero : cycleMult eComp cyc = 0 :=
    (cycleMult_eq_zero_iff eComp cyc).mpr fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
  omega

/-- **Numerical Breuil–Mézard system**: deformation-ring multiplicities `eDef τ` (indexed by
inertial-type/weight parameters `τ : Τ`) expand as non-negative integer linear combinations
`eDef τ = ∑_{σ ∈ W} jhMult τ σ * μ σ` of intrinsic Serre-weight multiplicities `μ : W → ℕ`. -/
def IsNumericalBreuilMezard {Τ W : Type*} (eDef : Τ → ℕ) (jhMult : Τ → (W →₀ ℕ))
    (μ : W → ℕ) : Prop :=
  ∀ τ : Τ, eDef τ = cycleMult μ (jhMult τ)

/-- Definitional unfolding of `IsNumericalBreuilMezard`. -/
lemma isNumericalBreuilMezard_iff {Τ W : Type*} (eDef : Τ → ℕ) (jhMult : Τ → (W →₀ ℕ))
    (μ : W → ℕ) :
    IsNumericalBreuilMezard eDef jhMult μ ↔ ∀ τ : Τ, eDef τ = cycleMult μ (jhMult τ) := by
  rfl

/-- **Geometric (Emerton–Gee) cycle-level Breuil–Mézard system**: special-fiber cycles
`defCycle τ : Comp →₀ ℕ` expand as non-negative integer linear combinations
`defCycle τ = ∑_{σ ∈ W} jhMult τ σ • weightCycle σ` of intrinsic Serre-weight cycles
`weightCycle : W → (Comp →₀ ℕ)`. -/
def IsGeometricBreuilMezard {Τ W Comp : Type*} (defCycle : Τ → (Comp →₀ ℕ))
    (jhMult : Τ → (W →₀ ℕ)) (weightCycle : W → (Comp →₀ ℕ)) : Prop :=
  ∀ τ : Τ, defCycle τ = (jhMult τ).sum fun σ c ↦ c • weightCycle σ

/-- Definitional unfolding of `IsGeometricBreuilMezard`. -/
lemma isGeometricBreuilMezard_iff {Τ W Comp : Type*} (defCycle : Τ → (Comp →₀ ℕ))
    (jhMult : Τ → (W →₀ ℕ)) (weightCycle : W → (Comp →₀ ℕ)) :
    IsGeometricBreuilMezard defCycle jhMult weightCycle ↔
      ∀ τ : Τ, defCycle τ = (jhMult τ).sum fun σ c ↦ c • weightCycle σ := by
  rfl

private lemma cycleMult_finsupp_sum {ι α : Type*} (eComp : ι → ℕ) (f : α →₀ ℕ)
    (g : α → ℕ → (ι →₀ ℕ)) :
    cycleMult eComp (f.sum g) = f.sum fun a c ↦ cycleMult eComp (g a c) := by
  classical
  rw [Finsupp.sum, Finsupp.sum]
  induction f.support using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cycleMult_add, ih]

/-- **Geometric Breuil–Mézard implies Numerical Breuil–Mézard**: evaluating component
multiplicities `eComp` on a geometric cycle expansion yields a numerical Breuil–Mézard system
with intrinsic non-negative Serre-weight multiplicities `μ σ = cycleMult eComp (weightCycle σ)`. -/
theorem numerical_breuilMezard_of_geometric {Τ W Comp : Type*}
    {defCycle : Τ → (Comp →₀ ℕ)} {jhMult : Τ → (W →₀ ℕ)} {weightCycle : W → (Comp →₀ ℕ)}
    (hgeo : IsGeometricBreuilMezard defCycle jhMult weightCycle) (eComp : Comp → ℕ) :
    IsNumericalBreuilMezard (fun τ ↦ cycleMult eComp (defCycle τ)) jhMult
      (fun σ ↦ cycleMult eComp (weightCycle σ)) := by
  intro τ
  dsimp only
  rw [hgeo τ, cycleMult_finsupp_sum, cycleMult_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only
  rw [cycleMult_smul]

/-- **Additivity over inertial types and Jordan–Hölder constituents**: if `jhMult τ₃ = jhMult τ₁ +
jhMult τ₂`, then both the geometric special-fiber cycles and the numerical Hilbert–Samuel
multiplicities are strictly additive. -/
theorem breuilMezard_add_of_jh_add {Τ W Comp : Type*}
    {defCycle : Τ → (Comp →₀ ℕ)} {jhMult : Τ → (W →₀ ℕ)} {weightCycle : W → (Comp →₀ ℕ)}
    (hgeo : IsGeometricBreuilMezard defCycle jhMult weightCycle) (eComp : Comp → ℕ)
    {τ₁ τ₂ τ₃ : Τ} (hjh : jhMult τ₃ = jhMult τ₁ + jhMult τ₂) :
    defCycle τ₃ = defCycle τ₁ + defCycle τ₂ ∧
      cycleMult eComp (defCycle τ₃) =
        cycleMult eComp (defCycle τ₁) + cycleMult eComp (defCycle τ₂) := by
  have hcyc : defCycle τ₃ = defCycle τ₁ + defCycle τ₂ := by
    rw [hgeo τ₃, hgeo τ₁, hgeo τ₂, hjh]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)
  exact ⟨hcyc, by rw [hcyc, cycleMult_add]⟩

/-- **Gee–Kisin modularity non-vanishing and weight-elimination dichotomy**:
1. If `eDef τ > 0`, some Serre weight `σ` in the Jordan–Hölder support of `jhMult τ` has
   positive intrinsic multiplicity `μ σ > 0`.
2. If every Serre weight `σ` in `(jhMult τ).support` has `μ σ = 0`, then `eDef τ = 0`. -/
theorem breuilMezard_support_nonvanishing_and_elimination {Τ W : Type*}
    {eDef : Τ → ℕ} {jhMult : Τ → (W →₀ ℕ)} {μ : W → ℕ}
    (hbm : IsNumericalBreuilMezard eDef jhMult μ) (τ : Τ) :
    (0 < eDef τ → ∃ σ ∈ (jhMult τ).support, 0 < μ σ) ∧
      ((∀ σ ∈ (jhMult τ).support, μ σ = 0) → eDef τ = 0) := by
  refine ⟨fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · rw [hbm τ] at hpos
    exact exists_mem_support_pos_of_cycleMult_pos hpos
  · rw [hbm τ]
    exact (cycleMult_eq_zero_iff μ (jhMult τ)).mpr hzero

/-- **Uniqueness of intrinsic Breuil–Mézard multiplicities** when every Serre weight `σ` occurs
as a singleton irreducible type `jhMult (τOf σ) = Finsupp.single σ 1` (e.g., Fontaine–Laffaille
alcove weights). -/
theorem breuilMezard_unique_of_singleton_types {Τ W : Type*}
    {eDef : Τ → ℕ} {jhMult : Τ → (W →₀ ℕ)} {μ₁ μ₂ : W → ℕ}
    (h₁ : IsNumericalBreuilMezard eDef jhMult μ₁) (h₂ : IsNumericalBreuilMezard eDef jhMult μ₂)
    (τOf : W → Τ) (hsingle : ∀ σ : W, jhMult (τOf σ) = Finsupp.single σ 1) :
    μ₁ = μ₂ := by
  funext σ
  have h1 := h₁ (τOf σ)
  have h2 := h₂ (τOf σ)
  rw [hsingle σ, cycleMult_single, one_mul] at h1 h2
  exact h1.symm.trans h2

/-- **Kisin / Emerton–Gee / Gee–Kisin Patching-to-Breuil–Mézard Theorem**:
Suppose `M_σ` (`σ : W`) are patched Serre-weight modules over `(R_∞, I)` of dimension `d` with
Hilbert–Samuel multiplicities `ePatch σ`, and for each inertial-type parameter `τ : Τ` the
patched type module `M_τ` has Hilbert–Samuel multiplicity `m₀ * eDef τ` (`m₀ > 0`) together with
a finite `R_∞`-submodule filtration (satisfying Artin–Rees on each step) whose graded pieces are
`R_∞`-linearly isomorphic to `M_{seq_τ i}` with counts matching `jhMult τ : W →₀ ℕ`. Then:
1. `HasHilbertSamuelMult R_∞ I d (M_τ) (cycleMult ePatch (jhMult τ))`;
2. `m₀ * eDef τ = cycleMult ePatch (jhMult τ)` for every `τ`;
3. If `m₀ ∣ ePatch σ` for every `σ`, then
   `IsNumericalBreuilMezard eDef jhMult (fun σ ↦ ePatch σ / m₀)`;
4. Whenever `0 < eDef τ`, there exists a Serre weight `σ ∈ (jhMult τ).support` whose patched
   module `M_σ` is **nontrivial** (`Nontrivial (M_σ)`). -/
theorem breuilMezard_of_exact_patching_functor {R_inf : Type*} [CommRing R_inf] (I : Ideal R_inf)
    (d m₀ : ℕ) (hm₀ : 0 < m₀) {Τ W : Type*}
    (M_sig : W → Type*) [∀ σ, AddCommGroup (M_sig σ)] [∀ σ, Module R_inf (M_sig σ)]
    (ePatch : W → ℕ)
    (hM_sig : ∀ σ : W, HasHilbertSamuelMult R_inf I d (M_sig σ) (ePatch σ))
    (M_tau : Τ → Type*) [∀ τ, AddCommGroup (M_tau τ)] [∀ τ, Module R_inf (M_tau τ)]
    (eDef : Τ → ℕ) (jhMult : Τ → (W →₀ ℕ))
    (hM_tau : ∀ τ : Τ, HasHilbertSamuelMult R_inf I d (M_tau τ) (m₀ * eDef τ))
    (hfilt : ∀ τ : Τ, ∃ (k : ℕ) (F : Fin (k + 1) → Submodule R_inf (M_tau τ))
      (_ : F 0 = ⊥) (_ : F (Fin.last k) = ⊤) (hmono : Monotone F)
      (seq : Fin k → W),
      (∀ i : Fin k, ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
        (I ^ n • (⊤ : Submodule R_inf (F i.succ))).comap
          (Submodule.inclusion (hmono (Fin.castSucc_le_succ i))) ≤
          I ^ (n - c) • (⊤ : Submodule R_inf (F i.castSucc))) ∧
      (∀ i : Fin k, Nonempty
        ((F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) ≃ₗ[R_inf] M_sig (seq i))) ∧
      jhMult τ = ∑ i : Fin k, Finsupp.single (seq i) 1) :
    (∀ τ : Τ, HasHilbertSamuelMult R_inf I d (M_tau τ) (cycleMult ePatch (jhMult τ))) ∧
    (∀ τ : Τ, m₀ * eDef τ = cycleMult ePatch (jhMult τ)) ∧
    ((∀ σ : W, m₀ ∣ ePatch σ) → IsNumericalBreuilMezard eDef jhMult (fun σ ↦ ePatch σ / m₀)) ∧
    (∀ τ : Τ, 0 < eDef τ → ∃ σ ∈ (jhMult τ).support, Nontrivial (M_sig σ)) := by
  have hmult_tau : ∀ τ : Τ,
      HasHilbertSamuelMult R_inf I d (M_tau τ) (cycleMult ePatch (jhMult τ)) := by
    intro τ
    rcases hfilt τ with ⟨k, F, hF0, hFtop, hmono, seq, har, heqvs, hjh_eq⟩
    have hgr : ∀ i : Fin k, HasHilbertSamuelMult R_inf I d
        (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) (ePatch (seq i)) := by
      intro i
      obtain ⟨eqv⟩ := heqvs i
      exact (hasHilbertSamuelMult_congr I d eqv (ePatch (seq i))).mpr (hM_sig (seq i))
    have hsum_mult : HasHilbertSamuelMult R_inf I d (M_tau τ) (∑ i : Fin k, ePatch (seq i)) :=
      hasHilbertSamuelMult_filtration_sum k F hF0 hFtop hmono har (fun i ↦ ePatch (seq i)) hgr
    have hcyc_eq : cycleMult ePatch (jhMult τ) = ∑ i : Fin k, ePatch (seq i) := by
      rw [hjh_eq]
      clear hF0 hFtop hmono har heqvs hgr hsum_mult hjh_eq
      induction (Finset.univ : Finset (Fin k)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, cycleMult_add, cycleMult_single,
          one_mul, ih]
    rwa [hcyc_eq]
  have hscale : ∀ τ : Τ, m₀ * eDef τ = cycleMult ePatch (jhMult τ) :=
    fun τ ↦ hasHilbertSamuelMult_unique (hM_tau τ) (hmult_tau τ)
  refine ⟨hmult_tau, hscale, ?_, ?_⟩
  · intro hdvd τ
    have hmul : m₀ * eDef τ = m₀ * cycleMult (fun σ ↦ ePatch σ / m₀) (jhMult τ) := by
      rw [hscale τ, cycleMult_apply, cycleMult_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rcases hdvd σ with ⟨q, hq⟩
      have hdiv : ePatch σ / m₀ = q := by
        rw [hq, Nat.mul_div_cancel_left q hm₀]
      rw [hdiv, hq]
      ring
    exact Nat.eq_of_mul_eq_mul_left hm₀ hmul
  · intro τ hpos
    have hpos_cyc : 0 < cycleMult ePatch (jhMult τ) := by
      rw [← hscale τ]; exact Nat.mul_pos hm₀ hpos
    obtain ⟨σ, hσ_mem, hσ_pos⟩ := exists_mem_support_pos_of_cycleMult_pos hpos_cyc
    exact ⟨σ, hσ_mem, nontrivial_of_hasHilbertSamuelMult_pos (hM_sig σ) hσ_pos⟩

end BreuilMezardCycles

/-! ## Section 3: Concrete Non-Vacuity Witness (`ZMod 5`, `d = 0` & Two-Weight System) -/

private lemma breuilMezard_witness_zmod (p : ℕ) [Fact p.Prime] :
    let eComp : Fin 2 → ℕ := ![1, 2]
    let wCyc : Fin 2 → (Fin 2 →₀ ℕ) :=
      fun i ↦ Finsupp.single i 1
    let jh : Fin 3 → (Fin 2 →₀ ℕ) :=
      ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 1 + Finsupp.single 1 1]
    let dCyc : Fin 3 → (Fin 2 →₀ ℕ) :=
      fun τ ↦ (jh τ).sum fun σ c ↦ c • wCyc σ
    IsGeometricBreuilMezard dCyc jh wCyc ∧
    IsNumericalBreuilMezard (fun τ ↦ cycleMult eComp (dCyc τ)) jh eComp ∧
    cycleMult eComp (dCyc 2) = 3 ∧
    (∃ σ ∈ (jh 2).support, 0 < eComp σ) ∧
    HasHilbertSamuelMult (ZMod p) ⊥ 0 (Fin 3 → ZMod p) 3 ∧
    HasHilbertSamuelMult (ZMod p) ⊥ 0 ((Fin 3 → ZMod p) × (Fin 2 → ZMod p)) 5 := by
  intro eComp wCyc jh dCyc
  have hgeo : IsGeometricBreuilMezard dCyc jh wCyc := fun _ ↦ rfl
  have hnum0 := numerical_breuilMezard_of_geometric hgeo eComp
  have hμ : (fun σ : Fin 2 ↦ cycleMult eComp (wCyc σ)) = eComp := by
    funext σ
    simp [wCyc]
  have hnum : IsNumericalBreuilMezard (fun τ ↦ cycleMult eComp (dCyc τ)) jh eComp := by
    rwa [hμ] at hnum0
  have hval2 : cycleMult eComp (dCyc 2) = 3 := by
    have h2 : cycleMult eComp (dCyc 2) = cycleMult eComp (jh 2) := hnum 2
    rw [h2]
    simp [jh, eComp]
  have hnonvan : ∃ σ ∈ (jh 2).support, 0 < eComp σ :=
    (breuilMezard_support_nonvanishing_and_elimination hnum 2).1 (by omega)
  have hlen_fin : ∀ r : ℕ, HasHilbertSamuelMult (ZMod p) ⊥ 0 (Fin r → ZMod p) r := by
    intro r
    have hlen : Module.length (ZMod p) (Fin r → ZMod p) = r := by
      rw [Module.length_eq_finrank, Module.finrank_fin_fun]
    have h0 := hasHilbertSamuelMult_dim_zero_of_nilpotent (R := ZMod p) (I := ⊥)
      (M := Fin r → ZMod p) (by rw [hlen]; exact ENat.natCast_lt_top r)
      ⟨1, by simp⟩
    simpa [hlen] using h0
  have h3 := hlen_fin 3
  have h2 := hlen_fin 2
  exact ⟨hgeo, hnum, hval2, hnonvan, h3, hasHilbertSamuelMult_prod h3 h2⟩

private example :
    let eComp : Fin 2 → ℕ := ![1, 2]
    let wCyc : Fin 2 → (Fin 2 →₀ ℕ) :=
      fun i ↦ Finsupp.single i 1
    let jh : Fin 3 → (Fin 2 →₀ ℕ) :=
      ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 1 + Finsupp.single 1 1]
    let dCyc : Fin 3 → (Fin 2 →₀ ℕ) :=
      fun τ ↦ (jh τ).sum fun σ c ↦ c • wCyc σ
    IsGeometricBreuilMezard dCyc jh wCyc ∧
    IsNumericalBreuilMezard (fun τ ↦ cycleMult eComp (dCyc τ)) jh eComp ∧
    cycleMult eComp (dCyc 2) = 3 ∧
    (∃ σ ∈ (jh 2).support, 0 < eComp σ) ∧
    HasHilbertSamuelMult (ZMod 5) ⊥ 0 (Fin 3 → ZMod 5) 3 ∧
    HasHilbertSamuelMult (ZMod 5) ⊥ 0 ((Fin 3 → ZMod 5) × (Fin 2 → ZMod 5)) 5 :=
  @breuilMezard_witness_zmod 5 ⟨by decide⟩

end PaperLib.BreuilMezardMult
