/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight

/-!
# Kaplansky–Baer Regular Submodules, Regular Elements, and Cyclic DVR Submodules

This module develops Kaplansky–Vilenkin `p`-regular submodules, Baer `p`-regular elements, and the
unit-power normal form of elements in cyclic submodules over discrete valuation rings, building on
`PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight`:

1. **`p`-regular submodules**: `Submodule.IsPRegular p W`, its reverse-inclusion characterization
   `Submodule.isPRegular_iff_le`, invariance under `R`-linear equivalences, `p`-regularity of
   complemented direct summands (`Submodule.isPRegular_of_isCompl`), and nontrivial witnesses on
   `ZMod 4 × ZMod 4` and `ZMod 8 × ZMod 2`.
2. **`p`-regular elements**: `Module.IsPRegularElem p x`, invariance under negation, units, and
   `R`-linear equivalences, intermediate height pinning, `p`-exponent and single-step
   characterizations on `p`-power torsion modules, and witnesses on `ZMod 4` and `ZMod 8 × ZMod 2`.
3. **Cyclic DVR submodules**: unit-power normal form `y = γ • (p ^ t) • x` (`t < Module.pExponent p
   x` under `p`-power torsion) for nonzero `y ∈ Submodule.span R {x}`.

## Main declarations

* `Submodule.IsPRegular`, `Submodule.isPRegular_iff_le`, `LinearEquiv.isPRegular_map_iff`,
  `Submodule.isPRegular_of_isCompl`: `p`-regular submodules and direct summands.
* `Module.IsPRegularElem`, `Module.pHeight_pPow_smul_eq_of_add_eq`,
  `Module.isPRegularElem_iff_lt_pExponent`, `Module.isPRegularElem_iff_pHeight_pPow_pred_eq`:
  `p`-regular elements, height pinning, and `p`-exponent characterizations.
* `Submodule.eq_zero_or_exists_isUnit_pPow_smul_of_mem_span_singleton`,
  `Submodule.eq_zero_or_exists_lt_pExponent_isUnit_pPow_smul_of_mem_span_singleton`: unit-power
  factorization of elements in cyclic submodules over discrete valuation rings.
-/

@[expose] public section

/-! ### Kaplansky–Vilenkin `p`-regular submodules -/

section RegularSubmodulesMonoid

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {M N : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A submodule `W ≤ M` is `p`-regular (in the sense of Kaplansky and Vilenkin) if
`(p ^ n) • W ⊓ (p ^ (n + r)) • ⊤ = (p ^ n) • (W ⊓ (p ^ r) • ⊤)` for all `n, r : ℕ`. -/
def Submodule.IsPRegular (p : R) (W : Submodule R M) : Prop :=
  ∀ n r : ℕ,
    (p ^ n) • W ⊓ (p ^ (n + r)) • (⊤ : Submodule R M) =
      (p ^ n) • (W ⊓ (p ^ r) • (⊤ : Submodule R M))

/-- Definitional unfolding of `Submodule.IsPRegular`. -/
lemma Submodule.isPRegular_def (p : R) (W : Submodule R M) :
    W.IsPRegular p =
      ∀ n r : ℕ,
        (p ^ n) • W ⊓ (p ^ (n + r)) • (⊤ : Submodule R M) =
          (p ^ n) • (W ⊓ (p ^ r) • (⊤ : Submodule R M)) := rfl

@[simp, grind =]
lemma Submodule.isPRegular_iff {p : R} {W : Submodule R M} :
    W.IsPRegular p ↔
      ∀ n r : ℕ,
        (p ^ n) • W ⊓ (p ^ (n + r)) • (⊤ : Submodule R M) =
          (p ^ n) • (W ⊓ (p ^ r) • (⊤ : Submodule R M)) := Iff.rfl

/-- For every submodule `W ≤ M` and all `n, r : ℕ`,
`(p ^ n) • (W ⊓ (p ^ r) • ⊤) ≤ (p ^ n) • W ⊓ (p ^ (n + r)) • ⊤`. -/
theorem Submodule.pPow_smul_inf_pPow_smul_top_le (p : R) (W : Submodule R M) (n r : ℕ) :
    (p ^ n) • (W ⊓ (p ^ r) • (⊤ : Submodule R M)) ≤
      (p ^ n) • W ⊓ (p ^ (n + r)) • (⊤ : Submodule R M) := by
  intro x hx
  rcases Submodule.mem_pPow_smul_iff.mp hx with ⟨w, hw, rfl⟩
  rw [Submodule.mem_inf, Submodule.mem_pPow_smul_top_iff] at hw
  rcases hw with ⟨hwW, ⟨y, rfl⟩⟩
  rw [Submodule.mem_inf, Submodule.mem_pPow_smul_iff, Submodule.mem_pPow_smul_top_iff]
  exact ⟨⟨(p ^ r) • y, hwW, rfl⟩, ⟨y, by rw [pow_add, mul_smul]⟩⟩

/-- A submodule `W ≤ M` is `p`-regular if and only if
`(p ^ n) • W ⊓ (p ^ (n + r)) • ⊤ ≤ (p ^ n) • (W ⊓ (p ^ r) • ⊤)` for all `n, r : ℕ`. -/
theorem Submodule.isPRegular_iff_le {p : R} {W : Submodule R M} :
    W.IsPRegular p ↔
      ∀ n r : ℕ,
        (p ^ n) • W ⊓ (p ^ (n + r)) • (⊤ : Submodule R M) ≤
          (p ^ n) • (W ⊓ (p ^ r) • (⊤ : Submodule R M)) :=
  ⟨fun h n r ↦ (h n r).le,
    fun h n r ↦ le_antisymm (h n r) (Submodule.pPow_smul_inf_pPow_smul_top_le p W n r)⟩

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects `p`-regularity of submodules:
`(W.map e).IsPRegular p ↔ W.IsPRegular p`. -/
theorem LinearEquiv.isPRegular_map_iff (e : M ≃ₗ[R] N) (p : R) (W : Submodule R M) :
    (W.map (e : M →ₗ[R] N)).IsPRegular p ↔ W.IsPRegular p := by
  simp only [Submodule.isPRegular_iff]
  refine forall₂_congr fun n r ↦ ?_
  rw [← e.map_pPow_smul_top p (n + r), ← e.map_pPow_smul_top p r,
    ← Submodule.map_pointwise_smul, ← Submodule.map_inf (e : M →ₗ[R] N) e.injective,
    ← Submodule.map_inf (e : M →ₗ[R] N) e.injective, ← Submodule.map_pointwise_smul]
  exact ⟨fun h ↦ Submodule.map_injective_of_injective e.injective h,
    fun h ↦ congr_arg (Submodule.map (e : M →ₗ[R] N)) h⟩

/-- Transport of `Submodule.IsPRegular` along an `R`-linear equivalence `e : M ≃ₗ[R] N`. -/
theorem Submodule.IsPRegular.map_linearEquiv {p : R} {W : Submodule R M} (e : M ≃ₗ[R] N)
    (hW : W.IsPRegular p) : (W.map (e : M →ₗ[R] N)).IsPRegular p :=
  (e.isPRegular_map_iff p W).mpr hW

end RegularSubmodulesMonoid

section RegularDirectSummands

open scoped Pointwise

variable {R : Type*} [CommSemiring R]

/-- The top submodule `⊤ ≤ M` is `p`-regular. -/
theorem Submodule.isPRegular_top (p : R) (M : Type*) [AddCommMonoid M] [Module R M] :
    (⊤ : Submodule R M).IsPRegular p := by
  rw [Submodule.isPRegular_iff_le]
  intro n r x hx
  rcases Submodule.mem_pPow_smul_top_iff.mp hx.2 with ⟨y, rfl⟩
  rw [Submodule.mem_pPow_smul_iff]
  refine ⟨(p ^ r) • y, ⟨Submodule.mem_top, Submodule.mem_pPow_smul_top_iff.mpr ⟨y, rfl⟩⟩, ?_⟩
  rw [pow_add, mul_smul]

/-- The bottom submodule `⊥ ≤ M` is `p`-regular. -/
theorem Submodule.isPRegular_bot (p : R) (M : Type*) [AddCommMonoid M] [Module R M] :
    (⊥ : Submodule R M).IsPRegular p := fun _ _ ↦ by simp

/-- The first-factor direct summand `LinearMap.range (LinearMap.inl R M N) ≤ M × N` is
`p`-regular. -/
theorem Submodule.isPRegular_range_inl (p : R) (M N : Type*)
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    (LinearMap.range (LinearMap.inl R M N)).IsPRegular p := by
  rw [Submodule.isPRegular_iff_le]
  rintro n r ⟨x, y⟩ hx
  rcases Submodule.mem_pPow_smul_iff.mp hx.1 with ⟨w, ⟨a, rfl⟩, hw⟩
  rcases Submodule.mem_pPow_smul_top_iff.mp hx.2 with ⟨⟨u, v⟩, huv⟩
  have hy : y = 0 := by simpa using (Prod.ext_iff.mp hw).2.symm
  have hx_eq : (p ^ (n + r)) • u = x := (Prod.ext_iff.mp huv).1
  rw [Submodule.mem_pPow_smul_iff]
  refine ⟨((p ^ r) • u, 0), ⟨⟨(p ^ r) • u, rfl⟩,
    Submodule.mem_pPow_smul_top_iff.mpr ⟨(u, 0), by simp⟩⟩, ?_⟩
  ext
  · simpa [pow_add, mul_smul] using hx_eq
  · simp [hy]

end RegularDirectSummands

section RegularComplementedSubmodules

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every complemented submodule (direct summand) `W` of an `R`-module `M` is `p`-regular. -/
theorem Submodule.isPRegular_of_isCompl {p : R} {W K : Submodule R M} (hWK : IsCompl W K) :
    W.IsPRegular p := by
  rw [Submodule.isPRegular_iff_le]
  intro n r x hx
  rcases Submodule.mem_pPow_smul_iff.mp hx.1 with ⟨w, hw, rfl⟩
  rcases Submodule.mem_pPow_smul_top_iff.mp hx.2 with ⟨y, hy⟩
  let π := W.projectionOnto K hWK
  have hπx : (π ((p ^ n) • w) : M) = (p ^ n) • w :=
    congr_arg Subtype.val (Submodule.projectionOnto_apply_left hWK ⟨(p ^ n) • w, W.smul_mem _ hw⟩)
  have hπy : (p ^ n) • ((p ^ r) • (π y : M)) = (p ^ n) • w := by
    calc (p ^ n) • ((p ^ r) • (π y : M))
      _ = (p ^ (n + r)) • (π y : M) := by rw [pow_add, mul_smul]
      _ = (π ((p ^ (n + r)) • y) : M) := by rw [← Submodule.coe_smul, map_smul]
      _ = (π ((p ^ n) • w) : M) := by rw [hy]
      _ = (p ^ n) • w := hπx
  refine Submodule.mem_pPow_smul_iff.mpr ⟨(p ^ r) • (π y : M), ?_, hπy⟩
  exact ⟨W.smul_mem _ (π y).2, Submodule.mem_pPow_smul_top_iff.mpr ⟨(π y : M), rfl⟩⟩

end RegularComplementedSubmodules

section RegularSubmoduleWitnesses

open scoped Pointwise

/-- In the `ℤ`-module `ZMod 4 × ZMod 4`, the cyclic submodule generated by `(1, 0)` is
`2`-regular. -/
theorem Submodule.isPRegular_span_one_zero_zmod4_prod :
    (Submodule.span ℤ {((1 : ZMod 4), (0 : ZMod 4))}).IsPRegular (2 : ℤ) := by
  have heq : Submodule.span ℤ {((1 : ZMod 4), (0 : ZMod 4))} =
      LinearMap.range (LinearMap.inl ℤ (ZMod 4) (ZMod 4)) := by
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1, rfl⟩) ?_
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨(a.val : ℤ), by ext <;> simp⟩
  rw [heq]
  exact Submodule.isPRegular_range_inl (2 : ℤ) (ZMod 4) (ZMod 4)

/-- Positive non-vacuity witness for `Submodule.IsPRegular`: in the nontrivial `ℤ`-module
`ZMod 4 × ZMod 4`, `Submodule.span ℤ {(1, 0)}` is a proper nonzero (`⊥ < W` and `W < ⊤`)
`2`-regular submodule. -/
lemma Submodule.exists_nontrivial_isPRegular :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M) (W : Submodule ℤ M)
      (_ : ⊥ < W) (_ : W < ⊤), W.IsPRegular (2 : ℤ) := by
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  refine ⟨ZMod 4 × ZMod 4, inferInstance, inferInstance,
    ⟨⟨(0, 0), (1, 0), fun h ↦ h10 (Prod.ext_iff.mp h).1.symm⟩⟩,
    Submodule.span ℤ {((1 : ZMod 4), (0 : ZMod 4))}, ?_, ?_,
    Submodule.isPRegular_span_one_zero_zmod4_prod⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : ((1 : ZMod 4), (0 : ZMod 4)) ∈ (⊥ : Submodule ℤ (ZMod 4 × ZMod 4)) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_bot] at hmem
    exact h10 (Prod.ext_iff.mp hmem).1
  · rw [lt_top_iff_ne_top]
    intro htop
    have hmem : ((0 : ZMod 4), (1 : ZMod 4)) ∈ Submodule.span ℤ {((1 : ZMod 4), (0 : ZMod 4))} :=
      htop ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    have ha2 : (0 : ZMod 4) = (1 : ZMod 4) := by simpa using (Prod.ext_iff.mp ha).2
    exact h10 ha2.symm

/-- Negative non-tautology witness for `Submodule.IsPRegular`: in the nontrivial `ℤ`-module
`ZMod 8 × ZMod 2`, the cyclic submodule generated by `(2, 1)` is not `2`-regular. -/
theorem Submodule.exists_nontrivial_not_isPRegular :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M) (W : Submodule ℤ M),
      ¬ W.IsPRegular (2 : ℤ) := by
  refine ⟨ZMod 8 × ZMod 2, inferInstance, inferInstance, inferInstance,
    Submodule.span ℤ {((2 : ZMod 8), (1 : ZMod 2))}, fun h ↦ ?_⟩
  have h11 := h 1 1
  have hmem : ((4 : ZMod 8), (0 : ZMod 2)) ∈
      ((2 : ℤ) ^ 1) • Submodule.span ℤ {((2 : ZMod 8), (1 : ZMod 2))} ⊓
        ((2 : ℤ) ^ (1 + 1)) • (⊤ : Submodule ℤ (ZMod 8 × ZMod 2)) := by
    rw [Submodule.mem_inf, Submodule.mem_pPow_smul_iff, Submodule.mem_pPow_smul_top_iff]
    exact ⟨⟨((2 : ZMod 8), (1 : ZMod 2)), Submodule.mem_span_singleton_self _, by decide⟩,
      ⟨((1 : ZMod 8), (0 : ZMod 2)), by decide⟩⟩
  rw [h11, Submodule.mem_pPow_smul_iff] at hmem
  rcases hmem with ⟨w, hw, hw_eq⟩
  rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_pPow_smul_top_iff] at hw
  rcases hw with ⟨⟨a, rfl⟩, ⟨y, hy⟩⟩
  have hy2 : a • (1 : ZMod 2) = (2 : ℤ) • y.2 := by simpa using (Prod.ext_iff.mp hy).2.symm
  have hw1 : (2 : ℤ) • (a • (2 : ZMod 8)) = (4 : ZMod 8) := by simpa using (Prod.ext_iff.mp hw_eq).1
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, a = 2 * k := by
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_ofNat] at hy2
    have h2 : (2 : ZMod 2) = 0 := rfl
    rwa [h2, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy2
  have hzero : (2 : ℤ) • ((2 * k) • (2 : ZMod 8)) = 0 := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := rfl
    calc (2 : ZMod 8) * (2 * (k : ZMod 8) * 2) = (8 : ZMod 8) * (k : ZMod 8) := by ring
      _ = 0 := by rw [h8, zero_mul]
  rw [hzero] at hw1
  exact absurd hw1 (by decide)

end RegularSubmoduleWitnesses

/-! ### Baer `p`-regular elements -/

section RegularElementsMonoid

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {M N : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- An element `x ∈ M` is `p`-regular (in the sense of Baer) if either `Module.pHeight p x = ⊤`,
or there exists `s : ℕ` with `Module.pHeight p x = s` such that
`Module.pHeight p ((p ^ j) • x) = j + s` for all `j ≥ 1` with `(p ^ j) • x ≠ 0`. -/
def Module.IsPRegularElem (p : R) (x : M) : Prop :=
  Module.pHeight p x = ⊤ ∨
    ∃ s : ℕ, Module.pHeight p x = (s : ℕ∞) ∧
      ∀ j : ℕ, 1 ≤ j → (p ^ j) • x ≠ 0 →
        Module.pHeight p ((p ^ j) • x) = ((j + s : ℕ) : ℕ∞)

/-- Definitional unfolding of `Module.IsPRegularElem`. -/
lemma Module.isPRegularElem_def (p : R) (x : M) :
    Module.IsPRegularElem p x =
      (Module.pHeight p x = ⊤ ∨
        ∃ s : ℕ, Module.pHeight p x = (s : ℕ∞) ∧
          ∀ j : ℕ, 1 ≤ j → (p ^ j) • x ≠ 0 →
            Module.pHeight p ((p ^ j) • x) = ((j + s : ℕ) : ℕ∞)) := rfl

@[simp, grind =]
lemma Module.isPRegularElem_iff {p : R} {x : M} :
    Module.IsPRegularElem p x ↔
      Module.pHeight p x = ⊤ ∨
        ∃ s : ℕ, Module.pHeight p x = (s : ℕ∞) ∧
          ∀ j : ℕ, 1 ≤ j → (p ^ j) • x ≠ 0 →
            Module.pHeight p ((p ^ j) • x) = ((j + s : ℕ) : ℕ∞) := Iff.rfl

/-- The zero element `0 ∈ M` is `p`-regular. -/
theorem Module.isPRegularElem_zero (p : R) : Module.IsPRegularElem p (0 : M) :=
  Or.inl (Module.pHeight_zero p)

/-- Any element `x ∈ M` annihilated by `p` (`p • x = 0`) is `p`-regular. -/
theorem Module.isPRegularElem_of_smul_eq_zero {p : R} {x : M} (hx : p • x = 0) :
    Module.IsPRegularElem p x := by
  cases h : Module.pHeight p x with
  | top => exact Or.inl h
  | coe s =>
    refine Or.inr ⟨s, h, fun j hj1 hjne ↦ (hjne ?_).elim⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [pow_add, pow_one, mul_smul, hx, smul_zero]

/-- Scaling `x ∈ M` by a unit `γ ∈ R` preserves and reflects `Module.IsPRegularElem`. -/
theorem Module.isPRegularElem_isUnit_smul (p : R) {γ : R} (hγ : IsUnit γ) (x : M) :
    Module.IsPRegularElem p (γ • x) ↔ Module.IsPRegularElem p x := by
  have h1 : Module.pHeight p (γ • x) = Module.pHeight p x :=
    Module.pHeight_isUnit_smul p hγ x
  have h2 : ∀ j : ℕ, (p ^ j) • (γ • x) ≠ 0 ↔ (p ^ j) • x ≠ 0 := fun j ↦ by
    rcases hγ with ⟨u, rfl⟩
    rw [smul_comm]
    exact ⟨fun h h0 ↦ h (by simp [h0]),
      fun h h0 ↦ h (by simpa using congr_arg ((↑u⁻¹ : R) • ·) h0)⟩
  have h3 : ∀ j : ℕ, Module.pHeight p ((p ^ j) • (γ • x)) = Module.pHeight p ((p ^ j) • x) :=
    fun j ↦ by rw [smul_comm, Module.pHeight_isUnit_smul p hγ]
  simp only [Module.isPRegularElem_iff, h1, h2, h3]

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects `Module.IsPRegularElem`. -/
theorem LinearEquiv.isPRegularElem_iff (e : M ≃ₗ[R] N) (p : R) (x : M) :
    Module.IsPRegularElem p (e x) ↔ Module.IsPRegularElem p x := by
  have hsmul : ∀ j : ℕ, (p ^ j) • e x ≠ 0 ↔ (p ^ j) • x ≠ 0 := fun j ↦ by
    rw [← map_smul, ne_eq, e.map_eq_zero_iff]
  have hhsmul : ∀ j : ℕ, Module.pHeight p ((p ^ j) • e x) = Module.pHeight p ((p ^ j) • x) :=
    fun j ↦ by rw [← map_smul, e.pHeight_apply]
  simp only [Module.isPRegularElem_iff, e.pHeight_apply, hsmul, hhsmul]

/-- Transport of `Module.IsPRegularElem` along an `R`-linear equivalence `e : M ≃ₗ[R] N`. -/
theorem Module.IsPRegularElem.map_linearEquiv {p : R} {x : M} (e : M ≃ₗ[R] N)
    (hx : Module.IsPRegularElem p x) : Module.IsPRegularElem p (e x) :=
  (e.isPRegularElem_iff p x).mpr hx

/-- Intermediate height pinning: if `Module.pHeight p x = s` and
`Module.pHeight p ((p ^ (i + j)) • x) = i + j + s`, then
`Module.pHeight p ((p ^ j) • x) = j + s`. -/
theorem Module.pHeight_pPow_smul_eq_of_add_eq {p : R} {x : M} {s i j : ℕ}
    (hs : Module.pHeight p x = (s : ℕ∞))
    (hij : Module.pHeight p ((p ^ (i + j)) • x) = ((i + j + s : ℕ) : ℕ∞)) :
    Module.pHeight p ((p ^ j) • x) = ((j + s : ℕ) : ℕ∞) := by
  have hle1 : ((j + s : ℕ) : ℕ∞) ≤ Module.pHeight p ((p ^ j) • x) := by
    simpa [hs] using Module.add_pHeight_le_pHeight_pPow_smul p j x
  have hle2 : (i : ℕ∞) + Module.pHeight p ((p ^ j) • x) ≤ ((i + j + s : ℕ) : ℕ∞) := by
    have hstep := Module.add_pHeight_le_pHeight_pPow_smul p i ((p ^ j) • x)
    rwa [← mul_smul, ← pow_add, hij] at hstep
  cases hj : Module.pHeight p ((p ^ j) • x) with
  | top =>
    rw [hj, add_top, top_le_iff] at hle2
    exact (ENat.natCast_ne_top (i + j + s) hle2).elim
  | coe m =>
    rw [hj] at hle1 hle2
    norm_cast at hle1 hle2 ⊢
    omega

/-- In a `p`-power torsion module `M`, `x ∈ M` is `p`-regular if and only if either
`Module.pHeight p x = ⊤`, or there exists `s : ℕ` with `Module.pHeight p x = s` and
`Module.pHeight p ((p ^ j) • x) = j + s` for all `1 ≤ j < Module.pExponent p x`. -/
theorem Module.isPRegularElem_iff_lt_pExponent {p : R}
    (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} :
    Module.IsPRegularElem p x ↔
      Module.pHeight p x = ⊤ ∨
        ∃ s : ℕ, Module.pHeight p x = (s : ℕ∞) ∧
          ∀ j : ℕ, 1 ≤ j → j < Module.pExponent p x →
            Module.pHeight p ((p ^ j) • x) = ((j + s : ℕ) : ℕ∞) := by
  simp only [Module.isPRegularElem_iff, Module.lt_pExponent_iff hM]

/-- In a `p`-power torsion module `M`, every `x ∈ M` with `Module.pExponent p x ≤ 1` is
`p`-regular. -/
theorem Module.isPRegularElem_of_pExponent_le_one {p : R}
    (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} (hk : Module.pExponent p x ≤ 1) :
    Module.IsPRegularElem p x := by
  rw [Module.isPRegularElem_iff_lt_pExponent hM]
  cases Module.pHeight p x with
  | top => exact Or.inl rfl
  | coe s => exact Or.inr ⟨s, rfl, fun j hj1 hjlt ↦ by omega⟩

/-- Single-step regularity criterion: in a `p`-power torsion module `M`, if
`Module.pHeight p x = s` and `Module.pExponent p x = k` with `0 < k`, then `x` is `p`-regular if
and only if `Module.pHeight p ((p ^ (k - 1)) • x) = k - 1 + s`. -/
theorem Module.isPRegularElem_iff_pHeight_pPow_pred_eq {p : R}
    (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} {s k : ℕ}
    (hs : Module.pHeight p x = (s : ℕ∞)) (hk : Module.pExponent p x = k) (hkpos : 0 < k) :
    Module.IsPRegularElem p x ↔
      Module.pHeight p ((p ^ (k - 1)) • x) = ((k - 1 + s : ℕ) : ℕ∞) := by
  rw [Module.isPRegularElem_iff_lt_pExponent hM]
  refine ⟨?_, fun hpred ↦ Or.inr ⟨s, hs, fun j hj1 hjlt ↦ ?_⟩⟩
  · rintro (htop | ⟨s', hs', hreg⟩)
    · rw [hs] at htop
      exact (ENat.natCast_ne_top s htop).elim
    · have hss' : s' = s := Nat.cast_injective (hs'.symm.trans hs)
      subst hss'
      by_cases hk1 : k = 1
      · subst hk1
        simpa using hs
      · exact hreg (k - 1) (by omega) (by omega)
  · rw [hk] at hjlt
    have hij : (k - 1 - j) + j = k - 1 := by omega
    apply Module.pHeight_pPow_smul_eq_of_add_eq (i := k - 1 - j) hs
    rwa [hij]

end RegularElementsMonoid

section RegularElementsGroup

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]

/-- Negation preserves and reflects `Module.IsPRegularElem`. -/
@[simp high, grind =]
theorem Module.isPRegularElem_neg (p : R) (x : M) :
    Module.IsPRegularElem p (-x) ↔ Module.IsPRegularElem p x := by
  simp only [Module.isPRegularElem_iff, Module.pHeight_neg, smul_neg, ne_eq, neg_eq_zero]

end RegularElementsGroup

section RegularElementWitnesses

open scoped Pointwise

/-- Positive non-vacuity witness for `Module.IsPRegularElem`: in the nontrivial `ℤ`-module
`ZMod 4`, the element `1` satisfies `((2 : ℤ) ^ 1) • 1 ≠ 0` and is `2`-regular. -/
lemma Module.exists_nontrivial_isPRegularElem :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M) (x : M)
      (_ : ((2 : ℤ) ^ 1) • x ≠ 0), Module.IsPRegularElem (2 : ℤ) x := by
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  refine ⟨ZMod 4, inferInstance, inferInstance, ⟨⟨0, 1, h10.symm⟩⟩, (1 : ZMod 4), by decide, ?_⟩
  have hbot : ((2 : ℤ) ^ 2) • (⊤ : Submodule ℤ (ZMod 4)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rcases Submodule.mem_pPow_smul_top_iff.mp hy with ⟨z, rfl⟩
    have h4 : (4 : ZMod 4) = 0 := rfl
    simp [zsmul_eq_mul, h4]
  have hM : Module.IsTorsion' (ZMod 4) (Submonoid.powers (2 : ℤ)) :=
    Module.isTorsion'_powers_of_pPow_smul_top_eq_bot hbot
  have hx_h0 : Module.pHeight (2 : ℤ) (1 : ZMod 4) = ((0 : ℕ) : ℕ∞) := by
    rw [Module.pHeight_eq_coe_iff]
    refine ⟨by simp, ?_⟩
    rw [Submodule.mem_pPow_smul_top_iff]
    rintro ⟨y, hy⟩
    have hmul : (2 : ZMod 4) * (((2 : ℤ) ^ 1) • y) = (2 : ZMod 4) * 1 := congr_arg (2 * ·) hy
    have h4 : (4 : ZMod 4) = 0 := rfl
    have hlhs : (2 : ZMod 4) * (((2 : ℤ) ^ 1) • y) = 0 := by
      rw [pow_one, zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc]
      exact h4 ▸ zero_mul y
    rw [hlhs, mul_one] at hmul
    exact absurd hmul (by decide)
  have hx_exp : Module.pExponent (2 : ℤ) (1 : ZMod 4) = 2 := by
    rw [Module.pExponent_eq_iff hM (by omega)]
    exact ⟨by decide, by decide⟩
  rw [Module.isPRegularElem_iff_pHeight_pPow_pred_eq hM hx_h0 hx_exp (by omega),
    Module.pHeight_eq_coe_iff]
  refine ⟨Submodule.mem_pPow_smul_top_iff.mpr ⟨(1 : ZMod 4), by decide⟩, fun hmem ↦ ?_⟩
  change ((2 : ℤ) ^ 1) • (1 : ZMod 4) ∈ ((2 : ℤ) ^ 2) • ⊤ at hmem
  rw [hbot, Submodule.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Negative non-tautology witness for `Module.IsPRegularElem`: in the nontrivial `ℤ`-module
`ZMod 8 × ZMod 2`, the element `(2, 1)` is not `2`-regular. -/
lemma Module.exists_nontrivial_not_isPRegularElem :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M) (x : M),
      ¬ Module.IsPRegularElem (2 : ℤ) x := by
  refine ⟨ZMod 8 × ZMod 2, inferInstance, inferInstance, inferInstance,
    ((2 : ZMod 8), (1 : ZMod 2)), ?_⟩
  have hx_not_1 : ((2 : ZMod 8), (1 : ZMod 2)) ∉
      ((2 : ℤ) ^ 1) • (⊤ : Submodule ℤ (ZMod 8 × ZMod 2)) := by
    rw [Submodule.mem_pPow_smul_top_iff]
    rintro ⟨y, hy⟩
    have hy2 : ((2 : ℤ) ^ 1) • y.2 = (1 : ZMod 2) := (Prod.ext_iff.mp hy).2
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [pow_one, zsmul_eq_mul, Int.cast_ofNat, h2, zero_mul] at hy2
    exact absurd hy2 (by decide)
  have hx_h0 : Module.pHeight (2 : ℤ) ((2 : ZMod 8), (1 : ZMod 2)) = ((0 : ℕ) : ℕ∞) :=
    (Module.pHeight_eq_coe_iff (s := 0)).mpr ⟨by simp, hx_not_1⟩
  have hx_ne : ((2 : ℤ) ^ 1) • ((2 : ZMod 8), (1 : ZMod 2)) ≠ 0 := by decide
  have hx_2 : ((2 : ℕ) : ℕ∞) ≤ Module.pHeight (2 : ℤ)
      (((2 : ℤ) ^ 1) • ((2 : ZMod 8), (1 : ZMod 2))) := by
    rw [Module.le_pHeight_iff, Submodule.mem_pPow_smul_top_iff]
    exact ⟨((1 : ZMod 8), (0 : ZMod 2)), by decide⟩
  rintro (htop | ⟨s, hs, hreg⟩)
  · rw [hx_h0] at htop
    exact ENat.natCast_ne_top 0 htop
  · have hs0 : s = 0 := Nat.cast_injective (hs.symm.trans hx_h0)
    subst hs0
    have h1 := hreg 1 le_rfl hx_ne
    rw [h1] at hx_2
    norm_cast at hx_2

end RegularElementWitnesses

/-! ### Cyclic submodules over discrete valuation rings -/

section DVRCyclicSubmodules

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- Over a discrete valuation ring `R` with irreducible uniformizer `p`, every element
`y ∈ Submodule.span R {x}` is either `0` or of the form `γ • (p ^ t) • x` for some `t : ℕ` and
unit `γ ∈ R`. -/
theorem Submodule.eq_zero_or_exists_isUnit_pPow_smul_of_mem_span_singleton {p : R}
    (hp : Irreducible p) {x y : M} (hy : y ∈ Submodule.span R {x}) :
    y = 0 ∨ ∃ (t : ℕ) (γ : R), IsUnit γ ∧ y = γ • (p ^ t) • x := by
  rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
  by_cases hα : α = 0
  · exact Or.inl (by simp [hα])
  · obtain ⟨t, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hα hp
    exact Or.inr ⟨t, u, u.isUnit, by rw [mul_smul]⟩

/-- Over a discrete valuation ring `R` with irreducible uniformizer `p` and a `p`-power torsion
`R`-module `M`, every `y ∈ Submodule.span R {x}` is either `0` or of the form `γ • (p ^ t) • x` for
some `t < Module.pExponent p x` and unit `γ ∈ R`. -/
theorem Submodule.eq_zero_or_exists_lt_pExponent_isUnit_pPow_smul_of_mem_span_singleton {p : R}
    (hp : Irreducible p) (hM : Module.IsTorsion' M (Submonoid.powers p)) {x y : M}
    (hy : y ∈ Submodule.span R {x}) :
    y = 0 ∨
      ∃ (t : ℕ) (γ : R), t < Module.pExponent p x ∧ IsUnit γ ∧ y = γ • (p ^ t) • x := by
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  · rcases Submodule.eq_zero_or_exists_isUnit_pPow_smul_of_mem_span_singleton hp hy with
      rfl | ⟨t, γ, hγ, rfl⟩
    · exact (hy0 rfl).elim
    · refine Or.inr ⟨t, γ, ?_, hγ, rfl⟩
      rw [Module.lt_pExponent_iff hM]
      exact fun hpt0 ↦ hy0 (by simp [hpt0])

end DVRCyclicSubmodules

end
