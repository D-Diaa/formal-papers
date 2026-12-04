module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage

/-!
# Graded Algebra Transfer & Semi-Small Orthogonal Kähler Decomposition

This module provides two pure graded-algebra tools for proving the Kähler package:
1. Transport of `SatisfiesPoincareDuality`, `SatisfiesHardLefschetz`, `SatisfiesHodgeRiemann`, and
   `SatisfiesKahlerPackage` along graded algebra equivalences preserving the degree map.
2. `GradedAlgebra.satisfiesKahlerPackage_of_orthoDecomp`: an abstract semi-small orthogonal
   direct-sum Kähler transfer theorem covering both 2-cone stellar subdivisions and BHMPW
   non-coloop deletion decompositions.
-/

@[expose] public section

open BigOperators Finset

/-! ### 1. Transfer of the Kähler Package along Graded Algebra Equivalences -/

namespace GradedAlgebra

section GradedTransfer

variable {A₁ A₂ : Type*} [CommRing A₁] [Algebra ℝ A₁] [CommRing A₂] [Algebra ℝ A₂]
variable {𝒜₁ : ℕ → Submodule ℝ A₁} [SetLike.GradedMonoid 𝒜₁]
variable {𝒜₂ : ℕ → Submodule ℝ A₂} [SetLike.GradedMonoid 𝒜₂]

/-- Transfer `SatisfiesPoincareDuality` along a graded algebra equivalence preserving `deg`. -/
theorem satisfiesPoincareDuality_of_algEquiv {d : ℕ}
    {deg₁ : 𝒜₁ d →ₗ[ℝ] ℝ} {deg₂ : 𝒜₂ d →ₗ[ℝ] ℝ}
    (e : A₁ ≃ₐ[ℝ] A₂)
    (hmem : ∀ k x, e x ∈ 𝒜₂ k ↔ x ∈ 𝒜₁ k)
    (hdeg : ∀ (x : 𝒜₁ d), deg₂ ⟨e x.1, (hmem d x.1).mpr x.2⟩ = deg₁ x)
    (hPD₁ : SatisfiesPoincareDuality 𝒜₁ d deg₁) :
    SatisfiesPoincareDuality 𝒜₂ d deg₂ := by
  let pe : ∀ k, 𝒜₁ k ≃ₗ[ℝ] 𝒜₂ k := fun k ↦
    { toFun := fun x ↦ ⟨e x.1, (hmem k x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hmem k (e.symm y.1)).mp (by simp [y.2])⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
  rw [satisfiesPoincareDuality_iff] at hPD₁ ⊢
  intro k hk
  constructor
  · intro x₁ x₂ hEq
    have h1 : poincarePairing 𝒜₁ d deg₁ k hk ((pe k).symm x₁) =
        poincarePairing 𝒜₁ d deg₁ k hk ((pe k).symm x₂) := by
      ext y
      have hy := LinearMap.congr_fun hEq (pe (d - k) y)
      simp only [poincarePairing_apply] at hy ⊢
      rw [← hdeg ⟨((pe k).symm x₁).1 * y.1, _⟩, ← hdeg ⟨((pe k).symm x₂).1 * y.1, _⟩]
      convert hy using 2 <;> (apply Subtype.ext; simp [pe])
    exact (pe k).symm.injective ((hPD₁ k hk).1 h1)
  · intro φ
    let ψ : 𝒜₁ (d - k) →ₗ[ℝ] ℝ := φ.comp (pe (d - k)).toLinearMap
    obtain ⟨x, hx⟩ := (hPD₁ k hk).2 ψ
    refine ⟨pe k x, ?_⟩
    ext y
    have hy := LinearMap.congr_fun hx ((pe (d - k)).symm y)
    simp only [poincarePairing_apply, ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at hy ⊢
    rw [← hy, ← hdeg ⟨x.1 * ((pe (d - k)).symm y).1, _⟩]
    congr 1; apply Subtype.ext; simp [pe]

/-- Transfer `SatisfiesHardLefschetz` along a graded algebra equivalence. -/
theorem satisfiesHardLefschetz_of_algEquiv {d : ℕ}
    {ℓ₁ : A₁} {hℓ₁ : ℓ₁ ∈ 𝒜₁ 1} {ℓ₂ : A₂} {hℓ₂ : ℓ₂ ∈ 𝒜₂ 1}
    (e : A₁ ≃ₐ[ℝ] A₂)
    (hmem : ∀ k x, e x ∈ 𝒜₂ k ↔ x ∈ 𝒜₁ k)
    (hℓ : e ℓ₁ = ℓ₂)
    (hHL₁ : SatisfiesHardLefschetz 𝒜₁ d hℓ₁) :
    SatisfiesHardLefschetz 𝒜₂ d hℓ₂ := by
  let pe : ∀ k, 𝒜₁ k ≃ₗ[ℝ] 𝒜₂ k := fun k ↦
    { toFun := fun x ↦ ⟨e x.1, (hmem k x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hmem k (e.symm y.1)).mp (by simp [y.2])⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
  rw [satisfiesHardLefschetz_iff] at hHL₁ ⊢
  intro k hk
  have hcomm : ∀ x : 𝒜₁ k,
      lefschetzMap 𝒜₂ d hℓ₂ k hk (pe k x) = pe (d - k) (lefschetzMap 𝒜₁ d hℓ₁ k hk x) := fun x ↦ by
    apply Subtype.ext
    simp only [coe_lefschetzMap_apply, pe, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      map_mul, map_pow, hℓ]
  constructor
  · intro y₁ y₂ hEq
    have h1 : pe (d - k) (lefschetzMap 𝒜₁ d hℓ₁ k hk ((pe k).symm y₁)) =
        pe (d - k) (lefschetzMap 𝒜₁ d hℓ₁ k hk ((pe k).symm y₂)) := by
      rw [← hcomm, ← hcomm, (pe k).apply_symm_apply, (pe k).apply_symm_apply, hEq]
    exact (pe k).symm.injective ((hHL₁ k hk).1 ((pe (d - k)).injective h1))
  · intro z
    obtain ⟨x, hx⟩ := (hHL₁ k hk).2 ((pe (d - k)).symm z)
    refine ⟨pe k x, ?_⟩
    rw [hcomm, hx, (pe (d - k)).apply_symm_apply]

/-- Transfer `SatisfiesHodgeRiemann` along a graded algebra equivalence preserving `deg`. -/
theorem satisfiesHodgeRiemann_of_algEquiv {d : ℕ}
    {deg₁ : 𝒜₁ d →ₗ[ℝ] ℝ} {deg₂ : 𝒜₂ d →ₗ[ℝ] ℝ}
    {ℓ₁ : A₁} {hℓ₁ : ℓ₁ ∈ 𝒜₁ 1} {ℓ₂ : A₂} {hℓ₂ : ℓ₂ ∈ 𝒜₂ 1}
    (e : A₁ ≃ₐ[ℝ] A₂)
    (hmem : ∀ k x, e x ∈ 𝒜₂ k ↔ x ∈ 𝒜₁ k)
    (hdeg : ∀ (x : 𝒜₁ d), deg₂ ⟨e x.1, (hmem d x.1).mpr x.2⟩ = deg₁ x)
    (hℓ : e ℓ₁ = ℓ₂)
    (hHR₁ : SatisfiesHodgeRiemann 𝒜₁ d deg₁ hℓ₁) :
    SatisfiesHodgeRiemann 𝒜₂ d deg₂ hℓ₂ := by
  rw [satisfiesHodgeRiemann_iff] at hHR₁ ⊢
  intro k hk y hyP hyne
  let x : 𝒜₁ k := ⟨e.symm y.1, (hmem k (e.symm y.1)).mp (by simp [y.2])⟩
  have hxP : x ∈ kahlerPrimitive 𝒜₁ d ℓ₁ k := by
    rw [mem_kahlerPrimitive_iff] at hyP ⊢
    apply e.injective
    rw [map_zero, map_mul, map_pow, hℓ]
    simpa [x] using hyP
  have hxne : x ≠ 0 := fun h ↦ hyne (Subtype.ext (by
    have h1 : e x.1 = e 0 := congrArg (fun z : 𝒜₁ k ↦ e z.1) h
    simpa [x] using h1))
  have hpos := hHR₁ k hk x hxP hxne
  have hval : lefschetzBilin 𝒜₂ d deg₂ hℓ₂ k hk y y = lefschetzBilin 𝒜₁ d deg₁ hℓ₁ k hk x x := by
    simp only [lefschetzBilin_apply]
    rw [← hdeg ⟨ℓ₁ ^ (d - 2 * k) * (x.1 * x.1), pow_sub_two_mul_mul_mem_top 𝒜₁ d hℓ₁ hk x.2 x.2⟩]
    congr 1; apply Subtype.ext
    simp [x, map_mul, map_pow, hℓ]
  rwa [hval]

/-- Transfer `SatisfiesKahlerPackage` along a graded algebra equivalence preserving `deg`. -/
theorem satisfiesKahlerPackage_of_algEquiv {d : ℕ}
    {deg₁ : 𝒜₁ d →ₗ[ℝ] ℝ} {deg₂ : 𝒜₂ d →ₗ[ℝ] ℝ}
    {ℓ₁ : A₁} {hℓ₁ : ℓ₁ ∈ 𝒜₁ 1} {ℓ₂ : A₂} {hℓ₂ : ℓ₂ ∈ 𝒜₂ 1}
    (e : A₁ ≃ₐ[ℝ] A₂)
    (hmem : ∀ k x, e x ∈ 𝒜₂ k ↔ x ∈ 𝒜₁ k)
    (hdeg : ∀ (x : 𝒜₁ d), deg₂ ⟨e x.1, (hmem d x.1).mpr x.2⟩ = deg₁ x)
    (hℓ : e ℓ₁ = ℓ₂)
    (hKP₁ : SatisfiesKahlerPackage 𝒜₁ d deg₁ hℓ₁) :
    SatisfiesKahlerPackage 𝒜₂ d deg₂ hℓ₂ :=
  ⟨satisfiesPoincareDuality_of_algEquiv e hmem hdeg hKP₁.1,
    satisfiesHardLefschetz_of_algEquiv e hmem hℓ hKP₁.2.1,
    satisfiesHodgeRiemann_of_algEquiv e hmem hdeg hℓ hKP₁.2.2⟩

end GradedTransfer

/-! ### 2. Abstract Semi-Small Orthogonal Direct-Sum Kähler Transfer -/

section OrthoDecomp

private lemma map_eq_zero_of_val_eq_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    {M : Submodule ℝ A} (f : M →ₗ[ℝ] ℝ) {x : M} (hx : (x : A) = 0) : f x = 0 := by
  rw [show x = 0 from Subtype.ext hx, map_zero]

private lemma map_congr_val {A : Type*} [CommRing A] [Algebra ℝ A]
    {M : Submodule ℝ A} (f : M →ₗ[ℝ] ℝ) {x y : M} (h : (x : A) = (y : A)) : f x = f y :=
  congrArg f (Subtype.ext h)

/-- **Abstract Semi-Small Orthogonal Direct-Sum Kähler Theorem**:
Suppose a graded real algebra `(A, 𝒜, d, deg, ℓ)` is spanned in degree `0` by `θ(𝒜₀ 0)` and in
degrees `m + 1` by `θ(𝒜₀ (m + 1)) + ∑ i, ψ i (ℬ i m)`, where `A₀` (dimension `d`) and each `B i`
(dimension `dB i` with `dB i + 2 = d`) satisfy the Kähler package and vanish above top degree,
`θ` and `ψ i` intertwine multiplication by `ℓ` with `ℓ₀` and `ℓB i`, and the top-degree pairings
are pairwise orthogonal with `deg(θ a₁ · θ a₂) = deg₀(a₁ · a₂)` and
`deg(ψ i y₁ · ψ i y₂) = -degB i (y₁ · y₂)`. Then `(A, 𝒜, d, deg, ℓ)` satisfies the Kähler
package. -/
theorem satisfiesKahlerPackage_of_orthoDecomp
    {A A₀ : Type*} [CommRing A] [Algebra ℝ A] [CommRing A₀] [Algebra ℝ A₀]
    (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    (𝒜₀ : ℕ → Submodule ℝ A₀) [SetLike.GradedMonoid 𝒜₀]
    {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ} {deg₀ : 𝒜₀ d →ₗ[ℝ] ℝ}
    {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} {ℓ₀ : A₀} {hℓ₀ : ℓ₀ ∈ 𝒜₀ 1}
    {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra ℝ (B i)]
    (ℬ : ∀ i, ℕ → Submodule ℝ (B i)) [∀ i, SetLike.GradedMonoid (ℬ i)]
    {dB : ι → ℕ} (hdB : ∀ i, dB i + 2 = d)
    {degB : ∀ i, ℬ i (dB i) →ₗ[ℝ] ℝ}
    {ℓB : ∀ i, B i} {hℓB : ∀ i, ℓB i ∈ ℬ i 1}
    (hvan₀ : 𝒜₀ (d + 1) = ⊥)
    (hvanB : ∀ i, ℬ i (dB i + 1) = ⊥)
    (θ : A₀ →ₗ[ℝ] A) (hθ_mem : ∀ {k} {a}, a ∈ 𝒜₀ k → θ a ∈ 𝒜 k)
    (ψ : ∀ i, B i →ₗ[ℝ] A) (hψ_mem : ∀ i {m} {y}, y ∈ ℬ i m → ψ i y ∈ 𝒜 (m + 1))
    (hspan0 : ∀ z ∈ 𝒜 0, ∃ a ∈ 𝒜₀ 0, z = θ a)
    (hspanS : ∀ m, ∀ z ∈ 𝒜 (m + 1),
      ∃ a ∈ 𝒜₀ (m + 1), ∃ y : ∀ i, ℬ i m, z = θ a + ∑ i : ι, ψ i (y i).1)
    (hθ_mul : ∀ a, ℓ * θ a = θ (ℓ₀ * a))
    (hψ_mul : ∀ i y, ℓ * ψ i y = ψ i (ℓB i * y))
    (hdeg_θ : ∀ {m₁ m₂} (hm : m₁ + m₂ = d) {a₁ a₂} (ha₁ : a₁ ∈ 𝒜₀ m₁) (ha₂ : a₂ ∈ 𝒜₀ m₂),
      deg ⟨θ a₁ * θ a₂, hm ▸ SetLike.GradedMul.mul_mem (hθ_mem ha₁) (hθ_mem ha₂)⟩ =
        deg₀ ⟨a₁ * a₂, hm ▸ SetLike.GradedMul.mul_mem ha₁ ha₂⟩)
    (hdeg_cross : ∀ i {m₁ m₂} (hm : m₁ + (m₂ + 1) = d) {a} (ha : a ∈ 𝒜₀ m₁) {y} (hy : y ∈ ℬ i m₂),
      deg ⟨θ a * ψ i y, hm ▸ SetLike.GradedMul.mul_mem (hθ_mem ha) (hψ_mem i hy)⟩ = 0)
    (hdeg_off : ∀ i j, i ≠ j → ∀ {m₁ m₂} (hm : (m₁ + 1) + (m₂ + 1) = d)
      {y₁} (hy₁ : y₁ ∈ ℬ i m₁) {y₂} (hy₂ : y₂ ∈ ℬ j m₂),
      deg ⟨ψ i y₁ * ψ j y₂, hm ▸ SetLike.GradedMul.mul_mem (hψ_mem i hy₁) (hψ_mem j hy₂)⟩ = 0)
    (hdeg_diag : ∀ i {m₁ m₂} (hm : m₁ + m₂ = dB i)
      {y₁} (hy₁ : y₁ ∈ ℬ i m₁) {y₂} (hy₂ : y₂ ∈ ℬ i m₂),
      deg ⟨ψ i y₁ * ψ i y₂,
        (show (m₁ + 1) + (m₂ + 1) = d by have := hdB i; omega) ▸
          SetLike.GradedMul.mul_mem (hψ_mem i hy₁) (hψ_mem i hy₂)⟩ =
        -degB i ⟨y₁ * y₂, hm ▸ SetLike.GradedMul.mul_mem hy₁ hy₂⟩)
    (hKP₀ : SatisfiesKahlerPackage 𝒜₀ d deg₀ hℓ₀)
    (hKPB : ∀ i, SatisfiesKahlerPackage (ℬ i) (dB i) (degB i) (hℓB i)) :
    SatisfiesKahlerPackage 𝒜 d deg hℓ := by
  classical
  have hθ_pow : ∀ r a, ℓ ^ r * θ a = θ (ℓ₀ ^ r * a) := by
    intro r
    induction r with
    | zero => intro a; simp
    | succ r ih =>
      intro a
      rw [pow_succ', mul_assoc, ih, hθ_mul, ← mul_assoc, ← pow_succ']
  have hψ_pow : ∀ i r y, ℓ ^ r * ψ i y = ψ i (ℓB i ^ r * y) := by
    intro i r
    induction r with
    | zero => intro y; simp
    | succ r ih =>
      intro y
      rw [pow_succ', mul_assoc, ih, hψ_mul, ← mul_assoc, ← pow_succ']
  have hdeg_cross' : ∀ i {m₁ m₂} (hm : (m₂ + 1) + m₁ = d) {y} (hy : y ∈ ℬ i m₂)
      {a} (ha : a ∈ 𝒜₀ m₁),
      deg ⟨ψ i y * θ a, hm ▸ SetLike.GradedMul.mul_mem (hψ_mem i hy) (hθ_mem ha)⟩ = 0 := by
    intro i m₁ m₂ hm y hy a ha
    have h1 := hdeg_cross i (show m₁ + (m₂ + 1) = d by omega) ha hy
    convert h1 using 2; apply Subtype.ext; exact mul_comm _ _
  have hpair_SS : ∀ {m₁ m₂} (hm : (m₁ + 1) + (m₂ + 1) = d)
      (a₁ : 𝒜₀ (m₁ + 1)) (y₁ : ∀ i, ℬ i m₁) (a₂ : 𝒜₀ (m₂ + 1)) (y₂ : ∀ i, ℬ i m₂),
      deg ⟨(θ a₁.1 + ∑ i : ι, ψ i (y₁ i).1) * (θ a₂.1 + ∑ i : ι, ψ i (y₂ i).1),
        hm ▸ SetLike.GradedMul.mul_mem
          ((𝒜 (m₁ + 1)).add_mem (hθ_mem a₁.2) (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y₁ i).2))
          ((𝒜 (m₂ + 1)).add_mem (hθ_mem a₂.2) (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y₂ i).2))⟩ =
        deg₀ ⟨a₁.1 * a₂.1, hm ▸ SetLike.GradedMul.mul_mem a₁.2 a₂.2⟩ -
          ∑ i : ι, degB i ⟨(y₁ i).1 * (y₂ i).1,
            (show m₁ + m₂ = dB i by have := hdB i; omega) ▸
              SetLike.GradedMul.mul_mem (y₁ i).2 (y₂ i).2⟩ := by
    intro m₁ m₂ hm a₁ y₁ a₂ y₂
    let tAA : 𝒜 d := ⟨θ a₁.1 * θ a₂.1, hm ▸ SetLike.GradedMul.mul_mem (hθ_mem a₁.2) (hθ_mem a₂.2)⟩
    let tAB : ι → 𝒜 d := fun j ↦
      ⟨θ a₁.1 * ψ j (y₂ j).1, hm ▸ SetLike.GradedMul.mul_mem (hθ_mem a₁.2) (hψ_mem j (y₂ j).2)⟩
    let tBA : ι → 𝒜 d := fun i ↦
      ⟨ψ i (y₁ i).1 * θ a₂.1, hm ▸ SetLike.GradedMul.mul_mem (hψ_mem i (y₁ i).2) (hθ_mem a₂.2)⟩
    let tBB : ι → ι → 𝒜 d := fun i j ↦
      ⟨ψ i (y₁ i).1 * ψ j (y₂ j).1,
        hm ▸ SetLike.GradedMul.mul_mem (hψ_mem i (y₁ i).2) (hψ_mem j (y₂ j).2)⟩
    have hsplit : (⟨(θ a₁.1 + ∑ i : ι, ψ i (y₁ i).1) * (θ a₂.1 + ∑ j : ι, ψ j (y₂ j).1),
        hm ▸ SetLike.GradedMul.mul_mem
          ((𝒜 (m₁ + 1)).add_mem (hθ_mem a₁.2) (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y₁ i).2))
          ((𝒜 (m₂ + 1)).add_mem (hθ_mem a₂.2)
            (Submodule.sum_mem _ fun j _ ↦ hψ_mem j (y₂ j).2))⟩ : 𝒜 d) =
        tAA + (∑ j : ι, tAB j) + (∑ i : ι, tBA i) + ∑ i : ι, ∑ j : ι, tBB i j := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sum, tAA, tAB, tBA, tBB, add_mul, mul_add,
        Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ ψ i (y₁ i).1 * ψ j (y₂ j).1)]
      abel
    rw [hsplit, map_add, map_add, map_add, map_sum, map_sum, map_sum]
    have h1 : deg tAA = deg₀ ⟨a₁.1 * a₂.1, hm ▸ SetLike.GradedMul.mul_mem a₁.2 a₂.2⟩ :=
      hdeg_θ hm a₁.2 a₂.2
    have h2 : ∑ j : ι, deg (tAB j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hdeg_cross j hm a₁.2 (y₂ j).2
    have h3 : ∑ i : ι, deg (tBA i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hdeg_cross' i hm (y₁ i).2 a₂.2
    have h4 : ∑ i : ι, deg (∑ j : ι, tBB i j) =
        -∑ i : ι, degB i ⟨(y₁ i).1 * (y₂ i).1,
          (show m₁ + m₂ = dB i by have := hdB i; omega) ▸
            SetLike.GradedMul.mul_mem (y₁ i).2 (y₂ i).2⟩ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.sum_eq_single i]
      · exact hdeg_diag i (by have := hdB i; omega) (y₁ i).2 (y₂ i).2
      · intro j _ hji
        exact hdeg_off i j hji.symm hm (y₁ i).2 (y₂ j).2
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2, h3, h4]; ring
  have hinjS : ∀ {m : ℕ} (hm : m + 1 ≤ d) (a : 𝒜₀ (m + 1)) (y : ∀ i, ℬ i m),
      θ a.1 + ∑ i : ι, ψ i (y i).1 = 0 → a = 0 ∧ ∀ i, y i = 0 := by
    intro m hm a y hEq
    by_cases htop : m + 1 = d
    · have hy0 : ∀ i, y i = 0 := by
        intro i
        have hmi : m = dB i + 1 := by have := hdB i; omega
        have hmem : (y i).1 ∈ ℬ i (dB i + 1) := hmi ▸ (y i).2
        rw [hvanB i, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      have ha0 : a = 0 := by
        have hθa : θ a.1 = 0 := by simpa [hy0] using hEq
        have h0 : poincarePairing 𝒜₀ d deg₀ (m + 1) hm a = 0 := by
          ext b
          simp only [poincarePairing_apply, LinearMap.zero_apply]
          rw [← hdeg_θ (Nat.add_sub_of_le hm) a.2 b.2]
          exact map_eq_zero_of_val_eq_zero deg (by change θ a.1 * θ b.1 = 0; rw [hθa, zero_mul])
        exact (hKP₀.1 (m + 1) hm).1 (h0.trans (map_zero _).symm)
      exact ⟨ha0, hy0⟩
    · have hm' : m + 1 < d := lt_of_le_of_ne hm htop
      let m₂ : ℕ := d - (m + 1) - 1
      have hsum : (m + 1) + (m₂ + 1) = d := by omega
      have ha0 : a = 0 := by
        have h0 : poincarePairing 𝒜₀ d deg₀ (m + 1) hm a = 0 := by
          ext b
          simp only [poincarePairing_apply, LinearMap.zero_apply]
          have hb : b.1 ∈ 𝒜₀ (m₂ + 1) := (show d - (m + 1) = m₂ + 1 by omega) ▸ b.2
          have hpair := hpair_SS hsum a y ⟨b.1, hb⟩ (fun _ ↦ 0)
          rw [map_eq_zero_of_val_eq_zero deg (by
              change (θ a.1 + ∑ i : ι, ψ i (y i).1) * (θ b.1 + ∑ i : ι, ψ i (0 : ℬ i m₂).1) = 0
              rw [hEq, zero_mul])] at hpair
          have hR : ∑ i : ι, degB i ⟨(y i).1 * (0 : ℬ i m₂).1,
              (show m + m₂ = dB i by have := hdB i; omega) ▸
                SetLike.GradedMul.mul_mem (y i).2 (0 : ℬ i m₂).2⟩ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ map_eq_zero_of_val_eq_zero (degB i) (mul_zero _)
          rw [hR, sub_zero] at hpair
          exact hpair.symm
        exact (hKP₀.1 (m + 1) hm).1 (h0.trans (map_zero _).symm)
      have hy0 : ∀ i, y i = 0 := by
        intro i
        have hmi : m ≤ dB i := by have := hdB i; omega
        have h0 : poincarePairing (ℬ i) (dB i) (degB i) m hmi (y i) = 0 := by
          ext w
          simp only [poincarePairing_apply, LinearMap.zero_apply]
          have hwm : dB i - m = m₂ := by have := hdB i; omega
          let y₂ : ∀ j, ℬ j m₂ := fun j ↦
            if hji : j = i then hji ▸ ⟨w.1, hwm ▸ w.2⟩ else 0
          have hpair := hpair_SS hsum a y 0 y₂
          rw [map_eq_zero_of_val_eq_zero deg (by
              change (θ a.1 + ∑ j : ι, ψ j (y j).1) *
                (θ (0 : 𝒜₀ (m₂ + 1)).1 + ∑ j : ι, ψ j (y₂ j).1) = 0
              rw [hEq, zero_mul])] at hpair
          have hA0 : deg₀ ⟨a.1 * (0 : 𝒜₀ (m₂ + 1)).1,
              hsum ▸ SetLike.GradedMul.mul_mem a.2 (0 : 𝒜₀ (m₂ + 1)).2⟩ = 0 :=
            map_eq_zero_of_val_eq_zero deg₀ (mul_zero _)
          have hsumB : (∑ j : ι, degB j ⟨(y j).1 * (y₂ j).1,
              (show m + m₂ = dB j by have := hdB j; omega) ▸
                SetLike.GradedMul.mul_mem (y j).2 (y₂ j).2⟩) =
              degB i ⟨(y i).1 * w.1, mul_mem_top_of_le (ℬ i) (dB i) hmi (y i).2 w.2⟩ := by
            rw [Finset.sum_eq_single i]
            · congr 1; apply Subtype.ext; simp [y₂]
            · intro j _ hji
              exact map_eq_zero_of_val_eq_zero (degB j) (by simp [y₂, hji])
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hA0, hsumB, zero_sub] at hpair
          linarith
        exact ((hKPB i).1 m hmi).1 (h0.trans (map_zero _).symm)
      exact ⟨ha0, hy0⟩
  have htop_span : ∀ z ∈ 𝒜 d, ∃ a ∈ 𝒜₀ d, z = θ a := by
    intro z hz
    cases d with
    | zero => exact hspan0 z hz
    | succ d' =>
      obtain ⟨a, ha, y, rfl⟩ := hspanS d' z hz
      refine ⟨a, ha, ?_⟩
      have hsum0 : ∑ i : ι, ψ i (y i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hdi : d' = dB i + 1 := by have := hdB i; omega
        have hmem : (y i).1 ∈ ℬ i (dB i + 1) := hdi ▸ (y i).2
        rw [hvanB i, Submodule.mem_bot] at hmem
        rw [hmem, map_zero]
      rw [hsum0, add_zero]
  have hPD : SatisfiesPoincareDuality 𝒜 d deg := by
    rw [satisfiesPoincareDuality_iff]
    intro k hk
    cases k with
    | zero =>
      constructor
      · intro x₁ x₂ hEq
        obtain ⟨a₁, ha₁, hx₁⟩ := hspan0 x₁.1 x₁.2
        obtain ⟨a₂, ha₂, hx₂⟩ := hspan0 x₂.1 x₂.2
        have h0 : poincarePairing 𝒜₀ d deg₀ 0 (Nat.zero_le d) ⟨a₁, ha₁⟩ =
            poincarePairing 𝒜₀ d deg₀ 0 (Nat.zero_le d) ⟨a₂, ha₂⟩ := by
          ext b
          have hb := LinearMap.congr_fun hEq ⟨θ b.1, hθ_mem b.2⟩
          simp only [poincarePairing_apply] at hb ⊢
          rw [← hdeg_θ (Nat.zero_add d) ha₁ b.2, ← hdeg_θ (Nat.zero_add d) ha₂ b.2]
          convert hb using 2 <;> (apply Subtype.ext; simp [hx₁, hx₂])
        have ha : (⟨a₁, ha₁⟩ : 𝒜₀ 0) = ⟨a₂, ha₂⟩ := (hKP₀.1 0 (Nat.zero_le d)).1 h0
        exact Subtype.ext (by rw [hx₁, hx₂]; exact congrArg θ (congrArg Subtype.val ha))
      · intro φ
        let ψ₀ : 𝒜₀ (d - 0) →ₗ[ℝ] ℝ :=
          { toFun := fun b ↦ φ ⟨θ b.1, hθ_mem b.2⟩
            map_add' := fun b₁ b₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact map_add θ _ _
            map_smul' := fun r b ↦ by
              rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; exact map_smul θ _ _ }
        obtain ⟨a, ha⟩ := (hKP₀.1 0 (Nat.zero_le d)).2 ψ₀
        refine ⟨⟨θ a.1, hθ_mem a.2⟩, ?_⟩
        ext z
        obtain ⟨b, hb, hz⟩ := htop_span z.1 z.2
        have h1 := LinearMap.congr_fun ha ⟨b, hb⟩
        simp only [poincarePairing_apply, ψ₀, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
        have hz' : z = ⟨θ b, hθ_mem hb⟩ := Subtype.ext hz
        rw [hz', ← h1]
        exact hdeg_θ (Nat.zero_add d) a.2 hb
    | succ m =>
      by_cases htop : m + 1 = d
      · constructor
        · intro x₁ x₂ hEq
          obtain ⟨a₁, ha₁, hx₁⟩ := htop_span x₁.1 (htop ▸ x₁.2)
          obtain ⟨a₂, ha₂, hx₂⟩ := htop_span x₂.1 (htop ▸ x₂.2)
          have h0 : poincarePairing 𝒜₀ d deg₀ (m + 1) hk ⟨a₁, htop.symm ▸ ha₁⟩ =
              poincarePairing 𝒜₀ d deg₀ (m + 1) hk ⟨a₂, htop.symm ▸ ha₂⟩ := by
            ext b
            have hb := LinearMap.congr_fun hEq ⟨θ b.1, hθ_mem b.2⟩
            simp only [poincarePairing_apply] at hb ⊢
            rw [← hdeg_θ (Nat.add_sub_of_le hk) (htop.symm ▸ ha₁) b.2,
              ← hdeg_θ (Nat.add_sub_of_le hk) (htop.symm ▸ ha₂) b.2]
            convert hb using 2 <;> (apply Subtype.ext; simp [hx₁, hx₂])
          have ha := (hKP₀.1 (m + 1) hk).1 h0
          exact Subtype.ext (by rw [hx₁, hx₂]; exact congrArg θ (congrArg Subtype.val ha))
        · intro φ
          let ψ₀ : 𝒜₀ (d - (m + 1)) →ₗ[ℝ] ℝ :=
            { toFun := fun b ↦ φ ⟨θ b.1, hθ_mem b.2⟩
              map_add' := fun b₁ b₂ ↦ by
                rw [← map_add]; congr 1; apply Subtype.ext; exact map_add θ _ _
              map_smul' := fun r b ↦ by
                rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
                exact map_smul θ _ _ }
          obtain ⟨a, ha⟩ := (hKP₀.1 (m + 1) hk).2 ψ₀
          refine ⟨⟨θ a.1, hθ_mem a.2⟩, ?_⟩
          ext z
          have hz0 : z.1 ∈ 𝒜 0 := (show d - (m + 1) = 0 by omega) ▸ z.2
          obtain ⟨b, hb, hz⟩ := hspan0 z.1 hz0
          have hb' : b ∈ 𝒜₀ (d - (m + 1)) := (show 0 = d - (m + 1) by omega) ▸ hb
          have h1 := LinearMap.congr_fun ha ⟨b, hb'⟩
          simp only [poincarePairing_apply, ψ₀, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
          have hz' : z = ⟨θ b, hθ_mem hb'⟩ := Subtype.ext hz
          rw [hz', ← h1]
          exact hdeg_θ (Nat.add_sub_of_le hk) a.2 hb'
      · have hlt : m + 1 < d := lt_of_le_of_ne hk htop
        let m₂ : ℕ := d - (m + 1) - 1
        have hsum : (m + 1) + (m₂ + 1) = d := by omega
        have hm2_eq : m₂ + 1 = d - (m + 1) := by omega
        constructor
        · intro x₁ x₂ hEq
          have hdiff : poincarePairing 𝒜 d deg (m + 1) hk (x₁ - x₂) = 0 := by
            rw [map_sub, hEq, sub_self]
          obtain ⟨a, ha, y, hxy⟩ := hspanS m (x₁ - x₂).1 (x₁ - x₂).2
          have ha0 : (⟨a, ha⟩ : 𝒜₀ (m + 1)) = 0 := by
            have h0 : poincarePairing 𝒜₀ d deg₀ (m + 1) hk ⟨a, ha⟩ = 0 := by
              ext b
              have hb := LinearMap.congr_fun hdiff ⟨θ b.1, hθ_mem b.2⟩
              simp only [poincarePairing_apply, LinearMap.zero_apply] at hb ⊢
              have hb' : b.1 ∈ 𝒜₀ (m₂ + 1) := hm2_eq.symm ▸ b.2
              have hpair := hpair_SS hsum ⟨a, ha⟩ y ⟨b.1, hb'⟩ (fun _ ↦ 0)
              rw [map_congr_val deg (y := ⟨(x₁ - x₂).1 * θ b.1,
                  mul_mem_top_of_le 𝒜 d hk (x₁ - x₂).2 (hθ_mem b.2)⟩) (by simp [hxy]),
                hb] at hpair
              have hR : ∑ i : ι, degB i ⟨(y i).1 * (0 : ℬ i m₂).1,
                  (show m + m₂ = dB i by have := hdB i; omega) ▸
                    SetLike.GradedMul.mul_mem (y i).2 (0 : ℬ i m₂).2⟩ = 0 :=
                Finset.sum_eq_zero fun i _ ↦ map_eq_zero_of_val_eq_zero (degB i) (mul_zero _)
              rw [hR, sub_zero] at hpair
              exact hpair.symm
            exact (hKP₀.1 (m + 1) hk).1 (h0.trans (map_zero _).symm)
          have hy0 : ∀ i, y i = 0 := by
            intro i
            have hmi : m ≤ dB i := by have := hdB i; omega
            have h0 : poincarePairing (ℬ i) (dB i) (degB i) m hmi (y i) = 0 := by
              ext w
              have hwm : dB i - m = m₂ := by have := hdB i; omega
              have hw := LinearMap.congr_fun hdiff ⟨ψ i w.1, hm2_eq ▸ hψ_mem i (hwm ▸ w.2)⟩
              simp only [poincarePairing_apply, LinearMap.zero_apply] at hw ⊢
              let y₂ : ∀ j, ℬ j m₂ := fun j ↦
                if hji : j = i then hji ▸ ⟨w.1, hwm ▸ w.2⟩ else 0
              have hpair := hpair_SS hsum ⟨a, ha⟩ y 0 y₂
              have hsum_y2 : (∑ j : ι, ψ j (y₂ j).1) = ψ i w.1 := by
                rw [Finset.sum_eq_single i]
                · simp [y₂]
                · intro j _ hji; simp [y₂, hji]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              rw [map_congr_val deg (y := ⟨(x₁ - x₂).1 * ψ i w.1,
                  mul_mem_top_of_le 𝒜 d hk (x₁ - x₂).2 (hm2_eq ▸ hψ_mem i (hwm ▸ w.2))⟩)
                  (by simp [hxy, hsum_y2]),
                hw] at hpair
              have hA0 : deg₀ ⟨a * (0 : 𝒜₀ (m₂ + 1)).1,
                  hsum ▸ SetLike.GradedMul.mul_mem ha (0 : 𝒜₀ (m₂ + 1)).2⟩ = 0 :=
                map_eq_zero_of_val_eq_zero deg₀ (mul_zero _)
              have hsumB : (∑ j : ι, degB j ⟨(y j).1 * (y₂ j).1,
                  (show m + m₂ = dB j by have := hdB j; omega) ▸
                    SetLike.GradedMul.mul_mem (y j).2 (y₂ j).2⟩) =
                  degB i ⟨(y i).1 * w.1, mul_mem_top_of_le (ℬ i) (dB i) hmi (y i).2 w.2⟩ := by
                rw [Finset.sum_eq_single i]
                · congr 1; apply Subtype.ext; simp [y₂]
                · intro j _ hji
                  exact map_eq_zero_of_val_eq_zero (degB j) (by simp [y₂, hji])
                · intro hi; exact absurd (Finset.mem_univ i) hi
              rw [hA0, hsumB, zero_sub] at hpair
              linarith
            exact ((hKPB i).1 m hmi).1 (h0.trans (map_zero _).symm)
          have hsub0 : x₁ - x₂ = 0 := Subtype.ext (by
            have ha' : a = 0 := congrArg Subtype.val ha0
            simpa [ha', hy0] using hxy)
          exact sub_eq_zero.mp hsub0
        · intro φ
          let φ₀ : 𝒜₀ (d - (m + 1)) →ₗ[ℝ] ℝ :=
            { toFun := fun b ↦ φ ⟨θ b.1, hθ_mem b.2⟩
              map_add' := fun b₁ b₂ ↦ by
                rw [← map_add]; congr 1; apply Subtype.ext; exact map_add θ _ _
              map_smul' := fun r b ↦ by
                rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
                exact map_smul θ _ _ }
          obtain ⟨a, ha⟩ := (hKP₀.1 (m + 1) hk).2 φ₀
          have hBex : ∀ i : ι, ∃ y : ℬ i m, ∀ w : ℬ i (dB i - m),
              degB i ⟨y.1 * w.1, mul_mem_top_of_le (ℬ i) (dB i) (by have := hdB i; omega)
                y.2 w.2⟩ = -φ ⟨ψ i w.1, by
                  have h1 : dB i - m + 1 = d - (m + 1) := by have := hdB i; omega
                  exact h1 ▸ hψ_mem i w.2⟩ := by
            intro i
            have hmi : m ≤ dB i := by have := hdB i; omega
            let φi : ℬ i (dB i - m) →ₗ[ℝ] ℝ :=
              { toFun := fun w ↦ -φ ⟨ψ i w.1, by
                  have h1 : dB i - m + 1 = d - (m + 1) := by have := hdB i; omega
                  exact h1 ▸ hψ_mem i w.2⟩
                map_add' := fun w₁ w₂ ↦ by
                  rw [← neg_add, ← map_add]; congr 2; apply Subtype.ext; exact map_add (ψ i) _ _
                map_smul' := fun r w ↦ by
                  rw [RingHom.id_apply, smul_neg, ← map_smul]; congr 2; apply Subtype.ext
                  exact map_smul (ψ i) _ _ }
            obtain ⟨yi, hyi⟩ := ((hKPB i).1 m hmi).2 φi
            exact ⟨yi, fun w ↦ LinearMap.congr_fun hyi w⟩
          choose y hy using hBex
          refine ⟨⟨θ a.1 + ∑ i : ι, ψ i (y i).1,
            (𝒜 (m + 1)).add_mem (hθ_mem a.2)
              (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y i).2)⟩, ?_⟩
          ext z
          obtain ⟨b, hb, w, hz⟩ := hspanS m₂ z.1 (hm2_eq.symm ▸ z.2)
          have hpair := hpair_SS hsum a y ⟨b, hb⟩ w
          have hA : deg₀ ⟨a.1 * b, hsum ▸ SetLike.GradedMul.mul_mem a.2 hb⟩ =
              φ ⟨θ b, hm2_eq ▸ hθ_mem hb⟩ := by
            have := LinearMap.congr_fun ha ⟨b, hm2_eq ▸ hb⟩
            simpa [φ₀] using this
          have hBsum : (∑ i : ι, degB i ⟨(y i).1 * (w i).1,
              (show m + m₂ = dB i by have := hdB i; omega) ▸
                SetLike.GradedMul.mul_mem (y i).2 (w i).2⟩) =
              -∑ i : ι, φ ⟨ψ i (w i).1, hm2_eq ▸ hψ_mem i (w i).2⟩ := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hwm : m₂ = dB i - m := by have := hdB i; omega
            have h1 := hy i ⟨(w i).1, hwm ▸ (w i).2⟩
            convert h1 using 1
          have hφz : φ z = φ ⟨θ b, hm2_eq ▸ hθ_mem hb⟩ +
              ∑ i : ι, φ ⟨ψ i (w i).1, hm2_eq ▸ hψ_mem i (w i).2⟩ := by
            rw [← map_sum, ← map_add]
            congr 1; apply Subtype.ext
            simp only [Submodule.coe_add, Submodule.coe_sum, hz]
          simp only [poincarePairing_apply]
          rw [map_congr_val deg (y := ⟨(θ a.1 + ∑ i : ι, ψ i (y i).1) *
              (θ b + ∑ i : ι, ψ i (w i).1),
            hsum ▸ SetLike.GradedMul.mul_mem
              ((𝒜 (m + 1)).add_mem (hθ_mem a.2) (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y i).2))
              ((𝒜 (m₂ + 1)).add_mem (hθ_mem hb) (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (w i).2))⟩)
              (by simp [hz]),
            hpair, hA, hBsum, hφz]
          ring
  have hHL : SatisfiesHardLefschetz 𝒜 d hℓ := by
    rw [satisfiesHardLefschetz_iff]
    intro k hk
    cases k with
    | zero =>
      constructor
      · intro x₁ x₂ hEq
        obtain ⟨a₁, ha₁, hx₁⟩ := hspan0 x₁.1 x₁.2
        obtain ⟨a₂, ha₂, hx₂⟩ := hspan0 x₂.1 x₂.2
        have hval : θ (ℓ₀ ^ d * a₁ - ℓ₀ ^ d * a₂) = 0 := by
          have h1 := congrArg Subtype.val hEq
          simp only [coe_lefschetzMap_apply, Nat.mul_zero, Nat.sub_zero] at h1
          rw [hx₁, hx₂, hθ_pow, hθ_pow] at h1
          rw [map_sub, h1, sub_self]
        have hdiff : ℓ₀ ^ d * a₁ = ℓ₀ ^ d * a₂ := by
          have hm : ℓ₀ ^ d * a₁ - ℓ₀ ^ d * a₂ ∈ 𝒜₀ d :=
            (𝒜₀ d).sub_mem (pow_sub_two_mul_mem 𝒜₀ d hℓ₀ hk ha₁)
              (pow_sub_two_mul_mem 𝒜₀ d hℓ₀ hk ha₂)
          have h0 : poincarePairing 𝒜₀ d deg₀ d le_rfl ⟨ℓ₀ ^ d * a₁ - ℓ₀ ^ d * a₂, hm⟩ = 0 := by
            ext b
            simp only [poincarePairing_apply, LinearMap.zero_apply]
            rw [← hdeg_θ (Nat.add_sub_of_le le_rfl) hm b.2]
            exact map_eq_zero_of_val_eq_zero deg
              (by change θ (ℓ₀ ^ d * a₁ - ℓ₀ ^ d * a₂) * θ b.1 = 0; rw [hval, zero_mul])
          have hsub := (hKP₀.1 d le_rfl).1 (h0.trans (map_zero _).symm)
          exact sub_eq_zero.mp (congrArg Subtype.val hsub)
        have ha : (⟨a₁, ha₁⟩ : 𝒜₀ 0) = ⟨a₂, ha₂⟩ :=
          (hKP₀.2.1 0 hk).1 (Subtype.ext (by simpa using hdiff))
        exact Subtype.ext (by rw [hx₁, hx₂]; exact congrArg θ (congrArg Subtype.val ha))
      · intro z
        obtain ⟨b, hb, hz⟩ := htop_span z.1 z.2
        obtain ⟨a, ha⟩ := (hKP₀.2.1 0 hk).2 ⟨b, hb⟩
        refine ⟨⟨θ a.1, hθ_mem a.2⟩, Subtype.ext ?_⟩
        simp only [coe_lefschetzMap_apply, Nat.mul_zero, Nat.sub_zero, hθ_pow, hz]
        exact congrArg θ (by simpa using congrArg Subtype.val ha)
    | succ m =>
      let m₂ : ℕ := d - (m + 1) - 1
      have hm2_eq : m₂ + 1 = d - (m + 1) := by omega
      constructor
      · intro x₁ x₂ hEq
        have hdiff : lefschetzMap 𝒜 d hℓ (m + 1) hk (x₁ - x₂) = 0 := by
          rw [map_sub, hEq, sub_self]
        obtain ⟨a, ha, y, hxy⟩ := hspanS m (x₁ - x₂).1 (x₁ - x₂).2
        have hval : θ (ℓ₀ ^ (d - 2 * (m + 1)) * a) +
            ∑ i : ι, ψ i (ℓB i ^ (d - 2 * (m + 1)) * (y i).1) = 0 := by
          have h1 := congrArg Subtype.val hdiff
          simp only [coe_lefschetzMap_apply, Submodule.coe_zero] at h1
          rw [hxy, mul_add, Finset.mul_sum, hθ_pow] at h1
          have h2 : ∑ i : ι, ℓ ^ (d - 2 * (m + 1)) * ψ i (y i).1 =
              ∑ i : ι, ψ i (ℓB i ^ (d - 2 * (m + 1)) * (y i).1) :=
            Finset.sum_congr rfl fun i _ ↦ hψ_pow i _ _
          rwa [h2] at h1
        have hmemA : ℓ₀ ^ (d - 2 * (m + 1)) * a ∈ 𝒜₀ (m₂ + 1) :=
          hm2_eq.symm ▸ pow_sub_two_mul_mem 𝒜₀ d hℓ₀ hk ha
        have hmemB : ∀ i, ℓB i ^ (d - 2 * (m + 1)) * (y i).1 ∈ ℬ i m₂ := fun i ↦ by
          have heq1 : d - 2 * (m + 1) = dB i - 2 * m := by have := hdB i; omega
          have heq2 : dB i - m = m₂ := by have := hdB i; omega
          rw [heq1, ← heq2]
          exact pow_sub_two_mul_mem (ℬ i) (dB i) (hℓB i) (by have := hdB i; omega) (y i).2
        obtain ⟨haL, hyL⟩ := hinjS (show m₂ + 1 ≤ d by omega) ⟨_, hmemA⟩
          (fun i ↦ ⟨_, hmemB i⟩) hval
        have ha0 : (⟨a, ha⟩ : 𝒜₀ (m + 1)) = 0 :=
          (hKP₀.2.1 (m + 1) hk).1 (Subtype.ext (by
            simpa [coe_lefschetzMap_apply] using congrArg Subtype.val haL))
        have hy0 : ∀ i, y i = 0 := fun i ↦ by
          have hmi : 2 * m ≤ dB i := by have := hdB i; omega
          have heq1 : dB i - 2 * m = d - 2 * (m + 1) := by have := hdB i; omega
          exact ((hKPB i).2.1 m hmi).1 (Subtype.ext (by
            simpa [coe_lefschetzMap_apply, heq1] using congrArg Subtype.val (hyL i)))
        have hsub0 : x₁ - x₂ = 0 := Subtype.ext (by
          have ha' : a = 0 := congrArg Subtype.val ha0
          simpa [ha', hy0] using hxy)
        exact sub_eq_zero.mp hsub0
      · intro z
        obtain ⟨b, hb, w, hz⟩ := hspanS m₂ z.1 (hm2_eq.symm ▸ z.2)
        obtain ⟨a, ha⟩ := (hKP₀.2.1 (m + 1) hk).2 ⟨b, hm2_eq ▸ hb⟩
        have hBex : ∀ i : ι, ∃ y : ℬ i m, ℓB i ^ (d - 2 * (m + 1)) * y.1 = (w i).1 := fun i ↦ by
          have hmi : 2 * m ≤ dB i := by have := hdB i; omega
          have heq1 : dB i - 2 * m = d - 2 * (m + 1) := by have := hdB i; omega
          have heq2 : m₂ = dB i - m := by have := hdB i; omega
          obtain ⟨yi, hyi⟩ := ((hKPB i).2.1 m hmi).2 ⟨(w i).1, heq2 ▸ (w i).2⟩
          exact ⟨yi, by simpa [coe_lefschetzMap_apply, heq1] using congrArg Subtype.val hyi⟩
        choose y hy using hBex
        refine ⟨⟨θ a.1 + ∑ i : ι, ψ i (y i).1,
          (𝒜 (m + 1)).add_mem (hθ_mem a.2)
            (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y i).2)⟩, Subtype.ext ?_⟩
        rw [coe_lefschetzMap_apply, mul_add, Finset.mul_sum, hθ_pow, hz]
        congr 1
        · exact congrArg θ (by simpa [coe_lefschetzMap_apply] using congrArg Subtype.val ha)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hψ_pow, hy i]
  have hHR : SatisfiesHodgeRiemann 𝒜 d deg hℓ := by
    rw [satisfiesHodgeRiemann_iff]
    intro k hk x hxP hxne
    cases k with
    | zero =>
      obtain ⟨a, ha, hx⟩ := hspan0 x.1 x.2
      have hane : (⟨a, ha⟩ : 𝒜₀ 0) ≠ 0 := fun h ↦ hxne (Subtype.ext (by
        have ha' : a = 0 := congrArg Subtype.val h
        rw [hx, ha', map_zero]; rfl))
      have haP : (⟨a, ha⟩ : 𝒜₀ 0) ∈ kahlerPrimitive 𝒜₀ d ℓ₀ 0 := by
        rw [kahlerPrimitive_zero_eq_top 𝒜₀ d hvan₀ hℓ₀]; trivial
      have hpos := hKP₀.2.2 0 hk ⟨a, ha⟩ haP hane
      have hval : lefschetzBilin 𝒜 d deg hℓ 0 hk x x =
          lefschetzBilin 𝒜₀ d deg₀ hℓ₀ 0 hk ⟨a, ha⟩ ⟨a, ha⟩ := by
        simp only [lefschetzBilin_apply, Nat.mul_zero, Nat.sub_zero]
        have h1 := hdeg_θ (Nat.add_zero d) (pow_sub_two_mul_mem 𝒜₀ d hℓ₀ hk ha) ha
        rw [map_congr_val deg (y := ⟨θ (ℓ₀ ^ (d - 2 * 0) * a) * θ a,
            (Nat.add_zero d) ▸ SetLike.GradedMul.mul_mem
              (hθ_mem (pow_sub_two_mul_mem 𝒜₀ d hℓ₀ hk ha)) (hθ_mem ha)⟩)
            (by dsimp only; rw [hx, ← mul_assoc, hθ_pow, Nat.mul_zero, Nat.sub_zero]),
          h1]
        exact map_congr_val deg₀ (by simp [mul_assoc])
      rwa [hval]
    | succ m =>
      obtain ⟨a, ha, y, hx⟩ := hspanS m x.1 x.2
      let r : ℕ := d - 2 * (m + 1)
      let m₂ : ℕ := d - (m + 1) - 1
      have hsum : (m + 1) + (m₂ + 1) = d := by omega
      have hm2_eq : m₂ + 1 = d - (m + 1) := by omega
      have hprim_eq : θ (ℓ₀ ^ (r + 1) * a) + ∑ i : ι, ψ i (ℓB i ^ (r + 1) * (y i).1) = 0 := by
        rw [mem_kahlerPrimitive_iff] at hxP
        have h1 : ℓ ^ (r + 1) * (θ a + ∑ i : ι, ψ i (y i).1) = 0 := by simpa [r, hx] using hxP
        rw [mul_add, Finset.mul_sum, hθ_pow] at h1
        have h2 : ∑ i : ι, ℓ ^ (r + 1) * ψ i (y i).1 =
            ∑ i : ι, ψ i (ℓB i ^ (r + 1) * (y i).1) :=
          Finset.sum_congr rfl fun i _ ↦ hψ_pow i _ _
        rwa [h2] at h1
      have hmemA1 : ℓ₀ ^ (r + 1) * a ∈ 𝒜₀ (d - m) := by
        have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜₀ hℓ₀ (r + 1)) ha
        rwa [show r + 1 + (m + 1) = d - m by omega] at h1
      have hmemB1 : ∀ i, ℓB i ^ (r + 1) * (y i).1 ∈ ℬ i (d - m - 1) := fun i ↦ by
        have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one (ℬ i) (hℓB i) (r + 1)) (y i).2
        rwa [show r + 1 + m = d - m - 1 by omega] at h1
      have hdm : (d - m - 1) + 1 = d - m := by omega
      obtain ⟨haP0, hyP0⟩ := hinjS (show (d - m - 1) + 1 ≤ d by omega) ⟨_, hdm.symm ▸ hmemA1⟩
        (fun i ↦ ⟨_, hmemB1 i⟩) hprim_eq
      have haP : (⟨a, ha⟩ : 𝒜₀ (m + 1)) ∈ kahlerPrimitive 𝒜₀ d ℓ₀ (m + 1) := by
        rw [mem_kahlerPrimitive_iff]
        exact congrArg Subtype.val haP0
      have hyP : ∀ i, y i ∈ kahlerPrimitive (ℬ i) (dB i) (ℓB i) m := fun i ↦ by
        rw [mem_kahlerPrimitive_iff]
        have heq1 : dB i - 2 * m + 1 = r + 1 := by have := hdB i; omega
        rw [heq1]
        exact congrArg Subtype.val (hyP0 i)
      have hprod_eq : ℓ ^ r * (x.1 * x.1) =
          (θ a + ∑ i : ι, ψ i (y i).1) * (θ (ℓ₀ ^ r * a) + ∑ i : ι, ψ i (ℓB i ^ r * (y i).1)) := by
        have h1 : ℓ ^ r * x.1 = θ (ℓ₀ ^ r * a) + ∑ i : ι, ψ i (ℓB i ^ r * (y i).1) := by
          rw [hx, mul_add, Finset.mul_sum, hθ_pow]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hψ_pow i _ _
        calc ℓ ^ r * (x.1 * x.1) = x.1 * (ℓ ^ r * x.1) := by ring
          _ = _ := by rw [h1, hx]
      have hmemA : ℓ₀ ^ r * a ∈ 𝒜₀ (m₂ + 1) :=
        hm2_eq.symm ▸ pow_sub_two_mul_mem 𝒜₀ d hℓ₀ hk ha
      have hmemB : ∀ i, ℓB i ^ r * (y i).1 ∈ ℬ i m₂ := fun i ↦ by
        have heq1 : r = dB i - 2 * m := by have := hdB i; omega
        have heq2 : dB i - m = m₂ := by have := hdB i; omega
        rw [heq1, ← heq2]
        exact pow_sub_two_mul_mem (ℬ i) (dB i) (hℓB i) (by have := hdB i; omega) (y i).2
      have hpair := hpair_SS hsum ⟨a, ha⟩ y ⟨_, hmemA⟩ (fun i ↦ ⟨_, hmemB i⟩)
      have hQeq : (-1 : ℝ) ^ (m + 1) * lefschetzBilin 𝒜 d deg hℓ (m + 1) hk x x =
          (-1 : ℝ) ^ (m + 1) * lefschetzBilin 𝒜₀ d deg₀ hℓ₀ (m + 1) hk ⟨a, ha⟩ ⟨a, ha⟩ +
            ∑ i : ι, (-1 : ℝ) ^ m *
              lefschetzBilin (ℬ i) (dB i) (degB i) (hℓB i) m (by have := hdB i; omega)
                (y i) (y i) := by
        have hL : lefschetzBilin 𝒜 d deg hℓ (m + 1) hk x x =
            deg ⟨(θ a + ∑ i : ι, ψ i (y i).1) *
              (θ (ℓ₀ ^ r * a) + ∑ i : ι, ψ i (ℓB i ^ r * (y i).1)),
              hsum ▸ SetLike.GradedMul.mul_mem
                ((𝒜 (m + 1)).add_mem (hθ_mem ha) (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (y i).2))
                ((𝒜 (m₂ + 1)).add_mem (hθ_mem hmemA)
                  (Submodule.sum_mem _ fun i _ ↦ hψ_mem i (hmemB i)))⟩ :=
          map_congr_val deg hprod_eq
        have hRA : deg₀ ⟨a * (ℓ₀ ^ r * a), hsum ▸ SetLike.GradedMul.mul_mem ha hmemA⟩ =
            lefschetzBilin 𝒜₀ d deg₀ hℓ₀ (m + 1) hk ⟨a, ha⟩ ⟨a, ha⟩ := by
          simp only [lefschetzBilin_apply]
          congr 1; apply Subtype.ext; change a * (ℓ₀ ^ r * a) = ℓ₀ ^ r * (a * a); ring
        have hRB : ∀ i, degB i ⟨(y i).1 * (ℓB i ^ r * (y i).1),
              (show m + m₂ = dB i by have := hdB i; omega) ▸
                SetLike.GradedMul.mul_mem (y i).2 (hmemB i)⟩ =
            lefschetzBilin (ℬ i) (dB i) (degB i) (hℓB i) m (by have := hdB i; omega)
              (y i) (y i) := fun i ↦ by
          simp only [lefschetzBilin_apply]
          congr 1; apply Subtype.ext
          have heq1 : r = dB i - 2 * m := by have := hdB i; omega
          change (y i).1 * (ℓB i ^ r * (y i).1) = ℓB i ^ (dB i - 2 * m) * ((y i).1 * (y i).1)
          rw [heq1]; ring
        rw [hL, hpair, hRA, Finset.sum_congr rfl fun i _ ↦ hRB i, mul_sub, Finset.mul_sum]
        have hpow : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpow]; ring
      rw [hQeq]
      have hA_nn : 0 ≤ (-1 : ℝ) ^ (m + 1) *
          lefschetzBilin 𝒜₀ d deg₀ hℓ₀ (m + 1) hk ⟨a, ha⟩ ⟨a, ha⟩ := by
        by_cases ha0 : (⟨a, ha⟩ : 𝒜₀ (m + 1)) = 0
        · rw [ha0]; simp
        · exact (hKP₀.2.2 (m + 1) hk ⟨a, ha⟩ haP ha0).le
      have hB_nn : ∀ i, 0 ≤ (-1 : ℝ) ^ m *
          lefschetzBilin (ℬ i) (dB i) (degB i) (hℓB i) m (by have := hdB i; omega)
            (y i) (y i) := fun i ↦ by
        by_cases hy0 : y i = 0
        · rw [hy0]; simp
        · exact ((hKPB i).2.2 m (by have := hdB i; omega) (y i) (hyP i) hy0).le
      by_cases ha0 : (⟨a, ha⟩ : 𝒜₀ (m + 1)) = 0
      · have hex : ∃ i, y i ≠ 0 := by
          by_contra hall
          push Not at hall
          have ha' : a = 0 := congrArg Subtype.val ha0
          exact hxne (Subtype.ext (by simpa [ha', hall] using hx))
        obtain ⟨i₀, hi₀⟩ := hex
        have hB_pos : 0 < ∑ i : ι, (-1 : ℝ) ^ m *
            lefschetzBilin (ℬ i) (dB i) (degB i) (hℓB i) m (by have := hdB i; omega)
              (y i) (y i) :=
          Finset.sum_pos' (fun i _ ↦ hB_nn i)
            ⟨i₀, Finset.mem_univ i₀,
              (hKPB i₀).2.2 m (by have := hdB i₀; omega) (y i₀) (hyP i₀) hi₀⟩
        linarith
      · have hA_pos : 0 < (-1 : ℝ) ^ (m + 1) *
            lefschetzBilin 𝒜₀ d deg₀ hℓ₀ (m + 1) hk ⟨a, ha⟩ ⟨a, ha⟩ :=
          hKP₀.2.2 (m + 1) hk ⟨a, ha⟩ haP ha0
        have hB_sum_nn : 0 ≤ ∑ i : ι, (-1 : ℝ) ^ m *
            lefschetzBilin (ℬ i) (dB i) (degB i) (hℓB i) m (by have := hdB i; omega)
              (y i) (y i) :=
          Finset.sum_nonneg fun i _ ↦ hB_nn i
        linarith
  exact ⟨hPD, hHL, hHR⟩

end OrthoDecomp

end GradedAlgebra
