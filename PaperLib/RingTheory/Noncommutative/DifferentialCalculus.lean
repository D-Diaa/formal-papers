module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Submodule.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# Differential Calculi, Integral Forms, Divergences, and Curvature

This module formalizes non-negatively `ℤ`-graded differential calculi over associative `k`-algebras
built on `TauCeti.IsDGAlgebra`, density modules, connectedness, finite dimension, volume forms,
integral forms `ℐ_m A = Hom_A(𝒜 m, A)`, divergences (hom-connections), higher-degree extensions
satisfying Brzeziński's Leibniz rule, curvature, and flatness.

## Main declarations

- `DifferentialCalculus.densitySubmodule`, `DifferentialCalculus.rightDensitySubmodule`,
  `DifferentialCalculus.IsDifferentialCalculus`,
  `DifferentialCalculus.densitySubmodule_eq_rightDensitySubmodule`,
  `DifferentialCalculus.IsConnected`, `DifferentialCalculus.HasDimension`,
  `DifferentialCalculus.IsVolumeForm`, `DifferentialCalculus.piVolume`,
  `DifferentialCalculus.nuVolume`.
- `DifferentialCalculus.IntegralForm`, `DifferentialCalculus.IntegralForm.leftMul`,
  `DifferentialCalculus.IntegralForm.rightMul`, `DifferentialCalculus.IntegralForm.wedgeAct`,
  `DifferentialCalculus.IntegralForm.castEquiv`, `DifferentialCalculus.IntegralForm.zeroEquiv`.
- `DifferentialCalculus.Divergence`, `DifferentialCalculus.Divergence.higherDivergence`,
  `DifferentialCalculus.Divergence.higherDivergence_wedgeAct`,
  `DifferentialCalculus.Divergence.curvature`, `DifferentialCalculus.Divergence.IsFlat`,
  `DifferentialCalculus.Divergence.higherDivergence_comp_eq_zero`.
-/

public section

namespace DifferentialCalculus

universe u v w

/-! ### Differential calculi, density, connectedness, dimension, and volume forms -/

section Calculi

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {Ω : Type w} [Ring Ω] [Algebra k Ω]

/-- Left `A`-module span `A · dA ∧ ⋯ ∧ dA` of degree-`n` words in a calculus `(ι, Ω, d)`. -/
def densitySubmodule (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) (n : ℕ) : Submodule k Ω :=
  Submodule.span k { x : Ω | ∃ (a : A) (b : Fin n → A),
    x = ι a * (List.ofFn fun i ↦ d (ι (b i))).prod }

/-- Right `A`-module span `dA ∧ ⋯ ∧ dA · A` of degree-`n` words in a calculus `(ι, Ω, d)`. -/
def rightDensitySubmodule (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) (n : ℕ) : Submodule k Ω :=
  Submodule.span k { x : Ω | ∃ (b : Fin n → A) (a : A),
    x = (List.ofFn fun i ↦ d (ι (b i))).prod * ι a }

theorem densitySubmodule_def (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) (n : ℕ) :
    densitySubmodule ι d n = Submodule.span k { x : Ω | ∃ (a : A) (b : Fin n → A),
      x = ι a * (List.ofFn fun i ↦ d (ι (b i))).prod } := by
  rfl

theorem rightDensitySubmodule_def (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) (n : ℕ) :
    rightDensitySubmodule ι d n = Submodule.span k { x : Ω | ∃ (b : Fin n → A) (a : A),
      x = (List.ofFn fun i ↦ d (ι (b i))).prod * ι a } := by
  rfl

/-- A differential calculus over a `k`-algebra `A` is a non-negatively `ℤ`-graded differential
graded `k`-algebra `(Ω, 𝒜, d)` with `𝒜 0 ≅ A` via `ι` satisfying the density condition
`𝒜 n = A · (dA)^n`. -/
structure IsDifferentialCalculus (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω)
    [GradedAlgebra 𝒜] (d : Ω →ₗ[k] Ω) : Prop where
  /-- Underlying `TauCeti.IsDGAlgebra` structure. -/
  toIsDGAlgebra : TauCeti.IsDGAlgebra 𝒜 d
  /-- Non-negativity of the grading. -/
  neg_eq_bot : ∀ p : ℤ, p < 0 → 𝒜 p = ⊥
  /-- Degree-zero identification embeds `A` injectively into `Ω`. -/
  ι_injective : Function.Injective ι
  /-- Image of `ι` equals the degree-zero piece `𝒜 0`. -/
  range_ι_eq_degZero : Set.range ι = (𝒜 0 : Set Ω)
  /-- Density condition `𝒜 n = A · dA ∧ ⋯ ∧ dA`. -/
  dense : ∀ n : ℕ, 𝒜 n = densitySubmodule ι d n

theorem ι_mem_degZero {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) (a : A) : ι a ∈ 𝒜 0 := by
  change ι a ∈ (𝒜 0 : Set Ω)
  rw [← h.range_ι_eq_degZero]
  exact ⟨a, rfl⟩

theorem exists_ι_eq_of_mem_degZero {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d)
    {x : Ω} (hx : x ∈ 𝒜 0) : ∃ a : A, ι a = x := by
  have hx' : x ∈ (𝒜 0 : Set Ω) := hx
  rw [← h.range_ι_eq_degZero] at hx'
  exact hx'

theorem d_ι_mem_degOne {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) (a : A) : d (ι a) ∈ 𝒜 1 := by
  simpa using h.toIsDGAlgebra.map_mem (ι_mem_degZero h a)

private lemma d_mul_mem_density {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (x : A) {y : Ω}
    (hy : y ∈ densitySubmodule ι d n) : d (ι x) * y ∈ densitySubmodule ι d (n + 1) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨a, b, rfl⟩
    have hleib : d (ι x) * ι a = d (ι (x * a)) - ι x * d (ι a) := by
      have hl := h.toIsDGAlgebra.leibniz (ι_mem_degZero h x) (ι a)
      simp only [Int.negOnePow_zero, one_smul] at hl
      rw [← map_mul ι] at hl
      exact eq_sub_of_add_eq hl.symm
    rw [← mul_assoc, hleib, sub_mul]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.subset_span ⟨1, Fin.cons (x * a) b, ?_⟩
      simp [List.ofFn_succ]
    · refine Submodule.subset_span ⟨x, Fin.cons a b, ?_⟩
      simp [List.ofFn_succ, mul_assoc]
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul r y₁ _ h₁ => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r h₁

private lemma word_mul_ι_mem_density {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) :
    ∀ (n : ℕ) (b : Fin n → A) (c : A),
      (List.ofFn fun i ↦ d (ι (b i))).prod * ι c ∈ densitySubmodule ι d n
  | 0, _, c => by
    simp only [List.ofFn_zero, List.prod_nil, one_mul]
    exact Submodule.subset_span ⟨c, Fin.elim0, by simp⟩
  | n + 1, b, c => by
    rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    exact d_mul_mem_density h (b 0) (word_mul_ι_mem_density h n (Fin.tail b) c)

private lemma d_mul_mem_rightDensity {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (_h : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (x : A) {y : Ω}
    (hy : y ∈ rightDensitySubmodule ι d n) :
    d (ι x) * y ∈ rightDensitySubmodule ι d (n + 1) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨b, c, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons x b, c, ?_⟩
    simp [List.ofFn_succ, mul_assoc]
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul r y₁ _ h₁ => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r h₁

private lemma ι_mul_word_mem_rightDensity {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) :
    ∀ (n : ℕ) (a : A) (b : Fin n → A),
      ι a * (List.ofFn fun i ↦ d (ι (b i))).prod ∈ rightDensitySubmodule ι d n
  | 0, a, _ => by
    simp only [List.ofFn_zero, List.prod_nil, mul_one]
    exact Submodule.subset_span ⟨Fin.elim0, a, by simp⟩
  | n + 1, a, b => by
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have hleib : ι a * d (ι (b 0)) = d (ι (a * b 0)) - d (ι a) * ι (b 0) := by
      have hl := h.toIsDGAlgebra.leibniz (ι_mem_degZero h a) (ι (b 0))
      simp only [Int.negOnePow_zero, one_smul] at hl
      rw [← map_mul ι] at hl
      exact eq_sub_of_add_eq' hl.symm
    rw [hleib, sub_mul]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.subset_span ⟨Fin.cons (a * b 0) (Fin.tail b), 1, ?_⟩
      simp [List.ofFn_succ, Fin.tail]
    · rw [mul_assoc]
      exact d_mul_mem_rightDensity h a (ι_mul_word_mem_rightDensity h n (b 0) (Fin.tail b))

/-- Density on the left `A · (dA)^n` agrees with density on the right `(dA)^n · A`. -/
theorem densitySubmodule_eq_rightDensitySubmodule {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) (n : ℕ) :
    densitySubmodule ι d n = rightDensitySubmodule ι d n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨a, b, rfl⟩
    exact ι_mul_word_mem_rightDensity h n a b
  · rintro _ ⟨b, a, rfl⟩
    exact word_mul_ι_mem_density h n b a

/-- A differential calculus is connected if `ker (d|_{𝒜 0}) = algebraMap k A`. -/
def IsConnected (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) : Prop :=
  ∀ a : A, d (ι a) = 0 ↔ a ∈ Set.range (algebraMap k A)

theorem isConnected_def (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) :
    IsConnected ι d ↔ ∀ a : A, d (ι a) = 0 ↔ a ∈ Set.range (algebraMap k A) := by
  rfl

/-- Characterization of connectedness via `ker (d ∘ ι) ⊆ range (algebraMap k A)`. -/
theorem isConnected_iff_ker_subset {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) :
    IsConnected ι d ↔ ∀ a : A, d (ι a) = 0 → ∃ c : k, algebraMap k A c = a := by
  refine ⟨fun hc a ha ↦ (hc a).mp ha, fun hc a ↦ ⟨hc a, ?_⟩⟩
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes]
  exact h.toIsDGAlgebra.map_algebraMap c

/-- A differential calculus has dimension `n` if `𝒜 n ≠ ⊥` and `𝒜 m = ⊥` for all `m > n`. -/
structure HasDimension (𝒜 : ℤ → Submodule k Ω) (n : ℕ) : Prop where
  /-- Top degree `n` is nontrivial. -/
  ne_bot : 𝒜 n ≠ ⊥
  /-- All higher degrees vanish. -/
  vanish : ∀ m : ℕ, n < m → 𝒜 m = ⊥

/-- An element `ω ∈ 𝒜 n` is a volume form if it freely generates `𝒜 n` as both a right and a
left `A`-module. -/
structure IsVolumeForm (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω) (n : ℕ) (ω : Ω) : Prop where
  /-- Degree-`n` membership of `ω`. -/
  mem : ω ∈ 𝒜 n
  /-- Every `η ∈ 𝒜 n` is uniquely `ω * ι a`. -/
  right_free : ∀ η ∈ 𝒜 n, ∃! a : A, η = ω * ι a
  /-- Every `η ∈ 𝒜 n` is uniquely `ι b * ω`. -/
  left_free : ∀ η ∈ 𝒜 n, ∃! b : A, η = ι b * ω

/-- Canonical right `A`-linear isomorphism `π_ω : 𝒜 n → A` sending `ω * ι a ↦ a`. -/
noncomputable def piVolume {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (η : 𝒜 n) : A :=
  Classical.choose (hω.right_free η.1 η.2).exists

theorem mul_ι_piVolume {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (η : 𝒜 n) :
    ω * ι (piVolume hω η) = η.1 :=
  (Classical.choose_spec (hω.right_free η.1 η.2).exists).symm

theorem piVolume_eq_of_eq {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {η : 𝒜 n} {a : A} (ha : η.1 = ω * ι a) :
    piVolume hω η = a :=
  (hω.right_free η.1 η.2).unique (mul_ι_piVolume hω η).symm ha

theorem piVolume_mul_ι {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (a : A) :
    piVolume hω ⟨ω * ι a, by
      simpa only [add_zero] using SetLike.mul_mem_graded hω.mem (ι_mem_degZero h a)⟩ = a :=
  piVolume_eq_of_eq hω rfl

@[simp]
theorem piVolume_zero {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) : piVolume hω 0 = 0 :=
  piVolume_eq_of_eq hω (by simp)

theorem piVolume_add {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (η₁ η₂ : 𝒜 n) :
    piVolume hω (η₁ + η₂) = piVolume hω η₁ + piVolume hω η₂ := by
  refine piVolume_eq_of_eq hω ?_
  simp only [Submodule.coe_add, map_add, mul_add, mul_ι_piVolume]

theorem piVolume_smul {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (c : k) (η : 𝒜 n) :
    piVolume hω (c • η) = c • piVolume hω η := by
  refine piVolume_eq_of_eq hω ?_
  rw [SetLike.val_smul, map_smul, Algebra.mul_smul_comm, mul_ι_piVolume]

theorem piVolume_mul_right {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (η : 𝒜 n) (a : A) (hmem : η.1 * ι a ∈ 𝒜 n) :
    piVolume hω ⟨η.1 * ι a, hmem⟩ = piVolume hω η * a :=
  piVolume_eq_of_eq hω (by rw [map_mul, ← mul_assoc, mul_ι_piVolume])

theorem piVolume_injective {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) : Function.Injective (piVolume hω) := by
  intro η₁ η₂ hEq
  ext
  rw [← mul_ι_piVolume hω η₁, ← mul_ι_piVolume hω η₂, hEq]

/-- The `k`-algebra automorphism `ν_ω : A ≃ₐ[k] A` determined by `ι a * ω = ω * ι (ν_ω a)`. -/
noncomputable def nuVolume {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) : A ≃ₐ[k] A where
  toFun a := piVolume hω ⟨ι a * ω, by
    simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h a) hω.mem⟩
  invFun b := Classical.choose (hω.left_free (ω * ι b) (by
    simpa only [add_zero] using SetLike.mul_mem_graded hω.mem (ι_mem_degZero h b))).exists
  left_inv a := by
    have hmem : ι a * ω ∈ 𝒜 n := by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h a) hω.mem
    have hmem' : ω * ι (piVolume hω ⟨ι a * ω, hmem⟩) ∈ 𝒜 n := by
      simpa only [add_zero] using SetLike.mul_mem_graded hω.mem
        (ι_mem_degZero h (piVolume hω ⟨ι a * ω, hmem⟩))
    have hspec := Classical.choose_spec (hω.left_free _ hmem').exists
    have heq : ι a * ω = ι (Classical.choose (hω.left_free _ hmem').exists) * ω := by
      rw [← hspec, mul_ι_piVolume]
    exact ((hω.left_free (ι a * ω) hmem).unique rfl heq).symm
  right_inv b := by
    have hmem : ω * ι b ∈ 𝒜 n := by
      simpa only [add_zero] using SetLike.mul_mem_graded hω.mem (ι_mem_degZero h b)
    have hspec := Classical.choose_spec (hω.left_free (ω * ι b) hmem).exists
    exact piVolume_eq_of_eq hω hspec.symm
  map_mul' a b := by
    refine piVolume_eq_of_eq hω ?_
    let ηa : 𝒜 n := ⟨ι a * ω, by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h a) hω.mem⟩
    let ηb : 𝒜 n := ⟨ι b * ω, by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h b) hω.mem⟩
    have ha : ι a * ω = ω * ι (piVolume hω ηa) := (mul_ι_piVolume hω ηa).symm
    have hb : ι b * ω = ω * ι (piVolume hω ηb) := (mul_ι_piVolume hω ηb).symm
    calc ι (a * b) * ω = ι a * (ι b * ω) := by rw [map_mul, mul_assoc]
      _ = ι a * (ω * ι (piVolume hω ηb)) := by rw [hb]
      _ = (ι a * ω) * ι (piVolume hω ηb) := by rw [← mul_assoc]
      _ = ω * (ι (piVolume hω ηa) * ι (piVolume hω ηb)) := by rw [ha, mul_assoc]
      _ = ω * ι (piVolume hω ηa * piVolume hω ηb) := by rw [map_mul]
  map_add' a b := by
    refine piVolume_eq_of_eq hω ?_
    let ηa : 𝒜 n := ⟨ι a * ω, by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h a) hω.mem⟩
    let ηb : 𝒜 n := ⟨ι b * ω, by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h b) hω.mem⟩
    have ha : ι a * ω = ω * ι (piVolume hω ηa) := (mul_ι_piVolume hω ηa).symm
    have hb : ι b * ω = ω * ι (piVolume hω ηb) := (mul_ι_piVolume hω ηb).symm
    calc ι (a + b) * ω = ι a * ω + ι b * ω := by rw [map_add, add_mul]
      _ = ω * ι (piVolume hω ηa) + ω * ι (piVolume hω ηb) := by rw [ha, hb]
      _ = ω * ι (piVolume hω ηa + piVolume hω ηb) := by rw [← mul_add, ← map_add]
  commutes' c := by
    refine piVolume_eq_of_eq hω ?_
    calc ι (algebraMap k A c) * ω = algebraMap k Ω c * ω := by rw [AlgHom.commutes]
      _ = ω * algebraMap k Ω c := Algebra.commutes _ _
      _ = ω * ι (algebraMap k A c) := by rw [AlgHom.commutes]

theorem ι_mul_omega_eq {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (a : A) :
    ι a * ω = ω * ι (nuVolume h hω a) := by
  exact (mul_ι_piVolume hω ⟨ι a * ω, by
    simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h a) hω.mem⟩).symm

theorem piVolume_mul_left {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (a : A) (η : 𝒜 n) (hmem : ι a * η.1 ∈ 𝒜 n) :
    piVolume hω ⟨ι a * η.1, hmem⟩ = nuVolume h hω a * piVolume hω η := by
  refine piVolume_eq_of_eq hω ?_
  calc ι a * η.1 = ι a * (ω * ι (piVolume hω η)) := by rw [mul_ι_piVolume]
    _ = (ι a * ω) * ι (piVolume hω η) := by rw [← mul_assoc]
    _ = (ω * ι (nuVolume h hω a)) * ι (piVolume hω η) := by rw [ι_mul_omega_eq h hω]
    _ = ω * ι (nuVolume h hω a * piVolume hω η) := by rw [mul_assoc, map_mul]

end Calculi

/-! ### Integral forms, divergences (hom-connections), and curvature -/

section IntegralForms

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {Ω : Type w} [Ring Ω] [Algebra k Ω]

/-- Space `ℐ_m A = Hom_A(𝒜 m, A)` of right `A`-linear maps from degree-`m` forms to `A`. -/
structure IntegralForm (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜]
    (m : ℕ) where
  /-- Underlying function on degree-`m` forms. -/
  toFun : 𝒜 m → A
  /-- Additivity of the functional. -/
  map_add' : ∀ x y : 𝒜 m, toFun (x + y) = toFun x + toFun y
  /-- Right `A`-linearity: `φ(ω · a) = φ(ω) · a`. -/
  map_mul_right' : ∀ (x : 𝒜 m) (a : A) (hx : x.1 * ι a ∈ 𝒜 m),
    toFun ⟨x.1 * ι a, hx⟩ = toFun x * a

namespace IntegralForm

variable {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {m : ℕ}

instance instFunLike : FunLike (IntegralForm ι 𝒜 m) (𝒜 m) A where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

@[ext]
theorem ext {φ₁ φ₂ : IntegralForm ι 𝒜 m} (h : ∀ x : 𝒜 m, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  DFunLike.ext _ _ h

theorem congr_val (φ : IntegralForm ι 𝒜 m) {x y : 𝒜 m} (h : x.1 = y.1) : φ x = φ y :=
  congrArg φ (Subtype.ext h)

@[simp]
theorem map_add (φ : IntegralForm ι 𝒜 m) (x y : 𝒜 m) : φ (x + y) = φ x + φ y :=
  φ.map_add' x y

@[simp]
theorem map_zero (φ : IntegralForm ι 𝒜 m) : φ 0 = 0 := by
  have h := φ.map_add 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

@[simp]
theorem map_neg (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) : φ (-x) = -φ x :=
  eq_neg_of_add_eq_zero_left <| by rw [← φ.map_add, neg_add_cancel, φ.map_zero]

@[simp]
theorem map_sub (φ : IntegralForm ι 𝒜 m) (x y : 𝒜 m) : φ (x - y) = φ x - φ y := by
  rw [sub_eq_add_neg, φ.map_add, φ.map_neg, ← sub_eq_add_neg]

theorem map_nsmul (φ : IntegralForm ι 𝒜 m) (n : ℕ) (x : 𝒜 m) : φ (n • x) = n • φ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, φ.map_add, ih, succ_nsmul]

theorem map_zsmul (φ : IntegralForm ι 𝒜 m) (z : ℤ) (x : 𝒜 m) : φ (z • x) = z • φ x := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => simp only [add_smul, one_smul, φ.map_add, ih]
  | pred n ih => simp only [sub_smul, one_smul, φ.map_sub, ih]

theorem map_mul_right (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) (a : A) (hx : x.1 * ι a ∈ 𝒜 m) :
    φ ⟨x.1 * ι a, hx⟩ = φ x * a :=
  φ.map_mul_right' x a hx

theorem map_smul {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (φ : IntegralForm ι 𝒜 m) (c : k) (x : 𝒜 m) :
    φ (c • x) = c • φ x := by
  have hmem : x.1 * ι (algebraMap k A c) ∈ 𝒜 m := by
    simpa only [add_zero] using SetLike.mul_mem_graded x.2 (ι_mem_degZero hc _)
  have heq : (c • x : 𝒜 m) = ⟨x.1 * ι (algebraMap k A c), hmem⟩ := by
    ext
    dsimp only
    rw [SetLike.val_smul, AlgHom.commutes, Algebra.smul_def, Algebra.commutes]
  rw [heq, φ.map_mul_right x (algebraMap k A c) hmem, Algebra.smul_def, Algebra.commutes]

instance instZero : Zero (IntegralForm ι 𝒜 m) where
  zero :=
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_mul_right' := fun _ _ _ ↦ (zero_mul _).symm }

instance instAdd : Add (IntegralForm ι 𝒜 m) where
  add φ₁ φ₂ :=
    { toFun := fun x ↦ φ₁ x + φ₂ x
      map_add' := fun x y ↦ by rw [map_add, map_add]; abel
      map_mul_right' := fun x a hx ↦ by rw [map_mul_right, map_mul_right, add_mul] }

instance instNeg : Neg (IntegralForm ι 𝒜 m) where
  neg φ :=
    { toFun := fun x ↦ -φ x
      map_add' := fun x y ↦ by rw [map_add, neg_add]
      map_mul_right' := fun x a hx ↦ by rw [map_mul_right, neg_mul] }

instance instSub : Sub (IntegralForm ι 𝒜 m) where
  sub φ₁ φ₂ :=
    { toFun := fun x ↦ φ₁ x - φ₂ x
      map_add' := fun x y ↦ by rw [map_add, map_add]; abel
      map_mul_right' := fun x a hx ↦ by rw [map_mul_right, map_mul_right, sub_mul] }

@[simp] theorem zero_apply (x : 𝒜 m) : (0 : IntegralForm ι 𝒜 m) x = 0 := by rfl

@[simp] theorem add_apply (φ₁ φ₂ : IntegralForm ι 𝒜 m) (x : 𝒜 m) :
    (φ₁ + φ₂) x = φ₁ x + φ₂ x := by rfl

@[simp] theorem neg_apply (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) : (-φ) x = -φ x := by rfl

@[simp] theorem sub_apply (φ₁ φ₂ : IntegralForm ι 𝒜 m) (x : 𝒜 m) :
    (φ₁ - φ₂) x = φ₁ x - φ₂ x := by rfl

instance instAddCommGroup : AddCommGroup (IntegralForm ι 𝒜 m) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul n φ :=
    { toFun := fun x ↦ n • φ x
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_mul_right' := fun x a hx ↦ by rw [map_mul_right, smul_mul_assoc] }
  nsmul_zero φ := by ext x; exact zero_nsmul (φ x)
  nsmul_succ n φ := by ext x; exact succ_nsmul (φ x) n
  zsmul z φ :=
    { toFun := fun x ↦ z • φ x
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_mul_right' := fun x a hx ↦ by rw [map_mul_right, smul_mul_assoc] }
  zsmul_zero' φ := by ext x; exact zero_zsmul (φ x)
  zsmul_succ' n φ := by
    ext x
    change ((n.succ : ℕ) : ℤ) • φ x = (n : ℤ) • φ x + φ x
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n φ := by
    ext x
    change (Int.negSucc n) • φ x = -(((n + 1 : ℕ) : ℤ) • φ x)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]
  sub_eq_add_neg a b := by ext x; simp [sub_eq_add_neg]

@[simp]
theorem nsmul_apply (n : ℕ) (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) :
    (n • φ) x = n • φ x := by rfl

@[simp]
theorem zsmul_apply (z : ℤ) (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) :
    (z • φ) x = z • φ x := by rfl

instance instSMulK : SMul k (IntegralForm ι 𝒜 m) where
  smul c φ :=
    { toFun := fun x ↦ c • φ x
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_mul_right' := fun x a hx ↦ by rw [map_mul_right, smul_mul_assoc] }

@[simp]
theorem smul_apply (c : k) (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) :
    (c • φ) x = c • φ x := by rfl

instance instModuleK : Module k (IntegralForm ι 𝒜 m) where
  one_smul φ := by ext x; simp
  mul_smul c₁ c₂ φ := by ext x; simp [mul_smul]
  smul_zero c := by ext x; simp
  smul_add c φ₁ φ₂ := by ext x; simp [smul_add]
  add_smul c₁ c₂ φ := by ext x; simp [add_smul]
  zero_smul φ := by ext x; simp

/-- Left `A`-module action `(a · φ)(ω) = a * φ(ω)` on `IntegralForm ι 𝒜 m`. -/
def leftMul (a : A) (φ : IntegralForm ι 𝒜 m) : IntegralForm ι 𝒜 m where
  toFun x := a * φ x
  map_add' x y := by rw [map_add, mul_add]
  map_mul_right' x b hx := by rw [map_mul_right, mul_assoc]

@[simp]
theorem leftMul_apply (a : A) (φ : IntegralForm ι 𝒜 m) (x : 𝒜 m) :
    leftMul a φ x = a * φ x := by rfl

/-- Right `A`-module action `(φ · b)(ω) = φ(ι b * ω)` on `IntegralForm ι 𝒜 m`. -/
def rightMul {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d)
    (φ : IntegralForm ι 𝒜 m) (b : A) : IntegralForm ι 𝒜 m where
  toFun x := φ ⟨ι b * x.1, by
    simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h b) x.2⟩
  map_add' x y := by
    rw [← map_add]
    exact φ.congr_val (by simp [mul_add])
  map_mul_right' x a hx := by
    have hmem : ι b * x.1 ∈ 𝒜 m := by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h b) x.2
    have hmem' : (ι b * x.1) * ι a ∈ 𝒜 m := by
      simpa only [add_zero] using SetLike.mul_mem_graded hmem (ι_mem_degZero h a)
    rw [← φ.map_mul_right ⟨ι b * x.1, hmem⟩ a hmem']
    exact φ.congr_val (by simp [mul_assoc])

@[simp]
theorem rightMul_apply {d : Ω →ₗ[k] Ω} (h : IsDifferentialCalculus ι 𝒜 d)
    (φ : IntegralForm ι 𝒜 m) (b : A) (x : 𝒜 m) :
    rightMul h φ b x = φ ⟨ι b * x.1, by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero h b) x.2⟩ := by rfl

/-- Right `Ω`-module action `(φ · ω)(η) = φ(ω * η)` sending `ℐ_r A × 𝒜 p → ℐ_q A` when
`p + q = r`. -/
def wedgeAct {r p q : ℕ} (hr : p + q = r) (φ : IntegralForm ι 𝒜 r) (ω : 𝒜 p) :
    IntegralForm ι 𝒜 q where
  toFun η := φ ⟨ω.1 * η.1, by rw [← hr, Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2⟩
  map_add' η₁ η₂ := by
    rw [← map_add]
    exact φ.congr_val (by simp [mul_add])
  map_mul_right' η a hη := by
    have hmem : ω.1 * η.1 ∈ 𝒜 r := by
      rw [← hr, Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2
    have heq : (ω.1 * (η.1 * ι a)) = (ω.1 * η.1) * ι a := (mul_assoc _ _ _).symm
    have hmem' : (ω.1 * η.1) * ι a ∈ 𝒜 r := by
      rw [← heq, ← hr, Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 hη
    rw [← φ.map_mul_right ⟨ω.1 * η.1, hmem⟩ a hmem']
    exact φ.congr_val heq

@[simp]
theorem wedgeAct_apply {r p q : ℕ} (hr : p + q = r) (φ : IntegralForm ι 𝒜 r) (ω : 𝒜 p)
    (η : 𝒜 q) :
    wedgeAct hr φ ω η = φ ⟨ω.1 * η.1, by
      rw [← hr, Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2⟩ := by rfl

theorem wedgeAct_ι {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (φ : IntegralForm ι 𝒜 m) (b : A) :
    wedgeAct (zero_add m) φ ⟨ι b, ι_mem_degZero hc b⟩ = rightMul hc φ b := by
  ext η; simp

theorem wedgeAct_add_left {r p q : ℕ} (hr : p + q = r) (φ₁ φ₂ : IntegralForm ι 𝒜 r) (ω : 𝒜 p) :
    wedgeAct hr (φ₁ + φ₂) ω = wedgeAct hr φ₁ ω + wedgeAct hr φ₂ ω := by
  ext η; simp

theorem wedgeAct_smul_left {r p q : ℕ} (hr : p + q = r) (c : k) (φ : IntegralForm ι 𝒜 r)
    (ω : 𝒜 p) :
    wedgeAct hr (c • φ) ω = c • wedgeAct hr φ ω := by
  ext η; simp

theorem wedgeAct_add_right {r p q : ℕ} (hr : p + q = r) (φ : IntegralForm ι 𝒜 r)
    (ω₁ ω₂ : 𝒜 p) :
    wedgeAct hr φ (ω₁ + ω₂) = wedgeAct hr φ ω₁ + wedgeAct hr φ ω₂ := by
  ext η
  simp only [wedgeAct_apply, add_apply, ← map_add]
  exact φ.congr_val (by simp [add_mul])

theorem wedgeAct_wedgeAct {r p q s : ℕ} (hpq : p + q + s = r) (φ : IntegralForm ι 𝒜 r)
    (ω₁ : 𝒜 p) (ω₂ : 𝒜 q) :
    wedgeAct (rfl : q + s = q + s) (wedgeAct (by omega : p + (q + s) = r) φ ω₁) ω₂ =
      wedgeAct hpq φ ⟨ω₁.1 * ω₂.1, by
        rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω₁.2 ω₂.2⟩ := by
  ext η
  simp only [wedgeAct_apply]
  exact φ.congr_val (mul_assoc _ _ _).symm

/-- Degree-reindexing cast equivalence on `IntegralForm`. -/
def castEquiv {a b : ℕ} (hab : a = b) : IntegralForm ι 𝒜 a ≃ₗ[k] IntegralForm ι 𝒜 b where
  toFun φ := hab ▸ φ
  invFun φ := hab.symm ▸ φ
  left_inv φ := by subst hab; rfl
  right_inv φ := by subst hab; rfl
  map_add' _ _ := by subst hab; rfl
  map_smul' _ _ := by subst hab; rfl

@[simp]
theorem castEquiv_refl (φ : IntegralForm ι 𝒜 m) :
    castEquiv (ι := ι) (𝒜 := 𝒜) rfl φ = φ := by rfl

theorem castEquiv_apply {a b : ℕ} (hab : a = b) (φ : IntegralForm ι 𝒜 a) (x : 𝒜 b) :
    castEquiv (ι := ι) (𝒜 := 𝒜) hab φ x = φ ⟨x.1, hab ▸ x.2⟩ := by
  subst hab; rfl

private noncomputable def zeroEquivInvFun {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (a : A) : IntegralForm ι 𝒜 0 where
  toFun η := a * Classical.choose (exists_ι_eq_of_mem_degZero hc η.2)
  map_add' η₁ η₂ := by
    obtain ⟨b₁, hb₁⟩ := exists_ι_eq_of_mem_degZero hc η₁.2
    obtain ⟨b₂, hb₂⟩ := exists_ι_eq_of_mem_degZero hc η₂.2
    have h1 : Classical.choose (exists_ι_eq_of_mem_degZero hc η₁.2) = b₁ :=
      hc.ι_injective ((Classical.choose_spec (exists_ι_eq_of_mem_degZero hc η₁.2)).trans
        hb₁.symm)
    have h2 : Classical.choose (exists_ι_eq_of_mem_degZero hc η₂.2) = b₂ :=
      hc.ι_injective ((Classical.choose_spec (exists_ι_eq_of_mem_degZero hc η₂.2)).trans
        hb₂.symm)
    have h12 : Classical.choose (exists_ι_eq_of_mem_degZero hc (η₁ + η₂).2) = b₁ + b₂ :=
      hc.ι_injective <| by
        rw [Classical.choose_spec (exists_ι_eq_of_mem_degZero hc (η₁ + η₂).2),
          _root_.map_add ι, hb₁, hb₂, Submodule.coe_add]
    rw [h1, h2, h12, mul_add]
  map_mul_right' η c hη := by
    obtain ⟨b, hb⟩ := exists_ι_eq_of_mem_degZero hc η.2
    have hb' : Classical.choose (exists_ι_eq_of_mem_degZero hc η.2) = b :=
      hc.ι_injective ((Classical.choose_spec (exists_ι_eq_of_mem_degZero hc η.2)).trans
        hb.symm)
    have hbc : Classical.choose (exists_ι_eq_of_mem_degZero hc hη) = b * c :=
      hc.ι_injective <| by
        rw [Classical.choose_spec (exists_ι_eq_of_mem_degZero hc hη), map_mul, hb]
    rw [hb', hbc, mul_assoc]

private theorem zeroEquivInvFun_apply {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (a : A) (η : 𝒜 0) :
    zeroEquivInvFun hc a η = a * Classical.choose (exists_ι_eq_of_mem_degZero hc η.2) :=
  rfl

/-- Canonical `k`-linear isomorphism `ℐ_0 A ≃ A` given by evaluation at `1 ∈ 𝒜 0`. -/
noncomputable def zeroEquiv {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) :
    IntegralForm ι 𝒜 0 ≃ₗ[k] A where
  toFun φ := φ ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩
  invFun := zeroEquivInvFun hc
  left_inv φ := by
    ext η
    rw [zeroEquivInvFun_apply]
    obtain ⟨b, hb⟩ := exists_ι_eq_of_mem_degZero hc η.2
    have hb' : Classical.choose (exists_ι_eq_of_mem_degZero hc η.2) = b :=
      hc.ι_injective ((Classical.choose_spec (exists_ι_eq_of_mem_degZero hc η.2)).trans hb.symm)
    rw [hb']
    have hmem : (1 : Ω) * ι b ∈ 𝒜 0 := by simpa using ι_mem_degZero hc b
    have heq : η = ⟨(1 : Ω) * ι b, hmem⟩ := Subtype.ext (by simp [hb])
    rw [heq]
    exact (φ.map_mul_right ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩ b hmem).symm
  right_inv a := by
    dsimp only
    rw [zeroEquivInvFun_apply]
    have h1_mem : (1 : Ω) ∈ 𝒜 0 := by simpa using SetLike.one_mem_graded 𝒜
    have h1 : Classical.choose (exists_ι_eq_of_mem_degZero hc h1_mem) = 1 :=
      hc.ι_injective ((Classical.choose_spec (exists_ι_eq_of_mem_degZero hc h1_mem)).trans
        (map_one ι).symm)
    rw [h1, mul_one]
  map_add' _ _ := rfl
  map_smul' c φ := by simp

@[simp]
theorem zeroEquiv_apply {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (φ : IntegralForm ι 𝒜 0) :
    zeroEquiv hc φ = φ ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩ := by rfl

@[simp]
theorem zeroEquiv_symm_apply {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (a b : A) :
    (zeroEquiv hc).symm a ⟨ι b, ι_mem_degZero hc b⟩ = a * b := by
  change zeroEquivInvFun hc a ⟨ι b, ι_mem_degZero hc b⟩ = a * b
  rw [zeroEquivInvFun_apply]
  have hb : Classical.choose (exists_ι_eq_of_mem_degZero hc (ι_mem_degZero hc b)) = b :=
    hc.ι_injective (Classical.choose_spec (exists_ι_eq_of_mem_degZero hc (ι_mem_degZero hc b)))
  rw [hb]

end IntegralForm

/-- A divergence (or hom-connection) on `A` relative to a differential calculus `(ι, 𝒜, d)` is
a `k`-linear map `∇ : ℐ_1 A → A` satisfying `∇(φ · a) = ∇(φ) * a + φ(d(ι a))`. -/
structure Divergence {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) where
  /-- Underlying `k`-linear map `ℐ_1 A →ₗ[k] A`. -/
  toLinearMap : IntegralForm ι 𝒜 1 →ₗ[k] A
  /-- Divergence Leibniz rule `∇(φ · a) = ∇(φ) * a + φ(da)`. -/
  leibniz' : ∀ (φ : IntegralForm ι 𝒜 1) (a : A),
    toLinearMap (IntegralForm.rightMul hc φ a) =
      toLinearMap φ * a + φ ⟨d (ι a), d_ι_mem_degOne hc a⟩

namespace Divergence

variable {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
  {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d}

instance instCoeFun : CoeFun (Divergence hc) (fun _ ↦ IntegralForm ι 𝒜 1 → A) where
  coe nab := nab.toLinearMap

theorem leibniz (nab : Divergence hc) (φ : IntegralForm ι 𝒜 1) (a : A) :
    nab (IntegralForm.rightMul hc φ a) = nab φ * a + φ ⟨d (ι a), d_ι_mem_degOne hc a⟩ :=
  nab.leibniz' φ a

private def higherDivergenceFun (nab : Divergence hc) (n : ℕ)
    (φ : IntegralForm ι 𝒜 (n + 1)) : IntegralForm ι 𝒜 n where
  toFun ω := nab (IntegralForm.wedgeAct rfl φ ω) +
    ((n + 1 : ℤ).negOnePow : ℤ) • φ ⟨d ω.1, by simpa using hc.toIsDGAlgebra.map_mem ω.2⟩
  map_add' ω₁ ω₂ := by
    rw [IntegralForm.wedgeAct_add_right]
    simp only [map_add]
    have heq : (⟨d (ω₁ + ω₂).1, by simpa using hc.toIsDGAlgebra.map_mem (ω₁ + ω₂).2⟩ :
        𝒜 ↑(n + 1)) =
        ⟨d ω₁.1, by simpa using hc.toIsDGAlgebra.map_mem ω₁.2⟩ +
        ⟨d ω₂.1, by simpa using hc.toIsDGAlgebra.map_mem ω₂.2⟩ := by
      ext; simp [map_add]
    rw [heq, IntegralForm.map_add, zsmul_add]
    abel
  map_mul_right' ω a hω := by
    have hw : IntegralForm.wedgeAct rfl φ ⟨ω.1 * ι a, hω⟩ =
        IntegralForm.rightMul hc (IntegralForm.wedgeAct rfl φ ω) a := by
      ext η; simp [mul_assoc]
    rw [hw, nab.leibniz]
    have h1 : d ω.1 ∈ 𝒜 ↑(n + 1) := by simpa using hc.toIsDGAlgebra.map_mem ω.2
    let dω : 𝒜 ↑(n + 1) := ⟨d ω.1, h1⟩
    have hd_mem1 : dω.1 * ι a ∈ 𝒜 ↑(n + 1) := by
      simpa only [add_zero] using SetLike.mul_mem_graded dω.2 (ι_mem_degZero hc a)
    have hd_mem2 : ω.1 * d (ι a) ∈ 𝒜 ↑(n + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact SetLike.mul_mem_graded ω.2 (d_ι_mem_degOne hc a)
    have hd : (⟨d (ω.1 * ι a), by simpa using hc.toIsDGAlgebra.map_mem hω⟩ : 𝒜 ↑(n + 1)) =
        ⟨dω.1 * ι a, hd_mem1⟩ + ((n : ℤ).negOnePow : ℤ) • ⟨ω.1 * d (ι a), hd_mem2⟩ := by
      ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
        hc.toIsDGAlgebra.leibniz ω.2 (ι a), Units.smul_def, dω]
    rw [hd, IntegralForm.map_add, φ.map_mul_right dω a hd_mem1, IntegralForm.map_zsmul,
      zsmul_add, ← mul_smul]
    have hpow : (((n + 1 : ℤ).negOnePow : ℤ) * ((n : ℤ).negOnePow : ℤ)) = -1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add]
      have : (n + 1 : ℤ) + n = 1 + 2 * n := by ring
      rw [this, Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_two_mul, mul_one,
        Units.val_neg, Units.val_one]
    have hmatch : (IntegralForm.wedgeAct rfl φ ω) ⟨d (ι a), d_ι_mem_degOne hc a⟩ =
        φ ⟨ω.1 * d (ι a), hd_mem2⟩ := by
      simp [IntegralForm.wedgeAct_apply]
    rw [hpow, neg_one_zsmul, hmatch, add_mul, smul_mul_assoc]
    change nab (IntegralForm.wedgeAct rfl φ ω) * a + φ ⟨ω.1 * d (ι a), hd_mem2⟩ +
        (((n + 1 : ℤ).negOnePow : ℤ) • (φ ⟨d ω.1, h1⟩ * a) + -φ ⟨ω.1 * d (ι a), hd_mem2⟩) =
      nab (IntegralForm.wedgeAct rfl φ ω) * a + ((n + 1 : ℤ).negOnePow : ℤ) • (φ ⟨d ω.1, h1⟩ * a)
    abel

private theorem higherDivergenceFun_apply (nab : Divergence hc) (n : ℕ)
    (φ : IntegralForm ι 𝒜 (n + 1)) (ω : 𝒜 n) :
    higherDivergenceFun nab n φ ω =
      nab (IntegralForm.wedgeAct rfl φ ω) +
        ((n + 1 : ℤ).negOnePow : ℤ) • φ ⟨d ω.1, by simpa using hc.toIsDGAlgebra.map_mem ω.2⟩ :=
  rfl

/-- Higher-degree extension `∇_n : ℐ_{n+1} A → ℐ_n A` of a divergence `∇`, defined by
`∇_n(φ)(ω) = ∇(φ · ω) + (-1)^{n+1} φ(d ω)`. -/
def higherDivergence (nab : Divergence hc) (n : ℕ) :
    IntegralForm ι 𝒜 (n + 1) →ₗ[k] IntegralForm ι 𝒜 n where
  toFun := higherDivergenceFun nab n
  map_add' φ₁ φ₂ := by
    ext ω
    simp only [higherDivergenceFun_apply, IntegralForm.add_apply,
      IntegralForm.wedgeAct_add_left, map_add, zsmul_add]
    abel
  map_smul' c φ := by
    ext ω
    simp only [RingHom.id_apply, higherDivergenceFun_apply, IntegralForm.smul_apply,
      IntegralForm.wedgeAct_smul_left, map_smul, smul_add]
    rw [smul_comm _ c]

@[simp]
theorem higherDivergence_apply (nab : Divergence hc) (n : ℕ) (φ : IntegralForm ι 𝒜 (n + 1))
    (ω : 𝒜 n) :
    higherDivergence nab n φ ω =
      nab (IntegralForm.wedgeAct rfl φ ω) +
        ((n + 1 : ℤ).negOnePow : ℤ) • φ ⟨d ω.1, by simpa using hc.toIsDGAlgebra.map_mem ω.2⟩ :=
  by rfl

/-- Zero-degree divergence `higherDivergence nab 0` agrees with `nab` via
`IntegralForm.zeroEquiv`. -/
theorem zeroEquiv_higherDivergence_zero (nab : Divergence hc) (φ : IntegralForm ι 𝒜 1) :
    IntegralForm.zeroEquiv hc (higherDivergence nab 0 φ) = nab φ := by
  have h1 : IntegralForm.wedgeAct (rfl : 0 + 1 = 0 + 1) φ
      ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩ = φ := by
    ext η; simp only [IntegralForm.wedgeAct_apply]; exact φ.congr_val (one_mul _)
  have hd1_mem : d (1 : Ω) ∈ 𝒜 (1 : ℕ) := by
    simpa using hc.toIsDGAlgebra.map_mem
      (by simpa using SetLike.one_mem_graded 𝒜 : (1 : Ω) ∈ 𝒜 0)
  have hd1 : (⟨d (1 : Ω), hd1_mem⟩ : 𝒜 1) = 0 := by
    ext
    change d (1 : Ω) = 0
    rw [← (algebraMap k Ω).map_one]
    exact hc.toIsDGAlgebra.map_algebraMap 1
  simp [higherDivergence_apply, h1, hd1]

/-- Higher-degree Leibniz rule `∇_n (φ · ω) = ∇_{m + n}(φ) · ω + (-1)^{m + n} φ · d ω`
for divergences. -/
theorem higherDivergence_wedgeAct (nab : Divergence hc) {r m n : ℕ} (hr : m + (n + 1) = r)
    (φ : IntegralForm ι 𝒜 r) (ω : 𝒜 m) :
    higherDivergence nab n (IntegralForm.wedgeAct hr φ ω) =
      IntegralForm.wedgeAct (rfl : m + n = m + n)
        (higherDivergence nab (m + n) (IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ)) ω +
        ((m + n : ℤ).negOnePow : ℤ) • IntegralForm.wedgeAct (by omega : (m + 1) + n = r) φ
          ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩ := by
  ext η
  have hdeg_mn1 : (↑((m + n) + 1) : ℤ) = (↑m + 1 : ℤ) + ↑n := by push_cast; ring
  have hdeg_r : (↑r : ℤ) = (↑m + 1 : ℤ) + ↑n := by subst hr; push_cast; ring
  have hdeg_mn1' : (↑((m + n) + 1) : ℤ) = ↑m + (↑n + 1 : ℤ) := by push_cast; ring
  have hdeg_r' : (↑r : ℤ) = ↑m + (↑n + 1 : ℤ) := by subst hr; push_cast; ring
  have hw₁ : IntegralForm.wedgeAct (rfl : n + 1 = n + 1) (IntegralForm.wedgeAct hr φ ω) η =
      IntegralForm.wedgeAct (rfl : (m + n) + 1 = (m + n) + 1)
        (IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ)
        ⟨ω.1 * η.1, by rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2⟩ := by
    ext ξ; simp [IntegralForm.castEquiv_apply, mul_assoc]
  have hmem_dω : d ω.1 * η.1 ∈ 𝒜 ↑((m + n) + 1) := by
    rw [hdeg_mn1]
    exact SetLike.mul_mem_graded (by simpa using hc.toIsDGAlgebra.map_mem ω.2) η.2
  have hmem_dω' : d ω.1 * η.1 ∈ 𝒜 ↑r := by
    rw [hdeg_r]
    exact SetLike.mul_mem_graded (by simpa using hc.toIsDGAlgebra.map_mem ω.2) η.2
  have hmem_ωdη : ω.1 * d η.1 ∈ 𝒜 ↑((m + n) + 1) := by
    rw [hdeg_mn1']
    exact SetLike.mul_mem_graded ω.2 (by simpa using hc.toIsDGAlgebra.map_mem η.2)
  have hmem_ωdη' : ω.1 * d η.1 ∈ 𝒜 ↑r := by
    rw [hdeg_r']
    exact SetLike.mul_mem_graded ω.2 (by simpa using hc.toIsDGAlgebra.map_mem η.2)
  have hd : (⟨d (ω.1 * η.1), by
      have hm := hc.toIsDGAlgebra.map_mem
        (by rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2 : ω.1 * η.1 ∈ 𝒜 ↑(m + n))
      simpa [Nat.cast_add] using hm⟩ : 𝒜 ((m + n) + 1)) =
      ⟨d ω.1 * η.1, hmem_dω⟩ + ((m : ℤ).negOnePow : ℤ) • ⟨ω.1 * d η.1, hmem_ωdη⟩ := by
    ext
    simp [hc.toIsDGAlgebra.leibniz ω.2 η.1, Units.smul_def]
  have hcast_dω : IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ ⟨d ω.1 * η.1, hmem_dω⟩ =
      φ ⟨d ω.1 * η.1, hmem_dω'⟩ := by
    rw [IntegralForm.castEquiv_apply]
  have hcast_ωdη : IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ ⟨ω.1 * d η.1, hmem_ωdη⟩ =
      φ ⟨ω.1 * d η.1, hmem_ωdη'⟩ := by
    rw [IntegralForm.castEquiv_apply]
  have hpow1 : (((((m + n : ℕ) : ℤ) + 1).negOnePow : ℤ)) +
      (((m + n : ℕ) : ℤ).negOnePow : ℤ) = 0 := by
    rw [Int.negOnePow_add, Int.negOnePow_one]; simp
  have hpow2 : (((((m + n : ℕ) : ℤ) + 1).negOnePow : ℤ)) * ((m : ℤ).negOnePow : ℤ) =
      (((n + 1 : ℕ) : ℤ).negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add]
    have hmod : (((m + n : ℕ) : ℤ) + 1) + (m : ℤ) = (((n + 1 : ℕ) : ℤ)) + 2 * m := by
      push_cast; ring
    rw [hmod, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  simp only [higherDivergence_apply, IntegralForm.add_apply, IntegralForm.wedgeAct_apply,
    IntegralForm.zsmul_apply]
  rw [hw₁, hd, IntegralForm.map_add, IntegralForm.map_zsmul, hcast_dω, hcast_ωdη, zsmul_add,
    ← mul_smul, hpow2]
  have hz0 : (((((m + n : ℕ) : ℤ) + 1).negOnePow : ℤ)) • φ ⟨d ω.1 * η.1, hmem_dω'⟩ +
      (((m + n : ℕ) : ℤ).negOnePow : ℤ) • φ ⟨d ω.1 * η.1, hmem_dω'⟩ = 0 := by
    rw [← add_zsmul, hpow1, zero_zsmul]
  calc nab (IntegralForm.wedgeAct (rfl : (m + n) + 1 = (m + n) + 1)
          (IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ)
          ⟨ω.1 * η.1, by rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2⟩) +
        (((n + 1 : ℕ) : ℤ).negOnePow : ℤ) • φ ⟨ω.1 * d η.1, hmem_ωdη'⟩
      = nab (IntegralForm.wedgeAct (rfl : (m + n) + 1 = (m + n) + 1)
            (IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ)
            ⟨ω.1 * η.1, by rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2⟩) +
          ((((((m + n : ℕ) : ℤ) + 1).negOnePow : ℤ)) • φ ⟨d ω.1 * η.1, hmem_dω'⟩ +
            (((m + n : ℕ) : ℤ).negOnePow : ℤ) • φ ⟨d ω.1 * η.1, hmem_dω'⟩) +
          (((n + 1 : ℕ) : ℤ).negOnePow : ℤ) • φ ⟨ω.1 * d η.1, hmem_ωdη'⟩ := by
        rw [hz0, add_zero]
    _ = nab (IntegralForm.wedgeAct (rfl : (m + n) + 1 = (m + n) + 1)
            (IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ)
            ⟨ω.1 * η.1, by rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω.2 η.2⟩) +
          ((((((m + n : ℕ) : ℤ) + 1).negOnePow : ℤ)) • φ ⟨d ω.1 * η.1, hmem_dω'⟩ +
            (((n + 1 : ℕ) : ℤ).negOnePow : ℤ) • φ ⟨ω.1 * d η.1, hmem_ωdη'⟩) +
          (((m + n : ℕ) : ℤ).negOnePow : ℤ) • φ ⟨d ω.1 * η.1, hmem_dω'⟩ := by
        abel

/-- Curvature `F = ∇ ∘ ∇_1 : ℐ_2 A → A` of a divergence `nab`. -/
noncomputable def curvature (nab : Divergence hc) : IntegralForm ι 𝒜 2 →ₗ[k] A :=
  (IntegralForm.zeroEquiv hc).toLinearMap ∘ₗ higherDivergence nab 0 ∘ₗ higherDivergence nab 1

@[simp]
theorem curvature_apply (nab : Divergence hc) (φ : IntegralForm ι 𝒜 2) :
    curvature nab φ = nab (higherDivergence nab 1 φ) := by
  change IntegralForm.zeroEquiv hc (higherDivergence nab 0 (higherDivergence nab 1 φ)) = _
  rw [zeroEquiv_higherDivergence_zero]

/-- Curvature `F` of a divergence is right `A`-linear: `F(φ · a) = F(φ) * a`. -/
theorem curvature_rightMul (nab : Divergence hc) (φ : IntegralForm ι 𝒜 2) (a : A) :
    curvature nab (IntegralForm.rightMul hc φ a) = curvature nab φ * a := by
  have h1 : IntegralForm.rightMul hc φ a =
      IntegralForm.wedgeAct (zero_add 2) φ ⟨ι a, ι_mem_degZero hc a⟩ := by
    ext η; simp
  have h2 := higherDivergence_wedgeAct nab (r := 2) (m := 0) (n := 1) (by omega) φ
    ⟨ι a, ι_mem_degZero hc a⟩
  rw [h1, curvature_apply, h2, map_add, map_zsmul]
  have hpow01' : (((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) : ℤ).negOnePow = (-1 : ℤˣ) := by decide
  have hpow01'' : (((((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)).negOnePow : ℤ)) = -1 := by
    rw [hpow01']; rfl
  rw [hpow01'', neg_one_zsmul]
  have hcast : IntegralForm.castEquiv (ι := ι) (𝒜 := 𝒜) (by omega : 2 = 0 + 1 + 1) φ = φ := rfl
  rw [hcast, IntegralForm.wedgeAct_ι hc, nab.leibniz]
  have hw : IntegralForm.wedgeAct (by omega : (0 + 1) + 1 = 2) φ ⟨d (ι a), d_ι_mem_degOne hc a⟩ =
      IntegralForm.wedgeAct (rfl : 1 + 1 = 1 + 1) φ ⟨d (ι a), d_ι_mem_degOne hc a⟩ := by
    ext η; simp
  have hd0_mem : d (d (ι a)) ∈ 𝒜 ↑(2 : ℕ) := by
    have hda : d (ι a) ∈ 𝒜 (1 : ℤ) := d_ι_mem_degOne hc a
    simpa using hc.toIsDGAlgebra.map_mem hda
  have hd0 : (⟨d (d (ι a)), hd0_mem⟩ : 𝒜 2) = 0 := by
    ext; exact hc.toIsDGAlgebra.sq_zero (ι a)
  rw [hw]
  simp only [higherDivergence_apply, hd0, IntegralForm.map_zero, smul_zero, add_zero]
  rw [curvature_apply, add_neg_cancel_right]

/-- A divergence `nab` is flat if its curvature vanishes identically. -/
def IsFlat (nab : Divergence hc) : Prop :=
  curvature nab = 0

theorem isFlat_def (nab : Divergence hc) : IsFlat nab ↔ curvature nab = 0 := by
  rfl

/-- General factorization `(∇_n ∘ ∇_{n+1})(φ)(ω) = F(φ · ω)` for any `n : ℕ`. -/
theorem higherDivergence_comp_apply (nab : Divergence hc) (n : ℕ)
    (φ : IntegralForm ι 𝒜 (n + 2)) (ω : 𝒜 n) :
    higherDivergence nab n (higherDivergence nab (n + 1) φ) ω =
      curvature nab (IntegralForm.wedgeAct (rfl : n + 2 = n + 2) φ ω) := by
  have hwa := higherDivergence_wedgeAct nab (r := n + 2) (m := n) (n := 1) (by omega) φ ω
  have hcast : IntegralForm.castEquiv (ι := ι) (𝒜 := 𝒜) (by omega : n + 2 = (n + 1) + 1) φ = φ :=
    rfl
  rw [hcast] at hwa
  have hlin : IntegralForm.wedgeAct (rfl : n + 1 = n + 1) (higherDivergence nab (n + 1) φ) ω =
      higherDivergence nab 1 (IntegralForm.wedgeAct (rfl : n + 2 = n + 2) φ ω) -
        ((n + 1 : ℤ).negOnePow : ℤ) • IntegralForm.wedgeAct (by omega : (n + 1) + 1 = n + 2) φ
          ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩ :=
    eq_sub_of_add_eq hwa.symm
  rw [higherDivergence_apply, hlin, map_sub, map_zsmul, curvature_apply]
  have hd_mem : d (d ω.1) ∈ 𝒜 ↑(n + 2) := by
    have h1 : d ω.1 ∈ 𝒜 (↑n + 1) := hc.toIsDGAlgebra.map_mem ω.2
    have hcast_deg : (↑(n + 2) : ℤ) = (↑n + 1) + 1 := by push_cast; ring
    rw [hcast_deg]
    exact hc.toIsDGAlgebra.map_mem h1
  have hd0 : (⟨d (d ω.1), hd_mem⟩ : 𝒜 (n + 2)) = 0 := by
    ext; exact hc.toIsDGAlgebra.sq_zero ω.1
  have hd : higherDivergence nab (n + 1) φ
      ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩ =
      nab (IntegralForm.wedgeAct (rfl : (n + 1) + 1 = (n + 1) + 1) φ
        ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩) := by
    rw [higherDivergence_apply, hd0, IntegralForm.map_zero, smul_zero, add_zero]
  have hw_eq : IntegralForm.wedgeAct (by omega : (n + 1) + 1 = n + 2) φ
      ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩ =
      IntegralForm.wedgeAct (rfl : (n + 1) + 1 = (n + 1) + 1) φ
        ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩ := by
    ext η; simp
  rw [hd, hw_eq]
  abel

/-- Every flat divergence generates a chain complex `∇_n ∘ ∇_{n+1} = 0` on integral forms. -/
theorem higherDivergence_comp_eq_zero {nab : Divergence hc} (hflat : IsFlat nab) (n : ℕ) :
    higherDivergence nab n ∘ₗ higherDivergence nab (n + 1) = 0 := by
  ext φ ω
  rw [LinearMap.comp_apply, higherDivergence_comp_apply, curvature_apply]
  have hcurv : curvature nab (IntegralForm.wedgeAct (rfl : n + 2 = n + 2) φ ω) = 0 := by
    rw [hflat]; rfl
  rw [← curvature_apply, hcurv]
  rfl

end Divergence

end IntegralForms

end DifferentialCalculus
