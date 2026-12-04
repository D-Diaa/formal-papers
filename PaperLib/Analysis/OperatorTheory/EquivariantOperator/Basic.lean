module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Data.Fintype.Perm

/-!
# Bounded Observables, Perception Pairs, and Induced Extended Pseudometrics

Foundational infrastructure for group equivariant non-expansive operators (GENEOs): the Banach
space `BoundedFunction X` of bounded real-valued functions on a set `X` (modeled via `lp` at
exponent `⊤`), the two-sided `Φ`-preserving automorphism subgroup `autPhiSubgroup Φ` of
`Equiv.Perm X`, `PerceptionPair X` bundling an observable set with an equivariance subgroup,
and the induced extended pseudometrics `domainEDist` on `X` and `autEDist` on `Equiv.Perm X`.

## Main declarations

- Bounded real-valued observables (`BoundedFunction`):
  `BoundedFunction`, `BoundedFunction.precomp`, `BoundedFunction.precompLinearMap`,
  `BoundedFunction.const`, `BoundedFunction.indicator`, `BoundedFunction.pointwiseSup`,
  `BoundedFunction.pointwiseInf`, `BoundedFunction.ofFinite`,
  `BoundedFunction.equivFunOfFinite`, `BoundedFunction.norm_eq_sSup_abs`,
  `BoundedFunction.norm_le_iff_of_nonneg`, `BoundedFunction.edist_eq_iSup_edist`.
- Automorphism subgroup and right isometric action:
  `autPhiSubgroup`, `mem_autPhiSubgroup_iff`, `autPhiSubgroup_univ`,
  `autPhiRightIsometry`, `autPhiRightIsometry_one`, `autPhiRightIsometry_mul`,
  `autPhiSubgroup_eq_of_finite`, `mem_autPhiSubgroup_iff_of_finite`,
  `exists_precomp_mem_not_inv_mem_int`.
- Perception pairs (`PerceptionPair`):
  `PerceptionPair`, `PerceptionPair.mem_autPhiSubgroup`, `PerceptionPair.precomp_mem`,
  `PerceptionPair.precomp_inv_mem`, `PerceptionPair.precomp`, `PerceptionPair.isometry_precomp`,
  `PerceptionPair.full`, `PerceptionPair.ofSubgroup`.
- Induced extended pseudometrics (`domainEDist`, `autEDist`):
  `domainEDist`, `autEDist`, `domainEDist_self`, `domainEDist_comm`, `domainEDist_triangle`,
  `edist_apply_le_domainEDist`, `domainEDist_eq_zero_iff`, `domainEDist_eq_zero_iff_of_separates`,
  `domainEDist_lt_top_of_bddAbove_dist`, `domainEDist_lt_top_of_bddAbove`,
  `domainEDist_map_autPhi`, `autEDist_eq_iSup_domainEDist`, `autEDist_self`, `autEDist_comm`,
  `autEDist_triangle`, `autEDist_mul_left`, `autEDist_mul_right`, `autEDist_inv`,
  `autEDist_inv_of_mem_right`, `autEDist_eq_zero_iff_of_separates`.
-/

public section

open scoped ENNReal NNReal

namespace PaperLib.EquivariantOperator

/-! ### Bounded Real-Valued Functions `ℝ_b^X` -/

/-- The Banach space of bounded real-valued functions on `X`, modeled as `lp (fun _ : X ↦ ℝ) ⊤`. -/
abbrev BoundedFunction (X : Type*) := lp (fun _ : X ↦ ℝ) ⊤

namespace BoundedFunction

section Precomp

variable {X Y Z : Type*}

/-- Precomposition of a bounded function `φ : BoundedFunction X` along `f : Y → X`. -/
@[expose] noncomputable def precomp (f : Y → X) (φ : BoundedFunction X) : BoundedFunction Y :=
  ⟨fun y ↦ φ (f y), by
    obtain ⟨M, hM⟩ := (lp.memℓp φ).bddAbove
    exact memℓp_infty ⟨M, by rintro _ ⟨y, rfl⟩; exact hM ⟨f y, rfl⟩⟩⟩

@[simp, grind =]
theorem precomp_apply (f : Y → X) (φ : BoundedFunction X) (y : Y) :
    precomp f φ y = φ (f y) :=
  rfl

@[simp, grind =]
theorem precomp_id (φ : BoundedFunction X) :
    precomp id φ = φ := by
  ext x
  rfl

@[simp, grind =]
theorem precomp_comp (f : Y → X) (g : Z → Y) (φ : BoundedFunction X) :
    precomp g (precomp f φ) = precomp (f ∘ g) φ := by
  ext z
  rfl

@[simp, grind =]
theorem precomp_zero (f : Y → X) :
    precomp f (0 : BoundedFunction X) = 0 := by
  ext y
  rfl

@[simp, grind =]
theorem precomp_add (f : Y → X) (φ ψ : BoundedFunction X) :
    precomp f (φ + ψ) = precomp f φ + precomp f ψ := by
  ext y
  rfl

@[simp, grind =]
theorem precomp_sub (f : Y → X) (φ ψ : BoundedFunction X) :
    precomp f (φ - ψ) = precomp f φ - precomp f ψ := by
  ext y
  rfl

@[simp, grind =]
theorem precomp_neg (f : Y → X) (φ : BoundedFunction X) :
    precomp f (-φ) = -precomp f φ := by
  ext y
  rfl

@[simp, grind =]
theorem precomp_smul (f : Y → X) (c : ℝ) (φ : BoundedFunction X) :
    precomp f (c • φ) = c • precomp f φ := by
  ext y
  rfl

@[simp, grind =]
theorem precomp_one (f : Y → X) :
    precomp f (1 : BoundedFunction X) = 1 := by
  ext y
  rfl

@[simp, grind =]
theorem precomp_mul (f : Y → X) (φ ψ : BoundedFunction X) :
    precomp f (φ * ψ) = precomp f φ * precomp f ψ := by
  ext y
  rfl

/-- Precomposition along any map `f : Y → X` does not increase the uniform norm. -/
theorem norm_precomp_le (f : Y → X) (φ : BoundedFunction X) :
    ‖precomp f φ‖ ≤ ‖φ‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun y ↦ ?_
  simpa only [precomp_apply] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ (f y)

/-- Precomposition along a surjective map preserves the uniform norm. -/
theorem norm_precomp_eq_of_surjective {f : Y → X} (hf : Function.Surjective f)
    (φ : BoundedFunction X) :
    ‖precomp f φ‖ = ‖φ‖ := by
  refine le_antisymm (norm_precomp_le f φ) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := hf x
  simpa only [precomp_apply] using lp.norm_apply_le_norm ENNReal.top_ne_zero (precomp f φ) y

/-- Precomposition along a bijection preserves the uniform norm. -/
@[simp]
theorem norm_precomp_equiv (e : Y ≃ X) (φ : BoundedFunction X) :
    ‖precomp e φ‖ = ‖φ‖ :=
  norm_precomp_eq_of_surjective e.surjective φ

/-- Precomposition along `f : Y → X` as an `ℝ`-linear map. -/
@[expose]
noncomputable def precompLinearMap (f : Y → X) : BoundedFunction X →ₗ[ℝ] BoundedFunction Y where
  toFun := precomp f
  map_add' := precomp_add f
  map_smul' := precomp_smul f

@[simp]
theorem precompLinearMap_apply (f : Y → X) (φ : BoundedFunction X) :
    precompLinearMap f φ = precomp f φ :=
  rfl

end Precomp

section ConstAndIndicator

variable {X Y : Type*}

/-- Constant bounded function with value `c : ℝ` on `X`. -/
@[expose] noncomputable def const (c : ℝ) : BoundedFunction X :=
  ⟨fun _ ↦ c, memℓp_infty ⟨|c|, by rintro _ ⟨_, rfl⟩; simp⟩⟩

@[simp, grind =]
theorem const_apply (c : ℝ) (x : X) :
    (const c : BoundedFunction X) x = c :=
  rfl

/-- On any domain, the uniform norm of `const c` is at most `|c|`. -/
theorem norm_const_le (c : ℝ) :
    ‖(const c : BoundedFunction X)‖ ≤ |c| := by
  refine lp.norm_le_of_forall_le (abs_nonneg c) fun x ↦ ?_
  simp [Real.norm_eq_abs]

/-- On a nonempty domain, the uniform norm of `const c` equals `|c|`. -/
@[simp]
theorem norm_const_of_nonempty [Nonempty X] (c : ℝ) :
    ‖(const c : BoundedFunction X)‖ = |c| := by
  refine le_antisymm (norm_const_le c) ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero
    (const c : BoundedFunction X) x₀

@[simp, grind =]
theorem precomp_const (f : Y → X) (c : ℝ) :
    precomp f (const c : BoundedFunction X) = const c :=
  rfl

/-- Bounded scalar multiple of the indicator function of a set `s : Set X`. -/
@[expose] noncomputable def indicator (s : Set X) (c : ℝ) : BoundedFunction X :=
  ⟨s.indicator (fun _ ↦ c), memℓp_infty ⟨|c|, by
    rintro _ ⟨x, rfl⟩
    classical
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]⟩⟩

@[simp, grind =]
theorem indicator_apply (s : Set X) (c : ℝ) (x : X) :
    indicator s c x = s.indicator (fun _ ↦ c) x :=
  rfl

/-- The uniform norm of `indicator s c` is at most `|c|`. -/
theorem norm_indicator_le (s : Set X) (c : ℝ) :
    ‖indicator s c‖ ≤ |c| := by
  refine lp.norm_le_of_forall_le (abs_nonneg c) fun x ↦ ?_
  classical
  by_cases hx : x ∈ s <;> simp [Real.norm_eq_abs, hx]

@[simp, grind =]
theorem precomp_indicator (f : Y → X) (s : Set X) (c : ℝ) :
    precomp f (indicator s c) = indicator (f ⁻¹' s) c := by
  ext y
  rfl

end ConstAndIndicator

section Lattice

variable {X Y : Type*}

/-- Pointwise supremum `max (φ x) (ψ x)` of two bounded real-valued functions. -/
@[expose] noncomputable def pointwiseSup (φ ψ : BoundedFunction X) : BoundedFunction X :=
  ⟨fun x ↦ max (φ x) (ψ x), memℓp_infty ⟨max ‖φ‖ ‖ψ‖, by
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hφ : |φ x| ≤ ‖φ‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ x
    have hψ : |ψ x| ≤ ‖ψ‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero ψ x
    rw [Real.norm_eq_abs]
    rcases le_total (φ x) (ψ x) with h | h
    · simpa [max_eq_right h] using hψ.trans (le_max_right _ _)
    · simpa [max_eq_left h] using hφ.trans (le_max_left _ _)⟩⟩

/-- Pointwise infimum `min (φ x) (ψ x)` of two bounded real-valued functions. -/
@[expose] noncomputable def pointwiseInf (φ ψ : BoundedFunction X) : BoundedFunction X :=
  ⟨fun x ↦ min (φ x) (ψ x), memℓp_infty ⟨max ‖φ‖ ‖ψ‖, by
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hφ : |φ x| ≤ ‖φ‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ x
    have hψ : |ψ x| ≤ ‖ψ‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero ψ x
    rw [Real.norm_eq_abs]
    rcases le_total (φ x) (ψ x) with h | h
    · simpa [min_eq_left h] using hφ.trans (le_max_left _ _)
    · simpa [min_eq_right h] using hψ.trans (le_max_right _ _)⟩⟩

@[simp, grind =]
theorem pointwiseSup_apply (φ ψ : BoundedFunction X) (x : X) :
    pointwiseSup φ ψ x = max (φ x) (ψ x) :=
  rfl

@[simp, grind =]
theorem pointwiseInf_apply (φ ψ : BoundedFunction X) (x : X) :
    pointwiseInf φ ψ x = min (φ x) (ψ x) :=
  rfl

@[simp, grind =]
theorem precomp_pointwiseSup (f : Y → X) (φ ψ : BoundedFunction X) :
    precomp f (pointwiseSup φ ψ) = pointwiseSup (precomp f φ) (precomp f ψ) :=
  rfl

@[simp, grind =]
theorem precomp_pointwiseInf (f : Y → X) (φ ψ : BoundedFunction X) :
    precomp f (pointwiseInf φ ψ) = pointwiseInf (precomp f φ) (precomp f ψ) :=
  rfl

private lemma max_sub_max_le (a₁ a₂ b₁ b₂ : ℝ) :
    max a₁ b₁ - max a₂ b₂ ≤ max |a₁ - a₂| |b₁ - b₂| := by
  refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
  · calc a₁ = (a₁ - a₂) + a₂ := by ring
      _ ≤ max |a₁ - a₂| |b₁ - b₂| + max a₂ b₂ :=
        add_le_add ((le_abs_self _).trans (le_max_left _ _)) (le_max_left _ _)
  · calc b₁ = (b₁ - b₂) + b₂ := by ring
      _ ≤ max |a₁ - a₂| |b₁ - b₂| + max a₂ b₂ :=
        add_le_add ((le_abs_self _).trans (le_max_right _ _)) (le_max_right _ _)

private lemma abs_max_sub_max_le (a₁ a₂ b₁ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| :=
  abs_sub_le_iff.mpr
    ⟨max_sub_max_le a₁ a₂ b₁ b₂, by simpa only [abs_sub_comm] using max_sub_max_le a₂ a₁ b₂ b₁⟩

private lemma min_sub_min_le (a₁ a₂ b₁ b₂ : ℝ) :
    min a₁ b₁ - min a₂ b₂ ≤ max |a₁ - a₂| |b₁ - b₂| := by
  refine sub_le_iff_le_add.mpr ?_
  rcases le_total a₂ b₂ with h | h
  · rw [min_eq_left h]
    calc min a₁ b₁ ≤ a₁ := min_le_left _ _
      _ = (a₁ - a₂) + a₂ := by ring
      _ ≤ max |a₁ - a₂| |b₁ - b₂| + a₂ := by
        gcongr
        exact (le_abs_self _).trans (le_max_left _ _)
  · rw [min_eq_right h]
    calc min a₁ b₁ ≤ b₁ := min_le_right _ _
      _ = (b₁ - b₂) + b₂ := by ring
      _ ≤ max |a₁ - a₂| |b₁ - b₂| + b₂ := by
        gcongr
        exact (le_abs_self _).trans (le_max_right _ _)

private lemma abs_min_sub_min_le (a₁ a₂ b₁ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| :=
  abs_sub_le_iff.mpr
    ⟨min_sub_min_le a₁ a₂ b₁ b₂, by simpa only [abs_sub_comm] using min_sub_min_le a₂ a₁ b₂ b₁⟩

/-- Uniform distance bound for pointwise suprema of bounded functions. -/
theorem norm_pointwiseSup_sub_le (φ₁ φ₂ ψ₁ ψ₂ : BoundedFunction X) :
    ‖pointwiseSup φ₁ ψ₁ - pointwiseSup φ₂ ψ₂‖ ≤ max ‖φ₁ - φ₂‖ ‖ψ₁ - ψ₂‖ := by
  refine lp.norm_le_of_forall_le (le_trans (norm_nonneg _) (le_max_left _ _)) fun x ↦ ?_
  rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, pointwiseSup_apply, pointwiseSup_apply]
  have h1 : |φ₁ x - φ₂ x| ≤ ‖φ₁ - φ₂‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (φ₁ - φ₂) x
  have h2 : |ψ₁ x - ψ₂ x| ≤ ‖ψ₁ - ψ₂‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (ψ₁ - ψ₂) x
  exact (abs_max_sub_max_le _ _ _ _).trans (max_le_max h1 h2)

/-- Uniform distance bound for pointwise infima of bounded functions. -/
theorem norm_pointwiseInf_sub_le (φ₁ φ₂ ψ₁ ψ₂ : BoundedFunction X) :
    ‖pointwiseInf φ₁ ψ₁ - pointwiseInf φ₂ ψ₂‖ ≤ max ‖φ₁ - φ₂‖ ‖ψ₁ - ψ₂‖ := by
  refine lp.norm_le_of_forall_le (le_trans (norm_nonneg _) (le_max_left _ _)) fun x ↦ ?_
  rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, pointwiseInf_apply, pointwiseInf_apply]
  have h1 : |φ₁ x - φ₂ x| ≤ ‖φ₁ - φ₂‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (φ₁ - φ₂) x
  have h2 : |ψ₁ x - ψ₂ x| ≤ ‖ψ₁ - ψ₂‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (ψ₁ - ψ₂) x
  exact (abs_min_sub_min_le _ _ _ _).trans (max_le_max h1 h2)

end Lattice

section NormAndFinite

/-- Any real-valued function on a finite type `X` belongs to `BoundedFunction X`. -/
@[expose] def ofFinite {X : Type*} [Finite X] (φ : X → ℝ) : BoundedFunction X :=
  ⟨φ, Memℓp.all (p := ⊤) φ⟩

@[simp, grind =]
theorem ofFinite_apply {X : Type*} [Finite X] (φ : X → ℝ) (x : X) :
    ofFinite φ x = φ x :=
  rfl

/-- For a finite domain `X`, `BoundedFunction X` is linearly equivalent to `X → ℝ`. -/
@[expose] def equivFunOfFinite (X : Type*) [Finite X] : BoundedFunction X ≃ₗ[ℝ] (X → ℝ) where
  toFun := (⇑)
  invFun := ofFinite
  left_inv φ := by ext x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem equivFunOfFinite_apply {X : Type*} [Finite X] (φ : BoundedFunction X) :
    equivFunOfFinite X φ = ⇑φ :=
  rfl

@[simp]
theorem equivFunOfFinite_symm_apply {X : Type*} [Finite X] (φ : X → ℝ) :
    (equivFunOfFinite X).symm φ = ofFinite φ :=
  rfl

/-- The uniform norm on `BoundedFunction X` equals `sSup (Set.range fun x ↦ |φ x|)`. -/
theorem norm_eq_sSup_abs {X : Type*} (φ : BoundedFunction X) :
    ‖φ‖ = sSup (Set.range fun x : X ↦ |φ x|) := by
  simp only [lp.norm_eq_ciSup, Real.norm_eq_abs]
  rfl

/-- For `0 ≤ C`, `‖φ‖ ≤ C` if and only if `|φ x| ≤ C` for all `x : X`. -/
theorem norm_le_iff_of_nonneg {X : Type*} {φ : BoundedFunction X} {C : ℝ} (hC : 0 ≤ C) :
    ‖φ‖ ≤ C ↔ ∀ x : X, |φ x| ≤ C := by
  constructor
  · intro h x
    simpa [Real.norm_eq_abs] using (lp.norm_apply_le_norm ENNReal.top_ne_zero φ x).trans h
  · intro h
    refine lp.norm_le_of_forall_le hC fun x ↦ ?_
    simpa [Real.norm_eq_abs] using h x

/-- The extended distance between two bounded functions equals the supremum of pointwise
extended distances. -/
theorem edist_eq_iSup_edist {X : Type*} (φ ψ : BoundedFunction X) :
    edist φ ψ = ⨆ x : X, edist (φ x) (ψ x) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [lp.eq_zero' φ, lp.eq_zero' ψ]
  · simp only [edist_dist, dist_eq_norm, lp.norm_eq_ciSup, Real.norm_eq_abs,
      lp.coeFn_sub, Pi.sub_apply]
    refine le_antisymm ?_ (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal
      (le_ciSup (by simpa [Real.norm_eq_abs] using (lp.memℓp (φ - ψ)).bddAbove) x))
    by_cases htop : (⨆ x : X, ENNReal.ofReal |φ x - ψ x|) = ⊤
    · simp [htop]
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      exact ciSup_le fun x ↦ (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun y : X ↦ ENNReal.ofReal |φ y - ψ y|) x)

end NormAndFinite

end BoundedFunction

/-! ### `Φ`-Preserving Automorphism Subgroup and Right Isometric Action -/

/-- The subgroup of permutations `g : Equiv.Perm X` preserving `Φ : Set (BoundedFunction X)`
under two-sided precomposition. -/
def autPhiSubgroup {X : Type*} (Φ : Set (BoundedFunction X)) : Subgroup (Equiv.Perm X) where
  carrier := { g : Equiv.Perm X |
    ∀ φ ∈ Φ, BoundedFunction.precomp g φ ∈ Φ ∧ BoundedFunction.precomp g.symm φ ∈ Φ }
  one_mem' φ hφ := by
    have h1 : ⇑(1 : Equiv.Perm X).symm = id := rfl
    simpa [h1] using hφ
  mul_mem' {g₁ g₂} hg₁ hg₂ φ hφ := by
    refine ⟨?_, ?_⟩
    · have h1 : BoundedFunction.precomp g₁ φ ∈ Φ := (hg₁ φ hφ).1
      simpa [Equiv.Perm.coe_mul, BoundedFunction.precomp_comp] using (hg₂ _ h1).1
    · have h2 : BoundedFunction.precomp g₂.symm φ ∈ Φ := (hg₂ φ hφ).2
      have hm : ⇑(g₁ * g₂).symm = ⇑g₂.symm ∘ ⇑g₁.symm := by
        rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.coe_mul]
        rfl
      simpa [hm, BoundedFunction.precomp_comp] using (hg₁ _ h2).2
  inv_mem' {g} hg φ hφ := by
    have hinv : (g⁻¹ : Equiv.Perm X).symm = g := rfl
    simpa [hinv] using (hg φ hφ).symm

@[grind =]
theorem mem_autPhiSubgroup_iff {X : Type*} (Φ : Set (BoundedFunction X)) (g : Equiv.Perm X) :
    g ∈ autPhiSubgroup Φ ↔
      ∀ φ ∈ Φ, BoundedFunction.precomp g φ ∈ Φ ∧ BoundedFunction.precomp g.symm φ ∈ Φ :=
  Iff.rfl

@[simp]
theorem autPhiSubgroup_univ (X : Type*) :
    autPhiSubgroup (Set.univ : Set (BoundedFunction X)) = ⊤ := by
  ext g
  simp [mem_autPhiSubgroup_iff]

/-- Right precomposition by `g : autPhiSubgroup Φ` as a surjective isometry of `Φ`. -/
@[expose] noncomputable def autPhiRightIsometry {X : Type*} {Φ : Set (BoundedFunction X)}
    (g : autPhiSubgroup Φ) : Φ ≃ᵢ Φ where
  toFun φ := ⟨BoundedFunction.precomp g.1 φ.1, ((mem_autPhiSubgroup_iff Φ g.1).mp g.2 φ.1 φ.2).1⟩
  invFun φ :=
    ⟨BoundedFunction.precomp g.1.symm φ.1, ((mem_autPhiSubgroup_iff Φ g.1).mp g.2 φ.1 φ.2).2⟩
  left_inv φ := by ext x; simp
  right_inv φ := by ext x; simp
  isometry_toFun := Isometry.of_dist_eq fun φ₁ φ₂ ↦ by
    simp only [Subtype.dist_eq, dist_eq_norm, ← BoundedFunction.precomp_sub,
      BoundedFunction.norm_precomp_equiv]

@[simp]
theorem autPhiRightIsometry_apply {X : Type*} {Φ : Set (BoundedFunction X)}
    (g : autPhiSubgroup Φ) (φ : Φ) :
    (autPhiRightIsometry g φ : BoundedFunction X) = BoundedFunction.precomp g.1 φ.1 :=
  rfl

@[simp]
theorem autPhiRightIsometry_symm_apply {X : Type*} {Φ : Set (BoundedFunction X)}
    (g : autPhiSubgroup Φ) (φ : Φ) :
    ((autPhiRightIsometry g).symm φ : BoundedFunction X) =
      BoundedFunction.precomp g.1.symm φ.1 :=
  rfl

@[simp]
theorem autPhiRightIsometry_one {X : Type*} {Φ : Set (BoundedFunction X)} :
    autPhiRightIsometry (1 : autPhiSubgroup Φ) = IsometryEquiv.refl Φ := by
  ext φ x
  simp only [autPhiRightIsometry_apply, OneMemClass.coe_one, Equiv.Perm.coe_one,
    BoundedFunction.precomp_id]
  rfl

@[simp]
theorem autPhiRightIsometry_mul {X : Type*} {Φ : Set (BoundedFunction X)}
    (g₁ g₂ : autPhiSubgroup Φ) :
    autPhiRightIsometry (g₁ * g₂) =
      (autPhiRightIsometry g₁).trans (autPhiRightIsometry g₂) := by
  ext φ
  simp

/-- When `X` is finite, forward stability `∀ φ ∈ Φ, BoundedFunction.precomp g φ ∈ Φ`
characterizes membership in `autPhiSubgroup Φ`. -/
theorem autPhiSubgroup_eq_of_finite {X : Type*} [Finite X] (Φ : Set (BoundedFunction X)) :
    (autPhiSubgroup Φ : Set (Equiv.Perm X)) =
      { g : Equiv.Perm X | ∀ φ ∈ Φ, BoundedFunction.precomp g φ ∈ Φ } := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_autPhiSubgroup_iff]
  refine ⟨fun h φ hφ ↦ (h φ hφ).1, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  have hpow : ∀ k : ℕ, ∀ φ ∈ Φ, BoundedFunction.precomp (g ^ k) φ ∈ Φ := by
    intro k
    induction k with
    | zero =>
      intro φ hφ
      simpa using hφ
    | succ k ih =>
      intro φ hφ
      rw [pow_succ, Equiv.Perm.coe_mul, ← BoundedFunction.precomp_comp]
      exact h _ (ih φ hφ)
  have hinv : g.symm = g ^ m := by
    change g⁻¹ = g ^ m
    refine inv_eq_of_mul_eq_one_right ?_
    have hg1 : g ^ (m + 1) = 1 := by
      rw [← Nat.succ_eq_add_one, ← hm]
      exact pow_orderOf_eq_one g
    rwa [pow_succ'] at hg1
  intro φ hφ
  refine ⟨h φ hφ, ?_⟩
  rw [hinv]
  exact hpow m φ hφ

/-- Pointwise membership characterization of `autPhiSubgroup Φ` when `X` is finite. -/
theorem mem_autPhiSubgroup_iff_of_finite {X : Type*} [Finite X] (Φ : Set (BoundedFunction X))
    (g : Equiv.Perm X) :
    g ∈ autPhiSubgroup Φ ↔ ∀ φ ∈ Φ, BoundedFunction.precomp g φ ∈ Φ := by
  simpa only [SetLike.mem_coe, Set.mem_ofPred_eq] using
    Set.ext_iff.mp (autPhiSubgroup_eq_of_finite Φ) g

/-- On `ℤ`, forward stability under precomposition does not imply inverse stability: the
backward shift `n ↦ n - 1` maps `Φ = {indicator (Set.Ici (k : ℤ)) 1 | k : ℕ}` into itself,
yet `indicator (Set.Ici 0) 1` precomposed with `g.symm` lies outside `Φ`. -/
theorem exists_precomp_mem_not_inv_mem_int :
    ∃ (Φ : Set (BoundedFunction ℤ)) (g : Equiv.Perm ℤ),
      (∀ φ ∈ Φ, BoundedFunction.precomp g φ ∈ Φ) ∧
        ∃ φ ∈ Φ, BoundedFunction.precomp g.symm φ ∉ Φ := by
  let Φ : Set (BoundedFunction ℤ) :=
    { BoundedFunction.indicator (Set.Ici (k : ℤ)) 1 | k : ℕ }
  let g : Equiv.Perm ℤ :=
    ⟨fun n ↦ n - 1, fun n ↦ n + 1, fun n ↦ by dsimp; omega, fun n ↦ by dsimp; omega⟩
  refine ⟨Φ, g, ?_, BoundedFunction.indicator (Set.Ici (0 : ℤ)) 1, ⟨0, rfl⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    ext n
    simp only [BoundedFunction.precomp_apply, BoundedFunction.indicator_apply,
      Set.indicator_apply, Set.mem_Ici]
    change (if ((k + 1 : ℕ) : ℤ) ≤ n then (1 : ℝ) else 0) = if (k : ℤ) ≤ n - 1 then 1 else 0
    split_ifs <;> first | rfl | omega
  · rintro ⟨k, hk⟩
    have hval := congr_arg (fun ψ : BoundedFunction ℤ ↦ ψ (-1 : ℤ)) hk
    simp only [BoundedFunction.precomp_apply, BoundedFunction.indicator_apply,
      Set.indicator_apply, Set.mem_Ici] at hval
    change (if (k : ℤ) ≤ -1 then (1 : ℝ) else 0) = if (0 : ℤ) ≤ -1 + 1 then 1 else 0 at hval
    split_ifs at hval <;> first | omega | norm_num at hval

/-! ### Perception Pairs -/

/-- A perception pair `(Φ, G)` on `X` consists of a set `obs : Set (BoundedFunction X)` of
observables together with a subgroup `group ≤ autPhiSubgroup obs` of `obs`-preserving
permutations of `X`. -/
@[ext]
structure PerceptionPair (X : Type*) where
  /-- The set of bounded real-valued observables on `X`. -/
  obs : Set (BoundedFunction X)
  /-- The equivariance subgroup of permutations of `X`. -/
  group : Subgroup (Equiv.Perm X)
  /-- Every permutation in `group` preserves `obs` under two-sided precomposition. -/
  group_le : group ≤ autPhiSubgroup obs

namespace PerceptionPair

section Basic

variable {X : Type*} (P : PerceptionPair X)

/-- Every permutation in `P.group` belongs to `autPhiSubgroup P.obs`. -/
theorem mem_autPhiSubgroup {g : Equiv.Perm X} (hg : g ∈ P.group) :
    g ∈ autPhiSubgroup P.obs :=
  P.group_le hg

/-- Observables in `P.obs` are stable under precomposition by elements of `P.group`. -/
theorem precomp_mem {g : Equiv.Perm X} (hg : g ∈ P.group)
    {φ : BoundedFunction X} (hφ : φ ∈ P.obs) :
    BoundedFunction.precomp g φ ∈ P.obs :=
  (P.mem_autPhiSubgroup hg φ hφ).1

/-- Observables in `P.obs` are stable under precomposition by inverses of elements of `P.group`. -/
theorem precomp_inv_mem {g : Equiv.Perm X} (hg : g ∈ P.group)
    {φ : BoundedFunction X} (hφ : φ ∈ P.obs) :
    BoundedFunction.precomp ⇑g⁻¹ φ ∈ P.obs :=
  (P.mem_autPhiSubgroup hg φ hφ).2

/-- The right action of `g : P.group` on observables `φ : P.obs` by precomposition. -/
@[expose] noncomputable def precomp (g : P.group) (φ : P.obs) : P.obs :=
  ⟨BoundedFunction.precomp g.1 φ.1, P.precomp_mem g.2 φ.2⟩

@[simp, grind =]
theorem coe_precomp (g : P.group) (φ : P.obs) :
    (P.precomp g φ : BoundedFunction X) = BoundedFunction.precomp g.1 φ.1 :=
  rfl

@[simp, grind =]
theorem precomp_one (φ : P.obs) :
    P.precomp 1 φ = φ := by
  ext x
  simp

@[simp, grind =]
theorem precomp_mul (g₁ g₂ : P.group) (φ : P.obs) :
    P.precomp (g₁ * g₂) φ = P.precomp g₂ (P.precomp g₁ φ) := by
  ext x
  simp

@[simp]
theorem precomp_inv_precomp (g : P.group) (φ : P.obs) :
    P.precomp g⁻¹ (P.precomp g φ) = φ := by
  ext x
  simp

@[simp]
theorem precomp_precomp_inv (g : P.group) (φ : P.obs) :
    P.precomp g (P.precomp g⁻¹ φ) = φ := by
  ext x
  simp

/-- Precomposition by `g : P.group` acts as an isometry on `P.obs`. -/
theorem isometry_precomp (g : P.group) : Isometry (P.precomp g) :=
  Isometry.of_dist_eq fun φ₁ φ₂ ↦ by
    simp only [Subtype.dist_eq, dist_eq_norm, coe_precomp, ← BoundedFunction.precomp_sub,
      BoundedFunction.norm_precomp_equiv]

end Basic

/-- The full perception pair `(ℝ_b^X, Aut(X))` on `X`. -/
@[expose] def full (X : Type*) : PerceptionPair X where
  obs := Set.univ
  group := ⊤
  group_le := by simp

@[simp]
theorem full_obs (X : Type*) : (full X).obs = Set.univ :=
  rfl

@[simp]
theorem full_group (X : Type*) : (full X).group = ⊤ :=
  rfl

/-- The perception pair `(ℝ_b^X, G)` associated with an arbitrary subgroup `G ≤ Aut(X)`. -/
@[expose] def ofSubgroup (X : Type*) (G : Subgroup (Equiv.Perm X)) : PerceptionPair X where
  obs := Set.univ
  group := G
  group_le := by simp

@[simp]
theorem ofSubgroup_obs (X : Type*) (G : Subgroup (Equiv.Perm X)) :
    (ofSubgroup X G).obs = Set.univ :=
  rfl

@[simp]
theorem ofSubgroup_group (X : Type*) (G : Subgroup (Equiv.Perm X)) :
    (ofSubgroup X G).group = G :=
  rfl

end PerceptionPair

/-! ### Extended Pseudometrics `domainEDist` and `autEDist` -/

/-- The extended pseudometric `D_X` on `X` induced by a set of bounded observables `Φ`:
`domainEDist Φ x₁ x₂ = ⨆ φ : Φ, edist (φ.1 x₁) (φ.1 x₂)`. -/
noncomputable def domainEDist {X : Type*} (Φ : Set (BoundedFunction X)) (x₁ x₂ : X) : ℝ≥0∞ :=
  ⨆ φ : Φ, edist (φ.1 x₁) (φ.1 x₂)

/-- The extended pseudometric `D_Aut` on `Equiv.Perm X` induced by `Φ`:
`autEDist Φ f g = ⨆ φ : Φ, edist (BoundedFunction.precomp f φ.1) ...`. -/
noncomputable def autEDist {X : Type*} (Φ : Set (BoundedFunction X)) (f g : Equiv.Perm X) :
    ℝ≥0∞ :=
  ⨆ φ : Φ, edist (BoundedFunction.precomp f φ.1) (BoundedFunction.precomp g φ.1)

@[simp]
theorem domainEDist_self {X : Type*} (Φ : Set (BoundedFunction X)) (x : X) :
    domainEDist Φ x x = 0 := by
  simp [domainEDist]

theorem domainEDist_comm {X : Type*} (Φ : Set (BoundedFunction X)) (x₁ x₂ : X) :
    domainEDist Φ x₁ x₂ = domainEDist Φ x₂ x₁ := by
  simp only [domainEDist, edist_comm]

theorem domainEDist_triangle {X : Type*} (Φ : Set (BoundedFunction X)) (x₁ x₂ x₃ : X) :
    domainEDist Φ x₁ x₃ ≤ domainEDist Φ x₁ x₂ + domainEDist Φ x₂ x₃ := by
  refine iSup_le fun φ ↦ ?_
  exact (edist_triangle (φ.1 x₁) (φ.1 x₂) (φ.1 x₃)).trans
    (add_le_add (le_iSup (fun ψ : Φ ↦ edist (ψ.1 x₁) (ψ.1 x₂)) φ)
      (le_iSup (fun ψ : Φ ↦ edist (ψ.1 x₂) (ψ.1 x₃)) φ))

/-- Every observable `φ ∈ Φ` is `1`-Lipschitz (non-expansive) with respect to `domainEDist Φ`. -/
theorem edist_apply_le_domainEDist {X : Type*} {Φ : Set (BoundedFunction X)}
    {φ : BoundedFunction X} (hφ : φ ∈ Φ) (x₁ x₂ : X) :
    edist (φ x₁) (φ x₂) ≤ domainEDist Φ x₁ x₂ :=
  le_iSup (fun ψ : Φ ↦ edist (ψ.1 x₁) (ψ.1 x₂)) ⟨φ, hφ⟩

theorem domainEDist_eq_zero_iff {X : Type*} (Φ : Set (BoundedFunction X)) (x₁ x₂ : X) :
    domainEDist Φ x₁ x₂ = 0 ↔ ∀ φ ∈ Φ, φ x₁ = φ x₂ := by
  simp [domainEDist, edist_eq_zero]

/-- If the pointwise oscillation `{dist (φ x₁) (φ x₂) | φ ∈ Φ}` is bounded above, then
`domainEDist Φ x₁ x₂ < ⊤`. -/
theorem domainEDist_lt_top_of_bddAbove_dist {X : Type*} {Φ : Set (BoundedFunction X)}
    {x₁ x₂ : X} (h : BddAbove (Set.range fun φ : Φ ↦ dist (φ.1 x₁) (φ.1 x₂))) :
    domainEDist Φ x₁ x₂ < ⊤ := by
  obtain ⟨M, hM⟩ := h
  refine (iSup_le fun φ ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hM ⟨φ, rfl⟩)

/-- If `Φ` is uniformly norm-bounded (`BddAbove (norm '' Φ)`), then `domainEDist Φ x₁ x₂ < ⊤`
for all `x₁, x₂ : X`. -/
theorem domainEDist_lt_top_of_bddAbove {X : Type*} {Φ : Set (BoundedFunction X)}
    (hΦ : BddAbove (norm '' Φ)) (x₁ x₂ : X) :
    domainEDist Φ x₁ x₂ < ⊤ := by
  obtain ⟨M, hM⟩ := hΦ
  refine domainEDist_lt_top_of_bddAbove_dist ⟨2 * M, ?_⟩
  rintro _ ⟨φ, rfl⟩
  dsimp only
  have hφ : ‖φ.1‖ ≤ M := hM ⟨φ.1, φ.2, rfl⟩
  have hx₁ : |φ.1 x₁| ≤ M := by
    simpa [Real.norm_eq_abs] using (lp.norm_apply_le_norm ENNReal.top_ne_zero φ.1 x₁).trans hφ
  have hx₂ : |φ.1 x₂| ≤ M := by
    simpa [Real.norm_eq_abs] using (lp.norm_apply_le_norm ENNReal.top_ne_zero φ.1 x₂).trans hφ
  rw [Real.dist_eq]
  linarith [abs_sub (φ.1 x₁) (φ.1 x₂)]

/-- Every `g ∈ autPhiSubgroup Φ` is an isometry of `(X, domainEDist Φ)`. -/
theorem domainEDist_map_autPhi {X : Type*} {Φ : Set (BoundedFunction X)}
    {g : Equiv.Perm X} (hg : g ∈ autPhiSubgroup Φ) (x₁ x₂ : X) :
    domainEDist Φ (g x₁) (g x₂) = domainEDist Φ x₁ x₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ ↦ ?_
    have hmem : BoundedFunction.precomp g φ.1 ∈ Φ := (hg φ.1 φ.2).1
    simpa [BoundedFunction.precomp_apply] using edist_apply_le_domainEDist hmem x₁ x₂
  · refine iSup_le fun φ ↦ ?_
    have hmem : BoundedFunction.precomp g.symm φ.1 ∈ Φ := (hg φ.1 φ.2).2
    simpa [BoundedFunction.precomp_apply] using edist_apply_le_domainEDist hmem (g x₁) (g x₂)

/-- Supremum interchange identity `autEDist Φ f g = ⨆ x : X, domainEDist Φ (f x) (g x)`. -/
theorem autEDist_eq_iSup_domainEDist {X : Type*} (Φ : Set (BoundedFunction X))
    (f g : Equiv.Perm X) :
    autEDist Φ f g = ⨆ x : X, domainEDist Φ (f x) (g x) := by
  simp only [autEDist, BoundedFunction.edist_eq_iSup_edist, BoundedFunction.precomp_apply,
    domainEDist]
  exact iSup_comm

@[simp]
theorem autEDist_self {X : Type*} (Φ : Set (BoundedFunction X)) (f : Equiv.Perm X) :
    autEDist Φ f f = 0 := by
  simp [autEDist]

theorem autEDist_comm {X : Type*} (Φ : Set (BoundedFunction X)) (f g : Equiv.Perm X) :
    autEDist Φ f g = autEDist Φ g f := by
  simp only [autEDist, edist_comm]

theorem autEDist_triangle {X : Type*} (Φ : Set (BoundedFunction X)) (f g h : Equiv.Perm X) :
    autEDist Φ f h ≤ autEDist Φ f g + autEDist Φ g h := by
  refine iSup_le fun φ ↦ ?_
  exact (edist_triangle (BoundedFunction.precomp f φ.1) (BoundedFunction.precomp g φ.1)
    (BoundedFunction.precomp h φ.1)).trans
    (add_le_add
      (le_iSup (fun ψ : Φ ↦ edist (BoundedFunction.precomp f ψ.1)
        (BoundedFunction.precomp g ψ.1)) φ)
      (le_iSup (fun ψ : Φ ↦ edist (BoundedFunction.precomp g ψ.1)
        (BoundedFunction.precomp h ψ.1)) φ))

/-- Left invariance of `autEDist Φ` under multiplication by `h ∈ autPhiSubgroup Φ`. -/
theorem autEDist_mul_left {X : Type*} {Φ : Set (BoundedFunction X)}
    {h : Equiv.Perm X} (hh : h ∈ autPhiSubgroup Φ) (f g : Equiv.Perm X) :
    autEDist Φ (h * f) (h * g) = autEDist Φ f g := by
  simp only [autEDist_eq_iSup_domainEDist, Equiv.Perm.mul_apply, domainEDist_map_autPhi hh]

/-- Right invariance of `autEDist Φ` under multiplication by any permutation `h : Equiv.Perm X`. -/
theorem autEDist_mul_right {X : Type*} (Φ : Set (BoundedFunction X))
    (f g h : Equiv.Perm X) :
    autEDist Φ (f * h) (g * h) = autEDist Φ f g := by
  simp only [autEDist_eq_iSup_domainEDist, Equiv.Perm.mul_apply]
  exact h.surjective.iSup_comp fun y ↦ domainEDist Φ (f y) (g y)

/-- Inversion invariance of `autEDist Φ` when `f ∈ autPhiSubgroup Φ`. -/
theorem autEDist_inv {X : Type*} {Φ : Set (BoundedFunction X)}
    {f g : Equiv.Perm X} (hf : f ∈ autPhiSubgroup Φ) :
    autEDist Φ f⁻¹ g⁻¹ = autEDist Φ f g := by
  calc
    autEDist Φ f⁻¹ g⁻¹ = autEDist Φ (f * f⁻¹) (f * g⁻¹) :=
      (autEDist_mul_left hf f⁻¹ g⁻¹).symm
    _ = autEDist Φ 1 (f * g⁻¹) := by simp
    _ = autEDist Φ (1 * g) ((f * g⁻¹) * g) :=
      (autEDist_mul_right Φ 1 (f * g⁻¹) g).symm
    _ = autEDist Φ g f := by simp [mul_assoc]
    _ = autEDist Φ f g := autEDist_comm Φ g f

/-- When `Φ` separates points of `X`, `domainEDist Φ` is an extended metric (`0` iff equal). -/
theorem domainEDist_eq_zero_iff_of_separates {X : Type*} {Φ : Set (BoundedFunction X)}
    (hsep : ∀ x₁ x₂ : X, (∀ φ ∈ Φ, φ x₁ = φ x₂) → x₁ = x₂) (x₁ x₂ : X) :
    domainEDist Φ x₁ x₂ = 0 ↔ x₁ = x₂ :=
  ⟨fun h ↦ hsep x₁ x₂ ((domainEDist_eq_zero_iff Φ x₁ x₂).mp h), by rintro rfl; simp⟩

/-- Inversion invariance of `autEDist Φ` when `g ∈ autPhiSubgroup Φ`. -/
theorem autEDist_inv_of_mem_right {X : Type*} {Φ : Set (BoundedFunction X)}
    {f g : Equiv.Perm X} (hg : g ∈ autPhiSubgroup Φ) :
    autEDist Φ f⁻¹ g⁻¹ = autEDist Φ f g := by
  rw [autEDist_comm, autEDist_inv hg, autEDist_comm]

/-- When `Φ` separates points of `X`, `autEDist Φ` is an extended metric (`0` iff equal). -/
theorem autEDist_eq_zero_iff_of_separates {X : Type*} {Φ : Set (BoundedFunction X)}
    (hsep : ∀ x₁ x₂ : X, (∀ φ ∈ Φ, φ x₁ = φ x₂) → x₁ = x₂) (f g : Equiv.Perm X) :
    autEDist Φ f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact autEDist_self Φ f⟩
  rw [autEDist_eq_iSup_domainEDist, ENNReal.iSup_eq_zero] at h
  ext x
  exact hsep (f x) (g x) ((domainEDist_eq_zero_iff Φ (f x) (g x)).mp (h x))

end PaperLib.EquivariantOperator
