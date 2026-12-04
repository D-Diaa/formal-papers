module

public import TauCeti.RingTheory.NovikovModule.MapRange
public import TauCeti.RingTheory.NovikovSeries.FiniteIndex

/-!
# Functoriality, Torsor Pushforward, and Finite-Index Descent for Novikov Modules

This module develops covariant and contravariant functoriality of completed Novikov modules
`TauCeti.NovikovModule` along generator maps, equivariant torsor pushforwards over rescaled
period homomorphisms, and restriction of scalars along finite-index subgroups of the period group.

* **Covariant generator pushforward (`mapDomain`)**: given a semiring homomorphism `ρ : R →+* R'`
  and a cutoff-proper generator map `ψ : S₁ → S₂` (`CutoffProper F₁ F₂ ψ`, i.e.
  `∀ C', ∃ C, ∀ s₁, C' < F₂ (ψ s₁) → C < F₁ s₁`, satisfied in particular by every upper
  potential-affine bound `F₂ (ψ s₁) ≤ c * F₁ s₁ + B` with `c > 0`), every fibre `ψ ⁻¹' {s₂}` meets
  the support of `a ∈ NovikovModule R F₁` in a finite set without any finite-fibre assumption on
  `ψ`. Summing `ρ (a s₁)` over `ψ ⁻¹' {s₂}` defines a `ρ`-semilinear pushforward `mapDomain ρ ψ hψ`
  satisfying point-mass, `ofFinsupp`, identity, composition, injectivity, surjectivity,
  filtration-shift, continuity, and `kernelMap` comparison laws.
* **Contravariant finite-fibre restriction (`comapDomain`)**: given a finite-fibre map
  `ψ : S₁ → S₂` satisfying a lower potential-affine bound
  `∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁)`, precomposition `b ↦ b ∘ ψ` defines a
  continuous `R`-linear pullback `comapDomain ψ hfib hψ` satisfying point-mass, identity,
  composition, left-inverse, and filtration-shift laws.
* **Equivariant torsor semilinear pushforward (`novikovMapDomain`)**: for finite families of
  `H`-torsors `P₁` and `H'`-torsors `P₂` with equivariant potentials and `φ`-equivariant maps
  `ψ i : P₁ i → P₂ (α i)` over a positively period-rescaling homomorphism `φ : H →+ H'`, the
  induced generator map `torsorMap α ψ` satisfies the upper potential-affine bound (hence
  `CutoffProper`), acts in lift coordinates by `NovikovSeries.mapRingHom ρ φ hφ` twisted by
  lift-change monomials, and defines a `NovikovSeries.mapRingHom ρ φ hφ`-semilinear map
  `novikovMapDomain`.
* **Finite-index subgroup restriction of scalars (`cosetBasis`)**: restricting the canonical
  `NovikovSeries R H N`-module structure along a finite-index subgroup `K ≤ H` yields an explicit
  finite free `NovikovSeries R K (N.comp K.subtype)`-basis `cosetBasis` of translated orbit lifts
  indexed by `ι × (H ⧸ K)` and rank `Nat.card ι * K.index`.

## Main declarations

* `NovikovModule.CutoffProper`, `NovikovModule.cutoffProper_def`, `NovikovModule.cutoffProper_iff`,
  `NovikovModule.mapDomain`, `NovikovModule.finite_support_inter_preimage_singleton`,
  `NovikovModule.finsum_mapDomain_mem`, `NovikovModule.mapDomain_mem_potentialFiltration`,
  `NovikovModule.continuous_mapDomain`, `NovikovModule.mapDomain_eq_kernelMap`.
* `NovikovModule.comapDomain`, `NovikovModule.precomp_mem`,
  `NovikovModule.comapDomain_mapDomain_of_injective`,
  `NovikovModule.comapDomain_mem_potentialFiltration`, `NovikovModule.continuous_comapDomain`.
* `NovikovModule.torsorMap`, `NovikovModule.exists_potential_affine_torsorMap`,
  `NovikovModule.coordinates_mapDomain_torsorMap`, `NovikovModule.mapDomain_torsorMap_smul`,
  `NovikovModule.novikovMapDomain`, `NovikovModule.novikovMapDomain_basis`.
* `NovikovModule.moduleAddSubgroup`, `NovikovModule.cosetCoordinatesLinearEquiv`,
  `NovikovModule.cosetBasis`, `NovikovModule.cosetBasis_apply`,
  `NovikovModule.coeff_cosetBasis_repr`, `NovikovModule.finrank_novikovSeries_addSubgroup`.
-/

@[expose] public section

noncomputable section

open Function Set

namespace NovikovModule

open TauCeti (NovikovModule NovikovSeries)
open TauCeti.NovikovModule
  (basis basis_eq_single_smul continuous_of_forall_mem_potentialFiltration coordinates
    coordinates_basis coordinates_coeff coordinates_smul finite_gt kernelMap
    kernelMap_apply_val mapRange mapRange_apply_val mem_iff mem_potentialFiltration
    module ofFinsupp potentialFiltration potential_eq_sub_vsub single single_smul_apply
    single_val)

/-! ### Cutoff-proper and potential-affine generator map helpers -/

section CutoffProper

variable {S₁ S₂ S₃ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₃ : S₃ → ℝ}

/-- A generator map `ψ : S₁ → S₂` is *cutoff-proper* from `F₁ : S₁ → ℝ` to `F₂ : S₂ → ℝ` if every
strict lower cutoff `C'` on `F₂ ∘ ψ` implies some strict lower cutoff `C` on `F₁`. -/
def CutoffProper (F₁ : S₁ → ℝ) (F₂ : S₂ → ℝ) (ψ : S₁ → S₂) : Prop :=
  ∀ C' : ℝ, ∃ C : ℝ, ∀ s₁, C' < F₂ (ψ s₁) → C < F₁ s₁

/-- Unfolding characterization of `CutoffProper`. -/
theorem cutoffProper_def (F₁ : S₁ → ℝ) (F₂ : S₂ → ℝ) (ψ : S₁ → S₂) :
    CutoffProper F₁ F₂ ψ ↔ ∀ C' : ℝ, ∃ C : ℝ, ∀ s₁, C' < F₂ (ψ s₁) → C < F₁ s₁ := Iff.rfl

/-- Elementwise characterization of `CutoffProper`. -/
@[grind =]
theorem cutoffProper_iff {ψ : S₁ → S₂} :
    CutoffProper F₁ F₂ ψ ↔ ∀ C' : ℝ, ∃ C : ℝ, ∀ s₁, C' < F₂ (ψ s₁) → C < F₁ s₁ := Iff.rfl

/-- The identity map on generators is cutoff-proper for any potential `F₁`. -/
theorem CutoffProper.id (F₁ : S₁ → ℝ) : CutoffProper F₁ F₁ id :=
  fun C' ↦ ⟨C', fun _ h ↦ h⟩

/-- Cutoff-proper generator maps compose. -/
theorem CutoffProper.comp {ψ : S₁ → S₂} {ψ' : S₂ → S₃}
    (hψ' : CutoffProper F₂ F₃ ψ') (hψ : CutoffProper F₁ F₂ ψ) :
    CutoffProper F₁ F₃ (ψ' ∘ ψ) := fun C'' ↦ by
  obtain ⟨C', hC'⟩ := hψ' C''
  obtain ⟨C, hC⟩ := hψ C'
  exact ⟨C, fun s₁ hs₁ ↦ hC s₁ (hC' (ψ s₁) hs₁)⟩

/-- Every upper potential-affine map (`F₂ (ψ s₁) ≤ c * F₁ s₁ + B` with `c > 0`) is cutoff-proper. -/
theorem CutoffProper.of_exists_potential_affine {ψ : S₁ → S₂}
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, F₂ (ψ s₁) ≤ c * F₁ s₁ + B) :
    CutoffProper F₁ F₂ ψ := fun C' ↦ by
  obtain ⟨c, hc, B, hB⟩ := hψ
  refine ⟨(C' - B) / c, fun s₁ hC' ↦ ?_⟩
  rw [div_lt_iff₀ hc, mul_comm]
  linarith [hB s₁]

/-- Every shifted-potential map (`F₂ (ψ s₁) ≤ F₁ s₁ + B`) is cutoff-proper. -/
theorem CutoffProper.of_le_add {ψ : S₁ → S₂} {B : ℝ}
    (hψ : ∀ s₁, F₂ (ψ s₁) ≤ F₁ s₁ + B) :
    CutoffProper F₁ F₂ ψ :=
  fun C' ↦ ⟨C' - B, fun s₁ hC' ↦ by linarith [hψ s₁]⟩

end CutoffProper

section PotentialAffine

variable {S₁ S₂ S₃ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₃ : S₃ → ℝ}

/-- The identity map on generators satisfies the upper potential-affine bound with `c = 1` and
`B = 0`. -/
theorem exists_potential_affine_id (F₁ : S₁ → ℝ) :
    ∃ c > 0, ∃ B : ℝ, ∀ s₁, F₁ (id s₁) ≤ c * F₁ s₁ + B :=
  ⟨1, one_pos, 0, fun s₁ ↦ by simp⟩

/-- A potential shift `F₂ (ψ s₁) ≤ F₁ s₁ + B` gives an upper potential-affine bound with `c = 1`. -/
theorem exists_potential_affine_of_le_add {ψ : S₁ → S₂} {B : ℝ}
    (hψ : ∀ s₁, F₂ (ψ s₁) ≤ F₁ s₁ + B) :
    ∃ c > 0, ∃ B : ℝ, ∀ s₁, F₂ (ψ s₁) ≤ c * F₁ s₁ + B :=
  ⟨1, one_pos, B, fun s₁ ↦ by simpa only [one_mul] using hψ s₁⟩

/-- Upper potential-affine bounds compose: if `ψ` has scale `c` and `ψ'` has scale `c'`, then
`ψ' ∘ ψ` has scale `c' * c`. -/
theorem exists_potential_affine_comp {ψ : S₁ → S₂} {ψ' : S₂ → S₃}
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, F₂ (ψ s₁) ≤ c * F₁ s₁ + B)
    (hψ' : ∃ c > 0, ∃ B : ℝ, ∀ s₂, F₃ (ψ' s₂) ≤ c * F₂ s₂ + B) :
    ∃ c > 0, ∃ B : ℝ, ∀ s₁, F₃ ((ψ' ∘ ψ) s₁) ≤ c * F₁ s₁ + B := by
  obtain ⟨c, hc, B, hB⟩ := hψ
  obtain ⟨c', hc', B', hB'⟩ := hψ'
  refine ⟨c' * c, mul_pos hc' hc, c' * B + B', fun s₁ ↦ ?_⟩
  have h₁ : c' * F₂ (ψ s₁) ≤ c' * (c * F₁ s₁ + B) :=
    mul_le_mul_of_nonneg_left (hB s₁) hc'.le
  have h₂ := hB' (ψ s₁)
  change F₃ (ψ' (ψ s₁)) ≤ c' * c * F₁ s₁ + (c' * B + B')
  linarith

/-- The identity map on generators satisfies the lower potential-affine bound with `c = 1` and
`B = 0`. -/
theorem exists_potential_lower_affine_id (F₁ : S₁ → ℝ) :
    ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₁ (id s₁) :=
  ⟨1, one_pos, 0, fun s₁ ↦ by simp⟩

/-- Lower potential-affine bounds compose across generator maps. -/
theorem exists_potential_lower_affine_comp {ψ : S₁ → S₂} {ψ' : S₂ → S₃}
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    (hψ' : ∃ c > 0, ∃ B : ℝ, ∀ s₂, c * F₂ s₂ - B ≤ F₃ (ψ' s₂)) :
    ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₃ ((ψ' ∘ ψ) s₁) := by
  obtain ⟨c, hc, B, hB⟩ := hψ
  obtain ⟨c', hc', B', hB'⟩ := hψ'
  refine ⟨c' * c, mul_pos hc' hc, c' * B + B', fun s₁ ↦ ?_⟩
  have h₁ : c' * (c * F₁ s₁ - B) ≤ c' * F₂ (ψ s₁) :=
    mul_le_mul_of_nonneg_left (hB s₁) hc'.le
  have h₂ := hB' (ψ s₁)
  change c' * c * F₁ s₁ - (c' * B + B') ≤ F₃ (ψ' (ψ s₁))
  linarith

end PotentialAffine

/-! ### Covariant generator pushforward (`mapDomain`) -/

section MapDomain

variable {R R' R'' S₁ S₂ S₃ : Type*} [Semiring R] [Semiring R'] [Semiring R'']
    {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₃ : S₃ → ℝ}

/-- For any cutoff-proper generator map `ψ : S₁ → S₂`, every fibre `ψ ⁻¹' {s₂}` meets the support
of a completed combination `a ∈ NovikovModule R F₁` in a finite set, without any finite-fibre
assumption on `ψ`. -/
theorem finite_support_inter_preimage_singleton (a : NovikovModule R F₁) {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ) (s₂ : S₂) :
    {s₁ : S₁ | a.val s₁ ≠ 0 ∧ ψ s₁ = s₂}.Finite := by
  obtain ⟨C, hC⟩ := hψ (F₂ s₂ - 1)
  refine (finite_gt a C).subset ?_
  rintro s₁ ⟨ha, rfl⟩
  exact ⟨ha, hC s₁ (by linarith)⟩

/-- Summing the `ρ`-images of the coefficients of `a ∈ NovikovModule R F₁` along the fibres of a
cutoff-proper map `ψ : S₁ → S₂` yields a completed combination in `NovikovModule R' F₂`. -/
theorem finsum_mapDomain_mem (ρ : R →+* R') {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ) (a : NovikovModule R F₁) :
    (fun s₂ ↦ ∑ᶠ s₁ ∈ ψ ⁻¹' {s₂}, ρ (a.val s₁)) ∈ NovikovModule R' F₂ := by
  refine mem_iff.mpr fun C' ↦ ?_
  obtain ⟨C, hC⟩ := hψ C'
  refine ((finite_gt a C).image ψ).subset ?_
  rintro s₂ ⟨hs₂, hC'⟩
  obtain ⟨s₁, rfl : ψ s₁ = s₂, hρ⟩ := exists_ne_zero_of_finsum_mem_ne_zero hs₂
  exact ⟨s₁, ⟨fun ha ↦ hρ (by rw [ha, map_zero]), hC s₁ hC'⟩, rfl⟩

/-- Covariant pushforward of completed Novikov combinations along a semiring homomorphism
`ρ : R →+* R'` and a cutoff-proper generator map `ψ : S₁ → S₂`: the coefficient at `s₂` is the
finite fibre sum `∑ᶠ s₁ ∈ ψ ⁻¹' {s₂}, ρ (a s₁)`. -/
def mapDomain (ρ : R →+* R') (ψ : S₁ → S₂) (hψ : CutoffProper F₁ F₂ ψ) :
    NovikovModule R F₁ →ₛₗ[ρ] NovikovModule R' F₂ where
  toFun a := ⟨fun s₂ ↦ ∑ᶠ s₁ ∈ ψ ⁻¹' {s₂}, ρ (a.val s₁), finsum_mapDomain_mem ρ hψ a⟩
  map_add' a b := Subtype.ext <| funext fun s₂ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply]
    refine (finsum_mem_congr rfl fun s₁ _ ↦ map_add ρ _ _).trans ?_
    exact finsum_mem_add_distrib'
      ((finite_support_inter_preimage_singleton a hψ s₂).subset fun s₁ hs₁ ↦
        ⟨fun ha ↦ hs₁.2 (by simp [ha]), hs₁.1⟩)
      ((finite_support_inter_preimage_singleton b hψ s₂).subset fun s₁ hs₁ ↦
        ⟨fun hb ↦ hs₁.2 (by simp [hb]), hs₁.1⟩)
  map_smul' r a := Subtype.ext <| funext fun s₂ ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hfin : (ψ ⁻¹' {s₂} ∩ Function.support fun s₁ ↦ ρ (a.val s₁)).Finite :=
      (finite_support_inter_preimage_singleton a hψ s₂).subset fun s₁ hs₁ ↦
        ⟨fun ha ↦ hs₁.2 (by simp [ha]), hs₁.1⟩
    refine (finsum_mem_congr rfl fun s₁ _ ↦ map_mul ρ r (a.val s₁)).trans ?_
    exact ((AddMonoidHom.mulLeft (ρ r)).map_finsum_mem' hfin).symm

/-- Unfolding characterization of `mapDomain`. -/
theorem mapDomain_def (ρ : R →+* R') (ψ : S₁ → S₂) (hψ : CutoffProper F₁ F₂ ψ)
    (a : NovikovModule R F₁) :
    (mapDomain ρ ψ hψ a).val = fun s₂ ↦ ∑ᶠ s₁ ∈ ψ ⁻¹' {s₂}, ρ (a.val s₁) := rfl

/-- Coefficientwise evaluation of `mapDomain` at `s₂` as a finite fibre sum over `ψ ⁻¹' {s₂}`. -/
@[simp, grind =]
theorem mapDomain_apply_val (ρ : R →+* R') (ψ : S₁ → S₂) (hψ : CutoffProper F₁ F₂ ψ)
    (a : NovikovModule R F₁) (s₂ : S₂) :
    (mapDomain ρ ψ hψ a).val s₂ = ∑ᶠ s₁ ∈ ψ ⁻¹' {s₂}, ρ (a.val s₁) := rfl

/-- A coefficient of `mapDomain` as a finite sum over any `Finset` in the fibre containing all
support elements of `a` lying over `s₂`. -/
theorem mapDomain_apply_val_eq_sum (ρ : R →+* R') (ψ : S₁ → S₂) (hψ : CutoffProper F₁ F₂ ψ)
    (a : NovikovModule R F₁) {s₂ : S₂} (t : Finset S₁)
    (ht : ∀ s₁, a.val s₁ ≠ 0 → ψ s₁ = s₂ → s₁ ∈ t) (htψ : ∀ s₁ ∈ t, ψ s₁ = s₂) :
    (mapDomain ρ ψ hψ a).val s₂ = ∑ s₁ ∈ t, ρ (a.val s₁) := by
  rw [mapDomain_apply_val]
  exact finsum_mem_eq_sum_of_subset _
    (fun s₁ hs₁ ↦ ht s₁ (fun ha ↦ hs₁.2 (by simp [ha])) hs₁.1) htψ

/-- If `s₁` is the unique support element of `a` in its `ψ`-fibre, `mapDomain` evaluates to
`ρ (a s₁)` at `ψ s₁`. -/
theorem mapDomain_apply_val_of_support_inter_subset_singleton (ρ : R →+* R') (ψ : S₁ → S₂)
    (hψ : CutoffProper F₁ F₂ ψ) (a : NovikovModule R F₁) {s₁ : S₁}
    (hs : ∀ t, a.val t ≠ 0 → ψ t = ψ s₁ → t = s₁) :
    (mapDomain ρ ψ hψ a).val (ψ s₁) = ρ (a.val s₁) := by
  rw [mapDomain_apply_val_eq_sum ρ ψ hψ a {s₁}
    (fun t ht hψt ↦ Finset.mem_singleton.mpr (hs t ht hψt))
    (fun t ht ↦ by rw [Finset.mem_singleton.mp ht]), Finset.sum_singleton]

/-- Along an injective cutoff-proper generator map `ψ`, `mapDomain` transports the coefficient at
`s₁` directly to `ψ s₁`. -/
theorem mapDomain_apply_val_of_injective (ρ : R →+* R') {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ) (hinj : Injective ψ)
    (a : NovikovModule R F₁) (s₁ : S₁) :
    (mapDomain ρ ψ hψ a).val (ψ s₁) = ρ (a.val s₁) :=
  mapDomain_apply_val_of_support_inter_subset_singleton ρ ψ hψ a fun _ _ h ↦ hinj h

/-- Outside the range of `ψ`, every coefficient of `mapDomain ρ ψ hψ a` vanishes. -/
theorem mapDomain_apply_val_eq_zero_of_notMem_range (ρ : R →+* R') {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ) (a : NovikovModule R F₁) {s₂ : S₂} (hs₂ : s₂ ∉ range ψ) :
    (mapDomain ρ ψ hψ a).val s₂ = 0 := by
  rw [mapDomain_apply_val]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun s₁ hs₁ ↦ False.elim (hs₂ ⟨s₁, hs₁⟩)

/-- Pushforward of a point mass `single s₁ r` along `(ρ, ψ)` is `single (ψ s₁) (ρ r)`. -/
@[simp]
theorem mapDomain_single [DecidableEq S₁] [DecidableEq S₂] (ρ : R →+* R') (ψ : S₁ → S₂)
    (hψ : CutoffProper F₁ F₂ ψ) (s₁ : S₁) (r : R) :
    mapDomain ρ ψ hψ (single s₁ r) = single (ψ s₁) (ρ r) := by
  ext s₂
  rw [single_val, Pi.single_apply]
  split_ifs with hs₂
  · subst hs₂
    rw [mapDomain_apply_val_of_support_inter_subset_singleton ρ ψ hψ (single s₁ r)]
    · simp
    · intro t ht _
      rw [single_val] at ht
      by_contra hne
      exact ht (Pi.single_eq_of_ne (M := fun _ ↦ R) hne r)
  · rw [mapDomain_apply_val]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hts : t ≠ s₁ := fun e ↦ hs₂ (ht.symm.trans (congrArg ψ e))
    rw [single_val, Pi.single_eq_of_ne (M := fun _ ↦ R) hts, map_zero]

/-- On finitely supported combinations `ofFinsupp F₁ x`, `mapDomain ρ ψ hψ` agrees with
`Finsupp.mapDomain ψ (Finsupp.mapRange ρ (map_zero ρ) x)`. -/
@[simp]
theorem mapDomain_ofFinsupp (ρ : R →+* R') (ψ : S₁ → S₂)
    (hψ : CutoffProper F₁ F₂ ψ) (x : S₁ →₀ R) :
    mapDomain ρ ψ hψ (ofFinsupp F₁ x) =
      ofFinsupp F₂ (Finsupp.mapDomain ψ (Finsupp.mapRange ρ (map_zero ρ) x)) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [map_add, map_add, hf, hg, Finsupp.mapRange_add (map_add ρ),
        Finsupp.mapDomain_add, map_add]
  | single s₁ r =>
      have h₁ : ofFinsupp F₁ (Finsupp.single s₁ r) = single s₁ r :=
        Subtype.ext (funext fun _ ↦ by simp [Finsupp.single_eq_pi_single])
      have h₂ : ofFinsupp F₂ (Finsupp.single (ψ s₁) (ρ r)) = single (ψ s₁) (ρ r) :=
        Subtype.ext (funext fun _ ↦ by simp [Finsupp.single_eq_pi_single])
      rw [h₁, mapDomain_single, Finsupp.mapRange_single, Finsupp.mapDomain_single, h₂]

/-- Pushforward along the identity ring homomorphism and identity generator map is `LinearMap.id`.
-/
@[simp]
theorem mapDomain_id (hψ : CutoffProper F₁ F₁ id) :
    mapDomain (RingHom.id R) (id : S₁ → S₁) hψ = LinearMap.id := by
  ext a s₁
  have h := mapDomain_apply_val_of_injective (RingHom.id R) hψ injective_id a s₁
  simpa only [id_eq, RingHom.id_apply, LinearMap.id_apply] using h

/-- Pushforward along the identity generator map coincides with `mapRange ρ`. -/
theorem mapDomain_id_right_eq_mapRange (ρ : R →+* R') (hψ : CutoffProper F₁ F₁ id) :
    mapDomain ρ (id : S₁ → S₁) hψ = mapRange ρ := by
  ext a s₁
  have h := mapDomain_apply_val_of_injective ρ hψ injective_id a s₁
  simpa only [id_eq, mapRange_apply_val] using h

/-- Functorial composition law for `mapDomain`: pushing forward along `(ρ, ψ)` and then `(ρ', ψ')`
agrees with pushing forward along `(ρ'.comp ρ, ψ' ∘ ψ)`. -/
theorem mapDomain_comp (ρ : R →+* R') (ρ' : R' →+* R'') (ψ : S₁ → S₂) (ψ' : S₂ → S₃)
    (hψ : CutoffProper F₁ F₂ ψ) (hψ' : CutoffProper F₂ F₃ ψ')
    (hψψ' : CutoffProper F₁ F₃ (ψ' ∘ ψ)) (a : NovikovModule R F₁) :
    mapDomain ρ' ψ' hψ' (mapDomain ρ ψ hψ a) = mapDomain (ρ'.comp ρ) (ψ' ∘ ψ) hψψ' a := by
  classical
  ext s₃
  set t := (finite_support_inter_preimage_singleton a hψψ' s₃).toFinset
  have ht (s₁ : S₁) : s₁ ∈ t ↔ a.val s₁ ≠ 0 ∧ ψ' (ψ s₁) = s₃ := Set.Finite.mem_toFinset _
  rw [mapDomain_apply_val_eq_sum ρ' ψ' hψ' _ (t.image ψ) ?_ ?_,
    mapDomain_apply_val_eq_sum (ρ'.comp ρ) (ψ' ∘ ψ) hψψ' a t
      (fun s₁ ha h₃ ↦ (ht s₁).mpr ⟨ha, h₃⟩) (fun s₁ hs₁ ↦ ((ht s₁).mp hs₁).2),
    ← Finset.sum_fiberwise_of_maps_to (g := ψ) (fun s₁ hs₁ ↦ Finset.mem_image_of_mem ψ hs₁)]
  · refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
    obtain ⟨s₁₀, hs₁₀, rfl⟩ := Finset.mem_image.mp hs₂
    rw [mapDomain_apply_val_eq_sum ρ ψ hψ a (t.filter fun s₁ ↦ ψ s₁ = ψ s₁₀) ?_
      (fun s₁ hs₁ ↦ (Finset.mem_filter.mp hs₁).2), map_sum]
    · rfl
    · intro s₁ ha hψs
      refine Finset.mem_filter.mpr ⟨(ht s₁).mpr ⟨ha, ?_⟩, hψs⟩
      rw [hψs]
      exact ((ht s₁₀).mp hs₁₀).2
  · intro s₂ hs₂ hψ's₂
    rw [mapDomain_apply_val] at hs₂
    obtain ⟨s₁, rfl : ψ s₁ = s₂, hρ⟩ := exists_ne_zero_of_finsum_mem_ne_zero hs₂
    exact Finset.mem_image_of_mem ψ
      ((ht s₁).mpr ⟨fun ha ↦ hρ (by rw [ha, map_zero]), hψ's₂⟩)
  · intro s₂ hs₂
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hs₂
    exact ((ht s₁).mp hs₁).2

/-- Pushforward along injective coefficient and cutoff-proper generator maps is injective. -/
theorem mapDomain_injective {ρ : R →+* R'} {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ) (hρ : Injective ρ) (hψinj : Injective ψ) :
    Injective (mapDomain ρ ψ hψ) := by
  intro a b hab
  ext s₁
  apply hρ
  rw [← mapDomain_apply_val_of_injective ρ hψ hψinj a s₁, hab,
    mapDomain_apply_val_of_injective ρ hψ hψinj b s₁]

/-- Pushforward along a surjective coefficient map `ρ` and a cutoff-proper generator map `ψ`
admitting a lower potential-affine right inverse `σ` (`ψ ∘ σ = id` and `c * F₁ (σ s₂) - B ≤ F₂ s₂`
for some `c > 0`) is surjective, even when the fibres of `ψ` are infinite: each target generator
lifts to a single chosen preimage `σ s₂`. -/
theorem mapDomain_surjective_of_rightInverse {ρ : R →+* R'} {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ) (hρ : Surjective ρ) {σ : S₂ → S₁} (hσ : RightInverse σ ψ)
    (hσ_lo : ∃ c > 0, ∃ B : ℝ, ∀ s₂, c * F₁ (σ s₂) - B ≤ F₂ s₂) :
    Surjective (mapDomain ρ ψ hψ) := by
  classical
  obtain ⟨c, hc, B, hB⟩ := hσ_lo
  obtain ⟨τ, hτ⟩ := hρ.hasRightInverse
  intro b
  let f : S₂ → R := fun s₂ ↦ if b.val s₂ = 0 then 0 else τ (b.val s₂)
  have hf (s₂ : S₂) : ρ (f s₂) = b.val s₂ := by
    dsimp only [f]
    split_ifs with h
    · rw [map_zero, h]
    · exact hτ (b.val s₂)
  have hf_zero {s₂ : S₂} (hb : b.val s₂ = 0) : f s₂ = 0 := by simp [f, hb]
  let a_fun : S₁ → R := extend σ f (fun _ ↦ 0)
  have ha_mem : a_fun ∈ NovikovModule R F₁ := by
    refine mem_iff.mpr fun C ↦ ((finite_gt b (c * C - B)).image σ).subset ?_
    rintro s₁ ⟨hne, hC⟩
    have hex : ∃ s₂, σ s₂ = s₁ := by
      by_contra hno
      exact hne (extend_apply' f (fun _ ↦ 0) s₁ hno)
    obtain ⟨s₂, rfl⟩ := hex
    change extend σ f (fun _ ↦ 0) (σ s₂) ≠ 0 at hne
    rw [hσ.injective.extend_apply] at hne
    refine ⟨s₂, ⟨fun hb ↦ hne (hf_zero hb), ?_⟩, rfl⟩
    have hcC : c * C < c * F₁ (σ s₂) := mul_lt_mul_of_pos_left hC hc
    linarith [hB s₂]
  refine ⟨⟨a_fun, ha_mem⟩, ?_⟩
  ext s₂
  rw [← hσ s₂, mapDomain_apply_val_of_support_inter_subset_singleton ρ ψ hψ
    ⟨a_fun, ha_mem⟩ ?_]
  · change ρ (extend σ f (fun _ ↦ 0) (σ s₂)) = b.val (ψ (σ s₂))
    rw [hσ.injective.extend_apply, hf, hσ s₂]
  · intro t ht hψt
    have hex : ∃ s₂', σ s₂' = t := by
      by_contra hno
      exact ht (extend_apply' f (fun _ ↦ 0) t hno)
    obtain ⟨s₂', rfl⟩ := hex
    rw [hσ s₂', hσ s₂] at hψt
    exact congrArg σ hψt

/-- Pushforward along a surjective coefficient map `ρ` and a surjective cutoff-proper generator map
`ψ` satisfying a lower potential-affine bound is surjective, even when `ψ` has infinite fibres. -/
theorem mapDomain_surjective {ρ : R →+* R'} {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ)
    (hψ_lo : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    (hρ : Surjective ρ) (hψsurj : Surjective ψ) :
    Surjective (mapDomain ρ ψ hψ) := by
  obtain ⟨σ, hσ⟩ := hψsurj.hasRightInverse
  obtain ⟨c, hc, B, hB⟩ := hψ_lo
  exact mapDomain_surjective_of_rightInverse hψ hρ hσ
    ⟨c, hc, B, fun s₂ ↦ by simpa only [hσ s₂] using hB (σ s₂)⟩

/-- When `ρ = RingHom.id R` and `ψ` obeys a unit-scale potential bound `F₂ (ψ s₁) ≤ F₁ s₁ + B`,
`mapDomain` coincides with `kernelMap` of the graph indicator kernel `(s₁, s₂) ↦ δ_{ψ s₁, s₂}`. -/
theorem mapDomain_eq_kernelMap [DecidableEq S₂] {ψ : S₁ → S₂} {B : ℝ}
    (hψ_hi : CutoffProper F₁ F₂ ψ)
    (hm : ∀ s₁ s₂, (if ψ s₁ = s₂ then (1 : R) else 0) ≠ 0 → F₂ s₂ ≤ F₁ s₁ + B)
    (hmfin : ∀ s₁, (fun s₂ ↦ if ψ s₁ = s₂ then (1 : R) else 0) ∈ NovikovModule R F₂) :
    mapDomain (RingHom.id R) ψ hψ_hi = kernelMap hm hmfin := by
  ext a s₂
  rw [mapDomain_apply_val, kernelMap_apply_val, finsum_mem_def]
  refine finsum_congr fun s₁ ↦ ?_
  by_cases h : ψ s₁ = s₂
  · simp [h]
  · simp [h]

end MapDomain

section MapDomainRing

variable {R R' S₁ S₂ : Type*} [Ring R] [Ring R'] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}

/-- If `F₂ (ψ s₁) ≤ c * F₁ s₁ + B` with `c > 0`, `mapDomain` sends `potentialFiltration R F₁ D`
into `potentialFiltration R' F₂ (c * D + B)`. -/
theorem mapDomain_mem_potentialFiltration (ρ : R →+* R') {ψ : S₁ → S₂}
    (hψ : CutoffProper F₁ F₂ ψ)
    {c B D : ℝ} (hc : 0 < c) (hcB : ∀ s₁, F₂ (ψ s₁) ≤ c * F₁ s₁ + B)
    {a : NovikovModule R F₁} (ha : a ∈ potentialFiltration R F₁ D) :
    mapDomain ρ ψ hψ a ∈ potentialFiltration R' F₂ (c * D + B) := by
  refine mem_potentialFiltration.mpr fun s₂ hs₂ ↦ ?_
  rw [mapDomain_apply_val]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun s₁ hs₁ ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hs₁
  subst hs₁
  have hlt : D < F₁ s₁ := by
    by_contra! hle
    have hmul : c * F₁ s₁ ≤ c * D := mul_le_mul_of_nonneg_left hle hc.le
    linarith [hcB s₁]
  rw [mem_potentialFiltration.mp ha s₁ hlt, map_zero]

/-- Covariant pushforward `mapDomain` along any cutoff-proper map is continuous for the
potential-cutoff topologies. -/
@[fun_prop]
theorem continuous_mapDomain (ρ : R →+* R') (ψ : S₁ → S₂) (hψ : CutoffProper F₁ F₂ ψ) :
    Continuous (mapDomain ρ ψ hψ) := by
  refine continuous_of_forall_mem_potentialFiltration (mapDomain ρ ψ hψ) fun E ↦ ?_
  obtain ⟨C, hC⟩ := hψ E
  refine ⟨C, fun a ha ↦ mem_potentialFiltration.mpr fun s₂ hs₂ ↦ ?_⟩
  rw [mapDomain_apply_val]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun s₁ hs₁ ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hs₁
  subst hs₁
  rw [mem_potentialFiltration.mp ha s₁ (hC s₁ hs₂), map_zero]

end MapDomainRing

/-! ### Contravariant finite-fibre restriction (`comapDomain`) -/

section ComapDomain

variable {R S₁ S₂ S₃ : Type*} [Semiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₃ : S₃ → ℝ}

/-- Precomposing a completed combination `b ∈ NovikovModule R F₂` with a finite-fibre lower
potential-affine map `ψ : S₁ → S₂` yields a completed combination in `NovikovModule R F₁`. -/
theorem precomp_mem {ψ : S₁ → S₂} (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    {b : S₂ → R} (hb : b ∈ NovikovModule R F₂) :
    b ∘ ψ ∈ NovikovModule R F₁ := by
  obtain ⟨c, hc, B, hB⟩ := hψ
  refine mem_iff.mpr fun C ↦ ?_
  refine ((mem_iff.mp hb (c * C - B)).biUnion fun s₂ _ ↦ hfib s₂).subset ?_
  rintro s₁ ⟨hne, hC⟩
  refine Set.mem_biUnion (x := ψ s₁) ⟨hne, ?_⟩ rfl
  have hcC : c * C < c * F₁ s₁ := mul_lt_mul_of_pos_left hC hc
  linarith [hB s₁]

/-- Contravariant restriction (pullback) of completed Novikov combinations along a finite-fibre
lower potential-affine generator map `ψ : S₁ → S₂`, given by precomposition `b ↦ b ∘ ψ`. -/
def comapDomain (ψ : S₁ → S₂) (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁)) :
    NovikovModule R F₂ →ₗ[R] NovikovModule R F₁ where
  toFun b := ⟨b.val ∘ ψ, precomp_mem hfib hψ b.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding characterization of `comapDomain`. -/
theorem comapDomain_def (ψ : S₁ → S₂) (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁)) (b : NovikovModule R F₂) :
    (comapDomain ψ hfib hψ b).val = b.val ∘ ψ := rfl

/-- Coefficientwise evaluation of `comapDomain` as precomposition `b.val (ψ s₁)`. -/
@[simp, grind =]
theorem comapDomain_apply_val (ψ : S₁ → S₂) (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    (b : NovikovModule R F₂) (s₁ : S₁) :
    (comapDomain ψ hfib hψ b).val s₁ = b.val (ψ s₁) := rfl

/-- Along an injective map `ψ`, `comapDomain` pulls `single (ψ s₁) r` back to `single s₁ r`. -/
@[simp]
theorem comapDomain_single_of_injective [DecidableEq S₁] [DecidableEq S₂] {ψ : S₁ → S₂}
    (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    (hinj : Injective ψ) (s₁ : S₁) (r : R) :
    comapDomain ψ hfib hψ (single (ψ s₁) r) = single s₁ r := by
  ext t
  simp only [comapDomain_apply_val, single_val, Pi.single_apply, hinj.eq_iff]

/-- Pulling back a point mass supported outside the range of `ψ` gives `0`. -/
@[simp]
theorem comapDomain_single_of_notMem_range [DecidableEq S₂] {ψ : S₁ → S₂}
    (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    {s₂ : S₂} (hs₂ : s₂ ∉ range ψ) (r : R) :
    comapDomain ψ hfib hψ (single s₂ r) = 0 := by
  ext s₁
  simp only [comapDomain_apply_val, single_val, Submodule.coe_zero, Pi.zero_apply]
  exact Pi.single_eq_of_ne (M := fun _ ↦ R) (fun h ↦ hs₂ ⟨s₁, h⟩) r

/-- Pullback along the identity generator map is the identity linear map. -/
@[simp]
theorem comapDomain_id (hfib : ∀ s₁, ((id : S₁ → S₁) ⁻¹' {s₁}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₁ (id s₁)) :
    comapDomain (R := R) (id : S₁ → S₁) hfib hψ = LinearMap.id := by
  ext b s₁
  rfl

/-- Contravariant composition law for `comapDomain`: `(ψ' ∘ ψ)* = ψ* ∘ (ψ')*`. -/
theorem comapDomain_comp (ψ : S₁ → S₂) (ψ' : S₂ → S₃)
    (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite) (hfib' : ∀ s₃, (ψ' ⁻¹' {s₃}).Finite)
    (hfib_comp : ∀ s₃, ((ψ' ∘ ψ) ⁻¹' {s₃}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    (hψ' : ∃ c > 0, ∃ B : ℝ, ∀ s₂, c * F₂ s₂ - B ≤ F₃ (ψ' s₂))
    (hψ_comp : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₃ ((ψ' ∘ ψ) s₁))
    (b : NovikovModule R F₃) :
    comapDomain (ψ' ∘ ψ) hfib_comp hψ_comp b =
      comapDomain ψ hfib hψ (comapDomain ψ' hfib' hψ' b) := by
  ext s₁
  rfl

/-- If `ψ : S₁ → S₂` is injective, cutoff-proper, and obeys a lower potential-affine bound, then
`comapDomain ψ` is a left inverse to `mapDomain (RingHom.id R) ψ`. -/
theorem comapDomain_mapDomain_of_injective {ψ : S₁ → S₂}
    (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ_lo : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    (hψ_hi : CutoffProper F₁ F₂ ψ)
    (hinj : Injective ψ) (a : NovikovModule R F₁) :
    comapDomain ψ hfib hψ_lo (mapDomain (RingHom.id R) ψ hψ_hi a) = a := by
  ext s₁
  have h := mapDomain_apply_val_of_injective (RingHom.id R) hψ_hi hinj a s₁
  simpa only [comapDomain_apply_val, RingHom.id_apply] using h

end ComapDomain

section ComapDomainRing

variable {R S₁ S₂ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}

/-- If `c * F₁ s₁ - B ≤ F₂ (ψ s₁)` with `c > 0`, `comapDomain` sends
`potentialFiltration R F₂ (c * D - B)` into `potentialFiltration R F₁ D`. -/
theorem comapDomain_mem_potentialFiltration {ψ : S₁ → S₂}
    (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    {c B D : ℝ} (hc : 0 < c) (hcB : ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁))
    {b : NovikovModule R F₂} (hb : b ∈ potentialFiltration R F₂ (c * D - B)) :
    comapDomain ψ hfib hψ b ∈ potentialFiltration R F₁ D := by
  refine mem_potentialFiltration.mpr fun s₁ hs₁ ↦ ?_
  rw [comapDomain_apply_val]
  apply mem_potentialFiltration.mp hb (ψ s₁)
  have hcD : c * D < c * F₁ s₁ := mul_lt_mul_of_pos_left hs₁ hc
  linarith [hcB s₁]

/-- Contravariant restriction `comapDomain` is continuous for the potential-cutoff topologies. -/
@[fun_prop]
theorem continuous_comapDomain (ψ : S₁ → S₂)
    (hfib : ∀ s₂, (ψ ⁻¹' {s₂}).Finite)
    (hψ : ∃ c > 0, ∃ B : ℝ, ∀ s₁, c * F₁ s₁ - B ≤ F₂ (ψ s₁)) :
    Continuous (comapDomain (R := R) ψ hfib hψ) := by
  obtain ⟨c, hc, B, hcB⟩ := hψ
  exact continuous_of_forall_mem_potentialFiltration
    (comapDomain (R := R) ψ hfib ⟨c, hc, B, hcB⟩) fun D ↦
      ⟨c * D - B, fun _ hb ↦ comapDomain_mem_potentialFiltration hfib ⟨c, hc, B, hcB⟩ hc hcB hb⟩

end ComapDomainRing

/-! ### Equivariant torsor semilinear pushforward (`novikovMapDomain`) -/

section TorsorMapDef

variable {ι₁ ι₂ : Type*} {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*}

/-- Total generator map `(Σ i, P₁ i) → (Σ j, P₂ j)` induced by an orbit index map `α : ι₁ → ι₂`
and a family of maps `ψ : ∀ i, P₁ i → P₂ (α i)`. -/
def torsorMap (α : ι₁ → ι₂) (ψ : ∀ i, P₁ i → P₂ (α i)) : (Σ i, P₁ i) → (Σ j, P₂ j) :=
  fun s ↦ ⟨α s.1, ψ s.1 s.2⟩

/-- Unfolding characterization of `torsorMap`. -/
theorem torsorMap_def (α : ι₁ → ι₂) (ψ : ∀ i, P₁ i → P₂ (α i)) :
    torsorMap α ψ = fun s ↦ ⟨α s.1, ψ s.1 s.2⟩ := rfl

/-- Evaluation of `torsorMap α ψ` on a sigma pair `⟨i, p⟩`. -/
@[simp, grind =]
theorem torsorMap_apply (α : ι₁ → ι₂) (ψ : ∀ i, P₁ i → P₂ (α i)) (i : ι₁) (p : P₁ i) :
    torsorMap α ψ ⟨i, p⟩ = ⟨α i, ψ i p⟩ := rfl

end TorsorMapDef

private theorem basis_eq_single {R H ι : Type*} [Semiring R] [AddGroup H] [Finite ι]
    {N : H →+ ℝ} {P : ι → Type*} [∀ i, AddTorsor H (P i)] [DecidableEq (Σ i, P i)]
    {F : (Σ i, P i) → ℝ} (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)
    (r : ∀ i, P i) (i : ι) :
    basis (R := R) hF r i = single ⟨i, r i⟩ 1 := by
  classical
  ext ⟨j, p⟩
  have h := congrArg (fun b : ι → NovikovSeries R H N ↦ (b j).coeff (p -ᵥ r j))
    (coordinates_basis (R := R) hF r i)
  rw [single_val]
  simp only [coordinates_coeff, vsub_vadd, Pi.single_apply, Sigma.mk.inj_iff] at h ⊢
  by_cases hij : j = i
  · subst hij
    simp only [true_and, heq_eq_eq] at h ⊢
    by_cases hp : p = r j
    · subst hp; simpa using h
    · simpa [hp, vsub_ne_zero.mpr hp] using h
  · simpa [hij] using h

section TorsorMap

variable {R R' H H' ι₁ ι₂ : Type*} [Semiring R] [Semiring R'] [AddGroup H] [AddGroup H']
    {N : H →+ ℝ} {N' : H' →+ ℝ}
    {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ j, AddTorsor H' (P₂ j)]
    {F₁ : (Σ i, P₁ i) → ℝ} {F₂ : (Σ j, P₂ j) → ℝ}
    (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
    (hF₂ : ∀ j h' (q : P₂ j), F₂ ⟨j, h' +ᵥ q⟩ = F₂ ⟨j, q⟩ - N' h')

include hF₁ hF₂ in
/-- On a finite family of `H`-torsors with equivariant potential, any `φ`-equivariant torsor map
over a positively period-rescaling homomorphism `φ : H →+ H'` satisfies the upper potential-affine
bound required by `mapDomain`. -/
theorem exists_potential_affine_torsorMap [Finite ι₁]
    {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    {α : ι₁ → ι₂} {ψ : ∀ i, P₁ i → P₂ (α i)}
    (hψ : ∀ i (h : H) (p : P₁ i), ψ i (h +ᵥ p) = φ h +ᵥ ψ i p) :
    ∃ c > 0, ∃ B : ℝ, ∀ s₁, F₂ (torsorMap α ψ s₁) ≤ c * F₁ s₁ + B := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  by_cases hne : Nonempty ι₁
  · let r₁ : ∀ i, P₁ i := fun i ↦ Classical.arbitrary (P₁ i)
    obtain ⟨B, hB⟩ := (finite_range fun i : ι₁ ↦
      F₂ ⟨α i, ψ i (r₁ i)⟩ - c * F₁ ⟨i, r₁ i⟩).bddAbove
    refine ⟨c, hc, B, ?_⟩
    rintro ⟨i, p⟩
    have hψp : ψ i p = φ (p -ᵥ r₁ i) +ᵥ ψ i (r₁ i) := by
      conv_lhs => rw [← vsub_vadd p (r₁ i)]
      exact hψ i (p -ᵥ r₁ i) (r₁ i)
    have hF₂p : F₂ ⟨α i, ψ i p⟩ = F₂ ⟨α i, ψ i (r₁ i)⟩ - c * N (p -ᵥ r₁ i) := by
      rw [hψp, hF₂, hcφ]
    have hF₁p : c * F₁ ⟨i, p⟩ = c * F₁ ⟨i, r₁ i⟩ - c * N (p -ᵥ r₁ i) := by
      rw [potential_eq_sub_vsub hF₁ r₁ i p, mul_sub]
    have hBi : F₂ ⟨α i, ψ i (r₁ i)⟩ - c * F₁ ⟨i, r₁ i⟩ ≤ B := hB (mem_range_self i)
    change F₂ ⟨α i, ψ i p⟩ ≤ c * F₁ ⟨i, p⟩ + B
    linarith
  · have hEmpty : IsEmpty ι₁ := not_nonempty_iff.mp hne
    exact ⟨c, hc, 0, fun s₁ ↦ IsEmpty.elim hEmpty s₁.1⟩

/-- Lift-coordinate formula for `mapDomain` along an equivariant torsor map: the `j`-th Novikov
coordinate series of `mapDomain ρ (torsorMap α ψ)` is the sum over `i : ι₁` with `α i = j` of
`NovikovSeries.mapRingHom ρ φ hφ (coordinates hF₁ r₁ a i)` multiplied on the right by the
lift-change monomial `e^(ψ i (r₁ i) -ᵥ r₂ j)`. -/
theorem coordinates_mapDomain_torsorMap [Fintype ι₁] [Finite ι₂] [DecidableEq ι₂]
    (ρ : R →+* R') {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    {α : ι₁ → ι₂} {ψ : ∀ i, P₁ i → P₂ (α i)}
    (hψ : ∀ i (h : H) (p : P₁ i), ψ i (h +ᵥ p) = φ h +ᵥ ψ i p)
    (hΨ : CutoffProper F₁ F₂ (torsorMap α ψ))
    (r₁ : ∀ i, P₁ i) (r₂ : ∀ j, P₂ j) (a : NovikovModule R F₁) (j : ι₂) :
    coordinates hF₂ r₂ (mapDomain ρ (torsorMap α ψ) hΨ a) j =
      ∑ i : {i : ι₁ // α i = j},
        NovikovSeries.mapRingHom ρ φ hφ (coordinates hF₁ r₁ a i.1) *
          NovikovSeries.single (N := N') ((i.2 ▸ ψ i.1 (r₁ i.1)) -ᵥ r₂ j) 1 := by
  classical
  ext h'
  set S_sub : {i : ι₁ // α i = j} → Finset H := fun i ↦
    ((coordinates hF₁ r₁ a i.1).finite_support_inter_preimage_singleton hφ
      (h' - ((i.2 ▸ ψ i.1 (r₁ i.1)) -ᵥ r₂ j))).toFinset
  have hS_sub (i : {i : ι₁ // α i = j}) (h : H) :
      h ∈ S_sub i ↔ a.val ⟨i.1, h +ᵥ r₁ i.1⟩ ≠ 0 ∧
        φ h = h' - ((i.2 ▸ ψ i.1 (r₁ i.1)) -ᵥ r₂ j) := by
    simp [S_sub, NovikovSeries.mem_support]
  let g : (Σ i : {i : ι₁ // α i = j}, H) → (Σ i, P₁ i) := fun u ↦ ⟨u.1.1, u.2 +ᵥ r₁ u.1.1⟩
  have hg_inj : Set.InjOn g (Finset.univ.sigma S_sub) := by
    rintro ⟨⟨i₁, hi₁⟩, h₁⟩ _ ⟨⟨i₂, hi₂⟩, h₂⟩ _ heq
    simp only [g, Sigma.mk.inj_iff] at heq
    obtain ⟨rfl, hp⟩ := heq
    obtain rfl : h₁ = h₂ := vadd_right_injective (r₁ i₁) (eq_of_heq hp)
    rfl
  have hg_fib : ∀ s₁ ∈ (Finset.univ.sigma S_sub).image g,
      torsorMap α ψ s₁ = ⟨j, h' +ᵥ r₂ j⟩ := by
    intro s₁ hs₁
    obtain ⟨⟨⟨i, hi⟩, h⟩, hmem, rfl⟩ := Finset.mem_image.mp hs₁
    have hφh := ((hS_sub ⟨i, hi⟩ h).mp (Finset.mem_sigma.mp hmem).2).2
    subst hi
    dsimp only [g, torsorMap]
    rw [hψ i h (r₁ i), hφh, sub_eq_add_neg, neg_vsub_eq_vsub_rev, add_vadd, vsub_vadd]
  have hg_cov : ∀ s₁, a.val s₁ ≠ 0 → torsorMap α ψ s₁ = ⟨j, h' +ᵥ r₂ j⟩ →
      s₁ ∈ (Finset.univ.sigma S_sub).image g := by
    rintro ⟨i, p⟩ ha hΨs
    simp only [torsorMap_apply, Sigma.mk.inj_iff] at hΨs
    obtain ⟨hi, hp⟩ := hΨs
    subst hi
    have hp' : ψ i p = h' +ᵥ r₂ (α i) := eq_of_heq hp
    refine Finset.mem_image.mpr ⟨⟨⟨i, rfl⟩, p -ᵥ r₁ i⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (hS_sub ⟨i, rfl⟩ (p -ᵥ r₁ i)).mpr ⟨?_, ?_⟩⟩, ?_⟩
    · simpa only [vsub_vadd] using ha
    · have hψp : ψ i p = φ (p -ᵥ r₁ i) +ᵥ ψ i (r₁ i) := by
        conv_lhs => rw [← vsub_vadd p (r₁ i)]
        exact hψ i (p -ᵥ r₁ i) (r₁ i)
      rw [hp'] at hψp
      have hvsub : (h' +ᵥ r₂ (α i)) -ᵥ ψ i (r₁ i) = φ (p -ᵥ r₁ i) := by rw [hψp, vadd_vsub]
      rw [← hvsub, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev, sub_eq_add_neg]
    · simp [g]
  rw [coordinates_coeff, mapDomain_apply_val_eq_sum ρ (torsorMap α ψ) hΨ a
      ((Finset.univ.sigma S_sub).image g) hg_cov hg_fib,
    Finset.sum_image hg_inj, Finset.sum_sigma, NovikovSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with ⟨i, rfl⟩
  rw [NovikovSeries.coeff_mul_single, mul_one, NovikovSeries.mapRingHom_apply,
    NovikovSeries.coeff_map_eq_sum (ρ : R →+ R') φ hφ (coordinates hF₁ r₁ a i) (S_sub ⟨i, rfl⟩)
      (fun h hh ↦ (hS_sub ⟨i, rfl⟩ h).mpr
        ⟨by simpa only [coordinates_coeff] using NovikovSeries.mem_support.mp hh.1, hh.2⟩)
      (fun h hh ↦ ((hS_sub ⟨i, rfl⟩ h).mp hh).2)]
  exact Finset.sum_congr rfl fun h _ ↦ by simp only [AddMonoidHom.coe_ofClass, coordinates_coeff, g]

/-- Pushing forward along an equivariant torsor map is semilinear over
`NovikovSeries.mapRingHom ρ φ hφ` for the canonical lift-independent
`TauCeti.NovikovModule.module` structures. -/
theorem mapDomain_torsorMap_smul [Finite ι₁] [Finite ι₂] (ρ : R →+* R')
    {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    {α : ι₁ → ι₂} {ψ : ∀ i, P₁ i → P₂ (α i)}
    (hψ : ∀ i (h : H) (p : P₁ i), ψ i (h +ᵥ p) = φ h +ᵥ ψ i p)
    (hΨ : CutoffProper F₁ F₂ (torsorMap α ψ))
    (β : NovikovSeries R H N) (a : NovikovModule R F₁) :
    let _ : Module (NovikovSeries R H N) (NovikovModule R F₁) := module (R := R) hF₁
    let _ : Module (NovikovSeries R' H' N') (NovikovModule R' F₂) := module (R := R') hF₂
    mapDomain ρ (torsorMap α ψ) hΨ (β • a) =
      NovikovSeries.mapRingHom ρ φ hφ β • mapDomain ρ (torsorMap α ψ) hΨ a := by
  classical
  intro _ _
  have := Fintype.ofFinite ι₁
  let r₁ : ∀ i, P₁ i := fun i ↦ Classical.arbitrary (P₁ i)
  let r₂ : ∀ j, P₂ j := fun j ↦ Classical.arbitrary (P₂ j)
  refine (coordinates hF₂ r₂).injective (funext fun j ↦ ?_)
  rw [coordinates_smul, Pi.smul_apply, smul_eq_mul,
    coordinates_mapDomain_torsorMap hF₁ hF₂ ρ hφ hψ hΨ r₁ r₂ (β • a) j,
    coordinates_mapDomain_torsorMap hF₁ hF₂ ρ hφ hψ hΨ r₁ r₂ a j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordinates_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

section FiniteTorsorMap

variable [Finite ι₁] [Finite ι₂] (ρ : R →+* R') (φ : H →+ H')
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (α : ι₁ → ι₂) (ψ : ∀ i, P₁ i → P₂ (α i))
    (hψ : ∀ i (h : H) (p : P₁ i), ψ i (h +ᵥ p) = φ h +ᵥ ψ i p)

/-- Equivariant torsor pushforward on completed Novikov modules, bundled as a semilinear map over
`NovikovSeries.mapRingHom ρ φ hφ`. -/
def novikovMapDomain :
    let _ : Module (NovikovSeries R H N) (NovikovModule R F₁) := module (R := R) hF₁
    let _ : Module (NovikovSeries R' H' N') (NovikovModule R' F₂) := module (R := R') hF₂
    NovikovModule R F₁ →ₛₗ[NovikovSeries.mapRingHom ρ φ hφ] NovikovModule R' F₂ :=
  let _ : Module (NovikovSeries R H N) (NovikovModule R F₁) := module (R := R) hF₁
  let _ : Module (NovikovSeries R' H' N') (NovikovModule R' F₂) := module (R := R') hF₂
  { toFun := mapDomain ρ (torsorMap α ψ)
      (CutoffProper.of_exists_potential_affine (exists_potential_affine_torsorMap hF₁ hF₂ hφ hψ))
    map_add' := map_add _
    map_smul' := mapDomain_torsorMap_smul hF₁ hF₂ ρ hφ hψ
      (CutoffProper.of_exists_potential_affine (exists_potential_affine_torsorMap hF₁ hF₂ hφ hψ)) }

/-- Unfolding characterization of `novikovMapDomain`. -/
theorem novikovMapDomain_def (a : NovikovModule R F₁) :
    novikovMapDomain hF₁ hF₂ ρ φ hφ α ψ hψ a =
      mapDomain ρ (torsorMap α ψ)
        (CutoffProper.of_exists_potential_affine
          (exists_potential_affine_torsorMap hF₁ hF₂ hφ hψ)) a := rfl

/-- Coefficientwise evaluation of `novikovMapDomain` in terms of `mapDomain`. -/
@[simp, grind =]
theorem novikovMapDomain_apply (a : NovikovModule R F₁) (s₂ : Σ j, P₂ j) :
    (novikovMapDomain hF₁ hF₂ ρ φ hφ α ψ hψ a).val s₂ =
      (mapDomain ρ (torsorMap α ψ)
        (CutoffProper.of_exists_potential_affine
          (exists_potential_affine_torsorMap hF₁ hF₂ hφ hψ)) a).val s₂ :=
  rfl

include hψ in
/-- `novikovMapDomain` sends each basis lift `basis hF₁ r₁ i` to the point mass
`single ⟨α i, ψ i (r₁ i)⟩ 1`. -/
theorem novikovMapDomain_basis_eq_single [DecidableEq (Σ j, P₂ j)] (r₁ : ∀ i, P₁ i) (i : ι₁) :
    novikovMapDomain hF₁ hF₂ ρ φ hφ α ψ hψ (basis (R := R) hF₁ r₁ i) =
      single ⟨α i, ψ i (r₁ i)⟩ 1 := by
  classical
  rw [novikovMapDomain_def, basis_eq_single hF₁ r₁ i, mapDomain_single, map_one, torsorMap_apply]

include hψ in
/-- `novikovMapDomain` sends each basis lift `basis hF₁ r₁ i` to
`NovikovSeries.single (ψ i (r₁ i) -ᵥ r₂ (α i)) 1 • basis hF₂ r₂ (α i)`. -/
theorem novikovMapDomain_basis (r₁ : ∀ i, P₁ i) (r₂ : ∀ j, P₂ j) (i : ι₁) :
    let _ : Module (NovikovSeries R' H' N') (NovikovModule R' F₂) := module (R := R') hF₂
    novikovMapDomain hF₁ hF₂ ρ φ hφ α ψ hψ (basis (R := R) hF₁ r₁ i) =
      NovikovSeries.single (N := N') (ψ i (r₁ i) -ᵥ r₂ (α i)) (1 : R') •
        basis (R := R') hF₂ r₂ (α i) := by
  classical
  intro _
  let r₂' : ∀ j, P₂ j := Function.update r₂ (α i) (ψ i (r₁ i))
  have hr₂' : r₂' (α i) = ψ i (r₁ i) := Function.update_self (α i) (ψ i (r₁ i)) r₂
  have hsingle : basis (R := R') hF₂ r₂' (α i) = single ⟨α i, ψ i (r₁ i)⟩ 1 := by
    rw [basis_eq_single hF₂ r₂' (α i), hr₂']
  rw [novikovMapDomain_basis_eq_single hF₁ hF₂ ρ φ hφ α ψ hψ r₁ i, ← hsingle,
    basis_eq_single_smul hF₂ r₂ r₂' (α i), hr₂']

end FiniteTorsorMap

end TorsorMap

/-! ### Restriction of scalars to a finite-index subgroup of periods (`cosetBasis`) -/

section FiniteIndexSubgroup

variable {R H ι : Type*} [CommSemiring R] [AddCommGroup H] {N : H →+ ℝ}
    (K : AddSubgroup H) [Finite ι] {P : ι → Type*} [∀ i, AddTorsor H (P i)]
    {F : (Σ i, P i) → ℝ} (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

/-- Restriction of the canonical lift-independent `NovikovSeries R H N`-module structure on
`NovikovModule R F` along the subalgebra inclusion
`NovikovSeries R K (N.comp K.subtype) →+* NovikovSeries R H N`. -/
@[instance_reducible]
def moduleAddSubgroup :
    Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
  let _ : Module (NovikovSeries R H N) (NovikovModule R F) := module (R := R) hF
  Module.compHom (NovikovModule R F)
    (algebraMap (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N))

/-- Unfolding characterization of `moduleAddSubgroup`. -/
theorem moduleAddSubgroup_def :
    moduleAddSubgroup (R := R) K hF =
      let _ : Module (NovikovSeries R H N) (NovikovModule R F) := module (R := R) hF
      Module.compHom (NovikovModule R F)
        (algebraMap (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N)) := rfl

variable [K.FiniteIndex] (s : H ⧸ K → H) (hs : ∀ u, (s u : H ⧸ K) = u) (r : ∀ i, P i)

/-- Coordinate equivalence of `NovikovModule R F` as a `NovikovSeries R K (N.comp K.subtype)`-module
with `ι × (H ⧸ K) → NovikovSeries R K (N.comp K.subtype)`, obtained by composing orbit lift
coordinates with `NovikovSeries.cosetBasis` on each orbit. -/
def cosetCoordinatesLinearEquiv :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    NovikovModule R F ≃ₗ[NovikovSeries R K (N.comp K.subtype)]
      (ι × (H ⧸ K) → NovikovSeries R K (N.comp K.subtype)) :=
  let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
    moduleAddSubgroup K hF
  let e₁ : NovikovModule R F ≃ₗ[NovikovSeries R K (N.comp K.subtype)]
      (ι → NovikovSeries R H N) :=
    { (coordinates (R := R) hF r).toAddEquiv with
      map_smul' := fun b a ↦ by
        let _ : Module (NovikovSeries R H N) (NovikovModule R F) := module (R := R) hF
        change coordinates (R := R) hF r
          (algebraMap (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N) b • a) =
          b • coordinates (R := R) hF r a
        rw [coordinates_smul]
        rfl }
  let e₂ : (ι → NovikovSeries R H N) ≃ₗ[NovikovSeries R K (N.comp K.subtype)]
      (ι → H ⧸ K → NovikovSeries R K (N.comp K.subtype)) :=
    LinearEquiv.piCongrRight fun _ ↦ (NovikovSeries.cosetBasis K s hs).equivFun
  let e₃ : (ι → H ⧸ K → NovikovSeries R K (N.comp K.subtype))
      ≃ₗ[NovikovSeries R K (N.comp K.subtype)]
      (ι × (H ⧸ K) → NovikovSeries R K (N.comp K.subtype)) :=
    (LinearEquiv.curry (NovikovSeries R K (N.comp K.subtype))
      (NovikovSeries R K (N.comp K.subtype)) ι (H ⧸ K)).symm
  e₁.trans (e₂.trans e₃)

/-- Evaluation of `cosetCoordinatesLinearEquiv` at orbit `i` and coset `u`. -/
@[simp, grind =]
theorem cosetCoordinatesLinearEquiv_apply (a : NovikovModule R F) (i : ι) (u : H ⧸ K) :
    cosetCoordinatesLinearEquiv K hF s hs r a (i, u) =
      (NovikovSeries.cosetBasis K s hs).repr (coordinates (R := R) hF r a i) u :=
  rfl

/-- Inverse of `cosetCoordinatesLinearEquiv`, reconstructing a completed combination from its
`ι × (H ⧸ K)`-indexed `NovikovSeries R K (N.comp K.subtype)` coordinates. -/
theorem cosetCoordinatesLinearEquiv_symm_apply
    (c : ι × (H ⧸ K) → NovikovSeries R K (N.comp K.subtype)) :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    (cosetCoordinatesLinearEquiv K hF s hs r).symm c =
      (coordinates (R := R) hF r).symm fun i ↦
        (NovikovSeries.cosetBasis K s hs).equivFun.symm fun u ↦ c (i, u) :=
  rfl

/-- Finite free `NovikovSeries R K (N.comp K.subtype)`-basis of `NovikovModule R F` indexed by
`ι × (H ⧸ K)`, consisting of the coset-translated orbit lifts `e^(s u) • e_(i, r i) =
e_(i, s u +ᵥ r i)`. -/
def cosetBasis :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    Module.Basis (ι × (H ⧸ K)) (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
  let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
    moduleAddSubgroup K hF
  Module.Basis.ofEquivFun (cosetCoordinatesLinearEquiv K hF s hs r)

/-- Unfolding characterization of `cosetBasis`. -/
theorem cosetBasis_def :
    cosetBasis (R := R) K hF s hs r =
      let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
        moduleAddSubgroup K hF
      Module.Basis.ofEquivFun (cosetCoordinatesLinearEquiv K hF s hs r) := rfl

/-- The `(i, u)`-th vector of `cosetBasis` is the `s u`-monomial translate
`NovikovSeries.single (s u) 1 • basis hF r i`. -/
theorem cosetBasis_apply_eq_smul (i : ι) (u : H ⧸ K) :
    let _ : Module (NovikovSeries R H N) (NovikovModule R F) := module (R := R) hF
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    cosetBasis K hF s hs r (i, u) =
      NovikovSeries.single (N := N) (s u) (1 : R) • basis (R := R) hF r i := by
  classical
  intro _ _
  apply (coordinates (R := R) hF r).injective
  rw [coordinates_smul, coordinates_basis]
  ext j : 1
  simp only [cosetBasis, Module.Basis.coe_ofEquivFun, cosetCoordinatesLinearEquiv_symm_apply,
    LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : j = i
  · subst hij
    have hfun : (fun u' : H ⧸ K ↦
        (Pi.single (M := fun _ : ι × (H ⧸ K) ↦ NovikovSeries R K (N.comp K.subtype))
          (j, u) 1) (j, u')) =
        Pi.single (M := fun _ : H ⧸ K ↦ NovikovSeries R K (N.comp K.subtype)) u 1 := by
      ext u'
      simp [Pi.single_apply]
    rw [hfun, Pi.single_eq_same, mul_one]
    have hbasis : (NovikovSeries.cosetBasis (R := R) (N := N) K s hs).equivFun.symm
        (Pi.single (M := fun _ : H ⧸ K ↦ NovikovSeries R K (N.comp K.subtype)) u 1) =
        NovikovSeries.cosetBasis (R := R) (N := N) K s hs u := by
      apply (NovikovSeries.cosetBasis (R := R) (N := N) K s hs).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext u'
      rw [Module.Basis.equivFun_self]
      simp [Pi.single_apply, eq_comm]
    rw [hbasis, NovikovSeries.cosetBasis_apply]
  · have hfun : (fun u' : H ⧸ K ↦
        (Pi.single (M := fun _ : ι × (H ⧸ K) ↦ NovikovSeries R K (N.comp K.subtype))
          (i, u) 1) (j, u')) = 0 := by
      ext u'
      simp [hij]
    rw [hfun, map_zero, Pi.single_eq_of_ne hij, mul_zero]

/-- The `(i, u)`-th vector of `cosetBasis` equals the generator point mass
`single ⟨i, s u +ᵥ r i⟩ 1`. -/
@[simp]
theorem cosetBasis_apply [DecidableEq (Σ i, P i)] (i : ι) (u : H ⧸ K) :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    cosetBasis K hF s hs r (i, u) = single ⟨i, s u +ᵥ r i⟩ (1 : R) := by
  classical
  intro _
  rw [cosetBasis_apply_eq_smul K hF s hs r i u]
  ext ⟨j, p⟩
  rw [single_smul_apply hF, basis_eq_single hF r i, single_val, single_val,
    Pi.single_apply, Pi.single_apply]
  by_cases hij : j = i
  · subst hij
    simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq, mul_ite, mul_one, mul_zero]
    have hiff : (-s u +ᵥ p = r j) = (p = s u +ᵥ r j) :=
      propext ⟨fun h ↦ by rw [← h, vadd_vadd, add_neg_cancel, zero_vadd],
        fun h ↦ by rw [h, vadd_vadd, neg_add_cancel, zero_vadd]⟩
    rw [hiff]
  · simp [hij]

/-- Coefficient formula for the `(i, u)`-th coordinate series of `a` with respect to
`cosetBasis`. -/
@[simp]
theorem coeff_cosetBasis_repr (a : NovikovModule R F) (i : ι) (u : H ⧸ K) (k : K) :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    ((cosetBasis K hF s hs r).repr a (i, u)).coeff k =
      a.val ⟨i, (s u + (k : H)) +ᵥ r i⟩ := by
  intro _
  simp [cosetBasis, Module.Basis.ofEquivFun_repr_apply]

/-- Over a finite-index subgroup `K ≤ H`, `NovikovModule R F` is a free module over
`NovikovSeries R K (N.comp K.subtype)`. -/
theorem moduleFree_novikovSeries_addSubgroup :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    Module.Free (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) := by
  intro _
  let r₀ : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  exact .of_basis (cosetBasis K hF Quotient.out QuotientAddGroup.out_eq' r₀)

/-- Over a finite-index subgroup `K ≤ H`, `NovikovModule R F` is a finite module over
`NovikovSeries R K (N.comp K.subtype)`. -/
theorem moduleFinite_novikovSeries_addSubgroup :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    Module.Finite (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) := by
  intro _
  let r₀ : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  exact .of_basis (cosetBasis K hF Quotient.out QuotientAddGroup.out_eq' r₀)

end FiniteIndexSubgroup

section FiniteIndexSubgroupRing

variable {R H ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup H] {N : H →+ ℝ}
    (K : AddSubgroup H) [K.FiniteIndex] [Finite ι] {P : ι → Type*} [∀ i, AddTorsor H (P i)]
    {F : (Σ i, P i) → ℝ} (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

/-- Over a nontrivial commutative ring `R`, the rank of `NovikovModule R F` over the subgroup
Novikov ring `NovikovSeries R K (N.comp K.subtype)` equals `Nat.card ι * K.index`. -/
theorem finrank_novikovSeries_addSubgroup :
    let _ : Module (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) :=
      moduleAddSubgroup K hF
    Module.finrank (NovikovSeries R K (N.comp K.subtype)) (NovikovModule R F) =
      Nat.card ι * K.index := by
  intro _
  let r₀ : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  rw [Module.finrank_eq_nat_card_basis (cosetBasis K hF Quotient.out QuotientAddGroup.out_eq' r₀),
    Nat.card_prod, AddSubgroup.index_eq_card]

end FiniteIndexSubgroupRing

/-! ### Active `[Nontrivial]` witnesses for infinite-fibre pushforward and pullback failure -/

section Witnesses

/-- Diagonal tail combination `a(k, n) = 1` on `{(k, n) : ℤ × ℕ | k = ↑n}` and `0` elsewhere, used
to witness `mapDomain` on an infinite-support element along the infinite-fibre projection
`Prod.fst : ℤ × ℕ → ℤ` with potential `(k, n) ↦ -(k : ℝ)`. -/
def infiniteFibreTail : NovikovModule ℤ (fun p : ℤ × ℕ ↦ -(p.1 : ℝ)) :=
  ⟨fun p ↦ if p.1 = (p.2 : ℤ) then 1 else 0, by
    refine mem_iff.mpr fun C ↦ ?_
    let N₀ : ℕ := Nat.ceil (-C)
    refine ((Finset.range (N₀ + 1)).image fun n : ℕ ↦ ((n : ℤ), n)).finite_toSet.subset ?_
    rintro ⟨k, n⟩ ⟨hne, hC⟩
    dsimp only at hne hC
    split_ifs at hne with hk
    · subst hk
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩)
      have hnC : (n : ℝ) < -C := by
        push_cast at hC ⊢
        linarith
      have hnle : n ≤ N₀ := Nat.cast_le.mp (hnC.le.trans (Nat.le_ceil (-C)))
      omega
    · exact False.elim (hne rfl)⟩

/-- Unfolding characterization of `infiniteFibreTail.val`. -/
theorem infiniteFibreTail_def :
    infiniteFibreTail.val = fun p : ℤ × ℕ ↦ if p.1 = (p.2 : ℤ) then (1 : ℤ) else 0 := rfl

/-- Evaluation of `infiniteFibreTail.val` at any pair `p : ℤ × ℕ`. -/
@[simp, grind =]
theorem infiniteFibreTail_apply_val (p : ℤ × ℕ) :
    infiniteFibreTail.val p = if p.1 = (p.2 : ℤ) then (1 : ℤ) else 0 := rfl

/-- Active `[Nontrivial]` witness for `mapDomain` along `Prod.fst : ℤ × ℕ → ℤ`, whose fibres
`{k} × ℕ` are all infinite: `infiniteFibreTail` has infinite support in `NovikovModule ℤ F₁`, yet
`mapDomain` pushes it forward cleanly to a nonzero element taking value `1` on `ℕ ⊆ ℤ` and `0` on
negative integers. -/
theorem infinite_support_and_mapDomain_fst_infiniteFibreTail :
    (∀ k : ℤ, ((Prod.fst : ℤ × ℕ → ℤ) ⁻¹' {k}).Infinite) ∧
      (Function.support infiniteFibreTail.val).Infinite ∧
      ∀ n : ℕ,
        (mapDomain (F₂ := fun k : ℤ ↦ -(k : ℝ)) (RingHom.id ℤ) Prod.fst
          (CutoffProper.of_le_add (B := 0) fun _ ↦ by simp) infiniteFibreTail).val (n : ℤ) = 1 := by
  refine ⟨fun k ↦ ?_, ?_, fun n ↦ ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (k, n))
      (fun m n h ↦ (Prod.mk.inj h).2) fun n ↦ rfl
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n : ℤ), n))
      (fun m n h ↦ (Prod.mk.inj h).2) fun n ↦ ?_
    simp [Function.mem_support]
  · rw [mapDomain_apply_val_eq_sum (RingHom.id ℤ) Prod.fst _ infiniteFibreTail {((n : ℤ), n)}]
    · rw [Finset.sum_singleton]
      simp
    · rintro ⟨k, m⟩ hne rfl
      rw [infiniteFibreTail_apply_val] at hne
      split_ifs at hne with hkm
      · obtain rfl : n = m := Int.ofNat_inj.mp hkm
        exact Finset.mem_singleton_self _
      · exact False.elim (hne rfl)
    · intro p hp
      rw [Finset.mem_singleton.mp hp]

/-- Strict separation witness showing `CutoffProper` is strictly broader than upper potential-affine
bounds: on `ℕ` with `F₁ n = -(n : ℝ) ^ 2` and `F₂ n = -(n : ℝ)`, the identity map is cutoff-proper
yet satisfies no upper potential-affine bound `F₂ n ≤ c * F₁ n + B` with `c > 0`. -/
theorem exists_cutoffProper_and_not_exists_potential_affine_nat :
    CutoffProper (fun n : ℕ ↦ -((n : ℝ) ^ 2)) (fun n : ℕ ↦ -(n : ℝ)) id ∧
      ¬ ∃ c > 0, ∃ B : ℝ, ∀ n : ℕ, -(n : ℝ) ≤ c * -((n : ℝ) ^ 2) + B := by
  constructor
  · intro C'
    refine ⟨-(max 0 (-C')) ^ 2 - 1, fun n hn ↦ ?_⟩
    dsimp only [id_eq] at hn
    have hn_le : (n : ℝ) ≤ max 0 (-C') := by
      have : (n : ℝ) < -C' := by linarith
      exact this.le.trans (le_max_right 0 (-C'))
    have hsq : (n : ℝ) ^ 2 ≤ (max 0 (-C')) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    linarith
  · rintro ⟨c, hc, B, hB⟩
    let m : ℕ := Nat.ceil ((1 + max 0 B) / c) + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 : (1 + max 0 B) / c < m := by
      have hceil : (1 + max 0 B) / c ≤ Nat.ceil ((1 + max 0 B) / c) := Nat.le_ceil _
      have : ((Nat.ceil ((1 + max 0 B) / c) : ℕ) : ℝ) < m := by
        dsimp only [m]; push_cast; linarith
      linarith
    have h2 : 1 + max 0 B < c * m := by
      have := (div_lt_iff₀ hc).mp h1
      linarith
    have hm1 : (1 : ℝ) ≤ m := by
      dsimp only [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((1 + max 0 B) / c))]
    have h3 : (1 + max 0 B) * m < c * (m : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_right h2 hm_pos
      linarith [sq (m : ℝ)]
    have hBm : B ≤ max 0 B * m := by
      have hBmax : B ≤ max 0 B := le_max_right 0 B
      have hmax0 : 0 ≤ max 0 B := le_max_left 0 B
      nlinarith
    linarith [hB m]

/-- Counterexample witness showing that the finite-fibre hypothesis in `comapDomain` is
indispensable: for `F₁ (k, n) = -(k : ℝ)` on `ℤ × ℕ` and `F₂ k = -(k : ℝ)` on `ℤ`, `Prod.fst`
satisfies the exact potential identity `1 * F₁ s - 0 = F₂ (Prod.fst s)`, yet precomposing the point
mass `single 0 1 ∈ NovikovModule ℤ F₂` with `Prod.fst` does not lie in `NovikovModule ℤ F₁`. -/
theorem exists_val_comp_fst_notMem_novikovModule :
    (∀ s : ℤ × ℕ, 1 * (-(s.1 : ℝ) : ℝ) - 0 ≤ -((Prod.fst s : ℤ) : ℝ)) ∧
      ∃ b : NovikovModule ℤ (fun k : ℤ ↦ -(k : ℝ)),
        b.val ∘ Prod.fst ∉ NovikovModule ℤ (fun p : ℤ × ℕ ↦ -(p.1 : ℝ)) := by
  refine ⟨fun s ↦ by simp, ⟨single (0 : ℤ) (1 : ℤ), fun hmem ↦ ?_⟩⟩
  have hfin : {p : ℤ × ℕ | (single (0 : ℤ) (1 : ℤ) :
      NovikovModule ℤ (fun k : ℤ ↦ -(k : ℝ))).val p.1 ≠ 0 ∧ (-1 : ℝ) < -(p.1 : ℝ)}.Finite :=
    mem_iff.mp hmem (-1)
  have hinf : {p : ℤ × ℕ | (single (0 : ℤ) (1 : ℤ) :
      NovikovModule ℤ (fun k : ℤ ↦ -(k : ℝ))).val p.1 ≠ 0 ∧ (-1 : ℝ) < -(p.1 : ℝ)}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((0 : ℤ), n))
      (fun m n h ↦ (Prod.mk.inj h).2) fun n ↦ ?_
    simp
  exact hinf hfin

end Witnesses

end NovikovModule
