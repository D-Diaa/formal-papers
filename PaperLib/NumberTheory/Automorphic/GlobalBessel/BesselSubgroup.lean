module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic

/-!
# Gan–Gross–Prasad Bessel Subgroups, Generic Unipotent Characters, and Equivariant Functionals

In the branching and automorphic period framework of Gan, Gross, and Prasad (*Astérisque* 346,
2012, §§12–16) and W. Zhang (*J. Amer. Math. Soc.* 27, 2014, §§1.1–1.2), restriction problems for
classical groups are governed by a Bessel subgroup `R = N ⋊[φ] H ≤ H × G` built from `ι : H →* G`
normalizing `embN : N →* G`, paired with an `H`-invariant character `ψ` and twist `χ`.

## Main declarations

- `GlobalBessel.diagBesselHom`, `GlobalBessel.diagBesselSubgroup`,
  `GlobalBessel.semidirectBesselHom`, `GlobalBessel.besselSubgroup`,
  `GlobalBessel.besselSubgroupAmbientHom`, `GlobalBessel.besselSubgroupAmbient`
- `GlobalBessel.IsActionInvariantChar`, `GlobalBessel.besselCharRaw`,
  `GlobalBessel.isMul_besselCharRaw_iff_isActionInvariantChar`, `GlobalBessel.besselSemidirectChar`
- `GlobalBessel.IsBesselBilinearForm`, `GlobalBessel.besselBilinearSubmodule`,
  `GlobalBessel.IsBesselFunctional`, `GlobalBessel.besselFunctionalSubmodule`,
  `GlobalBessel.eq_zero_of_centralChar_mismatch`,
  `GlobalBessel.exists_scalar_eq_of_rankOne_besselHom`
- `GlobalBessel.diagBesselUnitaryEmbed`, `GlobalBessel.besselFunctionalUnitaryProj`,
  `GlobalBessel.besselBilinearSubmodule_unitary_det_eq_bot`,
  `GlobalBessel.besselSubgroupMirabolicStab`, `GlobalBessel.not_mul_besselCharRaw_counterexample`
-/

@[expose] public section
open scoped commutatorElement TensorProduct
namespace GlobalBessel

/-! ### 1. Diagonal and Semidirect Gan–Gross–Prasad Bessel Subgroups -/

section DiagonalMonoid
variable {H G : Type*} [Monoid H] [Monoid G]
/-- The diagonal Gan–Gross–Prasad Bessel embedding `h ↦ (h, ι h)` into `H × G`. -/
def diagBesselHom (ι : H →* G) : H →* H × G := MonoidHom.prod (MonoidHom.id H) ι

@[simp, grind =] theorem diagBesselHom_apply (ι : H →* G) (h : H) : diagBesselHom ι h = (h, ι h) :=
  rfl

theorem diagBesselHom_injective (ι : H →* G) : Function.Injective (diagBesselHom ι) :=
  fun _ _ heq ↦ congrArg Prod.fst heq
end DiagonalMonoid

section DiagonalGroup
variable {H G : Type*} [Group H] [Group G]
/-- The diagonal Bessel subgroup `Δ_ι H = {(h, ι h) : h ∈ H} ≤ H × G`. -/
def diagBesselSubgroup (ι : H →* G) : Subgroup (H × G) := (diagBesselHom ι).range

@[simp, grind =] theorem mem_diagBesselSubgroup_iff {ι : H →* G} {x : H × G} :
    x ∈ diagBesselSubgroup ι ↔ x.2 = ι x.1 := by
  rw [diagBesselSubgroup, MonoidHom.mem_range]
  refine ⟨?_, fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩
  rintro ⟨h, rfl⟩
  rfl

theorem diagBesselSubgroup_inf_bot_prod (ι : H →* G) (K : Subgroup G) :
    diagBesselSubgroup ι ⊓ (⊥ : Subgroup H).prod K = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨h, g⟩ hx
  rw [Subgroup.mem_inf, mem_diagBesselSubgroup_iff, Subgroup.mem_prod, Subgroup.mem_bot] at hx
  rcases hx with ⟨hdiag, rfl, _⟩
  rw [map_one] at hdiag
  subst hdiag
  exact Subgroup.one_mem ⊥

@[simp] theorem diagBesselSubgroup_inf_bot_prod_center (ι : H →* G) :
    diagBesselSubgroup ι ⊓ (⊥ : Subgroup H).prod (Subgroup.center G) = ⊥ :=
  diagBesselSubgroup_inf_bot_prod ι (Subgroup.center G)

theorem diagBesselSubgroup_inf_center_prod_center (ι : H →* G) :
    diagBesselSubgroup ι ⊓ (Subgroup.center H).prod (Subgroup.center G) =
      (Subgroup.center H ⊓ (Subgroup.center G).comap ι).map (diagBesselHom ι) := by
  ext ⟨h, g⟩
  simp only [Subgroup.mem_inf, mem_diagBesselSubgroup_iff, Subgroup.mem_prod, Subgroup.mem_map,
    Subgroup.mem_comap, diagBesselHom_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, hzH, hzG⟩
    exact ⟨h, ⟨hzH, hzG⟩, rfl, rfl⟩
  · rintro ⟨_, ⟨hzH, hzG⟩, rfl, rfl⟩
    exact ⟨rfl, hzH, hzG⟩

theorem diagBesselSubgroup_inf_top_prod_center_eq_bot {ι : H →* G}
    (hι : Function.Injective ι) (hZ : ι.range ⊓ Subgroup.center G = ⊥) :
    diagBesselSubgroup ι ⊓ (⊤ : Subgroup H).prod (Subgroup.center G) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨h, g⟩ hx
  rw [Subgroup.mem_inf, mem_diagBesselSubgroup_iff, Subgroup.mem_prod] at hx
  rcases hx with ⟨hdiag, _, hzG⟩
  have hmem : g ∈ ι.range ⊓ Subgroup.center G := ⟨⟨h, hdiag.symm⟩, hzG⟩
  rw [hZ, Subgroup.mem_bot] at hmem
  subst hmem
  have hh : h = 1 := hι (by rw [← hdiag, map_one])
  subst hh
  exact Subgroup.one_mem ⊥
end DiagonalGroup

section SemidirectBessel
variable {N H G : Type*} [Group N] [Group H] [Group G]
/-- Ambient Gan–Gross–Prasad Bessel homomorphism `N ⋊[φ] H →* G`, `(n, h) ↦ embN n * ι h`. -/
def besselSubgroupAmbientHom (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) : N ⋊[φ] H →* G :=
  SemidirectProduct.lift embN ι fun h ↦ MonoidHom.ext (hconj h)

/-- General Bessel subgroup homomorphism `N ⋊[φ] H →* H × G`, `(n, h) ↦ (h, embN n * ι h)`. -/
def semidirectBesselHom (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) : N ⋊[φ] H →* H × G :=
  MonoidHom.prod SemidirectProduct.rightHom (besselSubgroupAmbientHom ι φ embN hconj)

/-- General Gan–Gross–Prasad Bessel subgroup `R ≤ H × G`. -/
def besselSubgroup (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) : Subgroup (H × G) :=
  (semidirectBesselHom ι φ embN hconj).range

/-- Ambient Gan–Gross–Prasad Bessel subgroup inside `G`. -/
def besselSubgroupAmbient (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) : Subgroup G :=
  (besselSubgroupAmbientHom ι φ embN hconj).range

section SemidirectProps
variable {ι : H →* G} {φ : H →* MulAut N} {embN : N →* G}
  {hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹}
@[simp, grind =] theorem besselSubgroupAmbientHom_apply (x : N ⋊[φ] H) :
    besselSubgroupAmbientHom ι φ embN hconj x = embN x.left * ι x.right := rfl

@[simp, grind =] theorem semidirectBesselHom_apply (x : N ⋊[φ] H) :
    semidirectBesselHom ι φ embN hconj x = (x.right, embN x.left * ι x.right) := rfl

@[simp, grind =] theorem mem_besselSubgroup_iff {x : H × G} :
    x ∈ besselSubgroup ι φ embN hconj ↔ ∃ n : N, x.2 = embN n * ι x.1 := by
  rw [besselSubgroup, MonoidHom.mem_range]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨⟨n, x.1⟩, Prod.ext rfl hn.symm⟩⟩
  rintro ⟨r, rfl⟩
  exact ⟨r.left, rfl⟩

@[simp, grind =] theorem mem_besselSubgroupAmbient_iff {g : G} :
    g ∈ besselSubgroupAmbient ι φ embN hconj ↔ ∃ (n : N) (h : H), embN n * ι h = g := by
  rw [besselSubgroupAmbient, MonoidHom.mem_range]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.left, r.right, hr⟩, fun ⟨n, h, hg⟩ ↦ ⟨⟨n, h⟩, hg⟩⟩

theorem semidirectBesselHom_injective (hemb : Function.Injective embN) :
    Function.Injective (semidirectBesselHom ι φ embN hconj) := by
  intro x y hxy
  have hright : x.right = y.right := congrArg Prod.fst hxy
  have hprod : embN x.left * ι x.right = embN y.left * ι y.right := congrArg Prod.snd hxy
  rw [hright] at hprod
  exact SemidirectProduct.ext (hemb (mul_right_cancel hprod)) hright

theorem besselSubgroupAmbientHom_injective (hemb : Function.Injective embN)
    (hι : Function.Injective ι) (hdisj : embN.range ⊓ ι.range = ⊥) :
    Function.Injective (besselSubgroupAmbientHom ι φ embN hconj) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker, besselSubgroupAmbientHom_apply] at hx
  have heq : embN x.left = ι x.right⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left hx
  have hmem : embN x.left ∈ embN.range ⊓ ι.range := ⟨⟨x.left, rfl⟩, ⟨x.right⁻¹, heq.symm⟩⟩
  rw [hdisj, Subgroup.mem_bot] at hmem
  have hn : x.left = 1 := hemb (by rw [hmem, map_one])
  have hh : x.right = 1 := inv_eq_one.mp (hι (by rw [← heq, hmem, map_one]))
  rw [Subgroup.mem_bot]
  exact SemidirectProduct.ext hn hh
end SemidirectProps

theorem diagBesselSubgroup_le_besselSubgroup (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) :
    diagBesselSubgroup ι ≤ besselSubgroup ι φ embN hconj := by
  intro x hx
  rw [mem_diagBesselSubgroup_iff] at hx
  exact mem_besselSubgroup_iff.mpr ⟨1, by rw [map_one, one_mul, hx]⟩

theorem semidirectBesselHom_injective_iff (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) :
    Function.Injective (semidirectBesselHom ι φ embN hconj) ↔ Function.Injective embN :=
  ⟨fun hinj _ _ hn ↦ SemidirectProduct.inl_injective (hinj (by simp [hn])),
   semidirectBesselHom_injective⟩

theorem besselSubgroupAmbientHom_injective_iff (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) :
    Function.Injective (besselSubgroupAmbientHom ι φ embN hconj) ↔
      Function.Injective embN ∧ Function.Injective ι ∧ embN.range ⊓ ι.range = ⊥ := by
  refine ⟨fun hinj ↦ ⟨fun _ _ hn ↦ SemidirectProduct.inl_injective (hinj (by simp [hn])),
    fun _ _ hh ↦ SemidirectProduct.inr_injective (hinj (by simp [hh])), ?_⟩,
    fun ⟨hemb, hι, hdisj⟩ ↦ besselSubgroupAmbientHom_injective hemb hι hdisj⟩
  rw [eq_bot_iff]
  rintro g ⟨⟨n, rfl⟩, ⟨h, hh⟩⟩
  have hinl : (SemidirectProduct.inl n : N ⋊[φ] H) = SemidirectProduct.inr h := hinj (by simp [hh])
  have hn1 : n = 1 := by simpa using congrArg SemidirectProduct.left hinl
  rw [hn1, map_one]
  exact Subgroup.one_mem ⊥
end SemidirectBessel

/-! ### 2. Generic Unipotent Characters and Exact Multiplicativity Characterization -/

section ActionInvariantChar
variable {N H M : Type*} [Group N] [Group H]
/-- A character `ψ : N →* M` is `φ`-invariant if `ψ (φ h n) = ψ n` for all `h : H` and `n : N`. -/
def IsActionInvariantChar [Monoid M] (φ : H →* MulAut N) (ψ : N →* M) : Prop :=
  ∀ (h : H) (n : N), ψ (φ h n) = ψ n

@[simp] theorem isActionInvariantChar_one [Monoid M] (φ : H →* MulAut N) :
    IsActionInvariantChar φ (1 : N →* M) := fun _ _ ↦ rfl

@[simp] theorem isActionInvariantChar_trivial_action [Monoid M] (ψ : N →* M) :
    IsActionInvariantChar (1 : H →* MulAut N) ψ := fun _ _ ↦ rfl

theorem IsActionInvariantChar.mul [CommMonoid M] {φ : H →* MulAut N} {ψ₁ ψ₂ : N →* M}
    (h₁ : IsActionInvariantChar φ ψ₁) (h₂ : IsActionInvariantChar φ ψ₂) :
    IsActionInvariantChar φ (ψ₁ * ψ₂) := fun h n ↦ by simp [h₁ h n, h₂ h n]

theorem IsActionInvariantChar.inv [CommGroup M] {φ : H →* MulAut N} {ψ : N →* M}
    (hψ : IsActionInvariantChar φ ψ) :
    IsActionInvariantChar φ ψ⁻¹ := fun h n ↦ by simp [hψ h n]

theorem IsActionInvariantChar.comp [Monoid M] {M' : Type*} [Monoid M'] {φ : H →* MulAut N}
    {ψ : N →* M} (hψ : IsActionInvariantChar φ ψ) (f : M →* M') :
    IsActionInvariantChar φ (f.comp ψ) := fun h n ↦ by simp [hψ h n]

/-- Raw product map `(n, h) ↦ ψ n * χ h` on `N ⋊[φ] H`. -/
def besselCharRaw [Monoid M] (φ : H →* MulAut N) (ψ : N →* M) (χ : H →* M) (x : N ⋊[φ] H) : M :=
  ψ x.left * χ x.right

@[simp, grind =] theorem besselCharRaw_apply [Monoid M] (φ : H →* MulAut N) (ψ : N →* M)
    (χ : H →* M) (x : N ⋊[φ] H) : besselCharRaw φ ψ χ x = ψ x.left * χ x.right := rfl

theorem isMul_besselCharRaw_iff_isActionInvariantChar [CancelCommMonoid M]
    (φ : H →* MulAut N) (ψ : N →* M) (χ : H →* M) :
    (∀ x y : N ⋊[φ] H,
      besselCharRaw φ ψ χ (x * y) = besselCharRaw φ ψ χ x * besselCharRaw φ ψ χ y) ↔
      IsActionInvariantChar φ ψ := by
  refine ⟨fun hmul h n ↦ ?_, fun hψ x y ↦ ?_⟩
  · have htest := hmul (SemidirectProduct.inr h) (SemidirectProduct.inl n)
    simp only [besselCharRaw_apply, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, SemidirectProduct.left_inl, one_mul,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, map_one] at htest
    rw [mul_comm (χ h) (ψ n)] at htest
    exact mul_right_cancel htest
  · simp only [besselCharRaw_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      map_mul, hψ x.right y.left]
    exact mul_mul_mul_comm (ψ x.left) (ψ y.left) (χ x.right) (χ y.right)

/-- Bundled Gan–Gross–Prasad semidirect Bessel character `N ⋊[φ] H →* M`. -/
def besselSemidirectChar [CommMonoid M] {φ : H →* MulAut N} {ψ : N →* M}
    (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) : N ⋊[φ] H →* M where
  toFun := besselCharRaw φ ψ χ
  map_one' := by simp
  map_mul' x y := by
    simp only [besselCharRaw_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      map_mul, hψ x.right y.left]
    exact mul_mul_mul_comm (ψ x.left) (ψ y.left) (χ x.right) (χ y.right)

@[simp, grind =] theorem besselSemidirectChar_apply [CommMonoid M] {φ : H →* MulAut N}
    {ψ : N →* M} (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) (x : N ⋊[φ] H) :
    besselSemidirectChar hψ χ x = ψ x.left * χ x.right := rfl

theorem besselSemidirectChar_inl [CommMonoid M] {φ : H →* MulAut N} {ψ : N →* M}
    (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) (n : N) :
    besselSemidirectChar hψ χ (SemidirectProduct.inl n) = ψ n := by simp

theorem besselSemidirectChar_inr [CommMonoid M] {φ : H →* MulAut N} {ψ : N →* M}
    (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) (h : H) :
    besselSemidirectChar hψ χ (SemidirectProduct.inr h) = χ h := by simp

theorem besselChar_commutatorElement_eq_one [CommGroup M] (ψ : N →* M) (n₁ n₂ : N) :
    ψ ⁅n₁, n₂⁆ = 1 :=
  (map_commutatorElement ψ n₁ n₂).trans (Commute.commutator_eq (mul_comm (ψ n₁) (ψ n₂)))

theorem commutator_le_ker_besselChar [CommGroup M] (ψ : N →* M) : commutator N ≤ ψ.ker :=
  commutator_def N ▸ Subgroup.commutator_le.mpr fun n₁ _ n₂ _ ↦
    besselChar_commutatorElement_eq_one ψ n₁ n₂

theorem besselSemidirectChar_commutatorElement_eq_one [CommGroup M] {φ : H →* MulAut N}
    {ψ : N →* M} (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) (x y : N ⋊[φ] H) :
    besselSemidirectChar hψ χ ⁅x, y⁆ = 1 :=
  besselChar_commutatorElement_eq_one (besselSemidirectChar hψ χ) x y

theorem commutator_le_ker_besselSemidirectChar [CommGroup M] {φ : H →* MulAut N} {ψ : N →* M}
    (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) :
    commutator (N ⋊[φ] H) ≤ (besselSemidirectChar hψ χ).ker :=
  commutator_le_ker_besselChar (besselSemidirectChar hψ χ)

theorem besselSemidirectChar_conj [CommGroup M] {φ : H →* MulAut N} {ψ : N →* M}
    (hψ : IsActionInvariantChar φ ψ) (χ : H →* M) (g x : N ⋊[φ] H) :
    besselSemidirectChar hψ χ (g * x * g⁻¹) = besselSemidirectChar hψ χ x := by
  rw [map_mul, map_mul, map_inv, mul_comm (besselSemidirectChar hψ χ g), mul_assoc,
    mul_inv_cancel, mul_one]
end ActionInvariantChar

/-! ### 3. Equivariant Bessel Functionals, Schur Vanishing, and Tensor Multiplicity -/

section BesselBilinearSemiring
variable {𝕜 H G N V₁ V₂ : Type*} [CommSemiring 𝕜] [Monoid H] [Monoid G] [Monoid N]
  [AddCommMonoid V₁] [Module 𝕜 V₁] [AddCommMonoid V₂] [Module 𝕜 V₂]
/-- A `𝕜`-bilinear form `B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜` is `(ι, ρ₁, ρ₂, χ)`-Bessel equivariant. -/
def IsBesselBilinearForm (ι : H →* G) (ρ₁ : Representation 𝕜 H V₁) (ρ₂ : Representation 𝕜 G V₂)
    (χ : H →* 𝕜ˣ) (B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜) : Prop :=
  ∀ (h : H) (v₁ : V₁) (v₂ : V₂), B (ρ₁ h v₁) (ρ₂ (ι h) v₂) = (χ h : 𝕜) * B v₁ v₂

@[simp] theorem isBesselBilinearForm_zero (ι : H →* G) (ρ₁ : Representation 𝕜 H V₁)
    (ρ₂ : Representation 𝕜 G V₂) (χ : H →* 𝕜ˣ) :
    IsBesselBilinearForm ι ρ₁ ρ₂ χ 0 := fun _ _ _ ↦ by simp

/-- General Bessel functional predicate combining `(ι, χ)`-equivariance and `ψ`-equivariance. -/
def IsBesselFunctional (ι : H →* G) (embN : N →* G) (ρ₁ : Representation 𝕜 H V₁)
    (ρ₂ : Representation 𝕜 G V₂) (ψ : N →* 𝕜ˣ) (χ : H →* 𝕜ˣ) (B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜) : Prop :=
  IsBesselBilinearForm ι ρ₁ ρ₂ χ B ∧
    ∀ (n : N) (v₁ : V₁) (v₂ : V₂), B v₁ (ρ₂ (embN n) v₂) = (ψ n : 𝕜) * B v₁ v₂

@[simp] theorem isBesselFunctional_zero (ι : H →* G) (embN : N →* G) (ρ₁ : Representation 𝕜 H V₁)
    (ρ₂ : Representation 𝕜 G V₂) (ψ : N →* 𝕜ˣ) (χ : H →* 𝕜ˣ) :
    IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ 0 :=
  ⟨isBesselBilinearForm_zero ι ρ₁ ρ₂ χ, fun _ _ _ ↦ by simp⟩

section ImplicitSemiring
variable {ι : H →* G} {embN : N →* G} {ρ₁ : Representation 𝕜 H V₁} {ρ₂ : Representation 𝕜 G V₂}
  {ψ : N →* 𝕜ˣ} {χ : H →* 𝕜ˣ}
theorem IsBesselBilinearForm.add {B₁ B₂ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (h₁ : IsBesselBilinearForm ι ρ₁ ρ₂ χ B₁) (h₂ : IsBesselBilinearForm ι ρ₁ ρ₂ χ B₂) :
    IsBesselBilinearForm ι ρ₁ ρ₂ χ (B₁ + B₂) :=
  fun h v₁ v₂ ↦ by simp only [LinearMap.add_apply, h₁ h v₁ v₂, h₂ h v₁ v₂, mul_add]

theorem IsBesselBilinearForm.smul {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (hB : IsBesselBilinearForm ι ρ₁ ρ₂ χ B) (c : 𝕜) :
    IsBesselBilinearForm ι ρ₁ ρ₂ χ (c • B) := fun h v₁ v₂ ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, hB h v₁ v₂]
  ring

theorem IsBesselBilinearForm.comp_intertwining {W₁ W₂ : Type*} [AddCommMonoid W₁] [Module 𝕜 W₁]
    [AddCommMonoid W₂] [Module 𝕜 W₂] {σ₁ : Representation 𝕜 H W₁} {σ₂ : Representation 𝕜 G W₂}
    {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜} (hB : IsBesselBilinearForm ι ρ₁ ρ₂ χ B)
    (f₁ : W₁ →ₗ[𝕜] V₁) (hf₁ : ∀ (h : H) (w₁ : W₁), f₁ (σ₁ h w₁) = ρ₁ h (f₁ w₁))
    (f₂ : W₂ →ₗ[𝕜] V₂) (hf₂ : ∀ (g : G) (w₂ : W₂), f₂ (σ₂ g w₂) = ρ₂ g (f₂ w₂)) :
    IsBesselBilinearForm ι σ₁ σ₂ χ (B.compl₁₂ f₁ f₂) := fun h w₁ w₂ ↦ by
  simp only [LinearMap.compl₁₂_apply, hf₁ h w₁, hf₂ (ι h) w₂, hB h (f₁ w₁) (f₂ w₂)]

theorem isBesselFunctional_of_trivial_unipotent {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (hB : IsBesselBilinearForm ι ρ₁ ρ₂ χ B) :
    IsBesselFunctional ι (1 : N →* G) ρ₁ ρ₂ (1 : N →* 𝕜ˣ) χ B := ⟨hB, fun _ _ _ ↦ by simp⟩

theorem IsBesselFunctional.add {B₁ B₂ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (h₁ : IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B₁) (h₂ : IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B₂) :
    IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ (B₁ + B₂) :=
  ⟨h₁.1.add h₂.1, fun n v₁ v₂ ↦ by
    simp only [LinearMap.add_apply, h₁.2 n v₁ v₂, h₂.2 n v₁ v₂, mul_add]⟩

theorem IsBesselFunctional.smul {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (hB : IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B) (c : 𝕜) :
    IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ (c • B) :=
  ⟨hB.1.smul c, fun n v₁ v₂ ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul, hB.2 n v₁ v₂]
    ring⟩

theorem IsBesselFunctional.comp_intertwining {W₁ W₂ : Type*} [AddCommMonoid W₁] [Module 𝕜 W₁]
    [AddCommMonoid W₂] [Module 𝕜 W₂] {σ₁ : Representation 𝕜 H W₁} {σ₂ : Representation 𝕜 G W₂}
    {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜} (hB : IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B)
    (f₁ : W₁ →ₗ[𝕜] V₁) (hf₁ : ∀ (h : H) (w₁ : W₁), f₁ (σ₁ h w₁) = ρ₁ h (f₁ w₁))
    (f₂ : W₂ →ₗ[𝕜] V₂) (hf₂ : ∀ (g : G) (w₂ : W₂), f₂ (σ₂ g w₂) = ρ₂ g (f₂ w₂)) :
    IsBesselFunctional ι embN σ₁ σ₂ ψ χ (B.compl₁₂ f₁ f₂) :=
  ⟨hB.1.comp_intertwining f₁ hf₁ f₂ hf₂, fun n w₁ w₂ ↦ by
    simp only [LinearMap.compl₁₂_apply, hf₂ (embN n) w₂, hB.2 n (f₁ w₁) (f₂ w₂)]⟩
end ImplicitSemiring

/-- The `𝕜`-submodule of `(ι, ρ₁, ρ₂, χ)`-Bessel equivariant bilinear forms on `V₁ × V₂`. -/
def besselBilinearSubmodule (ι : H →* G) (ρ₁ : Representation 𝕜 H V₁) (ρ₂ : Representation 𝕜 G V₂)
    (χ : H →* 𝕜ˣ) : Submodule 𝕜 (V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜) where
  carrier := {B | IsBesselBilinearForm ι ρ₁ ρ₂ χ B}
  zero_mem' := isBesselBilinearForm_zero ι ρ₁ ρ₂ χ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hB := hB.smul c

@[simp, grind =] theorem mem_besselBilinearSubmodule {ι : H →* G} {ρ₁ : Representation 𝕜 H V₁}
    {ρ₂ : Representation 𝕜 G V₂} {χ : H →* 𝕜ˣ} {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜} :
    B ∈ besselBilinearSubmodule ι ρ₁ ρ₂ χ ↔ IsBesselBilinearForm ι ρ₁ ρ₂ χ B := Iff.rfl

/-- The `𝕜`-submodule of Gan–Gross–Prasad Bessel functionals on `V₁ × V₂`. -/
def besselFunctionalSubmodule (ι : H →* G) (embN : N →* G) (ρ₁ : Representation 𝕜 H V₁)
    (ρ₂ : Representation 𝕜 G V₂) (ψ : N →* 𝕜ˣ) (χ : H →* 𝕜ˣ) :
    Submodule 𝕜 (V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜) where
  carrier := {B | IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B}
  zero_mem' := isBesselFunctional_zero ι embN ρ₁ ρ₂ ψ χ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hB := hB.smul c

@[simp, grind =] theorem mem_besselFunctionalSubmodule {ι : H →* G} {embN : N →* G}
    {ρ₁ : Representation 𝕜 H V₁} {ρ₂ : Representation 𝕜 G V₂} {ψ : N →* 𝕜ˣ} {χ : H →* 𝕜ˣ}
    {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜} :
    B ∈ besselFunctionalSubmodule ι embN ρ₁ ρ₂ ψ χ ↔
      IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B := Iff.rfl

theorem besselFunctionalSubmodule_le_besselBilinearSubmodule (ι : H →* G) (embN : N →* G)
    (ρ₁ : Representation 𝕜 H V₁) (ρ₂ : Representation 𝕜 G V₂) (ψ : N →* 𝕜ˣ) (χ : H →* 𝕜ˣ) :
    besselFunctionalSubmodule ι embN ρ₁ ρ₂ ψ χ ≤ besselBilinearSubmodule ι ρ₁ ρ₂ χ :=
  fun _ hB ↦ hB.1
end BesselBilinearSemiring

section BesselFunctionalGroup
variable {𝕜 H G N V₁ V₂ : Type*} [CommRing 𝕜] [Group H] [Group G] [Group N]
  [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
private lemma rep_mul_apply {M V : Type*} [Monoid M] [AddCommMonoid V] [Module 𝕜 V]
    (ρ : Representation 𝕜 M V) (m₁ m₂ : M) (v : V) : ρ (m₁ * m₂) v = ρ m₁ (ρ m₂ v) := by
  rw [map_mul, mul_apply_eq_comp]

theorem isBesselFunctional_iff_semidirect_equivariant (ι : H →* G) (φ : H →* MulAut N)
    (embN : N →* G) (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹)
    (ρ₁ : Representation 𝕜 H V₁) (ρ₂ : Representation 𝕜 G V₂) (ψ : N →* 𝕜ˣ) (χ : H →* 𝕜ˣ)
    (B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜) :
    IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B ↔
      ∀ (x : N ⋊[φ] H) (v₁ : V₁) (v₂ : V₂),
        B (ρ₁ x.right v₁) (ρ₂ (besselSubgroupAmbientHom ι φ embN hconj x) v₂) =
          (ψ x.left : 𝕜) * (χ x.right : 𝕜) * B v₁ v₂ :=
  ⟨fun hB x v₁ v₂ ↦ by rw [besselSubgroupAmbientHom_apply, rep_mul_apply, hB.2, hB.1, mul_assoc],
   fun hsemi ↦ ⟨fun h v₁ v₂ ↦ by simpa using hsemi (SemidirectProduct.inr h) v₁ v₂,
     fun n v₁ v₂ ↦ by simpa using hsemi (SemidirectProduct.inl n) v₁ v₂⟩⟩

theorem besselChar_central_intertwines (ρ₁ : Representation 𝕜 H V₁) (z : Subgroup.center H)
    (h : H) (v₁ : V₁) : ρ₁ z (ρ₁ h v₁) = ρ₁ h (ρ₁ z v₁) := by
  rw [← rep_mul_apply, ← Subgroup.mem_center_iff.mp z.2 h, rep_mul_apply]

section ImplicitGroup
variable {ι : H →* G} {φ : H →* MulAut N} {embN : N →* G}
  {ρ₁ : Representation 𝕜 H V₁} {ρ₂ : Representation 𝕜 G V₂} {ψ : N →* 𝕜ˣ} {χ : H →* 𝕜ˣ}
theorem IsBesselFunctional.apply_semidirect
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹)
    (hψ : IsActionInvariantChar φ ψ) {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (hB : IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B) (x : N ⋊[φ] H) (v₁ : V₁) (v₂ : V₂) :
    B (ρ₁ x.right v₁) (ρ₂ (besselSubgroupAmbientHom ι φ embN hconj x) v₂) =
      (besselSemidirectChar hψ χ x : 𝕜) * B v₁ v₂ := by
  rw [(isBesselFunctional_iff_semidirect_equivariant ι φ embN hconj ρ₁ ρ₂ ψ χ B).mp hB]
  simp [besselSemidirectChar_apply]

theorem IsBesselFunctional.isActionInvariantChar_of_ne_zero [IsDomain 𝕜]
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹)
    {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜} (hB : IsBesselFunctional ι embN ρ₁ ρ₂ ψ χ B) (hne : B ≠ 0) :
    IsActionInvariantChar φ ψ := by
  have hex : ∃ (v₁ : V₁) (v₂ : V₂), B v₁ v₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ hall v₁ v₂)
  rcases hex with ⟨v₁, v₂, hv⟩
  intro h n
  have hrel : embN (φ h n) * ι h = ι h * embN n := by rw [hconj h n, inv_mul_cancel_right]
  have hway₁ : B (ρ₁ h v₁) (ρ₂ (embN (φ h n) * ι h) v₂) =
      (ψ (φ h n) : 𝕜) * ((χ h : 𝕜) * B v₁ v₂) := by rw [rep_mul_apply, hB.2, hB.1]
  have hway₂ : B (ρ₁ h v₁) (ρ₂ (embN (φ h n) * ι h) v₂) =
      (χ h : 𝕜) * ((ψ n : 𝕜) * B v₁ v₂) := by rw [hrel, rep_mul_apply, hB.1, hB.2]
  have hdiff : ((ψ (φ h n) : 𝕜) - (ψ n : 𝕜)) * ((χ h : 𝕜) * B v₁ v₂) = 0 := by
    calc
      ((ψ (φ h n) : 𝕜) - (ψ n : 𝕜)) * ((χ h : 𝕜) * B v₁ v₂) =
          (ψ (φ h n) : 𝕜) * ((χ h : 𝕜) * B v₁ v₂) - (χ h : 𝕜) * ((ψ n : 𝕜) * B v₁ v₂) := by ring
      _ = 0 := sub_eq_zero.mpr (hway₁.symm.trans hway₂)
  have hsub : (ψ (φ h n) : 𝕜) - (ψ n : 𝕜) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero (Units.ne_zero (χ h)) hv)
  exact Units.ext (sub_eq_zero.mp hsub)

theorem besselFunctionalSubmodule_eq_bot_of_not_isActionInvariantChar [IsDomain 𝕜]
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹)
    (ρ₁ : Representation 𝕜 H V₁) (ρ₂ : Representation 𝕜 G V₂) (χ : H →* 𝕜ˣ)
    (hnot : ¬ IsActionInvariantChar φ ψ) :
    besselFunctionalSubmodule ι embN ρ₁ ρ₂ ψ χ = ⊥ := by
  rw [eq_bot_iff]
  intro B hB
  rw [Submodule.mem_bot]
  by_contra hne
  exact hnot (hB.isActionInvariantChar_of_ne_zero hconj hne)

theorem eq_zero_of_centralChar_mismatch {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (hB : IsBesselBilinearForm ι ρ₁ ρ₂ χ B) (z : Subgroup.center H) {ω₁ ω₂ : 𝕜}
    (hω₁ : ∀ v₁ : V₁, ρ₁ z v₁ = ω₁ • v₁) (hω₂ : ∀ v₂ : V₂, ρ₂ (ι z) v₂ = ω₂ • v₂)
    (hreg : IsLeftRegular (ω₁ * ω₂ - (χ z : 𝕜))) : B = 0 := by
  refine LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ hreg ?_
  dsimp only [LinearMap.zero_apply]
  have h1 : B (ρ₁ z v₁) (ρ₂ (ι z) v₂) = (ω₁ * ω₂) * B v₁ v₂ := by
    rw [hω₁ v₁, hω₂ v₂]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [mul_zero, sub_mul, h1.symm.trans (hB z v₁ v₂), sub_self]

theorem besselBilinearSubmodule_eq_bot_of_centralChar_mismatch (z : Subgroup.center H) {ω₁ ω₂ : 𝕜}
    (hω₁ : ∀ v₁ : V₁, ρ₁ z v₁ = ω₁ • v₁) (hω₂ : ∀ v₂ : V₂, ρ₂ (ι z) v₂ = ω₂ • v₂)
    (hreg : IsLeftRegular (ω₁ * ω₂ - (χ z : 𝕜))) :
    besselBilinearSubmodule ι ρ₁ ρ₂ χ = ⊥ :=
  eq_bot_iff.mpr fun _ hB ↦ eq_zero_of_centralChar_mismatch hB z hω₁ hω₂ hreg

theorem eq_zero_of_centralChar_ne [NoZeroDivisors 𝕜] {B : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] 𝕜}
    (hB : IsBesselBilinearForm ι ρ₁ ρ₂ χ B) (z : Subgroup.center H) {ω₁ ω₂ : 𝕜}
    (hω₁ : ∀ v₁ : V₁, ρ₁ z v₁ = ω₁ • v₁) (hω₂ : ∀ v₂ : V₂, ρ₂ (ι z) v₂ = ω₂ • v₂)
    (hne : ω₁ * ω₂ ≠ (χ z : 𝕜)) : B = 0 := by
  refine eq_zero_of_centralChar_mismatch hB z hω₁ hω₂ fun a b hab ↦ ?_
  dsimp only at hab
  have hsub : (ω₁ * ω₂ - (χ z : 𝕜)) * (a - b) = 0 := by rw [mul_sub, hab, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))

theorem besselBilinearSubmodule_eq_bot_of_centralChar_ne [NoZeroDivisors 𝕜] (z : Subgroup.center H)
    {ω₁ ω₂ : 𝕜} (hω₁ : ∀ v₁ : V₁, ρ₁ z v₁ = ω₁ • v₁) (hω₂ : ∀ v₂ : V₂, ρ₂ (ι z) v₂ = ω₂ • v₂)
    (hne : ω₁ * ω₂ ≠ (χ z : 𝕜)) : besselBilinearSubmodule ι ρ₁ ρ₂ χ = ⊥ :=
  eq_bot_iff.mpr fun _ hB ↦ eq_zero_of_centralChar_ne hB z hω₁ hω₂ hne
end ImplicitGroup
end BesselFunctionalGroup

section TensorMultiplicity
variable {𝕜 V₁a V₂a V₁b V₂b : Type*} [CommSemiring 𝕜]
  [AddCommMonoid V₁a] [Module 𝕜 V₁a] [AddCommMonoid V₂a] [Module 𝕜 V₂a]
  [AddCommMonoid V₁b] [Module 𝕜 V₁b] [AddCommMonoid V₂b] [Module 𝕜 V₂b]
/-- External tensor product `(V₁a ⊗[𝕜] V₁b) →ₗ[𝕜] (V₂a ⊗[𝕜] V₂b) →ₗ[𝕜] 𝕜` of two bilinear forms. -/
def besselFunctionalTensorForm (Ba : V₁a →ₗ[𝕜] V₂a →ₗ[𝕜] 𝕜) (Bb : V₁b →ₗ[𝕜] V₂b →ₗ[𝕜] 𝕜) :
    (V₁a ⊗[𝕜] V₁b) →ₗ[𝕜] (V₂a ⊗[𝕜] V₂b) →ₗ[𝕜] 𝕜 :=
  TensorProduct.lift
    { toFun := fun v₁a ↦
        { toFun := fun v₁b ↦ TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ (Ba v₁a) (Bb v₁b))
          map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
            simp only [map_smul, LinearMap.compl₁₂_apply, LinearMap.smul_apply,
              TensorProduct.lift.tmul, LinearMap.mul_apply', RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compl₁₂_apply,
          LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mul_apply', RingHom.id_apply,
          smul_eq_mul]
        ring }

@[simp, grind =] theorem besselFunctionalTensorForm_tmul (Ba : V₁a →ₗ[𝕜] V₂a →ₗ[𝕜] 𝕜)
    (Bb : V₁b →ₗ[𝕜] V₂b →ₗ[𝕜] 𝕜) (v₁a : V₁a) (v₁b : V₁b) (v₂a : V₂a) (v₂b : V₂b) :
    besselFunctionalTensorForm Ba Bb (v₁a ⊗ₜ[𝕜] v₁b) (v₂a ⊗ₜ[𝕜] v₂b) =
      Ba v₁a v₂a * Bb v₁b v₂b := by
  rw [besselFunctionalTensorForm, TensorProduct.lift.tmul]
  exact TensorProduct.lift.tmul v₂a v₂b

section BinaryTensorModel
variable {Ha Ga Hb Gb : Type*} [Monoid Ha] [Monoid Ga] [Monoid Hb] [Monoid Gb]
  {ιa : Ha →* Ga} {ιb : Hb →* Gb}
  {ρ₁a : Representation 𝕜 Ha V₁a} {ρ₂a : Representation 𝕜 Ga V₂a}
  {ρ₁b : Representation 𝕜 Hb V₁b} {ρ₂b : Representation 𝕜 Gb V₂b}
  {χa : Ha →* 𝕜ˣ} {χb : Hb →* 𝕜ˣ}
  {Ba : V₁a →ₗ[𝕜] V₂a →ₗ[𝕜] 𝕜} {Bb : V₁b →ₗ[𝕜] V₂b →ₗ[𝕜] 𝕜}
theorem isBesselBilinearForm_besselFunctionalTensorForm
    (hBa : IsBesselBilinearForm ιa ρ₁a ρ₂a χa Ba) (hBb : IsBesselBilinearForm ιb ρ₁b ρ₂b χb Bb) :
    IsBesselBilinearForm (ιa.prodMap ιb)
      (Representation.tprod (ρ₁a.comp (MonoidHom.fst Ha Hb)) (ρ₁b.comp (MonoidHom.snd Ha Hb)))
      (Representation.tprod (ρ₂a.comp (MonoidHom.fst Ga Gb)) (ρ₂b.comp (MonoidHom.snd Ga Gb)))
      ((χa.comp (MonoidHom.fst Ha Hb)) * (χb.comp (MonoidHom.snd Ha Hb)))
      (besselFunctionalTensorForm Ba Bb) := by
  intro ⟨ha, hb⟩ t₁ t₂
  have heq :
      (besselFunctionalTensorForm Ba Bb).compl₁₂
        (TensorProduct.map (ρ₁a ha) (ρ₁b hb)) (TensorProduct.map (ρ₂a (ιa ha)) (ρ₂b (ιb hb))) =
      ((χa ha : 𝕜) * (χb hb : 𝕜)) • besselFunctionalTensorForm Ba Bb :=
    TensorProduct.ext' fun v₁a v₁b ↦ TensorProduct.ext' fun v₂a v₂b ↦ by
      simp only [LinearMap.compl₁₂_apply, TensorProduct.map_tmul, besselFunctionalTensorForm_tmul,
        LinearMap.smul_apply, smul_eq_mul, hBa ha v₁a v₂a, hBb hb v₁b v₂b]
      ring
  simpa using LinearMap.congr_fun (LinearMap.congr_fun heq t₁) t₂

theorem exists_scalar_eq_of_rankOne_besselHom
    (hRankA : ∀ La : V₁a →ₗ[𝕜] V₂a →ₗ[𝕜] 𝕜, IsBesselBilinearForm ιa ρ₁a ρ₂a χa La →
      ∃ ca : 𝕜, La = ca • Ba)
    (hRankB : ∀ Lb : V₁b →ₗ[𝕜] V₂b →ₗ[𝕜] 𝕜, IsBesselBilinearForm ιb ρ₁b ρ₂b χb Lb →
      ∃ cb : 𝕜, Lb = cb • Bb)
    {u₁a : V₁a} {u₂a : V₂a} (huA : Ba u₁a u₂a = 1)
    {B : (V₁a ⊗[𝕜] V₁b) →ₗ[𝕜] (V₂a ⊗[𝕜] V₂b) →ₗ[𝕜] 𝕜}
    (hB : IsBesselBilinearForm (ιa.prodMap ιb)
      (Representation.tprod (ρ₁a.comp (MonoidHom.fst Ha Hb)) (ρ₁b.comp (MonoidHom.snd Ha Hb)))
      (Representation.tprod (ρ₂a.comp (MonoidHom.fst Ga Gb)) (ρ₂b.comp (MonoidHom.snd Ga Gb)))
      ((χa.comp (MonoidHom.fst Ha Hb)) * (χb.comp (MonoidHom.snd Ha Hb))) B) :
    ∃ c : 𝕜, B = c • besselFunctionalTensorForm Ba Bb := by
  have hSliceA : ∀ (v₁a : V₁a) (v₁b : V₁b) (v₂a : V₂a) (v₂b : V₂b),
      B (v₁a ⊗ₜ[𝕜] v₁b) (v₂a ⊗ₜ[𝕜] v₂b) =
        B (u₁a ⊗ₜ[𝕜] v₁b) (u₂a ⊗ₜ[𝕜] v₂b) * Ba v₁a v₂a := by
    intro v₁a v₁b v₂a v₂b
    have hLa : IsBesselBilinearForm ιa ρ₁a ρ₂a χa
        (B.compl₁₂ ((TensorProduct.mk 𝕜 V₁a V₁b).flip v₁b)
          ((TensorProduct.mk 𝕜 V₂a V₂b).flip v₂b)) := fun ha xa ya ↦ by
      simpa using hB (ha, 1) (xa ⊗ₜ[𝕜] v₁b) (ya ⊗ₜ[𝕜] v₂b)
    rcases hRankA _ hLa with ⟨ca, hca⟩
    have hca_val : ca = B (u₁a ⊗ₜ[𝕜] v₁b) (u₂a ⊗ₜ[𝕜] v₂b) := by
      simpa [huA] using (LinearMap.congr_fun (LinearMap.congr_fun hca u₁a) u₂a).symm
    simpa [hca_val] using LinearMap.congr_fun (LinearMap.congr_fun hca v₁a) v₂a
  have hLb : IsBesselBilinearForm ιb ρ₁b ρ₂b χb
      (B.compl₁₂ (TensorProduct.mk 𝕜 V₁a V₁b u₁a) (TensorProduct.mk 𝕜 V₂a V₂b u₂a)) :=
    fun hb xb yb ↦ by simpa using hB (1, hb) (u₁a ⊗ₜ[𝕜] xb) (u₂a ⊗ₜ[𝕜] yb)
  rcases hRankB _ hLb with ⟨c, hc⟩
  refine ⟨c, TensorProduct.ext' fun v₁a v₁b ↦ TensorProduct.ext' fun v₂a v₂b ↦ ?_⟩
  have hLb_eval : B (u₁a ⊗ₜ[𝕜] v₁b) (u₂a ⊗ₜ[𝕜] v₂b) = c * Bb v₁b v₂b := by
    simpa using LinearMap.congr_fun (LinearMap.congr_fun hc v₁b) v₂b
  rw [hSliceA v₁a v₁b v₂a v₂b, hLb_eval, LinearMap.smul_apply, LinearMap.smul_apply,
    besselFunctionalTensorForm_tmul, smul_eq_mul]
  ring

theorem eq_eval_smul_of_rankOne_besselHom
    (hRankA : ∀ La : V₁a →ₗ[𝕜] V₂a →ₗ[𝕜] 𝕜, IsBesselBilinearForm ιa ρ₁a ρ₂a χa La →
      ∃ ca : 𝕜, La = ca • Ba)
    (hRankB : ∀ Lb : V₁b →ₗ[𝕜] V₂b →ₗ[𝕜] 𝕜, IsBesselBilinearForm ιb ρ₁b ρ₂b χb Lb →
      ∃ cb : 𝕜, Lb = cb • Bb)
    {u₁a : V₁a} {u₂a : V₂a} (huA : Ba u₁a u₂a = 1) {u₁b : V₁b} {u₂b : V₂b} (huB : Bb u₁b u₂b = 1)
    {B : (V₁a ⊗[𝕜] V₁b) →ₗ[𝕜] (V₂a ⊗[𝕜] V₂b) →ₗ[𝕜] 𝕜}
    (hB : IsBesselBilinearForm (ιa.prodMap ιb)
      (Representation.tprod (ρ₁a.comp (MonoidHom.fst Ha Hb)) (ρ₁b.comp (MonoidHom.snd Ha Hb)))
      (Representation.tprod (ρ₂a.comp (MonoidHom.fst Ga Gb)) (ρ₂b.comp (MonoidHom.snd Ga Gb)))
      ((χa.comp (MonoidHom.fst Ha Hb)) * (χb.comp (MonoidHom.snd Ha Hb))) B) :
    B = B (u₁a ⊗ₜ[𝕜] u₁b) (u₂a ⊗ₜ[𝕜] u₂b) • besselFunctionalTensorForm Ba Bb := by
  rcases exists_scalar_eq_of_rankOne_besselHom hRankA hRankB huA hB with ⟨c, hc⟩
  have heval : B (u₁a ⊗ₜ[𝕜] u₁b) (u₂a ⊗ₜ[𝕜] u₂b) = c := by
    rw [hc]
    simp [huA, huB]
  rw [heval]
  exact hc
end BinaryTensorModel
end TensorMultiplicity

/-! ### 4. Unitary `U(1) ↪ U(2)` Non-Vacuity, Multiplicity One, and Central-Character Sharpness -/

section UnitaryWitness
/-- Corank-`1` unitary Gan–Gross–Prasad embedding `Circle →* Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def diagBesselUnitaryEmbed : Circle →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun u := ⟨Matrix.diagonal ![↑u, (1 : ℂ)], by
    have hmul : star ![↑u, (1 : ℂ)] * ![↑u, (1 : ℂ)] = 1 := funext fun i ↦ by
      fin_cases i
      · simp [(Circle.coe_inv_eq_conj u).symm]
      · simp
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    exact ⟨hmul, mul_comm (star ![↑u, (1 : ℂ)]) ![↑u, (1 : ℂ)] ▸ hmul⟩⟩
  map_one' := Subtype.ext (by
    dsimp only [Submonoid.coe_one]
    rw [← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    · rfl
    · rfl)
  map_mul' u₁ u₂ := Subtype.ext (by
    rw [Submonoid.coe_mul, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    · simp
    · simp)

private lemma coe_diagBesselUnitaryEmbed (u : Circle) :
    (diagBesselUnitaryEmbed u : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![↑u, (1 : ℂ)] := rfl

theorem diagBesselUnitaryEmbed_injective : Function.Injective diagBesselUnitaryEmbed :=
  fun _ _ heq ↦ Circle.ext (by
    simpa [coe_diagBesselUnitaryEmbed] using
      congr_fun (congr_fun (congrArg Subtype.val heq) 0) 0)

private def unitarySwapMatrix : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma coe_unitarySwapMatrix :
    (unitarySwapMatrix : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun i j : Fin 2 ↦
      if i = j then 0 else 1 := rfl

theorem diagBesselUnitaryEmbed_range_inf_center_eq_bot :
    diagBesselUnitaryEmbed.range ⊓ Subgroup.center (Matrix.unitaryGroup (Fin 2) ℂ) = ⊥ := by
  rw [eq_bot_iff]
  rintro g hx
  rw [Subgroup.mem_inf] at hx
  rcases hx with ⟨⟨u, rfl⟩, hz⟩
  have hentry := congr_fun (congr_fun (congrArg Subtype.val
    (Subgroup.mem_center_iff.mp hz unitarySwapMatrix)) 0) 1
  have hu : u = 1 := Circle.ext (by
    simpa [coe_diagBesselUnitaryEmbed, coe_unitarySwapMatrix, Matrix.mul_apply,
      Fin.sum_univ_two] using hentry.symm)
  rw [hu, map_one]
  exact Subgroup.one_mem ⊥

theorem diagBesselSubgroup_unitary_inf_top_prod_center_eq_bot :
    diagBesselSubgroup diagBesselUnitaryEmbed ⊓
      (⊤ : Subgroup Circle).prod (Subgroup.center (Matrix.unitaryGroup (Fin 2) ℂ)) = ⊥ :=
  diagBesselSubgroup_inf_top_prod_center_eq_bot diagBesselUnitaryEmbed_injective
    diagBesselUnitaryEmbed_range_inf_center_eq_bot

/-- Weight-`m` character representation `u ↦ (z ↦ u^m * z)` of `Circle` on `ℂ`. -/
noncomputable def besselFunctionalUnitaryCharRep (m : ℤ) : Representation ℂ Circle ℂ where
  toFun u := ((u ^ m : Circle) : ℂ) • LinearMap.id
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [mul_zpow, Circle.coe_mul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      mul_apply_eq_comp]
    ring

private lemma besselFunctionalUnitaryCharRep_apply (m : ℤ) (u : Circle) (z : ℂ) :
    besselFunctionalUnitaryCharRep m u z = ((u ^ m : Circle) : ℂ) * z := rfl

/-- Standard `2`-dimensional defining representation of `U(2)` on `Fin 2 → ℂ`. -/
noncomputable def besselFunctionalUnitaryStdRep :
    Representation ℂ (Matrix.unitaryGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp

private lemma besselFunctionalUnitaryStdRep_apply
    (g : Matrix.unitaryGroup (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    besselFunctionalUnitaryStdRep g w = Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) w := rfl

/-- Determinant-scaled representation `g ↦ (v ↦ det(g) • v)` of `U(2)` on `Fin 2 → ℂ`. -/
noncomputable def besselFunctionalUnitaryDetRep :
    Representation ℂ (Matrix.unitaryGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  toFun g := (g : Matrix (Fin 2) (Fin 2) ℂ).det • LinearMap.id
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [Submonoid.coe_mul, Matrix.det_mul, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, mul_apply_eq_comp]
    ring

private lemma besselFunctionalUnitaryDetRep_apply
    (g : Matrix.unitaryGroup (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    besselFunctionalUnitaryDetRep g w = (g : Matrix (Fin 2) (Fin 2) ℂ).det • w := rfl

/-- Canonical nonzero Bessel bilinear form `(z, w) ↦ z * w 0` on `ℂ × (Fin 2 → ℂ)`. -/
def besselFunctionalUnitaryProj : ℂ →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun z :=
    { toFun := fun w ↦ z * w 0
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_assoc]

@[simp] theorem besselFunctionalUnitaryProj_apply (z : ℂ) (w : Fin 2 → ℂ) :
    besselFunctionalUnitaryProj z w = z * w 0 := rfl

theorem isBesselBilinearForm_besselFunctionalUnitaryProj :
    IsBesselBilinearForm diagBesselUnitaryEmbed (besselFunctionalUnitaryCharRep (-1))
      besselFunctionalUnitaryStdRep 1 besselFunctionalUnitaryProj := by
  intro u z w
  simp only [besselFunctionalUnitaryProj_apply, besselFunctionalUnitaryCharRep_apply,
    besselFunctionalUnitaryStdRep_apply, coe_diagBesselUnitaryEmbed, zpow_neg_one, Circle.coe_inv,
    Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, MonoidHom.one_apply, Units.val_one,
    one_mul]
  have hne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  field_simp [hne]

theorem besselFunctionalUnitaryProj_ne_zero : besselFunctionalUnitaryProj ≠ 0 := fun hzero ↦ by
  have heval := LinearMap.congr_fun (LinearMap.congr_fun hzero 1) ![1, 0]
  norm_num at heval

theorem besselBilinearSubmodule_unitary_ne_bot :
    besselBilinearSubmodule diagBesselUnitaryEmbed (besselFunctionalUnitaryCharRep (-1))
      besselFunctionalUnitaryStdRep 1 ≠ ⊥ := by
  intro hbot
  have hmem : besselFunctionalUnitaryProj ∈
      besselBilinearSubmodule diagBesselUnitaryEmbed (besselFunctionalUnitaryCharRep (-1))
        besselFunctionalUnitaryStdRep 1 := isBesselBilinearForm_besselFunctionalUnitaryProj
  rw [hbot, Submodule.mem_bot] at hmem
  exact besselFunctionalUnitaryProj_ne_zero hmem

theorem exists_scalar_eq_besselFunctionalUnitaryProj {B : ℂ →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ}
    (hB : IsBesselBilinearForm diagBesselUnitaryEmbed (besselFunctionalUnitaryCharRep (-1))
      besselFunctionalUnitaryStdRep 1 B) :
    B = B 1 ![1, 0] • besselFunctionalUnitaryProj := by
  have he1_zero : B 1 ![0, 1] = 0 := by
    have hneg := hB (-1 : Circle) 1 ![0, 1]
    have hvec : Matrix.mulVec (Matrix.diagonal ![-1, (1 : ℂ)]) ![(0 : ℂ), 1] = ![(0 : ℂ), 1] :=
      funext fun i ↦ by
        fin_cases i
        · simp [Matrix.mulVec_diagonal]
        · simp [Matrix.mulVec_diagonal]
    simp only [besselFunctionalUnitaryCharRep_apply, besselFunctionalUnitaryStdRep_apply,
      coe_diagBesselUnitaryEmbed, zpow_neg_one, inv_neg, inv_one, Circle.coe_neg, Circle.coe_one,
      mul_one, map_neg, LinearMap.neg_apply, MonoidHom.one_apply, Units.val_one, one_mul] at hneg
    rw [hvec] at hneg
    linear_combination -hneg / 2
  refine LinearMap.ext fun z ↦ LinearMap.ext fun w ↦ ?_
  calc
    B z w = B (z • 1) (w 0 • ![1, 0] + w 1 • ![0, 1]) := by
      congr 1
      · simp
      · exact funext fun i ↦ by
          fin_cases i
          · simp
          · simp
    _ = z * (w 0 * B 1 ![1, 0] + w 1 * B 1 ![0, 1]) := by
      rw [map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
    _ = (B 1 ![1, 0] • besselFunctionalUnitaryProj) z w := by
      rw [he1_zero, LinearMap.smul_apply, LinearMap.smul_apply, besselFunctionalUnitaryProj_apply,
        smul_eq_mul]
      ring

theorem exists_scalar_eq_tensor_unitary_bessel
    {B : (ℂ ⊗[ℂ] ℂ) →ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ}
    (hB : IsBesselBilinearForm (diagBesselUnitaryEmbed.prodMap diagBesselUnitaryEmbed)
      (Representation.tprod ((besselFunctionalUnitaryCharRep (-1)).comp (MonoidHom.fst _ _))
        ((besselFunctionalUnitaryCharRep (-1)).comp (MonoidHom.snd _ _)))
      (Representation.tprod (besselFunctionalUnitaryStdRep.comp (MonoidHom.fst _ _))
        (besselFunctionalUnitaryStdRep.comp (MonoidHom.snd _ _)))
      (((1 : Circle →* ℂˣ).comp (MonoidHom.fst Circle Circle)) *
        ((1 : Circle →* ℂˣ).comp (MonoidHom.snd Circle Circle))) B) :
    B = B ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (![1, 0] ⊗ₜ[ℂ] ![1, 0]) •
      besselFunctionalTensorForm besselFunctionalUnitaryProj besselFunctionalUnitaryProj := by
  have hRank : ∀ L : ℂ →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
      IsBesselBilinearForm diagBesselUnitaryEmbed (besselFunctionalUnitaryCharRep (-1))
        besselFunctionalUnitaryStdRep 1 L → ∃ c : ℂ, L = c • besselFunctionalUnitaryProj :=
    fun L hL ↦ ⟨L 1 ![1, 0], exists_scalar_eq_besselFunctionalUnitaryProj hL⟩
  exact eq_eval_smul_of_rankOne_besselHom hRank hRank (by simp) (by simp) hB

/-- Concrete tensor-product ground witness for `GlobalBessel.IsBesselBilinearForm`. -/
theorem isBesselBilinearForm_tensor_unitaryProj :
    IsBesselBilinearForm (diagBesselUnitaryEmbed.prodMap diagBesselUnitaryEmbed)
      (Representation.tprod ((besselFunctionalUnitaryCharRep (-1)).comp (MonoidHom.fst _ _))
        ((besselFunctionalUnitaryCharRep (-1)).comp (MonoidHom.snd _ _)))
      (Representation.tprod (besselFunctionalUnitaryStdRep.comp (MonoidHom.fst _ _))
        (besselFunctionalUnitaryStdRep.comp (MonoidHom.snd _ _)))
      (((1 : Circle →* ℂˣ).comp (MonoidHom.fst Circle Circle)) *
        ((1 : Circle →* ℂˣ).comp (MonoidHom.snd Circle Circle)))
      (besselFunctionalTensorForm besselFunctionalUnitaryProj besselFunctionalUnitaryProj) :=
  isBesselBilinearForm_besselFunctionalTensorForm
    isBesselBilinearForm_besselFunctionalUnitaryProj
    isBesselBilinearForm_besselFunctionalUnitaryProj

/-- Concrete reductive `U(1) ↪ U(2)` ground witness for `GlobalBessel.IsBesselFunctional`. -/
theorem isBesselFunctional_besselFunctionalUnitaryProj :
    IsBesselFunctional diagBesselUnitaryEmbed (1 : Unit →* Matrix.unitaryGroup (Fin 2) ℂ)
      (besselFunctionalUnitaryCharRep (-1)) besselFunctionalUnitaryStdRep
      (1 : Unit →* ℂˣ) 1 besselFunctionalUnitaryProj :=
  isBesselFunctional_of_trivial_unipotent isBesselBilinearForm_besselFunctionalUnitaryProj

theorem besselBilinearSubmodule_unitary_det_eq_bot :
    Nontrivial ℂ ∧ Nontrivial (Fin 2 → ℂ) ∧
      besselBilinearSubmodule diagBesselUnitaryEmbed (besselFunctionalUnitaryCharRep 0)
        besselFunctionalUnitaryDetRep 1 = ⊥ := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine besselBilinearSubmodule_eq_bot_of_centralChar_ne
    ⟨-1, Subgroup.mem_center_iff.mpr fun u ↦ mul_comm u (-1)⟩ (ω₁ := 1) (ω₂ := -1)
    (fun v₁ ↦ by simp [besselFunctionalUnitaryCharRep_apply]) (fun v₂ ↦ ?_) (by norm_num)
  have hdet : (diagBesselUnitaryEmbed (-1) : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
    simp [coe_diagBesselUnitaryEmbed, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [besselFunctionalUnitaryDetRep_apply, hdet]
end UnitaryWitness

/-! ### 5. Non-Abelian Mirabolic Semidirect Witness and Non-Invariant Character Sharpness -/

section MirabolicWitness
/-- Left multiplication action of `GL₂(R)` on `Multiplicative (Fin 2 → R)`. -/
def besselSubgroupMirabolicAction (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* MulAut (Multiplicative (Fin 2 → R)) where
  toFun g := AddEquiv.toMultiplicative
    { toFun := Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) R)
      invFun := Matrix.mulVec ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R)
      left_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec]
      map_add' := fun v w ↦ Matrix.mulVec_add _ v w }
  map_one' := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective
    (by simp [Matrix.mulVec_mulVec])

@[simp] theorem toAdd_besselSubgroupMirabolicAction_apply {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (v : Multiplicative (Fin 2 → R)) :
    (besselSubgroupMirabolicAction R g v).toAdd =
      Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) R) v.toAdd := rfl

/-- Mirabolic character-stabilizer subgroup `{g ∈ GL₂(R) : g 1 0 = 0 ∧ g 1 1 = 1}`. -/
def besselSubgroupMirabolicStab (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 1 = 1}
  one_mem' := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ :=
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hg₁.1, hg₁.2, hg₂.1],
     by simp [Matrix.mul_apply, Fin.sum_univ_two, hg₁.1, hg₁.2, hg₂.2]⟩
  inv_mem' {g} hg := by
    have hmul : (g : Matrix (Fin 2) (Fin 2) R) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 :=
      Units.mul_inv g
    have h10 := congr_fun (congr_fun hmul 1) 0
    have h11 := congr_fun (congr_fun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, zero_mul, one_mul, zero_add,
      Matrix.one_apply, Fin.isValue, one_ne_zero, ↓reduceIte] at h10 h11
    exact ⟨h10, h11⟩

/-- Induced action of `besselSubgroupMirabolicStab R` on `Multiplicative (Fin 2 → R)`. -/
def besselSubgroupMirabolicPhi (R : Type*) [CommRing R] :
    besselSubgroupMirabolicStab R →* MulAut (Multiplicative (Fin 2 → R)) :=
  (besselSubgroupMirabolicAction R).comp (besselSubgroupMirabolicStab R).subtype

private lemma toAdd_besselSubgroupMirabolicPhi_apply {R : Type*} [CommRing R]
    (h : besselSubgroupMirabolicStab R) (v : Multiplicative (Fin 2 → R)) :
    (besselSubgroupMirabolicPhi R h v).toAdd =
      Matrix.mulVec (h.1 : Matrix (Fin 2) (Fin 2) R) v.toAdd := rfl

/-- Upper-right `(2 + 1)` unipotent block embedding into `GL(Fin 2 ⊕ Unit, R)`. -/
def besselSubgroupMirabolicUnipHom (R : Type*) [CommRing R] :
    Multiplicative (Fin 2 → R) →* Matrix.GeneralLinearGroup (Fin 2 ⊕ Unit) R where
  toFun v :=
    { val := Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) ↦ v.toAdd i) 0 1
      inv := Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) ↦ -v.toAdd i) 0 1
      val_inv := by
        rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
        congr 1
        · simp
        · ext i
          simp
        · simp
        · simp
      inv_val := by
        rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
        congr 1
        · simp
        · ext i
          simp
        · simp
        · simp }
  map_one' := Units.ext (by
    dsimp only [Units.val_one]
    rw [← Matrix.fromBlocks_one]
    congr 1)
  map_mul' v w := Units.ext (by
    dsimp only [Units.val_mul]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i
      simp [add_comm]
    · simp
    · simp)

private lemma val_besselSubgroupMirabolicUnipHom (R : Type*) [CommRing R]
    (v : Multiplicative (Fin 2 → R)) :
    (besselSubgroupMirabolicUnipHom R v).val =
      Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) ↦ v.toAdd i) 0 1 := rfl

/-- Block-diagonal `(2 + 1)` Levi embedding into `GL(Fin 2 ⊕ Unit, R)`. -/
def besselSubgroupMirabolicLeviHom (R : Type*) [CommRing R] :
    besselSubgroupMirabolicStab R →* Matrix.GeneralLinearGroup (Fin 2 ⊕ Unit) R where
  toFun h :=
    { val := Matrix.fromBlocks (h.1 : Matrix (Fin 2) (Fin 2) R) 0 0 1
      inv := Matrix.fromBlocks ((h.1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 0 1
      val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
  map_one' := Units.ext (by simp [Matrix.fromBlocks_one])
  map_mul' _ _ := Units.ext (by simp [Matrix.fromBlocks_multiply])

private lemma val_besselSubgroupMirabolicLeviHom (R : Type*) [CommRing R]
    (h : besselSubgroupMirabolicStab R) :
    (besselSubgroupMirabolicLeviHom R h).val =
      Matrix.fromBlocks (h.1 : Matrix (Fin 2) (Fin 2) R) 0 0 1 := rfl

private lemma inv_val_besselSubgroupMirabolicLeviHom (R : Type*) [CommRing R]
    (h : besselSubgroupMirabolicStab R) :
    ((besselSubgroupMirabolicLeviHom R h)⁻¹).val =
      Matrix.fromBlocks ((h.1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 0 1 := rfl

theorem besselSubgroupMirabolic_conj (R : Type*) [CommRing R]
    (h : besselSubgroupMirabolicStab R) (v : Multiplicative (Fin 2 → R)) :
    besselSubgroupMirabolicUnipHom R (besselSubgroupMirabolicPhi R h v) =
      besselSubgroupMirabolicLeviHom R h * besselSubgroupMirabolicUnipHom R v *
        (besselSubgroupMirabolicLeviHom R h)⁻¹ := by
  apply Units.ext
  simp only [Units.val_mul, val_besselSubgroupMirabolicUnipHom, val_besselSubgroupMirabolicLeviHom,
    inv_val_besselSubgroupMirabolicLeviHom, toAdd_besselSubgroupMirabolicPhi_apply,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_one, Units.mul_inv, Matrix.fromBlocks_inj, true_and, and_true]
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem besselSubgroupMirabolicUnipHom_injective (R : Type*) [CommRing R] :
    Function.Injective (besselSubgroupMirabolicUnipHom R) := fun _ _ heq ↦ by
  have hblk := congrArg (Matrix.toBlocks₁₂ ∘ Units.val) heq
  simp only [Function.comp_apply, val_besselSubgroupMirabolicUnipHom,
    Matrix.toBlocks_fromBlocks₁₂] at hblk
  exact Multiplicative.toAdd.injective (funext fun i ↦ congr_fun (congr_fun hblk i) ())

theorem besselSubgroupMirabolicLeviHom_injective (R : Type*) [CommRing R] :
    Function.Injective (besselSubgroupMirabolicLeviHom R) := fun _ _ heq ↦ by
  have hblk := congrArg (Matrix.toBlocks₁₁ ∘ Units.val) heq
  simp only [Function.comp_apply, val_besselSubgroupMirabolicLeviHom,
    Matrix.toBlocks_fromBlocks₁₁] at hblk
  exact Subtype.ext (Units.ext hblk)

theorem besselSubgroupMirabolic_range_inf_eq_bot (R : Type*) [CommRing R] :
    (besselSubgroupMirabolicUnipHom R).range ⊓ (besselSubgroupMirabolicLeviHom R).range = ⊥ := by
  rw [eq_bot_iff]
  rintro g hx
  rw [Subgroup.mem_inf] at hx
  rcases hx with ⟨⟨v, rfl⟩, ⟨_, hh⟩⟩
  have hblk := congrArg (Matrix.toBlocks₁₂ ∘ Units.val) hh
  simp only [Function.comp_apply, val_besselSubgroupMirabolicLeviHom,
    val_besselSubgroupMirabolicUnipHom, Matrix.toBlocks_fromBlocks₁₂] at hblk
  have hv : v = 1 := Multiplicative.toAdd.injective
    (funext fun i ↦ (congr_fun (congr_fun hblk i) ()).symm)
  rw [hv, map_one]
  exact Subgroup.one_mem ⊥

theorem besselSubgroupMirabolic_semidirect_injective (R : Type*) [CommRing R] :
    Function.Injective (semidirectBesselHom (besselSubgroupMirabolicLeviHom R)
      (besselSubgroupMirabolicPhi R) (besselSubgroupMirabolicUnipHom R)
      (besselSubgroupMirabolic_conj R)) :=
  semidirectBesselHom_injective (besselSubgroupMirabolicUnipHom_injective R)

theorem besselSubgroupMirabolic_ambient_injective (R : Type*) [CommRing R] :
    Function.Injective (besselSubgroupAmbientHom (besselSubgroupMirabolicLeviHom R)
      (besselSubgroupMirabolicPhi R) (besselSubgroupMirabolicUnipHom R)
      (besselSubgroupMirabolic_conj R)) :=
  besselSubgroupAmbientHom_injective (besselSubgroupMirabolicUnipHom_injective R)
    (besselSubgroupMirabolicLeviHom_injective R) (besselSubgroupMirabolic_range_inf_eq_bot R)

private def mirabolicShear (R : Type*) [CommRing R] (b : R) : besselSubgroupMirabolicStab R :=
  ⟨{ val := 1 + Matrix.single 0 1 b
     inv := 1 + Matrix.single 0 1 (-b)
     val_inv := by
       rw [mul_add, mul_one, add_mul, one_mul,
         Matrix.single_mul_single_of_ne b 0 1 0 (by decide) (-b), add_zero, add_assoc,
         ← Matrix.single_add]
       simp
     inv_val := by
       rw [mul_add, mul_one, add_mul, one_mul,
         Matrix.single_mul_single_of_ne (-b) 0 1 0 (by decide) b, add_zero, add_assoc,
         ← Matrix.single_add]
       simp },
   ⟨by simp [Matrix.single], by simp [Matrix.single]⟩⟩

private lemma coe_mirabolicShear (R : Type*) [CommRing R] (b : R) :
    ((mirabolicShear R b : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      1 + Matrix.single 0 1 b := rfl

theorem besselSubgroupMirabolic_noncomm :
    ∃ x y : Multiplicative (Fin 2 → ℝ) ⋊[besselSubgroupMirabolicPhi ℝ]
      besselSubgroupMirabolicStab ℝ, x * y ≠ y * x := by
  refine ⟨SemidirectProduct.inr (mirabolicShear ℝ 1),
    SemidirectProduct.inl (Multiplicative.ofAdd ![0, 1]), fun hcomm ↦ ?_⟩
  have hleft := congrArg SemidirectProduct.left hcomm
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one, mul_one] at hleft
  have h0 := congr_fun (congrArg Multiplicative.toAdd hleft) 0
  simp [toAdd_besselSubgroupMirabolicPhi_apply, coe_mirabolicShear, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.single] at h0

/-- Non-trivial `H_ℝ`-invariant generic character `v ↦ Circle.exp (v 1)`. -/
noncomputable def besselCharMirabolicInvariant : Multiplicative (Fin 2 → ℝ) →* Circle where
  toFun v := Circle.exp (v.toAdd 1)
  map_one' := by simp
  map_mul' _ _ := by simp [Circle.exp_add]

private lemma besselCharMirabolicInvariant_apply (v : Multiplicative (Fin 2 → ℝ)) :
    besselCharMirabolicInvariant v = Circle.exp (v.toAdd 1) := rfl

theorem besselCharMirabolicInvariant_ne_one : besselCharMirabolicInvariant ≠ 1 :=
  fun hone ↦ Circle.exp_pi_ne_one (DFunLike.congr_fun hone (Multiplicative.ofAdd ![0, Real.pi]))

theorem isActionInvariantChar_besselCharMirabolicInvariant :
    IsActionInvariantChar (besselSubgroupMirabolicPhi ℝ) besselCharMirabolicInvariant := by
  rintro ⟨g, hg0, hg1⟩ v
  simp [besselCharMirabolicInvariant_apply, toAdd_besselSubgroupMirabolicPhi_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, hg0, hg1]

/-- Integral mirabolic second-coordinate character `v ↦ ofAdd (v 1)` on `Fin 2 → ℤ`. -/
def besselCharMirabolicIntInvariant : Multiplicative (Fin 2 → ℤ) →* Multiplicative ℤ where
  toFun v := Multiplicative.ofAdd (v.toAdd 1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Second concrete ground witness for `GlobalBessel.IsActionInvariantChar` over `ℤ`. -/
theorem isActionInvariantChar_besselCharMirabolicIntInvariant :
    IsActionInvariantChar (besselSubgroupMirabolicPhi ℤ) besselCharMirabolicIntInvariant := by
  rintro ⟨g, hg0, hg1⟩ v
  apply Multiplicative.toAdd.injective
  simp [besselCharMirabolicIntInvariant, toAdd_besselSubgroupMirabolicPhi_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, hg0, hg1]

/-- First-coordinate character `v ↦ Circle.exp (v 0)`, failing `H_ℝ`-invariance under shears. -/
noncomputable def besselCharMirabolicNonInvariant : Multiplicative (Fin 2 → ℝ) →* Circle where
  toFun v := Circle.exp (v.toAdd 0)
  map_one' := by simp
  map_mul' _ _ := by simp [Circle.exp_add]

private lemma besselCharMirabolicNonInvariant_apply (v : Multiplicative (Fin 2 → ℝ)) :
    besselCharMirabolicNonInvariant v = Circle.exp (v.toAdd 0) := rfl

theorem not_isActionInvariantChar_besselCharMirabolicNonInvariant :
    ¬ IsActionInvariantChar (besselSubgroupMirabolicPhi ℝ) besselCharMirabolicNonInvariant := by
  intro hinv
  have hpi := hinv (mirabolicShear ℝ Real.pi) (Multiplicative.ofAdd ![0, 1])
  apply Circle.exp_pi_ne_one
  simpa [besselCharMirabolicNonInvariant_apply, toAdd_besselSubgroupMirabolicPhi_apply,
    coe_mirabolicShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single] using hpi

theorem not_mul_besselCharRaw_counterexample (χ : besselSubgroupMirabolicStab ℝ →* Circle) :
    ∃ x y : Multiplicative (Fin 2 → ℝ) ⋊[besselSubgroupMirabolicPhi ℝ]
      besselSubgroupMirabolicStab ℝ,
      besselCharRaw (besselSubgroupMirabolicPhi ℝ) besselCharMirabolicNonInvariant χ (x * y) ≠
        besselCharRaw (besselSubgroupMirabolicPhi ℝ) besselCharMirabolicNonInvariant χ x *
          besselCharRaw (besselSubgroupMirabolicPhi ℝ) besselCharMirabolicNonInvariant χ y := by
  by_contra hall
  push Not at hall
  exact not_isActionInvariantChar_besselCharMirabolicNonInvariant
    ((isMul_besselCharRaw_iff_isActionInvariantChar (besselSubgroupMirabolicPhi ℝ)
      besselCharMirabolicNonInvariant χ).mp hall)

/-- Representation of `Multiplicative (Fin 2 → ℝ) ⋊ H_ℝ` on `ℂ` via `besselSemidirectChar`. -/
noncomputable def besselFunctionalMirabolicRep :
    Representation ℂ
      (Multiplicative (Fin 2 → ℝ) ⋊[besselSubgroupMirabolicPhi ℝ] besselSubgroupMirabolicStab ℝ)
      ℂ where
  toFun r :=
    ((besselSemidirectChar (isActionInvariantChar_besselCharMirabolicInvariant.comp Circle.toUnits)
      1 r : ℂˣ) : ℂ) • LinearMap.id
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' r₁ r₂ := LinearMap.ext fun _ ↦ by
    rw [map_mul (besselSemidirectChar _ 1) r₁ r₂]
    simp only [Units.val_mul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      mul_apply_eq_comp]
    ring

private lemma besselFunctionalMirabolicRep_apply
    (r : Multiplicative (Fin 2 → ℝ) ⋊[besselSubgroupMirabolicPhi ℝ] besselSubgroupMirabolicStab ℝ)
    (z : ℂ) :
    besselFunctionalMirabolicRep r z =
      ((besselSemidirectChar
        (isActionInvariantChar_besselCharMirabolicInvariant.comp Circle.toUnits) 1 r : ℂˣ) : ℂ) *
        z := rfl

theorem isBesselFunctional_mirabolic_mul :
    IsBesselFunctional SemidirectProduct.inr SemidirectProduct.inl
      (Representation.trivial ℂ (besselSubgroupMirabolicStab ℝ) ℂ) besselFunctionalMirabolicRep
      (Circle.toUnits.comp besselCharMirabolicInvariant) 1 (LinearMap.mul ℂ ℂ) := by
  refine ⟨fun h z₁ z₂ ↦ ?_, fun n z₁ z₂ ↦ ?_⟩
  · simp [besselFunctionalMirabolicRep_apply]
  · simp only [besselFunctionalMirabolicRep_apply, besselSemidirectChar_inl, LinearMap.mul_apply',
      MonoidHom.comp_apply]
    ring

theorem besselFunctionalSubmodule_mirabolic_ne_bot :
    besselFunctionalSubmodule SemidirectProduct.inr SemidirectProduct.inl
      (Representation.trivial ℂ (besselSubgroupMirabolicStab ℝ) ℂ) besselFunctionalMirabolicRep
      (Circle.toUnits.comp besselCharMirabolicInvariant) 1 ≠ ⊥ := by
  intro hbot
  have hmem : LinearMap.mul ℂ ℂ ∈
      besselFunctionalSubmodule SemidirectProduct.inr SemidirectProduct.inl
        (Representation.trivial ℂ (besselSubgroupMirabolicStab ℝ) ℂ) besselFunctionalMirabolicRep
        (Circle.toUnits.comp besselCharMirabolicInvariant) 1 := isBesselFunctional_mirabolic_mul
  rw [hbot, Submodule.mem_bot] at hmem
  have heval := LinearMap.congr_fun (LinearMap.congr_fun hmem 1) 1
  norm_num at heval
end MirabolicWitness

end GlobalBessel
