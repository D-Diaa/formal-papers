module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Linear Dirac Subspaces, Symplectic Leaves, Steinberg Slices, and Quasi-Poisson Two-Forms

Over a field `𝕜`, the generalized linear tangent space `V × Module.Dual 𝕜 V` of a vector
space `V` carries the canonical neutral symmetric `𝕜`-bilinear pairing
`((v, α), (w, β)) ↦ α w + β v`. A subspace `L ≤ V × Module.Dual 𝕜 V` is *isotropic* if
`L ≤ neutralOrthogonal L` and *linear Dirac* (Lagrangian) if `neutralOrthogonal L = L`.

This module develops linear Dirac geometry, forward/backward Dirac morphisms, linear Steinberg
slice reduction, and the fiberwise quasi-Poisson two-form criterion across seven sections:
neutral pairings, linear Dirac subspaces, two-form and bivector graphs, characteristic leaf
presymplectic/symplectic forms, forward/backward Dirac maps and Steinberg slices, the fiberwise
quasi-Poisson two-form criterion, and positive/negative separation witnesses.

## Main declarations

- `QuasiPoisson.LinearDirac.neutralPairing`,
  `QuasiPoisson.LinearDirac.neutralPairing_nondegenerate`,
  `QuasiPoisson.LinearDirac.neutralOrthogonal`,
  `QuasiPoisson.LinearDirac.finrank_add_finrank_neutralOrthogonal`.
- `QuasiPoisson.LinearDirac.IsIsotropic`, `QuasiPoisson.LinearDirac.IsCoisotropic`,
  `QuasiPoisson.LinearDirac.IsLinearDirac`,
  `QuasiPoisson.LinearDirac.isLinearDirac_iff_isIsotropic_and_finrank_eq`,
  `QuasiPoisson.LinearDirac.isLinearDirac_iff_isCoisotropic_and_finrank_eq`,
  `QuasiPoisson.LinearDirac.isLinearDirac_iff_maximal_isIsotropic`,
  `QuasiPoisson.LinearDirac.isLinearDirac_tfae`.
- `QuasiPoisson.LinearDirac.anchorSubspace`, `QuasiPoisson.LinearDirac.IsSkewTwoForm`,
  `QuasiPoisson.LinearDirac.IsSkewBivector`, `QuasiPoisson.LinearDirac.twoFormGraph`,
  `QuasiPoisson.LinearDirac.bivectorGraph`,
  `QuasiPoisson.LinearDirac.existsUnique_bivectorGraph_of_isLinearDirac`,
  `QuasiPoisson.LinearDirac.existsUnique_twoFormGraph_of_isLinearDirac`.
- `QuasiPoisson.LinearDirac.IsLinearDirac.zero_fst_mem_iff`,
  `QuasiPoisson.LinearDirac.IsLinearDirac.snd_zero_mem_iff`,
  `QuasiPoisson.LinearDirac.inducedPresymplecticForm`,
  `QuasiPoisson.LinearDirac.IsLinearDirac.mem_ker_inducedPresymplecticForm_iff`,
  `QuasiPoisson.LinearDirac.nondegenerate_inducedPresymplecticForm_bivectorGraph`,
  `QuasiPoisson.LinearDirac.bivectorSymplecticForm`.
- `QuasiPoisson.LinearDirac.forwardDirac`, `QuasiPoisson.LinearDirac.backwardDirac`,
  `QuasiPoisson.LinearDirac.forwardDirac_id`, `QuasiPoisson.LinearDirac.forwardDirac_comp`,
  `QuasiPoisson.LinearDirac.backwardDirac_id`, `QuasiPoisson.LinearDirac.backwardDirac_comp`,
  `QuasiPoisson.LinearDirac.isLinearDirac_forwardDirac`,
  `QuasiPoisson.LinearDirac.isLinearDirac_backwardDirac`,
  `QuasiPoisson.LinearDirac.IsForwardDirac`, `QuasiPoisson.LinearDirac.IsStrongForwardDirac`,
  `QuasiPoisson.LinearDirac.range_sup_eq_top_of_isForwardDirac`,
  `QuasiPoisson.LinearDirac.comap_sup_anchorSubspace_eq_top_of_isForwardDirac`,
  `QuasiPoisson.LinearDirac.existsUnique_sliceBivector_of_strongForwardDirac`.
- `QuasiPoisson.LinearDirac.anchorSubspace_quasiPoisson`,
  `QuasiPoisson.LinearDirac.isLinearDirac_quasiPoisson_twoForm_iff`.
- `QuasiPoisson.LinearDirac.stdSymplecticForm`, `QuasiPoisson.LinearDirac.stdPoissonBivector`,
  `QuasiPoisson.LinearDirac.isLinearDirac_twoFormGraph_std`,
  `QuasiPoisson.LinearDirac.isLinearDirac_bivectorGraph_std`,
  `QuasiPoisson.LinearDirac.not_isIsotropic_top`,
  `QuasiPoisson.LinearDirac.isIsotropic_bot_and_not_isLinearDirac_bot`,
  `QuasiPoisson.LinearDirac.isForwardDirac_and_not_isStrongForwardDirac_zero`,
  `QuasiPoisson.LinearDirac.not_bivectorGraph_slice_without_transversality`.
-/

public section

namespace QuasiPoisson.LinearDirac

/-! ### 1. Neutral pairing and neutral orthogonal complement -/

section NeutralPairing
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Canonical neutral symmetric `𝕜`-bilinear pairing `((v, α), (w, β)) ↦ α w + β v` on
`V × Module.Dual 𝕜 V`. -/
def neutralPairing :
    (V × Module.Dual 𝕜 V) →ₗ[𝕜] (V × Module.Dual 𝕜 V) →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜 (fun x y ↦ x.2 y.1 + y.2 x.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])

/-- Definitional characterization of `neutralPairing` via `LinearMap.mk₂`. -/
theorem neutralPairing_def :
    neutralPairing (𝕜 := 𝕜) (V := V) =
      LinearMap.mk₂ 𝕜 (fun x y ↦ x.2 y.1 + y.2 x.1)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add])
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [mul_add]) := by rfl

/-- Evaluation formula `neutralPairing x y = x.2 y.1 + y.2 x.1`. -/
@[simp, grind =] theorem neutralPairing_apply (x y : V × Module.Dual 𝕜 V) :
    neutralPairing x y = x.2 y.1 + y.2 x.1 := by rfl

/-- Symmetry `neutralPairing x y = neutralPairing y x` of the neutral pairing. -/
theorem neutralPairing_symm (x y : V × Module.Dual 𝕜 V) :
    neutralPairing x y = neutralPairing y x := by
  rw [neutralPairing_apply, neutralPairing_apply, add_comm]

/-- `neutralPairing` is a symmetric bilinear form. -/
theorem neutralPairing_isSymm :
    (neutralPairing (𝕜 := 𝕜) (V := V)).IsSymm := ⟨neutralPairing_symm⟩

/-- `neutralPairing` is a reflexive bilinear form. -/
theorem neutralPairing_isRefl : (neutralPairing (𝕜 := 𝕜) (V := V)).IsRefl :=
  neutralPairing_isSymm.isRefl

/-- Diagonal evaluation `neutralPairing x x = 2 * x.2 x.1`. -/
theorem neutralPairing_self (x : V × Module.Dual 𝕜 V) :
    neutralPairing x x = 2 * x.2 x.1 := by rw [neutralPairing_apply, two_mul]

/-- The neutral pairing on `V × Module.Dual 𝕜 V` is nondegenerate over any field `𝕜`. -/
theorem neutralPairing_nondegenerate : (neutralPairing (𝕜 := 𝕜) (V := V)).Nondegenerate := by
  rw [neutralPairing_isRefl.nondegenerate_iff_separatingLeft]
  rintro ⟨v, α⟩ hx
  exact Prod.ext
    ((Module.forall_dual_apply_eq_zero_iff 𝕜 v).mp fun β ↦ by simpa using hx (0, β))
    (LinearMap.ext fun w ↦ by simpa using hx (w, 0))

/-- Neutral orthogonal complement `{x | ∀ y ∈ L, neutralPairing x y = 0}` of a submodule `L`. -/
def neutralOrthogonal (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    Submodule 𝕜 (V × Module.Dual 𝕜 V) :=
  LinearMap.BilinForm.orthogonal neutralPairing L

/-- Definitional identification of `neutralOrthogonal` with `LinearMap.BilinForm.orthogonal`. -/
theorem neutralOrthogonal_def (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    neutralOrthogonal L = LinearMap.BilinForm.orthogonal neutralPairing L := by rfl

/-- Membership `x ∈ neutralOrthogonal L ↔ ∀ y ∈ L, neutralPairing x y = 0`. -/
@[simp, grind =] theorem mem_neutralOrthogonal_iff
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} {x : V × Module.Dual 𝕜 V} :
    x ∈ neutralOrthogonal L ↔ ∀ y ∈ L, neutralPairing x y = 0 := by
  rw [neutralOrthogonal_def, LinearMap.BilinForm.mem_orthogonal_iff]
  exact forall₂_congr fun y _ ↦ by rw [neutralPairing_symm]

/-- The neutral orthogonal complement of `⊥` is `⊤`. -/
@[simp, grind =] theorem neutralOrthogonal_bot :
    neutralOrthogonal (⊥ : Submodule 𝕜 (V × Module.Dual 𝕜 V)) = ⊤ := by
  rw [neutralOrthogonal_def, LinearMap.BilinForm.orthogonal_bot]

/-- The neutral orthogonal complement of `⊤` is `⊥`. -/
@[simp, grind =] theorem neutralOrthogonal_top :
    neutralOrthogonal (⊤ : Submodule 𝕜 (V × Module.Dual 𝕜 V)) = ⊥ :=
  LinearMap.BilinForm.orthogonal_top_eq_bot neutralPairing_nondegenerate

/-- Order-reversing monotonicity of `neutralOrthogonal`. -/
theorem neutralOrthogonal_anti
    {L₁ L₂ : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (h : L₁ ≤ L₂) :
    neutralOrthogonal L₂ ≤ neutralOrthogonal L₁ := LinearMap.BilinForm.orthogonal_le h

section FiniteDimensional
variable [FiniteDimensional 𝕜 V]

/-- Complementary dimension formula
`finrank 𝕜 L + finrank 𝕜 (neutralOrthogonal L) = 2 * finrank 𝕜 V`. -/
theorem finrank_add_finrank_neutralOrthogonal (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    Module.finrank 𝕜 L + Module.finrank 𝕜 (neutralOrthogonal L) =
      2 * Module.finrank 𝕜 V := by
  rw [neutralOrthogonal_def]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := neutralPairing) L
  have hker : LinearMap.ker (neutralPairing (𝕜 := 𝕜) (V := V)) = ⊥ :=
    LinearMap.separatingLeft_iff_ker_eq_bot.mp neutralPairing_nondegenerate.1
  rwa [hker, inf_bot_eq, finrank_bot, add_zero, Module.finrank_prod, Subspace.dual_finrank_eq,
    ← two_mul] at h

/-- Double neutral orthogonal involution `neutralOrthogonal (neutralOrthogonal L) = L`. -/
@[simp, grind =] theorem neutralOrthogonal_neutralOrthogonal
    (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    neutralOrthogonal (neutralOrthogonal L) = L := by
  rw [neutralOrthogonal_def, neutralOrthogonal_def]
  exact LinearMap.BilinForm.orthogonal_orthogonal (B := neutralPairing)
    neutralPairing_nondegenerate (fun x y ↦ neutralPairing_isRefl x y) L

end FiniteDimensional

/-! ### 2. Isotropic and linear Dirac subspaces -/

/-- A subspace `L ≤ V × Module.Dual 𝕜 V` is isotropic if `L ≤ neutralOrthogonal L`. -/
def IsIsotropic (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) : Prop := L ≤ neutralOrthogonal L

/-- Definitional characterization `IsIsotropic L ↔ L ≤ neutralOrthogonal L`. -/
theorem isIsotropic_def (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsIsotropic L ↔ L ≤ neutralOrthogonal L := by rfl

/-- Elementwise `IsIsotropic L ↔ ∀ x ∈ L, ∀ y ∈ L, neutralPairing x y = 0`. -/
@[simp, grind =] theorem isIsotropic_iff (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsIsotropic L ↔ ∀ x ∈ L, ∀ y ∈ L, neutralPairing x y = 0 :=
  ⟨fun h _ hx _ hy ↦ mem_neutralOrthogonal_iff.mp (isIsotropic_def L |>.mp h hx) _ hy,
    fun h ↦ isIsotropic_def L |>.mpr fun _ hx ↦ mem_neutralOrthogonal_iff.mpr (h _ hx)⟩

/-- Any subspace of an isotropic subspace is isotropic. -/
theorem IsIsotropic.mono {L₁ L₂ : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    (h₂ : IsIsotropic L₂) (h : L₁ ≤ L₂) : IsIsotropic L₁ :=
  isIsotropic_def _ |>.mpr <|
    h.trans ((isIsotropic_def _ |>.mp h₂).trans (neutralOrthogonal_anti h))

/-- A subspace `L ≤ V × Module.Dual 𝕜 V` is coisotropic if `neutralOrthogonal L ≤ L`. -/
def IsCoisotropic (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) : Prop := neutralOrthogonal L ≤ L

/-- Definitional characterization `IsCoisotropic L ↔ neutralOrthogonal L ≤ L`. -/
theorem isCoisotropic_def (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsCoisotropic L ↔ neutralOrthogonal L ≤ L := by rfl

/-- Unfolding characterization `IsCoisotropic L ↔ neutralOrthogonal L ≤ L`. -/
@[simp, grind =] theorem isCoisotropic_iff (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsCoisotropic L ↔ neutralOrthogonal L ≤ L := by rfl

/-- A subspace `L ≤ V × Module.Dual 𝕜 V` is linear Dirac if `neutralOrthogonal L = L`. -/
def IsLinearDirac (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) : Prop := neutralOrthogonal L = L

/-- Definitional characterization `IsLinearDirac L ↔ neutralOrthogonal L = L`. -/
theorem isLinearDirac_def (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsLinearDirac L ↔ neutralOrthogonal L = L := by rfl

/-- Unfolding characterization `IsLinearDirac L ↔ neutralOrthogonal L = L`. -/
@[simp, grind =] theorem isLinearDirac_iff (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsLinearDirac L ↔ neutralOrthogonal L = L := by rfl

/-- Every linear Dirac subspace is isotropic. -/
theorem IsLinearDirac.isIsotropic {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    (hL : IsLinearDirac L) : IsIsotropic L :=
  isIsotropic_def L |>.mpr (isLinearDirac_def L |>.mp hL).symm.le

/-- Every linear Dirac subspace is coisotropic. -/
theorem IsLinearDirac.isCoisotropic {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    (hL : IsLinearDirac L) : IsCoisotropic L :=
  (isCoisotropic_def L).mpr ((isLinearDirac_def L).mp hL).le

/-- The purely cotangent subspace `⊥ × ⊤` (`{0} × V*`) is a linear Dirac subspace. -/
theorem isLinearDirac_prod_bot_top :
    IsLinearDirac ((⊥ : Submodule 𝕜 V).prod (⊤ : Submodule 𝕜 (Module.Dual 𝕜 V))) := by
  rw [isLinearDirac_iff]; ext ⟨v, α⟩
  simp only [mem_neutralOrthogonal_iff, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
    and_true, Prod.forall, neutralPairing_apply]
  exact ⟨fun h ↦ (Module.forall_dual_apply_eq_zero_iff 𝕜 v).mp
      fun β ↦ by simpa using h 0 β rfl,
    fun hv w β hw ↦ by subst hv; subst hw; simp⟩

/-- The purely tangent subspace `⊤ × ⊥` (`V × {0}`) is a linear Dirac subspace. -/
theorem isLinearDirac_prod_top_bot :
    IsLinearDirac ((⊤ : Submodule 𝕜 V).prod (⊥ : Submodule 𝕜 (Module.Dual 𝕜 V))) := by
  rw [isLinearDirac_iff]; ext ⟨v, α⟩
  simp only [mem_neutralOrthogonal_iff, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
    true_and, Prod.forall, neutralPairing_apply]
  exact ⟨fun h ↦ LinearMap.ext fun w ↦ by simpa using h w 0 rfl,
    fun hα w β hβ ↦ by subst hα; subst hβ; simp⟩

section FiniteDimensionalDirac
variable [FiniteDimensional 𝕜 V]

/-- Every isotropic subspace of `V × Module.Dual 𝕜 V` has dimension at most `finrank 𝕜 V`. -/
theorem IsIsotropic.finrank_le {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) :
    Module.finrank 𝕜 L ≤ Module.finrank 𝕜 V := by
  have hsum := finrank_add_finrank_neutralOrthogonal L
  have hle := Submodule.finrank_mono (isIsotropic_def L |>.mp hL)
  omega

/-- Every linear Dirac subspace of `V × Module.Dual 𝕜 V` has dimension `finrank 𝕜 V`. -/
theorem IsLinearDirac.finrank_eq {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    (hL : IsLinearDirac L) : Module.finrank 𝕜 L = Module.finrank 𝕜 V := by
  have hsum := finrank_add_finrank_neutralOrthogonal L
  rw [isLinearDirac_def L |>.mp hL] at hsum; omega

/-- In finite dimensions, `L` is linear Dirac iff isotropic of `finrank 𝕜 L = finrank 𝕜 V`. -/
theorem isLinearDirac_iff_isIsotropic_and_finrank_eq
    (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsLinearDirac L ↔ IsIsotropic L ∧ Module.finrank 𝕜 L = Module.finrank 𝕜 V := by
  refine ⟨fun hL ↦ ⟨hL.isIsotropic, hL.finrank_eq⟩, fun ⟨hiso, hdim⟩ ↦ ?_⟩
  have hsum := finrank_add_finrank_neutralOrthogonal L
  exact isLinearDirac_def L |>.mpr
    (Submodule.eq_of_le_of_finrank_le (isIsotropic_def L |>.mp hiso) (by omega)).symm

/-- In finite dimensions, `L` is linear Dirac iff coisotropic and
`finrank 𝕜 L = finrank 𝕜 V`. -/
theorem isLinearDirac_iff_isCoisotropic_and_finrank_eq
    (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsLinearDirac L ↔ IsCoisotropic L ∧ Module.finrank 𝕜 L = Module.finrank 𝕜 V := by
  refine ⟨fun hL ↦ ⟨hL.isCoisotropic, hL.finrank_eq⟩, fun ⟨hco, hdim⟩ ↦ ?_⟩
  have hsum := finrank_add_finrank_neutralOrthogonal L
  exact (isLinearDirac_def L).mpr
    (Submodule.eq_of_le_of_finrank_le ((isCoisotropic_def L).mp hco) (by omega))

/-- In finite dimensions, `L` is linear Dirac iff `L` is maximal isotropic. -/
theorem isLinearDirac_iff_maximal_isIsotropic (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    IsLinearDirac L ↔ IsIsotropic L ∧ ∀ M, IsIsotropic M → L ≤ M → M = L := by
  refine ⟨fun hL ↦ ⟨hL.isIsotropic, fun M hM hLM ↦ ?_⟩, fun ⟨hiso, hmax⟩ ↦ ?_⟩
  · have := hL.finrank_eq; have := hM.finrank_le
    exact (Submodule.eq_of_le_of_finrank_le hLM (by omega)).symm
  · rw [isLinearDirac_iff_isIsotropic_and_finrank_eq]
    refine ⟨hiso, le_antisymm hiso.finrank_le (not_lt.mp fun hlt ↦ ?_)⟩
    let W : Submodule 𝕜 (V × Module.Dual 𝕜 V) := (⊤ : Submodule 𝕜 V).prod ⊥
    have hW : IsLinearDirac W := isLinearDirac_prod_top_bot
    have hsum := finrank_add_finrank_neutralOrthogonal (L ⊔ W)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L W
    have hWdim := hW.finrank_eq
    have horth : neutralOrthogonal (L ⊔ W) = neutralOrthogonal L ⊓ W := by
      ext x; simp only [mem_neutralOrthogonal_iff, Submodule.mem_inf, Submodule.mem_sup]
      refine ⟨fun h ↦ ⟨fun y hy ↦ h y ⟨y, hy, 0, W.zero_mem, add_zero y⟩, ?_⟩, ?_⟩
      · rw [← (isLinearDirac_def W).mp hW, mem_neutralOrthogonal_iff]
        exact fun z hz ↦ h z ⟨0, L.zero_mem, z, hz, zero_add z⟩
      · rintro ⟨hxL, hxW⟩ z ⟨y, hy, w, hw, rfl⟩
        rw [map_add, hxL y hy,
          mem_neutralOrthogonal_iff.mp (((isLinearDirac_def W).mp hW).ge hxW) w hw, add_zero]
    rw [horth] at hsum
    have hdim_lt : Module.finrank 𝕜 ↥(L ⊓ W) <
        Module.finrank 𝕜 ↥(neutralOrthogonal L ⊓ W) := by omega
    have hnot_le : ¬ neutralOrthogonal L ⊓ W ≤ L ⊓ W :=
      fun hle ↦ (Submodule.finrank_mono hle).not_gt hdim_lt
    obtain ⟨w, hw_orth_W, hw_not_inf⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hw_not_L : w ∉ L := fun hL_mem ↦ hw_not_inf ⟨hL_mem, hw_orth_W.2⟩
    have hw_self : neutralPairing w w = 0 := by
      rw [neutralPairing_self, (Submodule.mem_bot _).mp (Submodule.mem_prod.mp hw_orth_W.2).2,
        LinearMap.zero_apply, mul_zero]
    have hM_iso : IsIsotropic (L ⊔ Submodule.span 𝕜 {w}) := by
      rw [isIsotropic_iff]; intro x hx y hy
      obtain ⟨l₁, hl₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨l₂, hl₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [(isIsotropic_iff L).mp hiso l₁ hl₁ l₂ hl₂,
        mem_neutralOrthogonal_iff.mp hw_orth_W.1 l₂ hl₂, neutralPairing_symm l₁ w,
        mem_neutralOrthogonal_iff.mp hw_orth_W.1 l₁ hl₁, hw_self]; ring
    exact hw_not_L ((hmax (L ⊔ Submodule.span 𝕜 {w}) hM_iso le_sup_left) ▸
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))

/-- Four-way equivalence for linear Dirac subspaces in finite dimensions. -/
theorem isLinearDirac_tfae (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    List.TFAE
      [IsLinearDirac L,
       IsIsotropic L ∧ Module.finrank 𝕜 L = Module.finrank 𝕜 V,
       IsCoisotropic L ∧ Module.finrank 𝕜 L = Module.finrank 𝕜 V,
       IsIsotropic L ∧ ∀ M, IsIsotropic M → L ≤ M → M = L] := by
  tfae_have 1 ↔ 2 := isLinearDirac_iff_isIsotropic_and_finrank_eq L
  tfae_have 1 ↔ 3 := isLinearDirac_iff_isCoisotropic_and_finrank_eq L
  tfae_have 1 ↔ 4 := isLinearDirac_iff_maximal_isIsotropic L
  tfae_finish

end FiniteDimensionalDirac

/-! ### 3. Characteristic anchor, two-form graphs, and bivector graphs -/

/-- Anchor subspace `pr₁(L) ≤ V` of a subspace `L ≤ V × Module.Dual 𝕜 V`. -/
def anchorSubspace (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) : Submodule 𝕜 V :=
  L.map (LinearMap.fst 𝕜 V (Module.Dual 𝕜 V))

/-- Definitional formula for `anchorSubspace`. -/
theorem anchorSubspace_def (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    anchorSubspace L = L.map (LinearMap.fst 𝕜 V (Module.Dual 𝕜 V)) := by rfl

/-- Membership characterization `v ∈ anchorSubspace L ↔ ∃ α, (v, α) ∈ L`. -/
@[simp, grind =] theorem mem_anchorSubspace_iff
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} {v : V} :
    v ∈ anchorSubspace L ↔ ∃ α : Module.Dual 𝕜 V, (v, α) ∈ L := by
  rw [anchorSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hx, hw⟩ ↦ ⟨p.2, hw ▸ hx⟩,
    fun ⟨α, hx⟩ ↦ ⟨(v, α), hx, rfl⟩⟩

/-- Purely cotangent elements `(0, α) ∈ neutralOrthogonal L` form
`(anchorSubspace L).dualAnnihilator`. -/
theorem mem_neutralOrthogonal_zero_fst_iff
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} {α : Module.Dual 𝕜 V} :
    (0, α) ∈ neutralOrthogonal L ↔ α ∈ (anchorSubspace L).dualAnnihilator := by
  simp only [mem_neutralOrthogonal_iff, Submodule.mem_dualAnnihilator, mem_anchorSubspace_iff,
    Prod.forall, neutralPairing_apply, map_zero, add_zero]
  exact ⟨fun h v ⟨β, hvβ⟩ ↦ h v β hvβ, fun h v β hvβ ↦ h v ⟨β, hvβ⟩⟩

/-- For linear Dirac `L`, `(0, α) ∈ L ↔ α ∈ (anchorSubspace L).dualAnnihilator`. -/
theorem IsLinearDirac.zero_fst_mem_iff {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    (hL : IsLinearDirac L) {α : Module.Dual 𝕜 V} :
    (0, α) ∈ L ↔ α ∈ (anchorSubspace L).dualAnnihilator := by
  conv_lhs => rw [← isLinearDirac_def L |>.mp hL]
  exact mem_neutralOrthogonal_zero_fst_iff

/-- Purely tangent elements `(v, 0) ∈ neutralOrthogonal L` annihilate the cotangent projection
`L.map (LinearMap.snd 𝕜 V (Module.Dual 𝕜 V))`. -/
theorem mem_neutralOrthogonal_snd_zero_iff
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} {v : V} :
    (v, 0) ∈ neutralOrthogonal L ↔
      ∀ α ∈ L.map (LinearMap.snd 𝕜 V (Module.Dual 𝕜 V)), α v = 0 := by
  simp only [mem_neutralOrthogonal_iff, Submodule.mem_map, Prod.forall, neutralPairing_apply,
    LinearMap.zero_apply, zero_add]
  exact ⟨fun h α ⟨⟨w, β⟩, hwβ, hβα⟩ ↦ hβα ▸ h w β hwβ,
    fun h w β hwβ ↦ h β ⟨(w, β), hwβ, rfl⟩⟩

/-- For linear Dirac `L`, `(v, 0) ∈ L` iff `v` lies in the coannihilator of the cotangent
projection `L.map (LinearMap.snd 𝕜 V (Module.Dual 𝕜 V))`. -/
theorem IsLinearDirac.snd_zero_mem_iff {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    (hL : IsLinearDirac L) {v : V} :
    (v, 0) ∈ L ↔
      v ∈ (L.map (LinearMap.snd 𝕜 V (Module.Dual 𝕜 V))).dualCoannihilator := by
  conv_lhs => rw [← (isLinearDirac_def L).mp hL]
  rw [mem_neutralOrthogonal_snd_zero_iff, Submodule.mem_dualCoannihilator]

/-- Skew-symmetry `∀ v w, ω v w + ω w v = 0` for `ω : V →ₗ[𝕜] Module.Dual 𝕜 V`. -/
def IsSkewTwoForm (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) : Prop :=
  ∀ v w : V, ω v w + ω w v = 0

/-- Definitional characterization of `IsSkewTwoForm`. -/
theorem isSkewTwoForm_def (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    IsSkewTwoForm ω ↔ ∀ v w : V, ω v w + ω w v = 0 := by rfl

/-- Unfolding characterization of `IsSkewTwoForm`. -/
@[simp, grind =] theorem isSkewTwoForm_iff (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    IsSkewTwoForm ω ↔ ∀ v w : V, ω v w + ω w v = 0 := by rfl

/-- Skew-symmetry `ω v w = -ω w v` of a skew two-form. -/
theorem IsSkewTwoForm.eq_neg {ω : V →ₗ[𝕜] Module.Dual 𝕜 V}
    (hω : IsSkewTwoForm ω) (v w : V) : ω v w = -ω w v :=
  eq_neg_of_add_eq_zero_left (isSkewTwoForm_def ω |>.mp hω v w)

/-- Skew-symmetry of `π : Module.Dual 𝕜 V →ₗ[𝕜] V`. -/
def IsSkewBivector (π : Module.Dual 𝕜 V →ₗ[𝕜] V) : Prop :=
  ∀ α β : Module.Dual 𝕜 V, α (π β) + β (π α) = 0

/-- Definitional characterization of `IsSkewBivector`. -/
theorem isSkewBivector_def (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    IsSkewBivector π ↔ ∀ α β : Module.Dual 𝕜 V, α (π β) + β (π α) = 0 := by rfl

/-- Unfolding characterization of `IsSkewBivector`. -/
@[simp, grind =] theorem isSkewBivector_iff (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    IsSkewBivector π ↔ ∀ α β : Module.Dual 𝕜 V, α (π β) + β (π α) = 0 := by rfl

/-- Skew-symmetry `α (π β) = -β (π α)` of a skew bivector. -/
theorem IsSkewBivector.eq_neg {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π)
    (α β : Module.Dual 𝕜 V) : α (π β) = -β (π α) :=
  eq_neg_of_add_eq_zero_left (isSkewBivector_def π |>.mp hπ α β)

/-- Graph subspace `{(v, ω v) | v : V}` of `ω : V →ₗ[𝕜] Module.Dual 𝕜 V`. -/
def twoFormGraph (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    Submodule 𝕜 (V × Module.Dual 𝕜 V) :=
  LinearMap.range (LinearMap.id.prod ω)

/-- Definitional formula for `twoFormGraph`. -/
theorem twoFormGraph_def (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    twoFormGraph ω = LinearMap.range (LinearMap.id.prod ω) := by rfl

/-- Membership criterion `x ∈ twoFormGraph ω ↔ x.2 = ω x.1`. -/
@[simp, grind =] theorem mem_twoFormGraph_iff
    {ω : V →ₗ[𝕜] Module.Dual 𝕜 V} {x : V × Module.Dual 𝕜 V} :
    x ∈ twoFormGraph ω ↔ x.2 = ω x.1 := by
  rw [twoFormGraph_def, LinearMap.mem_range]
  exact ⟨by rintro ⟨v, rfl⟩; rfl, fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩

/-- The anchor subspace of any two-form graph `twoFormGraph ω` is `⊤`. -/
@[simp, grind =] theorem anchorSubspace_twoFormGraph (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    anchorSubspace (twoFormGraph ω) = ⊤ := by
  ext v; simp only [mem_anchorSubspace_iff, mem_twoFormGraph_iff, Submodule.mem_top, iff_true]
  exact ⟨ω v, rfl⟩

/-- Dimension equality `finrank 𝕜 (twoFormGraph ω) = finrank 𝕜 V`. -/
theorem finrank_twoFormGraph (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    Module.finrank 𝕜 (twoFormGraph ω) = Module.finrank 𝕜 V := by
  rw [twoFormGraph_def]
  exact (LinearEquiv.ofInjective (LinearMap.id.prod ω)
    fun _ _ h ↦ congrArg Prod.fst h).symm.finrank_eq

/-- `twoFormGraph ω` is isotropic if and only if `ω` is skew-symmetric. -/
theorem isIsotropic_twoFormGraph_iff (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    IsIsotropic (twoFormGraph ω) ↔ IsSkewTwoForm ω := by
  simp only [isIsotropic_iff, isSkewTwoForm_iff, Prod.forall, mem_twoFormGraph_iff,
    neutralPairing_apply]
  exact ⟨fun h v w ↦ h v (ω v) rfl w (ω w) rfl,
    fun h v _ hα w _ hβ ↦ by rw [hα, hβ]; exact h v w⟩

/-- Graph subspace `{(π α, α)}` of `π : Module.Dual 𝕜 V →ₗ[𝕜] V`. -/
def bivectorGraph (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    Submodule 𝕜 (V × Module.Dual 𝕜 V) :=
  LinearMap.range (π.prod LinearMap.id)

/-- Definitional formula for `bivectorGraph`. -/
theorem bivectorGraph_def (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    bivectorGraph π = LinearMap.range (π.prod LinearMap.id) := by rfl

/-- Membership criterion `x ∈ bivectorGraph π ↔ x.1 = π x.2`. -/
@[simp, grind =] theorem mem_bivectorGraph_iff
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} {x : V × Module.Dual 𝕜 V} :
    x ∈ bivectorGraph π ↔ x.1 = π x.2 := by
  rw [bivectorGraph_def, LinearMap.mem_range]
  exact ⟨by rintro ⟨α, rfl⟩; rfl, fun h ↦ ⟨x.2, Prod.ext h.symm rfl⟩⟩

/-- The anchor subspace of `bivectorGraph π` is `LinearMap.range π`. -/
@[simp, grind =] theorem anchorSubspace_bivectorGraph (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    anchorSubspace (bivectorGraph π) = LinearMap.range π := by
  ext v; simp only [mem_anchorSubspace_iff, mem_bivectorGraph_iff, LinearMap.mem_range, eq_comm]

/-- Dimension equality `finrank 𝕜 (bivectorGraph π) = finrank 𝕜 V`. -/
theorem finrank_bivectorGraph (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    Module.finrank 𝕜 (bivectorGraph π) = Module.finrank 𝕜 V := by
  rw [bivectorGraph_def, (LinearEquiv.ofInjective (π.prod LinearMap.id)
    fun _ _ h ↦ congrArg Prod.snd h).symm.finrank_eq, Subspace.dual_finrank_eq]

/-- `bivectorGraph π` is isotropic if and only if `π` is skew-symmetric. -/
theorem isIsotropic_bivectorGraph_iff (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    IsIsotropic (bivectorGraph π) ↔ IsSkewBivector π := by
  simp only [isIsotropic_iff, isSkewBivector_iff, Prod.forall, mem_bivectorGraph_iff,
    neutralPairing_apply]
  exact ⟨fun h α β ↦ h (π α) α rfl (π β) β rfl,
    fun h _ α hv _ β hw ↦ by rw [hv, hw]; exact h α β⟩

/-- Every bivector graph intersects the purely tangent subspace `⊤ × ⊥` trivially. -/
@[simp, grind =] theorem bivectorGraph_inf_tangent_eq_bot (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    bivectorGraph π ⊓ (⊤ : Submodule 𝕜 V).prod ⊥ = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨v, α⟩ ⟨hv, hp⟩
  have hα : α = 0 := (Submodule.mem_bot 𝕜).mp (Submodule.mem_prod.mp hp).2
  have hv0 : v = π α := mem_bivectorGraph_iff.mp hv
  subst hα; exact (Submodule.mem_bot 𝕜).mpr (Prod.ext (hv0.trans (map_zero π)) rfl)

section FiniteDimensionalGraphs
variable [FiniteDimensional 𝕜 V]

/-- In finite dimensions, `twoFormGraph ω` is linear Dirac iff `ω` is skew-symmetric. -/
theorem isLinearDirac_twoFormGraph_iff (ω : V →ₗ[𝕜] Module.Dual 𝕜 V) :
    IsLinearDirac (twoFormGraph ω) ↔ IsSkewTwoForm ω := by
  rw [isLinearDirac_iff_isIsotropic_and_finrank_eq, isIsotropic_twoFormGraph_iff,
    finrank_twoFormGraph, and_iff_left rfl]

/-- In finite dimensions, `bivectorGraph π` is linear Dirac iff `π` is skew-symmetric. -/
theorem isLinearDirac_bivectorGraph_iff (π : Module.Dual 𝕜 V →ₗ[𝕜] V) :
    IsLinearDirac (bivectorGraph π) ↔ IsSkewBivector π := by
  rw [isLinearDirac_iff_isIsotropic_and_finrank_eq, isIsotropic_bivectorGraph_iff,
    finrank_bivectorGraph, and_iff_left rfl]

/-- **Fundamental Poisson-Dirac Graph Criterion**: a linear Dirac subspace `L` on
finite-dimensional `V` satisfies `L ⊓ (⊤ × ⊥) = ⊥` iff `L = bivectorGraph π` for a unique
skew-symmetric bivector `π`. -/
theorem existsUnique_bivectorGraph_of_isLinearDirac
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsLinearDirac L) :
    L ⊓ (⊤ : Submodule 𝕜 V).prod ⊥ = ⊥ ↔
      ∃! π : Module.Dual 𝕜 V →ₗ[𝕜] V, IsSkewBivector π ∧ L = bivectorGraph π := by
  refine ⟨fun hinf ↦ ?_,
    fun ⟨π, ⟨_, hL_eq⟩, _⟩ ↦ hL_eq ▸ bivectorGraph_inf_tangent_eq_bot π⟩
  let p₂ := (LinearMap.snd 𝕜 V (Module.Dual 𝕜 V)).domRestrict L
  have hp₂_inj : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨⟨v, α⟩, hx⟩ hker
    have hα : α = 0 := hker; subst hα
    have hbot : (v, (0 : Module.Dual 𝕜 V)) ∈ L ⊓ (⊤ : Submodule 𝕜 V).prod ⊥ :=
      ⟨hx, Submodule.mem_prod.mpr ⟨Submodule.mem_top, (Submodule.mem_bot _).mpr rfl⟩⟩
    rw [hinf] at hbot; exact (Submodule.mem_bot _).mpr (Subtype.ext ((Submodule.mem_bot _).mp hbot))
  have hdim := hL.finrank_eq.trans Subspace.dual_finrank_eq.symm
  let e : L ≃ₗ[𝕜] Module.Dual 𝕜 V := LinearEquiv.ofBijective p₂
    ⟨hp₂_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hp₂_inj⟩
  let π := (LinearMap.fst 𝕜 V (Module.Dual 𝕜 V)).comp (L.subtype.comp e.symm.toLinearMap)
  have hL_eq : L = bivectorGraph π := by
    ext ⟨v, α⟩; rw [mem_bivectorGraph_iff]; dsimp only
    refine ⟨fun hx ↦ ?_, fun hv ↦ ?_⟩
    · have hsymm : e.symm α = ⟨(v, α), hx⟩ := e.symm_apply_eq.mpr rfl
      change v = ((e.symm α : L) : V × Module.Dual 𝕜 V).1; rw [hsymm]
    · subst hv
      exact (Prod.ext rfl (e.apply_symm_apply α) :
        ((e.symm α : L) : V × Module.Dual 𝕜 V) = (π α, α)) ▸ (e.symm α).2
  refine ⟨π, ⟨(isLinearDirac_bivectorGraph_iff π).mp (hL_eq ▸ hL), hL_eq⟩,
    fun π' ⟨_, hL_eq'⟩ ↦ LinearMap.ext fun α ↦ ?_⟩
  exact mem_bivectorGraph_iff.mp
    (by rw [← hL_eq, hL_eq', mem_bivectorGraph_iff] : (π' α, α) ∈ _)

/-- **Fundamental Two-Form Graph Criterion**: a linear Dirac subspace `L` of a finite-dimensional
space `V` satisfies `anchorSubspace L = ⊤` iff `L = twoFormGraph ω` for a unique skew-symmetric
two-form `ω`. -/
theorem existsUnique_twoFormGraph_of_isLinearDirac
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsLinearDirac L) :
    anchorSubspace L = ⊤ ↔
      ∃! ω : V →ₗ[𝕜] Module.Dual 𝕜 V, IsSkewTwoForm ω ∧ L = twoFormGraph ω := by
  refine ⟨fun htop ↦ ?_,
    fun ⟨ω, ⟨_, hL_eq⟩, _⟩ ↦ hL_eq ▸ anchorSubspace_twoFormGraph ω⟩
  let p₁ : L →ₗ[𝕜] V := (LinearMap.fst 𝕜 V (Module.Dual 𝕜 V)).domRestrict L
  have hp₁_surj : Function.Surjective p₁ := fun v ↦
    let ⟨α, hvα⟩ := mem_anchorSubspace_iff.mp (htop ▸ Submodule.mem_top)
    ⟨⟨(v, α), hvα⟩, rfl⟩
  let e : L ≃ₗ[𝕜] V := LinearEquiv.ofBijective p₁
    ⟨LinearMap.injective_iff_surjective_of_finrank_eq_finrank hL.finrank_eq |>.mpr hp₁_surj,
      hp₁_surj⟩
  let ω := (LinearMap.snd 𝕜 V (Module.Dual 𝕜 V)).comp (L.subtype.comp e.symm.toLinearMap)
  have hL_eq : L = twoFormGraph ω := by
    ext ⟨v, α⟩; rw [mem_twoFormGraph_iff]; dsimp only
    refine ⟨fun hx ↦ ?_, fun hα ↦ ?_⟩
    · have hsymm : e.symm v = ⟨(v, α), hx⟩ := e.symm_apply_eq.mpr rfl
      change α = ((e.symm v : L) : V × Module.Dual 𝕜 V).2; rw [hsymm]
    · subst hα
      exact (Prod.ext (e.apply_symm_apply v).symm rfl : (v, ω v) = _) ▸ (e.symm v).2
  refine ⟨ω, ⟨(isLinearDirac_twoFormGraph_iff ω).mp (hL_eq ▸ hL), hL_eq⟩,
    fun ω' ⟨_, hL_eq'⟩ ↦ LinearMap.ext fun v ↦ ?_⟩
  exact mem_twoFormGraph_iff.mp (by rw [← hL_eq, hL_eq', mem_twoFormGraph_iff] : (v, ω' v) ∈ _)

end FiniteDimensionalGraphs

/-! ### 4. Characteristic distribution and induced presymplectic/symplectic forms -/

private def anchorProj (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    L →ₗ[𝕜] anchorSubspace L where
  toFun x := ⟨x.1.1, mem_anchorSubspace_iff.mpr ⟨x.1.2, x.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma anchorProj_surjective (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    Function.Surjective (anchorProj L) := fun ⟨v, hv⟩ ↦
  let ⟨α, hvα⟩ := mem_anchorSubspace_iff.mp hv; ⟨⟨(v, α), hvα⟩, rfl⟩

private def anchorDualEval (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    L →ₗ[𝕜] Module.Dual 𝕜 (anchorSubspace L) where
  toFun x := x.1.2.comp (anchorSubspace L).subtype
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma ker_anchorProj_le_ker_anchorDualEval
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) :
    LinearMap.ker (anchorProj L) ≤ LinearMap.ker (anchorDualEval L) := by
  rintro ⟨⟨v, α⟩, hx⟩ hker
  have hv : v = 0 := congrArg Subtype.val hker; subst hv
  ext ⟨w, hw⟩; obtain ⟨β, hwβ⟩ := mem_anchorSubspace_iff.mp hw
  simpa [anchorDualEval] using (isIsotropic_iff L).mp hL (0, α) hx (w, β) hwβ

/-- Induced skew-symmetric presymplectic bilinear form on `anchorSubspace L` for isotropic `L`,
sending `(v, w)` to `α w` for any lift `(v, α) ∈ L`. -/
noncomputable def inducedPresymplecticForm
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) :
    LinearMap.BilinForm 𝕜 (anchorSubspace L) :=
  ((LinearMap.ker (anchorProj L)).liftQ (anchorDualEval L)
    (ker_anchorProj_le_ker_anchorDualEval hL)).comp
    ((anchorProj L).quotKerEquivOfSurjective (anchorProj_surjective L)).symm.toLinearMap

/-- Evaluation `inducedPresymplecticForm hL v w = α w.1` for any lift `(v.1, α) ∈ L`. -/
theorem inducedPresymplecticForm_apply
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L)
    {v w : anchorSubspace L} {α : Module.Dual 𝕜 V} (hvα : (v.1, α) ∈ L) :
    inducedPresymplecticForm hL v w = α w.1 := by
  let e := (anchorProj L).quotKerEquivOfSurjective (anchorProj_surjective L)
  have hq : e.symm v = Submodule.Quotient.mk ⟨(v.1, α), hvα⟩ :=
    e.injective (e.apply_symm_apply v)
  change ((LinearMap.ker (anchorProj L)).liftQ (anchorDualEval L)
    (ker_anchorProj_le_ker_anchorDualEval hL)) (e.symm v) w = α w.1
  rw [hq, Submodule.liftQ_apply]; rfl

/-- Uniqueness characterization of `inducedPresymplecticForm hL` as a bilinear form. -/
theorem inducedPresymplecticForm_def
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L)
    {B : LinearMap.BilinForm 𝕜 (anchorSubspace L)} :
    B = inducedPresymplecticForm hL ↔
      ∀ (v w : anchorSubspace L) (α : Module.Dual 𝕜 V),
        (v.1, α) ∈ L → B v w = α w.1 := by
  refine ⟨fun h v w α hvα ↦ h ▸ inducedPresymplecticForm_apply hL hvα, fun h ↦ ?_⟩
  ext v w; obtain ⟨α, hvα⟩ := mem_anchorSubspace_iff.mp v.2
  rw [h v w α hvα, inducedPresymplecticForm_apply hL hvα]

/-- Skew-symmetry `B v w + B w v = 0` of `inducedPresymplecticForm hL`. -/
theorem inducedPresymplecticForm_skew
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) (v w : anchorSubspace L) :
    inducedPresymplecticForm hL v w + inducedPresymplecticForm hL w v = 0 := by
  obtain ⟨α, hvα⟩ := mem_anchorSubspace_iff.mp v.2
  obtain ⟨β, hwβ⟩ := mem_anchorSubspace_iff.mp w.2
  rw [inducedPresymplecticForm_apply hL hvα, inducedPresymplecticForm_apply hL hwβ]
  exact (isIsotropic_iff L).mp hL (v.1, α) hvα (w.1, β) hwβ

/-- Sign-reversal identity `B v w = -B w v` of `inducedPresymplecticForm hL`. -/
theorem inducedPresymplecticForm_swap
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) (v w : anchorSubspace L) :
    inducedPresymplecticForm hL v w = -inducedPresymplecticForm hL w v :=
  eq_neg_of_add_eq_zero_left (inducedPresymplecticForm_skew hL v w)

/-- `inducedPresymplecticForm hL` is a reflexive bilinear form on `anchorSubspace L`. -/
theorem inducedPresymplecticForm_isRefl
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) :
    (inducedPresymplecticForm hL).IsRefl := fun v w hvw ↦ by
  rw [inducedPresymplecticForm_swap hL w v, hvw, neg_zero]

/-- When `2` is invertible in `𝕜`, `inducedPresymplecticForm hL` is alternating (`B v v = 0`). -/
theorem inducedPresymplecticForm_isAlt [Invertible (2 : 𝕜)]
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) :
    (inducedPresymplecticForm hL).IsAlt := fun v ↦ by
  simpa [← mul_assoc] using
    congrArg (⅟(2 : 𝕜) * ·) ((two_mul _).trans (inducedPresymplecticForm_skew hL v v))

/-- For isotropic `L`, `v ∈ ker (inducedPresymplecticForm hL)` iff
`(v.1, 0) ∈ neutralOrthogonal L`. -/
theorem mem_ker_inducedPresymplecticForm_iff_mem_neutralOrthogonal
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) (v : anchorSubspace L) :
    v ∈ LinearMap.ker (inducedPresymplecticForm hL) ↔ (v.1, 0) ∈ neutralOrthogonal L := by
  obtain ⟨α, hvα⟩ := mem_anchorSubspace_iff.mp v.2
  rw [LinearMap.mem_ker, LinearMap.ext_iff, mem_neutralOrthogonal_iff]
  refine ⟨fun h ⟨w, β⟩ hwβ ↦ ?_, fun h w ↦ ?_⟩
  · have hαw : α w = 0 := by
      simpa [inducedPresymplecticForm_apply hL hvα
        (w := ⟨w, mem_anchorSubspace_iff.mpr ⟨β, hwβ⟩⟩)] using
        h ⟨w, mem_anchorSubspace_iff.mpr ⟨β, hwβ⟩⟩
    have hiso := (isIsotropic_iff L).mp hL (v.1, α) hvα (w, β) hwβ
    rw [neutralPairing_apply, hαw, zero_add] at hiso; simpa using hiso
  · obtain ⟨β, hwβ⟩ := mem_anchorSubspace_iff.mp w.2
    rw [LinearMap.zero_apply, inducedPresymplecticForm_apply hL hvα]
    have hβv : β v.1 = 0 := by simpa using h (w.1, β) hwβ
    have hiso := (isIsotropic_iff L).mp hL (v.1, α) hvα (w.1, β) hwβ
    rwa [neutralPairing_apply, hβv, add_zero] at hiso

/-- For linear Dirac `L`, `v ∈ ker (inducedPresymplecticForm hL.isIsotropic) ↔ (v.1, 0) ∈ L`.
-/
theorem IsLinearDirac.mem_ker_inducedPresymplecticForm_iff
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsLinearDirac L) (v : anchorSubspace L) :
    v ∈ LinearMap.ker (inducedPresymplecticForm hL.isIsotropic) ↔ (v.1, 0) ∈ L := by
  rw [mem_ker_inducedPresymplecticForm_iff_mem_neutralOrthogonal, isLinearDirac_def L |>.mp hL]

/-- For skew-symmetric `π`, `inducedPresymplecticForm` on `anchorSubspace (bivectorGraph π)` has
trivial kernel. -/
theorem ker_inducedPresymplecticForm_bivectorGraph
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π) :
    LinearMap.ker
      (inducedPresymplecticForm ((isIsotropic_bivectorGraph_iff π).mpr hπ)) = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  rw [mem_ker_inducedPresymplecticForm_iff_mem_neutralOrthogonal, mem_neutralOrthogonal_iff] at hv
  exact (Submodule.mem_bot 𝕜).mpr <| Subtype.ext <|
    (Module.forall_dual_apply_eq_zero_iff 𝕜 v.1).mp fun β ↦ by
      simpa using hv (π β, β) (mem_bivectorGraph_iff.mpr rfl)

/-- **Leaf Symplectic Nondegeneracy**: for skew-symmetric `π`, `inducedPresymplecticForm` on
`anchorSubspace (bivectorGraph π) = LinearMap.range π` is nondegenerate (symplectic). -/
theorem nondegenerate_inducedPresymplecticForm_bivectorGraph
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π) :
    (inducedPresymplecticForm ((isIsotropic_bivectorGraph_iff π).mpr hπ)).Nondegenerate := by
  let hiso := (isIsotropic_bivectorGraph_iff π).mpr hπ
  exact (inducedPresymplecticForm_isRefl hiso).nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr (ker_inducedPresymplecticForm_bivectorGraph hπ))

/-- Transported symplectic bilinear form on `LinearMap.range π` for skew-symmetric `π`. -/
noncomputable def bivectorSymplecticForm
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π) :
    LinearMap.BilinForm 𝕜 (LinearMap.range π) :=
  LinearMap.BilinForm.congr (LinearEquiv.ofEq _ _ (anchorSubspace_bivectorGraph π))
    (inducedPresymplecticForm ((isIsotropic_bivectorGraph_iff π).mpr hπ))

/-- Definitional formula for `bivectorSymplecticForm`. -/
theorem bivectorSymplecticForm_def
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π) :
    bivectorSymplecticForm hπ =
      LinearMap.BilinForm.congr (LinearEquiv.ofEq _ _ (anchorSubspace_bivectorGraph π))
        (inducedPresymplecticForm ((isIsotropic_bivectorGraph_iff π).mpr hπ)) := by rfl

/-- Evaluation formula `bivectorSymplecticForm hπ ⟨π α, _⟩ w = α w.1`. -/
@[simp, grind =] theorem bivectorSymplecticForm_apply_map
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π)
    (α : Module.Dual 𝕜 V) (w : LinearMap.range π) :
    bivectorSymplecticForm hπ ⟨π α, LinearMap.mem_range_self π α⟩ w = α w.1 := by
  rw [bivectorSymplecticForm_def, LinearMap.BilinForm.congr_apply]
  exact inducedPresymplecticForm_apply _ (mem_bivectorGraph_iff.mpr rfl)

/-- `bivectorSymplecticForm hπ` is nondegenerate on `LinearMap.range π`. -/
theorem nondegenerate_bivectorSymplecticForm
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π) :
    (bivectorSymplecticForm hπ).Nondegenerate := by
  rw [bivectorSymplecticForm_def]
  exact (nondegenerate_inducedPresymplecticForm_bivectorGraph hπ).congr _

end NeutralPairing

/-! ### 5. Forward-Dirac pushforward, backward-Dirac pullback, and linear Steinberg slices -/

section MorphismsAndSlices
variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- Forward-Dirac pushforward `{(f v, β) | (v, β ∘ f) ∈ L}` along `f : V →ₗ[𝕜] W`. -/
def forwardDirac (f : V →ₗ[𝕜] W) (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    Submodule 𝕜 (W × Module.Dual 𝕜 W) :=
  (L.comap (LinearMap.id.prodMap f.dualMap)).map (f.prodMap LinearMap.id)

/-- Definitional formula for `forwardDirac`. -/
theorem forwardDirac_def (f : V →ₗ[𝕜] W) (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    forwardDirac f L =
      (L.comap (LinearMap.id.prodMap f.dualMap)).map (f.prodMap LinearMap.id) := by rfl

/-- Membership `y ∈ forwardDirac f L ↔ ∃ v, f v = y.1 ∧ (v, y.2.comp f) ∈ L`. -/
@[simp, grind =] theorem mem_forwardDirac_iff {f : V →ₗ[𝕜] W}
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} {y : W × Module.Dual 𝕜 W} :
    y ∈ forwardDirac f L ↔ ∃ v : V, f v = y.1 ∧ (v, y.2.comp f) ∈ L := by
  rw [forwardDirac_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hv, hy⟩ ↦ ⟨p.1, congrArg Prod.fst hy, congrArg Prod.snd hy ▸ hv⟩,
    fun ⟨v, hv, hmem⟩ ↦ ⟨(v, y.2), hmem, Prod.ext hv rfl⟩⟩

/-- Backward-Dirac pullback `{(v, β ∘ₗ f) | (f v, β) ∈ L'}` along `f : V →ₗ[𝕜] W`. -/
def backwardDirac (f : V →ₗ[𝕜] W) (L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    Submodule 𝕜 (V × Module.Dual 𝕜 V) :=
  (L'.comap (f.prodMap LinearMap.id)).map (LinearMap.id.prodMap f.dualMap)

/-- Definitional formula for `backwardDirac`. -/
theorem backwardDirac_def (f : V →ₗ[𝕜] W) (L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    backwardDirac f L' =
      (L'.comap (f.prodMap LinearMap.id)).map (LinearMap.id.prodMap f.dualMap) := by rfl

/-- Membership `x ∈ backwardDirac f L' ↔ ∃ β, β.comp f = x.2 ∧ (f x.1, β) ∈ L'`. -/
@[simp, grind =] theorem mem_backwardDirac_iff {f : V →ₗ[𝕜] W}
    {L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)} {x : V × Module.Dual 𝕜 V} :
    x ∈ backwardDirac f L' ↔
      ∃ β : Module.Dual 𝕜 W, β.comp f = x.2 ∧ (f x.1, β) ∈ L' := by
  rw [backwardDirac_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hv, hx⟩ ↦ ⟨p.2, congrArg Prod.snd hx, congrArg Prod.fst hx ▸ hv⟩,
    fun ⟨β, hβ, hmem⟩ ↦ ⟨(x.1, β), hmem, Prod.ext rfl hβ⟩⟩

/-- Forward-Dirac pushforward along the identity map is the identity. -/
@[simp, grind =] theorem forwardDirac_id (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    forwardDirac (LinearMap.id : V →ₗ[𝕜] V) L = L := by
  ext ⟨v, α⟩; simp [mem_forwardDirac_iff]

/-- Functoriality `forwardDirac (g.comp f) L = forwardDirac g (forwardDirac f L)`. -/
theorem forwardDirac_comp {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (g : W →ₗ[𝕜] U) (f : V →ₗ[𝕜] W) (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    forwardDirac (g.comp f) L = forwardDirac g (forwardDirac f L) := by
  ext ⟨u, γ⟩; simp only [mem_forwardDirac_iff, LinearMap.comp_apply]
  refine ⟨fun ⟨v, hv, hm⟩ ↦ ⟨f v, hv, v, rfl, by simpa [LinearMap.comp_assoc] using hm⟩,
    fun ⟨w, hw, v, hv, hm⟩ ↦ ⟨v, hv.symm ▸ hw, ?_⟩⟩
  simpa [LinearMap.comp_assoc] using hm

/-- Backward-Dirac pullback along the identity map is the identity. -/
@[simp, grind =] theorem backwardDirac_id (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    backwardDirac (LinearMap.id : V →ₗ[𝕜] V) L = L := by
  ext ⟨v, α⟩; simp [mem_backwardDirac_iff]

/-- Contravariant functoriality
`backwardDirac (g.comp f) L'' = backwardDirac f (backwardDirac g L'')`. -/
theorem backwardDirac_comp {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (g : W →ₗ[𝕜] U) (f : V →ₗ[𝕜] W) (L'' : Submodule 𝕜 (U × Module.Dual 𝕜 U)) :
    backwardDirac (g.comp f) L'' = backwardDirac f (backwardDirac g L'') := by
  ext ⟨v, α⟩; simp only [mem_backwardDirac_iff, LinearMap.comp_apply]
  refine ⟨fun ⟨γ, hγ, hm⟩ ↦ ⟨γ.comp g, ?_, γ, rfl, hm⟩,
    fun ⟨β, hβ, γ, hγ, hm⟩ ↦ ⟨γ, ?_, hm⟩⟩
  · simpa [LinearMap.comp_assoc] using hγ
  · simpa [← hγ, LinearMap.comp_assoc] using hβ

/-- The anchor subspace of `backwardDirac f L'` is `(anchorSubspace L').comap f`. -/
@[simp, grind =] theorem anchorSubspace_backwardDirac
    (f : V →ₗ[𝕜] W) (L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    anchorSubspace (backwardDirac f L') = (anchorSubspace L').comap f := by
  ext v; simp only [mem_anchorSubspace_iff, mem_backwardDirac_iff, Submodule.mem_comap]
  exact ⟨fun ⟨_, β, _, h⟩ ↦ ⟨β, h⟩, fun ⟨β, h⟩ ↦ ⟨β.comp f, β, rfl, h⟩⟩

/-- The anchor subspace of `forwardDirac f L` is contained in `LinearMap.range f`. -/
theorem anchorSubspace_forwardDirac_le_range
    (f : V →ₗ[𝕜] W) (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    anchorSubspace (forwardDirac f L) ≤ LinearMap.range f := fun w hw ↦ by
  obtain ⟨β, v, rfl, -⟩ := (by simpa using hw); exact LinearMap.mem_range_self f v

/-- Forward-Dirac pushforward preserves isotropy. -/
theorem isIsotropic_forwardDirac (f : V →ₗ[𝕜] W)
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsIsotropic L) :
    IsIsotropic (forwardDirac f L) := by
  rw [isIsotropic_iff]; rintro ⟨w₁, β₁⟩ hw₁ ⟨w₂, β₂⟩ hw₂
  obtain ⟨v₁, rfl, hv₁⟩ := mem_forwardDirac_iff.mp hw₁
  obtain ⟨v₂, rfl, hv₂⟩ := mem_forwardDirac_iff.mp hw₂
  simpa using (isIsotropic_iff L).mp hL (v₁, β₁.comp f) hv₁ (v₂, β₂.comp f) hv₂

/-- Backward-Dirac pullback preserves isotropy. -/
theorem isIsotropic_backwardDirac (f : V →ₗ[𝕜] W)
    {L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)} (hL' : IsIsotropic L') :
    IsIsotropic (backwardDirac f L') := by
  rw [isIsotropic_iff]; rintro ⟨v₁, α₁⟩ hv₁ ⟨v₂, α₂⟩ hv₂
  obtain ⟨β₁, rfl, hβ₁⟩ := mem_backwardDirac_iff.mp hv₁
  obtain ⟨β₂, rfl, hβ₂⟩ := mem_backwardDirac_iff.mp hv₂
  simpa using (isIsotropic_iff L').mp hL' (f v₁, β₁) hβ₁ (f v₂, β₂) hβ₂

/-- Pullback compatibility of `inducedPresymplecticForm` under `backwardDirac f`. -/
theorem inducedPresymplecticForm_backwardDirac_apply (f : V →ₗ[𝕜] W)
    {L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)} (hL' : IsIsotropic L')
    (u₁ u₂ : anchorSubspace (backwardDirac f L')) :
    inducedPresymplecticForm (isIsotropic_backwardDirac f hL') u₁ u₂ =
      inducedPresymplecticForm hL'
        ⟨f u₁.1, Submodule.mem_comap.mp
          ((SetLike.ext_iff.mp (anchorSubspace_backwardDirac f L') u₁.1).mp u₁.2)⟩
        ⟨f u₂.1, Submodule.mem_comap.mp
          ((SetLike.ext_iff.mp (anchorSubspace_backwardDirac f L') u₂.1).mp u₂.2)⟩ := by
  obtain ⟨α₁, hu₁⟩ := mem_anchorSubspace_iff.mp u₁.2
  obtain ⟨β₁, rfl, hβ₁⟩ := mem_backwardDirac_iff.mp hu₁
  rw [inducedPresymplecticForm_apply (isIsotropic_backwardDirac f hL') hu₁,
    inducedPresymplecticForm_apply hL' hβ₁]; rfl

private lemma dual_prod_split {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] (φ : Module.Dual 𝕜 (A × B)) (p : A × B) :
    φ p = φ.comp (LinearMap.inl 𝕜 A B) p.1 + φ.comp (LinearMap.inr 𝕜 A B) p.2 := by
  have hp : p = LinearMap.inl 𝕜 A B p.1 + LinearMap.inr 𝕜 A B p.2 :=
    Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  conv_lhs => rw [hp]
  exact map_add φ _ _

section FiniteDimensionalForward
variable [FiniteDimensional 𝕜 V]

/-- Commutation of `neutralOrthogonal` with `forwardDirac f` when `V` is finite-dimensional. -/
theorem neutralOrthogonal_forwardDirac
    (f : V →ₗ[𝕜] W) (L : Submodule 𝕜 (V × Module.Dual 𝕜 V)) :
    neutralOrthogonal (forwardDirac f L) = forwardDirac f (neutralOrthogonal L) := by
  apply le_antisymm
  · rintro ⟨w, β⟩ hw; rw [mem_forwardDirac_iff]
    let resL : V →ₗ[𝕜] Module.Dual 𝕜 L :=
      ((LinearMap.snd _ _ _).comp L.subtype).dualMap.comp (Module.Dual.eval 𝕜 V)
    let T := f.prod resL
    let γ₀ : Module.Dual 𝕜 L := -((β.comp f).comp ((LinearMap.fst _ _ _).comp L.subtype))
    have hmem : (w, γ₀) ∈ LinearMap.range T := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]; intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      let β' := φ.comp (LinearMap.inl 𝕜 W (Module.Dual 𝕜 L))
      let ξ := φ.comp (LinearMap.inr 𝕜 W (Module.Dual 𝕜 L))
      let y' : L := (Module.evalEquiv 𝕜 L).symm ξ
      have hy' (γ : Module.Dual 𝕜 L) : ξ γ = γ y' :=
        (DFunLike.congr_fun ((Module.evalEquiv 𝕜 L).apply_symm_apply ξ) γ).symm
      have hα' : β'.comp f = -y'.1.2 := LinearMap.ext fun v ↦ by
        have hTv := hφ (T v) ⟨v, rfl⟩
        rw [dual_prod_split φ (T v), hy'] at hTv; exact eq_neg_of_add_eq_zero_left hTv
      have horth := mem_neutralOrthogonal_iff.mp hw (-f y'.1.1, β')
        (mem_forwardDirac_iff.mpr ⟨-y'.1.1, map_neg f y'.1.1, hα' ▸ L.neg_mem y'.2⟩)
      rw [neutralPairing_apply, map_neg] at horth
      rw [dual_prod_split φ (w, γ₀), hy' γ₀]
      change β' w + -β (f y'.1.1) = 0; rwa [add_comm]
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, congrArg Prod.fst hv, mem_neutralOrthogonal_iff.mpr fun ⟨u, α⟩ huα ↦ ?_⟩
    have hγ : α v = -β (f u) := DFunLike.congr_fun (congrArg Prod.snd hv) ⟨(u, α), huα⟩
    rw [neutralPairing_apply]; change β (f u) + α v = 0; rw [hγ, add_neg_cancel]
  · rintro ⟨w, β⟩ hw; obtain ⟨v, rfl, hv⟩ := mem_forwardDirac_iff.mp hw
    rw [mem_neutralOrthogonal_iff] at hv ⊢
    rintro ⟨w', β'⟩ hw'; obtain ⟨v', rfl, hv'⟩ := mem_forwardDirac_iff.mp hw'
    simpa using hv (v', β'.comp f) hv'

/-- Forward-Dirac pushforward preserves linear Dirac subspaces when `V` is finite-dimensional. -/
theorem isLinearDirac_forwardDirac (f : V →ₗ[𝕜] W)
    {L : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hL : IsLinearDirac L) :
    IsLinearDirac (forwardDirac f L) := by
  rw [isLinearDirac_iff, neutralOrthogonal_forwardDirac, isLinearDirac_def L |>.mp hL]

end FiniteDimensionalForward

section FiniteDimensionalBackward
variable [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]

/-- Commutation of `neutralOrthogonal` with `backwardDirac f` in finite dimensions. -/
theorem neutralOrthogonal_backwardDirac
    (f : V →ₗ[𝕜] W) (L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    neutralOrthogonal (backwardDirac f L') = backwardDirac f (neutralOrthogonal L') := by
  apply le_antisymm
  · rintro ⟨v, α⟩ hv; rw [mem_backwardDirac_iff]
    let resL' := ((LinearMap.fst 𝕜 W (Module.Dual 𝕜 W)).comp L'.subtype).dualMap
    let S_map := f.dualMap.prod resL'
    let δ₀ : Module.Dual 𝕜 L' :=
      -((Module.Dual.eval 𝕜 W (f v)).comp ((LinearMap.snd _ _ _).comp L'.subtype))
    have hmem : (α, δ₀) ∈ LinearMap.range S_map := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]; intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      let ξ_V := φ.comp (LinearMap.inl 𝕜 (Module.Dual 𝕜 V) (Module.Dual 𝕜 L'))
      let ξ_L' := φ.comp (LinearMap.inr 𝕜 (Module.Dual 𝕜 V) (Module.Dual 𝕜 L'))
      let v' := (Module.evalEquiv 𝕜 V).symm ξ_V; let z' := (Module.evalEquiv 𝕜 L').symm ξ_L'
      have hv' (α' : Module.Dual 𝕜 V) : ξ_V α' = α' v' :=
        (DFunLike.congr_fun ((Module.evalEquiv 𝕜 V).apply_symm_apply ξ_V) α').symm
      have hz' (γ : Module.Dual 𝕜 L') : ξ_L' γ = γ z' :=
        (DFunLike.congr_fun ((Module.evalEquiv 𝕜 L').apply_symm_apply ξ_L') γ).symm
      have hfv' : f v' = -z'.1.1 := eq_neg_of_add_eq_zero_left <|
        (Module.forall_dual_apply_eq_zero_iff 𝕜 (f v' + z'.1.1)).mp fun β ↦ by
          have hSβ := hφ (S_map β) ⟨β, rfl⟩
          rw [dual_prod_split φ (S_map β), hv', hz'] at hSβ
          simpa [S_map, resL', map_add] using hSβ
      have horth := mem_neutralOrthogonal_iff.mp hv (v', (-z'.1.2).comp f)
        (mem_backwardDirac_iff.mpr ⟨-z'.1.2, rfl, hfv' ▸ L'.neg_mem z'.2⟩)
      rw [neutralPairing_apply] at horth; rw [dual_prod_split φ (α, δ₀), hv' α, hz' δ₀]
      exact horth
    obtain ⟨β, hβ⟩ := hmem
    refine ⟨β, congrArg Prod.fst hβ,
      mem_neutralOrthogonal_iff.mpr fun ⟨w', β'⟩ hw'β' ↦ ?_⟩
    have hδ : β w' = -β' (f v) := DFunLike.congr_fun (congrArg Prod.snd hβ) ⟨_, hw'β'⟩
    rw [neutralPairing_apply]; change β w' + β' (f v) = 0; rw [hδ, neg_add_cancel]
  · rintro ⟨v, α⟩ hv; obtain ⟨β, rfl, hβ⟩ := mem_backwardDirac_iff.mp hv
    rw [mem_neutralOrthogonal_iff] at hβ ⊢
    rintro ⟨v', α'⟩ hv'; obtain ⟨β', rfl, hβ'⟩ := mem_backwardDirac_iff.mp hv'
    simpa using hβ (f v', β') hβ'

/-- Backward-Dirac pullback preserves linear Dirac subspaces in finite dimensions. -/
theorem isLinearDirac_backwardDirac (f : V →ₗ[𝕜] W)
    {L' : Submodule 𝕜 (W × Module.Dual 𝕜 W)} (hL' : IsLinearDirac L') :
    IsLinearDirac (backwardDirac f L') := by
  rw [isLinearDirac_iff, neutralOrthogonal_backwardDirac, isLinearDirac_def L' |>.mp hL']

end FiniteDimensionalBackward

/-- Predicate stating that `f : V →ₗ[𝕜] W` pushes `L_V` forward to `L_W`
(`forwardDirac f L_V = L_W`). -/
def IsForwardDirac (f : V →ₗ[𝕜] W) (L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V))
    (L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)) : Prop := forwardDirac f L_V = L_W

/-- Definitional characterization of `IsForwardDirac`. -/
theorem isForwardDirac_def (f : V →ₗ[𝕜] W) (L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V))
    (L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    IsForwardDirac f L_V L_W ↔ forwardDirac f L_V = L_W := by rfl

/-- Unfolding characterization of `IsForwardDirac`. -/
@[simp, grind =] theorem isForwardDirac_iff (f : V →ₗ[𝕜] W)
    (L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V))
    (L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    IsForwardDirac f L_V L_W ↔ forwardDirac f L_V = L_W := by rfl

/-- Predicate stating that `f : V →ₗ[𝕜] W` is strong forward-Dirac from `L_V` to `L_W`:
`forwardDirac f L_V = L_W` and `(LinearMap.ker f × {0}) ⊓ L_V = ⊥`. -/
def IsStrongForwardDirac (f : V →ₗ[𝕜] W) (L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V))
    (L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)) : Prop :=
  IsForwardDirac f L_V L_W ∧ (LinearMap.ker f).prod ⊥ ⊓ L_V = ⊥

/-- Definitional characterization of `IsStrongForwardDirac`. -/
theorem isStrongForwardDirac_def (f : V →ₗ[𝕜] W)
    (L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V))
    (L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    IsStrongForwardDirac f L_V L_W ↔
      IsForwardDirac f L_V L_W ∧ (LinearMap.ker f).prod ⊥ ⊓ L_V = ⊥ := by rfl

/-- Unfolding characterization of `IsStrongForwardDirac`. -/
@[simp, grind =] theorem isStrongForwardDirac_iff (f : V →ₗ[𝕜] W)
    (L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V))
    (L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)) :
    IsStrongForwardDirac f L_V L_W ↔
      IsForwardDirac f L_V L_W ∧ (LinearMap.ker f).prod ⊥ ⊓ L_V = ⊥ := by rfl

/-- Every strong forward-Dirac map is forward-Dirac. -/
theorem IsStrongForwardDirac.isForwardDirac {f : V →ₗ[𝕜] W}
    {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    {L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)}
    (hf : IsStrongForwardDirac f L_V L_W) : IsForwardDirac f L_V L_W :=
  (isStrongForwardDirac_def f L_V L_W |>.mp hf).1

/-- **Linear Dirac Transversality**: if `f` is forward-Dirac from `L_V` to `L_W` and
`anchorSubspace L_W ⊔ S = ⊤`, then `LinearMap.range f ⊔ S = ⊤`. -/
theorem range_sup_eq_top_of_isForwardDirac
    {f : V →ₗ[𝕜] W} {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    {L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)} {S : Submodule 𝕜 W}
    (hf : IsForwardDirac f L_V L_W) (hS : anchorSubspace L_W ⊔ S = ⊤) :
    LinearMap.range f ⊔ S = ⊤ := by
  rw [eq_top_iff, ← hS]; refine sup_le_sup_right ?_ S
  rw [← isForwardDirac_def f L_V L_W |>.mp hf]; exact anchorSubspace_forwardDirac_le_range f L_V

/-- **Linear Dirac Slice Transversality**: if `f` is forward-Dirac from `L_V` to `L_W` and
`anchorSubspace L_W ⊔ S = ⊤`, then `S.comap f ⊔ anchorSubspace L_V = ⊤`. -/
theorem comap_sup_anchorSubspace_eq_top_of_isForwardDirac
    {f : V →ₗ[𝕜] W} {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    {L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)} {S : Submodule 𝕜 W}
    (hf : IsForwardDirac f L_V L_W) (hS : anchorSubspace L_W ⊔ S = ⊤) :
    S.comap f ⊔ anchorSubspace L_V = ⊤ := by
  rw [eq_top_iff]; intro v _
  have hmem : f v ∈ anchorSubspace L_W ⊔ S := hS ▸ Submodule.mem_top
  obtain ⟨w, hw, s, hs, hws⟩ := Submodule.mem_sup.mp hmem
  rw [← (isForwardDirac_def f L_V L_W).mp hf, mem_anchorSubspace_iff] at hw
  obtain ⟨β, hwβ⟩ := hw
  obtain ⟨v_L, hv_L, hmem_LV⟩ := mem_forwardDirac_iff.mp hwβ
  have hv_anch : v_L ∈ anchorSubspace L_V := mem_anchorSubspace_iff.mpr ⟨β.comp f, hmem_LV⟩
  have hv_comap : v - v_L ∈ S.comap f := by
    rw [Submodule.mem_comap, map_sub, ← hws, hv_L, add_sub_cancel_left]; exact hs
  exact (sub_add_cancel v v_L) ▸ Submodule.add_mem_sup hv_comap hv_anch

private lemma exists_dual_comp_eq_of_ker_le {U Q : Type*} [AddCommGroup U] [Module 𝕜 U]
    [AddCommGroup Q] [Module 𝕜 Q] (F : U →ₗ[𝕜] Q) {α : Module.Dual 𝕜 U}
    (hα : LinearMap.ker F ≤ LinearMap.ker α) :
    ∃ μ : Module.Dual 𝕜 Q, μ.comp F = α := by
  let α_quot :=
    (LinearMap.ker F.rangeRestrict).liftQ α ((LinearMap.ker_rangeRestrict F).trans_le hα)
  let e := F.rangeRestrict.quotKerEquivOfSurjective F.surjective_rangeRestrict
  refine ⟨Subspace.dualLift (LinearMap.range F) (α_quot.comp e.symm.toLinearMap), ?_⟩
  ext u; rw [LinearMap.comp_apply, Subspace.dualLift_of_mem (LinearMap.mem_range_self F u)]
  have he : e.symm (F.rangeRestrict u) = Submodule.Quotient.mk u :=
    e.injective (e.apply_symm_apply (F.rangeRestrict u))
  change α_quot (e.symm (F.rangeRestrict u)) = α u; rw [he, Submodule.liftQ_apply]

/-- For linear Dirac `L_W`, `backwardDirac S.subtype L_W = ⊥ × ⊤` iff
`Disjoint (anchorSubspace L_W) S`. -/
theorem backwardDirac_subtype_eq_bot_prod_top_iff {L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)}
    (hLW : IsLinearDirac L_W) (S : Submodule 𝕜 W) :
    backwardDirac S.subtype L_W = (⊥ : Submodule 𝕜 S).prod ⊤ ↔
      Disjoint (anchorSubspace L_W) S := by
  rw [disjoint_iff]; refine ⟨fun h ↦ eq_bot_iff.mpr ?_, fun hdisj ↦ le_antisymm ?_ ?_⟩
  · intro w ⟨hw_anch, hwS⟩
    obtain ⟨β, hwβ⟩ := mem_anchorSubspace_iff.mp hw_anch
    have hmem : (⟨w, hwS⟩, β.comp S.subtype) ∈ backwardDirac S.subtype L_W :=
      mem_backwardDirac_iff.mpr ⟨β, rfl, hwβ⟩
    rw [h] at hmem
    exact (Submodule.mem_bot _).mpr
      (congrArg Subtype.val ((Submodule.mem_bot _).mp (Submodule.mem_prod.mp hmem).1))
  · rintro ⟨s, γ⟩ hsγ; obtain ⟨β, -, hsβ⟩ := mem_backwardDirac_iff.mp hsγ
    have hs_mem : (s : W) ∈ anchorSubspace L_W ⊓ S :=
      ⟨mem_anchorSubspace_iff.mpr ⟨β, hsβ⟩, s.2⟩
    rw [hdisj] at hs_mem
    exact Submodule.mem_prod.mpr
      ⟨(Submodule.mem_bot _).mpr (Subtype.ext ((Submodule.mem_bot _).mp hs_mem)), ⟨⟩⟩
  · rintro ⟨s, γ⟩ hp
    have hs : s = 0 := (Submodule.mem_bot _).mp (Submodule.mem_prod.mp hp).1; subst hs
    let F : S →ₗ[𝕜] W ⧸ anchorSubspace L_W := (anchorSubspace L_W).mkQ.comp S.subtype
    have hker : LinearMap.ker F = ⊥ := eq_bot_iff.mpr fun s hsF ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hsF
      have hbot : (s : W) ∈ anchorSubspace L_W ⊓ S := ⟨hsF, s.2⟩
      rw [hdisj] at hbot
      exact (Submodule.mem_bot _).mpr (Subtype.ext ((Submodule.mem_bot _).mp hbot))
    obtain ⟨μ, hμ⟩ := exists_dual_comp_eq_of_ker_le F (α := γ) (hker.trans_le bot_le)
    let β : Module.Dual 𝕜 W := μ.comp (anchorSubspace L_W).mkQ
    have hβ_ann : β ∈ (anchorSubspace L_W).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator β).mpr fun w hw ↦ by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr hw, map_zero]
    exact mem_backwardDirac_iff.mpr ⟨β, hμ, hLW.zero_fst_mem_iff.mpr hβ_ann⟩

/-- If `f` is strong forward-Dirac from `L_V` to linear Dirac `L_W` and `S ≤ W` satisfies
`backwardDirac S.subtype L_W ⊓ (⊤ × ⊥) = ⊥` and `anchorSubspace L_W ⊔ S = ⊤`, then
`backwardDirac (S.comap f).subtype L_V ⊓ (⊤ × ⊥) = ⊥`. -/
theorem backwardDirac_comap_inf_tangent_eq_bot
    {f : V →ₗ[𝕜] W} {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    {L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)} {S : Submodule 𝕜 W}
    (hLW : IsLinearDirac L_W) (hf : IsStrongForwardDirac f L_V L_W)
    (hS_tang : backwardDirac S.subtype L_W ⊓ (⊤ : Submodule 𝕜 S).prod ⊥ = ⊥)
    (hS_trans : anchorSubspace L_W ⊔ S = ⊤) :
    backwardDirac (S.comap f).subtype L_V ⊓
      (⊤ : Submodule 𝕜 (S.comap f)).prod ⊥ = ⊥ := by
  let j := (S.comap f).subtype
  rw [eq_bot_iff]; rintro ⟨u, γ⟩ ⟨hu_bwd, hp⟩
  have hγ : γ = 0 := (Submodule.mem_bot _).mp (Submodule.mem_prod.mp hp).2; subst hγ
  obtain ⟨α, hα_comp, hju_LV⟩ := mem_backwardDirac_iff.mp hu_bwd
  obtain ⟨μ, hμ⟩ := exists_dual_comp_eq_of_ker_le (S.mkQ.comp f) (α := α) fun v hv ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    exact DFunLike.congr_fun hα_comp ⟨v, hv⟩
  let β := μ.comp S.mkQ
  have hβS : β.comp S.subtype = 0 := LinearMap.ext fun s ↦ by
    change μ (Submodule.Quotient.mk (s : W)) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).mpr s.2, map_zero]
  have hf_def := isStrongForwardDirac_def f L_V L_W |>.mp hf
  have hfju_LW : (f (j u), β) ∈ L_W := by
    rw [← isForwardDirac_def f L_V L_W |>.mp hf_def.1, mem_forwardDirac_iff]
    exact ⟨j u, rfl, hμ.symm ▸ hju_LV⟩
  have hs_bwd : ((⟨f (j u), u.2⟩ : S), (0 : Module.Dual 𝕜 S)) ∈
      backwardDirac S.subtype L_W ⊓ (⊤ : Submodule 𝕜 S).prod ⊥ :=
    ⟨mem_backwardDirac_iff.mpr ⟨β, hβS, hfju_LW⟩,
      Submodule.mem_prod.mpr ⟨Submodule.mem_top, (Submodule.mem_bot _).mpr rfl⟩⟩
  rw [hS_tang] at hs_bwd
  have hfju_zero : f (j u) = 0 :=
    congrArg (fun p : S × Module.Dual 𝕜 S ↦ (p.1 : W)) ((Submodule.mem_bot _).mp hs_bwd)
  have hβ_anch := (Submodule.mem_dualAnnihilator β).mp
    (hLW.zero_fst_mem_iff.mp (hfju_zero ▸ hfju_LW : (0, β) ∈ L_W))
  have hβ_zero : β = 0 := by
    have hsup_le : anchorSubspace L_W ⊔ S ≤ LinearMap.ker β :=
      sup_le (fun w hw ↦ LinearMap.mem_ker.mpr (hβ_anch w hw))
        (fun w hw ↦ LinearMap.mem_ker.mpr (DFunLike.congr_fun hβS ⟨w, hw⟩))
    rwa [hS_trans, top_le_iff, LinearMap.ker_eq_top] at hsup_le
  have hα_zero : α = 0 := by
    rw [← hμ]; change β.comp f = 0; rw [hβ_zero, LinearMap.zero_comp]
  subst hα_zero
  have hju_ker : (j u, (0 : Module.Dual 𝕜 V)) ∈ (LinearMap.ker f).prod ⊥ ⊓ L_V :=
    ⟨Submodule.mem_prod.mpr ⟨LinearMap.mem_ker.mpr hfju_zero, (Submodule.mem_bot _).mpr rfl⟩,
      hju_LV⟩
  rw [hf_def.2] at hju_ker
  exact (Submodule.mem_bot _).mpr
    (Prod.ext (Subtype.ext (congrArg Prod.fst ((Submodule.mem_bot _).mp hju_ker))) rfl)

/-- **Linear Steinberg Slice Theorem**: if `V` is finite-dimensional, `f` is strong forward-Dirac
from linear Dirac `L_V` to linear Dirac `L_W`, and `S ≤ W` satisfies
`backwardDirac S.subtype L_W = ⊥ × ⊤` and `anchorSubspace L_W ⊔ S = ⊤`, then
`backwardDirac (S.comap f).subtype L_V` is `bivectorGraph π_S` for unique skew `π_S`. -/
theorem existsUnique_sliceBivector_of_strongForwardDirac [FiniteDimensional 𝕜 V]
    {f : V →ₗ[𝕜] W} {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)}
    {L_W : Submodule 𝕜 (W × Module.Dual 𝕜 W)} {S : Submodule 𝕜 W}
    (hLV : IsLinearDirac L_V) (hLW : IsLinearDirac L_W) (hf : IsStrongForwardDirac f L_V L_W)
    (hS_dirac : backwardDirac S.subtype L_W = (⊥ : Submodule 𝕜 S).prod ⊤)
    (hS_trans : anchorSubspace L_W ⊔ S = ⊤) :
    ∃! π_S : Module.Dual 𝕜 (S.comap f) →ₗ[𝕜] S.comap f,
      IsSkewBivector π_S ∧ backwardDirac (S.comap f).subtype L_V = bivectorGraph π_S := by
  have hS_tang : backwardDirac S.subtype L_W ⊓ (⊤ : Submodule 𝕜 S).prod ⊥ = ⊥ := by
    rw [hS_dirac, ← bivectorGraph_inf_tangent_eq_bot (0 : Module.Dual 𝕜 S →ₗ[𝕜] S)]
    congr 1; ext ⟨s, γ⟩; simp [mem_bivectorGraph_iff]
  exact (existsUnique_bivectorGraph_of_isLinearDirac
      (isLinearDirac_backwardDirac (S.comap f).subtype hLV)).mp
    (backwardDirac_comap_inf_tangent_eq_bot hLW hf hS_tang hS_trans)

/-- **Characteristic Leaf Intersection on a Slice**: whenever
`backwardDirac (S.comap f).subtype L_V = bivectorGraph π_S`, `LinearMap.range π_S` equals
`(anchorSubspace L_V).comap (S.comap f).subtype`. -/
theorem range_sliceBivector_eq_comap_anchorSubspace
    {f : V →ₗ[𝕜] W} {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)} {S : Submodule 𝕜 W}
    {π_S : Module.Dual 𝕜 (S.comap f) →ₗ[𝕜] S.comap f}
    (hπ_S : backwardDirac (S.comap f).subtype L_V = bivectorGraph π_S) :
    LinearMap.range π_S = (anchorSubspace L_V).comap (S.comap f).subtype := by
  rw [← anchorSubspace_bivectorGraph π_S, ← hπ_S, anchorSubspace_backwardDirac]

/-- **Symplectic Form Compatibility on a Slice**: when `L_V` is isotropic and
`backwardDirac (S.comap f).subtype L_V = bivectorGraph π_S`, `bivectorSymplecticForm hπ_skew` on
`LinearMap.range π_S` equals the restriction of `inducedPresymplecticForm hLV`. -/
theorem bivectorSymplecticForm_slice_apply
    {f : V →ₗ[𝕜] W} {L_V : Submodule 𝕜 (V × Module.Dual 𝕜 V)} (hLV : IsIsotropic L_V)
    {S : Submodule 𝕜 W} {π_S : Module.Dual 𝕜 (S.comap f) →ₗ[𝕜] S.comap f}
    (hπ_skew : IsSkewBivector π_S)
    (hπ_S : backwardDirac (S.comap f).subtype L_V = bivectorGraph π_S)
    (u₁ u₂ : LinearMap.range π_S) :
    bivectorSymplecticForm hπ_skew u₁ u₂ =
      inducedPresymplecticForm hLV
        ⟨(S.comap f).subtype u₁.1, Submodule.mem_comap.mp
          ((SetLike.ext_iff.mp
            (range_sliceBivector_eq_comap_anchorSubspace hπ_S) u₁.1).mp u₁.2)⟩
        ⟨(S.comap f).subtype u₂.1, Submodule.mem_comap.mp
          ((SetLike.ext_iff.mp
            (range_sliceBivector_eq_comap_anchorSubspace hπ_S) u₂.1).mp u₂.2)⟩ := by
  obtain ⟨γ₁, hγ₁⟩ := LinearMap.mem_range.mp u₁.2
  obtain ⟨α₁, hα₁_comp, hα₁_LV⟩ := mem_backwardDirac_iff.mp
    (by rw [hπ_S, mem_bivectorGraph_iff] :
      (π_S γ₁, γ₁) ∈ backwardDirac (S.comap f).subtype L_V)
  have h1 : bivectorSymplecticForm hπ_skew u₁ u₂ = γ₁ u₂.1 := by
    rw [show u₁ = ⟨π_S γ₁, LinearMap.mem_range_self _ γ₁⟩ from Subtype.ext hγ₁.symm,
      bivectorSymplecticForm_apply_map]
  rw [h1, inducedPresymplecticForm_apply hLV
    (by rwa [← hγ₁] : ((S.comap f).subtype u₁.1, α₁) ∈ L_V)]
  exact DFunLike.congr_fun hα₁_comp.symm u₂.1

end MorphismsAndSlices

/-! ### 6. Algebraic quasi-Poisson two-form criterion -/

section QuasiPoissonCriterion
variable {𝕜 V 𝔤 : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup 𝔤] [Module 𝕜 𝔤]

/-- The anchor subspace of `LinearMap.range (A.prod B)` equals `LinearMap.range A`. -/
@[simp, grind =] theorem anchorSubspace_range_prod
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (A : U →ₗ[𝕜] V) (B : U →ₗ[𝕜] Module.Dual 𝕜 V) :
    anchorSubspace (LinearMap.range (A.prod B)) = LinearMap.range A := by
  rw [anchorSubspace_def, ← LinearMap.range_comp, LinearMap.fst_prod]

/-- The anchor subspace of `LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ))` equals
`LinearMap.range (π.coprod ρ)`. -/
@[grind =] theorem anchorSubspace_quasiPoisson
    (π : Module.Dual 𝕜 V →ₗ[𝕜] V) (ρ : 𝔤 →ₗ[𝕜] V)
    (C : V →ₗ[𝕜] V) (ψ : 𝔤 →ₗ[𝕜] Module.Dual 𝕜 V) :
    anchorSubspace (LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ))) =
      LinearMap.range (π.coprod ρ) :=
  anchorSubspace_range_prod (π.coprod ρ) (C.dualMap.coprod ψ)

section FiniteDimensionalQuasiPoisson
variable [FiniteDimensional 𝕜 V]

/-- **Fiberwise Quasi-Poisson Two-Form Criterion (Unique Witness Form)**: for finite-dimensional
`V` and skew `π`, if `L := LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ))` is linear
Dirac, then `LinearMap.range (π.coprod ρ) = ⊤` iff there exists a unique skew `ω` with
`L = twoFormGraph ω`, `π.comp ω = C`, and `ω.comp ρ = ψ`. -/
theorem existsUnique_quasiPoisson_twoForm_of_isLinearDirac
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π)
    (ρ : 𝔤 →ₗ[𝕜] V) (C : V →ₗ[𝕜] V) (ψ : 𝔤 →ₗ[𝕜] Module.Dual 𝕜 V)
    (hL : IsLinearDirac (LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ)))) :
    LinearMap.range (π.coprod ρ) = ⊤ ↔
      ∃! ω : V →ₗ[𝕜] Module.Dual 𝕜 V, IsSkewTwoForm ω ∧
        LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ)) = twoFormGraph ω ∧
        π.comp ω = C ∧ ω.comp ρ = ψ := by
  let L := LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ))
  refine ⟨fun htop ↦ ?_, fun ⟨ω, ⟨_, hL_eq, _, _⟩, _⟩ ↦ ?_⟩
  · have hanch : anchorSubspace L = ⊤ := by rw [anchorSubspace_quasiPoisson, htop]
    obtain ⟨ω, ⟨hω_skew, hL_eq⟩, hω_uniq⟩ :=
      (existsUnique_twoFormGraph_of_isLinearDirac hL).mp hanch
    have hcomp_C : π.comp ω = C := LinearMap.ext fun v ↦ sub_eq_zero.mp <|
      (Module.forall_dual_apply_eq_zero_iff 𝕜 ((π.comp ω) v - C v)).mp fun α ↦ by
        have hmem : (π α, C.dualMap α) ∈ twoFormGraph ω := hL_eq ▸ ⟨(α, 0), by simp⟩
        rw [map_sub, LinearMap.comp_apply, hπ.eq_neg α (ω v), hω_skew.eq_neg v (π α),
          neg_neg, ← mem_twoFormGraph_iff.mp hmem]; exact sub_self (α (C v))
    have hcomp_ψ : ω.comp ρ = ψ := LinearMap.ext fun ξ ↦
      (mem_twoFormGraph_iff.mp
        (hL_eq ▸ ⟨(0, ξ), by simp⟩ : (ρ ξ, ψ ξ) ∈ twoFormGraph ω)).symm
    exact ⟨ω, ⟨hω_skew, hL_eq, hcomp_C, hcomp_ψ⟩,
      fun ω' ⟨hω'_skew, hL_eq', _, _⟩ ↦ hω_uniq ω' ⟨hω'_skew, hL_eq'⟩⟩
  · rw [← anchorSubspace_quasiPoisson π ρ C ψ, hL_eq, anchorSubspace_twoFormGraph]

/-- **Fiberwise Quasi-Poisson Two-Form Criterion**: for finite-dimensional `V` and skew-symmetric
`π`, if `L := LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ))` is linear Dirac, then
`LinearMap.range (π.coprod ρ) = ⊤` iff there exists a skew-symmetric two-form `ω` satisfying
`L = twoFormGraph ω` and `π.comp ω = C`. -/
theorem isLinearDirac_quasiPoisson_twoForm_iff
    {π : Module.Dual 𝕜 V →ₗ[𝕜] V} (hπ : IsSkewBivector π)
    (ρ : 𝔤 →ₗ[𝕜] V) (C : V →ₗ[𝕜] V) (ψ : 𝔤 →ₗ[𝕜] Module.Dual 𝕜 V)
    (hL : IsLinearDirac (LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ)))) :
    LinearMap.range (π.coprod ρ) = ⊤ ↔
      ∃ ω : V →ₗ[𝕜] Module.Dual 𝕜 V, IsSkewTwoForm ω ∧
        LinearMap.range ((π.coprod ρ).prod (C.dualMap.coprod ψ)) = twoFormGraph ω ∧
        π.comp ω = C :=
  ⟨fun htop ↦
    let ⟨ω, ⟨hω, hL_eq, hC, _⟩, _⟩ :=
      (existsUnique_quasiPoisson_twoForm_of_isLinearDirac hπ ρ C ψ hL).mp htop
    ⟨ω, hω, hL_eq, hC⟩,
   fun ⟨ω, _, hL_eq, _⟩ ↦ by
    rw [← anchorSubspace_quasiPoisson π ρ C ψ, hL_eq, anchorSubspace_twoFormGraph]⟩

end FiniteDimensionalQuasiPoisson

end QuasiPoissonCriterion

/-! ### 7. Nontrivial positive and negative separation witnesses -/

section Witnesses

/-- Standard Darboux symplectic two-form `(x, y) ↦ x.1 * y.2 - x.2 * y.1` on `𝕜 × 𝕜`. -/
def stdSymplecticForm (𝕜 : Type*) [Field 𝕜] :
    (𝕜 × 𝕜) →ₗ[𝕜] Module.Dual 𝕜 (𝕜 × 𝕜) :=
  LinearMap.mk₂ 𝕜 (fun x y ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Definitional formula for `stdSymplecticForm`. -/
theorem stdSymplecticForm_def (𝕜 : Type*) [Field 𝕜] :
    stdSymplecticForm 𝕜 =
      LinearMap.mk₂ 𝕜 (fun x y ↦ x.1 * y.2 - x.2 * y.1)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) := by rfl

/-- Evaluation formula `stdSymplecticForm 𝕜 x y = x.1 * y.2 - x.2 * y.1`. -/
@[simp, grind =] theorem stdSymplecticForm_apply {𝕜 : Type*} [Field 𝕜] (x y : 𝕜 × 𝕜) :
    stdSymplecticForm 𝕜 x y = x.1 * y.2 - x.2 * y.1 := by rfl

/-- `stdSymplecticForm 𝕜` is skew-symmetric in every characteristic. -/
theorem isSkewTwoForm_stdSymplecticForm (𝕜 : Type*) [Field 𝕜] :
    IsSkewTwoForm (stdSymplecticForm 𝕜) := fun x y ↦ by
  rw [stdSymplecticForm_apply, stdSymplecticForm_apply]; ring

/-- **Positive Witness**: `twoFormGraph (stdSymplecticForm 𝕜)` is linear Dirac. -/
theorem isLinearDirac_twoFormGraph_std (𝕜 : Type*) [Field 𝕜] :
    IsLinearDirac (twoFormGraph (stdSymplecticForm 𝕜)) :=
  (isLinearDirac_twoFormGraph_iff _).mpr (isSkewTwoForm_stdSymplecticForm 𝕜)

/-- Standard Darboux Poisson bivector `α ↦ (α (0, 1), -α (1, 0))` on `𝕜 × 𝕜`. -/
def stdPoissonBivector (𝕜 : Type*) [Field 𝕜] :
    Module.Dual 𝕜 (𝕜 × 𝕜) →ₗ[𝕜] 𝕜 × 𝕜 where
  toFun α := (α (0, 1), -α (1, 0))
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

/-- Definitional formula for `stdPoissonBivector`. -/
theorem stdPoissonBivector_def (𝕜 : Type*) [Field 𝕜] (α : Module.Dual 𝕜 (𝕜 × 𝕜)) :
    stdPoissonBivector 𝕜 α = (α (0, 1), -α (1, 0)) := by rfl

/-- Evaluation formula `stdPoissonBivector 𝕜 α = (α (0, 1), -α (1, 0))`. -/
@[simp, grind =] theorem stdPoissonBivector_apply
    {𝕜 : Type*} [Field 𝕜] (α : Module.Dual 𝕜 (𝕜 × 𝕜)) :
    stdPoissonBivector 𝕜 α = (α (0, 1), -α (1, 0)) := by rfl

private lemma dual_prod_apply {𝕜 : Type*} [Field 𝕜]
    (α : Module.Dual 𝕜 (𝕜 × 𝕜)) (x : 𝕜 × 𝕜) :
    α x = x.1 * α (1, 0) + x.2 * α (0, 1) := by
  have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hx]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- `stdPoissonBivector 𝕜` is skew-symmetric in every characteristic. -/
theorem isSkewBivector_stdPoissonBivector (𝕜 : Type*) [Field 𝕜] :
    IsSkewBivector (stdPoissonBivector 𝕜) := fun α β ↦ by
  rw [dual_prod_apply α _, dual_prod_apply β _,
    stdPoissonBivector_apply, stdPoissonBivector_apply]; dsimp only; ring

/-- **Positive Witness**: `bivectorGraph (stdPoissonBivector 𝕜)` is linear Dirac. -/
theorem isLinearDirac_bivectorGraph_std (𝕜 : Type*) [Field 𝕜] :
    IsLinearDirac (bivectorGraph (stdPoissonBivector 𝕜)) :=
  (isLinearDirac_bivectorGraph_iff _).mpr (isSkewBivector_stdPoissonBivector 𝕜)

/-- On `𝕜 × 𝕜`, `bivectorGraph (stdPoissonBivector 𝕜) = twoFormGraph (stdSymplecticForm 𝕜)`
and `(stdPoissonBivector 𝕜).comp (stdSymplecticForm 𝕜) = id`. -/
theorem bivectorGraph_std_eq_twoFormGraph_std (𝕜 : Type*) [Field 𝕜] :
    bivectorGraph (stdPoissonBivector 𝕜) = twoFormGraph (stdSymplecticForm 𝕜) ∧
      (stdPoissonBivector 𝕜).comp (stdSymplecticForm 𝕜) = LinearMap.id := by
  refine ⟨?_, LinearMap.ext fun x ↦ by ext <;> simp⟩
  ext ⟨x, α⟩; rw [mem_bivectorGraph_iff, mem_twoFormGraph_iff]
  refine ⟨fun hx ↦ LinearMap.ext fun y ↦ ?_, fun hα ↦ ?_⟩
  · rw [dual_prod_apply α y, stdSymplecticForm_apply, hx, stdPoissonBivector_apply]
    dsimp only; ring
  · rw [hα, stdPoissonBivector_apply, stdSymplecticForm_apply, stdSymplecticForm_apply]
    ext <;> simp

/-- **Negative Witness**: on `𝕜`, `⊤` is not isotropic. -/
theorem not_isIsotropic_top (𝕜 : Type*) [Field 𝕜] :
    ¬ IsIsotropic (⊤ : Submodule 𝕜 (𝕜 × Module.Dual 𝕜 𝕜)) := fun h ↦ by
  have h1 := (isIsotropic_iff _).mp h (1, 0) Submodule.mem_top (0, LinearMap.id) Submodule.mem_top
  simp at h1

/-- **Negative Witness**: on `𝕜`, `⊥` is isotropic but not linear Dirac. -/
theorem isIsotropic_bot_and_not_isLinearDirac_bot (𝕜 : Type*) [Field 𝕜] :
    IsIsotropic (⊥ : Submodule 𝕜 (𝕜 × Module.Dual 𝕜 𝕜)) ∧
      ¬ IsLinearDirac (⊥ : Submodule 𝕜 (𝕜 × Module.Dual 𝕜 𝕜)) := by
  refine ⟨isIsotropic_def _ |>.mpr bot_le, fun h ↦ ?_⟩
  rw [isLinearDirac_iff, neutralOrthogonal_bot] at h
  exact one_ne_zero <| congrArg Prod.fst <| (Submodule.mem_bot _).mp <|
    h ▸ (Submodule.mem_top : ((1 : 𝕜), (0 : Module.Dual 𝕜 𝕜)) ∈ ⊤)

/-- **Negative Witness**: `0 : 𝕜 →ₗ[𝕜] 𝕜` is forward-Dirac from `⊤ × ⊥` to `⊥ × ⊤`,
yet not strong forward-Dirac. -/
theorem isForwardDirac_and_not_isStrongForwardDirac_zero (𝕜 : Type*) [Field 𝕜] :
    IsForwardDirac (0 : 𝕜 →ₗ[𝕜] 𝕜)
        ((⊤ : Submodule 𝕜 𝕜).prod ⊥) ((⊥ : Submodule 𝕜 𝕜).prod ⊤) ∧
      ¬ IsStrongForwardDirac (0 : 𝕜 →ₗ[𝕜] 𝕜)
        ((⊤ : Submodule 𝕜 𝕜).prod ⊥) ((⊥ : Submodule 𝕜 𝕜).prod ⊤) := by
  refine ⟨by rw [isForwardDirac_iff]; ext ⟨w, β⟩; simp only [mem_forwardDirac_iff,
    LinearMap.zero_apply, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
    true_and, and_true]; exact ⟨fun ⟨_, hw, _⟩ ↦ hw.symm, fun h ↦ ⟨0, h.symm, by simp⟩⟩,
    fun h ↦ ?_⟩
  have hm : ((1 : 𝕜), (0 : Module.Dual 𝕜 𝕜)) ∈
      (LinearMap.ker (0 : 𝕜 →ₗ[𝕜] 𝕜)).prod ⊥ ⊓ ((⊤ : Submodule 𝕜 𝕜).prod ⊥) := by simp
  rw [(isStrongForwardDirac_def _ _ _ |>.mp h).2] at hm
  exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot _).mp hm))

/-- **Hypothesis-Sharpness Witness**: on `V = 𝕜 × 𝕜` and `W = 𝕜`, `LinearMap.fst` is
strong forward-Dirac from `bivectorGraph (stdPoissonBivector 𝕜)` to `⊥ × ⊤`, and `S = ⊥`
satisfies `backwardDirac S.subtype (⊥ × ⊤) = ⊥ × ⊤`, yet
`backwardDirac (S.comap f).subtype L_V ⊓ (⊤ × ⊥) ≠ ⊥` without transversality. -/
theorem not_bivectorGraph_slice_without_transversality (𝕜 : Type*) [Field 𝕜] :
    let f : (𝕜 × 𝕜) →ₗ[𝕜] 𝕜 := LinearMap.fst 𝕜 𝕜 𝕜
    let L_V := bivectorGraph (stdPoissonBivector 𝕜)
    let L_W : Submodule 𝕜 (𝕜 × Module.Dual 𝕜 𝕜) := (⊥ : Submodule 𝕜 𝕜).prod ⊤
    let S : Submodule 𝕜 𝕜 := ⊥
    IsLinearDirac L_V ∧ IsLinearDirac L_W ∧ IsStrongForwardDirac f L_V L_W ∧
      backwardDirac S.subtype L_W = (⊥ : Submodule 𝕜 S).prod ⊤ ∧
      anchorSubspace L_W ⊔ S ≠ ⊤ ∧
      backwardDirac (S.comap f).subtype L_V ⊓
        (⊤ : Submodule 𝕜 (S.comap f)).prod ⊥ ≠ ⊥ := by
  intro f L_V L_W S
  have hLW : IsLinearDirac L_W := isLinearDirac_prod_bot_top
  have hfwd : IsForwardDirac f L_V L_W := by
    rw [isForwardDirac_iff]; ext ⟨w, β⟩
    simp only [L_V, L_W, f, mem_forwardDirac_iff, mem_bivectorGraph_iff,
      stdPoissonBivector_apply, LinearMap.fst_apply, Submodule.mem_prod, Submodule.mem_bot,
      Submodule.mem_top, and_true]
    exact ⟨fun ⟨v, hvw, hv⟩ ↦ by rw [← hvw, hv]; simp,
      fun hw ↦ by subst hw; exact ⟨(0, -β 1), rfl, Prod.ext (by simp) rfl⟩⟩
  have hstrong : IsStrongForwardDirac f L_V L_W :=
    isStrongForwardDirac_def f L_V L_W |>.mpr
      ⟨hfwd, eq_bot_iff.mpr fun ⟨v, α⟩ ⟨hp, hvL⟩ ↦
        (bivectorGraph_inf_tangent_eq_bot _).le
          ⟨hvL, Submodule.mem_prod.mpr ⟨Submodule.mem_top, (Submodule.mem_prod.mp hp).2⟩⟩⟩
  have hnot_trans : anchorSubspace L_W ⊔ S ≠ ⊤ := fun htop ↦
    (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [L_W, S] using SetLike.ext_iff.mp htop (1 : 𝕜))
  have hnot_biv : backwardDirac (S.comap f).subtype L_V ⊓
      (⊤ : Submodule 𝕜 (S.comap f)).prod ⊥ ≠ ⊥ := by
    intro hbot
    let u : S.comap f := ⟨(0, 1), (Submodule.mem_bot 𝕜).mpr rfl⟩
    let α₁ : Module.Dual 𝕜 (𝕜 × 𝕜) := -LinearMap.fst 𝕜 𝕜 𝕜
    have hm : (u, (0 : Module.Dual 𝕜 (S.comap f))) ∈
        backwardDirac (S.comap f).subtype L_V ⊓ (⊤ : Submodule 𝕜 (S.comap f)).prod ⊥ :=
      ⟨mem_backwardDirac_iff.mpr ⟨α₁, LinearMap.ext fun ⟨⟨x, y⟩, hxy⟩ ↦
        neg_eq_zero.mpr ((Submodule.mem_bot 𝕜).mp (show f (x, y) ∈ S from hxy)), by
        rw [mem_bivectorGraph_iff, stdPoissonBivector_apply]; ext <;> simp [u, α₁]⟩,
        Submodule.mem_prod.mpr ⟨Submodule.mem_top, (Submodule.mem_bot _).mpr rfl⟩⟩
    rw [hbot] at hm
    exact one_ne_zero <| congrArg
      (fun p : (S.comap f) × Module.Dual 𝕜 (S.comap f) ↦ (p.1 : 𝕜 × 𝕜).2)
      ((Submodule.mem_bot _).mp hm)
  exact ⟨isLinearDirac_bivectorGraph_std 𝕜, hLW, hstrong,
    (backwardDirac_subtype_eq_bot_prod_top_iff hLW S).mpr (by simp [S]), hnot_trans, hnot_biv⟩

end Witnesses

end QuasiPoisson.LinearDirac
