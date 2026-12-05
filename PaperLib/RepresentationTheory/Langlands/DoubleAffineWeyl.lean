module

public import PaperLib.RepresentationTheory.Langlands.DualGroup

import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.WeylGroup

/-!
# Symplectic Pairings, Joint Weyl Actions, and Double-Affine Weyl Groups

Given a commutative ring `R`, `R`-modules `M, N`, and `B : M →ₗ[R] N →ₗ[R] R`, the product
`M × N` carries the canonical alternating form `ω_B((x₁, y₁), (x₂, y₂)) = B x₁ y₂ - B x₂ y₁`.
The coordinate swap `(x, y) ↦ (y, x)` is anti-symplectic (`ω_{B.flip} ∘ swap = -ω_B`), whereas
the symplectic Fourier swap `(x, y) ↦ (y, -x)` is symplectic of order `4` (`J² = -id`). The
axes `M × {0}` and `{0} × N` are isotropic and are Lagrangian iff `B` is right- or
left-separating respectively; the graph of `f : M →ₗ[R] N` is isotropic iff
`B x (f y) = B y (f x)` for all `x, y : M`.

For a root pairing `P : RootPairing ι R M N`, `P.weylGroup` acts jointly on `M × N` via
`(w • x, P.weylGroupFlip w • y)`. This preserves `LinearMap.symplecticForm P.toLinearMap` and is
intertwined with `P.flip` by both `LinearEquiv.prodComm` and `LinearMap.symplecticFourierEquiv`.
Semidirect products over `P.weylGroup` yield `P.weightAffineWeylGroup` (distinct from `TauCeti`'s
unextended subgroup `RootPairing.affineWeylGroup : Subgroup (N ≃ᵃ[R] N)`),
`P.dualAffineWeylGroup`, and `P.doubleAffineWeylGroup`, with Langlands flips `P.affineWeylFlip`,
`P.doubleAffineWeylFlip` (involutive), `P.doubleAffineWeylFourierFlip` (order `4`), and the joint
Weyl-orbit quotient `RootPairing.JointWeylQuotient P`.

Note: `LinearMap.IsSymplecticIsotropic` and `LinearMap.IsSymplecticLagrangian` take a pairing
`B : M →ₗ[R] N →ₗ[R] R` on `M, N`, avoiding collision with `LinearMap.IsLagrangian` in
`PaperLib.RepresentationTheory.GaloisDeformation.BoundaryDuality` (for self-pairings `V × V`).

## Main declarations

* `LinearMap.symplecticForm`, `LinearMap.isAlt_symplecticForm`,
  `LinearMap.nondegenerate_symplecticForm_iff`: canonical alternating bilinear form on `M × N`.
* `LinearMap.symplecticFourierEquiv`, `LinearMap.symplecticForm_symplecticFourierEquiv`,
  `LinearMap.symplecticForm_prodComm`, `LinearMap.symplecticFourierEquiv_trans_four`: order-4
  symplectic Fourier swap vs anti-symplectic coordinate swap.
* `LinearMap.symplecticOrtho`, `LinearMap.IsSymplecticIsotropic`,
  `LinearMap.IsSymplecticLagrangian`, `LinearMap.isSymplecticLagrangian_range_inl_iff`,
  `LinearMap.isSymplecticLagrangian_range_inr_iff`, `LinearMap.isSymplecticIsotropic_graph_iff`,
  `LinearMap.isSymplecticLagrangian_graph_iff`: orthogonality, coordinate axes, and graphs.
* `RootPairing.weylWeightAut`, `RootPairing.weylCoweightAut`, `RootPairing.weylJointLinearEquiv`,
  `RootPairing.weylJointAut`, `RootPairing.symplecticForm_weylJointLinearEquiv`,
  `RootPairing.symplecticFourierEquiv_weylJointLinearEquiv`,
  `RootPairing.prodComm_weylJointLinearEquiv`: joint Weyl action and symplectic invariance.
* `RootPairing.weightAffineWeylGroup`, `RootPairing.dualAffineWeylGroup`,
  `RootPairing.doubleAffineWeylGroup`, embeddings/projections, and Langlands flips
  `RootPairing.affineWeylFlip`, `RootPairing.dualAffineWeylFlip`,
  `RootPairing.doubleAffineWeylFlip`, `RootPairing.doubleAffineWeylFourierFlip`.
* `RootPairing.jointWeylSetoid`, `RootPairing.JointWeylQuotient`,
  `RootPairing.JointWeylQuotient.pairing`, `RootPairing.jointWeylQuotientFlip`,
  `RootPairing.jointWeylQuotientFourierFlip`: joint Weyl-orbit quotient and dual bijections.
* `LinearMap.exists_nontrivial_isSymplecticIsotropic_and_not`,
  `LinearMap.exists_nontrivial_isSymplecticLagrangian_and_not`,
  `LinearMap.exists_nontrivial_symplecticGraph_isotropic_and_not`,
  `RootPairing.exists_nontrivial_doubleAffineWeylGroup_flips`: `[Nontrivial]` witnesses.
-/

public section

/-! ### Canonical symplectic form, Fourier swap, and Lagrangian submodules -/

namespace LinearMap

section SymplecticForm

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The **canonical symplectic bilinear form** on `M × N` induced by `B : M →ₗ[R] N →ₗ[R] R`:
`ω_B((x₁, y₁), (x₂, y₂)) = B x₁ y₂ - B x₂ y₁`. -/
def symplecticForm (B : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  B.compl₁₂ (LinearMap.fst R M N) (LinearMap.snd R M N) -
    B.flip.compl₁₂ (LinearMap.snd R M N) (LinearMap.fst R M N)

theorem symplecticForm_def (B : M →ₗ[R] N →ₗ[R] R) :
    symplecticForm B = B.compl₁₂ (LinearMap.fst R M N) (LinearMap.snd R M N) -
      B.flip.compl₁₂ (LinearMap.snd R M N) (LinearMap.fst R M N) := (rfl)

@[simp, grind =] theorem symplecticForm_apply (B : M →ₗ[R] N →ₗ[R] R) (u v : M × N) :
    symplecticForm B u v = B u.1 v.2 - B v.1 u.2 := (rfl)

@[grind =] theorem symplecticForm_self (B : M →ₗ[R] N →ₗ[R] R) (u : M × N) :
    symplecticForm B u u = 0 := sub_self (B u.1 u.2)

/-- Skew-symmetry of `LinearMap.symplecticForm`: `ω_B(u, v) = -ω_B(v, u)`. -/
theorem symplecticForm_skew (B : M →ₗ[R] N →ₗ[R] R) (u v : M × N) :
    symplecticForm B u v = -symplecticForm B v u := (neg_sub (B v.1 u.2) (B u.1 v.2)).symm

/-- `LinearMap.symplecticForm B` is alternating (`LinearMap.IsAlt`). -/
theorem isAlt_symplecticForm (B : M →ₗ[R] N →ₗ[R] R) : LinearMap.IsAlt (symplecticForm B) :=
  symplecticForm_self B

/-- `LinearMap.symplecticForm B` is left-separating iff `B` is left- and right-separating. -/
theorem separatingLeft_symplecticForm_iff (B : M →ₗ[R] N →ₗ[R] R) :
    (symplecticForm B).SeparatingLeft ↔ B.SeparatingLeft ∧ B.SeparatingRight :=
  ⟨fun h ↦ ⟨fun x hx ↦ congrArg Prod.fst (h (x, 0) fun v ↦ by simp [hx v.2]),
      fun y hy ↦ congrArg Prod.snd (h (0, y) fun v ↦ by simp [hy v.1])⟩,
    fun ⟨hL, hR⟩ ⟨x, y⟩ huv ↦ Prod.ext
      (hL x fun y' ↦ by simpa using huv (0, y')) (hR y fun x' ↦ by simpa using huv (x', 0))⟩

/-- `LinearMap.symplecticForm B` is nondegenerate iff `B` is nondegenerate. -/
theorem nondegenerate_symplecticForm_iff (B : M →ₗ[R] N →ₗ[R] R) :
    (symplecticForm B).Nondegenerate ↔ B.Nondegenerate := by
  have hskew : (symplecticForm B).SeparatingRight ↔ (symplecticForm B).SeparatingLeft :=
    ⟨fun h u hu ↦ h u fun v ↦ by rw [symplecticForm_skew, hu v, neg_zero],
      fun h u hu ↦ h u fun v ↦ by rw [symplecticForm_skew, hu v, neg_zero]⟩
  change (symplecticForm B).SeparatingLeft ∧ (symplecticForm B).SeparatingRight ↔
    B.SeparatingLeft ∧ B.SeparatingRight
  rw [hskew, and_self, separatingLeft_symplecticForm_iff]

end SymplecticForm

section FourierSwap

variable (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The **symplectic Fourier swap** `(x, y) ↦ (y, -x)` as an `R`-linear equivalence
`(M × N) ≃ₗ[R] (N × M)`. Its square is `-id`, so it has order `4`. -/
def symplecticFourierEquiv : (M × N) ≃ₗ[R] (N × M) where
  toFun u := (u.2, -u.1)
  invFun v := (-v.2, v.1)
  map_add' u v := Prod.ext rfl (by change -(u.1 + v.1) = -u.1 + -v.1; abel)
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

variable {R M N}

theorem symplecticFourierEquiv_def (u : M × N) : symplecticFourierEquiv R M N u = (u.2, -u.1) :=
  (rfl)

@[simp, grind =] theorem symplecticFourierEquiv_apply (u : M × N) :
    symplecticFourierEquiv R M N u = (u.2, -u.1) := (rfl)

@[simp, grind =] theorem symplecticFourierEquiv_symm_apply (v : N × M) :
    (symplecticFourierEquiv R M N).symm v = (-v.2, v.1) := (rfl)

/-- Applying `symplecticFourierEquiv` twice yields negation `u ↦ -u`. -/
@[grind =] theorem symplecticFourierEquiv_comp_apply (u : M × N) :
    symplecticFourierEquiv R N M (symplecticFourierEquiv R M N u) = -u := by ext <;> simp

/-- Applying `symplecticFourierEquiv` four times returns the identity on `M × N`. -/
theorem symplecticFourierEquiv_iter_four (u : M × N) :
    symplecticFourierEquiv R N M (symplecticFourierEquiv R M N
      (symplecticFourierEquiv R N M (symplecticFourierEquiv R M N u))) = u := by simp

/-- Bundled `LinearEquiv` order-4 law for `symplecticFourierEquiv`. -/
theorem symplecticFourierEquiv_trans_four :
    let J := (symplecticFourierEquiv R M N).trans (symplecticFourierEquiv R N M)
    J.trans J = LinearEquiv.refl R (M × N) := by ext u <;> simp

/-- **Symplectic invariance of the Fourier swap**: `symplecticFourierEquiv` carries
`symplecticForm B` exactly to `symplecticForm B.flip`. -/
theorem symplecticForm_symplecticFourierEquiv (B : M →ₗ[R] N →ₗ[R] R) (u v : M × N) :
    symplecticForm B.flip (symplecticFourierEquiv R M N u) (symplecticFourierEquiv R M N v) =
      symplecticForm B u v := by
  simp only [symplecticForm_apply, symplecticFourierEquiv_apply, flip_apply, map_neg]; ring

/-- **Anti-symplecticity of the coordinate swap**: `LinearEquiv.prodComm` negates
`symplecticForm B` when comparing `B` with `B.flip`. -/
theorem symplecticForm_prodComm (B : M →ₗ[R] N →ₗ[R] R) (u v : M × N) :
    symplecticForm B.flip (LinearEquiv.prodComm R M N u) (LinearEquiv.prodComm R M N v) =
      -symplecticForm B u v := by
  simp only [symplecticForm_apply, LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    flip_apply]; ring

end FourierSwap

section OrthoAndLagrangian

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The **symplectic orthogonal complement** of `L ≤ M × N` relative to `B : M →ₗ[R] N →ₗ[R] R`:
`{u | ∀ v ∈ L, symplecticForm B u v = 0}`. -/
def symplecticOrtho (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) : Submodule R (M × N) where
  carrier := {u | ∀ v ∈ L, symplecticForm B u v = 0}
  add_mem' {u₁ u₂} hu₁ hu₂ v hv := by
    rw [map_add, LinearMap.add_apply, hu₁ v hv, hu₂ v hv, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hu v hv := by rw [map_smul, LinearMap.smul_apply, hu v hv, smul_zero]

theorem symplecticOrtho_def (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) :
    (symplecticOrtho B L : Set (M × N)) = {u | ∀ v ∈ L, symplecticForm B u v = 0} := (rfl)

@[simp, grind =] theorem mem_symplecticOrtho_iff (B : M →ₗ[R] N →ₗ[R] R)
    (L : Submodule R (M × N)) (u : M × N) :
    u ∈ symplecticOrtho B L ↔ ∀ v ∈ L, symplecticForm B u v = 0 := Iff.rfl

/-- Because `symplecticForm B` is alternating, `symplecticOrtho B L` coincides with Mathlib's
right orthogonal complement `L.orthogonalBilin (symplecticForm B)`. -/
theorem symplecticOrtho_eq_orthogonalBilin (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) :
    symplecticOrtho B L = L.orthogonalBilin (symplecticForm B) := by
  ext u; simp only [mem_symplecticOrtho_iff, Submodule.mem_orthogonalBilin]
  exact forall₂_congr fun v _ ↦ by rw [symplecticForm_skew B u v, neg_eq_zero]

theorem symplecticOrtho_anti (B : M →ₗ[R] N →ₗ[R] R) {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) :
    symplecticOrtho B L₂ ≤ symplecticOrtho B L₁ := fun _ hu v hv ↦ hu v (h hv)

theorem le_symplecticOrtho_symplecticOrtho (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) :
    L ≤ symplecticOrtho B (symplecticOrtho B L) := fun u hu v hv ↦ by
  rw [symplecticForm_skew, hv u hu, neg_zero]

@[simp, grind =] theorem symplecticOrtho_bot (B : M →ₗ[R] N →ₗ[R] R) :
    symplecticOrtho B ⊥ = ⊤ := by ext; simp

/-- `symplecticFourierEquiv` intertwines `symplecticOrtho B` and `symplecticOrtho B.flip`. -/
theorem symplecticOrtho_map_symplecticFourierEquiv (B : M →ₗ[R] N →ₗ[R] R)
    (L : Submodule R (M × N)) :
    symplecticOrtho B.flip (L.map (symplecticFourierEquiv R M N : (M × N) →ₗ[R] (N × M))) =
      (symplecticOrtho B L).map (symplecticFourierEquiv R M N : (M × N) →ₗ[R] (N × M)) := by
  ext y; obtain ⟨u, rfl⟩ := (symplecticFourierEquiv R M N).surjective y
  simp only [mem_symplecticOrtho_iff, Submodule.mem_map, LinearEquiv.coe_coe, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, symplecticForm_symplecticFourierEquiv,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

/-- A submodule `L ≤ M × N` is **isotropic** for `symplecticForm B` if `L ≤ symplecticOrtho B L`.
Named `IsSymplecticIsotropic` to distinguish pairing-level predicates on `M × N` from self-pairing
predicates. -/
def IsSymplecticIsotropic (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) : Prop :=
  L ≤ symplecticOrtho B L

theorem isSymplecticIsotropic_def (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) :
    IsSymplecticIsotropic B L = (L ≤ symplecticOrtho B L) := (rfl)

@[simp, grind =] theorem isSymplecticIsotropic_iff (B : M →ₗ[R] N →ₗ[R] R)
    (L : Submodule R (M × N)) : IsSymplecticIsotropic B L ↔ L ≤ symplecticOrtho B L := Iff.rfl

theorem isSymplecticIsotropic_iff_forall (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) :
    IsSymplecticIsotropic B L ↔ ∀ u ∈ L, ∀ v ∈ L, symplecticForm B u v = 0 := Iff.rfl

theorem isSymplecticIsotropic_bot (B : M →ₗ[R] N →ₗ[R] R) : IsSymplecticIsotropic B ⊥ := bot_le

theorem IsSymplecticIsotropic.mono {B : M →ₗ[R] N →ₗ[R] R} {L₁ L₂ : Submodule R (M × N)}
    (h : IsSymplecticIsotropic B L₂) (hsub : L₁ ≤ L₂) : IsSymplecticIsotropic B L₁ :=
  hsub.trans (h.trans (symplecticOrtho_anti B hsub))

/-- A submodule `L ≤ M × N` is **Lagrangian** for `symplecticForm B` if `symplecticOrtho B L = L`.
Named `IsSymplecticLagrangian` to avoid colliding with `LinearMap.IsLagrangian` on self-pairings
`V →ₗ[R] V →ₗ[R] R`. -/
def IsSymplecticLagrangian (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) : Prop :=
  symplecticOrtho B L = L

theorem isSymplecticLagrangian_def (B : M →ₗ[R] N →ₗ[R] R) (L : Submodule R (M × N)) :
    IsSymplecticLagrangian B L = (symplecticOrtho B L = L) := (rfl)

@[simp, grind =] theorem isSymplecticLagrangian_iff (B : M →ₗ[R] N →ₗ[R] R)
    (L : Submodule R (M × N)) : IsSymplecticLagrangian B L ↔ symplecticOrtho B L = L := Iff.rfl

theorem IsSymplecticLagrangian.isSymplecticIsotropic {B : M →ₗ[R] N →ₗ[R] R}
    {L : Submodule R (M × N)} (hL : IsSymplecticLagrangian B L) :
    IsSymplecticIsotropic B L := hL.symm.le

/-- `symplecticFourierEquiv` preserves and reflects `IsSymplecticIsotropic`. -/
theorem isSymplecticIsotropic_map_symplecticFourierEquiv_iff (B : M →ₗ[R] N →ₗ[R] R)
    (L : Submodule R (M × N)) :
    IsSymplecticIsotropic B.flip
        (L.map (symplecticFourierEquiv R M N : (M × N) →ₗ[R] (N × M))) ↔
      IsSymplecticIsotropic B L := by
  rw [isSymplecticIsotropic_iff, isSymplecticIsotropic_iff,
    symplecticOrtho_map_symplecticFourierEquiv,
    Submodule.map_le_map_iff_of_injective (symplecticFourierEquiv R M N).injective]

/-- `symplecticFourierEquiv` preserves and reflects `IsSymplecticLagrangian`. -/
theorem isSymplecticLagrangian_map_symplecticFourierEquiv_iff (B : M →ₗ[R] N →ₗ[R] R)
    (L : Submodule R (M × N)) :
    IsSymplecticLagrangian B.flip
        (L.map (symplecticFourierEquiv R M N : (M × N) →ₗ[R] (N × M))) ↔
      IsSymplecticLagrangian B L := by
  rw [isSymplecticLagrangian_iff, isSymplecticLagrangian_iff,
    symplecticOrtho_map_symplecticFourierEquiv,
    (Submodule.map_injective_of_injective (symplecticFourierEquiv R M N).injective).eq_iff]

/-- The first coordinate axis `M × {0}` is always isotropic for `B`. -/
theorem isSymplecticIsotropic_range_inl (B : M →ₗ[R] N →ₗ[R] R) :
    IsSymplecticIsotropic B (LinearMap.range (LinearMap.inl R M N)) := by
  rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; simp

/-- The second coordinate axis `{0} × N` is always isotropic for `B`. -/
theorem isSymplecticIsotropic_range_inr (B : M →ₗ[R] N →ₗ[R] R) :
    IsSymplecticIsotropic B (LinearMap.range (LinearMap.inr R M N)) := by
  rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; simp

/-- Exact characterization: `M × {0}` is Lagrangian iff `B.SeparatingRight`. -/
theorem isSymplecticLagrangian_range_inl_iff (B : M →ₗ[R] N →ₗ[R] R) :
    IsSymplecticLagrangian B (LinearMap.range (LinearMap.inl R M N)) ↔ B.SeparatingRight := by
  refine ⟨fun h y hy ↦ ?_, fun hR ↦ le_antisymm ?_ (isSymplecticIsotropic_range_inl B)⟩
  · have hmem : ((0 : M), y) ∈ symplecticOrtho B (LinearMap.range (LinearMap.inl R M N)) := by
      rintro _ ⟨x, rfl⟩; simp [hy x]
    rw [h] at hmem; rcases hmem with ⟨_, hx⟩; exact (congrArg Prod.snd hx).symm
  · rintro ⟨x, y⟩ hxy
    exact ⟨x, Prod.ext rfl (hR y fun x' ↦ by simpa using hxy (x', 0) ⟨x', rfl⟩).symm⟩

/-- Exact characterization: `{0} × N` is Lagrangian iff `B.SeparatingLeft`. -/
theorem isSymplecticLagrangian_range_inr_iff (B : M →ₗ[R] N →ₗ[R] R) :
    IsSymplecticLagrangian B (LinearMap.range (LinearMap.inr R M N)) ↔ B.SeparatingLeft := by
  refine ⟨fun h x hx ↦ ?_, fun hL ↦ le_antisymm ?_ (isSymplecticIsotropic_range_inr B)⟩
  · have hmem : (x, (0 : N)) ∈ symplecticOrtho B (LinearMap.range (LinearMap.inr R M N)) := by
      rintro _ ⟨y, rfl⟩; simp [hx y]
    rw [h] at hmem; rcases hmem with ⟨_, hy⟩; exact (congrArg Prod.fst hy).symm
  · rintro ⟨x, y⟩ hxy
    exact ⟨y, Prod.ext (hL x fun y' ↦ by simpa using hxy (0, y') ⟨y', rfl⟩).symm rfl⟩

/-- `symplecticFourierEquiv` sends `M × {0}` onto `{0} × M`. -/
theorem map_symplecticFourierEquiv_range_inl :
    (LinearMap.range (LinearMap.inl R M N)).map
        (symplecticFourierEquiv R M N : (M × N) →ₗ[R] (N × M)) =
      LinearMap.range (LinearMap.inr R N M) := by
  ext ⟨y, x⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, inl_apply, inr_apply,
    symplecticFourierEquiv_apply]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ ⟨-a, by simpa using h⟩,
    fun ⟨a, h⟩ ↦ ⟨(-a, 0), ⟨-a, rfl⟩, by simpa using h⟩⟩

/-- `symplecticFourierEquiv` sends `{0} × N` onto `N × {0}`. -/
theorem map_symplecticFourierEquiv_range_inr :
    (LinearMap.range (LinearMap.inr R M N)).map
        (symplecticFourierEquiv R M N : (M × N) →ₗ[R] (N × M)) =
      LinearMap.range (LinearMap.inl R N M) := by
  ext ⟨y, x⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, inl_apply, inr_apply,
    symplecticFourierEquiv_apply]
  exact ⟨fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨b, by simpa using h⟩,
    fun ⟨b, h⟩ ↦ ⟨(0, b), ⟨b, rfl⟩, by simpa using h⟩⟩

/-- **Graph isotropy criterion**: `f.graph ≤ M × N` is isotropic for `symplecticForm B` iff
`B x (f y) = B y (f x)` for all `x, y : M`. -/
theorem isSymplecticIsotropic_graph_iff (B : M →ₗ[R] N →ₗ[R] R) (f : M →ₗ[R] N) :
    IsSymplecticIsotropic B f.graph ↔ ∀ x y : M, B x (f y) = B y (f x) := by
  refine ⟨fun h x y ↦ sub_eq_zero.mp (h (show (x, f x) ∈ f.graph from rfl) (y, f y) rfl),
    fun hsymm u hu v hv ↦ ?_⟩
  rw [mem_graph_iff] at hu hv; rw [symplecticForm_apply, hu, hv, hsymm u.1 v.1, sub_self]

/-- **Graph Lagrangian criterion**: when `B.SeparatingRight`, `f.graph ≤ M × N` is Lagrangian
iff `B x (f y) = B y (f x)` for all `x, y : M`. -/
theorem isSymplecticLagrangian_graph_iff {B : M →ₗ[R] N →ₗ[R] R} (hR : B.SeparatingRight)
    (f : M →ₗ[R] N) :
    IsSymplecticLagrangian B f.graph ↔ ∀ x y : M, B x (f y) = B y (f x) := by
  refine ⟨fun hL ↦ (isSymplecticIsotropic_graph_iff B f).mp hL.isSymplecticIsotropic,
    fun hsymm ↦ le_antisymm ?_ ((isSymplecticIsotropic_graph_iff B f).mpr hsymm)⟩
  rintro ⟨x, y⟩ hxy; rw [mem_graph_iff]
  have hdiff : f x - y = 0 := hR (f x - y) fun x' ↦ by
    have h0 : symplecticForm B (x, y) (x', f x') = 0 := hxy (x', f x') rfl
    rw [symplecticForm_apply] at h0; rw [map_sub, ← hsymm x x', h0]
  exact (sub_eq_zero.mp hdiff).symm

end OrthoAndLagrangian

section SymplecticWitnesses

private theorem separatingLeft_mul_int : (LinearMap.mul ℤ ℤ).SeparatingLeft :=
  fun _ hx ↦ by simpa using hx 1

private theorem separatingRight_mul_int : (LinearMap.mul ℤ ℤ).SeparatingRight :=
  fun _ hy ↦ by simpa using hy 1

/-- Non-vanishing witness for `LinearMap.symplecticForm` on `LinearMap.mul ℤ ℤ`. -/
theorem symplecticForm_mul_int_ne_zero :
    symplecticForm (LinearMap.mul ℤ ℤ) (1, 0) (0, 1) = 1 ∧
      symplecticForm (LinearMap.mul ℤ ℤ) (1, 0) (0, 1) ≠ 0 := by simp

/-- Both coordinate axes of `ℤ × ℤ` are Lagrangian under `LinearMap.mul ℤ ℤ`. -/
theorem isSymplecticLagrangian_mul_int_axes :
    IsSymplecticLagrangian (LinearMap.mul ℤ ℤ) (LinearMap.range (LinearMap.inl ℤ ℤ ℤ)) ∧
      IsSymplecticLagrangian (LinearMap.mul ℤ ℤ) (LinearMap.range (LinearMap.inr ℤ ℤ ℤ)) :=
  ⟨(isSymplecticLagrangian_range_inl_iff _).mpr separatingRight_mul_int,
    (isSymplecticLagrangian_range_inr_iff _).mpr separatingLeft_mul_int⟩

/-- On `ℤ × ℤ`, `symplecticFourierEquiv` acts with exact order `4` on `(1, 0)`. -/
theorem symplecticFourierEquiv_int_order_four :
    let J := symplecticFourierEquiv ℤ ℤ ℤ
    J (1, 0) = (0, -1) ∧ J (J (1, 0)) = (-1, 0) ∧
      J (J (J (1, 0))) = (0, 1) ∧ J (J (J (J (1, 0)))) = (1, 0) ∧
      J (1, 0) ≠ (1, 0) ∧ J (J (1, 0)) ≠ (1, 0) := by decide

/-- Positive and negative `[Nontrivial]` witness for `LinearMap.IsSymplecticIsotropic`. -/
theorem exists_nontrivial_isSymplecticIsotropic_and_not :
    ∃ (R M N : Type) (_ : CommRing R) (_ : AddCommGroup M) (_ : Module R M)
      (_ : AddCommGroup N) (_ : Module R N) (_ : Nontrivial R) (_ : Nontrivial M)
      (_ : Nontrivial N) (B : M →ₗ[R] N →ₗ[R] R) (L₁ L₂ : Submodule R (M × N)),
      IsSymplecticIsotropic B L₁ ∧ ¬ IsSymplecticIsotropic B L₂ := by
  refine ⟨ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, LinearMap.mul ℤ ℤ,
    LinearMap.range (LinearMap.inl ℤ ℤ ℤ), ⊤, isSymplecticIsotropic_range_inl _, fun h ↦ ?_⟩
  have h0 := h (show ((1 : ℤ), (0 : ℤ)) ∈ (⊤ : Submodule ℤ (ℤ × ℤ)) from trivial)
    (0, 1) (show ((0 : ℤ), (1 : ℤ)) ∈ (⊤ : Submodule ℤ (ℤ × ℤ)) from trivial)
  simp at h0

/-- Positive and negative `[Nontrivial]` witness for `LinearMap.IsSymplecticLagrangian`. -/
theorem exists_nontrivial_isSymplecticLagrangian_and_not :
    ∃ (R M N : Type) (_ : CommRing R) (_ : AddCommGroup M) (_ : Module R M)
      (_ : AddCommGroup N) (_ : Module R N) (_ : Nontrivial R) (_ : Nontrivial M)
      (_ : Nontrivial N) (B : M →ₗ[R] N →ₗ[R] R) (L₁ L₂ L₃ : Submodule R (M × N)),
      IsSymplecticLagrangian B L₁ ∧ ¬ IsSymplecticLagrangian B L₂ ∧
        ¬ IsSymplecticLagrangian B L₃ := by
  refine ⟨ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, LinearMap.mul ℤ ℤ,
    LinearMap.range (LinearMap.inl ℤ ℤ ℤ), ⊥, ⊤,
    (isSymplecticLagrangian_range_inl_iff _).mpr separatingRight_mul_int, ?_, ?_⟩
  · rw [isSymplecticLagrangian_iff, symplecticOrtho_bot]; exact top_ne_bot
  · intro h
    have h0 := h.isSymplecticIsotropic
      (show ((1 : ℤ), (0 : ℤ)) ∈ (⊤ : Submodule ℤ (ℤ × ℤ)) from trivial)
      (0, 1) (show ((0 : ℤ), (1 : ℤ)) ∈ (⊤ : Submodule ℤ (ℤ × ℤ)) from trivial)
    simp at h0

private def intProdDotBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private theorem separatingRight_intProdDotBilin : intProdDotBilin.SeparatingRight := fun ⟨_, _⟩ hy ↦
  Prod.ext (by simpa [intProdDotBilin] using hy (1, 0)) (by simpa [intProdDotBilin] using hy (0, 1))

private def intProdAsymmMap : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.2, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Graph separation witness on `ℤ × ℤ`: for the dot pairing on `ℤ × ℤ`, `LinearMap.id.graph` is
Lagrangian, while the asymmetric map `(x₁, x₂) ↦ (x₂, 0)` has a non-isotropic graph. -/
theorem exists_nontrivial_symplecticGraph_isotropic_and_not :
    ∃ (B : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ) (f_sym f_asym : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)),
      B.SeparatingRight ∧ IsSymplecticLagrangian B f_sym.graph ∧
        IsSymplecticIsotropic B f_sym.graph ∧ ¬ IsSymplecticIsotropic B f_asym.graph := by
  refine ⟨intProdDotBilin, LinearMap.id, intProdAsymmMap, separatingRight_intProdDotBilin, ?_, ?_,
    ?_⟩
  · rw [isSymplecticLagrangian_graph_iff separatingRight_intProdDotBilin]
    intro _ _; simp only [intProdDotBilin, LinearMap.mk₂_apply, LinearMap.id_apply]; ring
  · rw [isSymplecticIsotropic_graph_iff]
    intro _ _; simp only [intProdDotBilin, LinearMap.mk₂_apply, LinearMap.id_apply]; ring
  · rw [isSymplecticIsotropic_graph_iff]
    intro h; have h0 := h (1, 0) (0, 1); simp [intProdDotBilin, intProdAsymmMap] at h0

end SymplecticWitnesses

end LinearMap

/-! ### Joint Weyl action, affine and double-affine Weyl groups, and Langlands dualities -/

namespace RootPairing

section JointWeylAction

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

private theorem flip_weylGroupFlip_smul (w : P.weylGroup) (x : M) :
    P.flip.weylGroupFlip (P.weylGroupFlip w) • x = w • x :=
  congrArg (fun g : P.weylGroup ↦ g • x) (P.weylGroupFlip_weylGroupFlip w)

/-- The Weyl-group action on `Multiplicative M` via `w • x`. -/
noncomputable def weylWeightAut : P.weylGroup →* MulAut (Multiplicative M) where
  toFun w := AddEquiv.toMultiplicative ((w : P.Aut).weightEquiv).toAddEquiv
  map_one' := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective <| by simp
  map_mul' w₁ w₂ := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective <| by
    exact mul_smul w₁ w₂ (Multiplicative.toAdd x)

theorem weylWeightAut_def (w : P.weylGroup) (x : Multiplicative M) :
    P.weylWeightAut w x = Multiplicative.ofAdd (w • Multiplicative.toAdd x) := (rfl)

@[simp, grind =] theorem toAdd_weylWeightAut_apply (w : P.weylGroup) (x : Multiplicative M) :
    Multiplicative.toAdd (P.weylWeightAut w x) = w • Multiplicative.toAdd x := (rfl)

@[simp, grind =] theorem weylWeightAut_ofAdd (w : P.weylGroup) (x : M) :
    P.weylWeightAut w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (w • x) := (rfl)

/-- The contragredient Weyl-group action on `Multiplicative N` via `P.weylGroupFlip w • y`. -/
noncomputable def weylCoweightAut : P.weylGroup →* MulAut (Multiplicative N) :=
  P.flip.weylWeightAut.comp P.weylGroupFlip.toMonoidHom

theorem weylCoweightAut_def :
    P.weylCoweightAut = P.flip.weylWeightAut.comp P.weylGroupFlip.toMonoidHom := (rfl)

@[simp, grind =] theorem toAdd_weylCoweightAut_apply (w : P.weylGroup) (y : Multiplicative N) :
    Multiplicative.toAdd (P.weylCoweightAut w y) = P.weylGroupFlip w • Multiplicative.toAdd y :=
  (rfl)

@[simp, grind =] theorem weylCoweightAut_ofAdd (w : P.weylGroup) (y : N) :
    P.weylCoweightAut w (Multiplicative.ofAdd y) = Multiplicative.ofAdd (P.weylGroupFlip w • y) :=
  (rfl)

@[simp, grind =] theorem flip_weylCoweightAut_weylGroupFlip (w : P.weylGroup) :
    P.flip.weylCoweightAut (P.weylGroupFlip w) = P.weylWeightAut w :=
  MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective (P.flip_weylGroupFlip_smul w _)

/-- The **joint Weyl linear equivalence** on `M × N`: `(x, y) ↦ (w • x, P.weylGroupFlip w • y)`. -/
noncomputable def weylJointLinearEquiv (w : P.weylGroup) : (M × N) ≃ₗ[R] (M × N) :=
  ((w : P.Aut).weightEquiv).prodCongr ((P.weylGroupFlip w : P.flip.Aut).weightEquiv)

theorem weylJointLinearEquiv_def (w : P.weylGroup) :
    P.weylJointLinearEquiv w =
      ((w : P.Aut).weightEquiv).prodCongr ((P.weylGroupFlip w : P.flip.Aut).weightEquiv) := (rfl)

@[simp, grind =] theorem weylJointLinearEquiv_apply (w : P.weylGroup) (u : M × N) :
    P.weylJointLinearEquiv w u = (w • u.1, P.weylGroupFlip w • u.2) := (rfl)

@[simp, grind =] theorem weylJointLinearEquiv_one :
    P.weylJointLinearEquiv 1 = LinearEquiv.refl R (M × N) := by ext <;> simp

theorem weylJointLinearEquiv_mul (w₁ w₂ : P.weylGroup) (u : M × N) :
    P.weylJointLinearEquiv (w₁ * w₂) u =
      P.weylJointLinearEquiv w₁ (P.weylJointLinearEquiv w₂ u) := by ext <;> simp [mul_smul]

@[simp, grind =] theorem weylJointLinearEquiv_symm (w : P.weylGroup) :
    (P.weylJointLinearEquiv w).symm = P.weylJointLinearEquiv w⁻¹ :=
  LinearEquiv.ext fun u ↦ (P.weylJointLinearEquiv w).injective <| by
    rw [LinearEquiv.apply_symm_apply, ← weylJointLinearEquiv_mul, mul_inv_cancel,
      weylJointLinearEquiv_one, LinearEquiv.refl_apply]

/-- The joint Weyl-group action on `Multiplicative (M × N)` induced by `weylJointLinearEquiv`. -/
noncomputable def weylJointAut : P.weylGroup →* MulAut (Multiplicative (M × N)) where
  toFun w := AddEquiv.toMultiplicative (P.weylJointLinearEquiv w).toAddEquiv
  map_one' := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective <| by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective <|
    weylJointLinearEquiv_mul P _ _ _

theorem weylJointAut_def (w : P.weylGroup) (u : Multiplicative (M × N)) :
    P.weylJointAut w u = Multiplicative.ofAdd (P.weylJointLinearEquiv w (Multiplicative.toAdd u)) :=
  (rfl)

@[simp, grind =] theorem toAdd_weylJointAut_apply (w : P.weylGroup) (u : Multiplicative (M × N)) :
    Multiplicative.toAdd (P.weylJointAut w u) = P.weylJointLinearEquiv w (Multiplicative.toAdd u) :=
  (rfl)

@[simp, grind =] theorem weylJointAut_ofAdd (w : P.weylGroup) (u : M × N) :
    P.weylJointAut w (Multiplicative.ofAdd u) =
      Multiplicative.ofAdd (P.weylJointLinearEquiv w u) := (rfl)

/-- **Symplectic invariance of the joint Weyl action**: every `w ∈ P.weylGroup` preserves
`LinearMap.symplecticForm P.toLinearMap` on `M × N`. -/
theorem symplecticForm_weylJointLinearEquiv (w : P.weylGroup) (u v : M × N) :
    LinearMap.symplecticForm P.toLinearMap
        (P.weylJointLinearEquiv w u) (P.weylJointLinearEquiv w v) =
      LinearMap.symplecticForm P.toLinearMap u v := by
  simp only [LinearMap.symplecticForm_apply, weylJointLinearEquiv_apply,
    P.toLinearMap_smul_weylGroupFlip]

/-- The joint Weyl action commutes with `LinearMap.symplecticOrtho P.toLinearMap`. -/
theorem symplecticOrtho_map_weylJointLinearEquiv (w : P.weylGroup) (L : Submodule R (M × N)) :
    LinearMap.symplecticOrtho P.toLinearMap
        (L.map (P.weylJointLinearEquiv w : (M × N) →ₗ[R] (M × N))) =
      (LinearMap.symplecticOrtho P.toLinearMap L).map
        (P.weylJointLinearEquiv w : (M × N) →ₗ[R] (M × N)) := by
  ext y; obtain ⟨u, rfl⟩ := (P.weylJointLinearEquiv w).surjective y
  simp only [LinearMap.mem_symplecticOrtho_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    symplecticForm_weylJointLinearEquiv, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

/-- The joint Weyl action preserves and reflects `LinearMap.IsSymplecticLagrangian`. -/
theorem isSymplecticLagrangian_map_weylJointLinearEquiv_iff (w : P.weylGroup)
    (L : Submodule R (M × N)) :
    LinearMap.IsSymplecticLagrangian P.toLinearMap
        (L.map (P.weylJointLinearEquiv w : (M × N) →ₗ[R] (M × N))) ↔
      LinearMap.IsSymplecticLagrangian P.toLinearMap L := by
  rw [LinearMap.isSymplecticLagrangian_iff, LinearMap.isSymplecticLagrangian_iff,
    symplecticOrtho_map_weylJointLinearEquiv,
    (Submodule.map_injective_of_injective (P.weylJointLinearEquiv w).injective).eq_iff]

/-- **Fourier equivariance of the joint Weyl action**: `LinearMap.symplecticFourierEquiv`
intertwines `P.weylJointLinearEquiv w` with `P.flip.weylJointLinearEquiv (P.weylGroupFlip w)`. -/
theorem symplecticFourierEquiv_weylJointLinearEquiv (w : P.weylGroup) (u : M × N) :
    LinearMap.symplecticFourierEquiv R M N (P.weylJointLinearEquiv w u) =
      P.flip.weylJointLinearEquiv (P.weylGroupFlip w)
        (LinearMap.symplecticFourierEquiv R M N u) := by
  refine Prod.ext rfl ?_
  change -(w • u.1) = P.flip.weylGroupFlip (P.weylGroupFlip w) • (-u.1)
  rw [P.flip_weylGroupFlip_smul w (-u.1), smul_neg]

/-- **Swap equivariance of the joint Weyl action**: `LinearEquiv.prodComm` intertwines
`P.weylJointLinearEquiv w` with `P.flip.weylJointLinearEquiv (P.weylGroupFlip w)`. -/
theorem prodComm_weylJointLinearEquiv (w : P.weylGroup) (u : M × N) :
    LinearEquiv.prodComm R M N (P.weylJointLinearEquiv w u) =
      P.flip.weylJointLinearEquiv (P.weylGroupFlip w) (LinearEquiv.prodComm R M N u) :=
  Prod.ext rfl (P.flip_weylGroupFlip_smul w u.1).symm

end JointWeylAction

/-! ### Affine and double-affine Weyl groups via `SemidirectProduct` -/

section AffineAndDoubleAffine

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The **weight-lattice affine Weyl group** `M ⋊ W(P)` via `SemidirectProduct`.
Named `weightAffineWeylGroup` to distinguish it from `TauCeti`'s unextended affine reflection
subgroup `RootPairing.affineWeylGroup : Subgroup (N ≃ᵃ[R] N)`. -/
abbrev weightAffineWeylGroup : Type _ := Multiplicative M ⋊[P.weylWeightAut] P.weylGroup

/-- The **coweight-lattice (dual) affine Weyl group** `N ⋊ W(P)` via `SemidirectProduct`. -/
abbrev dualAffineWeylGroup : Type _ := Multiplicative N ⋊[P.weylCoweightAut] P.weylGroup

/-- The **double-affine Weyl group** `(M × N) ⋊ W(P)` via `SemidirectProduct`. -/
abbrev doubleAffineWeylGroup : Type _ := Multiplicative (M × N) ⋊[P.weylJointAut] P.weylGroup

/-- Canonical inclusion `P.weylGroup →* P.weightAffineWeylGroup`. -/
noncomputable def weylToWeightAffine : P.weylGroup →* P.weightAffineWeylGroup :=
  SemidirectProduct.inr

/-- Canonical projection `P.doubleAffineWeylGroup →* P.weylGroup`. -/
noncomputable def doubleAffineToWeyl : P.doubleAffineWeylGroup →* P.weylGroup :=
  SemidirectProduct.rightHom

/-- Canonical embedding `P.weightAffineWeylGroup →* P.doubleAffineWeylGroup`. -/
noncomputable def weightAffineToDoubleAffine :
    P.weightAffineWeylGroup →* P.doubleAffineWeylGroup :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative (AddMonoidHom.inl M N))
    (MonoidHom.id P.weylGroup) fun w ↦ MonoidHom.ext fun _ ↦ Multiplicative.toAdd.injective <|
      Prod.ext rfl (by change (0 : N) = P.weylGroupFlip w • (0 : N); rw [smul_zero])

/-- Canonical embedding `P.dualAffineWeylGroup →* P.doubleAffineWeylGroup`. -/
noncomputable def dualAffineToDoubleAffine :
    P.dualAffineWeylGroup →* P.doubleAffineWeylGroup :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M N))
    (MonoidHom.id P.weylGroup) fun w ↦ MonoidHom.ext fun _ ↦ Multiplicative.toAdd.injective <|
      Prod.ext (by change (0 : M) = w • (0 : M); rw [smul_zero]) rfl

/-- Canonical projection `P.doubleAffineWeylGroup →* P.weightAffineWeylGroup`. -/
noncomputable def doubleAffineToWeightAffine :
    P.doubleAffineWeylGroup →* P.weightAffineWeylGroup :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative (AddMonoidHom.fst M N))
    (MonoidHom.id P.weylGroup) fun _ ↦ MonoidHom.ext fun _ ↦ rfl

/-- Canonical projection `P.doubleAffineWeylGroup →* P.dualAffineWeylGroup`. -/
noncomputable def doubleAffineToDualAffine :
    P.doubleAffineWeylGroup →* P.dualAffineWeylGroup :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative (AddMonoidHom.snd M N))
    (MonoidHom.id P.weylGroup) fun _ ↦ MonoidHom.ext fun _ ↦ rfl

@[simp, grind =] theorem toAdd_left_weightAffineToDoubleAffine (g : P.weightAffineWeylGroup) :
    Multiplicative.toAdd (P.weightAffineToDoubleAffine g).left =
      (Multiplicative.toAdd g.left, 0) := (rfl)

@[simp, grind =] theorem right_weightAffineToDoubleAffine (g : P.weightAffineWeylGroup) :
    (P.weightAffineToDoubleAffine g).right = g.right := (rfl)

@[simp, grind =] theorem toAdd_left_dualAffineToDoubleAffine (g : P.dualAffineWeylGroup) :
    Multiplicative.toAdd (P.dualAffineToDoubleAffine g).left =
      (0, Multiplicative.toAdd g.left) := (rfl)

@[simp, grind =] theorem right_dualAffineToDoubleAffine (g : P.dualAffineWeylGroup) :
    (P.dualAffineToDoubleAffine g).right = g.right := (rfl)

@[simp, grind =] theorem toAdd_left_doubleAffineToWeightAffine (g : P.doubleAffineWeylGroup) :
    Multiplicative.toAdd (P.doubleAffineToWeightAffine g).left = (Multiplicative.toAdd g.left).1 :=
  (rfl)

@[simp, grind =] theorem right_doubleAffineToWeightAffine (g : P.doubleAffineWeylGroup) :
    (P.doubleAffineToWeightAffine g).right = g.right := (rfl)

@[simp, grind =] theorem toAdd_left_doubleAffineToDualAffine (g : P.doubleAffineWeylGroup) :
    Multiplicative.toAdd (P.doubleAffineToDualAffine g).left = (Multiplicative.toAdd g.left).2 :=
  (rfl)

@[simp, grind =] theorem right_doubleAffineToDualAffine (g : P.doubleAffineWeylGroup) :
    (P.doubleAffineToDualAffine g).right = g.right := (rfl)

@[simp, grind =] theorem doubleAffineToWeyl_apply (g : P.doubleAffineWeylGroup) :
    P.doubleAffineToWeyl g = g.right := (rfl)

@[simp, grind =] theorem rightHom_comp_weylToWeightAffine :
    SemidirectProduct.rightHom.comp P.weylToWeightAffine = MonoidHom.id P.weylGroup :=
  MonoidHom.ext fun _ ↦ rfl

@[simp, grind =] theorem doubleAffineToWeyl_comp_weylToDouble :
    P.doubleAffineToWeyl.comp (P.weightAffineToDoubleAffine.comp P.weylToWeightAffine) =
      MonoidHom.id P.weylGroup := MonoidHom.ext fun _ ↦ rfl

@[simp, grind =] theorem doubleAffineToWeightAffine_comp_weightAffineToDoubleAffine :
    P.doubleAffineToWeightAffine.comp P.weightAffineToDoubleAffine =
      MonoidHom.id P.weightAffineWeylGroup := MonoidHom.ext fun _ ↦ SemidirectProduct.ext rfl rfl

@[simp, grind =] theorem doubleAffineToDualAffine_comp_dualAffineToDoubleAffine :
    P.doubleAffineToDualAffine.comp P.dualAffineToDoubleAffine =
      MonoidHom.id P.dualAffineWeylGroup := MonoidHom.ext fun _ ↦ SemidirectProduct.ext rfl rfl

theorem weightAffineToDoubleAffine_injective : Function.Injective P.weightAffineToDoubleAffine :=
  Function.HasLeftInverse.injective ⟨P.doubleAffineToWeightAffine,
    DFunLike.congr_fun P.doubleAffineToWeightAffine_comp_weightAffineToDoubleAffine⟩

theorem dualAffineToDoubleAffine_injective : Function.Injective P.dualAffineToDoubleAffine :=
  Function.HasLeftInverse.injective ⟨P.doubleAffineToDualAffine,
    DFunLike.congr_fun P.doubleAffineToDualAffine_comp_dualAffineToDoubleAffine⟩

theorem doubleAffineToWeightAffine_surjective :
    Function.Surjective P.doubleAffineToWeightAffine :=
  Function.HasRightInverse.surjective ⟨P.weightAffineToDoubleAffine,
    DFunLike.congr_fun P.doubleAffineToWeightAffine_comp_weightAffineToDoubleAffine⟩

theorem doubleAffineToDualAffine_surjective : Function.Surjective P.doubleAffineToDualAffine :=
  Function.HasRightInverse.surjective ⟨P.dualAffineToDoubleAffine,
    DFunLike.congr_fun P.doubleAffineToDualAffine_comp_dualAffineToDoubleAffine⟩

/-- **Affine Weyl Langlands flip**: contragredient duality identifies the weight-lattice affine
Weyl group of `P` with the dual (coweight) affine Weyl group of `P.flip`. -/
noncomputable def affineWeylFlip : P.weightAffineWeylGroup ≃* P.flip.dualAffineWeylGroup :=
  SemidirectProduct.congr (MulEquiv.refl (Multiplicative M)) P.weylGroupFlip fun w ↦
    MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective (P.flip_weylGroupFlip_smul w _).symm

/-- **Dual affine Weyl Langlands flip**: identifies `P.dualAffineWeylGroup` with
`P.flip.weightAffineWeylGroup`. -/
noncomputable def dualAffineWeylFlip : P.dualAffineWeylGroup ≃* P.flip.weightAffineWeylGroup :=
  SemidirectProduct.congr (MulEquiv.refl (Multiplicative N)) P.weylGroupFlip fun _ ↦
    MulEquiv.ext fun _ ↦ rfl

@[simp, grind =] theorem affineWeylFlip_left (g : P.weightAffineWeylGroup) :
    (P.affineWeylFlip g).left = g.left := (rfl)

@[simp, grind =] theorem affineWeylFlip_right (g : P.weightAffineWeylGroup) :
    (P.affineWeylFlip g).right = P.weylGroupFlip g.right := (rfl)

@[simp, grind =] theorem dualAffineWeylFlip_left (g : P.dualAffineWeylGroup) :
    (P.dualAffineWeylFlip g).left = g.left := (rfl)

@[simp, grind =] theorem dualAffineWeylFlip_right (g : P.dualAffineWeylGroup) :
    (P.dualAffineWeylFlip g).right = P.weylGroupFlip g.right := (rfl)

@[grind =] theorem dualAffineWeylFlip_affineWeylFlip (g : P.weightAffineWeylGroup) :
    P.flip.dualAffineWeylFlip (P.affineWeylFlip g) = g :=
  SemidirectProduct.ext rfl (P.weylGroupFlip_weylGroupFlip g.right)

@[grind =] theorem affineWeylFlip_dualAffineWeylFlip (g : P.dualAffineWeylGroup) :
    P.flip.affineWeylFlip (P.dualAffineWeylFlip g) = g :=
  SemidirectProduct.ext rfl (P.weylGroupFlip_weylGroupFlip g.right)

/-- **Double-affine Weyl Langlands flip (involutive)**: swaps weight and coweight translations
`(x, y) ↦ (y, x)` and applies `P.weylGroupFlip` on the Weyl factor. -/
noncomputable def doubleAffineWeylFlip :
    P.doubleAffineWeylGroup ≃* P.flip.doubleAffineWeylGroup :=
  SemidirectProduct.congr (AddEquiv.toMultiplicative (LinearEquiv.prodComm R M N).toAddEquiv)
    P.weylGroupFlip fun w ↦ MulEquiv.ext fun u ↦ Multiplicative.toAdd.injective <|
      P.prodComm_weylJointLinearEquiv w (Multiplicative.toAdd u)

@[simp, grind =] theorem toAdd_left_doubleAffineWeylFlip (g : P.doubleAffineWeylGroup) :
    Multiplicative.toAdd (P.doubleAffineWeylFlip g).left = (Multiplicative.toAdd g.left).swap :=
  (rfl)

@[simp, grind =] theorem right_doubleAffineWeylFlip (g : P.doubleAffineWeylGroup) :
    (P.doubleAffineWeylFlip g).right = P.weylGroupFlip g.right := (rfl)

/-- Applying `RootPairing.doubleAffineWeylFlip` twice returns the original element. -/
@[grind =] theorem doubleAffineWeylFlip_doubleAffineWeylFlip (g : P.doubleAffineWeylGroup) :
    P.flip.doubleAffineWeylFlip (P.doubleAffineWeylFlip g) = g :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective <| Prod.ext rfl rfl)
    (P.weylGroupFlip_weylGroupFlip g.right)

/-- The inverse of `P.doubleAffineWeylFlip` is `P.flip.doubleAffineWeylFlip`. -/
theorem doubleAffineWeylFlip_symm : P.doubleAffineWeylFlip.symm = P.flip.doubleAffineWeylFlip :=
  MulEquiv.ext fun g ↦ (P.doubleAffineWeylFlip.symm_apply_eq).mpr
    (doubleAffineWeylFlip_doubleAffineWeylFlip P.flip g).symm

/-- `doubleAffineWeylFlip` intertwines `weightAffineToDoubleAffine` with
`P.flip.dualAffineToDoubleAffine` along `affineWeylFlip`. -/
theorem doubleAffineWeylFlip_weightAffineToDoubleAffine (g : P.weightAffineWeylGroup) :
    P.doubleAffineWeylFlip (P.weightAffineToDoubleAffine g) =
      P.flip.dualAffineToDoubleAffine (P.affineWeylFlip g) :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective <| Prod.ext rfl rfl) rfl

/-- `doubleAffineWeylFlip` intertwines `dualAffineToDoubleAffine` with
`P.flip.weightAffineToDoubleAffine` along `dualAffineWeylFlip`. -/
theorem doubleAffineWeylFlip_dualAffineToDoubleAffine (g : P.dualAffineWeylGroup) :
    P.doubleAffineWeylFlip (P.dualAffineToDoubleAffine g) =
      P.flip.weightAffineToDoubleAffine (P.dualAffineWeylFlip g) :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective <| Prod.ext rfl rfl) rfl

/-- **Double-affine Weyl symplectic Fourier flip (order 4)**: applies `(x, y) ↦ (y, -x)` on
`M × N` and `P.weylGroupFlip` on the Weyl factor. -/
noncomputable def doubleAffineWeylFourierFlip :
    P.doubleAffineWeylGroup ≃* P.flip.doubleAffineWeylGroup :=
  SemidirectProduct.congr
    (AddEquiv.toMultiplicative (LinearMap.symplecticFourierEquiv R M N).toAddEquiv)
    P.weylGroupFlip fun w ↦ MulEquiv.ext fun u ↦ Multiplicative.toAdd.injective <|
      P.symplecticFourierEquiv_weylJointLinearEquiv w (Multiplicative.toAdd u)

@[simp, grind =] theorem toAdd_left_doubleAffineWeylFourierFlip (g : P.doubleAffineWeylGroup) :
    Multiplicative.toAdd (P.doubleAffineWeylFourierFlip g).left =
      ((Multiplicative.toAdd g.left).2, -(Multiplicative.toAdd g.left).1) := (rfl)

@[simp, grind =] theorem right_doubleAffineWeylFourierFlip (g : P.doubleAffineWeylGroup) :
    (P.doubleAffineWeylFourierFlip g).right = P.weylGroupFlip g.right := (rfl)

/-- Applying `doubleAffineWeylFourierFlip` twice negates the `M × N` translation component (i.e.,
inverts `g.left` in `Multiplicative (M × N)`) while fixing `g.right`. -/
theorem doubleAffineWeylFourierFlip_twice (g : P.doubleAffineWeylGroup) :
    P.flip.doubleAffineWeylFourierFlip (P.doubleAffineWeylFourierFlip g) = ⟨g.left⁻¹, g.right⟩ :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective <| by
    rw [toAdd_inv]; exact Prod.ext rfl rfl) (P.weylGroupFlip_weylGroupFlip g.right)

/-- Applying `doubleAffineWeylFourierFlip` four times returns the original element. -/
theorem doubleAffineWeylFourierFlip_four (g : P.doubleAffineWeylGroup) :
    P.flip.doubleAffineWeylFourierFlip (P.doubleAffineWeylFourierFlip
      (P.flip.doubleAffineWeylFourierFlip (P.doubleAffineWeylFourierFlip g))) = g := by
  let f : P.doubleAffineWeylGroup → P.doubleAffineWeylGroup :=
    fun x ↦ P.flip.doubleAffineWeylFourierFlip (P.doubleAffineWeylFourierFlip x)
  have hf : ∀ x, f x = ⟨x.left⁻¹, x.right⟩ := P.doubleAffineWeylFourierFlip_twice
  change f (f g) = g
  rw [hf g, hf ⟨g.left⁻¹, g.right⟩, inv_inv]

/-- `doubleAffineWeylFourierFlip` intertwines `doubleAffineToWeyl` with `P.weylGroupFlip`. -/
theorem doubleAffineToWeyl_doubleAffineWeylFourierFlip (g : P.doubleAffineWeylGroup) :
    P.flip.doubleAffineToWeyl (P.doubleAffineWeylFourierFlip g) =
      P.weylGroupFlip (P.doubleAffineToWeyl g) := (rfl)

end AffineAndDoubleAffine

/-! ### Joint Weyl-orbit quotient -/

section JointWeylQuotient

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The joint Weyl-orbit equivalence relation on `M × N`: `u ≈ v` iff there exists
`w : P.weylGroup` such that `P.weylJointLinearEquiv w u = v`. -/
noncomputable def jointWeylSetoid : Setoid (M × N) where
  r u v := ∃ w : P.weylGroup, P.weylJointLinearEquiv w u = v
  iseqv :=
    { refl _ := ⟨1, by simp⟩
      symm := fun ⟨w, hw⟩ ↦ ⟨w⁻¹, by
        rw [← hw, ← weylJointLinearEquiv_mul, inv_mul_cancel, weylJointLinearEquiv_one,
          LinearEquiv.refl_apply]⟩
      trans := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₂ * w₁, by rw [weylJointLinearEquiv_mul, hw₁, hw₂]⟩ }

theorem jointWeylSetoid_r_iff (u v : M × N) :
    (jointWeylSetoid P).r u v ↔ ∃ w : P.weylGroup, P.weylJointLinearEquiv w u = v := Iff.rfl

/-- **The joint Weyl-orbit quotient** `(M × N) / W(P)` under `P.weylJointLinearEquiv`. -/
def JointWeylQuotient : Type _ := Quotient (jointWeylSetoid P)

namespace JointWeylQuotient

/-- Quotient projection `M × N → JointWeylQuotient P`. -/
noncomputable def mk (u : M × N) : JointWeylQuotient P := Quotient.mk (jointWeylSetoid P) u

/-- Basepoint `0 : M × N` in `JointWeylQuotient P`. -/
noncomputable instance instInhabited : Inhabited (JointWeylQuotient P) := ⟨mk P 0⟩

@[simp, grind =] theorem mk_eq_mk_iff {u v : M × N} :
    mk P u = mk P v ↔ ∃ w : P.weylGroup, P.weylJointLinearEquiv w u = v := Quotient.eq

@[grind =] theorem mk_weylJointLinearEquiv (w : P.weylGroup) (u : M × N) :
    mk P (P.weylJointLinearEquiv w u) = mk P u :=
  (mk_eq_mk_iff P).mpr ⟨w⁻¹, by
    rw [← weylJointLinearEquiv_mul, inv_mul_cancel, weylJointLinearEquiv_one,
      LinearEquiv.refl_apply]⟩

/-- Quotient induction principle for `RootPairing.JointWeylQuotient P`. -/
@[elab_as_elim] theorem ind {motive : JointWeylQuotient P → Prop}
    (h : ∀ u : M × N, motive (mk P u)) (q : JointWeylQuotient P) : motive q := Quotient.ind h q

theorem surjective_mk : Function.Surjective (mk P) := Quotient.mk_surjective

/-- The Weyl-invariant bilinear pairing `P.toLinearMap` descended to `JointWeylQuotient P → R`. -/
noncomputable def pairing : JointWeylQuotient P → R :=
  Quotient.lift (s := jointWeylSetoid P) (fun u ↦ P.toLinearMap u.1 u.2) fun _ _ ⟨w, hw⟩ ↦ by
    rw [← hw, weylJointLinearEquiv_apply, P.toLinearMap_smul_weylGroupFlip]

@[simp, grind =] theorem pairing_mk (u : M × N) : pairing P (mk P u) = P.toLinearMap u.1 u.2 :=
  (rfl)

end JointWeylQuotient

/-- **Langlands swap bijection on joint Weyl orbits**: sends `[(x, y)] ↦ [(y, x)]`. -/
noncomputable def jointWeylQuotientFlip : JointWeylQuotient P ≃ JointWeylQuotient P.flip where
  toFun := Quotient.lift (s := jointWeylSetoid P)
    (fun u ↦ JointWeylQuotient.mk P.flip (LinearEquiv.prodComm R M N u)) fun u v ⟨w, hw⟩ ↦
      (JointWeylQuotient.mk_eq_mk_iff P.flip).mpr ⟨P.weylGroupFlip w, by
        rw [← P.prodComm_weylJointLinearEquiv w u, hw]⟩
  invFun := Quotient.lift (s := jointWeylSetoid P.flip)
    (fun v ↦ JointWeylQuotient.mk P (LinearEquiv.prodComm R N M v)) fun u v ⟨w, hw⟩ ↦
      (JointWeylQuotient.mk_eq_mk_iff P).mpr ⟨P.weylGroupFlip.symm w, by
        apply (LinearEquiv.prodComm R M N).injective
        rw [P.prodComm_weylJointLinearEquiv, MulEquiv.apply_symm_apply]; simpa using hw⟩
  left_inv := Quotient.ind fun u ↦ by
    change JointWeylQuotient.mk P u.swap.swap = JointWeylQuotient.mk P u; simp
  right_inv := Quotient.ind fun v ↦ by
    change JointWeylQuotient.mk P.flip v.swap.swap = JointWeylQuotient.mk P.flip v; simp

@[simp, grind =] theorem jointWeylQuotientFlip_mk (u : M × N) :
    P.jointWeylQuotientFlip (JointWeylQuotient.mk P u) =
      JointWeylQuotient.mk P.flip u.swap := (rfl)

@[grind =] theorem jointWeylQuotientFlip_jointWeylQuotientFlip :
    ∀ q : JointWeylQuotient P, P.flip.jointWeylQuotientFlip (P.jointWeylQuotientFlip q) = q :=
  JointWeylQuotient.ind P fun u ↦ by
    change JointWeylQuotient.mk P u.swap.swap = JointWeylQuotient.mk P u; simp

theorem jointWeylQuotientFlip_symm :
    P.jointWeylQuotientFlip.symm = P.flip.jointWeylQuotientFlip :=
  _root_.Equiv.ext <| JointWeylQuotient.ind P.flip fun _ ↦ rfl

@[simp, grind =] theorem pairing_jointWeylQuotientFlip :
    ∀ q : JointWeylQuotient P,
      JointWeylQuotient.pairing P.flip (P.jointWeylQuotientFlip q) =
        JointWeylQuotient.pairing P q := JointWeylQuotient.ind P fun _ ↦ rfl

/-- **Langlands Fourier bijection on joint Weyl orbits (order 4)**: `[(x, y)] ↦ [(y, -x)]`. -/
noncomputable def jointWeylQuotientFourierFlip :
    JointWeylQuotient P ≃ JointWeylQuotient P.flip where
  toFun := Quotient.lift (s := jointWeylSetoid P)
    (fun u ↦ JointWeylQuotient.mk P.flip (LinearMap.symplecticFourierEquiv R M N u))
    fun u v ⟨w, hw⟩ ↦ (JointWeylQuotient.mk_eq_mk_iff P.flip).mpr ⟨P.weylGroupFlip w, by
      rw [← P.symplecticFourierEquiv_weylJointLinearEquiv w u, hw]⟩
  invFun := Quotient.lift (s := jointWeylSetoid P.flip)
    (fun v ↦ JointWeylQuotient.mk P ((LinearMap.symplecticFourierEquiv R M N).symm v))
    fun u v ⟨w, hw⟩ ↦ (JointWeylQuotient.mk_eq_mk_iff P).mpr ⟨P.weylGroupFlip.symm w, by
      apply (LinearMap.symplecticFourierEquiv R M N).injective
      rw [P.symplecticFourierEquiv_weylJointLinearEquiv, MulEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hw]⟩
  left_inv := Quotient.ind fun u ↦ by
    change JointWeylQuotient.mk P ((LinearMap.symplecticFourierEquiv R M N).symm
      (LinearMap.symplecticFourierEquiv R M N u)) = JointWeylQuotient.mk P u
    rw [LinearEquiv.symm_apply_apply]
  right_inv := Quotient.ind fun v ↦ by
    change JointWeylQuotient.mk P.flip (LinearMap.symplecticFourierEquiv R M N
      ((LinearMap.symplecticFourierEquiv R M N).symm v)) = JointWeylQuotient.mk P.flip v
    rw [LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem jointWeylQuotientFourierFlip_mk (u : M × N) :
    P.jointWeylQuotientFourierFlip (JointWeylQuotient.mk P u) =
      JointWeylQuotient.mk P.flip (u.2, -u.1) := (rfl)

theorem jointWeylQuotientFourierFlip_twice_mk (u : M × N) :
    P.flip.jointWeylQuotientFourierFlip
        (P.jointWeylQuotientFourierFlip (JointWeylQuotient.mk P u)) =
      JointWeylQuotient.mk P (-u) := (rfl)

theorem jointWeylQuotientFourierFlip_four :
    ∀ q : JointWeylQuotient P,
      P.flip.jointWeylQuotientFourierFlip (P.jointWeylQuotientFourierFlip
        (P.flip.jointWeylQuotientFourierFlip (P.jointWeylQuotientFourierFlip q))) = q :=
  JointWeylQuotient.ind P fun u ↦ by
    change JointWeylQuotient.mk P (- -u.1, - -u.2) = JointWeylQuotient.mk P u; simp

@[simp, grind =] theorem pairing_jointWeylQuotientFourierFlip :
    ∀ q : JointWeylQuotient P,
      JointWeylQuotient.pairing P.flip (P.jointWeylQuotientFourierFlip q) =
        -JointWeylQuotient.pairing P q :=
  JointWeylQuotient.ind P fun u ↦ by
    change P.flip.toLinearMap u.2 (-u.1) = -P.toLinearMap u.1 u.2
    simp [RootPairing.flip_toLinearMap]

end JointWeylQuotient

/-! ### Nontrivial `GL₂` double-affine Weyl witness -/

section DoubleAffineWitnesses

/-- Nontrivial `RootPairing` witness on `TauCeti.SplitTorus.coordinateRootDatum (Fin 2)` (`GL₂`):
`P.doubleAffineWeylGroup` is nonabelian, carries `g ≠ 1` whose images under `doubleAffineWeylFlip`
and `doubleAffineWeylFourierFlip` are nontrivial and distinct (with Fourier flip strictly not
involutive on `g`), and `JointWeylQuotient P` carries an orbit `q` moved distinctly by swap vs
Fourier flip (separated by `JointWeylQuotient.pairing`). -/
theorem exists_nontrivial_doubleAffineWeylGroup_flips :
    ∃ (ι M N : Type) (_ : AddCommGroup M) (_ : Module ℤ M)
      (_ : AddCommGroup N) (_ : Module ℤ N)
      (P : RootPairing ι ℤ M N) (g : P.doubleAffineWeylGroup) (q : JointWeylQuotient P),
      (∃ a b : P.doubleAffineWeylGroup, a * b ≠ b * a) ∧
      g ≠ 1 ∧ P.doubleAffineWeylFlip g ≠ 1 ∧ P.doubleAffineWeylFourierFlip g ≠ 1 ∧
      P.doubleAffineWeylFlip g ≠ P.doubleAffineWeylFourierFlip g ∧
      P.flip.doubleAffineWeylFourierFlip (P.doubleAffineWeylFourierFlip g) ≠ g ∧
      P.jointWeylQuotientFlip q ≠ P.jointWeylQuotientFourierFlip q := by
  let P := TauCeti.SplitTorus.coordinateRootDatum (Fin 2)
  let p₀ : TauCeti.SplitTorus.CoordinateRootIndex (Fin 2) := ⟨(0, 1), by decide⟩
  let s : P.weylGroup := weylGroup.ofIdx P p₀
  let x₀ : Fin 2 →₀ ℤ := Finsupp.single 0 1
  let y₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let g : P.doubleAffineWeylGroup := ⟨Multiplicative.ofAdd (x₀, 0), s⟩
  let q : JointWeylQuotient P := JointWeylQuotient.mk P (x₀, y₀)
  have hs_eq :
      s = TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup (_root_.Equiv.swap (0 : Fin 2) 1) :=
    (TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup_swap (0 : Fin 2) 1 (by decide)).symm
  have hs_ne : s ≠ 1 := fun h ↦ by
    have hswap : (TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup (σ := Fin 2)).symm s = 1 := by
      rw [h, map_one]
    rw [TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup_symm_ofIdx] at hswap
    exact absurd (congrArg (fun e : _root_.Equiv.Perm (Fin 2) ↦ e 0) hswap) (by decide)
  have hsx₀ : s • x₀ ≠ x₀ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) h
    rw [hs_eq, TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup_smul_apply] at h0
    have hswap0 : (_root_.Equiv.swap (0 : Fin 2) 1).symm 0 = 1 := by decide
    rw [hswap0] at h0; simp [x₀] at h0
  have hx₀_ne_neg : x₀ ≠ -x₀ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) h; simp [x₀] at h0
  refine ⟨TauCeti.SplitTorus.CoordinateRootIndex (Fin 2), Fin 2 →₀ ℤ, Fin 2 → ℤ,
    inferInstance, inferInstance, inferInstance, inferInstance, P, g, q,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (x₀, 0)),
      SemidirectProduct.inr s, fun h ↦ hsx₀ ?_⟩
    have hl := congrArg (fun z : P.doubleAffineWeylGroup ↦ (Multiplicative.toAdd z.left).1) h
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one,
      mul_one, one_mul, toAdd_ofAdd, toAdd_weylJointAut_apply, weylJointLinearEquiv_apply] at hl
    exact hl.symm
  · exact fun hg ↦ hs_ne (congrArg SemidirectProduct.right hg)
  · exact fun h ↦ hs_ne (P.weylGroupFlip.injective
      ((congrArg SemidirectProduct.right h).trans (map_one P.weylGroupFlip).symm))
  · exact fun h ↦ hs_ne (P.weylGroupFlip.injective
      ((congrArg SemidirectProduct.right h).trans (map_one P.weylGroupFlip).symm))
  · intro h
    have hl := congrArg (fun z : P.flip.doubleAffineWeylGroup ↦ (Multiplicative.toAdd z.left).2) h
    simp only [toAdd_left_doubleAffineWeylFlip, toAdd_left_doubleAffineWeylFourierFlip,
      Prod.snd_swap, toAdd_ofAdd, g] at hl
    exact hx₀_ne_neg hl
  · intro h
    rw [P.doubleAffineWeylFourierFlip_twice g] at h
    have hl := congrArg (fun z : P.doubleAffineWeylGroup ↦ (Multiplicative.toAdd z.left).1) h
    simp only [toAdd_inv, toAdd_ofAdd, Prod.fst_neg, g] at hl
    exact hx₀_ne_neg hl.symm
  · intro h
    have hp := congrArg (JointWeylQuotient.pairing P.flip) h
    rw [pairing_jointWeylQuotientFlip, pairing_jointWeylQuotientFourierFlip] at hp
    have hval : JointWeylQuotient.pairing P q = 1 := by
      change P.toLinearMap x₀ y₀ = 1
      simp [P, x₀, y₀, TauCeti.SplitTorus.coordinateRootDatum_toLinearMap,
        TauCeti.SplitTorus.dotPairing_apply]
    rw [hval] at hp; omega

end DoubleAffineWitnesses

end RootPairing
