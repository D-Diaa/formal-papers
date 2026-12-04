module

public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineCoxeter

/-!
# Parabolic Affine Weyl Coset Representatives, Chamber Criteria, and Coroot-Lattice Bijection

Let `P : RootPairing ι R M N` be a finite reduced crystallographic irreducible root pairing over an
Archimedean linearly ordered field `R` with base `b : P.Base`, open fundamental alcove
`RootPairing.fundamentalAlcove P b`, flipped open dominant chamber
`RootPairing.openDominantChamber P.flip b.flip`, finite Weyl group `P.weylGroup`, coroot lattice
`P.corootSpan ℤ`, and affine Weyl group `P.affineWeylGroup` endowed with the Coxeter system
`RootPairing.AffineCoxeter.affineCoxeterSystem P b` on `Option b.support`.

This module develops the structural foundations of parabolic affine Weyl combinatorics and
Peterson–Lam–Shimozono coset representatives:

1. **Covariant coweight action and affine point-stabilizer decomposition `w t_λ`**:
   `RootPairing.coweightAct`, `RootPairing.weylToAffine`, `RootPairing.corootTrans`,
   `RootPairing.weylPointTrans`, and the bijection `RootPairing.weylPointTransEquiv :
   P.weylGroup × P.corootSpan ℤ ≃ P.affineWeylGroup`.
2. **Levi coroot sublattice, parabolic root-pairing condition `C_J(w, λ)`, Lam–Shimozono parabolic
   affine set `(W^J)_af`, and parabolic coweights**: `RootPairing.Base.leviCorootSpan`, quotient
   coset invariance `RootPairing.Base.coweightAct_inv_coweightAct_sub_mem_leviCorootSpan`,
   `RootPairing.Base.IsParabolicRootCondition`, `RootPairing.Base.IsParabolicAffine`, equivalence
   `RootPairing.Base.isParabolicRootCondition_iff_isParabolicAffine`, and
   `RootPairing.Base.IsParabolicCoweight`.
3. **Grassmannian minimal coset representatives `W_af⁻`, open dominant chamber criteria, and
   coroot-lattice orbit bijection**: `RootPairing.AffineCoxeter.IsGrassmannianCosetRep`, equivalence
   with `u⁻¹(a) ∈ openDominantChamber P.flip b.flip` and integer pairing bounds on `λ ∈ Q^∨`,
   bijection `RootPairing.AffineCoxeter.grassmannianCosetRepEquivCorootSpan` (`W_af⁻ ≃ Q^∨`) via
   evaluation at `0 : N`, strict length-orbit separation, and the root-set identity
   `{α | 0 < α(w(λ) - a)} = -w(R⁺)`.

## Main declarations

- `RootPairing.coweightAct`, `RootPairing.weylToAffine`, `RootPairing.corootTrans`,
  `RootPairing.weylPointTrans`, `RootPairing.weylPointTransEquiv`.
- `RootPairing.Base.leviCorootSpan`,
  `RootPairing.Base.coweightAct_inv_coweightAct_sub_mem_leviCorootSpan`,
  `RootPairing.Base.IsParabolicRootCondition`, `RootPairing.Base.IsParabolicAffine`,
  `RootPairing.Base.isParabolicRootCondition_iff_isParabolicAffine`,
  `RootPairing.Base.IsParabolicCoweight`, `RootPairing.Base.exists_isParabolicCoweight`.
- `RootPairing.AffineCoxeter.finiteSimpleSet`, `RootPairing.AffineCoxeter.IsGrassmannianCosetRep`,
  `RootPairing.AffineCoxeter.isGrassmannianCosetRep_iff_inv_apply_mem_openDominantChamber`,
  `RootPairing.AffineCoxeter.isGrassmannianCosetRep_weylPointTrans_iff_sub_mem`,
  `RootPairing.AffineCoxeter.isGrassmannianCosetRep_weylPointTrans_iff_intPair`,
  `RootPairing.AffineCoxeter.grassmannianCosetRepEquivCorootSpan`,
  `RootPairing.AffineCoxeter.apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep`,
  `RootPairing.AffineCoxeter.posEvalSet_weylPointTrans_eq`.
- `RootPairing.AffineCoxeter.a2_parabolicAffine_grassmannian_witness`.
-/

public section

open Function Set Submodule TauCeti

namespace RootPairing

/-! ### 1. Covariant coweight action and `w t_λ` in `W_af` -/

section CoweightActAndTranslations

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Covariant `R`-linear action of `w ∈ P.weylGroup` on the coweight space `N`, defined via the
contragredient linear equivalence `(w : P.Aut).coweightEquiv.symm`. -/
noncomputable def coweightAct : P.weylGroup →* (N ≃ₗ[R] N) where
  toFun w := (w : P.Aut).coweightEquiv.symm
  map_one' := by
    ext x
    change ((1 : P.Aut).coweightEquiv).symm x = x
    apply (1 : P.Aut).coweightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  map_mul' w₁ w₂ := by
    ext x
    change ((w₁.1 * w₂.1).coweightEquiv).symm x =
      (w₁.1.coweightEquiv.symm * w₂.1.coweightEquiv.symm) x
    rw [Equiv.mul_eq_comp, Equiv.coweightEquiv_comp_toLin, LinearEquiv.symm_trans_apply,
      mul_apply_eq_comp]

/-- Explicit contragredient formula for `RootPairing.coweightAct`. -/
theorem coweightAct_def (w : P.weylGroup) :
    P.coweightAct w = (w : P.Aut).coweightEquiv.symm := (rfl)

@[simp, grind =] theorem coweightAct_apply_eq_coweightEquiv_symm (w : P.weylGroup) (x : N) :
    P.coweightAct w x = (w : P.Aut).coweightEquiv.symm x := (rfl)

theorem coweightAct_one_apply (x : N) : P.coweightAct 1 x = x := by
  rw [map_one]; rfl

theorem coweightAct_mul_apply (w₁ w₂ : P.weylGroup) (x : N) :
    P.coweightAct (w₁ * w₂) x = P.coweightAct w₁ (P.coweightAct w₂ x) := by
  rw [map_mul, mul_apply_eq_comp]

@[simp] theorem coweightAct_symm (w : P.weylGroup) :
    (P.coweightAct w).symm = P.coweightAct w⁻¹ := by
  change (P.coweightAct w)⁻¹ = P.coweightAct w⁻¹
  exact (map_inv P.coweightAct w).symm

/-- On a root reflection `weylGroup.ofIdx P i`, `coweightAct` is `P.coreflection i`. -/
@[simp, grind =] theorem coweightAct_ofIdx (i : ι) :
    P.coweightAct (weylGroup.ofIdx P i) = P.coreflection i := by
  ext x
  have h1 : P.coweightAct (weylGroup.ofIdx P i) x = (Equiv.reflection P i).coweightEquiv.symm x :=
    rfl
  rw [h1]
  apply (Equiv.reflection P i).coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply]; simp

/-- `W`-invariance of the root-coweight pairing: `⟨w • m, w(x)⟩ = ⟨m, x⟩`. -/
theorem toLinearMap_smul_coweightAct (w : P.weylGroup) (m : M) (x : N) :
    P.toLinearMap (w • m) (P.coweightAct w x) = P.toLinearMap m x := by
  change P.toLinearMap (w.1.weightEquiv m) (w.1.coweightEquiv.symm x) = P.toLinearMap m x
  rw [w.1.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]

/-- Contragredient root evaluation identity: `(w(α))(w(x)) = α(x)`. -/
@[grind =] theorem root'_weylGroupToPerm_coweightAct (w : P.weylGroup) (j : ι) (x : N) :
    P.root' (P.weylGroupToPerm w j) (P.coweightAct w x) = P.root' j x := by
  change P.toLinearMap (P.root (P.weylGroupToPerm w j)) (P.coweightAct w x) =
    P.toLinearMap (P.root j) x
  rw [← P.weylGroup_apply_root, P.toLinearMap_smul_coweightAct]

/-- Adjointness of root evaluation under `coweightAct`: `α(w(x)) = (w⁻¹(α))(x)`. -/
theorem root'_coweightAct (w : P.weylGroup) (j : ι) (x : N) :
    P.root' j (P.coweightAct w x) = P.root' (P.weylGroupToPerm w⁻¹ j) x := by
  have hj : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ j) = j := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  conv_lhs => rw [← hj]
  exact P.root'_weylGroupToPerm_coweightAct w (P.weylGroupToPerm w⁻¹ j) x

/-- `coweightAct` permutes coroots according to `weylGroupToPerm`: `w(α_j^∨) = α_{w(j)}^∨`. -/
@[grind =] theorem coweightAct_coroot (w : P.weylGroup) (j : ι) :
    P.coweightAct w (P.coroot j) = P.coroot (P.weylGroupToPerm w j) := by
  rw [coweightAct_apply_eq_coweightEquiv_symm]
  apply (w : P.Aut).coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply, Equiv.coweightEquiv_apply, Hom.coroot_coweightMap_apply,
    P.weylGroupToPerm_apply, _root_.Equiv.symm_apply_apply]

/-- Every `P.coweightAct w` belongs to the subgroup generated by `range P.coreflection`. -/
theorem coweightAct_mem_closure_range_coreflection (w : P.weylGroup) :
    P.coweightAct w ∈ Subgroup.closure (range P.coreflection) := by
  obtain ⟨g, hg⟩ := w
  have H : ∀ u ∈ Subgroup.closure (range (Equiv.reflection P)),
      ∀ (hu : u ∈ P.weylGroup),
        P.coweightAct ⟨u, hu⟩ ∈ Subgroup.closure (range P.coreflection) := by
    intro u hu
    refine Subgroup.closure_induction (fun x hx hx_mem ↦ ?_) (fun _ ↦ ?_)
      (fun x y _ _ ihx ihy hxy ↦ ?_) (fun x _ ihx hx_inv ↦ ?_) hu
    · obtain ⟨i, rfl⟩ := hx
      have : (⟨Equiv.reflection P i, hx_mem⟩ : P.weylGroup) = weylGroup.ofIdx P i := rfl
      rw [this, P.coweightAct_ofIdx]
      exact Subgroup.subset_closure (mem_range_self i)
    · change P.coweightAct 1 ∈ _; rw [map_one]; exact one_mem _
    · have hx_w : x ∈ P.weylGroup := ‹x ∈ Subgroup.closure (range (Equiv.reflection P))›
      have hy_w : y ∈ P.weylGroup := ‹y ∈ Subgroup.closure (range (Equiv.reflection P))›
      have hm : (⟨x * y, hxy⟩ : P.weylGroup) = ⟨x, hx_w⟩ * ⟨y, hy_w⟩ := rfl
      rw [hm, map_mul]; exact mul_mem (ihx hx_w) (ihy hy_w)
    · have hx_w : x ∈ P.weylGroup := ‹x ∈ Subgroup.closure (range (Equiv.reflection P))›
      have hi : (⟨x⁻¹, hx_inv⟩ : P.weylGroup) = (⟨x, hx_w⟩ : P.weylGroup)⁻¹ := rfl
      rw [hi, map_inv]; exact inv_mem (ihx hx_w)
  exact H g hg hg

/-- `coweightAct` preserves the coroot lattice `P.corootSpan ℤ`. -/
theorem coweightAct_mem_corootSpan (w : P.weylGroup) {x : N} (hx : x ∈ P.corootSpan ℤ) :
    P.coweightAct w x ∈ P.corootSpan ℤ :=
  P.mem_corootSpan_of_mem_closure_range_coreflection
    (P.coweightAct_mem_closure_range_coreflection w) hx

/-- `coweightAct` is injective on `P.weylGroup`. -/
theorem coweightAct_injective : Injective P.coweightAct := by
  intro w₁ w₂ h
  have hc1 : ∀ x : N, P.coweightAct w₁ (P.coweightAct w₁⁻¹ x) = x := fun x ↦ by
    rw [← coweightAct_mul_apply, mul_inv_cancel, coweightAct_one_apply]
  have hc2 : ∀ x : N, P.coweightAct w₂ (P.coweightAct w₁⁻¹ x) = x := fun x ↦ by
    rw [← LinearEquiv.congr_fun h (P.coweightAct w₁⁻¹ x), hc1]
  have hw_eq : Equiv.weightHom P w₁.1 = Equiv.weightHom P w₂.1 := LinearEquiv.ext fun m ↦
    P.toPerfPair.injective <| LinearMap.ext fun x ↦ by
      have h1 := P.toLinearMap_smul_coweightAct w₁ m (P.coweightAct w₁⁻¹ x)
      have h2 := P.toLinearMap_smul_coweightAct w₂ m (P.coweightAct w₁⁻¹ x)
      rw [hc1] at h1; rw [hc2] at h2
      exact h1.trans h2.symm
  exact Subtype.ext (Equiv.weightHom_injective P hw_eq)

/-- Canonical group homomorphism embedding `P.weylGroup` into `P.affineWeylGroup` as the
stabilizer of the origin `0 : N`. -/
noncomputable def weylToAffine : P.weylGroup →* P.affineWeylGroup where
  toFun w := ⟨(P.coweightAct w).toAffineEquiv,
    P.toAffineEquiv_mem_affineWeylGroup (P.coweightAct_mem_closure_range_coreflection w)⟩
  map_one' := by apply Subtype.ext; ext x; simp
  map_mul' w₁ w₂ := by apply Subtype.ext; ext x; simp

theorem weylToAffine_def (w : P.weylGroup) :
    P.weylToAffine w = ⟨(P.coweightAct w).toAffineEquiv,
      P.toAffineEquiv_mem_affineWeylGroup (P.coweightAct_mem_closure_range_coreflection w)⟩ :=
  (rfl)

@[simp, grind =] theorem coe_weylToAffine (w : P.weylGroup) :
    (P.weylToAffine w : N ≃ᵃ[R] N) = (P.coweightAct w).toAffineEquiv := (rfl)

theorem weylToAffine_apply (w : P.weylGroup) (x : N) :
    (P.weylToAffine w : N ≃ᵃ[R] N) x = P.coweightAct w x := (rfl)

/-- Embedding `P.weylGroup` into `P.affineWeylGroup` is injective. -/
theorem weylToAffine_injective : Injective P.weylToAffine := fun _ _ h ↦
  P.coweightAct_injective <| LinearEquiv.ext fun x ↦
    congrArg (fun g : P.affineWeylGroup ↦ (g : N ≃ᵃ[R] N) x) h

/-- Coroot translation `t_λ` (`λ ∈ P.corootSpan ℤ`) as an element of `P.affineWeylGroup`, acting
on `N` by `x ↦ x + λ`. -/
noncomputable def corootTrans (lam : P.corootSpan ℤ) : P.affineWeylGroup :=
  ⟨AffineEquiv.constVAdd R N lam.1, P.constVAdd_mem_affineWeylGroup lam.2⟩

theorem corootTrans_def (lam : P.corootSpan ℤ) :
    P.corootTrans lam = ⟨AffineEquiv.constVAdd R N lam.1, P.constVAdd_mem_affineWeylGroup lam.2⟩ :=
  (rfl)

@[simp, grind =] theorem coe_corootTrans (lam : P.corootSpan ℤ) :
    (P.corootTrans lam : N ≃ᵃ[R] N) = AffineEquiv.constVAdd R N lam.1 := (rfl)

theorem corootTrans_apply (lam : P.corootSpan ℤ) (x : N) :
    (P.corootTrans lam : N ≃ᵃ[R] N) x = x + lam.1 := by simp [corootTrans, add_comm]

@[simp] theorem corootTrans_zero : P.corootTrans 0 = 1 := by apply Subtype.ext; ext x; simp

@[simp] theorem corootTrans_add (lam₁ lam₂ : P.corootSpan ℤ) :
    P.corootTrans (lam₁ + lam₂) = P.corootTrans lam₁ * P.corootTrans lam₂ := by
  apply Subtype.ext; ext x
  change (P.corootTrans (lam₁ + lam₂) : N ≃ᵃ[R] N) x =
    (P.corootTrans lam₁ : N ≃ᵃ[R] N) ((P.corootTrans lam₂ : N ≃ᵃ[R] N) x)
  rw [corootTrans_apply, corootTrans_apply, corootTrans_apply, Submodule.coe_add]; abel

@[simp] theorem corootTrans_neg (lam : P.corootSpan ℤ) :
    P.corootTrans (-lam) = (P.corootTrans lam)⁻¹ := by
  apply Subtype.ext; ext x
  change (P.corootTrans (-lam) : N ≃ᵃ[R] N) x = (AffineEquiv.constVAdd R N lam.1).symm x
  rw [corootTrans_apply, Submodule.coe_neg]; simp [add_comm]

/-- The affine Weyl element `w t_λ = P.weylToAffine w * P.corootTrans lam` (`w ∈ W`,
`λ ∈ Q^∨`), acting on `N` by `(w t_λ)(x) = w(x + λ) = w(x) + w(λ)`. -/
noncomputable def weylPointTrans (w : P.weylGroup) (lam : P.corootSpan ℤ) : P.affineWeylGroup :=
  P.weylToAffine w * P.corootTrans lam

theorem weylPointTrans_def (w : P.weylGroup) (lam : P.corootSpan ℤ) :
    P.weylPointTrans w lam = P.weylToAffine w * P.corootTrans lam := (rfl)

@[simp, grind =] theorem weylPointTrans_apply (w : P.weylGroup) (lam : P.corootSpan ℤ) (x : N) :
    (P.weylPointTrans w lam : N ≃ᵃ[R] N) x = P.coweightAct w x + P.coweightAct w lam.1 := by
  change P.coweightAct w ((P.corootTrans lam : N ≃ᵃ[R] N) x) = _
  rw [corootTrans_apply, map_add]

@[grind =] theorem weylPointTrans_inv_apply (w : P.weylGroup) (lam : P.corootSpan ℤ) (x : N) :
    (((P.weylPointTrans w lam)⁻¹ : P.affineWeylGroup) : N ≃ᵃ[R] N) x =
      P.coweightAct w⁻¹ x - lam.1 := by
  have hinv : (P.weylPointTrans w lam)⁻¹ = P.corootTrans (-lam) * P.weylToAffine w⁻¹ := by
    rw [weylPointTrans_def, mul_inv_rev, corootTrans_neg, map_inv]
  rw [hinv]
  change (P.corootTrans (-lam) : N ≃ᵃ[R] N) (P.coweightAct w⁻¹ x) = _
  rw [corootTrans_apply, Submodule.coe_neg, sub_eq_add_neg]

/-- Rewriting `(w t_λ)⁻¹(x)` as `w⁻¹(x - w(λ))`. -/
theorem weylPointTrans_inv_apply_eq_sub (w : P.weylGroup) (lam : P.corootSpan ℤ) (x : N) :
    (((P.weylPointTrans w lam)⁻¹ : P.affineWeylGroup) : N ≃ᵃ[R] N) x =
      P.coweightAct w⁻¹ (x - P.coweightAct w lam.1) := by
  rw [weylPointTrans_inv_apply, map_sub, ← coweightAct_mul_apply, inv_mul_cancel,
    coweightAct_one_apply]

theorem weylPointTrans_apply_zero (w : P.weylGroup) (lam : P.corootSpan ℤ) :
    (P.weylPointTrans w lam : N ≃ᵃ[R] N) 0 = P.coweightAct w lam.1 := by simp

theorem weylPointTrans_one_zero : P.weylPointTrans 1 0 = 1 := by simp [weylPointTrans_def]

@[simp] theorem weylPointTrans_zero_right (w : P.weylGroup) :
    P.weylPointTrans w 0 = P.weylToAffine w := by simp [weylPointTrans_def]

/-- Semidirect multiplication law `(w₁ t_{λ₁}) * (w₂ t_{λ₂}) = (w₁ w₂) t_{w₂⁻¹(λ₁) + λ₂}`. -/
theorem weylPointTrans_mul (w₁ w₂ : P.weylGroup) (lam₁ lam₂ : P.corootSpan ℤ) :
    P.weylPointTrans w₁ lam₁ * P.weylPointTrans w₂ lam₂ =
      P.weylPointTrans (w₁ * w₂)
        (⟨P.coweightAct w₂⁻¹ lam₁.1, P.coweightAct_mem_corootSpan w₂⁻¹ lam₁.2⟩ + lam₂) := by
  apply Subtype.ext; ext x
  change (P.weylPointTrans w₁ lam₁ : N ≃ᵃ[R] N) ((P.weylPointTrans w₂ lam₂ : N ≃ᵃ[R] N) x) =
    (P.weylPointTrans (w₁ * w₂)
      (⟨P.coweightAct w₂⁻¹ lam₁.1, P.coweightAct_mem_corootSpan w₂⁻¹ lam₁.2⟩ + lam₂) : N ≃ᵃ[R] N) x
  rw [weylPointTrans_apply, weylPointTrans_apply, weylPointTrans_apply, Submodule.coe_add,
    map_add, map_add]
  simp only [coweightAct_mul_apply]
  have hcancel : P.coweightAct w₂ (P.coweightAct w₂⁻¹ lam₁.1) = lam₁.1 := by
    rw [← coweightAct_mul_apply, mul_inv_cancel, coweightAct_one_apply]
  rw [congrArg (P.coweightAct w₁) hcancel]; abel

/-- Every element of `P.affineWeylGroup` decomposes uniquely as `P.weylPointTrans w lam`
(`w ∈ P.weylGroup`, `lam ∈ P.corootSpan ℤ`). -/
noncomputable def weylPointTransEquiv : P.weylGroup × P.corootSpan ℤ ≃ P.affineWeylGroup :=
  Equiv.ofBijective (fun p ↦ P.weylPointTrans p.1 p.2) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨w₁, lam₁⟩ ⟨w₂, lam₂⟩ h
      have h0 : P.coweightAct w₁ lam₁.1 = P.coweightAct w₂ lam₂.1 := by
        simpa using congrArg (fun g : P.affineWeylGroup ↦ (g : N ≃ᵃ[R] N) 0) h
      have hw : w₁ = w₂ := P.coweightAct_injective <| LinearEquiv.ext fun x ↦ by
        have hx := congrArg (fun g : P.affineWeylGroup ↦ (g : N ≃ᵃ[R] N) x) h
        rw [weylPointTrans_apply, weylPointTrans_apply, h0] at hx
        exact add_right_cancel hx
      subst hw
      exact Prod.ext rfl (Subtype.ext ((P.coweightAct w₁).injective h0))
    · intro g
      obtain ⟨hlin, hg0⟩ := P.mem_affineWeylGroup_iff.mp g.2
      have hrange : ∀ u ∈ Subgroup.closure (range P.coreflection),
          ∃ w : P.weylGroup, P.coweightAct w = u := by
        intro u hu
        induction hu using Subgroup.closure_induction'' with
        | mem u hu => obtain ⟨i, rfl⟩ := hu; exact ⟨weylGroup.ofIdx P i, P.coweightAct_ofIdx i⟩
        | inv_mem u hu =>
          obtain ⟨i, rfl⟩ := hu; rw [P.coreflection_inv]
          exact ⟨weylGroup.ofIdx P i, P.coweightAct_ofIdx i⟩
        | one => exact ⟨1, map_one P.coweightAct⟩
        | mul u₁ u₂ _ _ ih₁ ih₂ =>
          obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂
          exact ⟨w₁ * w₂, map_mul P.coweightAct w₁ w₂⟩
      obtain ⟨w₀, hw₀⟩ := hrange g.1.linear hlin
      set lam : P.corootSpan ℤ :=
        ⟨P.coweightAct w₀⁻¹ (g.1 0), P.coweightAct_mem_corootSpan w₀⁻¹ hg0⟩
      refine ⟨(w₀, lam), Subtype.ext <| AffineEquiv.ext fun x ↦ ?_⟩
      rw [weylPointTrans_apply]
      have hlam : P.coweightAct w₀ lam.1 = g.1 0 := by
        dsimp [lam]; rw [← coweightAct_mul_apply, mul_inv_cancel, coweightAct_one_apply]
      rw [hlam, hw₀]
      exact (AffineEquiv.apply_eq_linear_add g.1 x).symm

@[simp] theorem weylPointTransEquiv_apply (p : P.weylGroup × P.corootSpan ℤ) :
    P.weylPointTransEquiv p = P.weylPointTrans p.1 p.2 := (rfl)

end CoweightActAndTranslations

/-! ### 2. Parabolic definitions: `Q_J^∨`, `C_J(w, λ)`, `(W^J)_af`, and `b_J` -/

namespace Base

section LeviCorootSpan

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- The **Levi coroot sublattice** `Q_J^∨ = ℤ{α_j^∨ | j ∈ J} ≤ N` associated to
`J : Set b.support`. -/
def leviCorootSpan (J : Set b.support) : Submodule ℤ N :=
  span ℤ (P.coroot '' (Subtype.val '' J))

theorem leviCorootSpan_def (J : Set b.support) :
    b.leviCorootSpan J = span ℤ (P.coroot '' (Subtype.val '' J)) := (rfl)

/-- Every simple coroot `α_j^∨` (`j ∈ J`) lies in `b.leviCorootSpan J`. -/
theorem coroot_mem_leviCorootSpan_of_mem {J : Set b.support} {j : b.support} (hj : j ∈ J) :
    P.coroot j.1 ∈ b.leviCorootSpan J :=
  subset_span ⟨j.1, ⟨j, hj, rfl⟩, rfl⟩

/-- `b.leviCorootSpan J` is contained in the full coroot lattice `P.corootSpan ℤ`. -/
theorem leviCorootSpan_le_corootSpan (J : Set b.support) :
    b.leviCorootSpan J ≤ P.corootSpan ℤ :=
  span_mono (image_subset_range _ _)

@[simp] theorem leviCorootSpan_empty : b.leviCorootSpan ∅ = ⊥ := by simp [leviCorootSpan_def]

@[simp] theorem leviCorootSpan_univ : b.leviCorootSpan univ = P.corootSpan ℤ := by
  have himg : Subtype.val '' (univ : Set b.support) = (b.support : Set ι) := by ext; simp
  rw [leviCorootSpan_def, himg, b.span_int_coroot_support]

/-- Every element `z` of the parabolic subgroup `W_J` preserves congruence modulo `Q_J^∨`:
for any `x ∈ P.corootSpan ℤ`, `P.coweightAct z x - x ∈ b.leviCorootSpan J`. -/
theorem coweightAct_sub_mem_leviCorootSpan_of_mem_parabolic [CharZero R] [IsDomain R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    {J : Set b.support} {z : P.weylGroup}
    (hz : z ∈ (weylCoxeterSystem P b).parabolic J) {x : N} (hx : x ∈ P.corootSpan ℤ) :
    P.coweightAct z x - x ∈ b.leviCorootSpan J := by
  obtain ⟨ω, hω, rfl⟩ := (weylCoxeterSystem P b).exists_wordProd_eq_of_mem_parabolic hz
  clear hz
  induction ω generalizing x with
  | nil => simp
  | cons j ω ih =>
    have hjJ : j ∈ J := hω j (by simp)
    have hω' : ∀ k ∈ ω, k ∈ J := fun k hk ↦ hω k (List.mem_cons_of_mem j hk)
    set y := P.coweightAct ((weylCoxeterSystem P b).wordProd ω) x
    have hy_cor : y ∈ P.corootSpan ℤ := P.coweightAct_mem_corootSpan _ hx
    have ih_x : y - x ∈ b.leviCorootSpan J := ih hx hω'
    rw [CoxeterSystem.wordProd_cons, weylCoxeterSystem_simple, coweightAct_mul_apply,
      coweightAct_ofIdx]
    obtain ⟨m, hm⟩ := P.root'_apply_apply_mem_of_mem_span ℤ hy_cor j.1
    have hrefl : P.coreflection j.1 y - y ∈ b.leviCorootSpan J := by
      rw [P.coreflection_apply, sub_sub_cancel_left, ← hm]
      have hsmul : (Algebra.linearMap ℤ R m) • P.coroot j.1 = m • P.coroot j.1 := by
        change (m : R) • P.coroot j.1 = m • P.coroot j.1
        exact Int.cast_smul_eq_zsmul R m (P.coroot j.1)
      rw [hsmul]
      exact neg_mem (zsmul_mem (b.coroot_mem_leviCorootSpan_of_mem hjJ) m)
    have hsplit : P.coreflection j.1 y - x = (P.coreflection j.1 y - y) + (y - x) := by abel
    rw [hsplit]
    exact add_mem hrefl ih_x

/-- If `v ∈ w W_J` (`w⁻¹ * v ∈ W_J`) and `lam ∈ Q^∨`, then `v⁻¹(w(λ)) - λ ∈ Q_J^∨`, i.e.
`v⁻¹(w(λ)) + Q_J^∨ = λ + Q_J^∨` in `N ⧸ b.leviCorootSpan J`. -/
theorem coweightAct_inv_coweightAct_sub_mem_leviCorootSpan [CharZero R] [IsDomain R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    {J : Set b.support} {v w : P.weylGroup}
    (hcoset : w⁻¹ * v ∈ (weylCoxeterSystem P b).parabolic J) (lam : P.corootSpan ℤ) :
    P.coweightAct v⁻¹ (P.coweightAct w lam.1) - lam.1 ∈ b.leviCorootSpan J := by
  have hz : v⁻¹ * w ∈ (weylCoxeterSystem P b).parabolic J := by
    simpa [mul_inv_rev] using inv_mem hcoset
  rw [← coweightAct_mul_apply]
  exact b.coweightAct_sub_mem_leviCorootSpan_of_mem_parabolic hz lam.2

end LeviCorootSpan

section CharZeroDefs

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- The **parabolic root-pairing condition** `C_J(w, λ)`: for every `α ∈ -w(R_J⁺)` (written as
`α = P.reflectionPerm (w(β)) (w(β))` for `β ∈ b.leviPosRoots J`), `α ∈ R⁺` implies
`α(w(λ)) = 1`, and `α ∈ R⁻` implies `α(w(λ)) = 0`. -/
def IsParabolicRootCondition (J : Set b.support) (w : P.weylGroup) (lam : P.corootSpan ℤ) : Prop :=
  ∀ α : ι, (∃ β ∈ b.leviPosRoots J,
      α = P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β)) →
    (b.IsPos α → P.root' α (P.coweightAct w lam.1) = 1) ∧
    (¬ b.IsPos α → P.root' α (P.coweightAct w lam.1) = 0)

theorem isParabolicRootCondition_def (J : Set b.support) (w : P.weylGroup)
    (lam : P.corootSpan ℤ) :
    b.IsParabolicRootCondition J w lam ↔
      ∀ α : ι, (∃ β ∈ b.leviPosRoots J,
          α = P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β)) →
        (b.IsPos α → P.root' α (P.coweightAct w lam.1) = 1) ∧
        (¬ b.IsPos α → P.root' α (P.coweightAct w lam.1) = 0) := Iff.rfl

/-- The **Lam–Shimozono parabolic affine condition** `(w, λ) ∈ (W^J)_af`: for every `β ∈ R_J⁺`,
`w(β) ∈ R⁻` implies `β(λ) = -1`, and `w(β) ∈ R⁺` implies `β(λ) = 0`. -/
def IsParabolicAffine (J : Set b.support) (w : P.weylGroup) (lam : P.corootSpan ℤ) : Prop :=
  ∀ β ∈ b.leviPosRoots J,
    (¬ b.IsPos (P.weylGroupToPerm w β) → P.root' β lam.1 = -1) ∧
    (b.IsPos (P.weylGroupToPerm w β) → P.root' β lam.1 = 0)

@[simp, grind =] theorem isParabolicAffine_iff (J : Set b.support) (w : P.weylGroup)
    (lam : P.corootSpan ℤ) :
    b.IsParabolicAffine J w lam ↔
      ∀ β ∈ b.leviPosRoots J,
        (¬ b.IsPos (P.weylGroupToPerm w β) → P.root' β lam.1 = -1) ∧
        (b.IsPos (P.weylGroupToPerm w β) → P.root' β lam.1 = 0) := Iff.rfl

/-- `(1, 0)` belongs to `(W^J)_af` for every `J`. -/
theorem isParabolicAffine_one_zero (J : Set b.support) :
    b.IsParabolicAffine J 1 0 := fun β hβ ↦ by
  have hpos : b.IsPos (P.weylGroupToPerm 1 β) := by simpa using (b.mem_leviPosRoots.mp hβ).1
  exact ⟨fun hn ↦ (hn hpos).elim, fun _ ↦ by simp⟩

theorem isParabolicAffine_empty (w : P.weylGroup) (lam : P.corootSpan ℤ) :
    b.IsParabolicAffine ∅ w lam := by simp [IsParabolicAffine]

/-- Equivalence between `C_J(w, λ)` (`IsParabolicRootCondition`) and `(W^J)_af`
(`IsParabolicAffine`). -/
theorem isParabolicRootCondition_iff_isParabolicAffine (J : Set b.support) (w : P.weylGroup)
    (lam : P.corootSpan ℤ) :
    b.IsParabolicRootCondition J w lam ↔ b.IsParabolicAffine J w lam := by
  let := P.indexNeg
  constructor
  · intro hC β hβ
    set γ := P.weylGroupToPerm w β with hγ
    set α := P.reflectionPerm γ γ
    have hα_eval : P.root' α (P.coweightAct w lam.1) = -P.root' β lam.1 := by
      dsimp only [α]
      rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, hγ,
        P.root'_weylGroupToPerm_coweightAct]
    have hα_pos : b.IsPos α ↔ ¬ b.IsPos γ := Base.IsPos.neg_iff_not b γ
    obtain ⟨h1, h0⟩ := hC α ⟨β, hβ, rfl⟩
    refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
    · have := h1 (hα_pos.mpr hneg); rw [hα_eval] at this; linear_combination -this
    · have := h0 (by rwa [hα_pos, not_not]); rw [hα_eval] at this; linear_combination -this
  · rintro hLS α ⟨β, hβ, rfl⟩
    set γ := P.weylGroupToPerm w β with hγ
    have hα_eval : P.root' (P.reflectionPerm γ γ) (P.coweightAct w lam.1) = -P.root' β lam.1 := by
      rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, hγ,
        P.root'_weylGroupToPerm_coweightAct]
    have hα_pos : b.IsPos (P.reflectionPerm γ γ) ↔ ¬ b.IsPos γ := Base.IsPos.neg_iff_not b γ
    obtain ⟨hneg, hpos⟩ := hLS β hβ
    refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
    · rw [hα_eval, hneg (hα_pos.mp hp), neg_neg]
    · rw [hα_eval, hpos (not_not.mp (hα_pos.not.mp hn)), neg_zero]

end CharZeroDefs

section ParabolicCoweight

variable {ι R M N : Type*} [CommRing R] [Preorder R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- `y ∈ N` is a **parabolic coweight** for `J : Set b.support` when `α_j(y) = 0` for all `j ∈ J`
and `0 < α_i(y)` for all `i ∈ b.support \ J`. -/
def IsParabolicCoweight (J : Set b.support) (y : N) : Prop :=
  (∀ j : b.support, j ∈ J → P.root' j.1 y = 0) ∧
  (∀ i : b.support, i ∉ J → 0 < P.root' i.1 y)

@[simp, grind =] theorem isParabolicCoweight_iff (J : Set b.support) (y : N) :
    b.IsParabolicCoweight J y ↔
      (∀ j : b.support, j ∈ J → P.root' j.1 y = 0) ∧
      (∀ i : b.support, i ∉ J → 0 < P.root' i.1 y) := Iff.rfl

/-- Every subset `J : Set b'.support` of simple roots over a linearly ordered field admits a
parabolic coweight `y ∈ N'`. -/
theorem exists_isParabolicCoweight {K M' N' : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {P' : RootPairing ι K M' N'} (b' : P'.Base) (J : Set b'.support) :
    ∃ y : N', b'.IsParabolicCoweight J y := by
  classical
  obtain ⟨y, hy⟩ := b'.exists_forall_root'_eq
    (fun i ↦ if hi : i ∈ b'.support then (if (⟨i, hi⟩ : b'.support) ∈ J then (0 : K) else 1) else 0)
  refine ⟨y, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hy j.1 j.2
    have hd : (if hj' : j.1 ∈ b'.support then
        (if (⟨j.1, hj'⟩ : b'.support) ∈ J then (0 : K) else 1) else 0) = 0 := by simp [j.2, hj]
    exact h.trans hd
  · have h := hy i.1 i.2
    have hd : (if hi' : i.1 ∈ b'.support then
        (if (⟨i.1, hi'⟩ : b'.support) ∈ J then (0 : K) else 1) else 0) = 1 := by simp [i.2, hi]
    rw [h.trans hd]; exact zero_lt_one

/-- Every root `γ` in the Levi subsystem generated by `J` vanishes on any parabolic coweight for
`J`. -/
theorem root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight {J : Set b.support} {b_J : N}
    (hbJ : b.IsParabolicCoweight J b_J) {γ : ι} (hγ : γ ∈ P.leviSet (Subtype.val '' J)) :
    P.root' γ b_J = 0 := by
  have hmem : P.root γ ∈ span ℤ (P.root '' (Subtype.val '' J)) := P.mem_leviSet_iff.mp hγ
  have hvan : ∀ m ∈ span ℤ (P.root '' (Subtype.val '' J)), P.toLinearMap m b_J = 0 := by
    intro m hm
    refine Submodule.span_induction (p := fun m _ ↦ P.toLinearMap m b_J = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact hbJ.1 j hj
    · simp
    · intro x₁ x₂ _ _ ih₁ ih₂; rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    · intro n x _ ih; rw [map_zsmul, LinearMap.smul_apply, ih, smul_zero]
  exact hvan (P.root γ) hmem

end ParabolicCoweight

end Base

/-! ### 3. Grassmannian coset representatives `W_af⁻`, chamber condition, and `Q^∨` bijection -/

namespace AffineCoxeter

section GrassmannianCosetRep

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- The subset `range Option.some ⊆ Option b.support` of finite simple reflections in the affine
Coxeter generators `Option b.support`. -/
def finiteSimpleSet : Set (Option b.support) := range Option.some

omit [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
theorem finiteSimpleSet_def : finiteSimpleSet P b = range Option.some := (rfl)

omit [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
@[simp] theorem mem_finiteSimpleSet_some (i : b.support) :
    some i ∈ finiteSimpleSet P b := ⟨i, rfl⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
@[simp] theorem none_notMem_finiteSimpleSet :
    (none : Option b.support) ∉ finiteSimpleSet P b := by rintro ⟨i, ⟨⟩⟩

omit [Archimedean R] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- For `i : b.support`, `weylToAffine (weylGroup.ofIdx P i)` agrees with the simple generator
`affineSimpleRefl P b (some i)`. -/
theorem weylToAffine_ofIdx_eq_affineSimpleRefl (i : b.support) :
    P.weylToAffine (weylGroup.ofIdx P i.1) = affineSimpleRefl P b (some i) := by
  apply Subtype.ext
  rw [P.coe_weylToAffine, coe_affineSimpleRefl, P.coweightAct_ofIdx, b.affineWallReflection_some]

/-- `u ∈ P.affineWeylGroup` is a **Grassmannian minimal coset representative** (`u ∈ W_af⁻`) when
it has minimal length in its coset `u W`, i.e. `IsMinimalCosetRep (finiteSimpleSet P b) u` in
`affineCoxeterSystem P b`. -/
def IsGrassmannianCosetRep (u : P.affineWeylGroup) : Prop :=
  (affineCoxeterSystem P b).IsMinimalCosetRep (finiteSimpleSet P b) u

@[simp, grind =] theorem isGrassmannianCosetRep_iff (u : P.affineWeylGroup) :
    IsGrassmannianCosetRep P b u ↔
      (affineCoxeterSystem P b).IsMinimalCosetRep (finiteSimpleSet P b) u := Iff.rfl

/-- The identity element `1 ∈ P.affineWeylGroup` belongs to `W_af⁻`. -/
theorem isGrassmannianCosetRep_one : IsGrassmannianCosetRep P b 1 :=
  (affineCoxeterSystem P b).isMinimalCosetRep_one _

/-- The standard parabolic subgroup of `affineCoxeterSystem P b` generated by `finiteSimpleSet P b`
is `P.weylToAffine.range`. -/
theorem parabolic_finiteSimpleSet_eq_range_weylToAffine :
    (affineCoxeterSystem P b).parabolic (finiteSimpleSet P b) = P.weylToAffine.range := by
  refine le_antisymm ?_ ?_
  · rw [CoxeterSystem.parabolic_le_iff]
    rintro _ ⟨i, rfl⟩; rw [affineCoxeterSystem_simple]
    exact ⟨weylGroup.ofIdx P i.1, weylToAffine_ofIdx_eq_affineSimpleRefl P b i⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨ω, rfl⟩ := (weylCoxeterSystem P b).wordProd_surjective w
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [CoxeterSystem.wordProd_cons, weylCoxeterSystem_simple, map_mul,
        weylToAffine_ofIdx_eq_affineSimpleRefl P b i]
      exact mul_mem (by
        rw [← affineCoxeterSystem_simple P b (some i)]
        exact (affineCoxeterSystem P b).simple_mem_parabolic (mem_finiteSimpleSet_some P b i)) ih

omit [Archimedean R] in
private lemma pos_root'_inv_apply_iff_of_mem_fundamentalAlcove (u : P.affineWeylGroup)
    {x : N} (hx : x ∈ fundamentalAlcove P b) (j : ι) :
    0 < P.root' j ((u⁻¹ : P.affineWeylGroup).1 x) ↔
      0 < P.root' j ((u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b)) := by
  have h1 := P.intCast_lt_root'_apply_iff_of_mem_affineWeylGroup u⁻¹.2
    (fun j' k ↦ ((mem_fundamentalAlcove_iff_of_mem (alcoveBasepoint_mem P b)).mp hx j' k).1) j 0
  simpa only [Int.cast_zero] using h1

/-- Right descent criterion at a finite simple reflection `some i` (`i : b.support`):
`some i` is a right descent of `u ∈ W_af` iff `α_i(u⁻¹(alcoveBasepoint P b)) < 0`. -/
theorem isRightDescent_some_iff (u : P.affineWeylGroup) (i : b.support) :
    (affineCoxeterSystem P b).IsRightDescent u (some i) ↔
      P.root' i.1 ((u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b)) < 0 := by
  rw [← CoxeterSystem.isLeftDescent_inv_iff, CoxeterSystem.IsLeftDescent,
    affineCoxeterSystem_simple, length_affineCoxeterSystem, length_affineCoxeterSystem,
    alcoveLength_def, alcoveLength_def]
  have hy_eq : (affineSimpleRefl P b (some i) * u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b) =
      b.affineWallReflection (some i) ((u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b)) := by
    rw [Subgroup.coe_mul, coe_affineSimpleRefl, AffineEquiv.coe_mul, comp_apply]
  rw [hy_eq]
  have hreg := P.root'_apply_ne_intCast_of_mem_affineWeylGroup u⁻¹.2 (alcoveBasepoint_regular P b)
  obtain ⟨hdec, hinc⟩ := ncard_affineSepSet_wallReflection P b hreg (some i)
  have hmem_iff :
      wallPosRoot P b (some i) ∈
        affineSepSet P b ((u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b)) ↔
      P.root' i.1 ((u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b)) < 0 := by
    rw [mem_affineSepSet_wallPosRoot_iff, b.affineSimpleRoot_some]
  constructor
  · intro hlt; by_contra hnot; have := hinc (hmem_iff.not.mpr hnot); omega
  · intro hneg; have := hdec (hmem_iff.mpr hneg); omega

/-- Open dominant chamber criterion for `u ∈ W_af⁻`: for any `a ∈ fundamentalAlcove P b`,
`IsGrassmannianCosetRep P b u` holds iff `u⁻¹(a) ∈ openDominantChamber P.flip b.flip`. -/
theorem isGrassmannianCosetRep_iff_inv_apply_mem_openDominantChamber (u : P.affineWeylGroup)
    {a : N} (ha : a ∈ fundamentalAlcove P b) :
    IsGrassmannianCosetRep P b u ↔
      (u⁻¹ : P.affineWeylGroup).1 a ∈ openDominantChamber P.flip b.flip := by
  rw [isGrassmannianCosetRep_iff, CoxeterSystem.isMinimalCosetRep_iff]
  constructor
  · intro hmin; rw [mem_openDominantChamber]; intro i hi
    have hi' : i ∈ b.support := by simpa using hi
    have hnd := hmin (some ⟨i, hi'⟩) (mem_finiteSimpleSet_some P b ⟨i, hi'⟩)
    rw [isRightDescent_some_iff] at hnd; push Not at hnd
    have hreg := P.root'_apply_ne_intCast_of_mem_affineWeylGroup u⁻¹.2
      (alcoveBasepoint_regular P b) i 0
    have hpos0 : 0 < P.root' i ((u⁻¹ : P.affineWeylGroup).1 (alcoveBasepoint P b)) :=
      lt_of_le_of_ne hnd (by simpa using hreg.symm)
    exact (pos_root'_inv_apply_iff_of_mem_fundamentalAlcove P b u ha i).mpr hpos0
  · rintro hdom _ ⟨i, rfl⟩
    rw [isRightDescent_some_iff, not_lt]
    have hposa : 0 < P.root' i.1 ((u⁻¹ : P.affineWeylGroup).1 a) :=
      (mem_openDominantChamber P.flip b.flip _).mp hdom i.1 (by simp [i.2])
    exact ((pos_root'_inv_apply_iff_of_mem_fundamentalAlcove P b u ha i.1).mp hposa).le

/-- Translated chamber criterion for `w t_λ ∈ W_af⁻`: for `w ∈ W`, `λ ∈ Q^∨`, and
`a ∈ fundamentalAlcove P b`, `w t_λ ∈ W_af⁻` iff
`a - w(λ) ∈ w(openDominantChamber P.flip b.flip)`. -/
theorem isGrassmannianCosetRep_weylPointTrans_iff_sub_mem (w : P.weylGroup)
    (lam : P.corootSpan ℤ) {a : N} (ha : a ∈ fundamentalAlcove P b) :
    IsGrassmannianCosetRep P b (P.weylPointTrans w lam) ↔
      a - P.coweightAct w lam.1 ∈ P.coweightAct w '' openDominantChamber P.flip b.flip := by
  rw [isGrassmannianCosetRep_iff_inv_apply_mem_openDominantChamber P b _ ha,
    P.weylPointTrans_inv_apply_eq_sub]
  constructor
  · intro h; refine ⟨P.coweightAct w⁻¹ (a - P.coweightAct w lam.1), h, ?_⟩
    rw [← coweightAct_mul_apply, mul_inv_cancel, coweightAct_one_apply]
  · rintro ⟨y, hy, hy_eq⟩
    have : P.coweightAct w⁻¹ (a - P.coweightAct w lam.1) = y := by
      rw [← hy_eq, ← coweightAct_mul_apply, inv_mul_cancel, coweightAct_one_apply]
    rwa [this]

omit [Archimedean R] in
private lemma pos_root'_sub_iff_intPair (w : P.weylGroup) (lam : P.corootSpan ℤ)
    {a : N} (ha : a ∈ fundamentalAlcove P b) (j : ι) :
    0 < P.root' j (P.coweightAct w⁻¹ a - lam.1) ↔
      (b.IsPos (P.weylGroupToPerm w j) → P.root' j lam.1 ≤ 0) ∧
      (¬ b.IsPos (P.weylGroupToPerm w j) → P.root' j lam.1 ≤ -1) := by
  obtain ⟨m, hm⟩ := P.root'_apply_apply_mem_of_mem_span ℤ lam.2 j
  have hm' : P.root' j lam.1 = (m : R) := by simpa using hm.symm
  have heval : P.root' j (P.coweightAct w⁻¹ a - lam.1) =
      P.root' (P.weylGroupToPerm w j) a - (m : R) := by
    rw [map_sub, P.root'_coweightAct, inv_inv, hm']
  rw [heval, hm']
  obtain ⟨ha1, _⟩ := (P.mem_fundamentalAlcove b).mp ha
  by_cases hpos : b.IsPos (P.weylGroupToPerm w j)
  · obtain ⟨h0, h1⟩ := (mem_fundamentalAlcove_iff_forall_isPos.mp ha) _ hpos
    simp only [hpos, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
    refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith⟩
    have hm_lt : (m : R) < 1 := by linarith
    have hm_z : m ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast hm_lt)
    exact_mod_cast hm_z
  · have h0 : P.root' (P.weylGroupToPerm w j) a < 0 := root'_neg_of_not_isPos ha1 hpos
    have hm1 : -1 < P.root' (P.weylGroupToPerm w j) a :=
      neg_one_lt_root'_of_mem_fundamentalAlcove ha _
    simp only [hpos, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
    refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith⟩
    have hm_lt : (m : R) < 0 := by linarith
    have hm_z : m ≤ -1 := Int.le_sub_one_of_lt (by exact_mod_cast hm_lt)
    exact_mod_cast hm_z

/-- Integer pairing characterization of `w t_λ ∈ W_af⁻`: `w t_λ` is a Grassmannian minimal coset
representative iff for every `β ∈ R⁺`, `β(λ) ≤ 0` when `w(β) ∈ R⁺` and `β(λ) ≤ -1` when
`w(β) ∈ R⁻`. -/
theorem isGrassmannianCosetRep_weylPointTrans_iff_intPair (w : P.weylGroup)
    (lam : P.corootSpan ℤ) :
    IsGrassmannianCosetRep P b (P.weylPointTrans w lam) ↔
      ∀ β ∈ posRoots P b,
        (b.IsPos (P.weylGroupToPerm w β) → P.root' β lam.1 ≤ 0) ∧
        (¬ b.IsPos (P.weylGroupToPerm w β) → P.root' β lam.1 ≤ -1) := by
  have ha := alcoveBasepoint_mem P b
  rw [isGrassmannianCosetRep_iff_inv_apply_mem_openDominantChamber P b _ ha,
    mem_openDominantChamber_iff_forall_mem_posRoots]
  change (∀ β ∈ posRoots P.flip b.flip,
    0 < P.root' β ((((P.weylPointTrans w lam)⁻¹ : P.affineWeylGroup) : N ≃ᵃ[R] N)
      (alcoveBasepoint P b))) ↔ _
  rw [P.weylPointTrans_inv_apply]
  refine forall_congr' fun β ↦ imp_congr ?_ (pos_root'_sub_iff_intPair P b w lam ha β)
  simp [mem_posRoots, Base.IsPos]

/-- Evaluation at `0 : N` identifies Grassmannian minimal coset representatives
`{u // IsGrassmannianCosetRep P b u}` bijectively with the coroot lattice `P.corootSpan ℤ`. -/
noncomputable def grassmannianCosetRepEquivCorootSpan :
    {u : P.affineWeylGroup // IsGrassmannianCosetRep P b u} ≃ P.corootSpan ℤ :=
  Equiv.ofBijective
    (fun u ↦ ⟨u.1.1 0, (P.mem_affineWeylGroup_iff.mp u.1.2).2⟩) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
      have h0 : u₁.1 0 = u₂.1 0 := congrArg Subtype.val h
      have hmem : u₁⁻¹ * u₂ ∈ (affineCoxeterSystem P b).parabolic (finiteSimpleSet P b) := by
        rw [parabolic_finiteSimpleSet_eq_range_weylToAffine P b]
        obtain ⟨⟨w', lam'⟩, heq⟩ := P.weylPointTransEquiv.surjective (u₁⁻¹ * u₂)
        have hfix : (u₁⁻¹ * u₂ : P.affineWeylGroup).1 0 = 0 := by
          change u₁.1.symm (u₂.1 0) = 0; rw [← h0, AffineEquiv.symm_apply_apply]
        have hlam0 : lam' = 0 := by
          have hf' : (P.weylPointTrans w' lam' : N ≃ᵃ[R] N) 0 = 0 := by
            rw [← P.weylPointTransEquiv_apply (w', lam'), heq]; exact hfix
          rw [P.weylPointTrans_apply_zero] at hf'
          exact Subtype.ext ((P.coweightAct w').injective (by simpa using hf'))
        exact ⟨w', by rw [← heq, P.weylPointTransEquiv_apply, hlam0, P.weylPointTrans_zero_right]⟩
      exact Subtype.ext (hu₁.eq_of_inv_mul_mem (affineCoxeterSystem P b) hu₂ hmem)
    · intro μ
      set g := P.corootTrans μ
      obtain ⟨⟨u, v⟩, ⟨hu, hv, hg_eq⟩, -⟩ :=
        (affineCoxeterSystem P b).existsUnique_isMinimalCosetRep_mul (finiteSimpleSet P b) g
      rw [parabolic_finiteSimpleSet_eq_range_weylToAffine P b] at hv
      obtain ⟨w, rfl⟩ := hv
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      have h0 := congrArg (fun f : P.affineWeylGroup ↦ f.1 0) hg_eq
      change (g : N ≃ᵃ[R] N) 0 = u.1 ((P.weylToAffine w : N ≃ᵃ[R] N) 0) at h0
      rw [P.corootTrans_apply, zero_add, P.weylToAffine_apply, map_zero] at h0
      exact h0.symm

@[simp] theorem grassmannianCosetRepEquivCorootSpan_apply
    (u : {u : P.affineWeylGroup // IsGrassmannianCosetRep P b u}) :
    (grassmannianCosetRepEquivCorootSpan P b u).1 = u.1.1 0 := (rfl)

/-- Strict length-orbit separation: if `u ∈ W_af⁻` and `g ∈ W_af` satisfy `ℓ(g) < ℓ(u)`, then
`g(0) ≠ u(0)`. -/
theorem apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep {g u : P.affineWeylGroup}
    (hu : IsGrassmannianCosetRep P b u)
    (hlt : (affineCoxeterSystem P b).length g < (affineCoxeterSystem P b).length u) :
    g.1 0 ≠ u.1 0 := by
  intro heq
  have hmem : u⁻¹ * g ∈ (affineCoxeterSystem P b).parabolic (finiteSimpleSet P b) := by
    rw [parabolic_finiteSimpleSet_eq_range_weylToAffine P b]
    obtain ⟨⟨w', lam'⟩, hgw⟩ := P.weylPointTransEquiv.surjective (u⁻¹ * g)
    have hfix : (u⁻¹ * g : P.affineWeylGroup).1 0 = 0 := by
      change u.1.symm (g.1 0) = 0; rw [heq, AffineEquiv.symm_apply_apply]
    have hlam0 : lam' = 0 := by
      have hf' : (P.weylPointTrans w' lam' : N ≃ᵃ[R] N) 0 = 0 := by
        rw [← P.weylPointTransEquiv_apply (w', lam'), hgw]; exact hfix
      rw [P.weylPointTrans_apply_zero] at hf'
      exact Subtype.ext ((P.coweightAct w').injective (by simpa using hf'))
    exact ⟨w', by rw [← hgw, P.weylPointTransEquiv_apply, hlam0, P.weylPointTrans_zero_right]⟩
  have hadd := (affineCoxeterSystem P b).length_mul_of_isMinimalCosetRep hu hmem
  have hg_eq : u * (u⁻¹ * g) = g := mul_inv_cancel_left u g
  rw [hg_eq] at hadd
  omega

/-- Root-set identity for Grassmannian coset representatives: for `w t_λ ∈ W_af⁻` and
`a ∈ fundamentalAlcove P b`, `{α : ι | 0 < α(w(λ) - a)} = -w(R⁺)`. -/
theorem posEvalSet_weylPointTrans_eq {w : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    {a : N} (ha : a ∈ fundamentalAlcove P b) :
    {α : ι | 0 < P.root' α (P.coweightAct w lam.1 - a)} =
      (fun β ↦ P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β)) ''
        posRoots P b := by
  have hdom :
      P.coweightAct w⁻¹ (a - P.coweightAct w lam.1) ∈ openDominantChamber P.flip b.flip := by
    rw [← P.weylPointTrans_inv_apply_eq_sub]
    exact (isGrassmannianCosetRep_iff_inv_apply_mem_openDominantChamber P b _ ha).mp hu
  let := P.indexNeg
  ext α
  simp only [Set.mem_ofPred_eq, mem_image, mem_posRoots]
  constructor
  · intro hpos_eval
    set β := -(P.weylGroupToPerm w⁻¹ α)
    have hα : P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β) = α := by
      change -(P.weylGroupToPerm w (-(P.weylGroupToPerm w⁻¹ α))) = α
      rw [P.weylGroupToPerm_neg, neg_neg, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel,
        map_one]
      rfl
    refine ⟨β, ?_, hα⟩
    by_contra hnotpos
    have hneg_pos : -β ∈ posRoots P.flip b.flip := by
      have : b.IsPos (-β) := (Base.IsPos.neg_iff_not b β).mpr hnotpos
      simpa [mem_posRoots, Base.IsPos] using this
    have hp := coroot'_pos_of_mem_posRoots P.flip b.flip hdom hneg_pos
    have hneg_β : -β = P.weylGroupToPerm w⁻¹ α := neg_neg _
    change 0 < P.root' (-β) (P.coweightAct w⁻¹ (a - P.coweightAct w lam.1)) at hp
    rw [hneg_β, P.root'_weylGroupToPerm_coweightAct, map_sub] at hp
    have hp' : 0 < P.root' α (P.coweightAct w lam.1) - P.root' α a := by
      simpa [map_sub] using hpos_eval
    linarith
  · rintro ⟨β, hβpos, rfl⟩
    have hflip : β ∈ posRoots P.flip b.flip := by simpa [mem_posRoots, Base.IsPos] using hβpos
    have hp := coroot'_pos_of_mem_posRoots P.flip b.flip hdom hflip
    change 0 < P.root' β (P.coweightAct w⁻¹ (a - P.coweightAct w lam.1)) at hp
    rw [P.root'_coweightAct, inv_inv, map_sub] at hp
    rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, map_sub]
    linarith

end GrassmannianCosetRep

/-! ### 4. Concrete type `A₂` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses on the rational `A₂` root system (`SL₃`):
1. `1 ∈ W_af⁻`, whereas `s_{α₀} ∉ W_af⁻`;
2. for `J = {α₀}`, `(1, 0) ∈ (W^J)_af` and `C_J(1, 0)` hold, whereas `(1, -α₀^∨) ∉ (W^J)_af`;
3. `P.coroot α₀ + 2 • P.coroot α₁` is a parabolic coweight for `J = {α₀}`, whereas `0` is not. -/
theorem a2_parabolicAffine_grassmannian_witness :
    let ht : (DynkinType.A 2).Valid := by decide
    let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let P := (DynkinType.A 2).rationalRootSystem ht
    let b := (DynkinType.A 2).rationalBase ht
    let e := (DynkinType.A 2).simpleSupportEquiv ht
    let α₀ : b.support := e ⟨0, by decide⟩
    let α₁ : b.support := e ⟨1, by decide⟩
    let J₀ : Set b.support := {α₀}
    let negCoroot₀ : P.corootSpan ℤ :=
      ⟨-P.coroot α₀.1, neg_mem (subset_span (mem_range_self α₀.1))⟩
    IsGrassmannianCosetRep P b 1 ∧
      ¬ IsGrassmannianCosetRep P b (P.weylToAffine (weylGroup.ofIdx P α₀.1)) ∧
      b.IsParabolicAffine J₀ 1 0 ∧
      b.IsParabolicRootCondition J₀ 1 0 ∧
      ¬ b.IsParabolicAffine J₀ 1 negCoroot₀ ∧
      b.IsParabolicCoweight J₀ (P.coroot α₀.1 + 2 • P.coroot α₁.1) ∧
      ¬ b.IsParabolicCoweight J₀ 0 := by
  have ht : (DynkinType.A 2).Valid := by decide
  let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
  let P := (DynkinType.A 2).rationalRootSystem ht
  let b := (DynkinType.A 2).rationalBase ht
  let e := (DynkinType.A 2).simpleSupportEquiv ht
  let α₀ : b.support := e ⟨0, by decide⟩
  let α₁ : b.support := e ⟨1, by decide⟩
  let J₀ : Set b.support := {α₀}
  let negCoroot₀ : P.corootSpan ℤ :=
    ⟨-P.coroot α₀.1, neg_mem (subset_span (mem_range_self α₀.1))⟩
  have hnot_grass : ¬ IsGrassmannianCosetRep P b (P.weylToAffine (weylGroup.ofIdx P α₀.1)) := by
    intro h
    rw [← P.weylPointTrans_zero_right,
      isGrassmannianCosetRep_weylPointTrans_iff_intPair] at h
    have hα0_pos : α₀.1 ∈ posRoots P b :=
      (mem_posRoots P b α₀.1).mpr (b.isPos_of_mem_support α₀.2)
    have hneg_not_pos : ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P α₀.1) α₀.1) := by
      rw [weylGroupToPerm_ofIdx_apply]
      intro hp
      have h1 : 0 < b.height (P.reflectionPerm α₀.1 α₀.1) := b.isPos_iff.mp hp
      have h2 : 0 < b.height α₀.1 := b.isPos_iff.mp (b.isPos_of_mem_support α₀.2)
      have hn := b.height_reflectionPerm_self α₀.1
      change b.height (P.reflectionPerm α₀.1 α₀.1) = -b.height α₀.1 at hn
      rw [hn] at h1; omega
    have hle := (h α₀.1 hα0_pos).2 hneg_not_pos
    rw [Submodule.coe_zero, map_zero] at hle; norm_num at hle
  have hnot_pa : ¬ b.IsParabolicAffine J₀ 1 negCoroot₀ := by
    intro h
    have hmem : α₀.1 ∈ b.leviPosRoots J₀ := b.mem_leviPosRoots_of_mem (mem_singleton α₀)
    have hp : b.IsPos (P.weylGroupToPerm 1 α₀.1) := by
      rw [map_one]; exact b.isPos_of_mem_support α₀.2
    have h0 := (h α₀.1 hmem).2 hp
    have heval : P.root' α₀.1 negCoroot₀.1 = -2 := by
      change P.root' α₀.1 (-P.coroot α₀.1) = -2
      rw [map_neg, P.root'_coroot_eq_pairing, P.pairing_same]
    rw [heval] at h0; norm_num at h0
  have hpair01 : P.pairing α₀.1 α₁.1 = -1 := by
    have hM :=
      DynkinType.cartanMatrix_rationalBase (DynkinType.A 2) ht ⟨0, by decide⟩ ⟨1, by decide⟩
    have hA : (DynkinType.A 2).cartanMatrix ⟨0, by decide⟩ ⟨1, by decide⟩ = -1 := by
      rw [DynkinType.cartanMatrix_A 2]; decide
    have hp : P.pairingIn ℤ α₀.1 α₁.1 = -1 := hM.trans hA
    rw [← P.algebraMap_pairingIn ℤ α₀.1 α₁.1, hp]; norm_num
  have hpair10 : P.pairing α₁.1 α₀.1 = -1 := by
    have hM :=
      DynkinType.cartanMatrix_rationalBase (DynkinType.A 2) ht ⟨1, by decide⟩ ⟨0, by decide⟩
    have hA : (DynkinType.A 2).cartanMatrix ⟨1, by decide⟩ ⟨0, by decide⟩ = -1 := by
      rw [DynkinType.cartanMatrix_A 2]; decide
    have hp : P.pairingIn ℤ α₁.1 α₀.1 = -1 := hM.trans hA
    rw [← P.algebraMap_pairingIn ℤ α₁.1 α₀.1, hp]; norm_num
  have hcoweight : b.IsParabolicCoweight J₀ (P.coroot α₀.1 + 2 • P.coroot α₁.1) := by
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [mem_singleton_iff] at hj; subst hj
      rw [map_add, map_nsmul, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing, P.pairing_same,
        hpair01, nsmul_eq_mul]; norm_num
    · obtain ⟨k, hk⟩ := e.surjective i
      subst hk
      fin_cases k
      · exact (hi (mem_singleton _)).elim
      · change 0 < P.root' α₁.1 (P.coroot α₀.1 + 2 • P.coroot α₁.1)
        rw [map_add, map_nsmul, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing, hpair10,
          P.pairing_same, nsmul_eq_mul]; norm_num
  have hnot_coweight : ¬ b.IsParabolicCoweight J₀ 0 := by
    intro h
    have hnotmem : α₁ ∉ J₀ := by
      rw [mem_singleton_iff]; intro heq; have := e.injective heq; simp at this
    have hp := h.2 α₁ hnotmem
    rw [map_zero] at hp
    exact lt_irrefl 0 hp
  exact ⟨isGrassmannianCosetRep_one P b, hnot_grass, b.isParabolicAffine_one_zero J₀,
    (b.isParabolicRootCondition_iff_isParabolicAffine J₀ 1 0).mpr (b.isParabolicAffine_one_zero J₀),
    hnot_pa, hcoweight, hnot_coweight⟩

end Witnesses

end AffineCoxeter

end RootPairing
