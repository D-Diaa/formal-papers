module

public import PaperLib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.GroupExtension.CompatibleLifts.Character

import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# Wells Exact Sequence and Compatible Lifts Bridge for Group Extensions

This module constructs the general Wells derivation kernel $Z^1(G, Z(N))$ for an arbitrary group
extension $1 \to N \xrightarrow{i} E \xrightarrow{p} G \to 1$ without assuming centrality of $S$ or
commutativity of $N$, bridges it to compatible lifts of a quotient action
$\rho : A \to* \mathrm{Aut}(G)$, specializes to central extensions and character twists,
establishes torsor structure on fibers and conjugation equivariance, proves functoriality under
equivalences of extensions and splitting for trivial-action semidirect and direct products, and
provides concrete central and non-central witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `GroupTheory.PermWreathWellsInterop.centerConjAct`: canonical outer conjugation action of $G$ on
  the center $Z(N) = \mathrm{Subgroup.center}\, N$.
* `GroupTheory.PermWreathWellsInterop.extensionDerivationSubgroup`: the subgroup $Z^1(G, Z(N))$ of
  $1$-cocycles for `centerConjAct`.
* `GroupTheory.PermWreathWellsInterop.derivationTwist`: homomorphism sending a $1$-cocycle to an
  automorphism of $E$ fixing $N$ and inducing the identity on $G$.
* `GroupTheory.PermWreathWellsInterop.wellsDerivationToCompatibleLifts`,
  `GroupTheory.PermWreathWellsInterop.wellsKernelEquiv`,
  `GroupTheory.PermWreathWellsInterop.wellsExactSequence_derivation_kernel`,
  `GroupTheory.PermWreathWellsInterop.wellsCompatibleLiftsExtension`: exactness of
  $1 \to Z^1(G, Z(N)) \to \mathrm{compatibleLifts}(S, \rho) \to A$.
* `GroupTheory.PermWreathWellsInterop.centralExtensionDerivationEquivHom`,
  `GroupTheory.PermWreathWellsInterop.centralExtension_compatibleLifts_kernel`: central extension
  bridge to `GroupExtension.compatibleLiftsCharacterTwist` and
  `GroupExtension.compatibleLiftsKernelEquiv`.
* `GroupTheory.PermWreathWellsInterop.derivationTwist_torsor_on_compatibleLifts`,
  `GroupTheory.PermWreathWellsInterop.characterTwist_torsor_on_compatibleLifts`,
  `GroupTheory.PermWreathWellsInterop.compatibleLiftsFiberEquivDerivation`,
  `GroupTheory.PermWreathWellsInterop.compatibleLiftsFiberEquivHom`,
  `GroupTheory.PermWreathWellsInterop.derivationTwist_conj_compatibleLifts`: torsor structure on
  fibers and conjugation equivariance.
* `GroupTheory.PermWreathWellsInterop.compatibleLiftsEquivOfExtensionEquiv`,
  `GroupTheory.PermWreathWellsInterop.prodCompatibleLiftsSplitting`,
  `GroupTheory.PermWreathWellsInterop.semidirectOneCompatibleLiftsSection`,
  `GroupTheory.PermWreathWellsInterop.semidirectOne_compatibleLifts_split`: equivalence
  functoriality and splittings for direct and trivial-action semidirect products.
-/

public section

namespace GroupTheory.PermWreathWellsInterop

open GroupExtension
open scoped IsMulCommutative

section GeneralWellsKernel

variable {N E G A : Type*} [Group N] [Group E] [Group G] [Group A]

/-- Restrict `S.conjAct e : MulAut N` to the characteristic subgroup `Subgroup.center N`. -/
private noncomputable def conjActOnCenter (S : GroupExtension N E G) (e : E) :
    MulAut (Subgroup.center N) where
  toFun z := ⟨S.conjAct e z, MulEquivClass.apply_mem_center (S.conjAct e) z.2⟩
  invFun z := ⟨(S.conjAct e).symm z, MulEquivClass.apply_mem_center (S.conjAct e).symm z.2⟩
  left_inv z := Subtype.ext ((S.conjAct e).symm_apply_apply z)
  right_inv z := Subtype.ext ((S.conjAct e).apply_symm_apply z)
  map_mul' z₁ z₂ := Subtype.ext ((S.conjAct e).map_mul z₁ z₂)

private noncomputable def conjActOnCenterHom (S : GroupExtension N E G) :
    E →* MulAut (Subgroup.center N) where
  toFun := conjActOnCenter S
  map_one' := by
    ext z
    simp [conjActOnCenter]
  map_mul' e₁ e₂ := by
    ext z
    simp [conjActOnCenter]

private theorem ker_rightHom_le_ker_conjActOnCenterHom (S : GroupExtension N E G) :
    S.rightHom.ker ≤ (conjActOnCenterHom S).ker := by
  intro e he
  rw [← S.range_inl_eq_ker_rightHom] at he
  obtain ⟨n, rfl⟩ := he
  rw [MonoidHom.mem_ker]
  ext z
  simp only [conjActOnCenterHom, conjActOnCenter, MonoidHom.coe_mk, OneHom.coe_mk,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.one_apply]
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← map_mul, ← map_inv, ← map_mul, Subgroup.mem_center_iff.mp z.2 n,
    mul_inv_cancel_right]

/-- The canonical outer conjugation action of $G$ on $Z(N) = \mathrm{Subgroup.center}\, N$ for an
arbitrary group extension $1 \to N \xrightarrow{i} E \xrightarrow{p} G \to 1$. -/
noncomputable def centerConjAct (S : GroupExtension N E G) :
    G →* MulAut (Subgroup.center N) :=
  S.rightHom.liftOfSurjective S.rightHom_surjective
    ⟨conjActOnCenterHom S, ker_rightHom_le_ker_conjActOnCenterHom S⟩

/-- Evaluating `centerConjAct S` at `S.rightHom e` on a central element $z \in Z(N)$ agrees with
`S.conjAct e z`. -/
@[simp]
theorem centerConjAct_rightHom_apply (S : GroupExtension N E G) (e : E)
    (z : Subgroup.center N) :
    ((centerConjAct S (S.rightHom e) z : Subgroup.center N) : N) = S.conjAct e z := by
  simp [centerConjAct, conjActOnCenterHom, conjActOnCenter]

/-- In $E$, conjugating $S.\mathrm{inl}(z)$ by $e$ for $z \in Z(N)$ is given by
`centerConjAct S (S.rightHom e) z`. -/
theorem inl_centerConjAct_rightHom (S : GroupExtension N E G) (e : E)
    (z : Subgroup.center N) :
    S.inl ((centerConjAct S (S.rightHom e) z : Subgroup.center N) : N) =
      e * S.inl z * e⁻¹ := by
  rw [centerConjAct_rightHom_apply, S.inl_conjAct_comm]

/-- For a central group extension, the canonical outer action `centerConjAct S` is trivial. -/
theorem centerConjAct_eq_one_of_isCentral {S : GroupExtension N E G} (hS : S.IsCentral) :
    centerConjAct S = 1 := by
  ext g z
  obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  rw [centerConjAct_rightHom_apply, (S.isCentral_iff_conjAct_eq_one.mp hS)]
  simp

/-- Equivalence of group extensions preserves `centerConjAct`. -/
theorem equiv_centerConjAct_eq {E₁ E₂ : Type*} [Group E₁] [Group E₂]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G} (F : S₁.Equiv S₂) :
    centerConjAct S₂ = centerConjAct S₁ := by
  ext g z
  obtain ⟨e, rfl⟩ := S₁.rightHom_surjective g
  calc
    ((centerConjAct S₂ (S₁.rightHom e) z : Subgroup.center N) : N)
        = ((centerConjAct S₂ (S₂.rightHom (F e)) z : Subgroup.center N) : N) := by
      rw [F.rightHom_map]
    _ = S₂.conjAct (F e) z := centerConjAct_rightHom_apply S₂ (F e) z
    _ = S₁.conjAct e z := by
      apply S₂.inl_injective
      rw [S₂.inl_conjAct_comm, ← F.map_inl, ← F.map_inl, ← map_inv, ← map_mul, ← map_mul,
        S₁.inl_conjAct_comm]
    _ = ((centerConjAct S₁ (S₁.rightHom e) z : Subgroup.center N) : N) :=
      (centerConjAct_rightHom_apply S₁ e z).symm

/-- The subgroup $Z^1(G, Z(N))$ of multiplicative $1$-cocycles $d : G \to Z(N)$ for the outer
action `centerConjAct S`, satisfying $d(g_1 g_2) = d(g_1) \cdot (g_1 \cdot d(g_2))$. -/
noncomputable def extensionDerivationSubgroup (S : GroupExtension N E G) :
    Subgroup (G → Subgroup.center N) where
  carrier := {d | ∀ g₁ g₂ : G, d (g₁ * g₂) = d g₁ * centerConjAct S g₁ (d g₂)}
  one_mem' g₁ g₂ := by simp
  mul_mem' {d₁ d₂} hd₁ hd₂ g₁ g₂ := by
    simp only [Pi.mul_apply, hd₁ g₁ g₂, hd₂ g₁ g₂, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' {d} hd g₁ g₂ := by
    simp only [Pi.inv_apply, hd g₁ g₂, mul_inv, map_inv]

/-- Carrier characterization of `extensionDerivationSubgroup S`. -/
theorem extensionDerivationSubgroup_def (S : GroupExtension N E G) :
    (extensionDerivationSubgroup S : Set (G → Subgroup.center N)) =
      {d | ∀ g₁ g₂ : G, d (g₁ * g₂) = d g₁ * centerConjAct S g₁ (d g₂)} := by
  rfl

/-- Membership in `extensionDerivationSubgroup S` is the $1$-cocycle identity for
`centerConjAct S`. -/
@[simp]
theorem mem_extensionDerivationSubgroup_iff (S : GroupExtension N E G)
    (d : G → Subgroup.center N) :
    d ∈ extensionDerivationSubgroup S ↔
      ∀ g₁ g₂ : G, d (g₁ * g₂) = d g₁ * centerConjAct S g₁ (d g₂) := by
  rfl

/-- Extensionality for derivations in `extensionDerivationSubgroup S`. -/
theorem derivation_ext {S : GroupExtension N E G} {d₁ d₂ : extensionDerivationSubgroup S}
    (h : ∀ g : G, d₁.1 g = d₂.1 g) : d₁ = d₂ :=
  Subtype.ext (funext h)

/-- Every $1$-cocycle in `extensionDerivationSubgroup S` sends $1 \in G$ to $1 \in Z(N)$. -/
@[simp]
theorem derivation_apply_one (S : GroupExtension N E G) (d : extensionDerivationSubgroup S) :
    d.1 1 = 1 := by
  have h := d.2 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (by simpa only [mul_one] using h.symm)

/-- Multiplicative $1$-cocycle law for elements of `extensionDerivationSubgroup S`. -/
theorem derivation_apply_mul (S : GroupExtension N E G) (d : extensionDerivationSubgroup S)
    (g₁ g₂ : G) :
    d.1 (g₁ * g₂) = d.1 g₁ * centerConjAct S g₁ (d.1 g₂) :=
  d.2 g₁ g₂

/-- Evaluation of a $1$-cocycle in `extensionDerivationSubgroup S` at $g^{-1}$. -/
theorem derivation_apply_inv (S : GroupExtension N E G) (d : extensionDerivationSubgroup S)
    (g : G) :
    d.1 g⁻¹ = (centerConjAct S g⁻¹ (d.1 g))⁻¹ := by
  have h := d.2 g⁻¹ g
  rw [inv_mul_cancel, derivation_apply_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- Equivalence of group extensions leaves `extensionDerivationSubgroup` unchanged. -/
theorem equiv_extensionDerivationSubgroup_eq {E₁ E₂ : Type*} [Group E₁] [Group E₂]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G} (F : S₁.Equiv S₂) :
    extensionDerivationSubgroup S₂ = extensionDerivationSubgroup S₁ := by
  ext d
  simp [equiv_centerConjAct_eq F]

/-- A $1$-cocycle $d \in Z^1(G, Z(N))$ twists $E$ by the automorphism
$e \mapsto S.\mathrm{inl}(d(S.\mathrm{rightHom}(e))) \cdot e$. -/
noncomputable def derivationTwist (S : GroupExtension N E G) :
    extensionDerivationSubgroup S →* MulAut E where
  toFun d :=
    { toFun := fun e ↦ S.inl (d.1 (S.rightHom e) : N) * e
      invFun := fun e ↦ S.inl ((d.1 (S.rightHom e) : N)⁻¹) * e
      left_inv := fun e ↦ by
        simp only [map_mul, S.rightHom_inl, one_mul, map_inv, inv_mul_cancel_left]
      right_inv := fun e ↦ by
        simp only [map_mul, map_inv, S.rightHom_inl, inv_one, one_mul, mul_inv_cancel_left]
      map_mul' := fun e₁ e₂ ↦ by
        simp only [map_mul, derivation_apply_mul, Subgroup.coe_mul, centerConjAct_rightHom_apply,
          S.inl_conjAct_comm]
        group }
  map_one' := by
    ext e
    simp
  map_mul' d₁ d₂ := by
    ext e
    simp [MulAut.mul_apply, mul_assoc]

/-- Function-level unfolding of `derivationTwist S d`. -/
theorem derivationTwist_def (S : GroupExtension N E G) (d : extensionDerivationSubgroup S) :
    (derivationTwist S d : E → E) = fun e ↦ S.inl (d.1 (S.rightHom e) : N) * e := by
  rfl

/-- Pointwise evaluation of `derivationTwist S d`. -/
@[simp]
theorem derivationTwist_apply (S : GroupExtension N E G) (d : extensionDerivationSubgroup S)
    (e : E) :
    derivationTwist S d e = S.inl (d.1 (S.rightHom e) : N) * e := by
  rfl

/-- Pointwise evaluation of the inverse of `derivationTwist S d`. -/
@[simp]
theorem derivationTwist_symm_apply (S : GroupExtension N E G) (d : extensionDerivationSubgroup S)
    (e : E) :
    (derivationTwist S d).symm e = S.inl ((d.1 (S.rightHom e) : N)⁻¹) * e := by
  rfl

/-- `derivationTwist S d` fixes the included kernel $S.\mathrm{inl}(N)$ pointwise. -/
theorem derivationTwist_inl (S : GroupExtension N E G) (d : extensionDerivationSubgroup S)
    (n : N) :
    derivationTwist S d (S.inl n) = S.inl n := by
  simp

/-- `derivationTwist S d` preserves the projection `S.rightHom`. -/
theorem rightHom_derivationTwist (S : GroupExtension N E G) (d : extensionDerivationSubgroup S)
    (e : E) :
    S.rightHom (derivationTwist S d e) = S.rightHom e := by
  simp

/-- `derivationTwist S` is injective. -/
theorem derivationTwist_injective (S : GroupExtension N E G) :
    Function.Injective (derivationTwist S) := by
  intro d₁ d₂ h
  apply derivation_ext
  intro g
  obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  have he := DFunLike.congr_fun h e
  simp only [derivationTwist_apply] at he
  exact Subtype.ext (S.inl_injective (mul_right_cancel he))

/-- The canonical injection $Z^1(G, Z(N)) \to* S.\mathrm{compatibleLifts}\,\rho$ landing in the
kernel of `compatibleLiftsProjection`. -/
noncomputable def wellsDerivationToCompatibleLifts (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    extensionDerivationSubgroup S →* S.compatibleLifts ρ where
  toFun d := ⟨(derivationTwist S d, 1), by
    rw [mem_compatibleLifts]
    exact ⟨derivationTwist_inl S d, fun e ↦ by simp⟩⟩
  map_one' := compatibleLifts_ext S ρ (by simp) (by simp)
  map_mul' d₁ d₂ := compatibleLifts_ext S ρ (by simp) (by simp)

@[simp]
theorem compatibleLiftsToMulAut_wellsDerivationToCompatibleLifts (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (d : extensionDerivationSubgroup S) :
    compatibleLiftsToMulAut S ρ (wellsDerivationToCompatibleLifts S ρ d) = derivationTwist S d := by
  simp [wellsDerivationToCompatibleLifts]

@[simp]
theorem compatibleLiftsProjection_wellsDerivationToCompatibleLifts (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (d : extensionDerivationSubgroup S) :
    compatibleLiftsProjection S ρ (wellsDerivationToCompatibleLifts S ρ d) = 1 := by
  simp [wellsDerivationToCompatibleLifts]

/-- `wellsDerivationToCompatibleLifts S ρ` is injective. -/
theorem wellsDerivationToCompatibleLifts_injective (S : GroupExtension N E G)
    (ρ : A →* MulAut G) :
    Function.Injective (wellsDerivationToCompatibleLifts S ρ) := by
  intro d₁ d₂ h
  apply derivationTwist_injective S
  simpa using congrArg (compatibleLiftsToMulAut S ρ) h

private noncomputable def kernelDisplacement (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) (e : E) : N :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨compatibleLiftsToMulAut S ρ x.1 e * e⁻¹, by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, rightHom_compatibleLiftsToMulAut,
        MonoidHom.mem_ker.mp x.2, map_one, MulAut.one_apply, mul_inv_cancel]⟩

private theorem inl_kernelDisplacement (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) (e : E) :
    S.inl (kernelDisplacement S ρ x e) = compatibleLiftsToMulAut S ρ x.1 e * e⁻¹ :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

private theorem kernelDisplacement_mem_center (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) (e : E) :
    kernelDisplacement S ρ x e ∈ Subgroup.center N := by
  rw [Subgroup.mem_center_iff]
  intro m
  obtain ⟨n, rfl⟩ := (S.conjAct e).surjective m
  let φ := compatibleLiftsToMulAut S ρ x.1
  have hfix : φ (e * S.inl n * e⁻¹) = e * S.inl n * e⁻¹ := by
    rw [← S.inl_conjAct_comm]
    exact compatibleLiftsToMulAut_inl S ρ x.1 (S.conjAct e n)
  have hmul : φ e = S.inl (kernelDisplacement S ρ x e) * e := by
    rw [inl_kernelDisplacement, inv_mul_cancel_right]
  have hconj : φ (e * S.inl n * e⁻¹) =
      S.inl (kernelDisplacement S ρ x e) * S.inl (S.conjAct e n) *
        (S.inl (kernelDisplacement S ρ x e))⁻¹ := by
    calc
      φ (e * S.inl n * e⁻¹)
          = φ e * φ (S.inl n) * (φ e)⁻¹ := by simp only [map_mul, map_inv]
      _ = (S.inl (kernelDisplacement S ρ x e) * e) * S.inl n *
            (S.inl (kernelDisplacement S ρ x e) * e)⁻¹ := by
        rw [compatibleLiftsToMulAut_inl, hmul]
      _ = S.inl (kernelDisplacement S ρ x e) * (e * S.inl n * e⁻¹) *
            (S.inl (kernelDisplacement S ρ x e))⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      _ = S.inl (kernelDisplacement S ρ x e) * S.inl (S.conjAct e n) *
            (S.inl (kernelDisplacement S ρ x e))⁻¹ := by
        rw [S.inl_conjAct_comm]
  have hinj : S.conjAct e n =
      kernelDisplacement S ρ x e * S.conjAct e n * (kernelDisplacement S ρ x e)⁻¹ := by
    apply S.inl_injective
    rw [map_mul, map_mul, map_inv, ← hconj, hfix, S.inl_conjAct_comm]
  exact eq_mul_inv_iff_mul_eq.mp hinj

private theorem kernelDisplacement_eq_of_rightHom_eq (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (x : (compatibleLiftsProjection S ρ).ker) {e₁ e₂ : E}
    (h : S.rightHom e₁ = S.rightHom e₂) :
    kernelDisplacement S ρ x e₁ = kernelDisplacement S ρ x e₂ := by
  obtain ⟨n₀, rfl⟩ := (S.rightHom_eq_iff e₁ e₂).mp h
  apply S.inl_injective
  rw [inl_kernelDisplacement, inl_kernelDisplacement, map_mul, compatibleLiftsToMulAut_inl,
    mul_inv_rev]
  have hcomm := Subgroup.mem_center_iff.mp (kernelDisplacement_mem_center S ρ x e₂) n₀
  have hinl : S.inl n₀ * S.inl (kernelDisplacement S ρ x e₂) * (S.inl n₀)⁻¹ =
      S.inl (kernelDisplacement S ρ x e₂) := by
    rw [← map_mul, hcomm, map_mul, mul_inv_cancel_right]
  rw [inl_kernelDisplacement] at hinl
  calc
    S.inl n₀ * compatibleLiftsToMulAut S ρ x.1 e₂ * (e₂⁻¹ * (S.inl n₀)⁻¹)
        = S.inl n₀ * (compatibleLiftsToMulAut S ρ x.1 e₂ * e₂⁻¹) * (S.inl n₀)⁻¹ := by
      simp only [mul_assoc]
    _ = compatibleLiftsToMulAut S ρ x.1 e₂ * e₂⁻¹ := hinl

private noncomputable def kernelDisplacementCocycleFun (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (x : (compatibleLiftsProjection S ρ).ker) (g : G) :
    Subgroup.center N :=
  ⟨kernelDisplacement S ρ x (Classical.choose (S.rightHom_surjective g)),
    kernelDisplacement_mem_center S ρ x _⟩

private theorem kernelDisplacementCocycleFun_rightHom (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (x : (compatibleLiftsProjection S ρ).ker) (e : E) :
    kernelDisplacementCocycleFun S ρ x (S.rightHom e) =
      ⟨kernelDisplacement S ρ x e, kernelDisplacement_mem_center S ρ x e⟩ := by
  apply Subtype.ext
  exact kernelDisplacement_eq_of_rightHom_eq S ρ x
    (Classical.choose_spec (S.rightHom_surjective (S.rightHom e)))

private theorem kernelDisplacementCocycleFun_mem (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) :
    kernelDisplacementCocycleFun S ρ x ∈ extensionDerivationSubgroup S := by
  rw [mem_extensionDerivationSubgroup_iff]
  intro g₁ g₂
  obtain ⟨e₁, rfl⟩ := S.rightHom_surjective g₁
  obtain ⟨e₂, rfl⟩ := S.rightHom_surjective g₂
  rw [← map_mul S.rightHom, kernelDisplacementCocycleFun_rightHom,
    kernelDisplacementCocycleFun_rightHom, kernelDisplacementCocycleFun_rightHom]
  apply Subtype.ext
  rw [Subgroup.coe_mul, centerConjAct_rightHom_apply]
  apply S.inl_injective
  rw [map_mul, inl_kernelDisplacement, inl_kernelDisplacement, S.inl_conjAct_comm,
    inl_kernelDisplacement, map_mul, mul_inv_rev]
  calc
    compatibleLiftsToMulAut S ρ x.1 e₁ * compatibleLiftsToMulAut S ρ x.1 e₂ * (e₂⁻¹ * e₁⁻¹)
        = (compatibleLiftsToMulAut S ρ x.1 e₁ * e₁⁻¹) *
            (e₁ * (compatibleLiftsToMulAut S ρ x.1 e₂ * e₂⁻¹) * e₁⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]

/-- Recover the $1$-cocycle in `extensionDerivationSubgroup S` from any lift in the kernel of
`compatibleLiftsProjection`. -/
noncomputable def wellsKernelDerivation (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) :
    extensionDerivationSubgroup S :=
  ⟨kernelDisplacementCocycleFun S ρ x, kernelDisplacementCocycleFun_mem S ρ x⟩

/-- In $E$, the $1$-cocycle recovered by `wellsKernelDerivation` satisfies
$S.\mathrm{inl}(\delta(p(e))) = x(e) e^{-1}$. -/
@[simp]
theorem inl_wellsKernelDerivation_rightHom (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) (e : E) :
    S.inl ((wellsKernelDerivation S ρ x).1 (S.rightHom e) : N) =
      compatibleLiftsToMulAut S ρ x.1 e * e⁻¹ := by
  change S.inl ((kernelDisplacementCocycleFun S ρ x (S.rightHom e) : Subgroup.center N) : N) = _
  rw [kernelDisplacementCocycleFun_rightHom, Subgroup.coe_mk, inl_kernelDisplacement]

private noncomputable def wellsDerivationToKernel (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    extensionDerivationSubgroup S →* (compatibleLiftsProjection S ρ).ker :=
  (wellsDerivationToCompatibleLifts S ρ).codRestrict _
    (compatibleLiftsProjection_wellsDerivationToCompatibleLifts S ρ)

private theorem wellsKernelDerivation_wellsDerivationToKernel (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (d : extensionDerivationSubgroup S) :
    wellsKernelDerivation S ρ ⟨wellsDerivationToCompatibleLifts S ρ d,
      compatibleLiftsProjection_wellsDerivationToCompatibleLifts S ρ d⟩ = d := by
  apply derivation_ext
  intro g
  obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  apply Subtype.ext
  apply S.inl_injective
  rw [inl_wellsKernelDerivation_rightHom, compatibleLiftsToMulAut_wellsDerivationToCompatibleLifts,
    derivationTwist_apply, mul_inv_cancel_right]

private theorem wellsDerivationToCompatibleLifts_wellsKernelDerivation (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (x : (compatibleLiftsProjection S ρ).ker) :
    wellsDerivationToCompatibleLifts S ρ (wellsKernelDerivation S ρ x) = x.1 := by
  apply compatibleLifts_ext S ρ
  · ext e
    rw [compatibleLiftsToMulAut_wellsDerivationToCompatibleLifts, derivationTwist_apply,
      inl_wellsKernelDerivation_rightHom, inv_mul_cancel_right]
  · rw [compatibleLiftsProjection_wellsDerivationToCompatibleLifts]
    exact (MonoidHom.mem_ker.mp x.2).symm

/-- Canonical group isomorphism $Z^1(G, Z(N)) \simeq* \ker(\mathrm{compatibleLiftsProjection})$
for any group extension $S$ and quotient action $\rho$. -/
noncomputable def wellsKernelEquiv (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    extensionDerivationSubgroup S ≃* (compatibleLiftsProjection S ρ).ker where
  toFun := wellsDerivationToKernel S ρ
  invFun := wellsKernelDerivation S ρ
  left_inv := wellsKernelDerivation_wellsDerivationToKernel S ρ
  right_inv x := Subtype.ext (wellsDerivationToCompatibleLifts_wellsKernelDerivation S ρ x)
  map_mul' d₁ d₂ := (wellsDerivationToKernel S ρ).map_mul d₁ d₂

@[simp]
theorem coe_wellsKernelEquiv_apply (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (d : extensionDerivationSubgroup S) :
    (wellsKernelEquiv S ρ d : S.compatibleLifts ρ) = wellsDerivationToCompatibleLifts S ρ d := by
  rfl

@[simp]
theorem wellsKernelEquiv_symm_apply (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : (compatibleLiftsProjection S ρ).ker) :
    (wellsKernelEquiv S ρ).symm x = wellsKernelDerivation S ρ x := by
  rfl

@[simp]
theorem wellsKernelDerivation_mul (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x y : (compatibleLiftsProjection S ρ).ker) :
    wellsKernelDerivation S ρ (x * y) =
      wellsKernelDerivation S ρ x * wellsKernelDerivation S ρ y :=
  (wellsKernelEquiv S ρ).symm.map_mul x y

@[simp]
theorem wellsKernelDerivation_one (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    wellsKernelDerivation S ρ 1 = 1 :=
  (wellsKernelEquiv S ρ).symm.map_one

/-- The range of `wellsDerivationToCompatibleLifts` equals the kernel of
`compatibleLiftsProjection`. -/
theorem range_wellsDerivationToCompatibleLifts (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    (wellsDerivationToCompatibleLifts S ρ).range = (compatibleLiftsProjection S ρ).ker := by
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨d, rfl⟩
    exact compatibleLiftsProjection_wellsDerivationToCompatibleLifts S ρ d
  · exact ⟨wellsKernelDerivation S ρ ⟨x, hx⟩,
      wellsDerivationToCompatibleLifts_wellsKernelDerivation S ρ ⟨x, hx⟩⟩

/-- Exactness of the Wells derivation kernel
$1 \to Z^1(G, Z(N)) \to S.\mathrm{compatibleLifts}\,\rho \to A$ for an arbitrary group extension
$S$. -/
theorem wellsExactSequence_derivation_kernel (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    Function.Injective (wellsDerivationToCompatibleLifts S ρ) ∧
      (wellsDerivationToCompatibleLifts S ρ).range = (compatibleLiftsProjection S ρ).ker :=
  ⟨wellsDerivationToCompatibleLifts_injective S ρ,
    range_wellsDerivationToCompatibleLifts S ρ⟩

/-- Exact group extension $1 \to Z^1(G, Z(N)) \to S.\mathrm{compatibleLifts}\,\rho \to
\mathrm{compatibleLiftsLiftableSubgroup}(S, \rho) \to 1$ for an arbitrary extension $S$. -/
noncomputable def wellsCompatibleLiftsExtension (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    GroupExtension (extensionDerivationSubgroup S) (S.compatibleLifts ρ)
      (compatibleLiftsLiftableSubgroup S ρ) :=
  GroupExtension.ofMulEquivKer (compatibleLiftsProjection S ρ).rangeRestrict_surjective
    ((wellsKernelEquiv S ρ).trans
      (MulEquiv.subgroupCongr (MonoidHom.ker_rangeRestrict (compatibleLiftsProjection S ρ)).symm))

@[simp]
theorem wellsCompatibleLiftsExtension_inl (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    (wellsCompatibleLiftsExtension S ρ).inl = wellsDerivationToCompatibleLifts S ρ := by
  rw [wellsCompatibleLiftsExtension, GroupExtension.ofMulEquivKer_inl]
  refine MonoidHom.ext fun d ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
    MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, coe_wellsKernelEquiv_apply]

@[simp]
theorem wellsCompatibleLiftsExtension_rightHom (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    (wellsCompatibleLiftsExtension S ρ).rightHom = compatibleLiftsToLiftable S ρ := by
  rw [wellsCompatibleLiftsExtension, GroupExtension.ofMulEquivKer_rightHom]

/-- When `compatibleLiftsProjection S ρ` is surjective, `wellsCompatibleLiftsExtension` gives an
extension of $A$ by $Z^1(G, Z(N))$. -/
noncomputable def wellsCompatibleLiftsExtensionOfSurjective (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (h : Function.Surjective (compatibleLiftsProjection S ρ)) :
    GroupExtension (extensionDerivationSubgroup S) (S.compatibleLifts ρ) A :=
  GroupExtension.ofMulEquivKer h (wellsKernelEquiv S ρ)

@[simp]
theorem wellsCompatibleLiftsExtensionOfSurjective_inl (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (h : Function.Surjective (compatibleLiftsProjection S ρ)) :
    (wellsCompatibleLiftsExtensionOfSurjective S ρ h).inl =
      wellsDerivationToCompatibleLifts S ρ := by
  rw [wellsCompatibleLiftsExtensionOfSurjective, GroupExtension.ofMulEquivKer_inl]
  refine MonoidHom.ext fun d ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
    coe_wellsKernelEquiv_apply]

@[simp]
theorem wellsCompatibleLiftsExtensionOfSurjective_rightHom (S : GroupExtension N E G)
    (ρ : A →* MulAut G) (h : Function.Surjective (compatibleLiftsProjection S ρ)) :
    (wellsCompatibleLiftsExtensionOfSurjective S ρ h).rightHom =
      compatibleLiftsProjection S ρ := by
  rw [wellsCompatibleLiftsExtensionOfSurjective, GroupExtension.ofMulEquivKer_rightHom]

end GeneralWellsKernel

section CentralSpecialization

variable {N E G A : Type*} [CommGroup N] [Group E] [Group G] [Group A]

/-- For a central extension $S$ with commutative kernel $N$, the $1$-cocycle group $Z^1(G, Z(N))$
is canonically isomorphic to $\mathrm{Hom}(G, N)$. -/
def centralExtensionDerivationEquivHom (S : GroupExtension N E G) (hS : S.IsCentral) :
    extensionDerivationSubgroup S ≃* (G →* N) where
  toFun d :=
    { toFun := fun g ↦ (d.1 g : N)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        have h := d.2 g₁ g₂
        rw [centerConjAct_eq_one_of_isCentral hS, MonoidHom.one_apply, MulAut.one_apply] at h
        exact congrArg Subtype.val h }
  invFun χ :=
    ⟨fun g ↦ ⟨χ g, Subgroup.mem_center_iff.mpr fun m ↦ mul_comm m (χ g)⟩, by
      intro g₁ g₂
      rw [centerConjAct_eq_one_of_isCentral hS, MonoidHom.one_apply, MulAut.one_apply]
      exact Subtype.ext (map_mul χ g₁ g₂)⟩
  left_inv d := derivation_ext fun _ ↦ Subtype.ext rfl
  right_inv χ := MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem centralExtensionDerivationEquivHom_apply (S : GroupExtension N E G) (hS : S.IsCentral)
    (d : extensionDerivationSubgroup S) (g : G) :
    centralExtensionDerivationEquivHom S hS d g = (d.1 g : N) := by
  rfl

@[simp]
theorem centralExtensionDerivationEquivHom_symm_apply_coe (S : GroupExtension N E G)
    (hS : S.IsCentral) (χ : G →* N) (g : G) :
    (((centralExtensionDerivationEquivHom S hS).symm χ).1 g : N) = χ g := by
  rfl

@[simp]
theorem compatibleLiftsCharacterTwist_centralExtensionDerivationEquivHom
    (S : GroupExtension N E G) (hS : S.IsCentral) (ρ : A →* MulAut G)
    (d : extensionDerivationSubgroup S) :
    compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS)
        (centralExtensionDerivationEquivHom S hS d) =
      wellsDerivationToCompatibleLifts S ρ d := by
  apply compatibleLifts_ext S ρ
  · ext e
    simp
  · simp

@[simp]
theorem wellsDerivationToCompatibleLifts_centralExtensionDerivationEquivHom_symm
    (S : GroupExtension N E G) (hS : S.IsCentral) (ρ : A →* MulAut G) (χ : G →* N) :
    wellsDerivationToCompatibleLifts S ρ ((centralExtensionDerivationEquivHom S hS).symm χ) =
      compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS) χ := by
  apply compatibleLifts_ext S ρ
  · ext e
    simp
  · simp

theorem compatibleLiftsCharacterTwist_comp_centralExtensionDerivationEquivHom
    (S : GroupExtension N E G) (hS : S.IsCentral) (ρ : A →* MulAut G) :
    (compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS)).comp
        (centralExtensionDerivationEquivHom S hS).toMonoidHom =
      wellsDerivationToCompatibleLifts S ρ :=
  MonoidHom.ext (compatibleLiftsCharacterTwist_centralExtensionDerivationEquivHom S hS ρ)

/-- For a central extension $S$, `compatibleLiftsCharacterTwist` is injective with range equal to
$\ker(\mathrm{compatibleLiftsProjection})$, and `wellsKernelEquiv` intertwines with
`compatibleLiftsKernelEquiv` via `centralExtensionDerivationEquivHom`. -/
theorem centralExtension_compatibleLifts_kernel (S : GroupExtension N E G) (hS : S.IsCentral)
    (ρ : A →* MulAut G) :
    Function.Injective (compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS)) ∧
      (compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS)).range =
        (compatibleLiftsProjection S ρ).ker ∧
      (centralExtensionDerivationEquivHom S hS).symm.trans (wellsKernelEquiv S ρ) =
        compatibleLiftsKernelEquiv S ρ (S.isCentral_iff.mp hS) := by
  refine ⟨compatibleLiftsCharacterTwist_injective S ρ (S.isCentral_iff.mp hS),
    range_compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS), ?_⟩
  ext χ
  · simp [compatibleLiftsToMulAut_compatibleLiftsCharacterTwist]
  · simp

end CentralSpecialization

section TorsorAndConjugationEquivariance

variable {N E G A : Type*} [Group N] [Group E] [Group G] [Group A]

/-- Any two compatible lifts over the same element of $A$ differ by a unique derivation in
`extensionDerivationSubgroup S`. -/
theorem derivationTwist_torsor_on_compatibleLifts (S : GroupExtension N E G) (ρ : A →* MulAut G)
    {x y : S.compatibleLifts ρ}
    (h : compatibleLiftsProjection S ρ x = compatibleLiftsProjection S ρ y) :
    ∃! d : extensionDerivationSubgroup S, y = x * wellsDerivationToCompatibleLifts S ρ d := by
  let z : (compatibleLiftsProjection S ρ).ker := ⟨x⁻¹ * y, by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]⟩
  refine ⟨wellsKernelDerivation S ρ z, ?_, ?_⟩
  · dsimp only
    rw [wellsDerivationToCompatibleLifts_wellsKernelDerivation]
    exact (mul_inv_cancel_left x y).symm
  · intro d' hd'
    apply wellsDerivationToCompatibleLifts_injective S ρ
    apply mul_left_cancel (a := x)
    rw [← hd', wellsDerivationToCompatibleLifts_wellsKernelDerivation]
    exact (mul_inv_cancel_left x y).symm

/-- Given a basepoint $x_0$ in the fiber over $a \in A$, the fiber
`compatibleLiftsProjection S ρ ⁻¹' {a}` is canonically in bijection with $Z^1(G, Z(N))$. -/
noncomputable def compatibleLiftsFiberEquivDerivation (S : GroupExtension N E G)
    (ρ : A →* MulAut G) {a : A}
    (x₀ : ↥(compatibleLiftsProjection S ρ ⁻¹' {a})) :
    ↥(compatibleLiftsProjection S ρ ⁻¹' {a}) ≃ extensionDerivationSubgroup S where
  toFun y := (wellsKernelEquiv S ρ).symm ⟨x₀.1⁻¹ * y.1, by
    have hx₀ : compatibleLiftsProjection S ρ x₀.1 = a := x₀.2
    have hy : compatibleLiftsProjection S ρ y.1 = a := y.2
    simp only [MonoidHom.mem_ker, map_mul, map_inv, hx₀, hy, inv_mul_cancel]⟩
  invFun d := ⟨x₀.1 * wellsDerivationToCompatibleLifts S ρ d, by
    have hx₀ : compatibleLiftsProjection S ρ x₀.1 = a := x₀.2
    simp [Set.mem_preimage, hx₀]⟩
  left_inv y := Subtype.ext <| by
    simp only [wellsKernelEquiv_symm_apply, wellsDerivationToCompatibleLifts_wellsKernelDerivation,
      mul_inv_cancel_left]
  right_inv d := by
    apply (wellsKernelEquiv S ρ).injective
    apply Subtype.ext
    simp only [coe_wellsKernelEquiv_apply, wellsKernelEquiv_symm_apply,
      wellsDerivationToCompatibleLifts_wellsKernelDerivation, inv_mul_cancel_left]

@[simp]
theorem compatibleLiftsFiberEquivDerivation_symm_apply (S : GroupExtension N E G)
    (ρ : A →* MulAut G) {a : A} (x₀ : ↥(compatibleLiftsProjection S ρ ⁻¹' {a}))
    (d : extensionDerivationSubgroup S) :
    ((compatibleLiftsFiberEquivDerivation S ρ x₀).symm d : S.compatibleLifts ρ) =
      x₀.1 * wellsDerivationToCompatibleLifts S ρ d := by
  rfl

@[simp]
theorem compatibleLiftsFiberEquivDerivation_self (S : GroupExtension N E G)
    (ρ : A →* MulAut G) {a : A} (x₀ : ↥(compatibleLiftsProjection S ρ ⁻¹' {a})) :
    compatibleLiftsFiberEquivDerivation S ρ x₀ x₀ = 1 := by
  apply (wellsKernelEquiv S ρ).symm_apply_eq.mpr
  apply Subtype.ext
  simp

theorem nonempty_compatibleLiftsFiberEquivDerivation (S : GroupExtension N E G)
    (ρ : A →* MulAut G) {a : A}
    (ha : (compatibleLiftsProjection S ρ ⁻¹' {a}).Nonempty) :
    Nonempty (↥(compatibleLiftsProjection S ρ ⁻¹' {a}) ≃ extensionDerivationSubgroup S) :=
  let ⟨x₀, hx₀⟩ := ha
  ⟨compatibleLiftsFiberEquivDerivation S ρ ⟨x₀, hx₀⟩⟩

/-- Any compatible lift stabilizes `centerConjAct S` via its quotient automorphism $\rho(a)$. -/
theorem centerConjAct_rho_eq_of_liftable (S : GroupExtension N E G) (ρ : A →* MulAut G) {a : A}
    (ha : a ∈ compatibleLiftsLiftableSubgroup S ρ) (g : G) :
    centerConjAct S (ρ a g) = centerConjAct S g := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  ext z
  rw [← rightHom_compatibleLiftsToMulAut S ρ x e, centerConjAct_rightHom_apply,
    centerConjAct_rightHom_apply]
  apply S.inl_injective
  rw [S.inl_conjAct_comm, S.inl_conjAct_comm]
  let φ := compatibleLiftsToMulAut S ρ x
  have hfix : φ (e * S.inl z * e⁻¹) = φ e * φ (S.inl z) * (φ e)⁻¹ := by
    simp only [map_mul, map_inv]
  rw [← S.inl_conjAct_comm, compatibleLiftsToMulAut_inl, S.inl_conjAct_comm] at hfix
  simpa only [compatibleLiftsToMulAut_inl, φ] using hfix.symm

/-- Pullback of a $1$-cocycle $d \in Z^1(G, Z(N))$ along the inverse quotient automorphism
$\rho(p(x))^{-1}$ induced by a compatible lift $x$. -/
noncomputable def derivationLiftConjAction (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    S.compatibleLifts ρ →* MulAut (extensionDerivationSubgroup S) where
  toFun x :=
    { toFun := fun d ↦
        ⟨fun g ↦ d.1 ((ρ (compatibleLiftsProjection S ρ x)⁻¹) g), by
          intro g₁ g₂
          have hinv : (compatibleLiftsProjection S ρ x)⁻¹ ∈ compatibleLiftsLiftableSubgroup S ρ :=
            ⟨x⁻¹, by simp⟩
          have hact := centerConjAct_rho_eq_of_liftable S ρ hinv g₁
          dsimp only
          rw [map_mul, derivation_apply_mul, hact]⟩
      invFun := fun d ↦
        ⟨fun g ↦ d.1 (ρ (compatibleLiftsProjection S ρ x) g), by
          intro g₁ g₂
          have hact := centerConjAct_rho_eq_of_liftable S ρ ⟨x, rfl⟩ g₁
          dsimp only
          rw [map_mul, derivation_apply_mul, hact]⟩
      left_inv := fun d ↦ derivation_ext fun g ↦ by
        simp only [← map_inv, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          MulAut.one_apply]
      right_inv := fun d ↦ derivation_ext fun g ↦ by
        simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := fun _ _ ↦ derivation_ext fun _ ↦ rfl }
  map_one' := by
    ext d g
    simp
  map_mul' x₁ x₂ := by
    ext d g
    rw [MulAut.mul_apply]
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, map_mul, mul_inv_rev, MulAut.mul_apply]

@[simp]
theorem derivationLiftConjAction_apply_apply (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : S.compatibleLifts ρ) (d : extensionDerivationSubgroup S) (g : G) :
    (derivationLiftConjAction S ρ x d).1 g =
      d.1 ((ρ (compatibleLiftsProjection S ρ x)⁻¹) g) := by
  rfl

/-- Conjugation by a compatible lift acts on `wellsDerivationToCompatibleLifts` via inverse
pullback on $1$-cocycles. -/
theorem derivationTwist_conj_compatibleLifts (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : S.compatibleLifts ρ) (d : extensionDerivationSubgroup S) :
    x * wellsDerivationToCompatibleLifts S ρ d * x⁻¹ =
      wellsDerivationToCompatibleLifts S ρ (derivationLiftConjAction S ρ x d) := by
  apply compatibleLifts_ext S ρ
  · ext e
    simp only [map_mul, map_inv, compatibleLiftsToMulAut_wellsDerivationToCompatibleLifts,
      MulAut.mul_apply, MulAut.inv_apply, derivationTwist_apply,
      rightHom_compatibleLiftsToMulAut_symm, derivationLiftConjAction_apply_apply]
    rw [compatibleLiftsToMulAut_inl, MulEquiv.apply_symm_apply]
  · simp

theorem wellsCompatibleLiftsExtension_conjAct (S : GroupExtension N E G) (ρ : A →* MulAut G)
    (x : S.compatibleLifts ρ) (d : extensionDerivationSubgroup S) :
    (wellsCompatibleLiftsExtension S ρ).conjAct x d = derivationLiftConjAction S ρ x d := by
  apply (wellsCompatibleLiftsExtension S ρ).inl_injective
  rw [inl_conjAct_comm, wellsCompatibleLiftsExtension_inl, derivationTwist_conj_compatibleLifts]

end TorsorAndConjugationEquivariance

section CentralTorsor

variable {N E G A : Type*} [CommGroup N] [Group E] [Group G] [Group A]

/-- For a central extension $S$ with commutative kernel $N$, any two compatible lifts over the
same acting element differ by a unique character twist. -/
theorem characterTwist_torsor_on_compatibleLifts (S : GroupExtension N E G) (hS : S.IsCentral)
    (ρ : A →* MulAut G) {x y : S.compatibleLifts ρ}
    (h : compatibleLiftsProjection S ρ x = compatibleLiftsProjection S ρ y) :
    ∃! χ : G →* N, y = x * compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS) χ :=
  existsUnique_eq_mul_compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS) x y h

/-- For a central extension $S$ with commutative kernel $N$, a basepoint $x_0$ in the fiber over
$a \in A$ identifies that fiber bijectively with $\mathrm{Hom}(G, N)$. -/
noncomputable def compatibleLiftsFiberEquivHom (S : GroupExtension N E G) (hS : S.IsCentral)
    (ρ : A →* MulAut G) {a : A} (x₀ : ↥(compatibleLiftsProjection S ρ ⁻¹' {a})) :
    ↥(compatibleLiftsProjection S ρ ⁻¹' {a}) ≃ (G →* N) :=
  (compatibleLiftsFiberEquivDerivation S ρ x₀).trans
    (centralExtensionDerivationEquivHom S hS).toEquiv

@[simp]
theorem compatibleLiftsFiberEquivHom_symm_apply (S : GroupExtension N E G) (hS : S.IsCentral)
    (ρ : A →* MulAut G) {a : A} (x₀ : ↥(compatibleLiftsProjection S ρ ⁻¹' {a}))
    (χ : G →* N) :
    ((compatibleLiftsFiberEquivHom S hS ρ x₀).symm χ : S.compatibleLifts ρ) =
      x₀.1 * compatibleLiftsCharacterTwist S ρ (S.isCentral_iff.mp hS) χ := by
  simp [compatibleLiftsFiberEquivHom]

@[simp]
theorem compatibleLiftsFiberEquivHom_self (S : GroupExtension N E G) (hS : S.IsCentral)
    (ρ : A →* MulAut G) {a : A} (x₀ : ↥(compatibleLiftsProjection S ρ ⁻¹' {a})) :
    compatibleLiftsFiberEquivHom S hS ρ x₀ x₀ = 1 := by
  simp [compatibleLiftsFiberEquivHom]

theorem nonempty_compatibleLiftsFiberEquivHom (S : GroupExtension N E G) (hS : S.IsCentral)
    (ρ : A →* MulAut G) {a : A}
    (ha : (compatibleLiftsProjection S ρ ⁻¹' {a}).Nonempty) :
    Nonempty (↥(compatibleLiftsProjection S ρ ⁻¹' {a}) ≃ (G →* N)) :=
  let ⟨x₀, hx₀⟩ := ha
  ⟨compatibleLiftsFiberEquivHom S hS ρ ⟨x₀, hx₀⟩⟩

end CentralTorsor

section EquivFunctorialityAndSplitting

private def compatibleLiftsTransportMap {N E₁ E₂ G A : Type*} [Group N] [Group E₁] [Group E₂]
    [Group G] [Group A] {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) :
    S₁.compatibleLifts ρ →* S₂.compatibleLifts ρ :=
  (((MulAut.congr F.toMulEquiv).toMonoidHom.comp (compatibleLiftsToMulAut S₁ ρ)).prod
    (compatibleLiftsProjection S₁ ρ)).codRestrict _ fun x ↦ by
      rw [MonoidHom.prod_apply, mem_compatibleLifts]
      constructor
      · intro n
        simp [MulAut.congr_apply, MulEquiv.trans_apply]
      · intro e
        simp [MulAut.congr_apply, MulEquiv.trans_apply]

/-- An equivalence of extensions $F : S_1 \simeq S_2$ induces a multiplicative equivalence of
compatible lift groups $S_1.\mathrm{compatibleLifts}\,\rho \simeq*
S_2.\mathrm{compatibleLifts}\,\rho$. -/
def compatibleLiftsEquivOfExtensionEquiv {N E₁ E₂ G A : Type*} [Group N] [Group E₁] [Group E₂]
    [Group G] [Group A] {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) :
    S₁.compatibleLifts ρ ≃* S₂.compatibleLifts ρ where
  toFun := compatibleLiftsTransportMap F ρ
  invFun := compatibleLiftsTransportMap F.symm ρ
  left_inv x := compatibleLifts_ext S₁ ρ (by
    ext e
    simp [compatibleLiftsTransportMap, MulAut.congr_apply, MulEquiv.trans_apply])
    (by simp [compatibleLiftsTransportMap])
  right_inv x := compatibleLifts_ext S₂ ρ (by
    ext e
    simp [compatibleLiftsTransportMap, MulAut.congr_apply, MulEquiv.trans_apply])
    (by simp [compatibleLiftsTransportMap])
  map_mul' := (compatibleLiftsTransportMap F ρ).map_mul

@[simp]
theorem compatibleLiftsProjection_compatibleLiftsEquivOfExtensionEquiv
    {N E₁ E₂ G A : Type*} [Group N] [Group E₁] [Group E₂] [Group G] [Group A]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) (x : S₁.compatibleLifts ρ) :
    compatibleLiftsProjection S₂ ρ (compatibleLiftsEquivOfExtensionEquiv F ρ x) =
      compatibleLiftsProjection S₁ ρ x := by
  simp [compatibleLiftsEquivOfExtensionEquiv, compatibleLiftsTransportMap]

@[simp]
theorem compatibleLiftsToMulAut_compatibleLiftsEquivOfExtensionEquiv
    {N E₁ E₂ G A : Type*} [Group N] [Group E₁] [Group E₂] [Group G] [Group A]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) (x : S₁.compatibleLifts ρ) :
    compatibleLiftsToMulAut S₂ ρ (compatibleLiftsEquivOfExtensionEquiv F ρ x) =
      MulAut.congr F.toMulEquiv (compatibleLiftsToMulAut S₁ ρ x) := by
  simp [compatibleLiftsEquivOfExtensionEquiv, compatibleLiftsTransportMap]

theorem compatibleLiftsProjection_comp_compatibleLiftsEquivOfExtensionEquiv
    {N E₁ E₂ G A : Type*} [Group N] [Group E₁] [Group E₂] [Group G] [Group A]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) :
    (compatibleLiftsProjection S₂ ρ).comp
        (compatibleLiftsEquivOfExtensionEquiv F ρ).toMonoidHom =
      compatibleLiftsProjection S₁ ρ :=
  MonoidHom.ext (compatibleLiftsProjection_compatibleLiftsEquivOfExtensionEquiv F ρ)

theorem compatibleLiftsLiftableSubgroup_eq_of_equiv {N E₁ E₂ G A : Type*}
    [Group N] [Group E₁] [Group E₂] [Group G] [Group A]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) :
    compatibleLiftsLiftableSubgroup S₂ ρ = compatibleLiftsLiftableSubgroup S₁ ρ := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(compatibleLiftsEquivOfExtensionEquiv F ρ).symm x, ?_⟩
    exact (compatibleLiftsProjection_compatibleLiftsEquivOfExtensionEquiv F ρ _).symm.trans
      (by simp)
  · rintro ⟨x, rfl⟩
    exact ⟨compatibleLiftsEquivOfExtensionEquiv F ρ x,
      compatibleLiftsProjection_compatibleLiftsEquivOfExtensionEquiv F ρ x⟩

@[simp]
theorem compatibleLiftsEquivOfExtensionEquiv_compatibleLiftsCharacterTwist
    {N E₁ E₂ G A : Type*} [CommGroup N] [Group E₁] [Group E₂] [Group G] [Group A]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) (h₁ : S₁.inl.range ≤ Subgroup.center E₁)
    (χ : G →* N) :
    compatibleLiftsEquivOfExtensionEquiv F ρ (compatibleLiftsCharacterTwist S₁ ρ h₁ χ) =
      compatibleLiftsCharacterTwist S₂ ρ (F.inl_range_le_center h₁) χ := by
  apply compatibleLifts_ext S₂ ρ
  · rw [compatibleLiftsToMulAut_compatibleLiftsEquivOfExtensionEquiv,
      compatibleLiftsToMulAut_compatibleLiftsCharacterTwist,
      compatibleLiftsToMulAut_compatibleLiftsCharacterTwist,
      GroupExtension.Equiv.mulAutCongr_characterTwist]
  · simp

@[simp]
theorem compatibleLiftsEquivOfExtensionEquiv_wellsDerivationToCompatibleLifts
    {N E₁ E₂ G A : Type*} [Group N] [Group E₁] [Group E₂] [Group G] [Group A]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) (d : extensionDerivationSubgroup S₁) :
    compatibleLiftsEquivOfExtensionEquiv F ρ (wellsDerivationToCompatibleLifts S₁ ρ d) =
      wellsDerivationToCompatibleLifts S₂ ρ
        ⟨d.1, (mem_extensionDerivationSubgroup_iff S₂ d.1).mpr fun g₁ g₂ ↦ by
          rw [equiv_centerConjAct_eq F]
          exact d.2 g₁ g₂⟩ := by
  apply compatibleLifts_ext S₂ ρ
  · ext e
    rw [compatibleLiftsToMulAut_compatibleLiftsEquivOfExtensionEquiv,
      compatibleLiftsToMulAut_wellsDerivationToCompatibleLifts,
      compatibleLiftsToMulAut_wellsDerivationToCompatibleLifts]
    simp [MulAut.congr_apply, MulEquiv.trans_apply]
  · simp

@[simp]
theorem compatibleLiftsEquivOfExtensionEquiv_refl {N E G A : Type*} [Group N] [Group E] [Group G]
    [Group A] (S : GroupExtension N E G) (ρ : A →* MulAut G) :
    compatibleLiftsEquivOfExtensionEquiv (GroupExtension.Equiv.refl S) ρ = MulEquiv.refl _ := by
  ext x e
  · simp [MulAut.congr_apply, MulEquiv.trans_apply]
  · simp

@[simp]
theorem compatibleLiftsEquivOfExtensionEquiv_symm {N E₁ E₂ G A : Type*} [Group N] [Group E₁]
    [Group E₂] [Group G] [Group A] {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    (F : S₁.Equiv S₂) (ρ : A →* MulAut G) :
    (compatibleLiftsEquivOfExtensionEquiv F ρ).symm =
      compatibleLiftsEquivOfExtensionEquiv F.symm ρ := by
  rfl

theorem compatibleLiftsEquivOfExtensionEquiv_trans {N E₁ E₂ E₃ G A : Type*} [Group N] [Group E₁]
    [Group E₂] [Group E₃] [Group G] [Group A] {S₁ : GroupExtension N E₁ G}
    {S₂ : GroupExtension N E₂ G} {S₃ : GroupExtension N E₃ G}
    (F₁ : S₁.Equiv S₂) (F₂ : S₂.Equiv S₃) (ρ : A →* MulAut G) :
    (compatibleLiftsEquivOfExtensionEquiv F₁ ρ).trans
        (compatibleLiftsEquivOfExtensionEquiv F₂ ρ) =
      compatibleLiftsEquivOfExtensionEquiv (F₁.trans F₂) ρ := by
  ext x e
  · simp [MulAut.congr_apply, MulEquiv.trans_apply]
  · simp

/-- Canonical splitting homomorphism $A \to* (\mathrm{GroupExtension.prod}\, N\, G).
\mathrm{compatibleLifts}\,\rho$ acting on $G \times N$ by $(g, n) \mapsto (\rho(a)(g), n)$. -/
def prodCompatibleLiftsSplitting (N G A : Type*) [Group N] [Group G] [Group A]
    (ρ : A →* MulAut G) :
    A →* (GroupExtension.prod N G).compatibleLifts ρ where
  toFun a :=
    ⟨({ toFun := fun x ↦ (ρ a x.1, x.2)
        invFun := fun x ↦ ((ρ a).symm x.1, x.2)
        left_inv := fun ⟨g, n⟩ ↦ by simp
        right_inv := fun ⟨g, n⟩ ↦ by simp
        map_mul' := fun ⟨g₁, n₁⟩ ⟨g₂, n₂⟩ ↦ by simp }, a), by
      rw [mem_compatibleLifts]
      exact ⟨fun n ↦ by simp, fun ⟨g, n⟩ ↦ by simp⟩⟩
  map_one' := compatibleLifts_ext (GroupExtension.prod N G) ρ (by ext ⟨g, n⟩ <;> simp) (by simp)
  map_mul' a₁ a₂ := compatibleLifts_ext (GroupExtension.prod N G) ρ
    (by ext ⟨g, n⟩ <;> simp [MulAut.mul_apply]) (by simp)

@[simp]
theorem compatibleLiftsToMulAut_prodCompatibleLiftsSplitting_apply (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) (a : A) (x : G × N) :
    compatibleLiftsToMulAut (GroupExtension.prod N G) ρ (prodCompatibleLiftsSplitting N G A ρ a) x =
      (ρ a x.1, x.2) := by
  simp [prodCompatibleLiftsSplitting]

@[simp]
theorem compatibleLiftsProjection_prodCompatibleLiftsSplitting (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) (a : A) :
    compatibleLiftsProjection (GroupExtension.prod N G) ρ
      (prodCompatibleLiftsSplitting N G A ρ a) = a := by
  simp [prodCompatibleLiftsSplitting]

@[simp]
theorem compatibleLiftsProjection_comp_prodCompatibleLiftsSplitting (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) :
    (compatibleLiftsProjection (GroupExtension.prod N G) ρ).comp
        (prodCompatibleLiftsSplitting N G A ρ) =
      MonoidHom.id A :=
  MonoidHom.ext (compatibleLiftsProjection_prodCompatibleLiftsSplitting N G A ρ)

theorem prod_compatibleLiftsProjection_surjective (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) :
    Function.Surjective (compatibleLiftsProjection (GroupExtension.prod N G) ρ) :=
  fun a ↦ ⟨prodCompatibleLiftsSplitting N G A ρ a,
    compatibleLiftsProjection_prodCompatibleLiftsSplitting N G A ρ a⟩

@[scoped simp]
theorem prod_compatibleLiftsLiftableSubgroup_eq_top (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) :
    compatibleLiftsLiftableSubgroup (GroupExtension.prod N G) ρ = ⊤ :=
  MonoidHom.range_eq_top.mpr (prod_compatibleLiftsProjection_surjective N G A ρ)

/-- Explicit `GroupExtension.Splitting` of `compatibleLiftsExtensionOfSurjective` for the direct
product extension `GroupExtension.prod N G`. -/
noncomputable def prodCompatibleLiftsExtensionSplitting (N G A : Type*)
    [CommGroup N] [Group G] [Group A] (ρ : A →* MulAut G) :
    (compatibleLiftsExtensionOfSurjective (GroupExtension.prod N G) ρ
      ((GroupExtension.isCentral_iff _).mp (GroupExtension.isCentral_prod N G))
      (prod_compatibleLiftsProjection_surjective N G A ρ)).Splitting where
  toMonoidHom := prodCompatibleLiftsSplitting N G A ρ
  rightInverse_rightHom a := by simp

/-- Canonical splitting section $A \to* (\mathrm{SemidirectProduct.toGroupExtension}\, 1).
\mathrm{compatibleLifts}\,\rho$ transported along `GroupExtension.semidirectOneEquivProd`. -/
def semidirectOneCompatibleLiftsSection (N G A : Type*) [Group N] [Group G] [Group A]
    (ρ : A →* MulAut G) :
    A →* (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)).compatibleLifts ρ :=
  (compatibleLiftsEquivOfExtensionEquiv (GroupExtension.semidirectOneEquivProd N G)
    ρ).symm.toMonoidHom.comp (prodCompatibleLiftsSplitting N G A ρ)

@[simp]
theorem compatibleLiftsToMulAut_semidirectOneCompatibleLiftsSection_apply (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) (a : A) (x : N ⋊[1] G) :
    compatibleLiftsToMulAut (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ
        (semidirectOneCompatibleLiftsSection N G A ρ a) x =
      ⟨x.left, ρ a x.right⟩ := by
  change compatibleLiftsToMulAut (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ
    (compatibleLiftsEquivOfExtensionEquiv (GroupExtension.semidirectOneEquivProd N G).symm ρ
      (prodCompatibleLiftsSplitting N G A ρ a)) x = ⟨x.left, ρ a x.right⟩
  rw [compatibleLiftsToMulAut_compatibleLiftsEquivOfExtensionEquiv]
  simp only [MulAut.congr_apply, MulEquiv.trans_apply,
    compatibleLiftsToMulAut_prodCompatibleLiftsSplitting_apply,
    GroupExtension.Equiv.toMulEquiv_eq_coe]
  change (GroupExtension.semidirectOneEquivProd N G).symm
    (ρ a (GroupExtension.semidirectOneEquivProd N G x).1,
      (GroupExtension.semidirectOneEquivProd N G x).2) = ⟨x.left, ρ a x.right⟩
  rw [GroupExtension.semidirectOneEquivProd_apply, GroupExtension.semidirectOneEquivProd_symm_apply]

@[simp]
theorem compatibleLiftsProjection_semidirectOneCompatibleLiftsSection (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) (a : A) :
    compatibleLiftsProjection (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ
        (semidirectOneCompatibleLiftsSection N G A ρ a) =
      a := by
  change compatibleLiftsProjection (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ
    (compatibleLiftsEquivOfExtensionEquiv (GroupExtension.semidirectOneEquivProd N G).symm ρ
      (prodCompatibleLiftsSplitting N G A ρ a)) = a
  rw [compatibleLiftsProjection_compatibleLiftsEquivOfExtensionEquiv,
    compatibleLiftsProjection_prodCompatibleLiftsSplitting]

/-- For the trivial-action semidirect product extension, `compatibleLiftsProjection` is split
surjective via `semidirectOneCompatibleLiftsSection`. -/
theorem semidirectOne_compatibleLifts_split (N G A : Type*) [Group N] [Group G] [Group A]
    (ρ : A →* MulAut G) :
    (compatibleLiftsProjection (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ).comp
          (semidirectOneCompatibleLiftsSection N G A ρ) =
        MonoidHom.id A ∧
      Function.Surjective
        (compatibleLiftsProjection (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ) :=
  ⟨MonoidHom.ext (compatibleLiftsProjection_semidirectOneCompatibleLiftsSection N G A ρ),
    fun a ↦ ⟨semidirectOneCompatibleLiftsSection N G A ρ a,
      compatibleLiftsProjection_semidirectOneCompatibleLiftsSection N G A ρ a⟩⟩

@[scoped simp]
theorem semidirectOne_compatibleLiftsLiftableSubgroup_eq_top (N G A : Type*)
    [Group N] [Group G] [Group A] (ρ : A →* MulAut G) :
    compatibleLiftsLiftableSubgroup (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ =
      ⊤ :=
  MonoidHom.range_eq_top.mpr (semidirectOne_compatibleLifts_split N G A ρ).2

section SemidirectOneComm

variable (N G A : Type*) [CommGroup N] [Group G] [Group A] (ρ : A →* MulAut G)

/-- The inverse-pullback action of $A$ on $\mathrm{Hom}(G, N)$ given by
$a \cdot \chi = \chi \circ \rho(a)^{-1}$. -/
def characterInversePullbackAction : A →* MulAut (G →* N) where
  toFun a :=
    { toFun := fun χ ↦ χ.comp (ρ a⁻¹).toMonoidHom
      invFun := fun χ ↦ χ.comp (ρ a).toMonoidHom
      left_inv := fun χ ↦ by
        ext g
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, MulAut.inv_apply,
          MulEquiv.symm_apply_apply]
      right_inv := fun χ ↦ by
        ext g
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, MulAut.inv_apply,
          MulEquiv.apply_symm_apply]
      map_mul' := fun χ₁ χ₂ ↦ by ext g; simp }
  map_one' := by
    ext χ g
    simp
  map_mul' a₁ a₂ := by
    ext χ g
    simp [mul_inv_rev, MulAut.mul_apply]

@[simp]
theorem characterInversePullbackAction_apply_apply (a : A) (χ : G →* N) (g : G) :
    characterInversePullbackAction N G A ρ a χ g = χ ((ρ a⁻¹) g) := by
  rfl

/-- Explicit `GroupExtension.Splitting` of `compatibleLiftsExtensionOfSurjective` for the
trivial-action semidirect product extension. -/
noncomputable def semidirectOneCompatibleLiftsSplitting :
    (compatibleLiftsExtensionOfSurjective
      (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ
      ((GroupExtension.isCentral_iff _).mp
        ((GroupExtension.semidirectOneEquivProd N G).isCentral_iff.mpr
          (GroupExtension.isCentral_prod N G)))
      (semidirectOne_compatibleLifts_split N G A ρ).2).Splitting where
  toMonoidHom := semidirectOneCompatibleLiftsSection N G A ρ
  rightInverse_rightHom a := by simp

theorem semidirectOneCompatibleLiftsSplitting_conjAct :
    (semidirectOneCompatibleLiftsSplitting N G A ρ).conjAct =
      characterInversePullbackAction N G A ρ := by
  ext a χ g
  rw [Splitting.conjAct_apply, compatibleLiftsExtensionOfSurjective_conjAct]
  simp [semidirectOneCompatibleLiftsSplitting, MulAut.inv_def]

/-- Semidirect product decomposition
$(\mathrm{SemidirectProduct.toGroupExtension}\, 1).\mathrm{compatibleLifts}\,\rho \simeq*
\mathrm{Hom}(G, N) \rtimes A$. -/
noncomputable def semidirectOneCompatibleLiftsMulEquiv :
    (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)).compatibleLifts ρ ≃*
      (G →* N) ⋊[characterInversePullbackAction N G A ρ] A :=
  (semidirectOneCompatibleLiftsSplitting N G A ρ).semidirectProductMulEquiv.symm.trans
    (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun a ↦ by
      ext χ g
      exact DFunLike.congr_fun
        (DFunLike.congr_fun (semidirectOneCompatibleLiftsSplitting_conjAct N G A ρ) a) χ ▸ rfl)

@[simp]
theorem semidirectOneCompatibleLiftsMulEquiv_apply_right
    (x : (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)).compatibleLifts ρ) :
    (semidirectOneCompatibleLiftsMulEquiv N G A ρ x).right =
      compatibleLiftsProjection (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ x := by
  simp [semidirectOneCompatibleLiftsMulEquiv]

@[simp]
theorem semidirectOneCompatibleLiftsMulEquiv_symm_inl (χ : G →* N) :
    (semidirectOneCompatibleLiftsMulEquiv N G A ρ).symm (SemidirectProduct.inl χ) =
      compatibleLiftsCharacterTwist
        (SemidirectProduct.toGroupExtension (1 : G →* MulAut N)) ρ
        ((GroupExtension.isCentral_iff _).mp
          ((GroupExtension.semidirectOneEquivProd N G).isCentral_iff.mpr
            (GroupExtension.isCentral_prod N G)))
        χ := by
  simp [semidirectOneCompatibleLiftsMulEquiv]

@[simp]
theorem semidirectOneCompatibleLiftsMulEquiv_symm_inr (a : A) :
    (semidirectOneCompatibleLiftsMulEquiv N G A ρ).symm (SemidirectProduct.inr a) =
      semidirectOneCompatibleLiftsSection N G A ρ a := by
  apply (semidirectOneCompatibleLiftsMulEquiv N G A ρ).injective
  rw [MulEquiv.apply_symm_apply, semidirectOneCompatibleLiftsMulEquiv, MulEquiv.trans_apply]
  have hs : semidirectOneCompatibleLiftsSection N G A ρ a =
      semidirectOneCompatibleLiftsSplitting N G A ρ a := by
    simp [semidirectOneCompatibleLiftsSplitting]
  rw [hs, Splitting.semidirectProductMulEquiv_symm_splitting]
  apply SemidirectProduct.ext <;> rfl

end SemidirectOneComm

end EquivFunctorialityAndSplitting

section NonVacuityWitnesses

/-- A nontrivial character twist in the Wells kernel of the central extension
`GroupExtension.prod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`. -/
def zmodTwoProdCentralWitness :
    (GroupExtension.prod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).compatibleLifts
      (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) :=
  compatibleLiftsCharacterTwist
    (GroupExtension.prod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
    (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))
    ((GroupExtension.isCentral_iff _).mp (GroupExtension.isCentral_prod _ _))
    (MonoidHom.id (Multiplicative (ZMod 2)))

theorem zmodTwoProdCentralWitness_mem_ker :
    zmodTwoProdCentralWitness ∈
      (compatibleLiftsProjection
        (GroupExtension.prod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
        (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))).ker := by
  rw [MonoidHom.mem_ker, zmodTwoProdCentralWitness,
    compatibleLiftsProjection_compatibleLiftsCharacterTwist]

theorem zmodTwoProdCentralWitness_ne_one : zmodTwoProdCentralWitness ≠ 1 := by
  intro h
  have he := DFunLike.congr_fun
    (congrArg (compatibleLiftsToMulAut _ _) h) (Multiplicative.ofAdd (1 : ZMod 2), 1)
  simp only [zmodTwoProdCentralWitness, compatibleLiftsToMulAut_compatibleLiftsCharacterTwist,
    characterTwist_apply, prod_rightHom_apply, MonoidHom.id_apply, prod_inl_apply, Prod.mk_mul_mk,
    mul_one, one_mul, map_one, MulAut.one_apply, Prod.mk.injEq, true_and] at he
  revert he
  decide

/-- Concrete satisfiability witness of a nontrivial element in the Wells kernel for a central
product extension. -/
theorem exists_nontrivial_central_wells_kernel :
    ∃ (x : (GroupExtension.prod (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2))).compatibleLifts
        (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))),
      x ∈ (compatibleLiftsProjection _ _).ker ∧ x ≠ 1 :=
  ⟨zmodTwoProdCentralWitness, zmodTwoProdCentralWitness_mem_ker, zmodTwoProdCentralWitness_ne_one⟩

/-- Inversion automorphism of $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
def zmodFourInversionAut : MulAut (Multiplicative (ZMod 4)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := mul_inv x y

@[simp]
theorem zmodFourInversionAut_apply (x : Multiplicative (ZMod 4)) :
    zmodFourInversionAut x = x⁻¹ := by
  rfl

/-- Inversion action of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, forming the dihedral extension $C_4 \rtimes C_2$.
-/
def zmodTwoInversionAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 4)) where
  toFun g := if g = 1 then 1 else zmodFourInversionAut
  map_one' := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  map_mul' g₁ g₂ := by
    have hcases : ∀ g : Multiplicative (ZMod 2),
        g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
      decide
    rcases hcases g₁ with rfl | rfl <;> rcases hcases g₂ with rfl | rfl <;>
      ext x <;> simp [show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
        show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 by decide]

theorem zmodTwoInversionAction_apply_gen (x : Multiplicative (ZMod 4)) :
    zmodTwoInversionAction (Multiplicative.ofAdd (1 : ZMod 2)) x = x⁻¹ := by
  simp [zmodTwoInversionAction, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

/-- The dihedral extension $1 \to C_4 \to C_4 \rtimes C_2 \to C_2 \to 1$ is non-central. -/
theorem not_isCentral_semidirectInversion :
    ¬ (SemidirectProduct.toGroupExtension zmodTwoInversionAction).IsCentral := by
  intro h
  have hcomm := h.inl_mul_comm (Multiplicative.ofAdd (1 : ZMod 4))
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)))
  have hleft := congrArg SemidirectProduct.left hcomm
  simp only [SemidirectProduct.toGroupExtension_inl, SemidirectProduct.mul_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr,
    mul_one, SemidirectProduct.right_inr, one_mul, zmodTwoInversionAction_apply_gen] at hleft
  revert hleft
  decide

/-- A concrete nontrivial $1$-cocycle in $Z^1(C_2, C_4)$ for the dihedral extension
$C_4 \rtimes C_2$ sending the generator of $C_2$ to the order-$4$ generator
$1 \in \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def dihedralEightDerivationWitness :
    extensionDerivationSubgroup (SemidirectProduct.toGroupExtension zmodTwoInversionAction) :=
  ⟨fun g ↦ ⟨if g = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 4),
      Subgroup.mem_center_iff.mpr fun m ↦ mul_comm m _⟩, by
    intro g₁ g₂
    have hcases : ∀ g : Multiplicative (ZMod 2),
        g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
      decide
    have hcg : ∀ (z : Subgroup.center (Multiplicative (ZMod 4))),
        ((centerConjAct (SemidirectProduct.toGroupExtension zmodTwoInversionAction)
          (Multiplicative.ofAdd (1 : ZMod 2)) z : Subgroup.center (Multiplicative (ZMod 4))) :
            Multiplicative (ZMod 4)) =
          (z : Multiplicative (ZMod 4))⁻¹ := by
      intro z
      have hr : (SemidirectProduct.toGroupExtension zmodTwoInversionAction).rightHom
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))) =
          Multiplicative.ofAdd (1 : ZMod 2) := by
        simp [SemidirectProduct.toGroupExtension_rightHom]
      rw [← hr, centerConjAct_rightHom_apply]
      apply (SemidirectProduct.toGroupExtension zmodTwoInversionAction).inl_injective
      rw [GroupExtension.inl_conjAct_comm, SemidirectProduct.toGroupExtension_inl,
        ← map_inv (SemidirectProduct.inr :
          Multiplicative (ZMod 2) →*
            Multiplicative (ZMod 4) ⋊[zmodTwoInversionAction] Multiplicative (ZMod 2)),
        ← SemidirectProduct.inl_aut (φ := zmodTwoInversionAction),
        zmodTwoInversionAction_apply_gen]
    apply Subtype.ext
    rcases hcases g₁ with rfl | rfl <;> rcases hcases g₂ with rfl | rfl
    · simp
    · simp
    · simp [hcg, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
    · simp [hcg, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
        show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 by decide]⟩

theorem dihedralEightDerivationWitness_apply_gen :
    (dihedralEightDerivationWitness.1 (Multiplicative.ofAdd (1 : ZMod 2)) :
      Multiplicative (ZMod 4)) = Multiplicative.ofAdd (1 : ZMod 4) := by
  change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : Multiplicative (ZMod 4)) else
    Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd (1 : ZMod 4)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

theorem dihedralEightDerivationWitness_ne_one : dihedralEightDerivationWitness ≠ 1 := by
  intro h
  have h1 := congrArg (fun d ↦ (d.1 (Multiplicative.ofAdd (1 : ZMod 2)) :
    Multiplicative (ZMod 4))) h
  rw [dihedralEightDerivationWitness_apply_gen] at h1
  revert h1
  decide

theorem dihedralEightDerivationWitness_not_monoidHom :
    ¬ ∃ χ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4),
      ∀ g, (dihedralEightDerivationWitness.1 g : Multiplicative (ZMod 4)) = χ g := by
  rintro ⟨χ, hχ⟩
  have hmul := map_mul χ (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  rw [← hχ (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1),
    ← hχ (Multiplicative.ofAdd 1), dihedralEightDerivationWitness_apply_gen] at hmul
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  rw [hsq] at hmul
  have h1 : (dihedralEightDerivationWitness.1 1 : Multiplicative (ZMod 4)) = 1 := by simp
  rw [h1] at hmul
  revert hmul
  decide

theorem dihedralEightDerivationWitness_toCompatibleLifts_ne_one :
    wellsDerivationToCompatibleLifts (SemidirectProduct.toGroupExtension zmodTwoInversionAction)
        (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))
        dihedralEightDerivationWitness ≠
      1 := by
  intro h
  apply dihedralEightDerivationWitness_ne_one
  exact wellsDerivationToCompatibleLifts_injective _ _ (h.trans (map_one _).symm)

/-- Concrete non-central witness showing that for $C_4 \rtimes C_2$, the Wells derivation kernel
$Z^1(C_2, Z(C_4))$ contains a nontrivial $1$-cocycle that is not a group homomorphism
$C_2 \to* C_4$. -/
theorem exists_nontrivial_noncentral_derivation_not_hom :
    ∃ (S : GroupExtension (Multiplicative (ZMod 4))
        (Multiplicative (ZMod 4) ⋊[zmodTwoInversionAction] Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2)))
      (d : extensionDerivationSubgroup S),
      ¬ S.IsCentral ∧ d ≠ 1 ∧
        ¬ (∃ χ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4),
          ∀ g, (d.1 g : Multiplicative (ZMod 4)) = χ g) :=
  ⟨SemidirectProduct.toGroupExtension zmodTwoInversionAction, dihedralEightDerivationWitness,
    not_isCentral_semidirectInversion, dihedralEightDerivationWitness_ne_one,
    dihedralEightDerivationWitness_not_monoidHom⟩

end NonVacuityWitnesses

end GroupTheory.PermWreathWellsInterop
