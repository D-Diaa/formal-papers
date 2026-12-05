module

public import PaperLib.AlgebraicGeometry.HodgeStructure.PeriodDomain
public import PaperLib.LinearAlgebra.HodgeStructure.DeligneTorus
public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism

/-!
# Hodge Cocharacters and Deligne's Symplectic-Hermitian Axioms
This module formalizes the complex cocharacter factorization of Deligne's torus representation and
Deligne's symplectic-Hermitian axioms (SV1)--(SV2) on the endomorphism Lie algebra of a polarized
pure Hodge structure, without extraneous finite-dimensionality assumptions:
1. **Hodge, conjugate, and weight cocharacters**: `Hodge.HodgeStructureOn.hodgeCochar` ($\mu_H$)
   acts on `hs.piece p` by $z^p$, `Hodge.HodgeStructureOn.conjHodgeCochar` ($\overline{\mu}_H$)
   acts by $z^{n-p}$, and `Hodge.HodgeStructureOn.weightCochar` ($w_H$) acts globally by $z^{-n}$,
   paired with `Hodge.cocharWeightSpace` and `Hodge.cocharFiltration`.
2. **Bidegree factorization, independence, and filtration recovery**:
   `Hodge.HodgeStructureOn.hodgeCochar` and `Hodge.HodgeStructureOn.conjHodgeCochar` commute,
   intertwine $\omega$ with conjugation on $\mathbb{C}^\times$, factor `hs.deligneTorusRep` and
   `(Hodge.HodgeStructureOn.weightCochar hs)⁻¹`, satisfy
   `Hodge.iSupIndep_cocharWeightSpace`, recover `hs.piece` and `hs.F` (making
   `Hodge.HodgeStructureOn.hodgeCochar` injective), and intertwine `IsTypedMorphism r hs₁ hs₂ f`
   up to $z^r$.
3. **Weil adjoint, Cartan conjugation, and Deligne Lie subalgebras**:
   `Hodge.HodgeStructureOn.weilAdjoint` acts by $(-1)^r$ on `(hs.internalHom hs).piece r`;
   `Hodge.Polarization.cartanConj` ($\theta_P$) is an antilinear Lie involution preserving
   `P.infinitesimalIsometries` so $-\theta_P(X)$ is the positive `P.hodgeForm` adjoint, splitting
   $\mathfrak{g}_{\mathbb{C}} = \mathfrak{g}_u \oplus i \mathfrak{g}_u$ via
   `Hodge.Polarization.compactRealForm` and forcing $\mathfrak{m} = \mathfrak{m}^{-1, 1} \oplus
   \mathfrak{m}^{0, 0} \oplus \mathfrak{m}^{1, -1}$ on every
   `Hodge.Polarization.IsDeligneLieSubalgebra P m`.
4. **Automaticity at Hodge level `≤ 1` and level-`3` sharpness**: `hs.hodgeLevel ≤ 1` implies
   `Hodge.Polarization.IsDeligneLieSubalgebra P P.infinitesimalIsometries` (realized nontrivially
   on `StandardWeightOne (Fin 1)`), whereas a weight-`1`, Hodge-level-`3` polarization on
   $(\mathbb{Z}^2, J_1)$ with $H^{2,-1} = \mathbb{C}(1, i)$ and $H^{-1,2} = \mathbb{C}(1, -i)$ has
   nontrivial Lie-closed sub-Hodge `infinitesimalIsometries` failing horizontality.

## Main declarations
* `Hodge.HodgeStructureOn.hodgeCocharEnd`, `Hodge.HodgeStructureOn.hodgeCochar`,
  `Hodge.HodgeStructureOn.conjHodgeCocharEnd`, `Hodge.HodgeStructureOn.conjHodgeCochar`,
  `Hodge.HodgeStructureOn.weightCochar`, `Hodge.cocharWeightSpace`, `Hodge.cocharFiltration`,
  `Hodge.iSupIndep_cocharWeightSpace`, `Hodge.HodgeStructureOn.hodgeCochar_injective`.
* `Hodge.HodgeStructureOn.weilAdjoint`, `Hodge.Polarization.cartanConj`,
  `Hodge.Polarization.subspaceCompactRealForm`, `Hodge.Polarization.compactRealForm`,
  `Hodge.Polarization.IsDeligneLieSubalgebra`.
* `Hodge.Polarization.hodgeForm_apply_add_cartanConj`,
  `Hodge.Polarization.neg_cartanConj_comp_self_eq_zero_iff`,
  `Hodge.Polarization.isCompl_compactRealForm_submoduleOf`,
  `Hodge.Polarization.IsDeligneLieSubalgebra.eq_sup_inf_piece`,
  `Hodge.Polarization.isDeligneLieSubalgebra_infinitesimalIsometries_of_hodgeLevel_le_one`,
  `Hodge.isDeligneLieSubalgebra_standardWeightOne`, `Hodge.levelThreeWeightOnePolarization`,
  `Hodge.not_isDeligneLieSubalgebra_levelThreeWeightOne`.
-/

public section

open IsBaseChange Matrix
open scoped ComplexOrder DirectSum Pointwise

namespace Hodge

open TauCeti.Hodge

universe u v v₁ v₂
/-! ### 1. Hodge, Conjugate, and Weight Cocharacters and Cocharacter Filtrations -/
namespace HodgeStructureOn
section SingleCarrier

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n : ℤ}

private noncomputable def pieceScalarEnd (hs : HodgeStructureOn W ω n) (s : ℤ → ℂ) : W →ₗ[ℂ] W :=
  (DirectSum.toModule ℂ ℤ W fun p ↦ s p • (hs.piece p).subtype) ∘ₗ hs.decomposition.toLinearMap

private theorem pieceScalarEnd_apply_of_mem (hs : HodgeStructureOn W ω n) (s : ℤ → ℂ) {p : ℤ}
    {x : W} (hx : x ∈ hs.piece p) : pieceScalarEnd hs s x = s p • x := by
  rw [pieceScalarEnd, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hs.decomposition_apply_of_mem hx, DirectSum.toModule_lof]; rfl

private theorem pieceScalarEnd_one (hs : HodgeStructureOn W ω n) :
    pieceScalarEnd hs (fun _ ↦ 1) = LinearMap.id :=
  hs.addHom_ext_of_piece fun _ _ hx ↦ by rw [pieceScalarEnd_apply_of_mem hs _ hx, one_smul]; rfl

private theorem pieceScalarEnd_mul (hs : HodgeStructureOn W ω n) (s t : ℤ → ℂ) :
    pieceScalarEnd hs (fun p ↦ s p * t p) = pieceScalarEnd hs s ∘ₗ pieceScalarEnd hs t :=
  hs.addHom_ext_of_piece fun _ _ hx ↦ by
    rw [pieceScalarEnd_apply_of_mem hs _ hx, LinearMap.comp_apply,
      pieceScalarEnd_apply_of_mem hs t hx,
      pieceScalarEnd_apply_of_mem hs s (Submodule.smul_mem _ _ hx), smul_smul]

private theorem pieceScalarEnd_zpow_mul (hs : HodgeStructureOn W ω n) (e : ℤ → ℤ) (z w : ℂˣ) :
    pieceScalarEnd hs (fun p ↦ ((z * w : ℂˣ) : ℂ) ^ e p) =
      pieceScalarEnd hs (fun p ↦ (z : ℂ) ^ e p) ∘ₗ pieceScalarEnd hs (fun p ↦ (w : ℂ) ^ e p) := by
  simpa only [Units.val_mul, mul_zpow] using
    pieceScalarEnd_mul hs (fun p ↦ (z : ℂ) ^ e p) (fun p ↦ (w : ℂ) ^ e p)

private theorem pieceScalarEnd_zpow_comp_inv (hs : HodgeStructureOn W ω n) (e : ℤ → ℤ) (z : ℂˣ) :
    pieceScalarEnd hs (fun p ↦ (z : ℂ) ^ e p) ∘ₗ
      pieceScalarEnd hs (fun p ↦ ((z⁻¹ : ℂˣ) : ℂ) ^ e p) = LinearMap.id := by
  rw [← pieceScalarEnd_zpow_mul hs e z z⁻¹, mul_inv_cancel]
  simpa only [Units.val_one, one_zpow] using pieceScalarEnd_one hs

/-- Complex-linear endomorphism $\mu_H(z)$ acting on `hs.piece p` ($H^{p, n-p}$) by $z^p$. -/
noncomputable def hodgeCocharEnd (hs : HodgeStructureOn W ω n) (z : ℂˣ) : W →ₗ[ℂ] W :=
  (DirectSum.toModule ℂ ℤ W fun p ↦ ((z : ℂ) ^ p) • (hs.piece p).subtype) ∘ₗ
    hs.decomposition.toLinearMap

/-- Definitional formula for `hodgeCocharEnd hs z` via `hs.decomposition`. -/
theorem hodgeCocharEnd_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) : hodgeCocharEnd hs z =
    (DirectSum.toModule ℂ ℤ W fun p ↦ ((z : ℂ) ^ p) • (hs.piece p).subtype) ∘ₗ
      hs.decomposition.toLinearMap := by rw [hodgeCocharEnd]

/-- On `hs.piece p`, `hodgeCocharEnd hs z` acts by scalar multiplication by $z^p$. -/
@[grind ←] theorem hodgeCocharEnd_apply_of_mem (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ}
    {x : W} (hx : x ∈ hs.piece p) : hodgeCocharEnd hs z x = (z : ℂ) ^ p • x :=
  pieceScalarEnd_apply_of_mem hs _ hx

/-- Evaluation of `hodgeCocharEnd hs z` on a coerced element of `hs.piece p`. -/
@[simp, grind =] theorem hodgeCocharEnd_apply_coe_piece (hs : HodgeStructureOn W ω n) (z : ℂˣ)
    (p : ℤ) (x : hs.piece p) : hodgeCocharEnd hs z (x : W) = (z : ℂ) ^ p • (x : W) :=
  hodgeCocharEnd_apply_of_mem hs z x.2

/-- **Holomorphic Hodge cocharacter** $\mu_H : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$,
acting on `hs.piece p` ($H^{p, n-p}$) by $z^p$. -/
noncomputable def hodgeCochar (hs : HodgeStructureOn W ω n) : ℂˣ →* (W ≃ₗ[ℂ] W) where
  toFun z := LinearEquiv.ofLinearMap (hodgeCocharEnd hs z) (hodgeCocharEnd hs z⁻¹)
    (by simpa only [hodgeCocharEnd, pieceScalarEnd] using
      pieceScalarEnd_zpow_comp_inv hs (fun p ↦ p) z)
    (by simpa only [hodgeCocharEnd, pieceScalarEnd, inv_inv] using
      pieceScalarEnd_zpow_comp_inv hs (fun p ↦ p) z⁻¹)
  map_one' := LinearEquiv.ext fun x ↦ by
    simpa [LinearEquiv.ofLinearMap, hodgeCocharEnd, pieceScalarEnd] using
      LinearMap.congr_fun (pieceScalarEnd_one hs) x
  map_mul' z w := by
    ext x; simpa [LinearEquiv.ofLinearMap, hodgeCocharEnd, pieceScalarEnd, mul_apply_eq_comp] using
      LinearMap.congr_fun (pieceScalarEnd_zpow_mul hs (fun p ↦ p) z w) x

/-- The underlying linear map of `hodgeCochar hs z` is `hodgeCocharEnd hs z`. -/
theorem hodgeCochar_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    (hodgeCochar hs z).toLinearMap = hodgeCocharEnd hs z := by rw [hodgeCochar]; rfl

/-- Pointwise evaluation of `hodgeCochar hs z` equals `hodgeCocharEnd hs z`. -/
@[simp, grind =] theorem hodgeCochar_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    hodgeCochar hs z x = hodgeCocharEnd hs z x := LinearMap.congr_fun (hodgeCochar_def hs z) x

/-- The inverse of `hodgeCochar hs z` acts as `hodgeCocharEnd hs z⁻¹`. -/
@[simp, grind =] theorem hodgeCochar_symm_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    (hodgeCochar hs z).symm x = hodgeCocharEnd hs z⁻¹ x := by rw [hodgeCochar]; rfl

/-- Pointwise evaluation of `hodgeCochar hs z` on `hs.piece p`. -/
theorem hodgeCochar_apply_of_mem (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ} {x : W}
    (hx : x ∈ hs.piece p) : hodgeCochar hs z x = (z : ℂ) ^ p • x :=
  (hodgeCochar_apply hs z x).trans (hodgeCocharEnd_apply_of_mem hs z hx)

/-- Complex-linear endomorphism $\overline{\mu}_H(z)$ acting on `hs.piece p` by $z^{n-p}$. -/
noncomputable def conjHodgeCocharEnd (hs : HodgeStructureOn W ω n) (z : ℂˣ) : W →ₗ[ℂ] W :=
  (DirectSum.toModule ℂ ℤ W fun p ↦ ((z : ℂ) ^ (n - p)) • (hs.piece p).subtype) ∘ₗ
    hs.decomposition.toLinearMap

/-- Definitional formula for `conjHodgeCocharEnd hs z` via `hs.decomposition`. -/
theorem conjHodgeCocharEnd_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    conjHodgeCocharEnd hs z =
      (DirectSum.toModule ℂ ℤ W fun p ↦ ((z : ℂ) ^ (n - p)) • (hs.piece p).subtype) ∘ₗ
        hs.decomposition.toLinearMap := by rw [conjHodgeCocharEnd]

/-- On `hs.piece p`, `conjHodgeCocharEnd hs z` acts by scalar multiplication by $z^{n-p}$. -/
@[grind ←] theorem conjHodgeCocharEnd_apply_of_mem (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ}
    {x : W} (hx : x ∈ hs.piece p) : conjHodgeCocharEnd hs z x = (z : ℂ) ^ (n - p) • x :=
  pieceScalarEnd_apply_of_mem hs _ hx

/-- Evaluation of `conjHodgeCocharEnd hs z` on a coerced element of `hs.piece p`. -/
@[simp, grind =] theorem conjHodgeCocharEnd_apply_coe_piece (hs : HodgeStructureOn W ω n) (z : ℂˣ)
    (p : ℤ) (x : hs.piece p) :
    conjHodgeCocharEnd hs z (x : W) = (z : ℂ) ^ (n - p) • (x : W) :=
  conjHodgeCocharEnd_apply_of_mem hs z x.2

/-- **Conjugate Hodge cocharacter** $\overline{\mu}_H : \mathbb{C}^\times \to
\mathrm{Aut}_{\mathbb{C}}(W)$, acting on `hs.piece p` ($H^{p, n-p}$) by $z^{n-p}$. -/
noncomputable def conjHodgeCochar (hs : HodgeStructureOn W ω n) : ℂˣ →* (W ≃ₗ[ℂ] W) where
  toFun z := LinearEquiv.ofLinearMap (conjHodgeCocharEnd hs z) (conjHodgeCocharEnd hs z⁻¹)
    (by simpa only [conjHodgeCocharEnd, pieceScalarEnd] using
      pieceScalarEnd_zpow_comp_inv hs (n - ·) z)
    (by simpa only [conjHodgeCocharEnd, pieceScalarEnd, inv_inv] using
      pieceScalarEnd_zpow_comp_inv hs (n - ·) z⁻¹)
  map_one' := LinearEquiv.ext fun x ↦ by
    simpa [LinearEquiv.ofLinearMap, conjHodgeCocharEnd, pieceScalarEnd] using
      LinearMap.congr_fun (pieceScalarEnd_one hs) x
  map_mul' z w := by
    ext x; simpa [LinearEquiv.ofLinearMap, conjHodgeCocharEnd, pieceScalarEnd, mul_apply_eq_comp]
      using LinearMap.congr_fun (pieceScalarEnd_zpow_mul hs (n - ·) z w) x

/-- The underlying linear map of `conjHodgeCochar hs z` is `conjHodgeCocharEnd hs z`. -/
theorem conjHodgeCochar_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    (conjHodgeCochar hs z).toLinearMap = conjHodgeCocharEnd hs z := by rw [conjHodgeCochar]; rfl

/-- Pointwise evaluation of `conjHodgeCochar hs z` equals `conjHodgeCocharEnd hs z`. -/
@[simp, grind =] theorem conjHodgeCochar_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    conjHodgeCochar hs z x = conjHodgeCocharEnd hs z x :=
  LinearMap.congr_fun (conjHodgeCochar_def hs z) x

/-- The inverse of `conjHodgeCochar hs z` acts as `conjHodgeCocharEnd hs z⁻¹`. -/
@[simp, grind =] theorem conjHodgeCochar_symm_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ)
    (x : W) : (conjHodgeCochar hs z).symm x = conjHodgeCocharEnd hs z⁻¹ x := by
  rw [conjHodgeCochar]; rfl

/-- Pointwise evaluation of `conjHodgeCochar hs z` on `hs.piece p`. -/
theorem conjHodgeCochar_apply_of_mem (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ} {x : W}
    (hx : x ∈ hs.piece p) : conjHodgeCochar hs z x = (z : ℂ) ^ (n - p) • x :=
  (conjHodgeCochar_apply hs z x).trans (conjHodgeCocharEnd_apply_of_mem hs z hx)

/-- Deligne's **weight cocharacter** $w_H : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$,
acting globally by scalar multiplication by $z^{-n}$. -/
noncomputable def weightCochar (hs : HodgeStructureOn W ω n) : ℂˣ →* (W ≃ₗ[ℂ] W) :=
  let _ := hs.F
  { toFun := fun z ↦ z ^ (-n) • LinearEquiv.refl ℂ W
    map_one' := by ext x; simp
    map_mul' := fun z w ↦ by
      ext x; simp only [LinearEquiv.smul_apply, LinearEquiv.refl_apply, mul_apply_eq_comp,
        Units.val_zpow_eq_zpow_val, Units.val_mul, mul_zpow, map_smul, smul_smul, mul_comm] }

/-- Definitional formula for `weightCochar hs z` as scalar multiplication by $z^{-n}$. -/
theorem weightCochar_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    weightCochar hs z = z ^ (-n) • LinearEquiv.refl ℂ W := by rw [weightCochar]; rfl

/-- Pointwise action of `weightCochar hs z` by scalar multiplication by $z^{-n}$. -/
@[simp, grind =] theorem weightCochar_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    weightCochar hs z x = (z : ℂ) ^ (-n) • x := by
  rw [weightCochar_def, LinearEquiv.smul_apply, LinearEquiv.refl_apply, Units.val_zpow_eq_zpow_val]

/-- Pointwise action of `(weightCochar hs z).symm` by scalar multiplication by $z^n$. -/
@[simp, grind =] theorem weightCochar_symm_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    (weightCochar hs z).symm x = (z : ℂ) ^ n • x := by
  have hsymm : (weightCochar hs z).symm = weightCochar hs z⁻¹ := by
    change (weightCochar hs z)⁻¹ = _; rw [← (weightCochar hs).map_inv]
  rw [hsymm, weightCochar_apply, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg, inv_inv]

/-- Pointwise action of `(weightCochar hs z)⁻¹` by scalar multiplication by $z^n$. -/
@[simp, grind =] theorem weightCochar_inv_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    (weightCochar hs z)⁻¹ x = (z : ℂ) ^ n • x := weightCochar_symm_apply hs z x
end SingleCarrier
end HodgeStructureOn
section CocharWeightFiltration
variable {W : Type u} [AddCommGroup W] [Module ℂ W]

/-- The $p$-th **cocharacter weight space** $W^{\chi = p} = \{x \mid \forall z,\; \chi(z) x =
z^p x\}$. -/
def cocharWeightSpace (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p : ℤ) : Submodule ℂ W where
  carrier := {x : W | ∀ z : ℂˣ, χ z x = (z : ℂ) ^ p • x}
  add_mem' {x y} hx hy z := by rw [map_add, hx z, hy z, smul_add]
  zero_mem' _ := by simp
  smul_mem' c {x} hx z := by rw [map_smul, hx z, smul_comm]

/-- Underlying set of `cocharWeightSpace χ p`. -/
theorem cocharWeightSpace_def (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p : ℤ) : (cocharWeightSpace χ p : Set W) =
    {x : W | ∀ z : ℂˣ, χ z x = (z : ℂ) ^ p • x} := by rw [cocharWeightSpace]; rfl

/-- Membership criterion for `cocharWeightSpace χ p`. -/
@[grind =] theorem mem_cocharWeightSpace_iff (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p : ℤ) (x : W) :
    x ∈ cocharWeightSpace χ p ↔ ∀ z : ℂˣ, χ z x = (z : ℂ) ^ p • x := by
  rw [← SetLike.mem_coe, cocharWeightSpace_def]; rfl

/-- The decreasing **cocharacter filtration** $F_\chi^p W = \sum_{q \ge p} W^{\chi = q}$. -/
def cocharFiltration (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p : ℤ) : Submodule ℂ W :=
  ⨆ q ≥ p, cocharWeightSpace χ q

/-- Definitional formula for `cocharFiltration χ p` as the supremum of weight spaces. -/
theorem cocharFiltration_def (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p : ℤ) :
    cocharFiltration χ p = ⨆ q ≥ p, cocharWeightSpace χ q := by rw [cocharFiltration]
/-! ### 2. Bidegree Decomposition, Lattice Independence, and Filtration Recovery -/

/-- `cocharWeightSpace χ p` agrees with `deligneWeightSpace χ p 0`. -/
theorem cocharWeightSpace_eq_deligneWeightSpace_zero (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p : ℤ) :
    cocharWeightSpace χ p = deligneWeightSpace χ p 0 := Submodule.ext fun x ↦ by
  simp only [mem_cocharWeightSpace_iff, mem_deligneWeightSpace_iff, zpow_zero, mul_one]

/-- **Unconditional lattice independence of cocharacter weight spaces** without
finite-dimensionality. -/
theorem iSupIndep_cocharWeightSpace (χ : ℂˣ →* (W ≃ₗ[ℂ] W)) : iSupIndep (cocharWeightSpace χ) := by
  rw [funext (cocharWeightSpace_eq_deligneWeightSpace_zero χ)]
  exact (iSupIndep_deligneWeightSpace χ).comp (f := fun p : ℤ ↦ (p, (0 : ℤ))) fun _ _ h ↦
    congrArg Prod.fst h

private theorem eq_of_iSupIndep_of_le_of_iSup_eq_top {H₁ H₂ : ℤ → Submodule ℂ W}
    (hind : iSupIndep H₂) (hle : ∀ p, H₁ p ≤ H₂ p) (htop : ⨆ p, H₁ p = ⊤) (p : ℤ) :
    H₂ p = H₁ p := le_antisymm (fun x hx ↦ by
  have hsup : H₁ p ⊔ (⨆ (q : ℤ) (_ : q ≠ p), H₁ q) = ⊤ := top_unique (htop ▸ iSup_le fun q ↦
    (eq_or_ne q p).elim (fun h ↦ h ▸ le_sup_left)
      fun hqp ↦ le_sup_of_le_right (le_iSup₂_of_le q hqp le_rfl))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : x ∈ _)
  have hzp : z ∈ H₂ p := by
    have hsub := (H₂ p).sub_mem hx (hle p hy); rwa [add_sub_cancel_left] at hsub
  have hz0 : z = 0 := Disjoint.le_bot (hind p) ⟨hzp, (iSup₂_mono fun q _ ↦ hle q) hz⟩
  simpa only [hz0, add_zero] using hy) (hle p)
end CocharWeightFiltration
namespace HodgeStructureOn
section CocharAndWeil

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n : ℤ}

/-- Pointwise commutation of `hodgeCochar hs z` and `conjHodgeCochar hs z'`. -/
theorem hodgeCochar_conjHodgeCochar_comm (hs : HodgeStructureOn W ω n) (z z' : ℂˣ) (x : W) :
    hodgeCochar hs z (conjHodgeCochar hs z' x) = conjHodgeCochar hs z' (hodgeCochar hs z x) :=
  LinearMap.congr_fun (hs.addHom_ext_of_piece
    (f := (hodgeCochar hs z).toLinearMap ∘ₗ (conjHodgeCochar hs z').toLinearMap)
    (g := (conjHodgeCochar hs z').toLinearMap ∘ₗ (hodgeCochar hs z).toLinearMap) fun _ _ hy ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hodgeCochar_apply,
        conjHodgeCochar_apply, conjHodgeCocharEnd_apply_of_mem hs z' hy,
        hodgeCocharEnd_apply_of_mem hs z (Submodule.smul_mem _ _ hy),
        hodgeCocharEnd_apply_of_mem hs z hy,
        conjHodgeCocharEnd_apply_of_mem hs z' (Submodule.smul_mem _ _ hy), smul_smul, mul_comm]) x

/-- **Commutativity of holomorphic and conjugate Hodge cocharacters**. -/
theorem hodgeCochar_commute_conjHodgeCochar (hs : HodgeStructureOn W ω n) (z z' : ℂˣ) :
    Commute (hodgeCochar hs z) (conjHodgeCochar hs z') :=
  LinearEquiv.ext (hodgeCochar_conjHodgeCochar_comm hs z z')

/-- **Conjugation relation** $\omega \circ \mu_H(z) \circ \omega = \overline{\mu}_H(\bar{z})$. -/
theorem conj_hodgeCochar (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    ω.toEquiv (hodgeCochar hs z (ω.toEquiv x)) =
      conjHodgeCochar hs (Units.map (starRingEnd ℂ).toMonoidHom z) x :=
  LinearMap.congr_fun (hs.addHom_ext_of_piece
    (f := ω.toEquiv.toLinearMap.comp ((hodgeCochar hs z).toLinearMap.comp ω.toEquiv.toLinearMap))
    (g := (conjHodgeCochar hs (Units.map (starRingEnd ℂ).toMonoidHom z)).toLinearMap)
    fun _ _ hy ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        hodgeCochar_apply_of_mem hs z (hs.conj_mem_piece hy), map_smulₛₗ, ω.apply_apply,
        conjHodgeCochar_apply_of_mem hs _ hy, map_zpow₀]; rfl) x

/-- **Bidegree factorization**: $\mu_H(z)(\overline{\mu}_H(\bar{z})(x)) = h_H(z)(x)$. -/
theorem hodgeCochar_conjHodgeCochar_star_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    hodgeCochar hs z (conjHodgeCochar hs (Units.map (starRingEnd ℂ).toMonoidHom z) x) =
      hs.deligneTorusRep z x := LinearMap.congr_fun (hs.addHom_ext_of_piece
    (f := (hodgeCochar hs z).toLinearMap ∘ₗ
      (conjHodgeCochar hs (Units.map (starRingEnd ℂ).toMonoidHom z)).toLinearMap)
    (g := (hs.deligneTorusRep z).toLinearMap) fun _ _ hy ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, conjHodgeCochar_apply_of_mem hs _ hy,
        map_smul, hodgeCochar_apply_of_mem hs z hy, hs.deligneTorusRep_apply_of_mem z hy,
        smul_smul, mul_comm]; rfl) x

/-- **Weight factorization**: $\mu_H(z)(\overline{\mu}_H(z)(x)) = z^n x$. -/
theorem hodgeCochar_conjHodgeCochar_eq_zpow_smul (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    hodgeCochar hs z (conjHodgeCochar hs z x) = (z : ℂ) ^ n • x :=
  LinearMap.congr_fun (hs.addHom_ext_of_piece
    (f := (hodgeCochar hs z).toLinearMap ∘ₗ (conjHodgeCochar hs z).toLinearMap)
    (g := (z : ℂ) ^ n • LinearMap.id) fun p _ hy ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
        LinearMap.id_apply, conjHodgeCochar_apply_of_mem hs z hy, map_smul,
        hodgeCochar_apply_of_mem hs z hy, smul_smul, ← zpow_add₀ z.ne_zero,
        show (n - p) + p = n by omega]) x

/-- **Weight cocharacter relation**: $\mu_H(z)(\overline{\mu}_H(z)(x)) = w_H(z)^{-1}(x)$. -/
theorem hodgeCochar_conjHodgeCochar_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    hodgeCochar hs z (conjHodgeCochar hs z x) = (weightCochar hs z)⁻¹ x :=
  (hodgeCochar_conjHodgeCochar_eq_zpow_smul hs z x).trans (weightCochar_inv_apply hs z x).symm

/-- **Recovery of Hodge components**: $W^{\mu_H = p} = H^{p, n-p}$. -/
@[simp] theorem cocharWeightSpace_hodgeCochar (hs : HodgeStructureOn W ω n) (p : ℤ) :
    cocharWeightSpace (hodgeCochar hs) p = hs.piece p :=
  eq_of_iSupIndep_of_le_of_iSup_eq_top (iSupIndep_cocharWeightSpace (hodgeCochar hs))
    (fun _ _ hx ↦ (mem_cocharWeightSpace_iff _ _ _).mpr fun z ↦ hodgeCochar_apply_of_mem hs z hx)
    hs.iSup_piece_eq_top p

/-- **Recovery of conjugate Hodge components**: $W^{\overline{\mu}_H = p} = H^{n-p, p}$. -/
@[simp] theorem cocharWeightSpace_conjHodgeCochar (hs : HodgeStructureOn W ω n) (p : ℤ) :
    cocharWeightSpace (conjHodgeCochar hs) p = hs.piece (n - p) := by
  have htop : (⨆ q : ℤ, hs.piece (n - q)) = ⊤ := top_unique (hs.iSup_piece_eq_top ▸ iSup_le
    fun r ↦ le_iSup_of_le (n - r) (le_of_eq (by rw [sub_sub_cancel])))
  exact eq_of_iSupIndep_of_le_of_iSup_eq_top (iSupIndep_cocharWeightSpace (conjHodgeCochar hs))
    (fun _ _ hx ↦ (mem_cocharWeightSpace_iff _ _ _).mpr fun z ↦ by
      simpa only [sub_sub_cancel] using conjHodgeCochar_apply_of_mem hs z hx) htop p

/-- **Recovery of the Hodge filtration**: $F_{\mu_H}^p W = F^p W$. -/
@[simp] theorem cocharFiltration_hodgeCochar (hs : HodgeStructureOn W ω n) (p : ℤ) :
    cocharFiltration (hodgeCochar hs) p = hs.F p := by
  rw [cocharFiltration_def, hs.F_eq_iSup_piece p]; simp_rw [cocharWeightSpace_hodgeCochar hs]

/-- Within a fixed weight $n$ on $(W, \omega)$, `hs` is uniquely determined by
`hodgeCochar hs`. -/
theorem hodgeCochar_injective :
    Function.Injective (hodgeCochar : HodgeStructureOn W ω n → ℂˣ →* (W ≃ₗ[ℂ] W)) := fun hs₁ hs₂ h ↦
  TauCeti.Hodge.HodgeStructureOn.ext (funext fun p ↦ by
    rw [← cocharFiltration_hodgeCochar hs₁ p, ← cocharFiltration_hodgeCochar hs₂ p, h])

/-- Explicit implication form of `hodgeCochar_injective`. -/
theorem eq_of_hodgeCochar_eq {hs₁ hs₂ : HodgeStructureOn W ω n}
    (h : hodgeCochar hs₁ = hodgeCochar hs₂) : hs₁ = hs₂ := hodgeCochar_injective h
/-! ### 3. Weil Adjoint Involution and Level-One Internal-Hom Vanishing -/

/-- The **Weil adjoint involution** $\mathrm{Ad}(C_H)(X) = C_H \circ X \circ C_H^{-1}$. -/
noncomputable def weilAdjoint (hs : HodgeStructureOn W ω n) : (W →ₗ[ℂ] W) →ₗ[ℂ] (W →ₗ[ℂ] W) where
  toFun X := hs.weilOperatorEquiv.toLinearMap ∘ₗ X ∘ₗ hs.weilOperatorEquiv.symm.toLinearMap
  map_add' X Y := by ext x; simp
  map_smul' c X := by ext x; simp

/-- Definitional formula for `weilAdjoint hs X` by conjugation with `hs.weilOperatorEquiv`. -/
theorem weilAdjoint_def (hs : HodgeStructureOn W ω n) (X : W →ₗ[ℂ] W) : weilAdjoint hs X =
    hs.weilOperatorEquiv.toLinearMap ∘ₗ X ∘ₗ hs.weilOperatorEquiv.symm.toLinearMap := by
  rw [weilAdjoint]; rfl

/-- Pointwise evaluation of `weilAdjoint hs X` at `x`. -/
@[simp, grind =] theorem weilAdjoint_apply_apply (hs : HodgeStructureOn W ω n) (X : W →ₗ[ℂ] W)
    (x : W) : weilAdjoint hs X x = hs.weilOperator (X (hs.weilOperatorEquiv.symm x)) := by
  rw [weilAdjoint_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, hs.weilOperatorEquiv_apply]

/-- `weilAdjoint hs` coincides with the Weil operator of `hs.internalHom hs`. -/
theorem weilAdjoint_eq_internalHom_weilOperator (hs : HodgeStructureOn W ω n) :
    weilAdjoint hs = (hs.internalHom hs).weilOperator := by
  ext X x; rw [weilAdjoint_apply_apply, hs.weilOperator_internalHom hs, LinearEquiv.coe_coe,
    LinearEquiv.arrowCongr_apply, hs.weilOperatorEquiv_apply]

/-- Intertwining identity $\mathrm{Ad}(C_H)(X)(C_H x) = C_H(X x)$. -/
theorem weilAdjoint_apply_weilOperator (hs : HodgeStructureOn W ω n) (X : W →ₗ[ℂ] W) (x : W) :
    weilAdjoint hs X (hs.weilOperator x) = hs.weilOperator (X x) := by
  rw [weilAdjoint_eq_internalHom_weilOperator hs,
    hs.weilOperator_internalHom_apply_weilOperator hs X x]

/-- On `(hs.internalHom hs).piece r`, `weilAdjoint` acts by $(-1)^r$. -/
theorem weilAdjoint_apply_of_mem_internalHom_piece (hs : HodgeStructureOn W ω n) {r : ℤ}
    {X : W →ₗ[ℂ] W} (hX : X ∈ (hs.internalHom hs).piece r) :
    weilAdjoint hs X = (-1 : ℂ) ^ r • X := by
  rw [weilAdjoint_eq_internalHom_weilOperator hs, (hs.internalHom hs).weilOperator_apply_of_mem hX,
    sub_self, sub_zero, zpow_mul, show Complex.I ^ (2 : ℤ) = -1 by simp]

/-- On $\mathfrak{m} \cap \mathcal{E}^{0, 0}$, `weilAdjoint hs` acts as $+\mathrm{id}$. -/
theorem weilAdjoint_apply_of_mem_inf_piece_zero (hs : HodgeStructureOn W ω n)
    {m : Submodule ℂ (W →ₗ[ℂ] W)} {X : W →ₗ[ℂ] W} (hX : X ∈ m ⊓ (hs.internalHom hs).piece 0) :
    weilAdjoint hs X = X := by
  rw [weilAdjoint_apply_of_mem_internalHom_piece hs hX.2, zpow_zero, one_smul]

/-- On $(\mathfrak{m} \cap \mathcal{E}^{-1, 1}) \oplus (\mathfrak{m} \cap \mathcal{E}^{1, -1})$,
`weilAdjoint hs` acts as $-\mathrm{id}$. -/
theorem weilAdjoint_apply_of_mem_inf_piece_neg_one_sup_one (hs : HodgeStructureOn W ω n)
    {m : Submodule ℂ (W →ₗ[ℂ] W)} {X : W →ₗ[ℂ] W}
    (hX : X ∈ (m ⊓ (hs.internalHom hs).piece (-1)) ⊔ (m ⊓ (hs.internalHom hs).piece 1)) :
    weilAdjoint hs X = -X := by
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX
  rw [map_add, weilAdjoint_apply_of_mem_internalHom_piece hs hY.2,
    weilAdjoint_apply_of_mem_internalHom_piece hs hZ.2]; norm_num; abel

/-- **Involutivity of `weilAdjoint`**: $\mathrm{Ad}(C_H) \circ \mathrm{Ad}(C_H) =
\mathrm{id}_{\mathcal{E}}$. -/
@[simp] theorem weilAdjoint_comp_weilAdjoint (hs : HodgeStructureOn W ω n) :
    weilAdjoint hs ∘ₗ weilAdjoint hs = LinearMap.id := by
  rw [weilAdjoint_eq_internalHom_weilOperator hs,
    (hs.internalHom hs).weilOperator_comp_weilOperator_of_even (by simp)]

/-- Pointwise involutivity `weilAdjoint hs (weilAdjoint hs X) = X`. -/
@[simp] theorem weilAdjoint_weilAdjoint (hs : HodgeStructureOn W ω n) (X : W →ₗ[ℂ] W) :
    weilAdjoint hs (weilAdjoint hs X) = X := DFunLike.congr_fun (weilAdjoint_comp_weilAdjoint hs) X

/-- `weilAdjoint hs` fixes the identity endomorphism `LinearMap.id`. -/
@[simp] theorem weilAdjoint_id (hs : HodgeStructureOn W ω n) :
    weilAdjoint hs LinearMap.id = LinearMap.id := by
  ext x; rw [weilAdjoint_apply_apply, LinearMap.id_apply, LinearMap.id_apply,
    ← hs.weilOperatorEquiv_apply, hs.weilOperatorEquiv.apply_symm_apply]

/-- `weilAdjoint` preserves composition of endomorphisms. -/
theorem weilAdjoint_comp_end (hs : HodgeStructureOn W ω n) (X Y : W →ₗ[ℂ] W) :
    weilAdjoint hs (X ∘ₗ Y) = weilAdjoint hs X ∘ₗ weilAdjoint hs Y := by
  ext x; simp only [LinearMap.comp_apply, weilAdjoint_apply_apply, ← hs.weilOperatorEquiv_apply,
    hs.weilOperatorEquiv.symm_apply_apply]

/-- `weilAdjoint` preserves the associative commutator bracket $X \circ Y - Y \circ X$. -/
theorem weilAdjoint_commutator (hs : HodgeStructureOn W ω n) (X Y : W →ₗ[ℂ] W) :
    weilAdjoint hs (X ∘ₗ Y - Y ∘ₗ X) =
      weilAdjoint hs X ∘ₗ weilAdjoint hs Y - weilAdjoint hs Y ∘ₗ weilAdjoint hs X := by
  rw [map_sub, weilAdjoint_comp_end, weilAdjoint_comp_end]
section WeilAdjointLie
attribute [local instance 100] LieRing.ofAssociativeRing
/-- `weilAdjoint` preserves the Lie commutator bracket `⁅X, Y⁆`. -/
theorem weilAdjoint_lie (hs : HodgeStructureOn W ω n) (X Y : Module.End ℂ W) :
    weilAdjoint hs ⁅X, Y⁆ = ⁅weilAdjoint hs X, weilAdjoint hs Y⁆ :=
  weilAdjoint_commutator hs X Y
end WeilAdjointLie
/-- `weilAdjoint` commutes with internal-hom conjugation $X \mapsto \overline{X}$. -/
theorem conj_weilAdjoint (hs : HodgeStructureOn W ω n) (X : W →ₗ[ℂ] W) :
    (ω.internalHom ω).toEquiv (weilAdjoint hs X) = weilAdjoint hs ((ω.internalHom ω).toEquiv X) :=
  weilAdjoint_eq_internalHom_weilOperator hs ▸ (hs.internalHom hs).conj_weilOperator X

/-- When `hs.hodgeLevel ≤ 1`, every `(hs.internalHom hs).piece r` with $2 \le |r|$ vanishes. -/
theorem internalHom_piece_eq_bot_of_hodgeLevel_le_one (hs : HodgeStructureOn W ω n)
    (hlvl : hs.hodgeLevel ≤ 1) {r : ℤ} (hr : 2 ≤ r.natAbs) : (hs.internalHom hs).piece r = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
  refine hs.addHom_ext_of_piece (g := 0) fun p x hx ↦ ?_
  rw [LinearMap.zero_apply]; by_contra hXx0
  have hx0 : x ≠ 0 := fun h0 ↦ hXx0 (by rw [h0, map_zero])
  have hb₁ := hs.hodgeLevel_le_iff.mp hlvl p ((Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩)
  have hb₂ := hs.hodgeLevel_le_iff.mp hlvl (p + r)
    ((Submodule.ne_bot_iff _).mpr ⟨X x, hs.map_mem_piece_of_mem_internalHom_piece hs hX hx, hXx0⟩)
  omega

/-- When `hs.hodgeLevel ≤ 1`, the step `(hs.internalHom hs).F (-1)` equals `⊤`. -/
theorem internalHom_F_neg_one_eq_top_of_hodgeLevel_le_one (hs : HodgeStructureOn W ω n)
    (hlvl : hs.hodgeLevel ≤ 1) : (hs.internalHom hs).F (-1) = ⊤ := top_unique <| by
  rw [← (hs.internalHom hs).iSup_piece_eq_top, (hs.internalHom hs).F_eq_iSup_piece (-1)]
  refine iSup_le fun r ↦ (le_or_gt (-1) r).elim (fun hr ↦ le_iSup₂_of_le r hr le_rfl) fun hr ↦ ?_
  rw [internalHom_piece_eq_bot_of_hodgeLevel_le_one hs hlvl (by omega)]; exact bot_le
end CocharAndWeil
section TypedEquivariance
variable {W₁ : Type v₁} {W₂ : Type v₂} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂] {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂}
  {n₁ n₂ r : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n₁} {hs₂ : HodgeStructureOn W₂ ω₂ n₂}
  {f : W₁ →ₗ[ℂ] W₂}
namespace IsTypedMorphism
/-- **Holomorphic cocharacter equivariance**: $\mu_{H_2}(z)(f(x)) = z^r f(\mu_{H_1}(z)(x))$. -/
theorem hodgeCochar_apply (hf : TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ f)
    (z : ℂˣ) (x : W₁) :
    hodgeCochar hs₂ z (f x) = (z : ℂ) ^ r • f (hodgeCochar hs₁ z x) :=
  LinearMap.congr_fun (hs₁.addHom_ext_of_piece (f := (hodgeCochar hs₂ z).toLinearMap ∘ₗ f)
    (g := (z : ℂ) ^ r • (f ∘ₗ (hodgeCochar hs₁ z).toLinearMap)) fun p _ hy ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
        hodgeCochar_apply_of_mem hs₂ z (hf.map_mem_piece hy), hodgeCochar_apply_of_mem hs₁ z hy,
        map_smul, smul_smul, ← zpow_add₀ z.ne_zero, add_comm r p]) x

/-- **Conjugate cocharacter equivariance**: $\overline{\mu}_{H_2}(z)(f(x)) =
z^r f(\overline{\mu}_{H_1}(z)(x))$. -/
theorem conjHodgeCochar_apply (hf : TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ f)
    (z : ℂˣ) (x : W₁) :
    conjHodgeCochar hs₂ z (f x) = (z : ℂ) ^ r • f (conjHodgeCochar hs₁ z x) :=
  LinearMap.congr_fun (hs₁.addHom_ext_of_piece (f := (conjHodgeCochar hs₂ z).toLinearMap ∘ₗ f)
    (g := (z : ℂ) ^ r • (f ∘ₗ (conjHodgeCochar hs₁ z).toLinearMap)) fun p _ hy ↦ by
      have hexp : n₂ - (p + r) = r + (n₁ - p) := by have := hf.weight_eq; omega
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
        conjHodgeCochar_apply_of_mem hs₂ z (hf.map_mem_piece hy),
        conjHodgeCochar_apply_of_mem hs₁ z hy, map_smul, smul_smul, hexp, zpow_add₀ z.ne_zero]) x

end IsTypedMorphism
end TypedEquivariance
end HodgeStructureOn
/-! ### 4. Deligne's Cartan Conjugation, Compact Real Form, and Deligne Lie Subalgebras -/
namespace Polarization
section CartanAndDeligne

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}
/-- **Deligne's Cartan conjugation** $\theta_P(X) = \mathrm{Ad}(C_H)(\overline{X})$. -/
noncomputable def cartanConj (P : Polarization hℂ hs) : (Vℂ →ₗ[ℂ] Vℂ) →ₗ⋆[ℂ] (Vℂ →ₗ[ℂ] Vℂ) :=
  let _ := P.Qint
  (HodgeStructureOn.weilAdjoint hs).comp
    ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv.toLinearMap

/-- Definitional formula for `cartanConj P` as `HodgeStructureOn.weilAdjoint hs` composed with
conjugation. -/
theorem cartanConj_def (P : Polarization hℂ hs) : cartanConj P =
    (HodgeStructureOn.weilAdjoint hs).comp
      ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv.toLinearMap := by
  rw [cartanConj]

/-- Pointwise evaluation of `cartanConj P` at an endomorphism `X`. -/
@[simp, grind =] theorem cartanConj_apply (P : Polarization hℂ hs) (X : Vℂ →ₗ[ℂ] Vℂ) :
    cartanConj P X =
      HodgeStructureOn.weilAdjoint hs
        (((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv X) := by
  rw [cartanConj_def]; rfl

/-- **Involutivity of Deligne's Cartan conjugation**: $\theta_P(\theta_P(X)) = X$. -/
@[grind =] theorem cartanConj_cartanConj (P : Polarization hℂ hs) (X : Vℂ →ₗ[ℂ] Vℂ) :
    cartanConj P (cartanConj P X) = X := by
  rw [cartanConj_apply, cartanConj_apply, HodgeStructureOn.conj_weilAdjoint,
    HodgeStructureOn.weilAdjoint_weilAdjoint, Conjugation.apply_apply]

/-- `cartanConj P` preserves composition of endomorphisms. -/
theorem cartanConj_comp_end (P : Polarization hℂ hs) (X Y : Vℂ →ₗ[ℂ] Vℂ) :
    cartanConj P (X ∘ₗ Y) = cartanConj P X ∘ₗ cartanConj P Y := by
  let c := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv
  have hconj : c (X ∘ₗ Y) = c X ∘ₗ c Y := by ext v; simp [c]
  rw [cartanConj_apply, hconj, HodgeStructureOn.weilAdjoint_comp_end, ← cartanConj_apply,
    ← cartanConj_apply]

/-- `cartanConj P` preserves the associative commutator bracket $X \circ Y - Y \circ X$. -/
theorem cartanConj_commutator (P : Polarization hℂ hs) (X Y : Vℂ →ₗ[ℂ] Vℂ) :
    cartanConj P (X ∘ₗ Y - Y ∘ₗ X) =
      cartanConj P X ∘ₗ cartanConj P Y - cartanConj P Y ∘ₗ cartanConj P X := by
  rw [map_sub, cartanConj_comp_end, cartanConj_comp_end]

/-- `HodgeStructureOn.weilAdjoint hs` leaves `P.infinitesimalIsometries` stable. -/
theorem weilAdjoint_mem_infinitesimalIsometries (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) :
    HodgeStructureOn.weilAdjoint hs X ∈ P.infinitesimalIsometries := by
  rw [P.mem_infinitesimalIsometries_iff] at hX ⊢; intro u v
  have hw : ∀ w, hs.weilOperator (hs.weilOperatorEquiv.symm w) = w := fun w ↦ by
    rw [← hs.weilOperatorEquiv_apply, hs.weilOperatorEquiv.apply_symm_apply]
  rw [HodgeStructureOn.weilAdjoint_apply_apply, HodgeStructureOn.weilAdjoint_apply_apply]
  conv_lhs => arg 1; arg 2; rw [← hw v]
  conv_lhs => arg 2; arg 1; arg 2; rw [← hw u]
  rw [P.Q_weilOperator, P.Q_weilOperator]; exact hX _ _

/-- **Stability of infinitesimal isometries under Cartan conjugation**. -/
theorem cartanConj_mem_infinitesimalIsometries (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) : cartanConj P X ∈ P.infinitesimalIsometries :=
  cartanConj_apply P X ▸ weilAdjoint_mem_infinitesimalIsometries P
    (P.isSubstructure_infinitesimalIsometries.conj_mem X hX)

/-- The **compact real form** $\mathfrak{m}_u = \{X \in \mathfrak{m} \mid \theta_P(X) = X\}$. -/
noncomputable def subspaceCompactRealForm (P : Polarization hℂ hs)
    (m : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) : Submodule ℝ (Vℂ →ₗ[ℂ] Vℂ) where
  carrier := {X | X ∈ m ∧ cartanConj P X = X}
  add_mem' {X Y} hX hY := ⟨m.add_mem hX.1 hY.1, by rw [map_add, hX.2, hY.2]⟩
  zero_mem' := ⟨m.zero_mem, map_zero (cartanConj P)⟩
  smul_mem' c {X} hX := ⟨by rw [← Complex.coe_smul]; exact m.smul_mem (c : ℂ) hX.1,
    by rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hX.2]⟩

/-- Underlying set of `subspaceCompactRealForm P m`. -/
theorem subspaceCompactRealForm_def (P : Polarization hℂ hs) (m : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) :
    (subspaceCompactRealForm P m : Set (Vℂ →ₗ[ℂ] Vℂ)) = {X | X ∈ m ∧ cartanConj P X = X} := by
  rw [subspaceCompactRealForm]; rfl

/-- Membership criterion for `subspaceCompactRealForm P m`. -/
@[simp, grind =] theorem mem_subspaceCompactRealForm_iff (P : Polarization hℂ hs)
    (m : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ subspaceCompactRealForm P m ↔ X ∈ m ∧ cartanConj P X = X := by
  rw [← SetLike.mem_coe, subspaceCompactRealForm_def]; rfl

/-- The **compact real form** $\mathfrak{g}_u$ of `P.infinitesimalIsometries`. -/
noncomputable def compactRealForm (P : Polarization hℂ hs) : Submodule ℝ (Vℂ →ₗ[ℂ] Vℂ) :=
  subspaceCompactRealForm P P.infinitesimalIsometries

/-- Definitional formula for `compactRealForm P` via `subspaceCompactRealForm P`. -/
theorem compactRealForm_def (P : Polarization hℂ hs) : compactRealForm P =
    subspaceCompactRealForm P P.infinitesimalIsometries := by rw [compactRealForm]

/-- Membership criterion for `compactRealForm P`. -/
@[simp, grind =] theorem mem_compactRealForm_iff (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ compactRealForm P ↔ X ∈ P.infinitesimalIsometries ∧ cartanConj P X = X := by
  rw [compactRealForm_def, mem_subspaceCompactRealForm_iff]

/-- `compactRealForm P` is an $\mathbb{R}$-submodule of `P.infinitesimalIsometries`. -/
theorem compactRealForm_le_infinitesimalIsometries (P : Polarization hℂ hs) :
    compactRealForm P ≤ P.infinitesimalIsometries.restrictScalars ℝ :=
  fun _ hX ↦ ((mem_compactRealForm_iff P).mp hX).1

/-- **Cartan Hermitian adjointness**: $h_P(X u, v) + h_P(u, \theta_P(X) v) = 0$ for
$X \in \mathfrak{g}_{\mathbb{C}}$. -/
theorem hodgeForm_apply_add_cartanConj (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) (u v : Vℂ) :
    P.hodgeForm (X u) v + P.hodgeForm u (cartanConj P X v) = 0 := by
  let c := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv
  have hconj_eval : latticeConj hℂ (X u) = c X (latticeConj hℂ u) := by simp [c]
  rw [P.hodgeForm_apply, P.hodgeForm_apply, hconj_eval,
    ← HodgeStructureOn.weilAdjoint_apply_weilOperator, ← cartanConj_apply]
  exact P.mem_infinitesimalIsometries_iff.mp (cartanConj_mem_infinitesimalIsometries P hX) _ v

/-- **Cartan positivity identity**: $h_P(v, -\theta_P(X)(X v)) = h_P(X v, X v)$ for
$X \in \mathfrak{g}_{\mathbb{C}}$. -/
theorem hodgeForm_neg_cartanConj_self (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) (v : Vℂ) :
    P.hodgeForm v (-(cartanConj P X (X v))) = P.hodgeForm (X v) (X v) := by
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left (hodgeForm_apply_add_cartanConj P hX v (X v))).symm

/-- Real-part nonnegativity $0 \le \mathrm{Re}\,h_P(v, -\theta_P(X)(X v))$ for
$X \in \mathfrak{g}_{\mathbb{C}}$. -/
theorem hodgeForm_neg_cartanConj_self_re_nonneg (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) (v : Vℂ) :
    0 ≤ (P.hodgeForm v (-(cartanConj P X (X v)))).re :=
  hodgeForm_neg_cartanConj_self P hX v ▸ (Complex.nonneg_iff.mp (P.hodgeForm_self_nonneg (X v))).1

/-- Reality $\mathrm{Im}\,h_P(v, -\theta_P(X)(X v)) = 0$ for $X \in \mathfrak{g}_{\mathbb{C}}$. -/
theorem hodgeForm_neg_cartanConj_self_im_eq_zero (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) (v : Vℂ) :
    (P.hodgeForm v (-(cartanConj P X (X v)))).im = 0 :=
  hodgeForm_neg_cartanConj_self P hX v ▸
    (Complex.nonneg_iff.mp (P.hodgeForm_self_nonneg (X v))).2.symm

/-- **Definiteness**: $(-\theta_P(X)) \circ X = 0 \iff X = 0$ for $X \in
\mathfrak{g}_{\mathbb{C}}$. -/
theorem neg_cartanConj_comp_self_eq_zero_iff (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) : (-(cartanConj P X)) ∘ₗ X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ LinearMap.ext fun v ↦ ?_, fun hX0 ↦ by rw [hX0, LinearMap.comp_zero]⟩
  have hv : -(cartanConj P X (X v)) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun h0 v
  exact P.hodgeForm_self_eq_zero_iff.mp
    (by rw [← hodgeForm_neg_cartanConj_self P hX v, hv, map_zero])

/-- Every element of `compactRealForm P` is skew-Hermitian for `P.hodgeForm`. -/
theorem hodgeForm_skewHermitian_of_mem_compactRealForm (P : Polarization hℂ hs)
    {X : Vℂ →ₗ[ℂ] Vℂ} (hX : X ∈ compactRealForm P) (u v : Vℂ) :
    P.hodgeForm (X u) v + P.hodgeForm u (X v) = 0 := by
  obtain ⟨hX_iso, hX_fix⟩ := (mem_compactRealForm_iff P).mp hX
  simpa only [hX_fix] using hodgeForm_apply_add_cartanConj P hX_iso u v

/-- `compactRealForm P` is closed under $X \circ Y - Y \circ X$. -/
theorem commutator_mem_compactRealForm (P : Polarization hℂ hs) {X Y : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ compactRealForm P) (hY : Y ∈ compactRealForm P) :
    X ∘ₗ Y - Y ∘ₗ X ∈ compactRealForm P := by
  obtain ⟨hXi, hXf⟩ := (mem_compactRealForm_iff P).mp hX
  obtain ⟨hYi, hYf⟩ := (mem_compactRealForm_iff P).mp hY
  exact (mem_compactRealForm_iff P).mpr
    ⟨P.lie_mem_infinitesimalIsometries hXi hYi, by rw [cartanConj_commutator, hXf, hYf]⟩

/-- `compactRealForm P` and `Complex.I • compactRealForm P` have trivial intersection. -/
theorem compactRealForm_inf_I_smul_eq_bot (P : Polarization hℂ hs) :
    compactRealForm P ⊓ Complex.I • compactRealForm P = ⊥ := by
  rw [eq_bot_iff]; rintro Y ⟨hYu, hYi⟩; rw [Submodule.mem_bot]
  rw [Submodule.coe_pointwise_smul, Set.mem_smul_set] at hYi; rcases hYi with ⟨Z, hZu, rfl⟩
  have hneg : Complex.I • Z = -(Complex.I • Z) := calc
    Complex.I • Z = cartanConj P (Complex.I • Z) := ((mem_compactRealForm_iff P).mp hYu).2.symm
    _ = starRingEnd ℂ Complex.I • cartanConj P Z := map_smulₛₗ (cartanConj P) Complex.I Z
    _ = -(Complex.I • Z) := by
      rw [Complex.conj_I, ((mem_compactRealForm_iff P).mp hZu).2, neg_smul]
  have htwo : (2 : ℂ) • (Complex.I • Z) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- **Cartan real direct-sum spanning**: $\mathfrak{g}_{\mathbb{C}} = \mathfrak{g}_u +
i \mathfrak{g}_u$. -/
theorem compactRealForm_sup_I_smul_eq_infinitesimalIsometries (P : Polarization hℂ hs) :
    compactRealForm P ⊔ Complex.I • compactRealForm P =
      P.infinitesimalIsometries.restrictScalars ℝ := by
  refine le_antisymm (sup_le (compactRealForm_le_infinitesimalIsometries P) ?_) fun X hX ↦ ?_
  · rintro Y hY
    have hYs : Y ∈ ((Complex.I • compactRealForm P : Submodule ℝ (Vℂ →ₗ[ℂ] Vℂ)) : Set _) := hY
    rw [Submodule.coe_pointwise_smul, Set.mem_smul_set] at hYs; rcases hYs with ⟨Z, hZ, rfl⟩
    exact P.infinitesimalIsometries.smul_mem Complex.I ((mem_compactRealForm_iff P).mp hZ).1
  · rw [Submodule.restrictScalars_mem] at hX
    have hθX := cartanConj_mem_infinitesimalIsometries P hX
    let X₁ : Vℂ →ₗ[ℂ] Vℂ := (2⁻¹ : ℂ) • (X + cartanConj P X)
    let X₂ : Vℂ →ₗ[ℂ] Vℂ := (-(2⁻¹ * Complex.I) : ℂ) • (X - cartanConj P X)
    have hX₁ : X₁ ∈ compactRealForm P := (mem_compactRealForm_iff P).mpr
      ⟨P.infinitesimalIsometries.smul_mem _ (P.infinitesimalIsometries.add_mem hX hθX), by
        simp only [X₁, map_smulₛₗ, map_add, cartanConj_cartanConj, map_inv₀, map_ofNat, add_comm]⟩
    have hX₂ : X₂ ∈ compactRealForm P := (mem_compactRealForm_iff P).mpr
      ⟨P.infinitesimalIsometries.smul_mem _ (P.infinitesimalIsometries.sub_mem hX hθX), by
        simp only [X₂, map_smulₛₗ, map_sub, cartanConj_cartanConj, map_neg, map_mul, map_inv₀,
          map_ofNat, Complex.conj_I, mul_neg, neg_neg]
        rw [← neg_sub X (cartanConj P X), smul_neg, neg_smul]⟩
    have hsum : X₁ + Complex.I • X₂ = X := by
      simp only [X₁, X₂, smul_smul]
      rw [show Complex.I * -(2⁻¹ * Complex.I) = (2⁻¹ : ℂ) by
        linear_combination -(2⁻¹ : ℂ) * Complex.I_sq, smul_add, smul_sub]
      ext v; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module
    exact hsum ▸ Submodule.add_mem_sup hX₁
      (Submodule.smul_mem_pointwise_smul X₂ Complex.I (compactRealForm P) hX₂)

/-- **Bundled `IsCompl` Cartan decomposition** of `P.infinitesimalIsometries.restrictScalars ℝ`. -/
theorem isCompl_compactRealForm_submoduleOf (P : Polarization hℂ hs) : IsCompl
    ((compactRealForm P).submoduleOf (P.infinitesimalIsometries.restrictScalars ℝ))
    ((Complex.I • compactRealForm P).submoduleOf
      (P.infinitesimalIsometries.restrictScalars ℝ)) := by
  have hle₁ := compactRealForm_le_infinitesimalIsometries P
  have hle₂ : Complex.I • compactRealForm P ≤ P.infinitesimalIsometries.restrictScalars ℝ :=
    le_sup_right.trans_eq (compactRealForm_sup_I_smul_eq_infinitesimalIsometries P)
  refine ⟨Submodule.disjoint_def.mpr fun ⟨x, _⟩ h1 h2 ↦ Subtype.ext
      ((Submodule.mem_bot ℝ).mp (compactRealForm_inf_I_smul_eq_bot P ▸ ⟨h1, h2⟩)),
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Submodule.mem_sup.mp ((compactRealForm_sup_I_smul_eq_infinitesimalIsometries P).symm ▸ hx)
  exact Submodule.add_mem_sup
    (show (⟨a, hle₁ ha⟩ : P.infinitesimalIsometries.restrictScalars ℝ) ∈ _ from ha)
    (show (⟨b, hle₂ hb⟩ : P.infinitesimalIsometries.restrictScalars ℝ) ∈ _ from hb)

/-- A $\mathbb{C}$-subspace $\mathfrak{m} \subseteq \mathrm{End}_{\mathbb{C}}(V_{\mathbb{C}})$ is a
**Deligne Lie subalgebra** for $P$ if it lies in `P.infinitesimalIsometries`, is closed under
$X \circ Y - Y \circ X$, forms a sub-Hodge structure of `internalHom hs hs`, and satisfies
$\mathfrak{m} \subseteq F^{-1}\mathcal{E}$. -/
def IsDeligneLieSubalgebra (P : Polarization hℂ hs) (m : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) : Prop :=
  m ≤ P.infinitesimalIsometries ∧ (∀ X ∈ m, ∀ Y ∈ m, X ∘ₗ Y - Y ∘ₗ X ∈ m) ∧
    (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).IsSubstructure m ∧
    m ≤ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).F (-1)

/-- Characterization of `IsDeligneLieSubalgebra P m` by its four defining axioms. -/
@[grind =] theorem isDeligneLieSubalgebra_iff (P : Polarization hℂ hs)
    {m : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)} : IsDeligneLieSubalgebra P m ↔
      m ≤ P.infinitesimalIsometries ∧ (∀ X ∈ m, ∀ Y ∈ m, X ∘ₗ Y - Y ∘ₗ X ∈ m) ∧
        (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).IsSubstructure m ∧
        m ≤ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).F (-1) := by
  rw [IsDeligneLieSubalgebra]
section LieBridges
attribute [local instance 100] LieRing.ofAssociativeRing
/-- `cartanConj P` preserves the Lie commutator bracket `⁅X, Y⁆`. -/
theorem cartanConj_lie (P : Polarization hℂ hs) (X Y : Module.End ℂ Vℂ) :
    cartanConj P ⁅X, Y⁆ = ⁅cartanConj P X, cartanConj P Y⁆ := cartanConj_commutator P X Y

/-- `compactRealForm P` is closed under `⁅X, Y⁆`. -/
theorem lie_mem_compactRealForm (P : Polarization hℂ hs) {X Y : Module.End ℂ Vℂ}
    (hX : X ∈ compactRealForm P) (hY : Y ∈ compactRealForm P) : ⁅X, Y⁆ ∈ compactRealForm P :=
  commutator_mem_compactRealForm P hX hY

/-- Characterization of `IsDeligneLieSubalgebra P m` using `⁅X, Y⁆`. -/
theorem isDeligneLieSubalgebra_iff_lie (P : Polarization hℂ hs)
    {m : Submodule ℂ (Module.End ℂ Vℂ)} : IsDeligneLieSubalgebra P m ↔
      m ≤ P.infinitesimalIsometries ∧ (∀ X ∈ m, ∀ Y ∈ m, ⁅X, Y⁆ ∈ m) ∧
        (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).IsSubstructure m ∧
        m ≤ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).F (-1) :=
  isDeligneLieSubalgebra_iff P
end LieBridges
namespace IsDeligneLieSubalgebra

variable {P : Polarization hℂ hs} {m : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)}

/-- A Deligne Lie subalgebra lies inside `P.infinitesimalIsometries`. -/
theorem le_infinitesimalIsometries (hm : IsDeligneLieSubalgebra P m) :
    m ≤ P.infinitesimalIsometries := ((isDeligneLieSubalgebra_iff P).mp hm).1

/-- A Deligne Lie subalgebra is closed under the associative commutator bracket. -/
theorem commutator_mem (hm : IsDeligneLieSubalgebra P m) {X Y : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ m) (hY : Y ∈ m) : X ∘ₗ Y - Y ∘ₗ X ∈ m :=
  ((isDeligneLieSubalgebra_iff P).mp hm).2.1 X hX Y hY

/-- A Deligne Lie subalgebra is a sub-Hodge structure of `internalHom hs hs`. -/
theorem isSubstructure (hm : IsDeligneLieSubalgebra P m) :
    (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).IsSubstructure m :=
  ((isDeligneLieSubalgebra_iff P).mp hm).2.2.1

/-- A Deligne Lie subalgebra satisfies Deligne's horizontality bound $m \le F^{-1}\mathcal{E}$. -/
theorem le_internalHom_F (hm : IsDeligneLieSubalgebra P m) :
    m ≤ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).F (-1) :=
  ((isDeligneLieSubalgebra_iff P).mp hm).2.2.2

/-- **Vanishing outside $\{-1, 0, 1\}$**: `m ⊓ (internalHom hs hs).piece r = ⊥` for $2 \le |r|$. -/
theorem inf_internalHom_piece_eq_bot_of_two_le_natAbs (hm : IsDeligneLieSubalgebra P m)
    {r : ℤ} (hr : 2 ≤ r.natAbs) :
    m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece r = ⊥ := by
  have hneg : ∀ q : ℤ, q ≤ -2 →
      m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece q = ⊥ := fun q hq ↦ by
    rw [eq_bot_iff]; rintro X ⟨hXm, hXq⟩
    exact Disjoint.le_bot
      ((TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).disjoint_piece_F_of_lt
        (by omega : q < -1))
      ⟨hXq, hm.le_internalHom_F hXm⟩
  rcases le_or_gt r (-2) with hr_le | hr_gt
  · exact hneg r hr_le
  · rw [eq_bot_iff]; rintro X ⟨hXm, hXr⟩; rw [Submodule.mem_bot]
    let conjE := (latticeConjugation hℂ).internalHom (latticeConjugation hℂ)
    have hc := (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).conj_mem_piece hXr
    rw [show n - n - r = -r by ring] at hc
    have h0 : conjE.toEquiv X ∈ (⊥ : Submodule ℂ _) :=
      hneg (-r) (by omega) ▸ ⟨hm.isSubstructure.conj_mem X hXm, hc⟩
    exact conjE.toEquiv.injective (((Submodule.mem_bot ℂ).mp h0).trans (map_zero _).symm)

/-- **Three-step Hodge decomposition**:
$\mathfrak{m} = \mathfrak{m}^{-1, 1} \oplus \mathfrak{m}^{0, 0} \oplus \mathfrak{m}^{1, -1}$. -/
theorem eq_sup_inf_piece (hm : IsDeligneLieSubalgebra P m) :
    m = (m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece (-1)) ⊔
        (m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece 0) ⊔
        (m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece 1) := by
  refine le_antisymm ?_ (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
  conv_lhs => rw [hm.isSubstructure.eq_iSup_inf_piece]
  refine iSup_le fun r ↦ ?_
  by_cases hr : 2 ≤ r.natAbs
  · rw [hm.inf_internalHom_piece_eq_bot_of_two_le_natAbs hr]; exact bot_le
  · obtain rfl | rfl | rfl : r = -1 ∨ r = 0 ∨ r = 1 := by omega
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right

/-- Every element of `m` splits into $+\mathrm{id}$ and $-\mathrm{id}$ `weilAdjoint` eigenvectors
on $\mathfrak{m}^{0, 0}$ and $\mathfrak{m}^{-1, 1} \oplus \mathfrak{m}^{1, -1}$. -/
theorem exists_decomp_weilAdjoint (hm : IsDeligneLieSubalgebra P m) {X : Vℂ →ₗ[ℂ] Vℂ} (hX : X ∈ m) :
    ∃ X₀ ∈ m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece 0,
      ∃ X₁ ∈ (m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece (-1)) ⊔
          (m ⊓ (TauCeti.Hodge.HodgeStructureOn.internalHom hs hs).piece 1),
        X = X₀ + X₁ ∧ HodgeStructureOn.weilAdjoint hs X₀ = X₀ ∧
          HodgeStructureOn.weilAdjoint hs X₁ = -X₁ := by
  have heq := hm.eq_sup_inf_piece; rw [sup_right_comm, sup_comm] at heq
  obtain ⟨X₀, hX₀, X₁, hX₁, rfl⟩ := Submodule.mem_sup.mp (heq ▸ hX)
  exact ⟨X₀, hX₀, X₁, hX₁, rfl, HodgeStructureOn.weilAdjoint_apply_of_mem_inf_piece_zero hs hX₀,
    HodgeStructureOn.weilAdjoint_apply_of_mem_inf_piece_neg_one_sup_one hs hX₁⟩
end IsDeligneLieSubalgebra
/-- **Automaticity of Deligne's horizontality axiom in Hodge level at most `1`**. -/
theorem isDeligneLieSubalgebra_infinitesimalIsometries_of_hodgeLevel_le_one
    (P : Polarization hℂ hs) (hlvl : hs.hodgeLevel ≤ 1) :
    IsDeligneLieSubalgebra P P.infinitesimalIsometries :=
  (isDeligneLieSubalgebra_iff P).mpr ⟨le_rfl,
    fun _ hX _ hY ↦ P.lie_mem_infinitesimalIsometries hX hY,
    P.isSubstructure_infinitesimalIsometries, by
      rw [HodgeStructureOn.internalHom_F_neg_one_eq_top_of_hodgeLevel_le_one hs hlvl]; exact le_top⟩
end CartanAndDeligne
end Polarization
/-! ### 5. Nontrivial Level-`1` Automaticity and Level-`3` Sharpness Witnesses on `ℤ²` -/
section LevelOneAndLevelThreeWitnesses
private noncomputable abbrev stdHS1 := StandardWeightOne.hodgeStructure (Fin 1)

private noncomputable abbrev stdPol1 := StandardWeightOne.polarization (Fin 1)

/-- `StandardWeightOne.hodgeStructure (Fin 1)` has Hodge level `1`. -/
theorem standardWeightOne_hodgeLevel_eq_one :
    (StandardWeightOne.hodgeStructure (Fin 1)).hodgeLevel = 1 := by
  have : Nontrivial (StandardWeightOne.ComplexSpace (Fin 1)) :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h (.inl 0))⟩
  exact stdHS1.hodgeLevel_eq_one_iff_isEffective.mpr
    (StandardWeightOne.isEffective_hodgeStructure _)

/-- `(StandardWeightOne.polarization (Fin 1)).infinitesimalIsometries` is nontrivial. -/
scoped instance standardWeightOneInfinitesimalIsometries_nontrivial :
    Nontrivial (StandardWeightOne.polarization (Fin 1)).infinitesimalIsometries :=
  ⟨⟨0, Submodule.zero_mem _⟩,
    ⟨stdHS1.weilOperator, (stdPol1.mem_liePiece_iff.mp standardWeightOneWeil_mem_liePiece_zero).1⟩,
    fun h ↦ standardWeightOneWeil_ne_zero (congrArg Subtype.val h).symm⟩

/-- **Positive `[Nontrivial]` witness**: on `StandardWeightOne (Fin 1)`, `infinitesimalIsometries`
is a nontrivial Deligne Lie subalgebra. -/
theorem isDeligneLieSubalgebra_standardWeightOne :
    Polarization.IsDeligneLieSubalgebra (StandardWeightOne.polarization (Fin 1))
      (StandardWeightOne.polarization (Fin 1)).infinitesimalIsometries :=
  Polarization.isDeligneLieSubalgebra_infinitesimalIsometries_of_hodgeLevel_le_one stdPol1
    standardWeightOne_hodgeLevel_eq_one.le

/-- Generator $(1, i) \in \mathbb{C}^2$ of $H^{2, -1}$ in the level-`3` symplectic witness. -/
def levelThreePosVec : StandardWeightOne.ComplexSpace (Fin 1) :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ Complex.I)

/-- Generator $(1, -i) \in \mathbb{C}^2$ of $H^{-1, 2}$ in the level-`3` symplectic witness. -/
def levelThreeNegVec : StandardWeightOne.ComplexSpace (Fin 1) :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -Complex.I)

private noncomputable def lvl3Pieces (p : ℤ) :
    Submodule ℂ (StandardWeightOne.ComplexSpace (Fin 1)) :=
  if p = 2 then stdHS1.piece 0 else if p = -1 then stdHS1.piece 1 else ⊥

private lemma stdEigenspace_eq_span (s : ℂ) (hs : s ^ 2 = -1) :
    Module.End.eigenspace (toLin' (J (Fin 1) ℂ)) s =
      Submodule.span ℂ {Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ -s)} := by
  ext x; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x (.inl 0), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h0 := congrFun hx (.inl 0)
    simp only [J, toLin'_apply, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec, zero_add,
      Sum.elim_inl, Pi.neg_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h0
    ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0] <;> simp; linear_combination h0
  · subst hc; ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0]
    · simp [J, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec, mul_comm]
    · simp only [J, toLin'_apply, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec, add_zero,
        Function.comp_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
      linear_combination c * hs

private lemma stdPiece_zero_eq_span : stdHS1.piece 0 = Submodule.span ℂ {levelThreePosVec} := by
  rw [StandardWeightOne.hodgeStructure_piece_zero,
    stdEigenspace_eq_span (-Complex.I) (by simp), neg_neg]; rfl

private lemma stdPiece_one_eq_span : stdHS1.piece 1 = Submodule.span ℂ {levelThreeNegVec} := by
  rw [StandardWeightOne.hodgeStructure_piece_one, stdEigenspace_eq_span Complex.I Complex.I_sq]; rfl

private theorem isHodgeDecomposition_lvl3Pieces : IsHodgeDecomposition
    (latticeConjugation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))) 1
    lvl3Pieces where
  isInternal := by
    classical
    have hdisj01 : Disjoint (stdHS1.piece 0) (stdHS1.piece 1) :=
      (stdHS1.piece_iSupIndep 0).mono_right (le_iSup₂_of_le 1 (by decide) le_rfl)
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun p ↦ ?_) ?_
    · rw [disjoint_iff, eq_bot_iff]; rintro u ⟨hu, hrest⟩
      dsimp only [lvl3Pieces] at hu; split_ifs at hu with hp2 hp1
      · subst hp2
        have hle : (⨆ (q : ℤ) (_ : q ≠ 2), lvl3Pieces q) ≤ stdHS1.piece 1 := iSup₂_le fun q hq ↦ by
          by_cases hq1 : q = -1 <;> simp [lvl3Pieces, hq, hq1]
        exact Disjoint.le_bot hdisj01 ⟨hu, hle hrest⟩
      · subst hp1
        have hle : (⨆ (q : ℤ) (_ : q ≠ -1), lvl3Pieces q) ≤ stdHS1.piece 0 := iSup₂_le fun q hq ↦ by
          by_cases hq2 : q = 2 <;> simp [lvl3Pieces, hq, hq2]
        exact Disjoint.le_bot hdisj01.symm ⟨hu, hle hrest⟩
      · exact hu
    · refine top_unique (stdHS1.iSup_piece_eq_top ▸ iSup_le fun r ↦ ?_)
      rcases eq_or_ne r 0 with rfl | hr0
      · exact le_iSup_of_le 2 (by simp [lvl3Pieces])
      · rcases eq_or_ne r 1 with rfl | hr1
        · exact le_iSup_of_le (-1) (by simp [lvl3Pieces])
        · rw [StandardWeightOne.hodgeStructure_piece_eq_bot (Fin 1) hr0 hr1]; exact bot_le
  map_conj p := by
    rcases eq_or_ne p 2 with rfl | hp2
    · simp only [lvl3Pieces, ↓reduceIte, show (1 : ℤ) - 2 = -1 by ring,
        show (-1 : ℤ) ≠ 2 by decide, stdHS1.conj_piece]; rfl
    · rcases eq_or_ne p (-1) with rfl | hp1
      · simp only [lvl3Pieces, show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte,
          show (1 : ℤ) - -1 = 2 by ring, stdHS1.conj_piece]; rfl
      · simp only [lvl3Pieces, hp2, hp1, show 1 - p ≠ 2 by omega, show 1 - p ≠ -1 by omega,
          ↓reduceIte, Submodule.map_bot]
  exists_forall_lt_eq_bot := ⟨-1, fun p hp ↦ by
    simp only [lvl3Pieces, show p ≠ 2 by omega, show p ≠ -1 by omega, ↓reduceIte]⟩

/-- Weight-`1`, Hodge-level-`3` integral pure Hodge structure on
`StandardWeightOne.Lattice (Fin 1)` ($\mathbb{Z}^2$) with $H^{2, -1} = \mathbb{C}(1, i)$ and
$H^{-1, 2} = \mathbb{C}(1, -i)$. -/
noncomputable def levelThreeWeightOneHodgeStructure :
    HodgeStructure (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1 :=
  TauCeti.Hodge.HodgeStructureOn.ofDecomposition isHodgeDecomposition_lvl3Pieces

/-- Explicit formula for the Hodge components of `levelThreeWeightOneHodgeStructure`. -/
@[simp] theorem levelThreeWeightOneHodgeStructure_piece (p : ℤ) :
    levelThreeWeightOneHodgeStructure.piece p = if p = 2 then Submodule.span ℂ {levelThreePosVec}
      else if p = -1 then Submodule.span ℂ {levelThreeNegVec} else ⊥ := by
  rw [levelThreeWeightOneHodgeStructure, TauCeti.Hodge.HodgeStructureOn.ofDecomposition_piece,
    lvl3Pieces, stdPiece_zero_eq_span, stdPiece_one_eq_span]

/-- `levelThreeWeightOneHodgeStructure` has Hodge level `3`. -/
theorem levelThreeWeightOneHodgeStructure_hodgeLevel :
    levelThreeWeightOneHodgeStructure.hodgeLevel = 3 := by
  have hp2 : levelThreeWeightOneHodgeStructure.piece 2 ≠ ⊥ := by
    simp only [levelThreeWeightOneHodgeStructure_piece, ↓reduceIte]
    exact (Submodule.ne_bot_iff _).mpr
      ⟨levelThreePosVec, Submodule.subset_span rfl, fun h ↦ one_ne_zero (congrFun h (.inl 0))⟩
  refine le_antisymm (levelThreeWeightOneHodgeStructure.hodgeLevel_le_iff.mpr fun p hp ↦ ?_) ?_
  · rw [levelThreeWeightOneHodgeStructure_piece] at hp
    split_ifs at hp <;> first | omega | exact absurd rfl hp
  · simpa using levelThreeWeightOneHodgeStructure.natAbs_two_mul_sub_le_hodgeLevel hp2

/-- `StandardWeightOne.riemannForm (Fin 1)` polarizes `levelThreeWeightOneHodgeStructure`. -/
theorem isPolarization_levelThreeWeightOne :
    IsPolarization (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
      levelThreeWeightOneHodgeStructure (StandardWeightOne.riemannForm (Fin 1)) where
  symm_weight := StandardWeightOne.polarization_Qint (Fin 1) ▸ stdPol1.isPolarization.symm_weight
  nondegenerate :=
    StandardWeightOne.polarization_Qint (Fin 1) ▸ stdPol1.isPolarization.nondegenerate
  orthogonal p x hx y hy := by
    rw [← StandardWeightOne.polarization_Qint]
    have hF_le : ∀ q : ℤ, 0 ≤ q → levelThreeWeightOneHodgeStructure.F q ≤ stdHS1.conjF 1 :=
      fun q hq ↦ by
        rw [levelThreeWeightOneHodgeStructure.F_eq_iSup_piece q]
        refine iSup₂_le fun r (hr : q ≤ r) ↦ ?_
        rw [levelThreeWeightOneHodgeStructure, TauCeti.Hodge.HodgeStructureOn.ofDecomposition_piece,
          lvl3Pieces]
        split_ifs <;> first | exact stdHS1.piece_le_conjF 0 | omega | exact bot_le
    have hF_bot : ∀ q : ℤ, 3 ≤ q → levelThreeWeightOneHodgeStructure.F q = ⊥ := fun q hq ↦ by
      rw [levelThreeWeightOneHodgeStructure.F_eq_iSup_piece q, eq_bot_iff]
      refine iSup₂_le fun r (hr : q ≤ r) ↦ ?_
      rw [levelThreeWeightOneHodgeStructure_piece]; split_ifs <;> first | omega | exact le_rfl
    rcases lt_or_ge p 0 with hp0 | hp0
    · rw [(Submodule.mem_bot ℂ).mp (hF_bot (1 + 1 - p) (by omega) ▸ hy : y ∈ ⊥), map_zero]
    · rcases le_or_gt 3 p with hp3 | hp3
      · rw [(Submodule.mem_bot ℂ).mp (hF_bot p hp3 ▸ hx : x ∈ ⊥), map_zero, LinearMap.zero_apply]
      · exact stdPol1.isPolarization.orthogonal_conjF 1 (hF_le p hp0 hx)
          (hF_le (1 + 1 - p) (by omega) hy)
  positive p x hx hx0 := by
    rw [← StandardWeightOne.polarization_Qint]
    rw [levelThreeWeightOneHodgeStructure, TauCeti.Hodge.HodgeStructureOn.ofDecomposition_piece,
      lvl3Pieces] at hx
    split_ifs at hx with hp2 hp1
    · rw [hp2, show Complex.I ^ (2 * (2 : ℤ) - 1) = Complex.I ^ (2 * (0 : ℤ) - 1) by
        rw [Complex.I_zpow_eq_zpow_mod (2 * 2 - 1), Complex.I_zpow_eq_zpow_mod (2 * 0 - 1)]; rfl]
      exact stdPol1.isPolarization.positive 0 x hx hx0
    · rw [hp1, show Complex.I ^ (2 * (-1 : ℤ) - 1) = Complex.I ^ (2 * (1 : ℤ) - 1) by
        rw [Complex.I_zpow_eq_zpow_mod (2 * -1 - 1), Complex.I_zpow_eq_zpow_mod (2 * 1 - 1)]; rfl]
      exact stdPol1.isPolarization.positive 1 x hx hx0
    · exact absurd ((Submodule.mem_bot ℂ).mp hx) hx0

/-- Bundled polarization of `levelThreeWeightOneHodgeStructure` by
`StandardWeightOne.riemannForm (Fin 1)`. -/
noncomputable def levelThreeWeightOnePolarization :
    Polarization (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
      levelThreeWeightOneHodgeStructure :=
  ⟨StandardWeightOne.riemannForm (Fin 1), isPolarization_levelThreeWeightOne⟩

/-- The integral form of `levelThreeWeightOnePolarization` is the standard Riemann form. -/
@[simp, grind =] theorem levelThreeWeightOnePolarization_Qint :
    levelThreeWeightOnePolarization.Qint = StandardWeightOne.riemannForm (Fin 1) := by
  rw [levelThreeWeightOnePolarization]

/-- `standardWeightOneHorizontalElem` lies in `levelThreeWeightOnePolarization.liePiece 3`. -/
theorem standardWeightOneHorizontalElem_mem_levelThree_liePiece :
    standardWeightOneHorizontalElem ∈ levelThreeWeightOnePolarization.liePiece 3 := by
  have hmem0 :=
    stdPol1.mem_horizontalSubspace_iff.mp standardWeightOneHorizontalElem_mem_horizontalSubspace
  have hQeq : levelThreeWeightOnePolarization.Q = stdPol1.Q := by
    rw [TauCeti.Hodge.Polarization.Q_def, TauCeti.Hodge.Polarization.Q_def,
      levelThreeWeightOnePolarization_Qint, StandardWeightOne.polarization_Qint]
  refine levelThreeWeightOnePolarization.mem_liePiece_iff.mpr ⟨?_, ?_⟩
  · rw [levelThreeWeightOnePolarization.mem_infinitesimalIsometries_iff, hQeq]
    exact stdPol1.mem_infinitesimalIsometries_iff.mp hmem0.1
  · rw [TauCeti.Hodge.HodgeStructureOn.mem_internalHom_piece_iff]; intro a x hx
    rw [levelThreeWeightOneHodgeStructure, TauCeti.Hodge.HodgeStructureOn.ofDecomposition_piece,
      lvl3Pieces] at hx
    split_ifs at hx with ha2 ha1
    · subst ha2
      have hx' := stdHS1.map_mem_piece_of_mem_internalHom_piece stdHS1 hmem0.2 hx
      rw [zero_add,
        StandardWeightOne.hodgeStructure_piece_eq_bot (Fin 1) (by decide) (by decide)] at hx'
      rw [(Submodule.mem_bot ℂ).mp hx']; exact Submodule.zero_mem _
    · subst ha1
      have hx' := stdHS1.map_mem_piece_of_mem_internalHom_piece stdHS1 hmem0.2 hx
      rw [add_neg_cancel] at hx'
      simpa only [show (-1 : ℤ) + 3 = 2 by ring, levelThreeWeightOneHodgeStructure_piece,
        ↓reduceIte, ← stdPiece_zero_eq_span] using hx'
    · rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _

/-- `levelThreeWeightOnePolarization.infinitesimalIsometries` is nontrivial. -/
scoped instance levelThreeWeightOneInfinitesimalIsometries_nontrivial :
    Nontrivial levelThreeWeightOnePolarization.infinitesimalIsometries :=
  ⟨⟨0, Submodule.zero_mem _⟩, ⟨standardWeightOneHorizontalElem,
      (levelThreeWeightOnePolarization.mem_liePiece_iff.mp
        standardWeightOneHorizontalElem_mem_levelThree_liePiece).1⟩,
    fun h ↦ standardWeightOneHorizontalElem_ne_zero (congrArg Subtype.val h).symm⟩

/-- **Negative `[Nontrivial]` witness in Hodge level `3`**: on `levelThreeWeightOnePolarization`,
`infinitesimalIsometries` is a nontrivial Lie-closed sub-Hodge structure failing
`IsDeligneLieSubalgebra`. -/
theorem not_isDeligneLieSubalgebra_levelThreeWeightOne :
    ¬ Polarization.IsDeligneLieSubalgebra levelThreeWeightOnePolarization
      levelThreeWeightOnePolarization.infinitesimalIsometries := fun hm ↦ by
  have hmem := levelThreeWeightOnePolarization.mem_liePiece_iff.mp
    standardWeightOneHorizontalElem_mem_levelThree_liePiece
  have hbot := hm.inf_internalHom_piece_eq_bot_of_two_le_natAbs (r := 3) (by decide)
  have h0 : standardWeightOneHorizontalElem ∈
      levelThreeWeightOnePolarization.infinitesimalIsometries ⊓
        (TauCeti.Hodge.HodgeStructureOn.internalHom levelThreeWeightOneHodgeStructure
          levelThreeWeightOneHodgeStructure).piece 3 := ⟨hmem.1, hmem.2⟩
  rw [hbot] at h0; exact standardWeightOneHorizontalElem_ne_zero ((Submodule.mem_bot ℂ).mp h0)

/-- Packaged sharpness witness for Hodge-level-`1` automaticity on $(\mathbb{Z}^2, J_1)$. -/
theorem exists_level_three_polarized_not_isDeligneLieSubalgebra :
    ∃ (hs₃ : HodgeStructure (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1)
      (P₃ : Polarization (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) hs₃),
      P₃.Qint = StandardWeightOne.riemannForm (Fin 1) ∧ hs₃.hodgeLevel = 3 ∧
      Nontrivial P₃.infinitesimalIsometries ∧
      (∀ X ∈ P₃.infinitesimalIsometries, ∀ Y ∈ P₃.infinitesimalIsometries,
        X ∘ₗ Y - Y ∘ₗ X ∈ P₃.infinitesimalIsometries) ∧
      (TauCeti.Hodge.HodgeStructureOn.internalHom hs₃ hs₃).IsSubstructure
        P₃.infinitesimalIsometries ∧
      ¬ Polarization.IsDeligneLieSubalgebra P₃ P₃.infinitesimalIsometries :=
  ⟨levelThreeWeightOneHodgeStructure, levelThreeWeightOnePolarization,
    levelThreeWeightOnePolarization_Qint, levelThreeWeightOneHodgeStructure_hodgeLevel,
    levelThreeWeightOneInfinitesimalIsometries_nontrivial,
    fun _ hX _ hY ↦ levelThreeWeightOnePolarization.lie_mem_infinitesimalIsometries hX hY,
    levelThreeWeightOnePolarization.isSubstructure_infinitesimalIsometries,
    not_isDeligneLieSubalgebra_levelThreeWeightOne⟩
end LevelOneAndLevelThreeWitnesses
end Hodge
