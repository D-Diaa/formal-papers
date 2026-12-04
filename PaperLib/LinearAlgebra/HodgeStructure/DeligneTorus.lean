module

public import TauCeti.Geometry.Hodge.HodgeForm
public import TauCeti.Geometry.Hodge.Prod
public import TauCeti.Geometry.Hodge.Tate.Twist

/-!
# Deligne's Torus Representation on Pure Hodge Structures

This module develops the linear-algebraic representation theory of **Deligne's torus**
$\mathbb{S}(\mathbb{R}) = \mathbb{C}^\times$ on pure Hodge structures
(`TauCeti.Hodge.HodgeStructureOn` and `TauCeti.Hodge.HodgeStructure`), establishing Deligne's
equivalence between pure Hodge structures of weight $n$ and conjugation-equivariant group
representations of $\mathbb{C}^\times$ concentrated in total weight $n$ and bounded below:

1. `HodgeStructureOn.deligneTorusEnd` acts on `hs.piece p` by $z^p \bar{z}^{n-p}$, bundles into
   `HodgeStructureOn.deligneTorusRep : ℂˣ →* (W ≃ₗ[ℂ] W)`, commutes with `ω`, and descends to
   `HodgeStructureOn.realDeligneTorusRep` on `realPoints ω.toEquiv.toLinearMap`.
2. Real units $r \in \mathbb{R}^\times$ act globally by $r^n$, `deligneUnitI` ($i$) evaluates to
   `hs.weilOperator` and `hs.weilOperatorEquiv`, and `deligneTorusRep` intertwines Hodge morphisms,
   `comap`, `tate m`, and `hs.tateTwist m`.
3. For polarized pure Hodge structures, `hs.deligneTorusRep z` scales `P.Q` and `P.hodgeForm` by
   $(\mathrm{normSq}\,z)^n$, acting orthogonally on `P.Q` and unitarily on `P.hodgeForm` along
   $\mathrm{normSq}\,z = 1$ (equivalently $\|z\| = 1$).
4. For any $\rho : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$ without finite-dimensionality
   assumptions, `deligneWeightSpace ρ p q` is unconditionally independent over $\mathbb{Z} \times
   \mathbb{Z}$, and `deligneTorusEquiv` identifies `HodgeStructureOn W ω n` with representations
   satisfying `IsDeligneTorusHodgeRep ω n ρ`.
5. Explicit positive and negative `[Nontrivial]` witnesses for `IsDeligneTorusHodgeRep` on
   $\mathbb{C} \times \mathbb{C}$.

## Main declarations

* `TauCeti.Hodge.HodgeStructureOn.deligneTorusEnd`,
  `TauCeti.Hodge.HodgeStructureOn.deligneTorusRep`,
  `TauCeti.Hodge.HodgeStructureOn.conj_deligneTorusRep`,
  `TauCeti.Hodge.HodgeStructureOn.realDeligneTorusRep`,
  `TauCeti.Hodge.HodgeStructureOn.realPointsEquiv_baseChange_realDeligneTorusRep_apply`.
* `TauCeti.Hodge.deligneUnitI`, `TauCeti.Hodge.HodgeStructureOn.deligneTorusRep_ofReal_apply`,
  `TauCeti.Hodge.HodgeStructureOn.deligneTorusEnd_deligneUnitI`,
  `TauCeti.Hodge.HodgeStructureOn.deligneTorusRep_deligneUnitI`,
  `TauCeti.Hodge.HodgeStructureOn.IsMorphism.commutes_deligneTorusRep`,
  `TauCeti.Hodge.HodgeStructure.Hom.commutes_deligneTorusRep`,
  `TauCeti.Hodge.tate_deligneTorusRep_apply`,
  `TauCeti.Hodge.HodgeStructureOn.tateTwist_deligneTorusRep_apply`.
* `TauCeti.Hodge.IsPolarization.bilinForm_deligneTorusRep`,
  `TauCeti.Hodge.Polarization.Q_deligneTorusRep`,
  `TauCeti.Hodge.Polarization.hodgeForm_deligneTorusRep`,
  `TauCeti.Hodge.Polarization.isOrthogonal_deligneTorusRep_of_normSq_eq_one`,
  `TauCeti.Hodge.Polarization.hodgeForm_deligneTorusRep_of_normSq_eq_one`.
* `TauCeti.Hodge.deligneWeightSpace`, `TauCeti.Hodge.iSupIndep_deligneWeightSpace`,
  `TauCeti.Hodge.map_conj_deligneWeightSpace`, `TauCeti.Hodge.IsDeligneTorusHodgeRep`,
  `TauCeti.Hodge.HodgeStructureOn.deligneWeightSpace_deligneTorusRep`,
  `TauCeti.Hodge.HodgeStructureOn.ofDeligneTorusRep`, `TauCeti.Hodge.deligneTorusEquiv`.
* `TauCeti.Hodge.exists_isDeligneTorusHodgeRep_complexProd`,
  `TauCeti.Hodge.exists_not_isDeligneTorusHodgeRep_complexProd`.
-/

public section

namespace TauCeti.Hodge

open IsBaseChange
open scoped DirectSum TensorProduct

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Deligne's torus representation and real descent -/

namespace HodgeStructureOn
section TorusAction

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n : ℤ}

/-- Complex-linear endomorphism attached to $z \in \mathbb{C}^\times$ by a pure Hodge structure of
weight $n$, acting on `hs.piece p` ($H^{p, n-p}$) by $z^p \bar{z}^{n-p}$. -/
noncomputable def deligneTorusEnd (hs : HodgeStructureOn W ω n) (z : ℂˣ) : W →ₗ[ℂ] W :=
  (DirectSum.toModule ℂ ℤ W fun p ↦
    ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • (hs.piece p).subtype) ∘ₗ
    hs.decomposition.toLinearMap

/-- Explicit DirectSum-assembly formula for `deligneTorusEnd`. -/
theorem deligneTorusEnd_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    hs.deligneTorusEnd z =
      (DirectSum.toModule ℂ ℤ W fun p ↦
        ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • (hs.piece p).subtype) ∘ₗ
        hs.decomposition.toLinearMap := by rw [deligneTorusEnd]

/-- On `hs.piece p`, `deligneTorusEnd z` acts by $z^p \bar{z}^{n-p}$. -/
@[grind ←]
theorem deligneTorusEnd_apply_of_mem (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ} {x : W}
    (hx : x ∈ hs.piece p) :
    hs.deligneTorusEnd z x = ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • x := by
  rw [deligneTorusEnd_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hs.decomposition_apply_of_mem hx, DirectSum.toModule_lof]; rfl

@[simp, grind =]
theorem deligneTorusEnd_apply_coe_piece (hs : HodgeStructureOn W ω n) (z : ℂˣ) (p : ℤ)
    (x : hs.piece p) :
    hs.deligneTorusEnd z (x : W) =
      ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • (x : W) :=
  hs.deligneTorusEnd_apply_of_mem z x.2

/-- `deligneTorusEnd z` is uniquely determined by its scalar action on each Hodge component. -/
theorem deligneTorusEnd_unique (hs : HodgeStructureOn W ω n) (z : ℂˣ) (f : W →ₗ[ℂ] W)
    (hf : ∀ p : ℤ, ∀ x ∈ hs.piece p,
      f x = ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • x) :
    f = hs.deligneTorusEnd z :=
  hs.addHom_ext_of_piece fun p x hx ↦ by rw [hf p x hx, hs.deligneTorusEnd_apply_of_mem z hx]

/-- `deligneTorusEnd z` preserves membership in every Hodge component. -/
theorem deligneTorusEnd_mem_piece (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ} {x : W}
    (hx : x ∈ hs.piece p) : hs.deligneTorusEnd z x ∈ hs.piece p := by
  rw [hs.deligneTorusEnd_apply_of_mem z hx]; exact Submodule.smul_mem _ _ hx

@[simp] theorem deligneTorusEnd_piece (hs : HodgeStructureOn W ω n) (z : ℂˣ) (p : ℤ) :
    (hs.piece p).map (hs.deligneTorusEnd z) = hs.piece p := by
  refine le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hs.deligneTorusEnd_mem_piece z hy)
    fun y hy ↦ ?_
  let c : ℂ := (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero p z.ne_zero)
    (zpow_ne_zero (n - p) ((map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero))
  exact ⟨c⁻¹ • y, Submodule.smul_mem _ _ hy, by
    rw [hs.deligneTorusEnd_apply_of_mem z (Submodule.smul_mem _ _ hy), smul_smul,
      mul_inv_cancel₀ hc0, one_smul]⟩

@[simp] theorem deligneTorusEnd_F (hs : HodgeStructureOn W ω n) (z : ℂˣ) (p : ℤ) :
    (hs.F p).map (hs.deligneTorusEnd z) = hs.F p := by
  rw [hs.F_eq_iSup_piece p]; simp only [Submodule.map_iSup, hs.deligneTorusEnd_piece]

@[simp] theorem deligneTorusEnd_conjF (hs : HodgeStructureOn W ω n) (z : ℂˣ) (p : ℤ) :
    (hs.conjF p).map (hs.deligneTorusEnd z) = hs.conjF p := by
  rw [hs.conjF_eq_iSup_piece p]; simp only [Submodule.map_iSup, hs.deligneTorusEnd_piece]

/-- `hs.proj p` intertwines `deligneTorusEnd z` with multiplication by $z^p \bar{z}^{n-p}$. -/
theorem proj_deligneTorusEnd (hs : HodgeStructureOn W ω n) (z : ℂˣ) (p : ℤ) (x : W) :
    hs.proj p (hs.deligneTorusEnd z x) =
      ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • hs.proj p x := by
  refine hs.piece_induction_on
    (motive := fun y ↦ hs.proj p (hs.deligneTorusEnd z y) =
      ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • hs.proj p y) x
    (fun q y hy ↦ ?_) fun y₁ y₂ hy₁ hy₂ ↦ by simp only [map_add, hy₁, hy₂, smul_add]
  rw [hs.deligneTorusEnd_apply_of_mem z hy, map_smul]
  rcases eq_or_ne q p with rfl | hqp
  · rfl
  · rw [hs.proj_apply_eq_zero_of_mem_of_ne hy hqp, smul_zero, smul_zero]

/-- `deligneTorusEnd z` commutes with every Hodge projection `hs.proj p`. -/
theorem deligneTorusEnd_proj (hs : HodgeStructureOn W ω n) (z : ℂˣ) (p : ℤ) (x : W) :
    hs.deligneTorusEnd z (hs.proj p x) = hs.proj p (hs.deligneTorusEnd z x) := by
  rw [hs.deligneTorusEnd_apply_of_mem z (hs.proj_mem p x), hs.proj_deligneTorusEnd z p x]

@[simp] theorem deligneTorusEnd_one (hs : HodgeStructureOn W ω n) :
    hs.deligneTorusEnd 1 = LinearMap.id :=
  hs.addHom_ext_of_piece fun p x hx ↦ by rw [hs.deligneTorusEnd_apply_of_mem 1 hx]; simp

/-- `deligneTorusEnd` converts multiplication in $\mathbb{C}^\times$ into composition. -/
theorem deligneTorusEnd_mul (hs : HodgeStructureOn W ω n) (z w : ℂˣ) :
    hs.deligneTorusEnd (z * w) = hs.deligneTorusEnd z ∘ₗ hs.deligneTorusEnd w :=
  hs.addHom_ext_of_piece fun p x hx ↦ by
    rw [hs.deligneTorusEnd_apply_of_mem (z * w) hx, LinearMap.comp_apply,
      hs.deligneTorusEnd_apply_of_mem z (hs.deligneTorusEnd_mem_piece w hx),
      hs.deligneTorusEnd_apply_of_mem w hx, smul_smul]
    congr 1; rw [Units.val_mul, mul_zpow, map_mul, mul_zpow]; ring

@[simp] theorem deligneTorusEnd_comp_inv (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    hs.deligneTorusEnd z ∘ₗ hs.deligneTorusEnd z⁻¹ = LinearMap.id := by
  rw [← hs.deligneTorusEnd_mul, mul_inv_cancel, hs.deligneTorusEnd_one]

@[simp] theorem deligneTorusEnd_inv_comp (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    hs.deligneTorusEnd z⁻¹ ∘ₗ hs.deligneTorusEnd z = LinearMap.id := by
  rw [← hs.deligneTorusEnd_mul, inv_mul_cancel, hs.deligneTorusEnd_one]

/-- **Deligne's torus representation** $\mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$ of a
pure Hodge structure of weight $n$, acting on $H^{p, n-p}$ by $z^p \bar{z}^{n-p}$. -/
noncomputable def deligneTorusRep (hs : HodgeStructureOn W ω n) : ℂˣ →* (W ≃ₗ[ℂ] W) where
  toFun z := LinearEquiv.ofLinearMap (hs.deligneTorusEnd z) (hs.deligneTorusEnd z⁻¹)
    (hs.deligneTorusEnd_comp_inv z) (hs.deligneTorusEnd_inv_comp z)
  map_one' := by ext x; simp [LinearEquiv.ofLinearMap]
  map_mul' z w := by
    ext x; simp [LinearEquiv.ofLinearMap, hs.deligneTorusEnd_mul, mul_apply_eq_comp]

/-- Explicit `LinearEquiv.ofLinearMap` formula for `deligneTorusRep`. -/
theorem deligneTorusRep_def (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    hs.deligneTorusRep z = LinearEquiv.ofLinearMap (hs.deligneTorusEnd z) (hs.deligneTorusEnd z⁻¹)
      (hs.deligneTorusEnd_comp_inv z) (hs.deligneTorusEnd_inv_comp z) := by
  rw [deligneTorusRep]; rfl

@[simp, grind =] theorem deligneTorusRep_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    hs.deligneTorusRep z x = hs.deligneTorusEnd z x := by simp [deligneTorusRep_def]

@[simp, grind =] theorem deligneTorusRep_symm_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    (hs.deligneTorusRep z).symm x = hs.deligneTorusEnd z⁻¹ x := by simp [deligneTorusRep_def]

/-- Pointwise evaluation of `deligneTorusRep z` on `hs.piece p`. -/
theorem deligneTorusRep_apply_of_mem (hs : HodgeStructureOn W ω n) (z : ℂˣ) {p : ℤ} {x : W}
    (hx : x ∈ hs.piece p) :
    hs.deligneTorusRep z x = ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) • x := by
  rw [hs.deligneTorusRep_apply, hs.deligneTorusEnd_apply_of_mem z hx]

@[simp] theorem conj_deligneTorusEnd (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    ω.toEquiv (hs.deligneTorusEnd z x) = hs.deligneTorusEnd z (ω.toEquiv x) := by
  refine hs.piece_induction_on
    (motive := fun y ↦ ω.toEquiv (hs.deligneTorusEnd z y) = hs.deligneTorusEnd z (ω.toEquiv y)) x
    (fun p y hy ↦ ?_) fun y₁ y₂ hy₁ hy₂ ↦ by simp [map_add, hy₁, hy₂]
  rw [hs.deligneTorusEnd_apply_of_mem z hy, map_smulₛₗ,
    hs.deligneTorusEnd_apply_of_mem z (hs.conj_mem_piece hy)]
  congr 1; rw [map_mul, map_zpow₀, map_zpow₀, Complex.conj_conj, sub_sub_cancel, mul_comm]

/-- **Conjugation equivariance (reality)** of `deligneTorusRep`. -/
theorem conj_deligneTorusRep (hs : HodgeStructureOn W ω n) (z : ℂˣ) (x : W) :
    ω.toEquiv (hs.deligneTorusRep z x) = hs.deligneTorusRep z (ω.toEquiv x) := by simp

private noncomputable def realDeligneTorusEnd (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    realPoints ω.toEquiv.toLinearMap →ₗ[ℝ] realPoints ω.toEquiv.toLinearMap :=
  ((hs.deligneTorusEnd z).restrictScalars ℝ).restrict fun x hx ↦ by
    rw [mem_realPoints] at hx ⊢
    exact (hs.conj_deligneTorusEnd z x).trans (congrArg (hs.deligneTorusEnd z) hx)

/-- **Descent of Deligne's torus representation to the real form**
$\mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{R}}(W^{\omega = 1})$. -/
noncomputable def realDeligneTorusRep (hs : HodgeStructureOn W ω n) :
    ℂˣ →* (realPoints ω.toEquiv.toLinearMap ≃ₗ[ℝ] realPoints ω.toEquiv.toLinearMap) where
  toFun z := LinearEquiv.ofLinearMap (hs.realDeligneTorusEnd z) (hs.realDeligneTorusEnd z⁻¹)
    (by
      ext x; have h := LinearMap.congr_fun (hs.deligneTorusEnd_comp_inv z) (x : W)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, realDeligneTorusEnd,
        LinearMap.restrict_apply, LinearMap.restrictScalars_apply] using h)
    (by
      ext x; have h := LinearMap.congr_fun (hs.deligneTorusEnd_inv_comp z) (x : W)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, realDeligneTorusEnd,
        LinearMap.restrict_apply, LinearMap.restrictScalars_apply] using h)
  map_one' := by ext x; simp [LinearEquiv.ofLinearMap, realDeligneTorusEnd]
  map_mul' z w := by
    ext x
    simp [LinearEquiv.ofLinearMap, realDeligneTorusEnd, hs.deligneTorusEnd_mul, mul_apply_eq_comp]

@[simp, grind =] theorem coe_realDeligneTorusRep_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ)
    (x : realPoints ω.toEquiv.toLinearMap) :
    (hs.realDeligneTorusRep z x : W) = hs.deligneTorusEnd z x := by
  simp [realDeligneTorusRep, realDeligneTorusEnd]

@[simp, grind =] theorem coe_realDeligneTorusRep_symm_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ)
    (x : realPoints ω.toEquiv.toLinearMap) :
    ((hs.realDeligneTorusRep z).symm x : W) = hs.deligneTorusEnd z⁻¹ x := by
  simp [realDeligneTorusRep, realDeligneTorusEnd]

/-- **Complexifying `realDeligneTorusRep` recovers `deligneTorusEnd`** under
`realPointsEquiv ω.involutive`. -/
@[simp]
theorem realPointsEquiv_baseChange_realDeligneTorusRep_apply (hs : HodgeStructureOn W ω n) (z : ℂˣ)
    (u : ℂ ⊗[ℝ] realPoints ω.toEquiv.toLinearMap) :
    realPointsEquiv ω.involutive
        (LinearMap.baseChange ℂ (hs.realDeligneTorusRep z).toLinearMap u) =
      hs.deligneTorusEnd z (realPointsEquiv ω.involutive u) := by
  induction u with
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, realPointsEquiv_tmul, realPointsEquiv_tmul,
      LinearEquiv.coe_toLinearMap, coe_realDeligneTorusRep_apply, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Bundled equivalence form of scalar-extension recovery: conjugating
`LinearEquiv.baseChange ℝ ℂ _ _ (hs.realDeligneTorusRep z)` by `realPointsEquiv ω.involutive`
recovers `hs.deligneTorusRep z`. -/
theorem realPointsEquiv_baseChange_realDeligneTorusRep (hs : HodgeStructureOn W ω n) (z : ℂˣ) :
    (realPointsEquiv ω.involutive).symm.trans
        ((LinearEquiv.baseChange ℝ ℂ _ _ (hs.realDeligneTorusRep z)).trans
          (realPointsEquiv ω.involutive)) =
      hs.deligneTorusRep z := by
  ext x
  change realPointsEquiv ω.involutive
      (LinearMap.baseChange ℂ (hs.realDeligneTorusRep z).toLinearMap
        ((realPointsEquiv ω.involutive).symm x)) = hs.deligneTorusRep z x
  rw [hs.realPointsEquiv_baseChange_realDeligneTorusRep_apply,
    LinearEquiv.apply_symm_apply, hs.deligneTorusRep_apply]

end TorusAction
end HodgeStructureOn

/-! ### 2. Weight cocharacter, Weil operator specialization, and functoriality -/

/-- The imaginary unit $i \in \mathbb{C}^\times$ bundled as an element of Deligne's torus. -/
def deligneUnitI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩

/-- Explicit unit components of `deligneUnitI`. -/
theorem deligneUnitI_def : deligneUnitI = ⟨Complex.I, -Complex.I, by simp, by simp⟩ := by
  ext; rw [deligneUnitI]

@[simp, grind =] theorem coe_deligneUnitI : (deligneUnitI : ℂ) = Complex.I := by rw [deligneUnitI]

/-- The inverse of `deligneUnitI` coerces to `-Complex.I`. -/
theorem coe_deligneUnitI_inv : ((deligneUnitI⁻¹ : ℂˣ) : ℂ) = -Complex.I := by simp

namespace HodgeStructureOn
section CocharAndWeil

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n : ℤ}

@[simp] theorem deligneTorusEnd_unitsMap_ofReal (hs : HodgeStructureOn W ω n) (r : ℝˣ) :
    hs.deligneTorusEnd (Units.map (Complex.ofRealHom : ℝ →* ℂ) r) =
      (((r : ℝ) : ℂ) ^ n) • LinearMap.id :=
  hs.addHom_ext_of_piece fun p x hx ↦ by
    rw [hs.deligneTorusEnd_apply_of_mem _ hx, LinearMap.smul_apply, LinearMap.id_apply]; congr 1
    change ((r : ℝ) : ℂ) ^ p * (starRingEnd ℂ ((r : ℝ) : ℂ)) ^ (n - p) = ((r : ℝ) : ℂ) ^ n
    rw [Complex.conj_ofReal, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr r.ne_zero),
      show p + (n - p) = n by omega]

/-- **The weight-$n$ cocharacter**: on real units $r \in \mathbb{R}^\times$ embedded via
`Units.map Complex.ofRealHom.toMonoidHom`, `hs.deligneTorusRep` acts globally by $r^n$. -/
theorem deligneTorusRep_ofReal_apply (hs : HodgeStructureOn W ω n) (r : ℝˣ) (x : W) :
    hs.deligneTorusRep (Units.map Complex.ofRealHom.toMonoidHom r) x =
      (((r : ℝ) : ℂ) ^ n) • x := by simp

/-- **Weil operator specialization**: evaluating `deligneTorusEnd` at `deligneUnitI` recovers
`hs.weilOperator`. -/
@[simp] theorem deligneTorusEnd_deligneUnitI (hs : HodgeStructureOn W ω n) :
    hs.deligneTorusEnd deligneUnitI = hs.weilOperator := by
  refine hs.weilOperator_unique _ fun p x hx ↦ ?_
  rw [hs.deligneTorusEnd_apply_of_mem deligneUnitI hx, coe_deligneUnitI]; congr 1
  rw [show starRingEnd ℂ Complex.I = Complex.I⁻¹ by rw [Complex.conj_I, Complex.inv_I], inv_zpow,
    ← zpow_neg, ← zpow_add₀ Complex.I_ne_zero, show p + -(n - p) = 2 * p - n by ring]

/-- Evaluating `hs.deligneTorusRep` at `deligneUnitI` yields `hs.weilOperatorEquiv`. -/
@[simp] theorem deligneTorusRep_deligneUnitI (hs : HodgeStructureOn W ω n) :
    hs.deligneTorusRep deligneUnitI = hs.weilOperatorEquiv := by ext x; simp

/-- Transporting a pure Hodge structure along `comap` conjugates `deligneTorusEnd`. -/
@[simp]
theorem deligneTorusEnd_comap {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {ω' : Conjugation W'}
    (e : W ≃ₗ[ℂ] W') (he : ∀ x, e (ω.toEquiv x) = ω'.toEquiv (e x))
    (hs : HodgeStructureOn W' ω' n) (z : ℂˣ) :
    (hs.comap e he).deligneTorusEnd z =
      e.symm.toLinearMap ∘ₗ hs.deligneTorusEnd z ∘ₗ e.toLinearMap := by
  symm
  refine (hs.comap e he).deligneTorusEnd_unique z _ fun p x hx ↦ ?_
  simp only [comap_piece, Submodule.mem_comap, LinearEquiv.coe_coe] at hx
  simpa using congrArg e.symm (hs.deligneTorusEnd_apply_of_mem z hx)

@[simp] theorem tateTwist_deligneTorusEnd (hs : HodgeStructureOn W ω n) (m : ℤ) (z : ℂˣ) :
    (hs.tateTwist m).deligneTorusEnd z =
      (((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ (-m)) • hs.deligneTorusEnd z := by
  symm
  refine (hs.tateTwist m).deligneTorusEnd_unique z _ fun p x hx ↦ ?_
  have hx' : x ∈ hs.piece (p + m) := by simpa using hx
  rw [LinearMap.smul_apply, hs.deligneTorusEnd_apply_of_mem z hx', smul_smul]; congr 1
  have hcz : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero
  calc
    ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ (-m) *
        ((z : ℂ) ^ (p + m) * (starRingEnd ℂ (z : ℂ)) ^ (n - (p + m)))
      = ((z : ℂ) ^ (-m) * (z : ℂ) ^ (p + m)) *
          ((starRingEnd ℂ (z : ℂ)) ^ (-m) * (starRingEnd ℂ (z : ℂ)) ^ (n - (p + m))) := by
        rw [mul_zpow]; ring
    _ = (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - 2 * m - p) := by
        rw [← zpow_add₀ z.ne_zero, ← zpow_add₀ hcz, show -m + (p + m) = p by omega,
          show -m + (n - (p + m)) = n - 2 * m - p by omega]

/-- Under an $m$-th Tate twist `hs.tateTwist m`, `deligneTorusRep z` scales by
$(z \bar{z})^{-m}$. -/
theorem tateTwist_deligneTorusRep_apply (hs : HodgeStructureOn W ω n) (m : ℤ) (z : ℂˣ) (x : W) :
    (hs.tateTwist m).deligneTorusRep z x =
      (((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ (-m)) • hs.deligneTorusRep z x := by simp

end CocharAndWeil

section MorphismFunctoriality

variable {W₁ : Type v₁} {W₂ : Type v₂} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
  [Module ℂ W₂] {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n : ℤ}
  {hs₁ : HodgeStructureOn W₁ ω₁ n} {hs₂ : HodgeStructureOn W₂ ω₂ n}

/-- Any unbundled morphism `IsMorphism hs₁ hs₂ g` intertwines `deligneTorusEnd`. -/
theorem IsMorphism.commutes_deligneTorusEnd {g : W₁ →ₗ[ℂ] W₂} (hg : IsMorphism hs₁ hs₂ g)
    (z : ℂˣ) (x : W₁) :
    g (hs₁.deligneTorusEnd z x) = hs₂.deligneTorusEnd z (g x) := by
  refine hs₁.piece_induction_on
    (motive := fun w ↦ g (hs₁.deligneTorusEnd z w) = hs₂.deligneTorusEnd z (g w)) x
    (fun p y hy ↦ ?_) fun y₁ y₂ hy₁ hy₂ ↦ by simp [map_add, hy₁, hy₂]
  rw [hs₁.deligneTorusEnd_apply_of_mem z hy, map_smul,
    hs₂.deligneTorusEnd_apply_of_mem z (hg.map_piece_le p ⟨y, hy, rfl⟩)]

/-- Any unbundled morphism `IsMorphism hs₁ hs₂ g` intertwines `deligneTorusRep`. -/
theorem IsMorphism.commutes_deligneTorusRep {g : W₁ →ₗ[ℂ] W₂} (hg : IsMorphism hs₁ hs₂ g)
    (z : ℂˣ) (x : W₁) :
    g (hs₁.deligneTorusRep z x) = hs₂.deligneTorusRep z (g x) := by
  simpa using hg.commutes_deligneTorusEnd z x

end MorphismFunctoriality
end HodgeStructureOn

namespace HodgeStructure.Hom
section IntegralMorphism

variable {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type v₁} {W₂ : Type v₂}
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
  [Module ℂ W₂] {ι₁ : V₁ →ₗ[ℤ] W₁} {ι₂ : V₂ →ₗ[ℤ] W₂} {h₁ : IsBaseChange ℂ ι₁}
  {h₂ : IsBaseChange ℂ ι₂} {n : ℤ} {source : HodgeStructure h₁ n} {target : HodgeStructure h₂ n}

@[simp] theorem commutes_deligneTorusEnd (f : Hom source target) (z : ℂˣ) (x : W₁) :
    f (source.deligneTorusEnd z x) = target.deligneTorusEnd z (f x) :=
  f.isMorphism.commutes_deligneTorusEnd z x

/-- Every morphism of integral pure Hodge structures commutes with `deligneTorusRep`. -/
theorem commutes_deligneTorusRep (f : Hom source target) (z : ℂˣ) (x : W₁) :
    f (source.deligneTorusRep z x) = target.deligneTorusRep z (f x) := by simp

end IntegralMorphism
end HodgeStructure.Hom

@[simp] theorem tate_deligneTorusEnd (m : ℤ) (z : ℂˣ) :
    (tate m).deligneTorusEnd z = (((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ (-m)) • LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ (tate m).piece (-m) := by rw [tate_piece]; simp
  rw [(tate m).deligneTorusEnd_apply_of_mem z hx, show -2 * m - -m = -m by ring, ← mul_zpow,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- On `tate m` ($\mathbb{Z}(m)$), `deligneTorusRep z` acts by $((z \bar{z})^{-m}) \cdot x$. -/
theorem tate_deligneTorusRep_apply (m : ℤ) (z : ℂˣ) (x : ℂ) :
    (tate m).deligneTorusRep z x = (((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ (-m)) • x := by simp

/-! ### 3. Polarization similitude and unit-circle unitarity -/

section PolarizingSimilitude

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}

namespace IsPolarization

variable {Q : LinearMap.BilinForm ℤ V}

/-- **Polarization similitude under Deligne's torus**: for any polarizing form `Q` of weight $n$,
`hs.deligneTorusEnd z` multiplies `bilinForm hℂ Q` by $(\mathrm{normSq}\,z)^n = |z|^{2n}$. -/
theorem bilinForm_deligneTorusEnd (hQ : IsPolarization hℂ hs Q) (z : ℂˣ) (x y : Vℂ) :
    bilinForm hℂ Q (hs.deligneTorusEnd z x) (hs.deligneTorusEnd z y) =
      (Complex.normSq (z : ℂ) : ℂ) ^ n * bilinForm hℂ Q x y := by
  have key : ((bilinForm hℂ Q) ∘ₗ hs.deligneTorusEnd z).compl₂ (hs.deligneTorusEnd z) =
      ((Complex.normSq (z : ℂ) : ℂ) ^ n) • bilinForm hℂ Q := by
    refine hs.addHom_ext_of_piece fun p u hu ↦ hs.addHom_ext_of_piece fun p' v hv ↦ ?_
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hpp : p + p' = n
    · rw [hs.deligneTorusEnd_apply_of_mem z hu, hs.deligneTorusEnd_apply_of_mem z hv]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hscalar : ((z : ℂ) ^ p' * (starRingEnd ℂ (z : ℂ)) ^ (n - p')) *
          ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) =
          (Complex.normSq (z : ℂ) : ℂ) ^ n := by
        calc
          ((z : ℂ) ^ p' * (starRingEnd ℂ (z : ℂ)) ^ (n - p')) *
              ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p))
            = ((z : ℂ) ^ p' * (z : ℂ) ^ p) *
                ((starRingEnd ℂ (z : ℂ)) ^ (n - p') * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) := by ring
          _ = (z : ℂ) ^ n * (starRingEnd ℂ (z : ℂ)) ^ n := by
              rw [← zpow_add₀ z.ne_zero, ← zpow_add₀ ((map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero),
                show p' + p = n by omega, show n - p' + (n - p) = n by omega]
          _ = ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ n := (mul_zpow _ _ n).symm
          _ = (Complex.normSq (z : ℂ) : ℂ) ^ n := by rw [Complex.mul_conj]
      rw [← mul_assoc, hscalar]
    · rw [hQ.orthogonal_piece hpp (hs.deligneTorusEnd_mem_piece z hu)
        (hs.deligneTorusEnd_mem_piece z hv), hQ.orthogonal_piece hpp hu hv, mul_zero]
  simpa using DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- Similitude identity for `bilinForm hℂ Q` stated in terms of `hs.deligneTorusRep z`. -/
theorem bilinForm_deligneTorusRep (hQ : IsPolarization hℂ hs Q) (z : ℂˣ) (x y : Vℂ) :
    bilinForm hℂ Q (hs.deligneTorusRep z x) (hs.deligneTorusRep z y) =
      (Complex.normSq (z : ℂ) : ℂ) ^ n * bilinForm hℂ Q x y := by
  simpa using hQ.bilinForm_deligneTorusEnd z x y

/-- Every $z \in \mathbb{C}^\times$ with $\mathrm{normSq}\,z = 1$ acts orthogonally on
`bilinForm hℂ Q`. -/
theorem isOrthogonal_deligneTorusRep_of_normSq_eq_one (hQ : IsPolarization hℂ hs Q) {z : ℂˣ}
    (hz : Complex.normSq (z : ℂ) = 1) :
    (bilinForm hℂ Q).IsOrthogonal (hs.deligneTorusRep z) := fun x y ↦ by
  rw [hQ.bilinForm_deligneTorusRep z x y, hz, Complex.ofReal_one, one_zpow, one_mul]

end IsPolarization

namespace Polarization

@[simp] theorem Q_deligneTorusEnd (P : Polarization hℂ hs) (z : ℂˣ) (x y : Vℂ) :
    P.Q (hs.deligneTorusEnd z x) (hs.deligneTorusEnd z y) =
      (Complex.normSq (z : ℂ) : ℂ) ^ n * P.Q x y := by
  rw [P.Q_def]; exact P.isPolarization.bilinForm_deligneTorusEnd z x y

/-- **Similitude of `P.Q` under Deligne's torus representation**. -/
theorem Q_deligneTorusRep (P : Polarization hℂ hs) (z : ℂˣ) (x y : Vℂ) :
    P.Q (hs.deligneTorusRep z x) (hs.deligneTorusRep z y) =
      (Complex.normSq (z : ℂ) : ℂ) ^ n * P.Q x y := by simp

@[simp] theorem hodgeForm_deligneTorusEnd (P : Polarization hℂ hs) (z : ℂˣ) (x y : Vℂ) :
    P.hodgeForm (hs.deligneTorusEnd z x) (hs.deligneTorusEnd z y) =
      (Complex.normSq (z : ℂ) : ℂ) ^ n * P.hodgeForm x y := by
  have hconj : latticeConj hℂ (hs.deligneTorusEnd z x) =
      hs.deligneTorusEnd z (latticeConj hℂ x) := by
    simpa only [latticeConjugation_toEquiv_apply] using hs.conj_deligneTorusEnd z x
  have hcomm : hs.weilOperator (hs.deligneTorusEnd z (latticeConj hℂ x)) =
      hs.deligneTorusEnd z (hs.weilOperator (latticeConj hℂ x)) := by
    rw [← hs.deligneTorusEnd_deligneUnitI, ← LinearMap.comp_apply, ← hs.deligneTorusEnd_mul,
      mul_comm, hs.deligneTorusEnd_mul, LinearMap.comp_apply]
  rw [P.hodgeForm_apply, P.hodgeForm_apply, hconj, hcomm, P.Q_deligneTorusEnd]

/-- **Similitude of `P.hodgeForm` under Deligne's torus representation**. -/
theorem hodgeForm_deligneTorusRep (P : Polarization hℂ hs) (z : ℂˣ) (x y : Vℂ) :
    P.hodgeForm (hs.deligneTorusRep z x) (hs.deligneTorusRep z y) =
      (Complex.normSq (z : ℂ) : ℂ) ^ n * P.hodgeForm x y := by simp

/-- **Unit-circle orthogonality**: when $\mathrm{normSq}\,z = 1$, `hs.deligneTorusRep z` is an
orthogonal automorphism of `P.Q`. -/
theorem isOrthogonal_deligneTorusRep_of_normSq_eq_one (P : Polarization hℂ hs) {z : ℂˣ}
    (hz : Complex.normSq (z : ℂ) = 1) :
    P.Q.IsOrthogonal (hs.deligneTorusRep z) := by
  rw [P.Q_def]; exact P.isPolarization.isOrthogonal_deligneTorusRep_of_normSq_eq_one hz

/-- **Unit-circle orthogonality under `‖z‖ = 1`**. -/
theorem isOrthogonal_deligneTorusRep_of_norm_eq_one (P : Polarization hℂ hs) {z : ℂˣ}
    (hz : ‖(z : ℂ)‖ = 1) :
    P.Q.IsOrthogonal (hs.deligneTorusRep z) :=
  P.isOrthogonal_deligneTorusRep_of_normSq_eq_one (by rw [Complex.normSq_eq_norm_sq, hz, one_pow])

/-- **Unit-circle unitarity**: when $\mathrm{normSq}\,z = 1$, `hs.deligneTorusRep z` preserves
`P.hodgeForm`. -/
theorem hodgeForm_deligneTorusRep_of_normSq_eq_one (P : Polarization hℂ hs) {z : ℂˣ}
    (hz : Complex.normSq (z : ℂ) = 1) (x y : Vℂ) :
    P.hodgeForm (hs.deligneTorusRep z x) (hs.deligneTorusRep z y) = P.hodgeForm x y := by
  rw [P.hodgeForm_deligneTorusRep z x y, hz, Complex.ofReal_one, one_zpow, one_mul]

/-- **Unit-circle unitarity under `‖z‖ = 1`**. -/
theorem hodgeForm_deligneTorusRep_of_norm_eq_one (P : Polarization hℂ hs) {z : ℂˣ}
    (hz : ‖(z : ℂ)‖ = 1) (x y : Vℂ) :
    P.hodgeForm (hs.deligneTorusRep z x) (hs.deligneTorusRep z y) = P.hodgeForm x y :=
  P.hodgeForm_deligneTorusRep_of_normSq_eq_one
    (by rw [Complex.normSq_eq_norm_sq, hz, one_pow]) x y

end Polarization
end PolarizingSimilitude

/-! ### 4. Deligne weight subspaces and Deligne's Torus Equivalence -/

section WeightSpaces

variable {W : Type u} [AddCommGroup W] [Module ℂ W]

/-- For any group representation $\rho : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$ on a
complex vector space $W$ (without finite-dimensionality assumptions), the **Deligne weight
subspace** of bidegree $(p, q)$ consists of $x \in W$ on which every $z \in \mathbb{C}^\times$ acts
by $z^p \bar{z}^q$. -/
def deligneWeightSpace (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p q : ℤ) : Submodule ℂ W where
  carrier := {x : W | ∀ z : ℂˣ, ρ z x = ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q) • x}
  add_mem' {x y} hx hy z := by rw [map_add, hx z, hy z, smul_add]
  zero_mem' _ := by simp
  smul_mem' c x hx z := by rw [map_smul, hx z, smul_comm]

/-- Explicit carrier set of `deligneWeightSpace`. -/
theorem deligneWeightSpace_def (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p q : ℤ) :
    (deligneWeightSpace ρ p q : Set W) =
      {x : W | ∀ z : ℂˣ, ρ z x = ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q) • x} := by
  rw [deligneWeightSpace]; rfl

@[simp, grind =] theorem mem_deligneWeightSpace_iff (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) (p q : ℤ) (x : W) :
    x ∈ deligneWeightSpace ρ p q ↔
      ∀ z : ℂˣ, ρ z x = ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q) • x := by
  rw [← SetLike.mem_coe, deligneWeightSpace_def]; rfl

private noncomputable def realTwoUnit : ℂˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩

private noncomputable def pythagUnit : ℂˣ :=
  ⟨(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5,
    by linear_combination (-16 / 25) * Complex.I_sq,
    by linear_combination (-16 / 25) * Complex.I_sq⟩

private theorem conj_pythagUnit :
    starRingEnd ℂ (pythagUnit : ℂ) = ((pythagUnit⁻¹ : ℂˣ) : ℂ) := by
  change starRingEnd ℂ ((3 + 4 * Complex.I) / 5) = (3 - 4 * Complex.I) / 5
  simp only [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]; ring

private theorem zpow_injective_of_pow_ne_one {u : ℂ} (hu0 : u ≠ 0)
    (hne_one : ∀ k : ℕ, 1 ≤ k → u ^ k ≠ 1) :
    Function.Injective fun m : ℤ ↦ u ^ m := by
  intro m₁ m₂ (h : u ^ m₁ = u ^ m₂); by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hdiff : u ^ (m₂ - m₁) = 1 := by rw [zpow_sub₀ hu0, h, div_self (zpow_ne_zero m₂ hu0)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m₂ - m₁)
  rw [hk, zpow_natCast] at hdiff; exact hne_one k (by omega) hdiff

private theorem realTwoUnit_zpow_injective :
    Function.Injective fun m : ℤ ↦ (realTwoUnit : ℂ) ^ m := by
  refine zpow_injective_of_pow_ne_one realTwoUnit.ne_zero fun k hk hpow ↦ ?_
  change (2 : ℂ) ^ k = 1 at hpow
  have hnat : 2 ^ k = 1 := Nat.cast_injective (R := ℂ) (by push_cast; exact hpow)
  have hgt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  omega

private theorem pythag_pow_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℤ, (3 + 4 * Complex.I) ^ k = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 5 = 3 ∧ b % 5 = 4 := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨3, 4, by norm_num, by decide, by decide⟩
  | succ m _ ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := ih
    refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
    rw [pow_succ, hab]; push_cast; linear_combination 4 * (b : ℂ) * Complex.I_sq

private theorem pythagUnit_zpow_injective :
    Function.Injective fun m : ℤ ↦ (pythagUnit : ℂ) ^ m := by
  refine zpow_injective_of_pow_ne_one pythagUnit.ne_zero fun k hk hpow ↦ ?_
  obtain ⟨a, b, hab, _, hb⟩ := pythag_pow_exists k hk
  have hval : (pythagUnit : ℂ) ^ k = ((3 + 4 * Complex.I) ^ k) / (5 : ℂ) ^ k := by
    change ((3 + 4 * Complex.I) / 5) ^ k = _; rw [div_pow]
  rw [hval, hab, div_eq_one_iff_eq (pow_ne_zero k (by norm_num))] at hpow
  have him := congrArg Complex.im hpow
  have hpow5_im : ((5 : ℂ) ^ k).im = 0 := by
    rw [show (5 : ℂ) ^ k = ((5 ^ k : ℕ) : ℂ) by push_cast; rfl, Complex.natCast_im]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, hpow5_im] at him
  have hb0 : b = 0 := Int.cast_eq_zero.mp him; omega

/-- Characters $z \mapsto z^p \bar{z}^q$ on $\mathbb{C}^\times$ separate integer bidegrees. -/
theorem deligneCharacter_injective {p q p' q' : ℤ}
    (h : ∀ z : ℂˣ, (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q =
      (z : ℂ) ^ p' * (starRingEnd ℂ (z : ℂ)) ^ q') :
    p = p' ∧ q = q' := by
  have hconj : starRingEnd ℂ (realTwoUnit : ℂ) = (realTwoUnit : ℂ) := map_ofNat (starRingEnd ℂ) 2
  have hsum : p + q = p' + q' := realTwoUnit_zpow_injective <| by
    calc
      (realTwoUnit : ℂ) ^ (p + q)
        = (realTwoUnit : ℂ) ^ p * (starRingEnd ℂ (realTwoUnit : ℂ)) ^ q := by
          rw [hconj, ← zpow_add₀ realTwoUnit.ne_zero]
      _ = (realTwoUnit : ℂ) ^ p' * (starRingEnd ℂ (realTwoUnit : ℂ)) ^ q' := h realTwoUnit
      _ = (realTwoUnit : ℂ) ^ (p' + q') := by rw [hconj, ← zpow_add₀ realTwoUnit.ne_zero]
  have hdiff : p - q = p' - q' := pythagUnit_zpow_injective <| by
    change (pythagUnit : ℂ) ^ (p - q) = (pythagUnit : ℂ) ^ (p' - q')
    have key : ∀ a b : ℤ, (pythagUnit : ℂ) ^ (a - b) =
        (pythagUnit : ℂ) ^ a * (starRingEnd ℂ (pythagUnit : ℂ)) ^ b := fun a b ↦ by
      rw [conj_pythagUnit, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg,
        ← zpow_add₀ pythagUnit.ne_zero, sub_eq_add_neg]
    rw [key p q, h pythagUnit, ← key p' q']
  omega

/-- **Unconditional linear independence of Deligne weight subspaces** over $\mathbb{Z} \times
\mathbb{Z}$ for any $\rho : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$. -/
theorem iSupIndep_deligneWeightSpace (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) :
    iSupIndep (fun pq : ℤ × ℤ ↦ deligneWeightSpace ρ pq.1 pq.2) := by
  let f₂ : Module.End ℂ W := (ρ realTwoUnit).toLinearMap
  let f₀ : Module.End ℂ W := (ρ pythagUnit).toLinearMap
  have hle₂ : ∀ p q : ℤ,
      deligneWeightSpace ρ p q ≤ f₂.eigenspace ((realTwoUnit : ℂ) ^ (p + q)) := fun p q x hx ↦ by
    rw [Module.End.mem_eigenspace_iff, mem_deligneWeightSpace_iff] at *
    change ρ realTwoUnit x = _; rw [hx realTwoUnit]; congr 1
    rw [show starRingEnd ℂ (realTwoUnit : ℂ) = (realTwoUnit : ℂ) from map_ofNat (starRingEnd ℂ) 2,
      ← zpow_add₀ realTwoUnit.ne_zero]
  have hle₀ : ∀ p q : ℤ,
      deligneWeightSpace ρ p q ≤ f₀.eigenspace ((pythagUnit : ℂ) ^ (p - q)) := fun p q x hx ↦ by
    rw [Module.End.mem_eigenspace_iff, mem_deligneWeightSpace_iff] at *
    change ρ pythagUnit x = _; rw [hx pythagUnit]; congr 1
    rw [conj_pythagUnit, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg,
      ← zpow_add₀ pythagUnit.ne_zero, sub_eq_add_neg]
  have hind₂ : iSupIndep (fun m : ℤ ↦ f₂.eigenspace ((realTwoUnit : ℂ) ^ m)) :=
    f₂.eigenspaces_iSupIndep.comp realTwoUnit_zpow_injective
  have hind₀ : iSupIndep (fun d : ℤ ↦ f₀.eigenspace ((pythagUnit : ℂ) ^ d)) :=
    f₀.eigenspaces_iSupIndep.comp pythagUnit_zpow_injective
  intro ⟨p₀, q₀⟩; rw [disjoint_iff]
  refine le_antisymm (fun x ⟨hx₀, hx_rest⟩ ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  let S : Submodule ℂ W :=
    ⨆ (pq : ℤ × ℤ) (_ : pq ≠ (p₀, q₀) ∧ pq.1 + pq.2 = p₀ + q₀), deligneWeightSpace ρ pq.1 pq.2
  have hrest_le : (⨆ (pq : ℤ × ℤ) (_ : pq ≠ (p₀, q₀)), deligneWeightSpace ρ pq.1 pq.2) ≤
      S ⊔ (⨆ (m : ℤ) (_ : m ≠ p₀ + q₀), f₂.eigenspace ((realTwoUnit : ℂ) ^ m)) := by
    refine iSup₂_le fun pq hpq ↦ ?_
    by_cases hsum : pq.1 + pq.2 = p₀ + q₀
    · exact le_sup_of_le_left (le_iSup₂_of_le pq ⟨hpq, hsum⟩ le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le (pq.1 + pq.2) hsum (hle₂ pq.1 pq.2))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hrest_le hx_rest)
  have hS_eig₂ : S ≤ f₂.eigenspace ((realTwoUnit : ℂ) ^ (p₀ + q₀)) :=
    iSup₂_le fun pq hpq ↦ hpq.2 ▸ hle₂ pq.1 pq.2
  have hz_zero : z = 0 := Disjoint.le_bot (hind₂ (p₀ + q₀))
    ⟨by simpa using Submodule.sub_mem _ (hle₂ p₀ q₀ hx₀) (hS_eig₂ hy), hz⟩
  subst hz_zero; rw [add_zero] at hx₀ ⊢
  have hS_rest₀ : S ≤ ⨆ (d : ℤ) (_ : d ≠ p₀ - q₀), f₀.eigenspace ((pythagUnit : ℂ) ^ d) :=
    iSup₂_le fun pq hpq ↦ le_iSup₂_of_le (pq.1 - pq.2)
      (fun hd ↦ hpq.1 (by ext <;> omega)) (hle₀ pq.1 pq.2)
  exact Disjoint.le_bot (hind₀ (p₀ - q₀)) ⟨hle₀ p₀ q₀ hx₀, hS_rest₀ hy⟩

/-- Along any fixed weight $n$, the subspaces
$p \mapsto \mathrm{deligneWeightSpace}\,\rho\,p\,(n-p)$ are unconditionally independent. -/
theorem iSupIndep_deligneWeightSpace_weight (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) (n : ℤ) :
    iSupIndep (fun p : ℤ ↦ deligneWeightSpace ρ p (n - p)) :=
  (iSupIndep_deligneWeightSpace ρ).comp (f := fun p : ℤ ↦ (p, n - p)) fun _ _ h ↦
    congrArg Prod.fst h

/-- For any conjugation-equivariant $\mathbb{C}^\times$-representation $\rho$, $\omega$ swaps the
$(p, q)$ and $(q, p)$ Deligne weight spaces. -/
theorem map_conj_deligneWeightSpace (ω : Conjugation W) {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)}
    (hconj : ∀ (z : ℂˣ) (x : W), ω.toEquiv (ρ z x) = ρ z (ω.toEquiv x)) (p q : ℤ) :
    (deligneWeightSpace ρ p q).map ω.toEquiv.toLinearMap = deligneWeightSpace ρ q p := by
  have hle : ∀ a b : ℤ,
      (deligneWeightSpace ρ a b).map ω.toEquiv.toLinearMap ≤ deligneWeightSpace ρ b a := by
    intro a b w hw; rcases Submodule.mem_map.mp hw with ⟨x, hx, rfl⟩
    rw [mem_deligneWeightSpace_iff] at hx ⊢; intro z
    rw [LinearEquiv.coe_toLinearMap, ← hconj z x, hx z, map_smulₛₗ]; congr 1
    rw [map_mul, map_zpow₀, map_zpow₀, Complex.conj_conj, mul_comm]
  exact le_antisymm (hle p q) fun y hy ↦
    ⟨ω.toEquiv y, hle q p (Submodule.mem_map_of_mem hy), ω.apply_apply y⟩

/-- Predicate asserting that $\rho : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$ defines a
pure Hodge structure of weight $n$ relative to $\omega$: conjugation equivariance, boundedness
below of the weight-$n$ subspaces, and spanning of $W$ by the weight-$n$ subspaces. -/
class IsDeligneTorusHodgeRep (ω : Conjugation W) (n : ℤ) (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) : Prop where
  /-- Conjugation equivariance (reality) of the $\mathbb{C}^\times$-action. -/
  conj_equivariant : ∀ (z : ℂˣ) (x : W), ω.toEquiv (ρ z x) = ρ z (ω.toEquiv x)
  /-- Boundedness below of the weight-$n$ Deligne weight spaces. -/
  exists_forall_lt_eq_bot : ∃ a : ℤ, ∀ p < a, deligneWeightSpace ρ p (n - p) = ⊥
  /-- Spanning of $W$ by the weight-$n$ Deligne weight spaces. -/
  iSup_eq_top : (⨆ p : ℤ, deligneWeightSpace ρ p (n - p)) = ⊤

@[simp, grind =]
theorem isDeligneTorusHodgeRep_iff (ω : Conjugation W) (n : ℤ) (ρ : ℂˣ →* (W ≃ₗ[ℂ] W)) :
    IsDeligneTorusHodgeRep ω n ρ ↔
      (∀ (z : ℂˣ) (x : W), ω.toEquiv (ρ z x) = ρ z (ω.toEquiv x)) ∧
        (∃ a : ℤ, ∀ p < a, deligneWeightSpace ρ p (n - p) = ⊥) ∧
        (⨆ p : ℤ, deligneWeightSpace ρ p (n - p)) = ⊤ :=
  ⟨fun h ↦ ⟨h.conj_equivariant, h.exists_forall_lt_eq_bot, h.iSup_eq_top⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsDeligneTorusHodgeRep

variable {ω : Conjugation W} {n : ℤ} {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)}

/-- Under `IsDeligneTorusHodgeRep ω n ρ`, $\omega$ maps $W^{p, q}(\rho)$ onto $W^{q, p}(\rho)$. -/
theorem map_conj_deligneWeightSpace (hρ : IsDeligneTorusHodgeRep ω n ρ) (p q : ℤ) :
    (deligneWeightSpace ρ p q).map ω.toEquiv.toLinearMap = deligneWeightSpace ρ q p :=
  TauCeti.Hodge.map_conj_deligneWeightSpace ω hρ.conj_equivariant p q

/-- Every `IsDeligneTorusHodgeRep ω n ρ` induces an `IsHodgeDecomposition` on $W$. -/
theorem isHodgeDecomposition (hρ : IsDeligneTorusHodgeRep ω n ρ) :
    IsHodgeDecomposition ω n (fun p ↦ deligneWeightSpace ρ p (n - p)) where
  isInternal := by
    classical
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_deligneWeightSpace_weight ρ n) hρ.iSup_eq_top
  map_conj p := by
    rw [hρ.map_conj_deligneWeightSpace p (n - p), sub_sub_cancel]
  exists_forall_lt_eq_bot := hρ.exists_forall_lt_eq_bot

/-- Under `IsDeligneTorusHodgeRep ω n ρ`, every Deligne weight space with $p + q \ne n$ vanishes. -/
theorem deligneWeightSpace_eq_bot_of_ne (hρ : IsDeligneTorusHodgeRep ω n ρ) {p q : ℤ}
    (hpq : p + q ≠ n) :
    deligneWeightSpace ρ p q = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  have hx_top : x ∈ ⨆ r : ℤ, deligneWeightSpace ρ r (n - r) :=
    hρ.iSup_eq_top ▸ Submodule.mem_top
  have hle_rest : (⨆ r : ℤ, deligneWeightSpace ρ r (n - r)) ≤
      ⨆ (ab : ℤ × ℤ) (_ : ab ≠ (p, q)), deligneWeightSpace ρ ab.1 ab.2 :=
    iSup_le fun r ↦ le_iSup₂_of_le (r, n - r) (fun heq ↦ hpq (by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; omega)) le_rfl
  exact Disjoint.le_bot (iSupIndep_deligneWeightSpace ρ (p, q)) ⟨hx, hle_rest hx_top⟩

end IsDeligneTorusHodgeRep
end WeightSpaces

namespace HodgeStructureOn
section TorusEquiv

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n : ℤ}

/-- **Recovery of Hodge components as Deligne weight spaces**: the weight-$(p, n - p)$ subspace of
`hs.deligneTorusRep` equals `hs.piece p`. -/
@[simp] theorem deligneWeightSpace_deligneTorusRep (hs : HodgeStructureOn W ω n) (p : ℤ) :
    deligneWeightSpace hs.deligneTorusRep p (n - p) = hs.piece p := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    (mem_deligneWeightSpace_iff _ _ _ _).mpr fun z ↦ hs.deligneTorusRep_apply_of_mem z hx
  rw [mem_deligneWeightSpace_iff] at hx; rw [← hs.sum_proj_eq (S := {p}) x]
  · simp only [Finset.sum_singleton]; exact hs.proj_mem p x
  · intro q hqp; have hne : q ≠ p := by simpa using hqp
    by_contra hproj0
    have hchar : ∀ z : ℂˣ,
        (z : ℂ) ^ q * (starRingEnd ℂ (z : ℂ)) ^ (n - q) =
          (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p) := fun z ↦ by
      have hproj := hs.proj_deligneTorusEnd z q x
      rw [← hs.deligneTorusRep_apply, hx z, map_smul] at hproj
      have hsub : (((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (n - p)) -
          ((z : ℂ) ^ q * (starRingEnd ℂ (z : ℂ)) ^ (n - q))) • hs.proj q x = 0 := by
        rw [sub_smul, hproj, sub_self]
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hproj0)).symm
    exact hne (deligneCharacter_injective hchar).1

/-- Every pure Hodge structure of weight $n$ satisfies `IsDeligneTorusHodgeRep` via
`hs.deligneTorusRep`. -/
theorem isDeligneTorusHodgeRep (hs : HodgeStructureOn W ω n) :
    IsDeligneTorusHodgeRep ω n hs.deligneTorusRep where
  conj_equivariant := hs.conj_deligneTorusRep
  exists_forall_lt_eq_bot := by
    obtain ⟨a, ha⟩ := hs.isHodgeDecomposition_piece.exists_forall_lt_eq_bot
    exact ⟨a, fun p hp ↦ by rw [hs.deligneWeightSpace_deligneTorusRep p, ha p hp]⟩
  iSup_eq_top := by simp_rw [hs.deligneWeightSpace_deligneTorusRep]; exact hs.iSup_piece_eq_top

/-- Off $p + q = n$, every Deligne weight space of `hs.deligneTorusRep` vanishes. -/
theorem deligneWeightSpace_deligneTorusRep_eq_bot_of_ne (hs : HodgeStructureOn W ω n) {p q : ℤ}
    (hpq : p + q ≠ n) :
    deligneWeightSpace hs.deligneTorusRep p q = ⊥ :=
  hs.isDeligneTorusHodgeRep.deligneWeightSpace_eq_bot_of_ne hpq

/-- **Reconstructing a pure Hodge structure from its Deligne torus representation**. -/
noncomputable def ofDeligneTorusRep {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)} (hρ : IsDeligneTorusHodgeRep ω n ρ) :
    HodgeStructureOn W ω n :=
  ofDecomposition hρ.isHodgeDecomposition

/-- Explicit decomposition formula for `ofDeligneTorusRep`. -/
theorem ofDeligneTorusRep_def {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)} (hρ : IsDeligneTorusHodgeRep ω n ρ) :
    ofDeligneTorusRep hρ = ofDecomposition hρ.isHodgeDecomposition := by rw [ofDeligneTorusRep]

@[simp]
theorem ofDeligneTorusRep_F {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)} (hρ : IsDeligneTorusHodgeRep ω n ρ) (p : ℤ) :
    (ofDeligneTorusRep hρ).F p = ⨆ q, ⨆ (_ : p ≤ q), deligneWeightSpace ρ q (n - q) := by
  rw [ofDeligneTorusRep_def, ofDecomposition_F]

@[simp] theorem ofDeligneTorusRep_piece {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)} (hρ : IsDeligneTorusHodgeRep ω n ρ)
    (p : ℤ) :
    (ofDeligneTorusRep hρ).piece p = deligneWeightSpace ρ p (n - p) := by
  rw [ofDeligneTorusRep_def, ofDecomposition_piece]

/-- Reconstructing a pure Hodge structure from its own Deligne torus representation recovers it. -/
@[simp] theorem ofDeligneTorusRep_deligneTorusRep (hs : HodgeStructureOn W ω n) :
    ofDeligneTorusRep hs.isDeligneTorusHodgeRep = hs := by
  apply piece_injective; ext p x
  rw [ofDeligneTorusRep_piece, hs.deligneWeightSpace_deligneTorusRep p]

/-- The Deligne torus representation of `ofDeligneTorusRep hρ` equals `ρ`. -/
@[simp] theorem deligneTorusRep_ofDeligneTorusRep {ρ : ℂˣ →* (W ≃ₗ[ℂ] W)}
    (hρ : IsDeligneTorusHodgeRep ω n ρ) :
    (ofDeligneTorusRep hρ).deligneTorusRep = ρ := by
  ext z x; rw [deligneTorusRep_apply]
  have hlin : (ofDeligneTorusRep hρ).deligneTorusEnd z = (ρ z).toLinearMap := by
    symm
    refine (ofDeligneTorusRep hρ).deligneTorusEnd_unique z _ fun p y hy ↦ ?_
    rw [ofDeligneTorusRep_piece, mem_deligneWeightSpace_iff] at hy; exact hy z
  exact LinearMap.congr_fun hlin x

/-- A pure Hodge structure is uniquely determined by its Deligne torus representation. -/
theorem deligneTorusRep_injective :
    Function.Injective (deligneTorusRep : HodgeStructureOn W ω n → ℂˣ →* (W ≃ₗ[ℂ] W)) := by
  intro hs₁ hs₂ h
  calc
    hs₁ = ofDeligneTorusRep hs₁.isDeligneTorusHodgeRep :=
      hs₁.ofDeligneTorusRep_deligneTorusRep.symm
    _ = ofDeligneTorusRep hs₂.isDeligneTorusHodgeRep := by
      apply piece_injective; funext p; rw [ofDeligneTorusRep_piece, ofDeligneTorusRep_piece, h]
    _ = hs₂ := hs₂.ofDeligneTorusRep_deligneTorusRep

end TorusEquiv
end HodgeStructureOn

/-- **Deligne's Torus Equivalence**: pure Hodge structures of weight $n$ on $(W, \omega)$ correspond
bijectively to complex-linear group representations
$\rho : \mathbb{C}^\times \to \mathrm{Aut}_{\mathbb{C}}(W)$ satisfying
`IsDeligneTorusHodgeRep ω n ρ`. -/
noncomputable def deligneTorusEquiv {W : Type u} [AddCommGroup W] [Module ℂ W] (ω : Conjugation W)
    (n : ℤ) :
    HodgeStructureOn W ω n ≃ {ρ : ℂˣ →* (W ≃ₗ[ℂ] W) // IsDeligneTorusHodgeRep ω n ρ} where
  toFun hs := ⟨hs.deligneTorusRep, hs.isDeligneTorusHodgeRep⟩
  invFun ρ := HodgeStructureOn.ofDeligneTorusRep ρ.2
  left_inv hs := hs.ofDeligneTorusRep_deligneTorusRep
  right_inv ρ := Subtype.ext (HodgeStructureOn.deligneTorusRep_ofDeligneTorusRep ρ.2)

@[simp, grind =]
theorem coe_deligneTorusEquiv_apply {W : Type u} [AddCommGroup W] [Module ℂ W] (ω : Conjugation W)
    (n : ℤ) (hs : HodgeStructureOn W ω n) :
    ((deligneTorusEquiv ω n hs : {ρ : ℂˣ →* (W ≃ₗ[ℂ] W) // IsDeligneTorusHodgeRep ω n ρ}) :
      ℂˣ →* (W ≃ₗ[ℂ] W)) = hs.deligneTorusRep := by rw [deligneTorusEquiv]; rfl

@[simp, grind =]
theorem deligneTorusEquiv_symm_apply {W : Type u} [AddCommGroup W] [Module ℂ W] (ω : Conjugation W)
    (n : ℤ) (ρ : {ρ : ℂˣ →* (W ≃ₗ[ℂ] W) // IsDeligneTorusHodgeRep ω n ρ}) :
    (deligneTorusEquiv ω n).symm ρ = HodgeStructureOn.ofDeligneTorusRep ρ.2 := by
  rw [deligneTorusEquiv]; rfl

/-! ### 5. Concrete `[Nontrivial]` witnesses on `ℂ × ℂ` -/

section Witnesses

/-- Coordinatewise lattice-induced complex conjugation on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable abbrev tateProdConjugation : Conjugation (ℂ × ℂ) :=
  latticeConjugation (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
    isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)

/-- Weight-`(-2)` direct-sum pure Hodge structure $\mathbb{Z}(1) \oplus \mathbb{Z}(1)$ on
$(\mathbb{C} \times \mathbb{C}, \mathrm{tateProdConjugation})$. -/
noncomputable def tateOneProd : HodgeStructureOn (ℂ × ℂ) tateProdConjugation (-2 * 1) :=
  (tate 1).prod (tate 1) (latticeConjugation_prodMap_toEquiv_apply
    isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)

theorem tateOneProd_def : tateOneProd = (tate 1).prod (tate 1)
    (latticeConjugation_prodMap_toEquiv_apply
      isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) := by rw [tateOneProd]

/-- `tateOneProd.deligneTorusRep` is an admissible weight-`(-2)` Deligne torus Hodge
representation. -/
theorem isDeligneTorusHodgeRep_tateOneProd :
    IsDeligneTorusHodgeRep tateProdConjugation (-2) tateOneProd.deligneTorusRep := by
  simpa only [show (-2 * 1 : ℤ) = -2 by ring] using tateOneProd.isDeligneTorusHodgeRep

/-- `tateOneProd.deligneTorusRep` is nontrivial (`≠ 1`). -/
theorem tateOneProd_deligneTorusRep_ne_one : tateOneProd.deligneTorusRep ≠ 1 := fun h1 ↦ by
  have hmem : ((1 : ℂ), (0 : ℂ)) ∈ tateOneProd.piece (-1) := by
    rw [tateOneProd_def, HodgeStructureOn.prod_piece, Submodule.mem_prod, tate_piece]; simp
  have happ := congrArg (fun f : ℂˣ →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ↦ (f realTwoUnit (1, 0)).1) h1
  simp only [HodgeStructureOn.deligneTorusRep_apply,
    tateOneProd.deligneTorusEnd_apply_of_mem realTwoUnit hmem, MonoidHom.one_apply, Prod.smul_fst,
    smul_eq_mul, mul_one] at happ
  change (2 : ℂ) ^ (-1 : ℤ) * (starRingEnd ℂ (2 : ℂ)) ^ (-2 * 1 - -1 : ℤ) = 1 at happ
  rw [map_ofNat] at happ; norm_num at happ

/-- The trivial representation `1` fails `IsDeligneTorusHodgeRep tateProdConjugation (-2)`. -/
theorem not_isDeligneTorusHodgeRep_one :
    ¬ IsDeligneTorusHodgeRep tateProdConjugation (-2) (1 : ℂˣ →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))) :=
  fun h ↦ by
    have hsub_bot : ∀ p : ℤ, deligneWeightSpace
        (1 : ℂˣ →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))) p (-2 - p) = ⊥ := fun p ↦ by
      rw [eq_bot_iff]; intro x hx; rw [mem_deligneWeightSpace_iff] at hx
      rw [Submodule.mem_bot]; by_contra hx0
      have htwo : x = ((realTwoUnit : ℂ) ^ p * (starRingEnd ℂ (realTwoUnit : ℂ)) ^ (-2 - p)) • x :=
        hx realTwoUnit
      have hc : (realTwoUnit : ℂ) ^ p * (starRingEnd ℂ (realTwoUnit : ℂ)) ^ (-2 - p) = 4⁻¹ := by
        change (2 : ℂ) ^ p * (starRingEnd ℂ (2 : ℂ)) ^ (-2 - p) = 4⁻¹
        rw [map_ofNat, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), show p + (-2 - p) = -2 by omega]
        norm_num
      rw [hc] at htwo
      have hzero : ((4⁻¹ : ℂ) - 1) • x = 0 := by rw [sub_smul, one_smul, ← htwo, sub_self]
      exact hx0 ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    have htop := h.iSup_eq_top
    simp only [hsub_bot, iSup_bot] at htop; exact bot_ne_top htop

/-- Packaged positive non-vacuity witness on $\mathbb{C} \times \mathbb{C}$. -/
theorem exists_isDeligneTorusHodgeRep_complexProd :
    Nontrivial (ℂ × ℂ) ∧ ∃ ρ : ℂˣ →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)),
      ρ ≠ 1 ∧ IsDeligneTorusHodgeRep tateProdConjugation (-2) ρ :=
  ⟨inferInstance, tateOneProd.deligneTorusRep, tateOneProd_deligneTorusRep_ne_one,
    isDeligneTorusHodgeRep_tateOneProd⟩

/-- Packaged negative non-tautology witness on $\mathbb{C} \times \mathbb{C}$. -/
theorem exists_not_isDeligneTorusHodgeRep_complexProd :
    Nontrivial (ℂ × ℂ) ∧ ∃ ρ : ℂˣ →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)),
      ¬ IsDeligneTorusHodgeRep tateProdConjugation (-2) ρ :=
  ⟨inferInstance, 1, not_isDeligneTorusHodgeRep_one⟩

end Witnesses
end TauCeti.Hodge
