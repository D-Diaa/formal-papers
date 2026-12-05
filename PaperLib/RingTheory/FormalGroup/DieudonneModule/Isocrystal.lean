module

public import PaperLib.RingTheory.FormalGroup.DieudonneModule.Basic
public import Mathlib.RingTheory.WittVector.Isocrystal

/-!
# Witt-Vector Dieudonné Modules, Rationalization, and Rank-One Slope Classification

Canonical Dieudonné module structure on $\mathbb{W}(R)$ in prime characteristic $p$, morphism and
equivalence API for `WittVector.IsocrystalHom` and `WittVector.IsocrystalEquiv`, functorial
rationalization $M \mapsto K(p, k) \otimes_{\mathbb{W}(k)} M$ from Dieudonné modules over
$(\mathbb{W}(k), \sigma_k)$ to $F$-isocrystals over $K(p, k) = \mathrm{Frac}(\mathbb{W}(k))$, and
rank-one Dieudonné–Manin slope classification.

## Main declarations

- `WittVector.instDieudonneModule`, `WittVector.dieudonne_frob_apply`,
  `WittVector.dieudonne_verschiebung_apply`.
- `WittVector.IsocrystalHom.instFunLike`, `WittVector.IsocrystalHom.instLinearMapClass`,
  `WittVector.IsocrystalHom.id`, `WittVector.IsocrystalHom.comp`,
  `WittVector.IsocrystalEquiv.instEquivLike`, `WittVector.IsocrystalEquiv.instLinearEquivClass`,
  `WittVector.IsocrystalEquiv.refl`, `WittVector.IsocrystalEquiv.symm`,
  `WittVector.IsocrystalEquiv.trans`.
- `WittVector.instIsocrystalTensorProduct`, `WittVector.frobenius_tmul`,
  `WittVector.frobenius_symm_tmul`, `WittVector.eq_isocrystal_frobenius_of_tmul`,
  `WittVector.finrank_tensorProduct_self`.
- `DieudonneHom.toIsocrystalHom`, `DieudonneHom.toIsocrystalHom_id`,
  `DieudonneHom.toIsocrystalHom_comp`, `DieudonneEquiv.toIsocrystalEquiv`,
  `DieudonneEquiv.toIsocrystalEquiv_refl`, `DieudonneEquiv.toIsocrystalEquiv_trans`,
  `DieudonneModule.exists_standardOneDimIsocrystal_equiv`.
-/

@[expose] public section

open scoped TensorProduct Isocrystal

/-! ### Witt-vector Dieudonné modules, rationalization, and slope classification -/

noncomputable section
namespace WittVector
section CharP
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]

/-- Canonical Dieudonné module structure on $\mathbb{W}(R)$ in prime characteristic $p$. -/
instance instDieudonneModule :
    DieudonneModule p (WittVector.frobenius (p := p) (R := R)) (WittVector p R) where
  frob :=
    ⟨⟨WittVector.frobenius, map_add WittVector.frobenius⟩,
      fun _ _ ↦ by simp [smul_eq_mul]⟩
  verschiebung := WittVector.verschiebung
  verschiebung_smul w x := by
    simp only [smul_eq_mul]
    rw [mul_comm (WittVector.frobenius w) x, WittVector.verschiebung_mul_frobenius, mul_comm]
  frob_verschiebung x := by simp [WittVector.frobenius_verschiebung, mul_comm]
  verschiebung_frob x := by simp [WittVector.verschiebung_frobenius, mul_comm]

/-- The Dieudonné Frobenius operator on $\mathbb{W}(R)$ is `WittVector.frobenius`. -/
@[simp, grind =] theorem dieudonne_frob_apply (x : WittVector p R) :
    DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := R)) x =
      WittVector.frobenius x := rfl

/-- The Dieudonné Verschiebung operator on $\mathbb{W}(R)$ is `WittVector.verschiebung`. -/
@[simp, grind =] theorem dieudonne_verschiebung_apply (x : WittVector p R) :
    DieudonneModule.verschiebung p (WittVector.frobenius (p := p) (R := R)) x =
      WittVector.verschiebung x := rfl
end CharP

section IsocrystalMorphismAPI
variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Isocrystal p k V₁]
  [AddCommGroup V₂] [Isocrystal p k V₂] [AddCommGroup V₃] [Isocrystal p k V₃]

namespace IsocrystalHom
/-- `FunLike` instance on `WittVector.IsocrystalHom`. -/
instance instFunLike : FunLike (V₁ →ᶠⁱ[p, k] V₂) V₁ V₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance on `WittVector.IsocrystalHom`. -/
instance instLinearMapClass : LinearMapClass (V₁ →ᶠⁱ[p, k] V₂) K(p, k) V₁ V₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two $F$-isocrystal homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : V₁ →ᶠⁱ[p, k] V₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluating `f.toLinearMap` agrees with evaluating `f`. -/
@[simp, grind =] theorem toLinearMap_apply (f : V₁ →ᶠⁱ[p, k] V₂) (x : V₁) :
    f.toLinearMap x = f x := rfl

variable (p k V₁) in
/-- Identity morphism on an $F$-isocrystal $V_1$. -/
def id : V₁ →ᶠⁱ[p, k] V₁ := ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- Definitional unfolding of `WittVector.IsocrystalHom.id`. -/
theorem id_def : id p k V₁ = ⟨LinearMap.id, fun _ ↦ rfl⟩ := rfl

/-- The identity $F$-isocrystal morphism acts as the identity function. -/
@[simp, grind =] theorem id_apply (x : V₁) : id p k V₁ x = x := rfl

/-- Composition of morphisms of $F$-isocrystals. -/
def comp (g : V₂ →ᶠⁱ[p, k] V₃) (f : V₁ →ᶠⁱ[p, k] V₂) :
    V₁ →ᶠⁱ[p, k] V₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun x ↦ by
    simp only [LinearMap.comp_apply]; rw [g.frob_equivariant, f.frob_equivariant]⟩

/-- Definitional unfolding of `WittVector.IsocrystalHom.comp`. -/
theorem comp_def (g : V₂ →ᶠⁱ[p, k] V₃) (f : V₁ →ᶠⁱ[p, k] V₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Composition of $F$-isocrystal morphisms acts by function composition. -/
@[simp, grind =] theorem comp_apply (g : V₂ →ᶠⁱ[p, k] V₃)
    (f : V₁ →ᶠⁱ[p, k] V₂) (x : V₁) :
    g.comp f x = g (f x) := rfl
end IsocrystalHom

namespace IsocrystalEquiv
/-- `EquivLike` instance on `WittVector.IsocrystalEquiv`. -/
instance instEquivLike : EquivLike (V₁ ≃ᶠⁱ[p, k] V₂) V₁ V₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance on `WittVector.IsocrystalEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (V₁ ≃ᶠⁱ[p, k] V₂) K(p, k) V₁ V₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Two $F$-isocrystal equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : V₁ ≃ᶠⁱ[p, k] V₂} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Evaluating `e.toLinearEquiv` agrees with evaluating `e`. -/
@[simp, grind =] theorem toLinearEquiv_apply (e : V₁ ≃ᶠⁱ[p, k] V₂) (x : V₁) :
    e.toLinearEquiv x = e x := rfl

variable (p k V₁) in
/-- Reflexive isomorphism on an $F$-isocrystal $V_1$. -/
def refl : V₁ ≃ᶠⁱ[p, k] V₁ := ⟨LinearEquiv.refl K(p, k) V₁, fun _ ↦ rfl⟩

/-- Definitional unfolding of `WittVector.IsocrystalEquiv.refl`. -/
theorem refl_def : refl p k V₁ = ⟨LinearEquiv.refl K(p, k) V₁, fun _ ↦ rfl⟩ := rfl

/-- The reflexive $F$-isocrystal equivalence acts as the identity function. -/
@[simp, grind =] theorem refl_apply (x : V₁) : refl p k V₁ x = x := rfl

/-- Inverse of an isomorphism of $F$-isocrystals. -/
def symm (e : V₁ ≃ᶠⁱ[p, k] V₂) : V₂ ≃ᶠⁱ[p, k] V₁ :=
  ⟨e.toLinearEquiv.symm, fun _ ↦ e.toLinearEquiv.injective <| by
    rw [e.toLinearEquiv.apply_symm_apply, ← e.frob_equivariant,
      e.toLinearEquiv.apply_symm_apply]⟩

/-- Definitional unfolding of `WittVector.IsocrystalEquiv.symm`. -/
theorem symm_def (e : V₁ ≃ᶠⁱ[p, k] V₂) :
    (IsocrystalEquiv.symm e).toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Left inverse cancellation for `WittVector.IsocrystalEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : V₁ ≃ᶠⁱ[p, k] V₂) (x : V₁) :
    IsocrystalEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation for `WittVector.IsocrystalEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : V₁ ≃ᶠⁱ[p, k] V₂) (y : V₂) :
    e (IsocrystalEquiv.symm e y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Transitive composition of isomorphisms of $F$-isocrystals. -/
def trans (e₁ : V₁ ≃ᶠⁱ[p, k] V₂) (e₂ : V₂ ≃ᶠⁱ[p, k] V₃) :
    V₁ ≃ᶠⁱ[p, k] V₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun x ↦ by
    simp only [LinearEquiv.trans_apply]; rw [e₂.frob_equivariant, e₁.frob_equivariant]⟩

/-- Definitional unfolding of `WittVector.IsocrystalEquiv.trans`. -/
theorem trans_def (e₁ : V₁ ≃ᶠⁱ[p, k] V₂) (e₂ : V₂ ≃ᶠⁱ[p, k] V₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl

/-- Evaluating `e₁.trans e₂` applies `e₁` followed by `e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : V₁ ≃ᶠⁱ[p, k] V₂)
    (e₂ : V₂ ≃ᶠⁱ[p, k] V₃) (x : V₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl
end IsocrystalEquiv
end IsocrystalMorphismAPI

section Rationalization
variable (p : ℕ) [Fact p.Prime] (k : Type*)
  [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
omit [IsDomain k] in
private lemma frobenius_algebraMap (w : WittVector p k) :
    φ(p, k) (algebraMap (WittVector p k) K(p, k) w) =
      algebraMap (WittVector p k) K(p, k) (WittVector.frobenius w) := by
  change IsFractionRing.ringEquivOfRingEquiv (WittVector.frobeniusEquiv p k)
      (algebraMap (WittVector p k) K(p, k) w) = _; simp

omit [IsDomain k] in
private lemma frobenius_symm_algebraMap (w : WittVector p k) :
    (WittVector.FractionRing.frobenius p k).symm (algebraMap (WittVector p k) K(p, k) w) =
      algebraMap (WittVector p k) K(p, k) ((WittVector.frobeniusEquiv p k).symm w) := by
  refine (WittVector.FractionRing.frobenius p k).symm_apply_eq.mpr ?_
  change _ = φ(p, k) (algebraMap (WittVector p k) K(p, k) ((WittVector.frobeniusEquiv p k).symm w))
  rw [frobenius_algebraMap]; exact congrArg (algebraMap (WittVector p k) K(p, k))
    ((WittVector.frobeniusEquiv p k).apply_symm_apply w).symm

/-- Rationalization $F$-isocrystal structure on $K(p, k) \otimes_{\mathbb{W}(k)} M$ associated to a
Dieudonné module $M$ over $(\mathbb{W}(k), \sigma_k)$, with `toModule := inferInstance`. -/
instance instIsocrystalTensorProduct (M : Type*) [AddCommGroup M] [Module (WittVector p k) M]
    [hDM : DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M] :
    Isocrystal p k (K(p, k) ⊗[WittVector p k] M) :=
  let φS : K(p, k) →ₛₗ[WittVector.frobenius (p := p) (R := k)] K(p, k) :=
    { toFun := φ(p, k), map_add' := map_add φ(p, k), map_smul' := fun _ _ ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, frobenius_algebraMap] }
  let ψS : K(p, k) →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] K(p, k) :=
    { toFun := fun c ↦ (p : K(p, k))⁻¹ * (WittVector.FractionRing.frobenius p k).symm c
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, frobenius_symm_algebraMap]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]; ring }
  let vS : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M :=
    @DieudonneModule.verschiebungSemilinear _ _ (WittVector.frobeniusEquiv p k) M _ _ p hDM
  let u := TensorProduct.map φS
    (DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k)) (M := M))
  let v := TensorProduct.map ψS vS
  { toModule := inferInstance
    frob :=
      { toLinearMap :=
          { toFun := u, map_add' := map_add u, map_smul' := fun a x ↦ by
              induction x using TensorProduct.inductionOn with
              | tmul c m =>
                change φ(p, k) (a * c) ⊗ₜ[WittVector p k]
                    DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k)) m =
                  φ(p, k) a • (φ(p, k) c ⊗ₜ[WittVector p k]
                    DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k)) m)
                rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
              | add _ _ ihx ihy => simp only [smul_add, map_add] at ihx ihy ⊢; rw [ihx, ihy] }
        invFun := v
        left_inv := fun x ↦ by
          have hp0 : (p : K(p, k)) ≠ 0 := WittVector.FractionRing.p_ne_zero p k
          change v (u x) = x; induction x using TensorProduct.inductionOn with
          | tmul c m =>
            change ((p : K(p, k))⁻¹ *
                (WittVector.FractionRing.frobenius p k).symm (φ(p, k) c)) ⊗ₜ[WittVector p k]
                DieudonneModule.verschiebung p (WittVector.frobenius (p := p) (R := k))
                  (DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k)) m) =
              c ⊗ₜ[WittVector p k] m
            have hsymm : (WittVector.FractionRing.frobenius p k).symm (φ(p, k) c) = c :=
              (WittVector.FractionRing.frobenius p k).symm_apply_apply c
            rw [hsymm, DieudonneModule.verschiebung_frob_apply, ← TensorProduct.smul_tmul,
              Algebra.smul_def, map_natCast]
            congr 1; field_simp [hp0]
          | add _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
        right_inv := fun x ↦ by
          have hp0 : (p : K(p, k)) ≠ 0 := WittVector.FractionRing.p_ne_zero p k
          change u (v x) = x; induction x using TensorProduct.inductionOn with
          | tmul c m =>
            have happly : φ(p, k) ((WittVector.FractionRing.frobenius p k).symm c) = c :=
              (WittVector.FractionRing.frobenius p k).apply_symm_apply c
            change φ(p, k) ((p : K(p, k))⁻¹ *
                (WittVector.FractionRing.frobenius p k).symm c) ⊗ₜ[WittVector p k]
                DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k))
                  (DieudonneModule.verschiebung p (WittVector.frobenius (p := p) (R := k)) m) =
              c ⊗ₜ[WittVector p k] m
            rw [map_mul, map_inv₀, map_natCast, happly,
              DieudonneModule.frob_verschiebung_apply, ← TensorProduct.smul_tmul,
              Algebra.smul_def, map_natCast]
            congr 1; field_simp [hp0]
          | add _ _ ihx ihy => rw [map_add, map_add, ihx, ihy] } }

/-- On pure tensors, Frobenius of $K(p, k) \otimes_{\mathbb{W}(k)} M$ acts as
$\varphi(p, k) \otimes \mathcal{F}$. -/
@[simp, grind =] theorem frobenius_tmul {M : Type*} [AddCommGroup M] [Module (WittVector p k) M]
    [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M] (c : K(p, k)) (m : M) :
    Φ(p, k) (c ⊗ₜ[WittVector p k] m) =
      φ(p, k) c ⊗ₜ[WittVector p k]
        DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k)) m := rfl

/-- On pure tensors, the inverse of Frobenius on $K(p, k) \otimes_{\mathbb{W}(k)} M$ acts as
$(p^{-1} \varphi(p, k)^{-1}) \otimes \mathcal{V}$. -/
@[simp, grind =] theorem frobenius_symm_tmul {M : Type*} [AddCommGroup M]
    [Module (WittVector p k) M]
    [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M] (c : K(p, k)) (m : M) :
    (Φ(p, k)).symm (c ⊗ₜ[WittVector p k] m) =
      ((p : K(p, k))⁻¹ * (WittVector.FractionRing.frobenius p k).symm c) ⊗ₜ[WittVector p k]
        DieudonneModule.verschiebung p (WittVector.frobenius (p := p) (R := k)) m := rfl

/-- Uniqueness of the $\varphi(p, k)$-semilinear Frobenius automorphism on
$K(p, k) \otimes_{\mathbb{W}(k)} M$ prescribed on pure tensors. -/
theorem eq_isocrystal_frobenius_of_tmul {M : Type*} [AddCommGroup M] [Module (WittVector p k) M]
    [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M]
    (Ψ : (K(p, k) ⊗[WittVector p k] M) ≃ᶠˡ[p, k] (K(p, k) ⊗[WittVector p k] M))
    (hΨ : ∀ (c : K(p, k)) (m : M),
      Ψ (c ⊗ₜ[WittVector p k] m) = φ(p, k) c ⊗ₜ[WittVector p k]
        DieudonneModule.frob p (σ := WittVector.frobenius (p := p) (R := k)) m) :
    Ψ = Φ(p, k) := by
  ext x; induction x using TensorProduct.inductionOn <;> simp_all [map_add]
end Rationalization

/-- The rationalization $K(p, k) \otimes_{\mathbb{W}(k)} \mathbb{W}(k)$ has dimension one. -/
theorem finrank_tensorProduct_self (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] :
    Module.finrank K(p, k) (K(p, k) ⊗[WittVector p k] WittVector p k) = 1 := by
  rw [(TensorProduct.AlgebraTensorModule.rid (WittVector p k) K(p, k) K(p, k)).finrank_eq]
  exact Module.finrank_self K(p, k)
end WittVector

/-! ### Functoriality of rationalization and rank-one slope classification -/

namespace DieudonneHom
section Rationalization
variable {p : ℕ} [Fact p.Prime] (k : Type*)
  [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  {M N P : Type*} [AddCommGroup M] [Module (WittVector p k) M]
  [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M] [AddCommGroup N]
  [Module (WittVector p k) N] [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) N]
  [AddCommGroup P] [Module (WittVector p k) P]
  [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) P]

/-- Functorial rationalization sending a Dieudonné homomorphism $f : M \to N$ over $\mathbb{W}(k)$
to the induced morphism $\mathrm{id}_{K(p, k)} \otimes f$ of $F$-isocrystals. -/
def toIsocrystalHom (f : DieudonneHom p (WittVector.frobenius (p := p) (R := k)) M N) :
    (K(p, k) ⊗[WittVector p k] M) →ᶠⁱ[p, k] (K(p, k) ⊗[WittVector p k] N) :=
  ⟨f.toLinearMap.baseChange K(p, k), fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]⟩

/-- Definitional unfolding of `DieudonneHom.toIsocrystalHom`. -/
theorem toIsocrystalHom_def (f : DieudonneHom p (WittVector.frobenius (p := p) (R := k)) M N) :
    (f.toIsocrystalHom k).toLinearMap = f.toLinearMap.baseChange K(p, k) := rfl

/-- Evaluating `f.toIsocrystalHom k` on a pure tensor $c \otimes m$ yields $c \otimes f(m)$. -/
@[simp, grind =] theorem toIsocrystalHom_tmul
    (f : DieudonneHom p (WittVector.frobenius (p := p) (R := k)) M N) (c : K(p, k)) (m : M) :
    f.toIsocrystalHom k (c ⊗ₜ[WittVector p k] m) = c ⊗ₜ[WittVector p k] f m := rfl

/-- Rationalization preserves identity Dieudonné homomorphisms. -/
@[simp] theorem toIsocrystalHom_id :
    (DieudonneHom.id p (WittVector.frobenius (p := p) (R := k)) M).toIsocrystalHom k =
      WittVector.IsocrystalHom.id p k (K(p, k) ⊗[WittVector p k] M) :=
  WittVector.IsocrystalHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]

/-- Rationalization preserves composition of Dieudonné homomorphisms. -/
@[simp] theorem toIsocrystalHom_comp
    (g : DieudonneHom p (WittVector.frobenius (p := p) (R := k)) N P)
    (f : DieudonneHom p (WittVector.frobenius (p := p) (R := k)) M N) :
    (g.comp f).toIsocrystalHom k = (g.toIsocrystalHom k).comp (f.toIsocrystalHom k) :=
  WittVector.IsocrystalHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]
end Rationalization
end DieudonneHom

namespace DieudonneEquiv
section Rationalization
variable {p : ℕ} [Fact p.Prime] (k : Type*)
  [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  {M N P : Type*} [AddCommGroup M] [Module (WittVector p k) M]
  [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M] [AddCommGroup N]
  [Module (WittVector p k) N] [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) N]
  [AddCommGroup P] [Module (WittVector p k) P]
  [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) P]

/-- Functorial rationalization sending a Dieudonné equivalence $e : M \xrightarrow{\sim} N$ over
$\mathbb{W}(k)$ to the induced isomorphism $\mathrm{id}_{K(p, k)} \otimes e$ of $F$-isocrystals. -/
def toIsocrystalEquiv (e : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) M N) :
    (K(p, k) ⊗[WittVector p k] M) ≃ᶠⁱ[p, k] (K(p, k) ⊗[WittVector p k] N) :=
  ⟨e.toLinearEquiv.baseChange (WittVector p k) K(p, k) M N, fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]⟩

/-- Definitional unfolding of `DieudonneEquiv.toIsocrystalEquiv`. -/
theorem toIsocrystalEquiv_def (e : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) M N) :
    (e.toIsocrystalEquiv k).toLinearEquiv =
      e.toLinearEquiv.baseChange (WittVector p k) K(p, k) M N := rfl

/-- Evaluating `e.toIsocrystalEquiv k` on a pure tensor $c \otimes m$ yields $c \otimes e(m)$. -/
@[simp, grind =] theorem toIsocrystalEquiv_tmul
    (e : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) M N) (c : K(p, k)) (m : M) :
    e.toIsocrystalEquiv k (c ⊗ₜ[WittVector p k] m) = c ⊗ₜ[WittVector p k] e m := rfl

/-- Evaluating `(e.toIsocrystalEquiv k).symm` on $c \otimes n$ yields $c \otimes e^{-1}(n)$. -/
@[simp, grind =] theorem toIsocrystalEquiv_symm_tmul
    (e : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) M N) (c : K(p, k)) (n : N) :
    WittVector.IsocrystalEquiv.symm (e.toIsocrystalEquiv k) (c ⊗ₜ[WittVector p k] n) =
      c ⊗ₜ[WittVector p k] DieudonneEquiv.symm e n := rfl

/-- Rationalization preserves reflexive Dieudonné equivalences. -/
@[simp] theorem toIsocrystalEquiv_refl :
    (DieudonneEquiv.refl p (WittVector.frobenius (p := p) (R := k)) M).toIsocrystalEquiv k =
      WittVector.IsocrystalEquiv.refl p k (K(p, k) ⊗[WittVector p k] M) :=
  WittVector.IsocrystalEquiv.ext fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]

/-- Rationalization commutes with inversion of Dieudonné equivalences. -/
@[simp] theorem toIsocrystalEquiv_symm
    (e : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) M N) :
    (DieudonneEquiv.symm e).toIsocrystalEquiv k =
      WittVector.IsocrystalEquiv.symm (e.toIsocrystalEquiv k) :=
  WittVector.IsocrystalEquiv.ext fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]

/-- Rationalization preserves composition of Dieudonné equivalences. -/
@[simp] theorem toIsocrystalEquiv_trans
    (e₁ : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) M N)
    (e₂ : DieudonneEquiv p (WittVector.frobenius (p := p) (R := k)) N P) :
    (e₁.trans e₂).toIsocrystalEquiv k =
      (e₁.toIsocrystalEquiv k).trans (e₂.toIsocrystalEquiv k) :=
  WittVector.IsocrystalEquiv.ext fun x ↦ by
    induction x using TensorProduct.inductionOn <;> simp_all [map_add]
end Rationalization
end DieudonneEquiv

namespace DieudonneModule
section SlopeClassification
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [IsAlgClosed k] [CharP k p]
  (M : Type*) [AddCommGroup M] [Module (WittVector p k) M]
  [DieudonneModule p (WittVector.frobenius (p := p) (R := k)) M]

/-- When $k$ is an algebraically closed field of prime characteristic $p$ and
$\dim_{K(p, k)}(K(p, k) \otimes_{\mathbb{W}(k)} M) = 1$, there exists an integer slope $m \in
\mathbb{Z}$ such that $K(p, k) \otimes_{\mathbb{W}(k)} M$ is isomorphic as an $F$-isocrystal to
`WittVector.StandardOneDimIsocrystal p k m`. -/
theorem exists_standardOneDimIsocrystal_equiv
    (hdim : Module.finrank K(p, k) (K(p, k) ⊗[WittVector p k] M) = 1) :
    ∃ m : ℤ, Nonempty (WittVector.StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k]
      (K(p, k) ⊗[WittVector p k] M)) :=
  WittVector.isocrystal_classification p k (K(p, k) ⊗[WittVector p k] M) hdim
end SlopeClassification
end DieudonneModule

end
