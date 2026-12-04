module

public import PaperLib.Algebra.Dialgebra.Cohomology
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Annihilator Extension Realizations, Splitness, and Isomorphism Criteria

Reusable Layer 3 theory for annihilator extensions of nilpotent left-symmetric dialgebras
(LSDAs) over a field `K`: every nilpotent LSDA is an annihilator extension of
`S ⧸ annihilator K S`, and splitness and isomorphism of non-split annihilator extensions by
`Fin s → K` reduce to linear independence and `DialgebraAut K A`-orbits of coordinate
cohomology spans `coordSpan θ ≤ H2 K A K`.

## Main declarations
- `Submodule.instDialgebraRing`, `Submodule.instDialgebraModule`,
  `Submodule.instLeftSymmetricDialgebraRing`, `DialgebraHom.quotKerEquivOfSurjective`,
  `DialgebraHom.quotEquivOfEqKer`
- `DialgebraModule.comapBilinearPair`, `AnnihilatorExt.castEquiv`,
  `AnnihilatorExt.postcompEquiv`, `AnnihilatorExt.equivOfEquiv`
- `AnnihilatorExt.exists_equiv_of_isNilpotent`, `AnnihilatorExt.exists_equiv_fin_of_isNilpotent`
- `DialgebraModule.coordCocycle`, `DialgebraModule.piBilinearPair`, `DialgebraModule.piCocycle`,
  `DialgebraModule.coordSpan`,
  `DialgebraModule.annihilator_inf_cocycleAnnihilator_eq_subspaceAnnihilator`
- `AnnihilatorExt.isSplit_iff_not_linearIndependent`,
  `AnnihilatorExt.equiv_iff_exists_aut_map_coordSpan`
- `AnnihilatorExt.isNilpotent_of_isNilpotent`, `AnnihilatorExt.finrank_annihilator_eq`,
  `AnnihilatorExt.finrank_eq`, `AnnihilatorExt.quotientAnnihilatorEquiv`,
  `AnnihilatorExt.quotient_annihilator_equiv`
-/

@[expose] public section

universe u v w

/-! ### 1. Subalgebra structures, quotient isomorphism theorem, and transport -/

namespace Submodule

section Subalgebra
variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]
variable (B : Submodule R A) [B.IsDialgebraSubalgebra]

/-- Dialgebra ring structure inherited by a dialgebra subalgebra `B ≤ A`. -/
instance instDialgebraRing : DialgebraRing B where
  dashv x y := ⟨DialgebraRing.dashv x.1 y.1, IsDialgebraSubalgebra.dashv_mem x.2 y.2⟩
  vdash x y := ⟨DialgebraRing.vdash x.1 y.1, IsDialgebraSubalgebra.vdash_mem x.2 y.2⟩
  add_dashv x y z := Subtype.ext (DialgebraRing.add_dashv x.1 y.1 z.1)
  dashv_add x y z := Subtype.ext (DialgebraRing.dashv_add x.1 y.1 z.1)
  add_vdash x y z := Subtype.ext (DialgebraRing.add_vdash x.1 y.1 z.1)
  vdash_add x y z := Subtype.ext (DialgebraRing.vdash_add x.1 y.1 z.1)

@[simp, grind =] theorem coe_dashv (x y : B) :
    ((DialgebraRing.dashv x y : B) : A) = DialgebraRing.dashv x.1 y.1 := rfl

@[simp, grind =] theorem coe_vdash (x y : B) :
    ((DialgebraRing.vdash x y : B) : A) = DialgebraRing.vdash x.1 y.1 := rfl

/-- `R`-dialgebra module structure inherited by a dialgebra subalgebra `B ≤ A`. -/
instance instDialgebraModule : DialgebraModule R B where
  smul_dashv r x y := Subtype.ext (DialgebraModule.smul_dashv r x.1 y.1)
  dashv_smul r x y := Subtype.ext (DialgebraModule.dashv_smul r x.1 y.1)
  smul_vdash r x y := Subtype.ext (DialgebraModule.smul_vdash r x.1 y.1)
  vdash_smul r x y := Subtype.ext (DialgebraModule.vdash_smul r x.1 y.1)

end Subalgebra

section SubalgebraLSDA
variable {R : Type u} {A : Type v} [CommRing R] [LeftSymmetricDialgebraRing A]
  [DialgebraModule R A] (B : Submodule R A) [B.IsDialgebraSubalgebra]

/-- Left-symmetric dialgebra ring structure inherited by a dialgebra subalgebra `B ≤ A`. -/
instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing B where
  dashv_dashv_eq_dashv_vdash' x y z :=
    Subtype.ext (LeftSymmetricDialgebraRing.dashv_dashv_eq_dashv_vdash x.1 y.1 z.1)
  vdash_vdash_eq_dashv_vdash' x y z :=
    Subtype.ext (LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash x.1 y.1 z.1)
  lsd_mixed' x y z := Subtype.ext (LeftSymmetricDialgebraRing.lsd_mixed x.1 y.1 z.1)
  lsd_vdash' x y z := Subtype.ext (LeftSymmetricDialgebraRing.lsd_vdash x.1 y.1 z.1)

end SubalgebraLSDA

end Submodule

namespace DialgebraHom

section QuotientIso
variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
variable [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]

/-- The kernel of a `DialgebraHom` is a two-sided dialgebra ideal. -/
instance ker_isDialgebraIdeal (f : DialgebraHom R A B) :
    (LinearMap.ker (f : A →ₗ[R] B)).IsDialgebraIdeal where
  dashv_mem_left' {x y} hx := by
    change f (DialgebraRing.dashv x y) = 0
    rw [f.map_dashv, show f x = 0 from hx, DialgebraRing.zero_dashv]
  dashv_mem_right' {x y} hy := by
    change f (DialgebraRing.dashv x y) = 0
    rw [f.map_dashv, show f y = 0 from hy, DialgebraRing.dashv_zero]
  vdash_mem_left' {x y} hx := by
    change f (DialgebraRing.vdash x y) = 0
    rw [f.map_vdash, show f x = 0 from hx, DialgebraRing.zero_vdash]
  vdash_mem_right' {x y} hy := by
    change f (DialgebraRing.vdash x y) = 0
    rw [f.map_vdash, show f y = 0 from hy, DialgebraRing.vdash_zero]

/-- First isomorphism theorem for a surjective `DialgebraHom`: `A ⧸ ker f ≃ B`. -/
noncomputable def quotKerEquivOfSurjective (f : DialgebraHom R A B)
    (hf : Function.Surjective f) :
    DialgebraEquiv R (A ⧸ LinearMap.ker (f : A →ₗ[R] B)) B where
  toLinearEquiv := LinearMap.quotKerEquivOfSurjective (f : A →ₗ[R] B) hf
  map_dashv' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := (LinearMap.ker (f : A →ₗ[R] B)).mkQ_surjective q₁
    obtain ⟨y, rfl⟩ := (LinearMap.ker (f : A →ₗ[R] B)).mkQ_surjective q₂
    change f (DialgebraRing.dashv x y) = DialgebraRing.dashv (f x) (f y)
    exact f.map_dashv x y
  map_vdash' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := (LinearMap.ker (f : A →ₗ[R] B)).mkQ_surjective q₁
    obtain ⟨y, rfl⟩ := (LinearMap.ker (f : A →ₗ[R] B)).mkQ_surjective q₂
    change f (DialgebraRing.vdash x y) = DialgebraRing.vdash (f x) (f y)
    exact f.map_vdash x y

/-- First isomorphism theorem for a surjective `DialgebraHom` when `I = LinearMap.ker f`. -/
noncomputable def quotEquivOfEqKer (f : DialgebraHom R A B) (hf : Function.Surjective f)
    (I : Submodule R A) [I.IsDialgebraIdeal] (hI : I = LinearMap.ker (f : A →ₗ[R] B)) :
    DialgebraEquiv R (A ⧸ I) B where
  toLinearEquiv := (Submodule.quotEquivOfEq I _ hI).trans
    (LinearMap.quotKerEquivOfSurjective (f : A →ₗ[R] B) hf)
  map_dashv' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    change f (DialgebraRing.dashv x y) = DialgebraRing.dashv (f x) (f y)
    exact f.map_dashv x y
  map_vdash' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    change f (DialgebraRing.vdash x y) = DialgebraRing.vdash (f x) (f y)
    exact f.map_vdash x y

/-- Surjective image of a nilpotent dialgebra is nilpotent. -/
theorem isNilpotent_of_surjective (f : DialgebraHom R A B) (hf : Function.Surjective f)
    (hA : DialgebraModule.IsNilpotent R A) : DialgebraModule.IsNilpotent R B := by
  obtain ⟨t, ht, hbot⟩ := hA
  refine ⟨t, ht, ?_⟩
  rw [← DialgebraModule.power_hom_map_of_surjective f hf t, hbot, Submodule.map_bot]

end QuotientIso

end DialgebraHom

namespace LeftSymmetricDialgebraRing

/-- Surjective image of an LSDA under a `DialgebraHom` is an LSDA. -/
@[instance_reducible]
def ofSurjectiveHom {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [LeftSymmetricDialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
    (f : DialgebraHom R A B) (hf : Function.Surjective f) : LeftSymmetricDialgebraRing B where
  dashv_dashv_eq_dashv_vdash' x y z := by
    obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; obtain ⟨c, rfl⟩ := hf z
    simp only [← f.map_dashv, ← f.map_vdash]
    exact congrArg f (dashv_dashv_eq_dashv_vdash a b c)
  vdash_vdash_eq_dashv_vdash' x y z := by
    obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; obtain ⟨c, rfl⟩ := hf z
    simp only [← f.map_dashv, ← f.map_vdash]
    exact congrArg f (vdash_vdash_eq_dashv_vdash a b c)
  lsd_mixed' x y z := by
    obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; obtain ⟨c, rfl⟩ := hf z
    simp only [← f.map_dashv, ← f.map_vdash, ← map_sub f]
    exact congrArg f (lsd_mixed a b c)
  lsd_vdash' x y z := by
    obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; obtain ⟨c, rfl⟩ := hf z
    simp only [← f.map_vdash, ← map_sub f]
    exact congrArg f (lsd_vdash a b c)

end LeftSymmetricDialgebraRing

section LinearEquivTransport
variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
variable [DialgebraRing A] [DialgebraModule R A] [AddCommGroup B] [Module R B]

/-- Transfer `DialgebraRing` structure along a linear equivalence `e : A ≃ₗ[R] B`. -/
@[instance_reducible]
def DialgebraRing.ofLinearEquiv (e : A ≃ₗ[R] B) : DialgebraRing B where
  dashv x y := e (DialgebraRing.dashv (e.symm x) (e.symm y))
  vdash x y := e (DialgebraRing.vdash (e.symm x) (e.symm y))
  add_dashv x y z := by simp only [map_add, DialgebraRing.add_dashv]
  dashv_add x y z := by simp only [map_add, DialgebraRing.dashv_add]
  add_vdash x y z := by simp only [map_add, DialgebraRing.add_vdash]
  vdash_add x y z := by simp only [map_add, DialgebraRing.vdash_add]

/-- Transfer `DialgebraModule` structure along a linear equivalence `e : A ≃ₗ[R] B`. -/
@[instance_reducible]
def DialgebraModule.ofLinearEquiv (e : A ≃ₗ[R] B) :
    @DialgebraModule R B _ (DialgebraRing.ofLinearEquiv e) :=
  let _inst : DialgebraRing B := DialgebraRing.ofLinearEquiv e
  { toModule := inferInstance
    smul_dashv := fun r x y ↦ by
      change e (DialgebraRing.dashv (e.symm (r • x)) (e.symm y)) =
        r • e (DialgebraRing.dashv (e.symm x) (e.symm y))
      simp only [map_smul, DialgebraModule.smul_dashv]
    dashv_smul := fun r x y ↦ by
      change e (DialgebraRing.dashv (e.symm x) (e.symm (r • y))) =
        r • e (DialgebraRing.dashv (e.symm x) (e.symm y))
      simp only [map_smul, DialgebraModule.dashv_smul]
    smul_vdash := fun r x y ↦ by
      change e (DialgebraRing.vdash (e.symm (r • x)) (e.symm y)) =
        r • e (DialgebraRing.vdash (e.symm x) (e.symm y))
      simp only [map_smul, DialgebraModule.smul_vdash]
    vdash_smul := fun r x y ↦ by
      change e (DialgebraRing.vdash (e.symm x) (e.symm (r • y))) =
        r • e (DialgebraRing.vdash (e.symm x) (e.symm y))
      simp only [map_smul, DialgebraModule.vdash_smul] }

/-- Upgrade `e : A ≃ₗ[R] B` to a `DialgebraEquiv` using `DialgebraRing.ofLinearEquiv e`. -/
def DialgebraEquiv.ofLinearEquiv (e : A ≃ₗ[R] B) :
    @DialgebraEquiv R A B _ _ _ (DialgebraRing.ofLinearEquiv e) (DialgebraModule.ofLinearEquiv e) :=
  let _instR : DialgebraRing B := DialgebraRing.ofLinearEquiv e
  let _instM : DialgebraModule R B := DialgebraModule.ofLinearEquiv e
  { toLinearEquiv := e
    map_dashv' := fun x y ↦ by
      change e (DialgebraRing.dashv x y) = e (DialgebraRing.dashv (e.symm (e x)) (e.symm (e y)))
      simp
    map_vdash' := fun x y ↦ by
      change e (DialgebraRing.vdash x y) = e (DialgebraRing.vdash (e.symm (e x)) (e.symm (e y)))
      simp }

end LinearEquivTransport

/-! ### 2. Pullback of bilinear pairs and transport of annihilator extensions -/

namespace DialgebraModule

section ComapBilinearPair
variable {R : Type u} {A : Type v} {B : Type w} {V : Type*}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A]
variable [DialgebraRing B] [DialgebraModule R B] [AddCommGroup V] [Module R V]

/-- Pulls back a bilinear pair along a dialgebra equivalence `e : B ≃ A`. -/
def comapBilinearPair (e : DialgebraEquiv R B A) (θ : BilinearPair R A V) :
    BilinearPair R B V :=
  (LinearMap.compl₁₂ θ.1 (e : B →ₗ[R] A) (e : B →ₗ[R] A),
   LinearMap.compl₁₂ θ.2 (e : B →ₗ[R] A) (e : B →ₗ[R] A))

@[simp, grind =] theorem comapBilinearPair_apply_fst (e : DialgebraEquiv R B A)
    (θ : BilinearPair R A V) (x y : B) :
    (comapBilinearPair e θ).1 x y = θ.1 (e x) (e y) := rfl

@[simp, grind =] theorem comapBilinearPair_apply_snd (e : DialgebraEquiv R B A)
    (θ : BilinearPair R A V) (x y : B) :
    (comapBilinearPair e θ).2 x y = θ.2 (e x) (e y) := rfl

theorem comapBilinearPair_mem_cocycle (e : DialgebraEquiv R B A) (θ : BilinearPair R A V) :
    comapBilinearPair e θ ∈ cocycleSubmodule R B V ↔ θ ∈ cocycleSubmodule R A V := by
  simp only [mem_cocycleSubmodule_iff, comapBilinearPair_apply_fst, comapBilinearPair_apply_snd,
    e.map_dashv, e.map_vdash]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ h (e x) (e y) (e z)⟩
  simpa using h (e.symm x) (e.symm y) (e.symm z)

theorem annihilator_inf_cocycleAnnihilator_comapBilinearPair (e : DialgebraEquiv R B A)
    (θ : BilinearPair R A V) :
    annihilator R B ⊓ cocycleAnnihilator (comapBilinearPair e θ) =
      (annihilator R A ⊓ cocycleAnnihilator θ).comap (e : B →ₗ[R] A) := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, mem_annihilator_iff,
    mem_cocycleAnnihilator_iff, comapBilinearPair_apply_fst, comapBilinearPair_apply_snd]
  refine ⟨fun ⟨ha, hc⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨ha, hc⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · have h := ha (e.symm y)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [e.map_dashv] using congrArg e h.1
    · simpa [e.map_dashv] using congrArg e h.2.1
    · simpa [e.map_vdash] using congrArg e h.2.2.1
    · simpa [e.map_vdash] using congrArg e h.2.2.2
  · simpa using hc (e.symm y)
  · have h := ha (e y)
    exact ⟨e.injective (by simpa [e.map_dashv] using h.1),
      e.injective (by simpa [e.map_dashv] using h.2.1),
      e.injective (by simpa [e.map_vdash] using h.2.2.1),
      e.injective (by simpa [e.map_vdash] using h.2.2.2)⟩
  · exact hc (e y)

end ComapBilinearPair

end DialgebraModule

namespace AnnihilatorExt

section Transport
variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {V₁ V₂ : Type*}
variable [CommRing R] [DialgebraRing A₁] [DialgebraModule R A₁]
variable [DialgebraRing A₂] [DialgebraModule R A₂]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- Equality of bilinear pairs induces a dialgebra equivalence of annihilator extensions. -/
def castEquiv {θ₁ θ₂ : DialgebraModule.BilinearPair R A₁ V₁} (h : θ₁ = θ₂) :
    DialgebraEquiv R (AnnihilatorExt θ₁) (AnnihilatorExt θ₂) :=
  h ▸ DialgebraEquiv.refl

/-- Postcomposition by `ψ : V₁ ≃ₗ[R] V₂` induces a dialgebra equivalence on
annihilator extensions. -/
def postcompEquiv (ψ : V₁ ≃ₗ[R] V₂) (θ : DialgebraModule.BilinearPair R A₁ V₁) :
    DialgebraEquiv R
      (AnnihilatorExt (DialgebraModule.postcompBilinearPair (ψ : V₁ →ₗ[R] V₂) θ))
      (AnnihilatorExt θ) where
  toFun p := mk p.fst (ψ.symm p.snd)
  invFun p := mk p.fst (ψ p.snd)
  left_inv p := ext rfl (by simp)
  right_inv p := ext rfl (by simp)
  map_add' p q := ext rfl (by simp)
  map_smul' r p := ext rfl (by simp)
  map_dashv' p q := ext rfl (by simp)
  map_vdash' p q := ext rfl (by simp)

/-- Transporting an annihilator extension along `(eA : A₁ ≃ A₂, ψ : V₁ ≃ V₂)` yields an
isomorphic annihilator extension. -/
def equivOfEquiv (eA : DialgebraEquiv R A₁ A₂) (ψ : V₁ ≃ₗ[R] V₂)
    (θ : DialgebraModule.BilinearPair R A₁ V₁) :
    DialgebraEquiv R
      (AnnihilatorExt (DialgebraModule.postcompBilinearPair (ψ : V₁ →ₗ[R] V₂)
        (DialgebraModule.comapBilinearPair eA.symm θ)))
      (AnnihilatorExt θ) where
  toFun p := mk (eA.symm p.fst) (ψ.symm p.snd)
  invFun p := mk (eA p.fst) (ψ p.snd)
  left_inv p := ext (by simp) (by simp)
  right_inv p := ext (by simp) (by simp)
  map_add' p q := ext (map_add eA.symm _ _) (map_add ψ.symm _ _)
  map_smul' r p := ext (map_smul eA.symm _ _) (map_smul ψ.symm _ _)
  map_dashv' p q := ext (by simp) (by simp)
  map_vdash' p q := ext (by simp) (by simp)

end Transport

/-! ### 3. Realization of nilpotent LSDAs (`\label{lem:dialgebra-every}`) -/

section Realization

private lemma exists_equiv_quotient_annihilator {K : Type u} {S : Type v} [Field K]
    [LeftSymmetricDialgebraRing S] [DialgebraModule K S] :
    ∃ θ : DialgebraModule.Cocycle2 K (S ⧸ DialgebraModule.annihilator K S)
        (DialgebraModule.annihilator K S),
      DialgebraModule.annihilator K (S ⧸ DialgebraModule.annihilator K S) ⊓
        DialgebraModule.cocycleAnnihilator θ.val = ⊥ ∧
      Nonempty (DialgebraEquiv K (AnnihilatorExt θ.val) S) := by
  let V := DialgebraModule.annihilator K S
  let A := S ⧸ V
  obtain ⟨σ, hσ⟩ := V.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr V.mkQ_surjective)
  have hσ_app : ∀ x : A, V.mkQ (σ x) = x := fun x ↦ LinearMap.congr_fun hσ x
  have hmem_d : ∀ x y : A,
      DialgebraRing.dashv (σ x) (σ y) - σ (DialgebraRing.dashv x y) ∈ V := fun x y ↦ by
    rw [← Submodule.Quotient.mk_eq_zero V]
    change V.mkQ (DialgebraRing.dashv (σ x) (σ y) - σ (DialgebraRing.dashv x y)) = 0
    rw [map_sub, ← Submodule.dialgebraMkQ_apply V, (Submodule.dialgebraMkQ V).map_dashv,
      Submodule.dialgebraMkQ_apply, Submodule.dialgebraMkQ_apply, hσ_app, hσ_app]
    rw [← Submodule.dialgebraMkQ_apply V, Submodule.dialgebraMkQ_apply, hσ_app, sub_self]
  have hmem_v : ∀ x y : A,
      DialgebraRing.vdash (σ x) (σ y) - σ (DialgebraRing.vdash x y) ∈ V := fun x y ↦ by
    rw [← Submodule.Quotient.mk_eq_zero V]
    change V.mkQ (DialgebraRing.vdash (σ x) (σ y) - σ (DialgebraRing.vdash x y)) = 0
    rw [map_sub, ← Submodule.dialgebraMkQ_apply V, (Submodule.dialgebraMkQ V).map_vdash,
      Submodule.dialgebraMkQ_apply, Submodule.dialgebraMkQ_apply, hσ_app, hσ_app]
    rw [← Submodule.dialgebraMkQ_apply V, Submodule.dialgebraMkQ_apply, hσ_app, sub_self]
  let θd : A →ₗ[K] A →ₗ[K] V := LinearMap.mk₂ K
    (fun x y ↦ ⟨DialgebraRing.dashv (σ x) (σ y) - σ (DialgebraRing.dashv x y), hmem_d x y⟩)
    (fun x₁ x₂ y ↦ Subtype.ext <| by
      simp only [map_add, DialgebraRing.add_dashv, Submodule.coe_add]
      abel)
    (fun r x y ↦ Subtype.ext <| by
      simp only [map_smul, DialgebraModule.smul_dashv, SetLike.val_smul, smul_sub])
    (fun x y₁ y₂ ↦ Subtype.ext <| by
      simp only [map_add, DialgebraRing.dashv_add, Submodule.coe_add]
      abel)
    (fun r x y ↦ Subtype.ext <| by
      simp only [map_smul, DialgebraModule.dashv_smul, SetLike.val_smul, smul_sub])
  let θv : A →ₗ[K] A →ₗ[K] V := LinearMap.mk₂ K
    (fun x y ↦ ⟨DialgebraRing.vdash (σ x) (σ y) - σ (DialgebraRing.vdash x y), hmem_v x y⟩)
    (fun x₁ x₂ y ↦ Subtype.ext <| by
      simp only [map_add, DialgebraRing.add_vdash, Submodule.coe_add]
      abel)
    (fun r x y ↦ Subtype.ext <| by
      simp only [map_smul, DialgebraModule.smul_vdash, SetLike.val_smul, smul_sub])
    (fun x y₁ y₂ ↦ Subtype.ext <| by
      simp only [map_add, DialgebraRing.vdash_add, Submodule.coe_add]
      abel)
    (fun r x y ↦ Subtype.ext <| by
      simp only [map_smul, DialgebraModule.vdash_smul, SetLike.val_smul, smul_sub])
  let θ : DialgebraModule.BilinearPair K A V := (θd, θv)
  have hmem_s : ∀ s : S, s - σ (V.mkQ s) ∈ V := fun s ↦ by
    rw [← Submodule.Quotient.mk_eq_zero V]
    change V.mkQ (s - σ (V.mkQ s)) = 0
    rw [map_sub, hσ_app, sub_self]
  let Φ : DialgebraEquiv K (AnnihilatorExt θ) S :=
    { toFun := fun p ↦ σ p.fst + p.snd.1
      invFun := fun s ↦ mk (V.mkQ s) ⟨s - σ (V.mkQ s), hmem_s s⟩
      left_inv := fun p ↦ by
        have hv : V.mkQ p.snd.1 = 0 := (Submodule.Quotient.mk_eq_zero V).mpr p.snd.2
        refine ext ?_ (Subtype.ext ?_)
        · change V.mkQ (σ p.fst + p.snd.1) = p.fst
          rw [map_add, hσ_app, hv, add_zero]
        · change σ p.fst + p.snd.1 - σ (V.mkQ (σ p.fst + p.snd.1)) = p.snd.1
          rw [map_add, hσ_app, hv, add_zero]; abel
      right_inv := fun s ↦ by simp
      map_add' := fun p q ↦ by
        simp only [fst_add, snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun r p ↦ by simp [map_smul, smul_add]
      map_dashv' := fun p q ↦ by
        have hp := DialgebraModule.mem_annihilator_iff.mp p.snd.2
        have hq := DialgebraModule.mem_annihilator_iff.mp q.snd.2
        simp only [fst_dashv, snd_dashv, DialgebraRing.add_dashv, DialgebraRing.dashv_add,
          (hp (σ q.fst)).1, (hp q.snd.1).1, (hq (σ p.fst)).2.1, add_zero]
        change σ (DialgebraRing.dashv p.fst q.fst) +
            (DialgebraRing.dashv (σ p.fst) (σ q.fst) - σ (DialgebraRing.dashv p.fst q.fst)) =
          DialgebraRing.dashv (σ p.fst) (σ q.fst)
        abel
      map_vdash' := fun p q ↦ by
        have hp := DialgebraModule.mem_annihilator_iff.mp p.snd.2
        have hq := DialgebraModule.mem_annihilator_iff.mp q.snd.2
        simp only [fst_vdash, snd_vdash, DialgebraRing.add_vdash, DialgebraRing.vdash_add,
          (hp (σ q.fst)).2.2.1, (hp q.snd.1).2.2.1, (hq (σ p.fst)).2.2.2, add_zero]
        change σ (DialgebraRing.vdash p.fst q.fst) +
            (DialgebraRing.vdash (σ p.fst) (σ q.fst) - σ (DialgebraRing.vdash p.fst q.fst)) =
          DialgebraRing.vdash (σ p.fst) (σ q.fst)
        abel }
  have hcoc : θ ∈ DialgebraModule.cocycleSubmodule K A V := by
    rw [← leftSymmetric_annihilatorExt_iff]
    intro x y z
    refine ⟨Φ.injective ?_, Φ.injective ?_, Φ.injective ?_, Φ.injective ?_⟩
    · change Φ _ = Φ _
      simp only [Φ.map_dashv, Φ.map_vdash]
      exact LeftSymmetricDialgebraRing.dashv_dashv_eq_dashv_vdash (Φ x) (Φ y) (Φ z)
    · change Φ _ = Φ _
      simp only [Φ.map_dashv, Φ.map_vdash]
      exact LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash (Φ x) (Φ y) (Φ z)
    · change Φ _ = Φ _
      have h := LeftSymmetricDialgebraRing.lsd_mixed (Φ x) (Φ y) (Φ z)
      simpa only [← Φ.map_dashv, ← Φ.map_vdash, ← map_sub] using h
    · change Φ _ = Φ _
      have h := LeftSymmetricDialgebraRing.lsd_vdash (Φ x) (Φ y) (Φ z)
      simpa only [← Φ.map_vdash, ← map_sub] using h
  have hann_eq : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hmem : mk x 0 ∈ DialgebraModule.annihilator K (AnnihilatorExt θ) :=
      mem_annihilator_iff.mpr hx
    have hΦ : Φ (mk x 0) ∈ V := (DialgebraModule.mem_annihilator_equiv_iff Φ (mk x 0)).mpr hmem
    have h0 : σ x ∈ V := by rwa [show σ x = Φ (mk x 0) from (add_zero (σ x)).symm]
    have hq : V.mkQ (σ x) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr h0
    rw [hσ_app] at hq
    exact (Submodule.mem_bot K).mpr hq
  exact ⟨DialgebraModule.Cocycle2.mk θ hcoc, hann_eq, ⟨Φ⟩⟩

/-- Realization of a nilpotent LSDA `S` with nonzero annihilator `V` as an annihilator extension
of `A = S ⧸ V` (`\label{lem:dialgebra-every}`). -/
theorem exists_equiv_of_isNilpotent {K : Type u} {S : Type v} [Field K]
    [LeftSymmetricDialgebraRing S] [DialgebraModule K S]
    (h : DialgebraModule.IsNilpotent K S) (_hann : DialgebraModule.annihilator K S ≠ ⊥) :
    DialgebraModule.IsNilpotent K (S ⧸ DialgebraModule.annihilator K S) ∧
      ∃ θ : DialgebraModule.Cocycle2 K (S ⧸ DialgebraModule.annihilator K S)
          (DialgebraModule.annihilator K S),
        DialgebraModule.annihilator K (S ⧸ DialgebraModule.annihilator K S) ⊓
          DialgebraModule.cocycleAnnihilator θ.val = ⊥ ∧
        Nonempty (DialgebraEquiv K (AnnihilatorExt θ.val) S) :=
  ⟨DialgebraModule.isNilpotent_quotient K S (DialgebraModule.annihilator K S) h,
    exists_equiv_quotient_annihilator⟩

/-- Realization of a nilpotent LSDA `S` with `s`-dimensional annihilator as an annihilator
extension of `S ⧸ annihilator K S` by `Fin s → K`. -/
theorem exists_equiv_fin_of_isNilpotent {K : Type u} {S : Type v} [Field K]
    [LeftSymmetricDialgebraRing S] [DialgebraModule K S] {s : ℕ}
    [Module.Finite K (DialgebraModule.annihilator K S)]
    (hs : Module.finrank K (DialgebraModule.annihilator K S) = s) :
    ∃ θ : DialgebraModule.Cocycle2 K (S ⧸ DialgebraModule.annihilator K S) (Fin s → K),
      DialgebraModule.annihilator K (S ⧸ DialgebraModule.annihilator K S) ⊓
        DialgebraModule.cocycleAnnihilator θ.val = ⊥ ∧
      Nonempty (DialgebraEquiv K (AnnihilatorExt θ.val) S) := by
  obtain ⟨θ₀, hθ₀, ⟨Φ⟩⟩ := exists_equiv_quotient_annihilator (K := K) (S := S)
  let ψ : DialgebraModule.annihilator K S ≃ₗ[K] (Fin s → K) :=
    ((Module.finBasis K (DialgebraModule.annihilator K S)).reindex (finCongr hs)).equivFun
  let θ : DialgebraModule.Cocycle2 K (S ⧸ DialgebraModule.annihilator K S) (Fin s → K) :=
    DialgebraModule.Cocycle2.mk
      (DialgebraModule.postcompBilinearPair (ψ : DialgebraModule.annihilator K S →ₗ[K] Fin s → K)
        θ₀.val)
      (DialgebraModule.postcompBilinearPair_mem_cocycle _ θ₀.mem)
  have hθ : DialgebraModule.annihilator K (S ⧸ DialgebraModule.annihilator K S) ⊓
      DialgebraModule.cocycleAnnihilator θ.val = ⊥ := by
    rw [← hθ₀]; ext x
    simp only [Submodule.mem_inf, DialgebraModule.mem_cocycleAnnihilator_iff,
      DialgebraModule.Cocycle2.val_mk, DialgebraModule.postcompBilinearPair_apply_fst,
      DialgebraModule.postcompBilinearPair_apply_snd, θ]
    refine ⟨fun ⟨ha, hc⟩ ↦ ⟨ha, fun y ↦ ?_⟩, fun ⟨ha, hc⟩ ↦ ⟨ha, fun y ↦ ?_⟩⟩
    · rcases hc y with ⟨h1, h2, h3, h4⟩
      exact ⟨ψ.injective (by simpa using h1), ψ.injective (by simpa using h2),
        ψ.injective (by simpa using h3), ψ.injective (by simpa using h4)⟩
    · rcases hc y with ⟨h1, h2, h3, h4⟩
      simp [h1, h2, h3, h4]
  exact ⟨θ, hθ, ⟨(postcompEquiv ψ θ₀.val).trans Φ⟩⟩

end Realization

end AnnihilatorExt

/-! ### 4. Coordinate decomposition of `Fin s → R` cocycles -/

namespace DialgebraModule

section CoordCocycle
variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- The `i`-th coordinate `2`-cocycle of `θ : Cocycle2 R A (Fin s → R)`. -/
def coordCocycle {s : ℕ} (θ : Cocycle2 R A (Fin s → R)) (i : Fin s) : Cocycle2 R A R :=
  Cocycle2.mk (postcompBilinearPair (LinearMap.proj i : (Fin s → R) →ₗ[R] R) θ.val)
    (postcompBilinearPair_mem_cocycle (LinearMap.proj i) θ.mem)

@[simp] theorem coordCocycle_val {s : ℕ} (θ : Cocycle2 R A (Fin s → R)) (i : Fin s) :
    (coordCocycle θ i).val =
      postcompBilinearPair (LinearMap.proj i : (Fin s → R) →ₗ[R] R) θ.val := rfl

@[simp, grind =] theorem coordCocycle_apply_fst {s : ℕ} (θ : Cocycle2 R A (Fin s → R))
    (i : Fin s) (x y : A) :
    (coordCocycle θ i).val.1 x y = θ.val.1 x y i := rfl

@[simp, grind =] theorem coordCocycle_apply_snd {s : ℕ} (θ : Cocycle2 R A (Fin s → R))
    (i : Fin s) (x y : A) :
    (coordCocycle θ i).val.2 x y = θ.val.2 x y i := rfl

/-- Packages a family `η : Fin s → BilinearPair R A R` into `BilinearPair R A (Fin s → R)`. -/
def piBilinearPair {s : ℕ} (η : Fin s → BilinearPair R A R) : BilinearPair R A (Fin s → R) :=
  (LinearMap.mk₂ R (fun x y i ↦ (η i).1 x y)
    (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp),
   LinearMap.mk₂ R (fun x y i ↦ (η i).2 x y)
    (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp))

@[simp, grind =] theorem piBilinearPair_apply_fst {s : ℕ} (η : Fin s → BilinearPair R A R)
    (x y : A) (i : Fin s) : (piBilinearPair η).1 x y i = (η i).1 x y := rfl

@[simp, grind =] theorem piBilinearPair_apply_snd {s : ℕ} (η : Fin s → BilinearPair R A R)
    (x y : A) (i : Fin s) : (piBilinearPair η).2 x y i = (η i).2 x y := rfl

/-- Packages a family `η : Fin s → Cocycle2 R A R` into `Cocycle2 R A (Fin s → R)`. -/
def piCocycle {s : ℕ} (η : Fin s → Cocycle2 R A R) : Cocycle2 R A (Fin s → R) :=
  Cocycle2.mk (piBilinearPair fun i ↦ (η i).val) <| by
    rw [mem_cocycleSubmodule_iff]; intro x y z
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact ((mem_cocycleSubmodule_iff.mp (η i).mem) x y z).1
    · exact ((mem_cocycleSubmodule_iff.mp (η i).mem) x y z).2.1
    · exact ((mem_cocycleSubmodule_iff.mp (η i).mem) x y z).2.2.1
    · exact ((mem_cocycleSubmodule_iff.mp (η i).mem) x y z).2.2.2

@[simp] theorem coordCocycle_piCocycle {s : ℕ} (η : Fin s → Cocycle2 R A R) (i : Fin s) :
    coordCocycle (piCocycle η) i = η i :=
  Cocycle2.ext (Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl))

@[simp] theorem piCocycle_coordCocycle {s : ℕ} (θ : Cocycle2 R A (Fin s → R)) :
    piCocycle (coordCocycle θ) = θ :=
  Cocycle2.ext (Prod.ext (LinearMap.ext₂ fun _ _ ↦ funext fun _ ↦ rfl)
    (LinearMap.ext₂ fun _ _ ↦ funext fun _ ↦ rfl))

end CoordCocycle

section CoordSpan
variable {R : Type u} {A : Type v} [CommRing R] [LeftSymmetricDialgebraRing A] [DialgebraModule R A]

/-- The submodule `W_θ ≤ H2 R A R` spanned by the coordinate cohomology classes of `θ`. -/
def coordSpan {s : ℕ} (θ : Cocycle2 R A (Fin s → R)) : Submodule R (H2 R A R) :=
  Submodule.span R (Set.range (fun i ↦ H2.mk R A R (coordCocycle θ i)))

theorem coordSpan_def {s : ℕ} (θ : Cocycle2 R A (Fin s → R)) :
    coordSpan θ = Submodule.span R (Set.range (fun i ↦ H2.mk R A R (coordCocycle θ i))) := rfl

/-- The annihilator `Ann(A) ∩ Ann(θ)` coincides with `Ann(A) ∩ Ann(W_θ)`. -/
theorem annihilator_inf_cocycleAnnihilator_eq_subspaceAnnihilator {s : ℕ}
    (θ : Cocycle2 R A (Fin s → R)) :
    annihilator R A ⊓ cocycleAnnihilator θ.val = subspaceAnnihilator (coordSpan θ) := by
  rw [coordSpan_def, subspaceAnnihilator_span_eq]
  congr 1; ext x
  simp only [Submodule.mem_iInf, mem_cocycleAnnihilator_iff, coordCocycle_apply_fst,
    coordCocycle_apply_snd]
  refine ⟨fun h i y ↦ ?_, fun h y ↦ ?_⟩
  · rcases h y with ⟨h1, h2, h3, h4⟩
    exact ⟨congrFun h1 i, congrFun h2 i, congrFun h3 i, congrFun h4 i⟩
  · exact ⟨funext fun i ↦ (h i y).1, funext fun i ↦ (h i y).2.1,
      funext fun i ↦ (h i y).2.2.1, funext fun i ↦ (h i y).2.2.2⟩

end CoordSpan

end DialgebraModule

/-! ### 5. Splitness and isomorphism criteria (`\label{lem:dialgebra-iso}`) -/

namespace AnnihilatorExt

section SplitnessCriterion
variable {K : Type u} {A : Type v} [Field K] [LeftSymmetricDialgebraRing A]
variable [DialgebraModule K A]

private lemma linearProj_span_singleton {V : Type*} [AddCommGroup V] [Module K V]
    {v₀ : V} (hv₀ : v₀ ≠ 0) (V' : Submodule K V) (hcomp : IsCompl V' (Submodule.span K {v₀})) :
    ∃ ξ : V →ₗ[K] K, ξ v₀ = 1 ∧ ∀ v ∈ V', ξ v = 0 := by
  let e : Submodule.span K {v₀} ≃ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K V v₀ hv₀).symm
  let ξ : V →ₗ[K] K :=
    (e : Submodule.span K {v₀} →ₗ[K] K).comp (Submodule.projectionOnto _ V' hcomp.symm)
  refine ⟨ξ, ?_, fun v hv ↦ ?_⟩
  · have h1 : Submodule.projectionOnto (Submodule.span K {v₀}) V' hcomp.symm v₀ =
        ⟨v₀, Submodule.mem_span_singleton_self v₀⟩ :=
      Submodule.projectionOnto_apply_left hcomp.symm ⟨v₀, Submodule.mem_span_singleton_self v₀⟩
    change e (Submodule.projectionOnto (Submodule.span K {v₀}) V' hcomp.symm v₀) = 1
    rw [h1]
    exact (LinearEquiv.symm_apply_eq _).mpr
      (LinearEquiv.toSpanNonzeroSingleton_one K V v₀ hv₀).symm
  · change e (Submodule.projectionOnto (Submodule.span K {v₀}) V' hcomp.symm v) = 0
    rw [Submodule.projectionOnto_apply_of_mem_right hcomp.symm hv, map_zero]

private lemma cocycle2_finset_sum_val_fst {R : Type*} {B : Type*} [CommRing R] [DialgebraRing B]
    [DialgebraModule R B] {ι : Type*} (s : Finset ι)
    (f : ι → DialgebraModule.Cocycle2 R B R) (x y : B) :
    (∑ i ∈ s, f i).val.1 x y = ∑ i ∈ s, (f i).val.1 x y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp [ih]

private lemma cocycle2_finset_sum_val_snd {R : Type*} {B : Type*} [CommRing R] [DialgebraRing B]
    [DialgebraModule R B] {ι : Type*} (s : Finset ι)
    (f : ι → DialgebraModule.Cocycle2 R B R) (x y : B) :
    (∑ i ∈ s, f i).val.2 x y = ∑ i ∈ s, (f i).val.2 x y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp [ih]

/-- Splitness criterion (`\label{lem:dialgebra-iso}`(i)): when `Ann(A) ∩ Ann(θ) = 0`,
`AnnihilatorExt θ` is split iff the coordinate cohomology classes are linearly dependent. -/
theorem isSplit_iff_not_linearIndependent {s : ℕ}
    (θ : DialgebraModule.Cocycle2 K A (Fin s → K))
    (hθ : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ.val = ⊥) :
    DialgebraModule.IsSplit K (AnnihilatorExt θ.val) ↔
      ¬ LinearIndependent K
        (fun i : Fin s ↦ DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ i)) := by
  have hann : DialgebraModule.annihilator K (AnnihilatorExt θ.val) =
      LinearMap.range (inrHom (θ := θ.val)) := annihilator_eq_range_inr hθ
  refine ⟨fun hsplit ↦ ?_, fun hdep ↦ ?_⟩
  · rcases hsplit with ⟨S', e, he0, heann, hSid, hcompS⟩
    rw [hann, LinearMap.mem_range] at heann
    obtain ⟨v₀, rfl⟩ := heann
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ he0 (ext rfl h0)
    let V' : Submodule K (Fin s → K) := S'.comap (inrHom (θ := θ.val))
    have hcompV : IsCompl V' (Submodule.span K {v₀}) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨eq_bot_iff.mpr fun v hv ↦ ?_, eq_top_iff.mpr fun v _ ↦ ?_⟩
      · rcases Submodule.mem_inf.mp hv with ⟨hv1, hv2⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv2
        have hin : t • inrHom (θ := θ.val) v₀ ∈ S' ⊓ Submodule.span K {inrHom (θ := θ.val) v₀} :=
          Submodule.mem_inf.mpr ⟨by simpa [V', Submodule.mem_comap] using hv1,
            Submodule.mem_span_singleton.mpr ⟨t, rfl⟩⟩
        rw [hcompS.disjoint.eq_bot, Submodule.mem_bot, smul_eq_zero] at hin
        rcases hin with rfl | hin
        · simp
        · exact False.elim (he0 hin)
      · have hm : inrHom (θ := θ.val) v ∈ S' ⊔ Submodule.span K {inrHom (θ := θ.val) v₀} := by
          rw [hcompS.codisjoint.eq_top]; trivial
        obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp hm
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hbfst : b.fst = 0 := by
          have h1 := congrArg fst hbw
          simpa using h1
        have hbsnd : inrHom (θ := θ.val) b.snd = b := ext hbfst.symm rfl
        have hbV : b.snd ∈ V' := by simpa [V', Submodule.mem_comap, hbsnd] using hb
        have hv_eq : v = b.snd + t • v₀ := by
          have h2 := congrArg snd hbw
          simpa using h2.symm
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hbV)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
    obtain ⟨ξ, hξv₀, hξV'⟩ := linearProj_span_singleton hv₀ V' hcompV
    obtain ⟨η, hηe, hηS'⟩ := linearProj_span_singleton he0 S' hcompS
    let μ : A →ₗ[K] K :=
      { toFun := fun x ↦ -η (mk x 0)
        map_add' := fun x y ↦ by
          have h0 : mk (x + y) 0 = (mk x 0 + mk y 0 : AnnihilatorExt θ.val) := ext rfl (by simp)
          rw [h0, map_add, neg_add]
        map_smul' := fun r x ↦ by
          have h0 : mk (r • x) 0 = r • (mk x 0 : AnnihilatorExt θ.val) := ext rfl (by simp)
          rw [h0, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_neg] }
    have hbS' : ∀ x : A, mk x (μ x • v₀) ∈ S' := fun x ↦ by
      have hm : mk x 0 ∈ S' ⊔ Submodule.span K {inrHom (θ := θ.val) v₀} := by
        rw [hcompS.codisjoint.eq_top]; trivial
      obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp hm
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hηx : η (mk x 0) = t := by
        rw [← hbw, map_add, hηS' b hb, zero_add, map_smul, smul_eq_mul, hηe, mul_one]
      have hμt : μ x = -t := by simp [μ, hηx]
      have hbeq : b = mk x (μ x • v₀) := by
        apply eq_sub_of_add_eq at hbw
        rw [hbw]; refine ext (by simp) ?_
        simp [hμt, sub_eq_add_neg]
      rwa [← hbeq]
    have hξd : ∀ x y : A, ξ (θ.val.1 x y) = μ (DialgebraRing.dashv x y) := fun x y ↦ by
      have hd : DialgebraRing.dashv (mk x (μ x • v₀) : AnnihilatorExt θ.val)
          (mk y (μ y • v₀)) ∈ S' :=
        Submodule.IsDialgebraSubalgebra.dashv_mem (hbS' x) (hbS' y)
      have hdiff : mk (DialgebraRing.dashv x y) (θ.val.1 x y) -
          mk (DialgebraRing.dashv x y) (μ (DialgebraRing.dashv x y) • v₀) ∈ S' :=
        S'.sub_mem hd (hbS' (DialgebraRing.dashv x y))
      have hdiff_eq : mk (DialgebraRing.dashv x y) (θ.val.1 x y) -
          mk (DialgebraRing.dashv x y) (μ (DialgebraRing.dashv x y) • v₀) =
          inrHom (θ := θ.val) (θ.val.1 x y - μ (DialgebraRing.dashv x y) • v₀) :=
        ext (by simp) rfl
      rw [hdiff_eq] at hdiff
      have h0 := hξV' _ hdiff
      rw [map_sub, map_smul, smul_eq_mul, hξv₀, mul_one, sub_eq_zero] at h0
      exact h0
    have hξv : ∀ x y : A, ξ (θ.val.2 x y) = μ (DialgebraRing.vdash x y) := fun x y ↦ by
      have hv : DialgebraRing.vdash (mk x (μ x • v₀) : AnnihilatorExt θ.val)
          (mk y (μ y • v₀)) ∈ S' :=
        Submodule.IsDialgebraSubalgebra.vdash_mem (hbS' x) (hbS' y)
      have hdiff : mk (DialgebraRing.vdash x y) (θ.val.2 x y) -
          mk (DialgebraRing.vdash x y) (μ (DialgebraRing.vdash x y) • v₀) ∈ S' :=
        S'.sub_mem hv (hbS' (DialgebraRing.vdash x y))
      have hdiff_eq : mk (DialgebraRing.vdash x y) (θ.val.2 x y) -
          mk (DialgebraRing.vdash x y) (μ (DialgebraRing.vdash x y) • v₀) =
          inrHom (θ := θ.val) (θ.val.2 x y - μ (DialgebraRing.vdash x y) • v₀) :=
        ext (by simp) rfl
      rw [hdiff_eq] at hdiff
      have h0 := hξV' _ hdiff
      rw [map_sub, map_smul, smul_eq_mul, hξv₀, mul_one, sub_eq_zero] at h0
      exact h0
    let c : Fin s → K := fun i ↦ ξ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro h0
      have hv0_eq : v₀ = ∑ i : Fin s, v₀ i • Pi.single i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : ξ v₀ = 0 := by
        rw [hv0_eq, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, show ξ (Pi.single i 1) = c i from rfl, h0]
        simp
      rw [hξv₀] at h1; exact one_ne_zero h1
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    have hcob : DialgebraModule.coboundaryMap K A K μ =
        (∑ i : Fin s, c i • DialgebraModule.coordCocycle θ i).val := by
      refine Prod.ext (LinearMap.ext₂ fun x y ↦ ?_) (LinearMap.ext₂ fun x y ↦ ?_)
      · have hxy : θ.val.1 x y = ∑ i : Fin s, θ.val.1 x y i • Pi.single i (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        calc
          (DialgebraModule.coboundaryMap K A K μ).1 x y = μ (DialgebraRing.dashv x y) := rfl
          _ = ξ (θ.val.1 x y) := (hξd x y).symm
          _ = ∑ i : Fin s, θ.val.1 x y i * c i := by
            conv_lhs => rw [hxy, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          _ = ∑ i : Fin s, c i * θ.val.1 x y i :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = (∑ i : Fin s, c i • DialgebraModule.coordCocycle θ i).val.1 x y := by
            rw [cocycle2_finset_sum_val_fst]
            refine Finset.sum_congr rfl fun _ _ ↦ rfl
      · have hxy : θ.val.2 x y = ∑ i : Fin s, θ.val.2 x y i • Pi.single i (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        calc
          (DialgebraModule.coboundaryMap K A K μ).2 x y = μ (DialgebraRing.vdash x y) := rfl
          _ = ξ (θ.val.2 x y) := (hξv x y).symm
          _ = ∑ i : Fin s, θ.val.2 x y i * c i := by
            conv_lhs => rw [hxy, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          _ = ∑ i : Fin s, c i * θ.val.2 x y i :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = (∑ i : Fin s, c i • DialgebraModule.coordCocycle θ i).val.2 x y := by
            rw [cocycle2_finset_sum_val_snd]
            refine Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨c, ?_, i₀, hi₀⟩
    simp_rw [← map_smul, ← map_sum]
    exact DialgebraModule.H2.mk_eq_zero_iff.mpr ⟨μ, hcob⟩
  · rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
    have hsum' : DialgebraModule.H2.mk K A K (∑ i : Fin s, c i • DialgebraModule.coordCocycle θ i) =
        0 := by simpa [map_sum, map_smul] using hsum
    obtain ⟨μ, hμ⟩ := DialgebraModule.H2.mk_eq_zero_iff.mp hsum'
    let ξ : (Fin s → K) →ₗ[K] K := ∑ i : Fin s, c i • LinearMap.proj i
    have hξd : ∀ x y : A, ξ (θ.val.1 x y) = μ (DialgebraRing.dashv x y) := fun x y ↦ by
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.fst hμ) x) y
      rw [DialgebraModule.coboundaryMap_apply_fst, cocycle2_finset_sum_val_fst] at h1
      simpa [ξ] using h1.symm
    have hξv : ∀ x y : A, ξ (θ.val.2 x y) = μ (DialgebraRing.vdash x y) := fun x y ↦ by
      have h2 := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.snd hμ) x) y
      rw [DialgebraModule.coboundaryMap_apply_snd, cocycle2_finset_sum_val_snd] at h2
      simpa [ξ] using h2.symm
    let v₀ : Fin s → K := Pi.single i₀ (c i₀)⁻¹
    have hξv₀ : ξ v₀ = 1 := by
      simp [ξ, v₀, Pi.single_apply, mul_inv_cancel₀ hi₀]
    let e : AnnihilatorExt θ.val := mk 0 v₀
    have he0 : e ≠ 0 := fun h0 ↦ by
      have h1 : v₀ = 0 := congrArg snd h0
      have h2 := congrArg ξ h1
      rw [hξv₀, map_zero] at h2
      exact one_ne_zero h2
    have heann : e ∈ DialgebraModule.annihilator K (AnnihilatorExt θ.val) := by
      rw [hann]; exact ⟨v₀, rfl⟩
    let S' : Submodule K (AnnihilatorExt θ.val) :=
      { carrier := {p : AnnihilatorExt θ.val | ξ p.snd = μ p.fst}
        add_mem' := fun {p q} hp hq ↦ by
          change ξ (p + q).snd = μ (p + q).fst
          change ξ p.snd = μ p.fst at hp
          change ξ q.snd = μ q.fst at hq
          rw [snd_add, map_add, fst_add, map_add, hp, hq]
        zero_mem' := by change ξ 0 = μ 0; simp
        smul_mem' := fun r {p} hp ↦ by
          change ξ (r • p.snd) = μ (r • p.fst)
          rw [map_smul, map_smul, hp] }
    have hSid : S'.IsDialgebraIdeal :=
      { dashv_mem_left' := fun {_ q} _ ↦ by
          change ξ (θ.val.1 _ q.fst) = μ (DialgebraRing.dashv _ q.fst); exact hξd _ _
        dashv_mem_right' := fun {p _} _ ↦ by
          change ξ (θ.val.1 p.fst _) = μ (DialgebraRing.dashv p.fst _); exact hξd _ _
        vdash_mem_left' := fun {_ q} _ ↦ by
          change ξ (θ.val.2 _ q.fst) = μ (DialgebraRing.vdash _ q.fst); exact hξv _ _
        vdash_mem_right' := fun {p _} _ ↦ by
          change ξ (θ.val.2 p.fst _) = μ (DialgebraRing.vdash p.fst _); exact hξv _ _ }
    have hcomp : IsCompl S' (Submodule.span K {e}) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨eq_bot_iff.mpr fun p hp ↦ ?_, eq_top_iff.mpr fun p _ ↦ ?_⟩
      · rcases Submodule.mem_inf.mp hp with ⟨hpS, hpe⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hpe
        have ht : ξ (t • v₀) = μ 0 := by
          change ξ (t • e).snd = μ (t • e).fst at hpS
          simpa [e] using hpS
        rw [map_smul, smul_eq_mul, hξv₀, mul_one, map_zero] at ht
        rw [ht, zero_smul]; exact (Submodule.mem_bot K).mpr rfl
      · let t : K := ξ p.snd - μ p.fst
        have hpS : p - t • e ∈ S' := by
          change ξ (p.snd - t • v₀) = μ (p.fst - t • 0)
          rw [map_sub, map_smul, smul_eq_mul, hξv₀, mul_one, smul_zero, sub_zero]
          simp [t]
        rw [← sub_add_cancel p (t • e)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hpS)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
    exact ⟨S', e, he0, heann, hSid, hcomp⟩

end SplitnessCriterion

section IsoCriterion
variable {K : Type u} {A : Type v} [Field K] [LeftSymmetricDialgebraRing A]
variable [DialgebraModule K A]

private lemma coordSpan_map_actH2_le_of_rel {s : ℕ}
    (θ θ' : DialgebraModule.Cocycle2 K A (Fin s → K))
    (φ : DialgebraAut K A) (ψ : (Fin s → K) ≃ₗ[K] (Fin s → K))
    (μ : A →ₗ[K] (Fin s → K))
    (hrel_d : ∀ x y : A,
      θ'.val.1 (φ x) (φ y) = ψ (θ.val.1 x y) + μ (DialgebraRing.dashv x y))
    (hrel_v : ∀ x y : A,
      θ'.val.2 (φ x) (φ y) = ψ (θ.val.2 x y) + μ (DialgebraRing.vdash x y)) :
    (DialgebraModule.coordSpan θ').map
      (DialgebraModule.actH2 (V := K) φ :
        DialgebraModule.H2 K A K →ₗ[K] DialgebraModule.H2 K A K) ≤
      DialgebraModule.coordSpan θ := by
  rw [DialgebraModule.coordSpan_def, Submodule.map_span, Submodule.span_le]
  rintro c ⟨d, ⟨i, rfl⟩, rfl⟩
  let M : Fin s → K := fun j ↦ ψ (Pi.single j 1) i
  have hψ_coord : ∀ v : Fin s → K, ψ v i = ∑ j : Fin s, M j * v j := fun v ↦ by
    have hv : v = ∑ j : Fin s, v j • Pi.single j (1 : K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, M, mul_comm]
  let μᵢ : A →ₗ[K] K := (LinearMap.proj i).comp μ
  have hcob : DialgebraModule.coboundaryMap K A K μᵢ =
      DialgebraModule.actBilinearPair φ (DialgebraModule.coordCocycle θ' i).val -
        (∑ j : Fin s, M j • DialgebraModule.coordCocycle θ j).val := by
    refine Prod.ext (LinearMap.ext₂ fun x y ↦ ?_) (LinearMap.ext₂ fun x y ↦ ?_)
    · change μ (DialgebraRing.dashv x y) i =
        θ'.val.1 (φ x) (φ y) i -
          (∑ j : Fin s, M j • DialgebraModule.coordCocycle θ j).val.1 x y
      rw [hrel_d, Pi.add_apply, hψ_coord, cocycle2_finset_sum_val_fst]
      simp [smul_eq_mul]
    · change μ (DialgebraRing.vdash x y) i =
        θ'.val.2 (φ x) (φ y) i -
          (∑ j : Fin s, M j • DialgebraModule.coordCocycle θ j).val.2 x y
      rw [hrel_v, Pi.add_apply, hψ_coord, cocycle2_finset_sum_val_snd]
      simp [smul_eq_mul]
  have heq : DialgebraModule.actH2 (V := K) φ
      (DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ' i)) =
      ∑ j : Fin s, M j • DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ j) := by
    rw [DialgebraModule.actH2_mk]
    simp_rw [← map_smul, ← map_sum]
    exact DialgebraModule.H2.mk_eq_iff.mpr ⟨μᵢ, hcob⟩
  change DialgebraModule.actH2 (V := K) φ
      (DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ' i)) ∈
    DialgebraModule.coordSpan θ
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Isomorphism criterion for non-split annihilator extensions (`\label{lem:dialgebra-iso}`(ii)). -/
theorem equiv_iff_exists_aut_map_coordSpan {s : ℕ}
    (θ θ' : DialgebraModule.Cocycle2 K A (Fin s → K))
    (hθ : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ.val = ⊥)
    (hθ' : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ'.val = ⊥)
    (hns : ¬ DialgebraModule.IsSplit K (AnnihilatorExt θ.val))
    (hns' : ¬ DialgebraModule.IsSplit K (AnnihilatorExt θ'.val)) :
    Nonempty (DialgebraEquiv K (AnnihilatorExt θ.val) (AnnihilatorExt θ'.val)) ↔
      ∃ φ : DialgebraAut K A,
        (DialgebraModule.coordSpan θ).map
          (DialgebraModule.actH2 (V := K) φ :
            DialgebraModule.H2 K A K →ₗ[K] DialgebraModule.H2 K A K) =
          DialgebraModule.coordSpan θ' := by
  have hann1 : DialgebraModule.annihilator K (AnnihilatorExt θ.val) =
      LinearMap.range (inrHom (θ := θ.val)) := annihilator_eq_range_inr hθ
  have hann2 : DialgebraModule.annihilator K (AnnihilatorExt θ'.val) =
      LinearMap.range (inrHom (θ := θ'.val)) := annihilator_eq_range_inr hθ'
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨φ, hmap⟩ ↦ ?_⟩
  · have hfst_zero : ∀ v : Fin s → K, (Φ (mk 0 v)).fst = 0 := fun v ↦ by
      have hm : Φ (mk 0 v) ∈ DialgebraModule.annihilator K (AnnihilatorExt θ'.val) := by
        rw [← DialgebraModule.annihilator_equiv_map Φ]
        exact ⟨mk 0 v, by rw [hann1]; exact ⟨v, rfl⟩, rfl⟩
      rw [hann2, LinearMap.mem_range] at hm
      obtain ⟨w, hw⟩ := hm
      simpa using (congrArg fst hw).symm
    have hfst_zero_symm : ∀ v : Fin s → K, (Φ.symm (mk 0 v)).fst = 0 := fun v ↦ by
      have hm : Φ.symm (mk 0 v) ∈ DialgebraModule.annihilator K (AnnihilatorExt θ.val) := by
        rw [← DialgebraModule.annihilator_equiv_map Φ.symm]
        exact ⟨mk 0 v, by rw [hann2]; exact ⟨v, rfl⟩, rfl⟩
      rw [hann1, LinearMap.mem_range] at hm
      obtain ⟨w, hw⟩ := hm
      simpa using (congrArg fst hw).symm
    let ψ : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
      { toFun := fun v ↦ (Φ (mk 0 v)).snd
        invFun := fun v ↦ (Φ.symm (mk 0 v)).snd
        left_inv := fun v ↦ by
          have h0 : mk 0 (Φ (mk 0 v)).snd = Φ (mk 0 v) := ext (hfst_zero v).symm rfl
          change (Φ.symm (mk 0 (Φ (mk 0 v)).snd)).snd = v
          rw [h0, Φ.symm_apply_apply]; rfl
        right_inv := fun v ↦ by
          have h0 : mk 0 (Φ.symm (mk 0 v)).snd = Φ.symm (mk 0 v) :=
            ext (hfst_zero_symm v).symm rfl
          change (Φ (mk 0 (Φ.symm (mk 0 v)).snd)).snd = v
          rw [h0, Φ.apply_symm_apply]; rfl
        map_add' := fun u v ↦ by
          have h0 : mk 0 (u + v) = (mk 0 u + mk 0 v : AnnihilatorExt θ.val) :=
            ext (add_zero 0).symm rfl
          rw [h0, map_add, snd_add]
        map_smul' := fun r v ↦ by
          have h0 : mk 0 (r • v) = r • (mk 0 v : AnnihilatorExt θ.val) :=
            ext (smul_zero r).symm rfl
          rw [h0, map_smul, snd_smul]; rfl }
    have hΦ_mk0 : ∀ v : Fin s → K, Φ (mk 0 v) = mk 0 (ψ v) := fun v ↦ ext (hfst_zero v) rfl
    have hΦ_symm_mk0 : ∀ v : Fin s → K, Φ.symm (mk 0 v) = mk 0 (ψ.symm v) := fun v ↦
      ext (hfst_zero_symm v) rfl
    let φ₀ : DialgebraAut K A :=
      { toFun := fun x ↦ (Φ (mk x 0)).fst
        invFun := fun x ↦ (Φ.symm (mk x 0)).fst
        left_inv := fun x ↦ by
          have h1 : Φ (mk x 0) = mk (Φ (mk x 0)).fst 0 + mk 0 (Φ (mk x 0)).snd :=
            ext (add_zero _).symm (zero_add _).symm
          have h2 := congrArg Φ.symm h1
          rw [Φ.symm_apply_apply, map_add, hΦ_symm_mk0] at h2
          simpa using (congrArg fst h2).symm
        right_inv := fun x ↦ by
          have h1 : Φ.symm (mk x 0) = mk (Φ.symm (mk x 0)).fst 0 + mk 0 (Φ.symm (mk x 0)).snd :=
            ext (add_zero _).symm (zero_add _).symm
          have h2 := congrArg Φ h1
          rw [Φ.apply_symm_apply, map_add, hΦ_mk0] at h2
          simpa using (congrArg fst h2).symm
        map_add' := fun x y ↦ by
          have h0 : mk (x + y) 0 = (mk x 0 + mk y 0 : AnnihilatorExt θ.val) :=
            ext rfl (add_zero 0).symm
          rw [h0, map_add, fst_add]
        map_smul' := fun r x ↦ by
          have h0 : mk (r • x) 0 = r • (mk x 0 : AnnihilatorExt θ.val) :=
            ext rfl (smul_zero r).symm
          rw [h0, map_smul, fst_smul]; rfl
        map_dashv' := fun x y ↦ by
          have h0 : mk (DialgebraRing.dashv x y) 0 =
              DialgebraRing.dashv (mk x 0 : AnnihilatorExt θ.val) (mk y 0) -
                mk 0 (θ.val.1 x y) := ext (sub_zero _).symm (sub_self _).symm
          rw [h0, map_sub, Φ.map_dashv, hΦ_mk0, fst_sub, fst_dashv, mk_fst, sub_zero]
        map_vdash' := fun x y ↦ by
          have h0 : mk (DialgebraRing.vdash x y) 0 =
              DialgebraRing.vdash (mk x 0 : AnnihilatorExt θ.val) (mk y 0) -
                mk 0 (θ.val.2 x y) := ext (sub_zero _).symm (sub_self _).symm
          rw [h0, map_sub, Φ.map_vdash, hΦ_mk0, fst_sub, fst_vdash, mk_fst, sub_zero] }
    let μtilde : A →ₗ[K] (Fin s → K) :=
      { toFun := fun x ↦ (Φ (mk x 0)).snd
        map_add' := fun x y ↦ by
          have h0 : mk (x + y) 0 = (mk x 0 + mk y 0 : AnnihilatorExt θ.val) :=
            ext rfl (add_zero 0).symm
          rw [h0, map_add, snd_add]
        map_smul' := fun r x ↦ by
          have h0 : mk (r • x) 0 = r • (mk x 0 : AnnihilatorExt θ.val) :=
            ext rfl (smul_zero r).symm
          rw [h0, map_smul, snd_smul]; rfl }
    let μtilde' : A →ₗ[K] (Fin s → K) :=
      { toFun := fun x ↦ (Φ.symm (mk x 0)).snd
        map_add' := fun x y ↦ by
          have h0 : mk (x + y) 0 = (mk x 0 + mk y 0 : AnnihilatorExt θ'.val) :=
            ext rfl (add_zero 0).symm
          rw [h0, map_add, snd_add]
        map_smul' := fun r x ↦ by
          have h0 : mk (r • x) 0 = r • (mk x 0 : AnnihilatorExt θ'.val) :=
            ext rfl (smul_zero r).symm
          rw [h0, map_smul, snd_smul]; rfl }
    have hrel_d : ∀ x y : A,
        θ'.val.1 (φ₀ x) (φ₀ y) = ψ (θ.val.1 x y) + μtilde (DialgebraRing.dashv x y) := fun x y ↦ by
      have hprod := congrArg snd (Φ.map_dashv (mk x 0) (mk y 0))
      have hdecomp : (mk (DialgebraRing.dashv x y) (θ.val.1 x y) : AnnihilatorExt θ.val) =
          mk (DialgebraRing.dashv x y) 0 + mk 0 (θ.val.1 x y) :=
        ext (add_zero _).symm (zero_add _).symm
      rw [dashv_mk, hdecomp, map_add, snd_add, hΦ_mk0, mk_snd, snd_dashv] at hprod
      exact hprod.symm.trans (add_comm _ _)
    have hrel_v : ∀ x y : A,
        θ'.val.2 (φ₀ x) (φ₀ y) = ψ (θ.val.2 x y) + μtilde (DialgebraRing.vdash x y) := fun x y ↦ by
      have hprod := congrArg snd (Φ.map_vdash (mk x 0) (mk y 0))
      have hdecomp : (mk (DialgebraRing.vdash x y) (θ.val.2 x y) : AnnihilatorExt θ.val) =
          mk (DialgebraRing.vdash x y) 0 + mk 0 (θ.val.2 x y) :=
        ext (add_zero _).symm (zero_add _).symm
      rw [vdash_mk, hdecomp, map_add, snd_add, hΦ_mk0, mk_snd, snd_vdash] at hprod
      exact hprod.symm.trans (add_comm _ _)
    have hrel_d' : ∀ x y : A,
        θ.val.1 (φ₀.symm x) (φ₀.symm y) =
          ψ.symm (θ'.val.1 x y) + μtilde' (DialgebraRing.dashv x y) := fun x y ↦ by
      have hprod := congrArg snd (Φ.symm.map_dashv (mk x 0) (mk y 0))
      have hdecomp : (mk (DialgebraRing.dashv x y) (θ'.val.1 x y) : AnnihilatorExt θ'.val) =
          mk (DialgebraRing.dashv x y) 0 + mk 0 (θ'.val.1 x y) :=
        ext (add_zero _).symm (zero_add _).symm
      rw [dashv_mk, hdecomp, map_add, snd_add, hΦ_symm_mk0, mk_snd, snd_dashv] at hprod
      exact hprod.symm.trans (add_comm _ _)
    have hrel_v' : ∀ x y : A,
        θ.val.2 (φ₀.symm x) (φ₀.symm y) =
          ψ.symm (θ'.val.2 x y) + μtilde' (DialgebraRing.vdash x y) := fun x y ↦ by
      have hprod := congrArg snd (Φ.symm.map_vdash (mk x 0) (mk y 0))
      have hdecomp : (mk (DialgebraRing.vdash x y) (θ'.val.2 x y) : AnnihilatorExt θ'.val) =
          mk (DialgebraRing.vdash x y) 0 + mk 0 (θ'.val.2 x y) :=
        ext (add_zero _).symm (zero_add _).symm
      rw [vdash_mk, hdecomp, map_add, snd_add, hΦ_symm_mk0, mk_snd, snd_vdash] at hprod
      exact hprod.symm.trans (add_comm _ _)
    have hle1 := coordSpan_map_actH2_le_of_rel θ θ' φ₀ ψ μtilde hrel_d hrel_v
    have hle2 := coordSpan_map_actH2_le_of_rel θ' θ φ₀.symm ψ.symm μtilde' hrel_d' hrel_v'
    refine ⟨φ₀.symm, le_antisymm hle2 fun c hc ↦ ?_⟩
    have hc' : DialgebraModule.actH2 (V := K) φ₀ c ∈ DialgebraModule.coordSpan θ :=
      hle1 (Submodule.mem_map_of_mem hc)
    have hcomp : DialgebraModule.actH2 (V := K) φ₀.symm
        (DialgebraModule.actH2 (V := K) φ₀ c) = c := by
      rw [← DialgebraModule.actH2_symm]
      exact (DialgebraModule.actH2 (V := K) φ₀).symm_apply_apply c
    rw [← hcomp]
    exact Submodule.mem_map_of_mem hc'
  · have hli : LinearIndependent K
        (fun i : Fin s ↦ DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ i)) := by
      by_contra hdep
      exact hns ((isSplit_iff_not_linearIndependent θ hθ).mpr hdep)
    have hli' : LinearIndependent K
        (fun i : Fin s ↦ DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ' i)) := by
      by_contra hdep
      exact hns' ((isSplit_iff_not_linearIndependent θ' hθ').mpr hdep)
    let b : Module.Basis (Fin s) K (DialgebraModule.coordSpan θ) := Module.Basis.span hli
    let b' : Module.Basis (Fin s) K (DialgebraModule.coordSpan θ') := Module.Basis.span hli'
    let E : DialgebraModule.coordSpan θ ≃ₗ[K] DialgebraModule.coordSpan θ' :=
      ((DialgebraModule.actH2 (V := K) φ).submoduleMap (DialgebraModule.coordSpan θ)).trans
        (LinearEquiv.ofEq _ _ hmap)
    have hE_apply : ∀ c : DialgebraModule.coordSpan θ,
        (E c : DialgebraModule.H2 K A K) = DialgebraModule.actH2 (V := K) φ c.1 := fun _ ↦ rfl
    let C : Fin s → Fin s → K := fun i j ↦ b.repr (E.symm (b' i)) j
    let D : Fin s → Fin s → K := fun j k ↦ b'.repr (E (b j)) k
    have hCD : ∀ i k : Fin s, (∑ j : Fin s, C i j * D j k) = if i = k then 1 else 0 := fun i k ↦ by
      have h1 : b' i = E (E.symm (b' i)) := (E.apply_symm_apply (b' i)).symm
      have h2 : E.symm (b' i) = ∑ j : Fin s, C i j • b j := (b.sum_repr (E.symm (b' i))).symm
      have h3 : ∀ j, E (b j) = ∑ k : Fin s, D j k • b' k := fun j ↦ (b'.sum_repr (E (b j))).symm
      have h4 : b' i = ∑ k : Fin s, (∑ j : Fin s, C i j * D j k) • b' k := by
        conv_lhs => rw [h1, h2, map_sum]
        simp_rw [map_smul, h3, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_smul]
      have h5 := congrArg (fun x ↦ b'.repr x k) h4
      simpa [b'.repr_self, Finsupp.single_apply, eq_comm] using h5
    have hDC : ∀ j l : Fin s, (∑ i : Fin s, D j i * C i l) = if j = l then 1 else 0 := fun j l ↦ by
      have h1 : b j = E.symm (E (b j)) := (E.symm_apply_apply (b j)).symm
      have h2 : E (b j) = ∑ i : Fin s, D j i • b' i := (b'.sum_repr (E (b j))).symm
      have h3 : ∀ i, E.symm (b' i) = ∑ l : Fin s, C i l • b l :=
        fun i ↦ (b.sum_repr (E.symm (b' i))).symm
      have h4 : b j = ∑ l : Fin s, (∑ i : Fin s, D j i * C i l) • b l := by
        conv_lhs => rw [h1, h2, map_sum]
        simp_rw [map_smul, h3, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_smul]
      have h5 := congrArg (fun x ↦ b.repr x l) h4
      simpa [b.repr_self, Finsupp.single_apply, eq_comm] using h5
    let ψ : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
      { toFun := fun v i ↦ ∑ j : Fin s, C i j * v j
        invFun := fun w j ↦ ∑ i : Fin s, D j i * w i
        left_inv := fun v ↦ funext fun l ↦ by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp [← Finset.sum_mul, hDC]
        right_inv := fun w ↦ funext fun k ↦ by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, hCD, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
        map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ funext fun i ↦ by simp [Finset.mul_sum, mul_left_comm] }
    let η : DialgebraModule.Cocycle2 K A (Fin s → K) :=
      DialgebraModule.Cocycle2.mk
        (DialgebraModule.postcompBilinearPair (ψ : (Fin s → K) →ₗ[K] (Fin s → K))
          (DialgebraModule.comapBilinearPair φ θ.val))
        (DialgebraModule.postcompBilinearPair_mem_cocycle _
          ((DialgebraModule.comapBilinearPair_mem_cocycle φ θ.val).mpr θ.mem))
    have hcoord_eq : ∀ i : Fin s,
        DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle η i) =
          DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ' i) := fun i ↦ by
      have h1 : (E (E.symm (b' i)) : DialgebraModule.H2 K A K) =
          (b' i : DialgebraModule.H2 K A K) :=
        congrArg Subtype.val (E.apply_symm_apply (b' i))
      have h2 : E.symm (b' i) = ∑ j : Fin s, C i j • b j := (b.sum_repr (E.symm (b' i))).symm
      have hb_val : ∀ j : Fin s, (b j : DialgebraModule.H2 K A K) =
          DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ j) :=
        fun j ↦ Module.Basis.coe_span_apply (hli := hli) j
      have hb'_val : (b' i : DialgebraModule.H2 K A K) =
          DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ' i) :=
        Module.Basis.coe_span_apply (hli := hli') i
      rw [h2, map_sum] at h1
      simp only [map_smul, Submodule.coe_sum, SetLike.val_smul, hE_apply, hb_val, hb'_val] at h1
      have h3 : (∑ j : Fin s, C i j • DialgebraModule.actH2 (V := K) φ
            (DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ j))) =
          DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle η i) := by
        have hsum : (∑ j : Fin s, C i j • DialgebraModule.actH2 (V := K) φ
              (DialgebraModule.H2.mk K A K (DialgebraModule.coordCocycle θ j))) =
            DialgebraModule.H2.mk K A K
              (∑ j : Fin s, C i j • DialgebraModule.Cocycle2.mk
                (DialgebraModule.actBilinearPair φ (DialgebraModule.coordCocycle θ j).val)
                ((DialgebraModule.actBilinearPair_mem_cocycle φ _).mpr
                  (DialgebraModule.coordCocycle θ j).mem)) := by
          simp_rw [DialgebraModule.actH2_mk, ← map_smul, ← map_sum]
        rw [hsum]; congr 1
        refine DialgebraModule.Cocycle2.ext (Prod.ext (LinearMap.ext₂ fun x y ↦ ?_)
          (LinearMap.ext₂ fun x y ↦ ?_))
        · rw [cocycle2_finset_sum_val_fst]
          simp [ψ, η, smul_eq_mul]
        · rw [cocycle2_finset_sum_val_snd]
          simp [ψ, η, smul_eq_mul]
      exact h3.symm.trans h1
    choose μᵢ hμᵢ using fun i ↦ DialgebraModule.H2.mk_eq_iff.mp (hcoord_eq i)
    let μ : A →ₗ[K] (Fin s → K) :=
      { toFun := fun x i ↦ μᵢ i x
        map_add' := fun x y ↦ funext fun i ↦ map_add (μᵢ i) x y
        map_smul' := fun r x ↦ funext fun i ↦ map_smul (μᵢ i) r x }
    have hcob : η.val = θ'.val + DialgebraModule.coboundaryMap K A (Fin s → K) μ := by
      refine Prod.ext (LinearMap.ext₂ fun x y ↦ funext fun i ↦ ?_)
        (LinearMap.ext₂ fun x y ↦ funext fun i ↦ ?_)
      · have h1 := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.fst (hμᵢ i)) x) y
        simp only [LinearMap.sub_apply, Prod.fst_sub, DialgebraModule.coordCocycle_apply_fst,
          DialgebraModule.coboundaryMap_apply_fst] at h1
        change η.val.1 x y i = θ'.val.1 x y i + μᵢ i (DialgebraRing.dashv x y)
        exact (sub_eq_iff_eq_add'.mp h1.symm)
      · have h2 := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.snd (hμᵢ i)) x) y
        simp only [LinearMap.sub_apply, Prod.snd_sub, DialgebraModule.coordCocycle_apply_snd,
          DialgebraModule.coboundaryMap_apply_snd] at h2
        change η.val.2 x y i = θ'.val.2 x y i + μᵢ i (DialgebraRing.vdash x y)
        exact (sub_eq_iff_eq_add'.mp h2.symm)
    let Φ₁ : DialgebraEquiv K (AnnihilatorExt θ.val) (AnnihilatorExt η.val) :=
      (equivOfEquiv φ.symm ψ θ.val).symm
    let Φ₂ : DialgebraEquiv K (AnnihilatorExt η.val) (AnnihilatorExt θ'.val) :=
      (castEquiv hcob).trans (shearEquiv θ'.val μ)
    exact ⟨Φ₁.trans Φ₂⟩

end IsoCriterion

/-! ### 6. Nilpotency, annihilator, and quotient properties of extensions -/

section NilpotentQuotient
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]

/-- Every annihilator extension of a nilpotent dialgebra is nilpotent. -/
theorem isNilpotent_of_isNilpotent {θ : DialgebraModule.BilinearPair R A V}
    (hA : DialgebraModule.IsNilpotent R A) :
    DialgebraModule.IsNilpotent R (AnnihilatorExt θ) := by
  obtain ⟨t, ht, hbot⟩ := hA
  refine ⟨2 * t, by omega, ?_⟩
  have hfst : ∀ k : ℕ, t ≤ k → ∀ p ∈ DialgebraModule.power R (AnnihilatorExt θ) k,
      p.fst = 0 := fun k hk p hp ↦ by
    have hm : p.fst ∈ (DialgebraModule.power R (AnnihilatorExt θ) k).map
        (fstHom (θ := θ) : AnnihilatorExt θ →ₗ[R] A) := ⟨p, hp, rfl⟩
    rw [DialgebraModule.power_hom_map_of_surjective fstHom fstHom_surjective k] at hm
    exact (Submodule.mem_bot R).mp
      (hbot ▸ DialgebraModule.power_antitone R A ht hk hm)
  rw [DialgebraModule.power_eq_iSup R (AnnihilatorExt θ) (by omega)]
  refine le_bot_iff.mp (iSup₂_le fun i hi ↦ ?_)
  simp only [Finset.mem_Icc] at hi
  refine sup_le (DialgebraModule.submoduleMulDashv_le_iff.mpr fun p hp q hq ↦ ?_)
    (DialgebraModule.submoduleMulVdash_le_iff.mpr fun p hp q hq ↦ ?_)
  · rcases le_or_gt t i with hti | hti
    · have hp0 := hfst i hti p hp
      exact (Submodule.mem_bot R).mpr (ext (by simp [hp0]) (by simp [hp0]))
    · have hq0 := hfst (2 * t - i) (by omega) q hq
      exact (Submodule.mem_bot R).mpr (ext (by simp [hq0]) (by simp [hq0]))
  · rcases le_or_gt t i with hti | hti
    · have hp0 := hfst i hti p hp
      exact (Submodule.mem_bot R).mpr (ext (by simp [hp0]) (by simp [hp0]))
    · have hq0 := hfst (2 * t - i) (by omega) q hq
      exact (Submodule.mem_bot R).mpr (ext (by simp [hq0]) (by simp [hq0]))

end NilpotentQuotient

section QuotientAndFinrank
variable {K : Type u} {A : Type v} [Field K] [DialgebraRing A] [DialgebraModule K A]

/-- When `Ann(A) ∩ Ann(θ) = 0`, the annihilator of `AnnihilatorExt θ` has dimension `s`. -/
theorem finrank_annihilator_eq {s : ℕ} (θ : DialgebraModule.BilinearPair K A (Fin s → K))
    (hθ : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ = ⊥) :
    Module.finrank K (DialgebraModule.annihilator K (AnnihilatorExt θ)) = s := by
  rw [annihilator_eq_range_inr hθ]
  have e : (Fin s → K) ≃ₗ[K] LinearMap.range (inrHom (θ := θ)) :=
    LinearEquiv.ofInjective (inrHom (θ := θ)) inrHom_injective
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Dimension formula `dim(AnnihilatorExt θ) = dim(A) + s`. -/
theorem finrank_eq {s : ℕ} [Module.Finite K A]
    (θ : DialgebraModule.BilinearPair K A (Fin s → K)) :
    Module.finrank K (AnnihilatorExt θ) = Module.finrank K A + s := by
  rw [(toProdLinearEquiv (θ := θ)).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Canonical dialgebra equivalence `(AnnihilatorExt θ) ⧸ annihilator K (AnnihilatorExt θ) ≃ A`
when `Ann(A) ∩ Ann(θ) = 0`. -/
noncomputable def quotientAnnihilatorEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (θ : DialgebraModule.BilinearPair K A V)
    (hθ : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ = ⊥) :
    DialgebraEquiv K (AnnihilatorExt θ ⧸ DialgebraModule.annihilator K (AnnihilatorExt θ)) A :=
  DialgebraHom.quotEquivOfEqKer fstHom fstHom_surjective
    (DialgebraModule.annihilator K (AnnihilatorExt θ)) <| by
    rw [annihilator_eq_range_inr hθ]
    ext p
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ rfl, fun hp ↦ ⟨p.snd, ext hp.symm rfl⟩⟩

/-- Existence form of `quotientAnnihilatorEquiv`. -/
theorem quotient_annihilator_equiv {V : Type*} [AddCommGroup V] [Module K V]
    (θ : DialgebraModule.BilinearPair K A V)
    (hθ : DialgebraModule.annihilator K A ⊓ DialgebraModule.cocycleAnnihilator θ = ⊥) :
    Nonempty (DialgebraEquiv K
      (AnnihilatorExt θ ⧸ DialgebraModule.annihilator K (AnnihilatorExt θ)) A) :=
  ⟨quotientAnnihilatorEquiv θ hθ⟩

end QuotientAndFinrank

end AnnihilatorExt

end
