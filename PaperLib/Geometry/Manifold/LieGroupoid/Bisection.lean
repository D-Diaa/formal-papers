module

public import PaperLib.Geometry.Manifold.LieGroupoid.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Bisections, Groupoid Actions, and Infinitesimal Lie Algebroid Actions

This module develops bisections of Lie groupoids, smooth left actions of Lie groupoids on fibered
manifolds, conjugation actions on isotropy groupoids, and smooth actions of Lie algebroids along
smooth anchor maps, following Mackenzie (2005) and Bos (2007):

1. `LieGroupoid.Bisection`: smooth sections `σ : C^∞⟮IM, M; IG, G⟯` satisfying `src ∘ σ = id`
   whose target map `tgt ∘ σ` is a diffeomorphism `M ≃ₘ^∞ M`, together with left translation
   `leftTrans σ : G ≃ₘ^∞ G` (`g ↦ mul (σ (tgt g)) g`), right translation
   `rightTrans σ : G ≃ₘ^∞ G` (`g ↦ mul g (σ ((tgtEquiv σ).symm (src g)))`), and the bisection
   group structure (`instGroupBisection`).
2. `LieGroupoid.Action`: smooth left actions `θ : G × M → N` (restricted to `src g = J n`) of a Lie
   groupoid `G ⇉ M` along a smooth map `J : N → M`, together with the canonical conjugation action
   on the isotropy locus `I_G`.
3. `LieAlgebroidAction`: smooth actions `θ : Γ(A) →ₗ[ℝ] 𝔛(N)` of a `TauCeti.LieAlgebroid` along a
   smooth map `J : N → M` satisfying `C^∞(M)`-pullback linearity, Lie bracket preservation, and
   `J`-relatedness `T J (θ X) = ρ(X)`.

## Main declarations

* `LieGroupoid.Bisection`: smooth bisections of a Lie groupoid `G ⇉ M`.
* `LieGroupoid.Bisection.leftTrans`, `LieGroupoid.Bisection.rightTrans`: left and right bisection
  diffeomorphisms on `G`.
* `LieGroupoid.Bisection.instGroup`: group structure on smooth bisections.
* `LieGroupoid.Action`: smooth left actions of a Lie groupoid along `J : N → M`.
* `LieGroupoid.conj`: conjugation action `C(g)(g') = mul (mul g g') (inv g)` on isotropy elements.
* `LieAlgebroidAction`: smooth Lie algebroid action along `J : N → M`.
-/

public section

open Bundle Function Manifold VectorField
open scoped ContDiff LieGroup Manifold

universe u v w z

namespace LieGroupoid

section GroupoidPart

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  (LG : LieGroupoid IM IG M G)

section BisectionTheory

/-- A smooth bisection of a Lie groupoid `G ⇉ M`: a smooth map `σ : M → G` right inverse to
`src` (`src (σ x) = x`) whose target map `tgt ∘ σ` is a smooth diffeomorphism `M ≃ₘ^∞ M`. -/
@[ext]
structure Bisection where
  /-- The underlying smooth section `σ : M → G`. -/
  toContMDiffMap : C^∞⟮IM, M; IG, G⟯
  /-- Right-inverse property for the source map: `src (σ x) = x`. -/
  src_apply (x : M) : LG.src (toContMDiffMap x) = x
  /-- The target map `x ↦ tgt (σ x)` as a smooth diffeomorphism `M ≃ₘ^∞ M`. -/
  tgtEquiv : M ≃ₘ^∞⟮IM, IM⟯ M
  /-- Agreement of `tgtEquiv` with `tgt ∘ σ`. -/
  tgtEquiv_apply (x : M) : tgtEquiv x = LG.tgt (toContMDiffMap x)

attribute [simp] Bisection.src_apply Bisection.tgtEquiv_apply

namespace Bisection

variable {LG}

instance instCoeFun : CoeFun (LG.Bisection) (fun _ ↦ M → G) where
  coe σ := σ.toContMDiffMap

/-- Smoothness of a bisection `σ : M → G`. -/
theorem contMDiff (σ : LG.Bisection) : ContMDiff IM IG ∞ σ :=
  σ.toContMDiffMap.contMDiff

/-- Left translation `L_σ(g) = mul (σ (tgt g)) g` induced by a bisection `σ`. -/
@[expose] def leftTransFun (σ : LG.Bisection) (g : G) : G :=
  LG.mul (σ (LG.tgt g)) g

/-- Pointwise evaluation of `leftTransFun`. -/
theorem leftTransFun_apply (σ : LG.Bisection) (g : G) :
    σ.leftTransFun g = LG.mul (σ (LG.tgt g)) g := rfl

/-- Right translation `R_σ(g) = mul g (σ ((tgtEquiv σ).symm (src g)))` induced by `σ`. -/
@[expose] noncomputable def rightTransFun (σ : LG.Bisection) (g : G) : G :=
  LG.mul g (σ (σ.tgtEquiv.symm (LG.src g)))

/-- Pointwise evaluation of `rightTransFun`. -/
theorem rightTransFun_apply (σ : LG.Bisection) (g : G) :
    σ.rightTransFun g = LG.mul g (σ (σ.tgtEquiv.symm (LG.src g))) := rfl

/-- Left translation preserves source: `src (L_σ g) = src g`. -/
@[simp] theorem src_leftTransFun (σ : LG.Bisection) (g : G) :
    LG.src (σ.leftTransFun g) = LG.src g := by
  rw [leftTransFun_apply, LG.src_mul (σ.src_apply (LG.tgt g))]

/-- Left translation acts on targets via `tgtEquiv`: `tgt (L_σ g) = σ.tgtEquiv (tgt g)`. -/
@[simp] theorem tgt_leftTransFun (σ : LG.Bisection) (g : G) :
    LG.tgt (σ.leftTransFun g) = σ.tgtEquiv (LG.tgt g) := by
  rw [leftTransFun_apply, LG.tgt_mul (σ.src_apply (LG.tgt g)), σ.tgtEquiv_apply]

/-- Right translation acts on sources via `(tgtEquiv σ).symm`:
`src (R_σ g) = σ.tgtEquiv.symm (src g)`. -/
@[simp] theorem src_rightTransFun (σ : LG.Bisection) (g : G) :
    LG.src (σ.rightTransFun g) = σ.tgtEquiv.symm (LG.src g) := by
  have hc : LG.src g = LG.tgt (σ (σ.tgtEquiv.symm (LG.src g))) := by
    rw [← σ.tgtEquiv_apply, Diffeomorph.apply_symm_apply]
  rw [rightTransFun_apply, LG.src_mul hc, σ.src_apply]

/-- Right translation preserves target: `tgt (R_σ g) = tgt g`. -/
@[simp] theorem tgt_rightTransFun (σ : LG.Bisection) (g : G) :
    LG.tgt (σ.rightTransFun g) = LG.tgt g := by
  have hc : LG.src g = LG.tgt (σ (σ.tgtEquiv.symm (LG.src g))) := by
    rw [← σ.tgtEquiv_apply, Diffeomorph.apply_symm_apply]
  rw [rightTransFun_apply, LG.tgt_mul hc]

/-- Left translation `L_σ : G → G` is smooth. -/
theorem contMDiff_leftTransFun (σ : LG.Bisection) : ContMDiff IG IG ∞ σ.leftTransFun := by
  have hpair : ContMDiff IG (IG.prod IG) ∞ (fun g : G ↦ (σ (LG.tgt g), g)) :=
    (σ.contMDiff.comp LG.contMDiff_tgt).prodMk contMDiff_id
  exact LG.contMDiffOn_mul.comp_contMDiff hpair fun g ↦ σ.src_apply (LG.tgt g)

/-- Right translation `R_σ : G → G` is smooth. -/
theorem contMDiff_rightTransFun (σ : LG.Bisection) : ContMDiff IG IG ∞ σ.rightTransFun := by
  have hpair : ContMDiff IG (IG.prod IG) ∞
      (fun g : G ↦ (g, σ (σ.tgtEquiv.symm (LG.src g)))) :=
    contMDiff_id.prodMk (σ.contMDiff.comp (σ.tgtEquiv.symm.contMDiff.comp LG.contMDiff_src))
  exact LG.contMDiffOn_mul.comp_contMDiff hpair fun g ↦ by
    change LG.src g = LG.tgt (σ.toContMDiffMap (σ.tgtEquiv.symm (LG.src g)))
    rw [← σ.tgtEquiv_apply, Diffeomorph.apply_symm_apply]

/-- The unit bisection `x ↦ unit x`. -/
@[expose] noncomputable def unitSection (LG : LieGroupoid IM IG M G) : LG.Bisection where
  toContMDiffMap := ⟨LG.unit, LG.contMDiff_unit⟩
  src_apply := LG.src_unit
  tgtEquiv := Diffeomorph.refl IM M ∞
  tgtEquiv_apply x := (LG.tgt_unit x).symm

/-- Multiplication of bisections: `(σ₁ * σ₂)(x) = mul (σ₁ (tgt (σ₂ x))) (σ₂ x)`. -/
@[expose] noncomputable def mulSection (σ₁ σ₂ : LG.Bisection) : LG.Bisection where
  toContMDiffMap :=
    ⟨fun x ↦ LG.mul (σ₁ (LG.tgt (σ₂ x))) (σ₂ x),
      LG.contMDiffOn_mul.comp_contMDiff
        ((σ₁.contMDiff.comp (LG.contMDiff_tgt.comp σ₂.contMDiff)).prodMk σ₂.contMDiff)
        fun x ↦ σ₁.src_apply (LG.tgt (σ₂ x))⟩
  src_apply x := by
    change LG.src (LG.mul (σ₁ (LG.tgt (σ₂ x))) (σ₂ x)) = x
    rw [LG.src_mul (σ₁.src_apply (LG.tgt (σ₂ x))), σ₂.src_apply]
  tgtEquiv := σ₂.tgtEquiv.trans σ₁.tgtEquiv
  tgtEquiv_apply x := by
    change σ₁.tgtEquiv (σ₂.tgtEquiv x) = LG.tgt (LG.mul (σ₁ (LG.tgt (σ₂ x))) (σ₂ x))
    rw [σ₁.tgtEquiv_apply, σ₂.tgtEquiv_apply,
      LG.tgt_mul (σ₁.src_apply (LG.tgt (σ₂ x)))]

/-- Inversion of bisections: `σ⁻¹(x) = inv (σ (σ.tgtEquiv.symm x))`. -/
@[expose] noncomputable def invSection (σ : LG.Bisection) : LG.Bisection where
  toContMDiffMap :=
    ⟨fun x ↦ LG.inv (σ (σ.tgtEquiv.symm x)),
      LG.contMDiff_inv.comp (σ.contMDiff.comp σ.tgtEquiv.symm.contMDiff)⟩
  src_apply x := by
    change LG.src (LG.inv (σ (σ.tgtEquiv.symm x))) = x
    rw [LG.src_inv, ← σ.tgtEquiv_apply, Diffeomorph.apply_symm_apply]
  tgtEquiv := σ.tgtEquiv.symm
  tgtEquiv_apply x := by
    change σ.tgtEquiv.symm x = LG.tgt (LG.inv (σ (σ.tgtEquiv.symm x)))
    rw [LG.tgt_inv, σ.src_apply]

noncomputable instance instGroup : Group LG.Bisection where
  mul := mulSection
  one := unitSection LG
  inv := invSection
  mul_assoc σ₁ σ₂ σ₃ := by
    refine Bisection.ext (ContMDiffMap.ext fun x ↦ ?_) (Diffeomorph.ext fun _ ↦ rfl)
    dsimp [HMul.hMul, Mul.mul, mulSection]
    rw [LG.tgt_mul (σ₂.src_apply _),
      LG.mul_assoc (σ₁.src_apply _) (σ₂.src_apply _)]
  one_mul σ := by
    refine Bisection.ext (ContMDiffMap.ext fun x ↦ ?_) (Diffeomorph.ext fun _ ↦ rfl)
    change LG.mul (LG.unit (LG.tgt (σ x))) (σ x) = σ x
    exact LG.mul_unit_left (σ x)
  mul_one σ := by
    refine Bisection.ext (ContMDiffMap.ext fun x ↦ ?_) (Diffeomorph.ext fun _ ↦ rfl)
    change LG.mul (σ (LG.tgt (LG.unit x))) (LG.unit x) = σ x
    rw [LG.tgt_unit]
    have hs : LG.src (σ x) = x := σ.src_apply x
    calc
      LG.mul (σ x) (LG.unit x) = LG.mul (σ x) (LG.unit (LG.src (σ x))) := by rw [hs]
      _ = σ x := LG.mul_unit_right (σ x)
  inv_mul_cancel σ := by
    refine Bisection.ext (ContMDiffMap.ext fun x ↦ ?_) (Diffeomorph.ext fun y ↦ ?_)
    · change LG.mul (LG.inv (σ (σ.tgtEquiv.symm (LG.tgt (σ x))))) (σ x) = LG.unit x
      rw [← σ.tgtEquiv_apply, Diffeomorph.symm_apply_apply, LG.mul_inv_left, σ.src_apply]
    · exact Diffeomorph.symm_apply_apply σ.tgtEquiv y

/-- Left translation is a group action of bisections on `G`:
`(σ₁ * σ₂).leftTransFun g = σ₁.leftTransFun (σ₂.leftTransFun g)`. -/
theorem leftTransFun_mul (σ₁ σ₂ : LG.Bisection) (g : G) :
    (σ₁ * σ₂).leftTransFun g = σ₁.leftTransFun (σ₂.leftTransFun g) := by
  change LG.mul (LG.mul (σ₁ (LG.tgt (σ₂ (LG.tgt g)))) (σ₂ (LG.tgt g))) g =
    LG.mul (σ₁ (LG.tgt (LG.mul (σ₂ (LG.tgt g)) g))) (LG.mul (σ₂ (LG.tgt g)) g)
  rw [LG.tgt_mul (σ₂.src_apply _), LG.mul_assoc (σ₁.src_apply _) (σ₂.src_apply _)]

/-- Left translation by the unit bisection is the identity on `G`. -/
@[simp] theorem leftTransFun_one (g : G) :
    (1 : LG.Bisection).leftTransFun g = g := by
  change LG.mul (LG.unit (LG.tgt g)) g = g
  exact LG.mul_unit_left g

/-- Left bisection translation as a smooth diffeomorphism `G ≃ₘ^∞ G`. -/
noncomputable def leftTrans (σ : LG.Bisection) : G ≃ₘ^∞⟮IG, IG⟯ G where
  toFun := σ.leftTransFun
  invFun := σ⁻¹.leftTransFun
  left_inv g := by rw [← leftTransFun_mul, inv_mul_cancel, leftTransFun_one]
  right_inv g := by rw [← leftTransFun_mul, mul_inv_cancel, leftTransFun_one]
  contMDiff_toFun := σ.contMDiff_leftTransFun
  contMDiff_invFun := σ⁻¹.contMDiff_leftTransFun

/-- Pointwise evaluation of `leftTrans`. -/
@[simp] theorem leftTrans_apply (σ : LG.Bisection) (g : G) :
    σ.leftTrans g = σ.leftTransFun g := by
  unfold leftTrans; rfl

/-- Left translation is a group action of bisections on `G`:
`(σ₁ * σ₂).leftTrans g = σ₁.leftTrans (σ₂.leftTrans g)`. -/
theorem leftTrans_mul (σ₁ σ₂ : LG.Bisection) (g : G) :
    (σ₁ * σ₂).leftTrans g = σ₁.leftTrans (σ₂.leftTrans g) := by
  simp only [leftTrans_apply]
  exact leftTransFun_mul σ₁ σ₂ g

/-- Right translation is a group anti-homomorphism on `G`:
`(σ₁ * σ₂).rightTransFun g = σ₂.rightTransFun (σ₁.rightTransFun g)`. -/
theorem rightTransFun_mul (σ₁ σ₂ : LG.Bisection) (g : G) :
    (σ₁ * σ₂).rightTransFun g = σ₂.rightTransFun (σ₁.rightTransFun g) := by
  have hsymm : (σ₁ * σ₂).tgtEquiv.symm (LG.src g) =
      σ₂.tgtEquiv.symm (σ₁.tgtEquiv.symm (LG.src g)) := rfl
  have hc1 : LG.src g = LG.tgt (σ₁ (σ₁.tgtEquiv.symm (LG.src g))) := by
    rw [← σ₁.tgtEquiv_apply, Diffeomorph.apply_symm_apply]
  have hc2 : LG.src (σ₁ (σ₁.tgtEquiv.symm (LG.src g))) =
      LG.tgt (σ₂ (σ₂.tgtEquiv.symm (σ₁.tgtEquiv.symm (LG.src g)))) := by
    rw [σ₁.src_apply, ← σ₂.tgtEquiv_apply, Diffeomorph.apply_symm_apply]
  change LG.mul g (LG.mul (σ₁ (LG.tgt (σ₂ ((σ₁ * σ₂).tgtEquiv.symm (LG.src g)))))
      (σ₂ ((σ₁ * σ₂).tgtEquiv.symm (LG.src g)))) =
    LG.mul (LG.mul g (σ₁ (σ₁.tgtEquiv.symm (LG.src g))))
      (σ₂ (σ₂.tgtEquiv.symm (LG.src (LG.mul g (σ₁ (σ₁.tgtEquiv.symm (LG.src g)))))))
  rw [hsymm, ← σ₂.tgtEquiv_apply, Diffeomorph.apply_symm_apply,
    LG.src_mul hc1, σ₁.src_apply, LG.mul_assoc hc1 hc2]

/-- Right translation by the unit bisection is the identity on `G`. -/
@[simp] theorem rightTransFun_one (g : G) :
    (1 : LG.Bisection).rightTransFun g = g := by
  change LG.mul g (LG.unit (LG.src g)) = g
  exact LG.mul_unit_right g

/-- Right bisection translation as a smooth diffeomorphism `G ≃ₘ^∞ G`. -/
noncomputable def rightTrans (σ : LG.Bisection) : G ≃ₘ^∞⟮IG, IG⟯ G where
  toFun := σ.rightTransFun
  invFun := σ⁻¹.rightTransFun
  left_inv g := by rw [← rightTransFun_mul, mul_inv_cancel, rightTransFun_one]
  right_inv g := by rw [← rightTransFun_mul, inv_mul_cancel, rightTransFun_one]
  contMDiff_toFun := σ.contMDiff_rightTransFun
  contMDiff_invFun := σ⁻¹.contMDiff_rightTransFun

/-- Pointwise evaluation of `rightTrans`. -/
@[simp] theorem rightTrans_apply (σ : LG.Bisection) (g : G) :
    σ.rightTrans g = σ.rightTransFun g := by
  unfold rightTrans; rfl

/-- Right translation is a group anti-homomorphism on `G`:
`(σ₁ * σ₂).rightTrans g = σ₂.rightTrans (σ₁.rightTrans g)`. -/
theorem rightTrans_mul (σ₁ σ₂ : LG.Bisection) (g : G) :
    (σ₁ * σ₂).rightTrans g = σ₂.rightTrans (σ₁.rightTrans g) := by
  simp only [rightTrans_apply]
  exact rightTransFun_mul σ₁ σ₂ g

end Bisection

end BisectionTheory

/-! ### Lie groupoid actions and conjugation -/

section Action

/-- A smooth left action of a Lie groupoid `G ⇉ M` on a smooth map `J : N → M`: a map
`act : G → N → N` smooth on the fiber product `{(g, n) ∈ G × N | src g = J n}` satisfying
`J (act g n) = tgt g`, `act (unit (J n)) n = n`, and `act g (act g' n) = act (mul g g') n`. -/
structure Action
    {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (J : N → M) where
  /-- The action map `(g, n) ↦ g · n`. -/
  act : G → N → N
  /-- Smoothness on the fibered domain `{(g, n) | src g = J n}`. -/
  contMDiffOn_act :
    ContMDiffOn (IG.prod IN) IN ∞ (fun p : G × N ↦ act p.1 p.2) {p : G × N | LG.src p.1 = J p.2}
  /-- Moment compatibility: `J (g · n) = tgt g` when `src g = J n`. -/
  moment_act {g : G} {n : N} (hgn : LG.src g = J n) : J (act g n) = LG.tgt g
  /-- Unit action: `1_{J(n)} · n = n`. -/
  unit_act (n : N) : act (LG.unit (J n)) n = n
  /-- Associativity of the groupoid action: `g · (g' · n) = (g * g') · n`. -/
  mul_act {g g' : G} {n : N} (hgg' : LG.src g = LG.tgt g') (hg'n : LG.src g' = J n) :
    act g (act g' n) = act (LG.mul g g') n

/-- Conjugation action `C(g)(g') = mul (mul g g') (inv g)` of `g ∈ G` on `g' ∈ I_G`. -/
@[expose] def conj (g g' : G) : G := LG.mul (LG.mul g g') (LG.inv g)

/-- Pointwise evaluation of `LieGroupoid.conj`. -/
theorem conj_apply (g g' : G) :
    LG.conj g g' = LG.mul (LG.mul g g') (LG.inv g) := rfl

/-- Conjugation preserves the isotropy locus `I_G` when `src g = tgt g' = src g'`. -/
theorem conj_mem_isotropySet {g g' : G} (hg' : g' ∈ LG.isotropySet) (hgg' : LG.src g = LG.tgt g') :
    LG.conj g g' ∈ LG.isotropySet := by
  have h1 : LG.src (LG.mul g g') = LG.tgt (LG.inv g) := by
    rw [LG.src_mul hgg', hg', ← hgg', LG.tgt_inv]
  rw [mem_isotropySet_iff, conj, LG.src_mul h1, LG.tgt_mul h1, LG.tgt_mul hgg', LG.src_inv]

/-- Source of `conj g g'` equals `tgt g`. -/
@[simp] theorem src_conj {g g' : G} (hg' : g' ∈ LG.isotropySet) (hgg' : LG.src g = LG.tgt g') :
    LG.src (LG.conj g g') = LG.tgt g := by
  have h1 : LG.src (LG.mul g g') = LG.tgt (LG.inv g) := by
    rw [LG.src_mul hgg', hg', ← hgg', LG.tgt_inv]
  rw [conj, LG.src_mul h1, LG.src_inv]

/-- Target of `conj g g'` equals `tgt g`. -/
@[simp] theorem tgt_conj {g g' : G} (hg' : g' ∈ LG.isotropySet) (hgg' : LG.src g = LG.tgt g') :
    LG.tgt (LG.conj g g') = LG.tgt g := by
  rw [← LG.src_conj hg' hgg']
  exact (LG.conj_mem_isotropySet hg' hgg').symm

/-- Conjugation by a unit arrow acts trivially on isotropy arrows. -/
@[simp] theorem conj_unit {g' : G} (hg' : g' ∈ LG.isotropySet) :
    LG.conj (LG.unit (LG.src g')) g' = g' := by
  rw [conj, LG.inv_unit, hg', LG.mul_unit_left, ← hg', LG.mul_unit_right]

/-- Conjugation respects groupoid multiplication: `C(g)(C(g')(h)) = C(mul g g')(h)`. -/
theorem conj_mul {g g' h : G} (hh : h ∈ LG.isotropySet)
    (hgg' : LG.src g = LG.tgt g') (hg'h : LG.src g' = LG.tgt h) :
    LG.conj g (LG.conj g' h) = LG.conj (LG.mul g g') h := by
  have hc1 : LG.src (LG.mul g' h) = LG.tgt (LG.inv g') := by
    rw [LG.src_mul hg'h, hh, ← hg'h, LG.tgt_inv]
  have hc4 : LG.src (LG.mul g g') = LG.tgt h := by
    rw [LG.src_mul hgg', hg'h]
  calc
    LG.conj g (LG.conj g' h)
      = LG.mul (LG.mul g (LG.mul (LG.mul g' h) (LG.inv g'))) (LG.inv g) := rfl
    _ = LG.mul (LG.mul (LG.mul g (LG.mul g' h)) (LG.inv g')) (LG.inv g) := by
        rw [← LG.mul_assoc (by rw [LG.tgt_mul hg'h]; exact hgg') hc1]
    _ = LG.mul (LG.mul (LG.mul (LG.mul g g') h) (LG.inv g')) (LG.inv g) := by
        rw [← LG.mul_assoc hgg' hg'h]
    _ = LG.mul (LG.mul (LG.mul g g') h) (LG.mul (LG.inv g') (LG.inv g)) :=
        LG.mul_assoc (by rw [LG.src_mul hc4, hh, ← hg'h, LG.tgt_inv])
          (by rw [LG.src_inv, LG.tgt_inv]; exact hgg'.symm)
    _ = LG.mul (LG.mul (LG.mul g g') h) (LG.inv (LG.mul g g')) := by
        rw [← LG.inv_mul hgg']
    _ = LG.conj (LG.mul g g') h := rfl

end Action

end GroupoidPart

end LieGroupoid

/-! ### Lie algebroid actions along smooth maps -/

namespace Manifold

section AlgebroidAction

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- An action of a `TauCeti.LieAlgebroid` `A` on a smooth map `J : N → M`: an `ℝ`-linear map
from smooth sections `Γ(A)` to smooth vector fields `𝔛(N)` satisfying `C^∞(M)`-pullback
linearity, Lie bracket preservation, and `J`-relatedness `T J (act X n) = ρ(X)(J n)`. -/
structure LieAlgebroidAction (A : TauCeti.LieAlgebroid IM F V) (J : N → M)
    (hJ : ContMDiff IN IM ∞ J) where
  /-- Infinitesimal action sending sections of `A` to smooth vector fields on `N`. -/
  act : Cₛ^∞⟮IM; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮IN; EN, (TangentSpace IN : N → Type _)⟯
  /-- Pullback module compatibility: `act (f • X) = (f ∘ J) • act X`. -/
  act_smul (f : C^∞⟮IM, M; ℝ⟯) (X : Cₛ^∞⟮IM; F, V⟯) (n : N) :
    act (f • X) n = f (J n) • act X n
  /-- Lie bracket homomorphism: `act [X, Y] = [act X, act Y]`. -/
  act_bracket (X Y : Cₛ^∞⟮IM; F, V⟯) (n : N) :
    act (A.bracket X Y) n = mlieBracket IN (act X) (act Y) n
  /-- Anchor compatibility (`J`-relatedness): `mfderiv J n (act X n) = A.anchor (J n) (X (J n))`. -/
  mfderiv_act (X : Cₛ^∞⟮IM; F, V⟯) (n : N) :
    mfderiv IN IM J n (act X n) = A.anchor (J n) (X (J n))

/-- The canonical action of the tangent Lie algebroid `TM` on `id : M → M`. -/
noncomputable def LieAlgebroidAction.tangentSelf [FiniteDimensional ℝ EM] :
    LieAlgebroidAction (TauCeti.LieAlgebroid.tangent IM M) id contMDiff_id where
  act := LinearMap.id
  act_smul f X x := by simp [ContMDiffSection.smul_apply]
  act_bracket X Y x := by simp [TauCeti.LieAlgebroid.tangent_bracket_apply]
  mfderiv_act X x := by simp [TauCeti.LieAlgebroid.tangent_anchor_apply]

end AlgebroidAction

end Manifold
