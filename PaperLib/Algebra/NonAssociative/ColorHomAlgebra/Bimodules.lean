module

public import PaperLib.Algebra.NonAssociative.ColorHomAlgebra.Basic

import Mathlib.Tactic.Abel

/-!
# Bimodules, Representations, and Semi-Direct Products of Color Hom-Algebras

This module develops bilinear cross-action constructors on `A × B`, bimodules, representations,
and semi-direct products (`A ⋉ V` on `A × V`) for the three classes of $\Gamma$-graded color
Hom-algebras over a commutative ring $R$:

1. **Bilinear cross-action constructors on `A × B`**:
   - `PaperLib.ColorHom.commMatchedMul` (and `commMatchedMul_of_mem`,
     `isEvenBilinearMap_commMatchedMul`),
   - `PaperLib.ColorHom.lieMatchedBracket` (and `lieMatchedBracket_of_mem`,
     `isEvenBilinearMap_lieMatchedBracket`),
   - `PaperLib.ColorHom.novikovMatchedMul` (and `novikovMatchedMul_apply`,
     `isEvenBilinearMap_novikovMatchedMul`).
2. **$\varepsilon$-Commutative Hom-associative color Hom-algebras**:
   - `PaperLib.ColorHom.CommHomAssociative.Bimodule`, regular bimodule `regularBimodule`,
     and semi-direct product `semidirectProduct` on `A × V`.
3. **Hom-Novikov color Hom-algebras**:
   - `PaperLib.ColorHom.HomNovikov.Bimodule` (including derived relations `Bimodule.cond3` and
     `Bimodule.cond5`), regular bimodule `regularBimodule`, and semi-direct product
     `semidirectProduct` on `A × V`.
4. **Hom-Lie color Hom-algebras**:
   - `PaperLib.ColorHom.HomLie.Representation`, adjoint representation `adjointRep`, and
     semi-direct product `semidirectProduct` on `A × V`.

## Main declarations

- `PaperLib.ColorHom.commMatchedMul`, `PaperLib.ColorHom.commMatchedMul_of_mem`,
  `PaperLib.ColorHom.isEvenBilinearMap_commMatchedMul`.
- `PaperLib.ColorHom.lieMatchedBracket`, `PaperLib.ColorHom.lieMatchedBracket_of_mem`,
  `PaperLib.ColorHom.isEvenBilinearMap_lieMatchedBracket`.
- `PaperLib.ColorHom.novikovMatchedMul`, `PaperLib.ColorHom.novikovMatchedMul_apply`,
  `PaperLib.ColorHom.isEvenBilinearMap_novikovMatchedMul`.
- `PaperLib.ColorHom.CommHomAssociative.Bimodule`,
  `PaperLib.ColorHom.CommHomAssociative.regularBimodule`,
  `PaperLib.ColorHom.CommHomAssociative.semidirectProduct`.
- `PaperLib.ColorHom.HomNovikov.Bimodule`, `PaperLib.ColorHom.HomNovikov.Bimodule.cond3`,
  `PaperLib.ColorHom.HomNovikov.Bimodule.cond5`, `PaperLib.ColorHom.HomNovikov.regularBimodule`,
  `PaperLib.ColorHom.HomNovikov.semidirectProduct`.
- `PaperLib.ColorHom.HomLie.Representation`, `PaperLib.ColorHom.HomLie.adjointRep`,
  `PaperLib.ColorHom.HomLie.semidirectProduct`.
-/

public section

namespace PaperLib.ColorHom

/-! ### 1. Bilinear constructors on `A × B` -/

section ProdBilinear

variable {R Γ A B : Type*} [CommRing R] [DecidableEq Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
variable (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
variable (ε : Γ → Γ → Rˣ)

/-- Symmetric cross-action product on `A × B` for `ε`-commutative Hom-associative color algebras:
`(x, a) · (y, b) = (x ·_A y + s_B(a) y + ε(x, b) s_B(b) x, a ·_B b + s_A(x) b + ε(a, y) s_A(y) a)`
for homogeneous `(x, a)` and `(y, b)`. -/
noncomputable def commMatchedMul
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  bilinearHomogeneousExtend (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) fun i j ↦
    { toFun := fun p ↦
        { toFun := fun q ↦
            (mulA p.1.1 q.1.1 + sB p.1.2 q.1.1 + ε i j • sB q.1.2 p.1.1,
              mulB p.1.2 q.1.2 + sA p.1.1 q.1.2 + ε i j • sA q.1.1 p.1.2)
          map_add' := fun q₁ q₂ ↦ by
            simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add,
              LinearMap.add_apply, smul_add, Prod.mk_add_mk]
            ext <;> dsimp <;> abel
          map_smul' := fun r q ↦ by
            simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, map_smul,
              LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_comm r (ε i j),
              Prod.smul_mk] }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
        change (mulA (p₁.1.1 + p₂.1.1) q.1.1 + sB (p₁.1.2 + p₂.1.2) q.1.1 +
            ε i j • sB q.1.2 (p₁.1.1 + p₂.1.1),
            mulB (p₁.1.2 + p₂.1.2) q.1.2 + sA (p₁.1.1 + p₂.1.1) q.1.2 +
            ε i j • sA q.1.1 (p₁.1.2 + p₂.1.2)) =
          (mulA p₁.1.1 q.1.1 + sB p₁.1.2 q.1.1 + ε i j • sB q.1.2 p₁.1.1,
            mulB p₁.1.2 q.1.2 + sA p₁.1.1 q.1.2 + ε i j • sA q.1.1 p₁.1.2) +
          (mulA p₂.1.1 q.1.1 + sB p₂.1.2 q.1.1 + ε i j • sB q.1.2 p₂.1.1,
            mulB p₂.1.2 q.1.2 + sA p₂.1.1 q.1.2 + ε i j • sA q.1.1 p₂.1.2)
        simp only [map_add, LinearMap.add_apply, smul_add, Prod.mk_add_mk]
        ext <;> dsimp <;> abel
      map_smul' := fun r p ↦ LinearMap.ext fun q ↦ by
        change (mulA (r • p.1.1) q.1.1 + sB (r • p.1.2) q.1.1 + ε i j • sB q.1.2 (r • p.1.1),
            mulB (r • p.1.2) q.1.2 + sA (r • p.1.1) q.1.2 + ε i j • sA q.1.1 (r • p.1.2)) =
          r • (mulA p.1.1 q.1.1 + sB p.1.2 q.1.1 + ε i j • sB q.1.2 p.1.1,
            mulB p.1.2 q.1.2 + sA p.1.1 q.1.2 + ε i j • sA q.1.1 p.1.2)
        simp only [map_smul, LinearMap.smul_apply, smul_add, smul_comm r (ε i j), Prod.smul_mk] }

/-- Evaluation of `commMatchedMul` on homogeneous pairs `(x, a) ∈ prodGrading 𝒜 ℬ i` and
`(y, b) ∈ prodGrading 𝒜 ℬ j`. -/
theorem commMatchedMul_of_mem
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (sA : A →ₗ[R] Module.End R B) (sB : B →ₗ[R] Module.End R A)
    {i j : Γ} {p q : A × B}
    (hp : p ∈ prodGrading 𝒜 ℬ i) (hq : q ∈ prodGrading 𝒜 ℬ j) :
    commMatchedMul 𝒜 ℬ ε mulA mulB sA sB p q =
      (mulA p.1 q.1 + sB p.2 q.1 + ε i j • sB q.2 p.1,
        mulB p.2 q.2 + sA p.1 q.2 + ε i j • sA q.1 p.2) :=
  bilinearHomogeneousExtend_of_mem (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) _ hp hq

/-- Evenness of `commMatchedMul`. -/
theorem isEvenBilinearMap_commMatchedMul [AddCommGroup Γ]
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {sA : A →ₗ[R] Module.End R B} {sB : B →ₗ[R] Module.End R A}
    (hmulA : IsEvenBilinearMap 𝒜 𝒜 𝒜 mulA) (hmulB : IsEvenBilinearMap ℬ ℬ ℬ mulB)
    (hsA : IsEvenBilinearMap 𝒜 ℬ ℬ sA) (hsB : IsEvenBilinearMap ℬ 𝒜 𝒜 sB) :
    IsEvenBilinearMap (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ)
      (commMatchedMul 𝒜 ℬ ε mulA mulB sA sB) := by
  intro i j p q hp hq
  rw [commMatchedMul_of_mem 𝒜 ℬ ε mulA mulB sA sB hp hq]
  refine ⟨Submodule.add_mem _ (Submodule.add_mem _ (hmulA hp.1 hq.1) (hsB hp.2 hq.1)) ?_,
    Submodule.add_mem _ (Submodule.add_mem _ (hmulB hp.2 hq.2) (hsA hp.1 hq.2)) ?_⟩
  · rw [Units.smul_def, add_comm i j]
    exact Submodule.smul_mem _ _ (hsB hq.2 hp.1)
  · rw [Units.smul_def, add_comm i j]
    exact Submodule.smul_mem _ _ (hsA hq.1 hp.2)

/-- Skew-symmetric cross-action bracket on `A × B` for Hom-Lie color algebras:
`[(x, a), (y, b)] = ([x, y]_A + ρ_B(a) y - ε(x, b) ρ_B(b) x,
  [a, b]_B + ρ_A(x) b - ε(a, y) ρ_A(y) a)`. -/
noncomputable def lieMatchedBracket
    (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  bilinearHomogeneousExtend (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) fun i j ↦
    { toFun := fun p ↦
        { toFun := fun q ↦
            (brA p.1.1 q.1.1 + ρB p.1.2 q.1.1 - ε i j • ρB q.1.2 p.1.1,
              brB p.1.2 q.1.2 + ρA p.1.1 q.1.2 - ε i j • ρA q.1.1 p.1.2)
          map_add' := fun q₁ q₂ ↦ by
            simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add,
              LinearMap.add_apply, smul_add, Prod.mk_add_mk]
            ext <;> dsimp <;> abel
          map_smul' := fun r q ↦ by
            simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, map_smul,
              LinearMap.smul_apply, RingHom.id_apply, smul_sub, smul_add, smul_comm r (ε i j),
              Prod.smul_mk] }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
        change (brA (p₁.1.1 + p₂.1.1) q.1.1 + ρB (p₁.1.2 + p₂.1.2) q.1.1 -
            ε i j • ρB q.1.2 (p₁.1.1 + p₂.1.1),
            brB (p₁.1.2 + p₂.1.2) q.1.2 + ρA (p₁.1.1 + p₂.1.1) q.1.2 -
            ε i j • ρA q.1.1 (p₁.1.2 + p₂.1.2)) =
          (brA p₁.1.1 q.1.1 + ρB p₁.1.2 q.1.1 - ε i j • ρB q.1.2 p₁.1.1,
            brB p₁.1.2 q.1.2 + ρA p₁.1.1 q.1.2 - ε i j • ρA q.1.1 p₁.1.2) +
          (brA p₂.1.1 q.1.1 + ρB p₂.1.2 q.1.1 - ε i j • ρB q.1.2 p₂.1.1,
            brB p₂.1.2 q.1.2 + ρA p₂.1.1 q.1.2 - ε i j • ρA q.1.1 p₂.1.2)
        simp only [map_add, LinearMap.add_apply, smul_add, Prod.mk_add_mk]
        ext <;> dsimp <;> abel
      map_smul' := fun r p ↦ LinearMap.ext fun q ↦ by
        change (brA (r • p.1.1) q.1.1 + ρB (r • p.1.2) q.1.1 - ε i j • ρB q.1.2 (r • p.1.1),
            brB (r • p.1.2) q.1.2 + ρA (r • p.1.1) q.1.2 - ε i j • ρA q.1.1 (r • p.1.2)) =
          r • (brA p.1.1 q.1.1 + ρB p.1.2 q.1.1 - ε i j • ρB q.1.2 p.1.1,
            brB p.1.2 q.1.2 + ρA p.1.1 q.1.2 - ε i j • ρA q.1.1 p.1.2)
        simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_add, smul_comm r (ε i j),
          Prod.smul_mk] }

/-- Evaluation of `lieMatchedBracket` on homogeneous pairs. -/
theorem lieMatchedBracket_of_mem
    (brA : A →ₗ[R] A →ₗ[R] A) (brB : B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] Module.End R A)
    {i j : Γ} {p q : A × B}
    (hp : p ∈ prodGrading 𝒜 ℬ i) (hq : q ∈ prodGrading 𝒜 ℬ j) :
    lieMatchedBracket 𝒜 ℬ ε brA brB ρA ρB p q =
      (brA p.1 q.1 + ρB p.2 q.1 - ε i j • ρB q.2 p.1,
        brB p.2 q.2 + ρA p.1 q.2 - ε i j • ρA q.1 p.2) :=
  bilinearHomogeneousExtend_of_mem (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) _ hp hq

/-- Evenness of `lieMatchedBracket`. -/
theorem isEvenBilinearMap_lieMatchedBracket [AddCommGroup Γ]
    {brA : A →ₗ[R] A →ₗ[R] A} {brB : B →ₗ[R] B →ₗ[R] B}
    {ρA : A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] Module.End R A}
    (hbrA : IsEvenBilinearMap 𝒜 𝒜 𝒜 brA) (hbrB : IsEvenBilinearMap ℬ ℬ ℬ brB)
    (hρA : IsEvenBilinearMap 𝒜 ℬ ℬ ρA) (hρB : IsEvenBilinearMap ℬ 𝒜 𝒜 ρB) :
    IsEvenBilinearMap (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ)
      (lieMatchedBracket 𝒜 ℬ ε brA brB ρA ρB) := by
  intro i j p q hp hq
  rw [lieMatchedBracket_of_mem 𝒜 ℬ ε brA brB ρA ρB hp hq]
  refine ⟨Submodule.sub_mem _ (Submodule.add_mem _ (hbrA hp.1 hq.1) (hρB hp.2 hq.1)) ?_,
    Submodule.sub_mem _ (Submodule.add_mem _ (hbrB hp.2 hq.2) (hρA hp.1 hq.2)) ?_⟩
  · rw [Units.smul_def, add_comm i j]
    exact Submodule.smul_mem _ _ (hρB hq.2 hp.1)
  · rw [Units.smul_def, add_comm i j]
    exact Submodule.smul_mem _ _ (hρA hq.1 hp.2)

end ProdBilinear

section NovikovBilinear

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable [AddCommGroup B] [Module R B]

/-- Two-sided action product on `A × B` for Hom-Novikov color algebras:
`(x, a) · (y, b) = (x ·_A y + l_B(a) y + r_B(b) x, a ·_B b + l_A(x) b + r_A(y) a)`. -/
def novikovMatchedMul
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  { toFun := fun p ↦
      { toFun := fun q ↦
          (mulA p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
            mulB p.2 q.2 + lA p.1 q.2 + rA q.1 p.2)
        map_add' := fun q₁ q₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Prod.mk_add_mk]
          ext <;> dsimp <;> abel
        map_smul' := fun r q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
            RingHom.id_apply, smul_add, Prod.smul_mk] }
    map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
      change (mulA (p₁.1 + p₂.1) q.1 + lB (p₁.2 + p₂.2) q.1 + rB q.2 (p₁.1 + p₂.1),
          mulB (p₁.2 + p₂.2) q.2 + lA (p₁.1 + p₂.1) q.2 + rA q.1 (p₁.2 + p₂.2)) =
        (mulA p₁.1 q.1 + lB p₁.2 q.1 + rB q.2 p₁.1,
          mulB p₁.2 q.2 + lA p₁.1 q.2 + rA q.1 p₁.2) +
        (mulA p₂.1 q.1 + lB p₂.2 q.1 + rB q.2 p₂.1,
          mulB p₂.2 q.2 + lA p₂.1 q.2 + rA q.1 p₂.2)
      simp only [map_add, LinearMap.add_apply, Prod.mk_add_mk]
      ext <;> dsimp <;> abel
    map_smul' := fun r p ↦ LinearMap.ext fun q ↦ by
      change (mulA (r • p.1) q.1 + lB (r • p.2) q.1 + rB q.2 (r • p.1),
          mulB (r • p.2) q.2 + lA (r • p.1) q.2 + rA q.1 (r • p.2)) =
        r • (mulA p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
          mulB p.2 q.2 + lA p.1 q.2 + rA q.1 p.2)
      simp only [map_smul, LinearMap.smul_apply, smul_add, Prod.smul_mk] }

/-- Evaluation of `novikovMatchedMul` on any pairs `(x, a)` and `(y, b)`. -/
@[simp, grind =]
theorem novikovMatchedMul_apply
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A)
    (p q : A × B) :
    novikovMatchedMul mulA mulB lA rA lB rB p q =
      (mulA p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
        mulB p.2 q.2 + lA p.1 q.2 + rA q.1 p.2) := by rfl

/-- Evenness of `novikovMatchedMul`. -/
theorem isEvenBilinearMap_novikovMatchedMul [AddCommGroup Γ]
    {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B}
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hmulA : IsEvenBilinearMap 𝒜 𝒜 𝒜 mulA) (hmulB : IsEvenBilinearMap ℬ ℬ ℬ mulB)
    (hlA : IsEvenBilinearMap 𝒜 ℬ ℬ lA) (hrA : IsEvenBilinearMap 𝒜 ℬ ℬ rA)
    (hlB : IsEvenBilinearMap ℬ 𝒜 𝒜 lB) (hrB : IsEvenBilinearMap ℬ 𝒜 𝒜 rB) :
    IsEvenBilinearMap (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ)
      (novikovMatchedMul mulA mulB lA rA lB rB) := by
  intro i j p q hp hq
  rw [novikovMatchedMul_apply]
  refine ⟨Submodule.add_mem _ (Submodule.add_mem _ (hmulA hp.1 hq.1) (hlB hp.2 hq.1)) ?_,
    Submodule.add_mem _ (Submodule.add_mem _ (hmulB hp.2 hq.2) (hlA hp.1 hq.2)) ?_⟩
  · rw [add_comm i j]; exact hrB hq.2 hp.1
  · rw [add_comm i j]; exact hrA hq.1 hp.2

end NovikovBilinear

/-! ### 2. Bimodules and semi-direct products: `ε`-commutative Hom-associative algebras -/

namespace CommHomAssociative

section Bimodule

variable {R Γ A V : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {𝒜 : Γ → Submodule R A} (𝒱 : Γ → Submodule R V) {ε : Γ → Γ → Rˣ}

/-- A bimodule `(s, β, V)` of an `ε`-commutative Hom-associative color Hom-algebra `C` consists
of an even linear map `β : End(V)` and an even bilinear action `s : A → End(V)` satisfying
`s(x · y)(β v) = s(α x)(s y v)` on homogeneous elements. -/
@[ext]
structure Bimodule (C : CommHomAssociative R Γ A 𝒜 ε) where
  /-- The even linear action `s : A →ₗ[R] Module.End R V`. -/
  act : A →ₗ[R] Module.End R V
  /-- The even twisting map `β : Module.End R V`. -/
  twist : Module.End R V
  /-- Evenness of `act`. -/
  act_even : IsEvenBilinearMap 𝒜 𝒱 𝒱 act
  /-- Evenness of `twist`. -/
  twist_even : IsEvenLinearMap 𝒱 𝒱 twist
  /-- Bimodule Hom-associativity `s(x · y)(β v) = s(α x)(s y v)`. -/
  act_mul : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃v : V⦄,
    x ∈ 𝒜 i → y ∈ 𝒜 j → v ∈ 𝒱 k → act (C.mul x y) (twist v) = act (C.twist x) (act y v)

/-- The regular bimodule `(S, α, A)` of an `ε`-commutative Hom-associative color Hom-algebra,
where `S(x) y = x · y`. -/
def regularBimodule (C : CommHomAssociative R Γ A 𝒜 ε) : Bimodule 𝒜 C where
  act := C.mul
  twist := C.twist
  act_even := C.mul_even
  twist_even := C.twist_even
  act_mul {_ _ _ _ _ _} hx hy hz := (C.hom_assoc hx hy hz).symm

/-- Action of `regularBimodule` coincides with `C.mul`. -/
@[simp]
theorem regularBimodule_act (C : CommHomAssociative R Γ A 𝒜 ε) :
    (regularBimodule C).act = C.mul := by rfl

/-- Twisting map of `regularBimodule` coincides with `C.twist`. -/
@[simp]
theorem regularBimodule_twist (C : CommHomAssociative R Γ A 𝒜 ε) :
    (regularBimodule C).twist = C.twist := by rfl

/-- The semi-direct product `A ⋉_{s, α, β} V` on `A × V` associated to a bimodule `(s, β, V)` of
an `ε`-commutative Hom-associative color Hom-algebra `C`. -/
noncomputable def semidirectProduct [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition 𝒱] [IsSkewInvolutiveBicharacter ε]
    {C : CommHomAssociative R Γ A 𝒜 ε} (M : Bimodule 𝒱 C) :
    CommHomAssociative R Γ (A × V) (prodGrading 𝒜 𝒱) ε where
  mul := commMatchedMul 𝒜 𝒱 ε C.mul 0 M.act 0
  twist := LinearMap.prodMap C.twist M.twist
  mul_even := isEvenBilinearMap_commMatchedMul 𝒜 𝒱 ε C.mul_even
    (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _) M.act_even (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _)
  twist_even := isEvenLinearMap_prodMap C.twist_even M.twist_even
  mul_comm {i j p q} hp hq := by
    rw [commMatchedMul_of_mem 𝒜 𝒱 ε C.mul 0 M.act 0 hp hq,
      commMatchedMul_of_mem 𝒜 𝒱 ε C.mul 0 M.act 0 hq hp]
    ext
    · dsimp
      simp only [add_zero, smul_zero]
      exact C.mul_comm hp.1 hq.1
    · dsimp
      simp only [zero_add, smul_add, eps_smul_swap_smul]
      rw [add_comm]
  hom_assoc {i j k p q r} hp hq hr := by
    have hmul : IsEvenBilinearMap (prodGrading 𝒜 𝒱) (prodGrading 𝒜 𝒱) (prodGrading 𝒜 𝒱)
        (commMatchedMul 𝒜 𝒱 ε C.mul 0 M.act 0) :=
      isEvenBilinearMap_commMatchedMul 𝒜 𝒱 ε C.mul_even
        (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _) M.act_even
        (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _)
    have htp : LinearMap.prodMap C.twist M.twist p ∈ prodGrading 𝒜 𝒱 i :=
      isEvenLinearMap_prodMap C.twist_even M.twist_even hp
    have htr : LinearMap.prodMap C.twist M.twist r ∈ prodGrading 𝒜 𝒱 k :=
      isEvenLinearMap_prodMap C.twist_even M.twist_even hr
    have hpq := hmul hp hq
    have hqr := hmul hq hr
    rw [commMatchedMul_of_mem 𝒜 𝒱 ε C.mul 0 M.act 0 htp hqr,
      commMatchedMul_of_mem 𝒜 𝒱 ε C.mul 0 M.act 0 hpq htr,
      commMatchedMul_of_mem 𝒜 𝒱 ε C.mul 0 M.act 0 hp hq,
      commMatchedMul_of_mem 𝒜 𝒱 ε C.mul 0 M.act 0 hq hr]
    ext
    · dsimp
      simp only [add_zero, smul_zero]
      exact C.hom_assoc hp.1 hq.1 hr.1
    · dsimp
      simp only [zero_add, map_add, LinearMap.map_smul_of_tower, smul_add, smul_smul,
        eps_add_right, eps_add_left]
      have h0A : M.act 0 = 0 := map_zero M.act
      simp only [h0A, smul_zero, add_zero]
      have h1 : M.act (C.twist p.1) (M.act q.1 r.2) = M.act (C.mul p.1 q.1) (M.twist r.2) :=
        (M.act_mul hp.1 hq.1 hr.2).symm
      have h2 : ε j k • M.act (C.twist p.1) (M.act r.1 q.2) =
          (ε i k * ε j k) • M.act (C.twist r.1) (M.act p.1 q.2) := by
        have hc : M.act (C.mul p.1 r.1) (M.twist q.2) =
            ε i k • M.act (C.mul r.1 p.1) (M.twist q.2) := by
          rw [C.mul_comm hp.1 hr.1, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
        rw [← M.act_mul hp.1 hr.1 hq.2, hc, M.act_mul hr.1 hp.1 hq.2, smul_smul,
          _root_.mul_comm (ε j k) (ε i k)]
      have h3 : (ε i j * ε i k) • M.act (C.mul q.1 r.1) (M.twist p.2) =
          (ε i k * ε j k * ε i j) • M.act (C.twist r.1) (M.act q.1 p.2) := by
        have hc : M.act (C.mul q.1 r.1) (M.twist p.2) =
            ε j k • M.act (C.mul r.1 q.1) (M.twist p.2) := by
          rw [C.mul_comm hq.1 hr.1, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
        rw [hc, M.act_mul hr.1 hq.1 hp.2, smul_smul]
        congr 1
        ac_rfl
      rw [h1, h2, h3]
      abel

/-- Multiplication in `CommHomAssociative.semidirectProduct`. -/
@[simp]
theorem semidirectProduct_mul [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition 𝒱] [IsSkewInvolutiveBicharacter ε]
    {C : CommHomAssociative R Γ A 𝒜 ε} (M : Bimodule 𝒱 C) :
    (semidirectProduct 𝒱 M).mul = commMatchedMul 𝒜 𝒱 ε C.mul 0 M.act 0 := by rfl

/-- Twisting map of `CommHomAssociative.semidirectProduct`. -/
@[simp]
theorem semidirectProduct_twist [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition 𝒱] [IsSkewInvolutiveBicharacter ε]
    {C : CommHomAssociative R Γ A 𝒜 ε} (M : Bimodule 𝒱 C) :
    (semidirectProduct 𝒱 M).twist = LinearMap.prodMap C.twist M.twist := by rfl

end Bimodule

end CommHomAssociative

/-! ### 3. Bimodules and semi-direct products: Hom-Novikov color algebras -/

namespace HomNovikov

section Bimodule

variable {R Γ A V : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {𝒜 : Γ → Submodule R A} (𝒱 : Γ → Submodule R V) {ε : Γ → Γ → Rˣ}

/-- A bimodule `(l, r, β, V)` of a Hom-Novikov color Hom-algebra `N` consists of even linear
maps `l, r : A → End(V)` and `β : End(V)` satisfying the four independent Hom-Novikov bimodule
identities (from which the remaining two standard relations `cond3` and `cond5` follow). -/
@[ext]
structure Bimodule (N : HomNovikov R Γ A 𝒜 ε) where
  /-- Left action `l : A →ₗ[R] Module.End R V`. -/
  lAct : A →ₗ[R] Module.End R V
  /-- Right action `r : A →ₗ[R] Module.End R V`. -/
  rAct : A →ₗ[R] Module.End R V
  /-- Even twisting map `β : Module.End R V`. -/
  twist : Module.End R V
  /-- Evenness of `lAct`. -/
  lAct_even : IsEvenBilinearMap 𝒜 𝒱 𝒱 lAct
  /-- Evenness of `rAct`. -/
  rAct_even : IsEvenBilinearMap 𝒜 𝒱 𝒱 rAct
  /-- Evenness of `twist`. -/
  twist_even : IsEvenLinearMap 𝒱 𝒱 twist
  /-- Condition 1: `l(x·y)(β v) - l(α x)(l y v) = ε(x, y) (l(y·x)(β v) - l(α y)(l x v))`. -/
  cond1 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃v : V⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → v ∈ 𝒱 k →
    lAct (N.mul x y) (twist v) - lAct (N.twist x) (lAct y v) =
      ε i j • (lAct (N.mul y x) (twist v) - lAct (N.twist y) (lAct x v))
  /-- Condition 2: `r(α y)(l x v) - l(α x)(r y v) = ε(x, v) (r(α y)(r x v) - r(x·y)(β v))`. -/
  cond2 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃v : V⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → v ∈ 𝒱 k →
    rAct (N.twist y) (lAct x v) - lAct (N.twist x) (rAct y v) =
      ε i k • (rAct (N.twist y) (rAct x v) - rAct (N.mul x y) (twist v))
  /-- Condition 4: `l(x·y)(β v) = ε(y, v) r(α y)(l x v)`. -/
  cond4 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃v : V⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → v ∈ 𝒱 k →
    lAct (N.mul x y) (twist v) = ε j k • rAct (N.twist y) (lAct x v)
  /-- Condition 6: `r(α y)(r x v) = ε(x, y) r(α x)(r y v)`. -/
  cond6 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃v : V⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → v ∈ 𝒱 k →
    rAct (N.twist y) (rAct x v) = ε i j • rAct (N.twist x) (rAct y v)

/-- Condition 3 follows automatically from Condition 2 by multiplying by `ε(v, x)`. -/
theorem Bimodule.cond3 [IsSkewInvolutiveBicharacter ε] {N : HomNovikov R Γ A 𝒜 ε}
    (M : Bimodule 𝒱 N) {i j k : Γ} {x y : A} {v : V}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hv : v ∈ 𝒱 k) :
    M.rAct (N.twist y) (M.rAct x v) - M.rAct (N.mul x y) (M.twist v) =
      ε k i • (M.rAct (N.twist y) (M.lAct x v) - M.lAct (N.twist x) (M.rAct y v)) := by
  rw [M.cond2 hx hy hv, eps_smul_swap_smul]

/-- Condition 5 follows automatically from Condition 4 by multiplying by `ε(v, y)`. -/
theorem Bimodule.cond5 [IsSkewInvolutiveBicharacter ε] {N : HomNovikov R Γ A 𝒜 ε}
    (M : Bimodule 𝒱 N) {i j k : Γ} {x y : A} {v : V}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hv : v ∈ 𝒱 k) :
    M.rAct (N.twist y) (M.lAct x v) = ε k j • M.lAct (N.mul x y) (M.twist v) := by
  rw [M.cond4 hx hy hv, eps_smul_swap_smul]

/-- The regular bimodule `(L, R, α, A)` of a Hom-Novikov color Hom-algebra, where
`L(x) y = x · y` and `R(x) y = y · x`. -/
def regularBimodule (N : HomNovikov R Γ A 𝒜 ε) :
    Bimodule 𝒜 N where
  lAct := N.mul
  rAct := N.mul.flip
  twist := N.twist
  lAct_even := N.mul_even
  rAct_even _ _ _ _ hx hy := by
    rw [LinearMap.flip_apply, add_comm]
    exact N.mul_even hy hx
  twist_even := N.twist_even
  cond1 {_ _ _ _ _ _} hx hy hv := N.left_symm hx hy hv
  cond2 {_ _ _ _ _ _} hx hy hv := by
    simp only [LinearMap.flip_apply]
    exact N.left_symm hx hv hy
  cond4 {_ _ _ _ _ _} hx hy hv := by
    simp only [LinearMap.flip_apply]
    exact N.right_comm hx hy hv
  cond6 {_ _ _ _ _ _} hx hy hv := by
    simp only [LinearMap.flip_apply]
    exact N.right_comm hv hx hy

/-- Left action of `HomNovikov.regularBimodule` coincides with `N.mul`. -/
@[simp]
theorem regularBimodule_lAct (N : HomNovikov R Γ A 𝒜 ε) :
    (regularBimodule N).lAct = N.mul := by rfl

/-- Right action of `HomNovikov.regularBimodule` coincides with `N.mul.flip`. -/
@[simp]
theorem regularBimodule_rAct (N : HomNovikov R Γ A 𝒜 ε) :
    (regularBimodule N).rAct = N.mul.flip := by rfl

/-- Twisting map of `HomNovikov.regularBimodule` coincides with `N.twist`. -/
@[simp]
theorem regularBimodule_twist (N : HomNovikov R Γ A 𝒜 ε) :
    (regularBimodule N).twist = N.twist := by rfl

/-- The semi-direct product `A ⋉_{l, r, α, β} V` on `A × V` associated to a bimodule
`(l, r, β, V)` of a Hom-Novikov color Hom-algebra `N`. -/
def semidirectProduct [IsSkewInvolutiveBicharacter ε]
    {N : HomNovikov R Γ A 𝒜 ε} (M : Bimodule 𝒱 N) :
    HomNovikov R Γ (A × V) (prodGrading 𝒜 𝒱) ε where
  mul := novikovMatchedMul N.mul 0 M.lAct M.rAct 0 0
  twist := LinearMap.prodMap N.twist M.twist
  mul_even := isEvenBilinearMap_novikovMatchedMul N.mul_even
    (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _) M.lAct_even M.rAct_even
    (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _) (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _)
  twist_even := isEvenLinearMap_prodMap N.twist_even M.twist_even
  left_symm {i j k p q r} hp hq hr := by
    simp_rw [novikovMatchedMul_apply]
    ext
    · dsimp
      simp only [add_zero]
      exact N.left_symm hp.1 hq.1 hr.1
    · dsimp
      simp only [zero_add, add_zero, map_add, smul_add, smul_sub]
      have h1 := M.cond1 hp.1 hq.1 hr.2
      have h2 := M.cond2 hp.1 hr.1 hq.2
      have h3 := M.cond3 𝒱 hq.1 hr.1 hp.2
      simp only [smul_sub] at h1 h2 h3
      have hsub1 : (M.lAct (N.mul p.1 q.1) (M.twist r.2) - M.lAct (N.twist p.1) (M.lAct q.1 r.2)) -
          (ε i j • M.lAct (N.mul q.1 p.1) (M.twist r.2) -
            ε i j • M.lAct (N.twist q.1) (M.lAct p.1 r.2)) = 0 := sub_eq_zero.mpr h1
      have hsub2 : (M.rAct (N.twist r.1) (M.lAct p.1 q.2) - M.lAct (N.twist p.1) (M.rAct r.1 q.2)) -
          (ε i j • M.rAct (N.twist r.1) (M.rAct p.1 q.2) -
            ε i j • M.rAct (N.mul p.1 r.1) (M.twist q.2)) = 0 := sub_eq_zero.mpr h2
      have hsub3 : (M.rAct (N.twist r.1) (M.rAct q.1 p.2) - M.rAct (N.mul q.1 r.1) (M.twist p.2)) -
          (ε i j • M.rAct (N.twist r.1) (M.lAct q.1 p.2) -
            ε i j • M.lAct (N.twist q.1) (M.rAct r.1 p.2)) = 0 := sub_eq_zero.mpr h3
      apply sub_eq_zero.mp
      calc
        (M.lAct (N.mul p.1 q.1) (M.twist r.2) +
              (M.rAct (N.twist r.1) (M.lAct p.1 q.2) + M.rAct (N.twist r.1) (M.rAct q.1 p.2)) -
            (M.lAct (N.twist p.1) (M.lAct q.1 r.2) + M.lAct (N.twist p.1) (M.rAct r.1 q.2) +
              M.rAct (N.mul q.1 r.1) (M.twist p.2))) -
          (ε i j • M.lAct (N.mul q.1 p.1) (M.twist r.2) +
              (ε i j • M.rAct (N.twist r.1) (M.lAct q.1 p.2) +
                ε i j • M.rAct (N.twist r.1) (M.rAct p.1 q.2)) -
            (ε i j • M.lAct (N.twist q.1) (M.lAct p.1 r.2) +
              ε i j • M.lAct (N.twist q.1) (M.rAct r.1 p.2) +
              ε i j • M.rAct (N.mul p.1 r.1) (M.twist q.2)))
            = ((M.lAct (N.mul p.1 q.1) (M.twist r.2) - M.lAct (N.twist p.1) (M.lAct q.1 r.2)) -
                (ε i j • M.lAct (N.mul q.1 p.1) (M.twist r.2) -
                  ε i j • M.lAct (N.twist q.1) (M.lAct p.1 r.2))) +
              ((M.rAct (N.twist r.1) (M.lAct p.1 q.2) - M.lAct (N.twist p.1) (M.rAct r.1 q.2)) -
                (ε i j • M.rAct (N.twist r.1) (M.rAct p.1 q.2) -
                  ε i j • M.rAct (N.mul p.1 r.1) (M.twist q.2))) +
              ((M.rAct (N.twist r.1) (M.rAct q.1 p.2) - M.rAct (N.mul q.1 r.1) (M.twist p.2)) -
                (ε i j • M.rAct (N.twist r.1) (M.lAct q.1 p.2) -
                  ε i j • M.lAct (N.twist q.1) (M.rAct r.1 p.2))) := by abel
        _ = 0 := by rw [hsub1, hsub2, hsub3, add_zero, add_zero]
  right_comm {i j k p q r} hp hq hr := by
    simp_rw [novikovMatchedMul_apply]
    ext
    · dsimp
      simp only [add_zero]
      exact N.right_comm hp.1 hq.1 hr.1
    · dsimp
      simp only [zero_add, add_zero, map_add, smul_add]
      have h4 := M.cond4 hp.1 hq.1 hr.2
      have h5 := M.cond5 𝒱 hp.1 hr.1 hq.2
      have h6 := M.cond6 hq.1 hr.1 hp.2
      rw [h4, h5, h6]
      abel

/-- Multiplication in `HomNovikov.semidirectProduct`. -/
@[simp]
theorem semidirectProduct_mul [IsSkewInvolutiveBicharacter ε]
    {N : HomNovikov R Γ A 𝒜 ε} (M : Bimodule 𝒱 N) :
    (semidirectProduct 𝒱 M).mul = novikovMatchedMul N.mul 0 M.lAct M.rAct 0 0 := by rfl

/-- Twisting map of `HomNovikov.semidirectProduct`. -/
@[simp]
theorem semidirectProduct_twist [IsSkewInvolutiveBicharacter ε]
    {N : HomNovikov R Γ A 𝒜 ε} (M : Bimodule 𝒱 N) :
    (semidirectProduct 𝒱 M).twist = LinearMap.prodMap N.twist M.twist := by rfl

end Bimodule

end HomNovikov

/-! ### 4. Representations and semi-direct products of Hom-Lie color Hom-algebras -/

namespace HomLie

section Representation

variable {R Γ A V : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {𝒜 : Γ → Submodule R A} (𝒱 : Γ → Submodule R V) {ε : Γ → Γ → Rˣ}

/-- A representation `(ρ, β, V)` of a Hom-Lie color Hom-algebra `L` consists of an even linear
action `ρ : A → End(V)` and an even twisting map `β : End(V)` satisfying
`ρ([x, y])(β v) = ρ(α x)(ρ y v) - ε(x, y) ρ(α y)(ρ x v)`. -/
@[ext]
structure Representation (L : HomLie R Γ A 𝒜 ε) where
  /-- The even linear action `ρ : A →ₗ[R] Module.End R V`. -/
  act : A →ₗ[R] Module.End R V
  /-- The even twisting map `β : Module.End R V`. -/
  twist : Module.End R V
  /-- Evenness of `act`. -/
  act_even : IsEvenBilinearMap 𝒜 𝒱 𝒱 act
  /-- Evenness of `twist`. -/
  twist_even : IsEvenLinearMap 𝒱 𝒱 twist
  /-- Representation condition `ρ([x, y])(β v) = ρ(α x)(ρ y v) - ε(x, y) ρ(α y)(ρ x v)`. -/
  act_bracket : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃v : V⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → v ∈ 𝒱 k →
    act (L.bracket x y) (twist v) =
      act (L.twist x) (act y v) - ε i j • act (L.twist y) (act x v)

/-- The adjoint representation `(ad, α, A)` of a Hom-Lie color Hom-algebra `L`. -/
def adjointRep [IsSkewInvolutiveBicharacter ε] (L : HomLie R Γ A 𝒜 ε) :
    Representation 𝒜 L where
  act := L.bracket
  twist := L.twist
  act_even := L.bracket_even
  twist_even := L.twist_even
  act_bracket {i j k x y v} hx hy hv := by
    have hj := congrArg (fun w ↦ ε i k • w) (L.hom_jacobi hx hy hv)
    simp only [smul_add, smul_zero, smul_smul] at hj
    have h1 : ε i k * ε k i = 1 := eps_mul_swap ε i k
    have h2 : L.bracket (L.twist y) (L.bracket v x) =
        -(ε k i • L.bracket (L.twist y) (L.bracket x v)) := by
      rw [L.bracket_skew hv hx, map_neg, LinearMap.map_smul_of_tower]
    have h3 : L.bracket (L.twist v) (L.bracket x y) =
        -(ε k (i + j) • L.bracket (L.bracket x y) (L.twist v)) :=
      L.bracket_skew (L.twist_even hv) (L.bracket_even hx hy)
    rw [h1, one_smul, h2, h3, smul_neg, smul_neg, smul_smul, smul_smul] at hj
    have c2 : ε i k * ε i j * ε k i = ε i j := by
      calc
        ε i k * ε i j * ε k i = (ε i k * ε k i) * ε i j := by ac_rfl
        _ = 1 * ε i j := by rw [eps_mul_swap]
        _ = ε i j := one_mul _
    have c3 : ε i k * ε j k * ε k (i + j) = 1 := by
      rw [eps_add_right ε]
      calc
        ε i k * ε j k * (ε k i * ε k j) = (ε i k * ε k i) * (ε j k * ε k j) := by ac_rfl
        _ = 1 * 1 := by rw [eps_mul_swap, eps_mul_swap]
        _ = 1 := mul_one 1
    rw [c2, c3, one_smul] at hj
    apply eq_of_sub_eq_zero
    calc
      L.bracket (L.bracket x y) (L.twist v) -
          (L.bracket (L.twist x) (L.bracket y v) - ε i j • L.bracket (L.twist y) (L.bracket x v))
          = -(L.bracket (L.twist x) (L.bracket y v) +
              -(ε i j • L.bracket (L.twist y) (L.bracket x v)) +
              -(L.bracket (L.bracket x y) (L.twist v))) := by abel
      _ = 0 := by rw [hj, neg_zero]

/-- Action of `HomLie.adjointRep` coincides with `L.bracket`. -/
@[simp]
theorem adjointRep_act [IsSkewInvolutiveBicharacter ε] (L : HomLie R Γ A 𝒜 ε) :
    (adjointRep L).act = L.bracket := by rfl

/-- Twisting map of `HomLie.adjointRep` coincides with `L.twist`. -/
@[simp]
theorem adjointRep_twist [IsSkewInvolutiveBicharacter ε] (L : HomLie R Γ A 𝒜 ε) :
    (adjointRep L).twist = L.twist := by rfl

/-- The semi-direct product `A ⋉_{ρ, α, β} V` on `A × V` associated to a representation
`(ρ, β, V)` of a Hom-Lie color Hom-algebra `L`. -/
noncomputable def semidirectProduct [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition 𝒱] [IsSkewInvolutiveBicharacter ε]
    {L : HomLie R Γ A 𝒜 ε} (M : Representation 𝒱 L) :
    HomLie R Γ (A × V) (prodGrading 𝒜 𝒱) ε where
  bracket := lieMatchedBracket 𝒜 𝒱 ε L.bracket 0 M.act 0
  twist := LinearMap.prodMap L.twist M.twist
  bracket_even := isEvenBilinearMap_lieMatchedBracket 𝒜 𝒱 ε L.bracket_even
    (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _) M.act_even (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _)
  twist_even := isEvenLinearMap_prodMap L.twist_even M.twist_even
  bracket_skew {i j p q} hp hq := by
    rw [lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 hp hq,
      lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 hq hp]
    ext
    · dsimp
      simp only [add_zero, smul_zero, sub_zero]
      exact L.bracket_skew hp.1 hq.1
    · dsimp
      simp only [zero_add, smul_sub, eps_smul_swap_smul, neg_sub]
  hom_jacobi {i j k p q r} hp hq hr := by
    have hbr : IsEvenBilinearMap (prodGrading 𝒜 𝒱) (prodGrading 𝒜 𝒱) (prodGrading 𝒜 𝒱)
        (lieMatchedBracket 𝒜 𝒱 ε L.bracket 0 M.act 0) :=
      isEvenBilinearMap_lieMatchedBracket 𝒜 𝒱 ε L.bracket_even
        (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _) M.act_even
        (fun _ _ _ _ _ _ ↦ Submodule.zero_mem _)
    have htp := isEvenLinearMap_prodMap L.twist_even M.twist_even hp
    have htq := isEvenLinearMap_prodMap L.twist_even M.twist_even hq
    have htr := isEvenLinearMap_prodMap L.twist_even M.twist_even hr
    rw [lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 htp (hbr hq hr),
      lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 htq (hbr hr hp),
      lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 htr (hbr hp hq),
      lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 hq hr,
      lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 hr hp,
      lieMatchedBracket_of_mem 𝒜 𝒱 ε L.bracket 0 M.act 0 hp hq]
    ext
    · dsimp
      simp only [add_zero, smul_zero, sub_zero]
      exact L.hom_jacobi hp.1 hq.1 hr.1
    · dsimp
      simp only [zero_add, map_sub, LinearMap.map_smul_of_tower, smul_sub, smul_smul,
        eps_add_right]
      have h0A : M.act 0 = 0 := map_zero M.act
      simp only [h0A, add_zero, smul_zero, sub_zero]
      have h1 := M.act_bracket hq.1 hr.1 hp.2
      have h2 := M.act_bracket hr.1 hp.1 hq.2
      have h3 := M.act_bracket hp.1 hq.1 hr.2
      have c1 : ε k i * (ε i j * ε i k) = ε i j := by
        rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
      have c2 : ε i j * (ε j k * ε j i) = ε j k := by
        rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
      have c3 : ε j k * (ε k i * ε k j) = ε k i := by
        rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
      rw [c1, c2, c3, h1, h2, h3]
      simp only [smul_sub, smul_smul]
      have m1 : ε k i * ε j k = ε j k * ε k i := mul_comm _ _
      have m2 : ε i j * ε k i = ε k i * ε i j := mul_comm _ _
      have m3 : ε j k * ε i j = ε i j * ε j k := mul_comm _ _
      rw [m1, m2, m3]
      abel

/-- Bracket in `HomLie.semidirectProduct`. -/
@[simp]
theorem semidirectProduct_bracket [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition 𝒱] [IsSkewInvolutiveBicharacter ε]
    {L : HomLie R Γ A 𝒜 ε} (M : Representation 𝒱 L) :
    (semidirectProduct 𝒱 M).bracket = lieMatchedBracket 𝒜 𝒱 ε L.bracket 0 M.act 0 := by rfl

/-- Twisting map of `HomLie.semidirectProduct`. -/
@[simp]
theorem semidirectProduct_twist [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition 𝒱] [IsSkewInvolutiveBicharacter ε]
    {L : HomLie R Γ A 𝒜 ε} (M : Representation 𝒱 L) :
    (semidirectProduct 𝒱 M).twist = LinearMap.prodMap L.twist M.twist := by rfl

end Representation

end HomLie

end PaperLib.ColorHom
