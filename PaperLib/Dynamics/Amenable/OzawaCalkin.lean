/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuasiRegularIdeal
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import PaperLib.Dynamics.Amenable.StoneCechBoundary

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.GroupTheory.Amenable.Int

/-!
# Ozawa's Calkin Factoring from Topological Amenability of the Stone–Čech Boundary

This module proves Ozawa's and Anantharaman-Delaroche's factoring theorem for quasi-regular
$C^*$-algebras under standard Lean axioms: if a discrete group $G$ acts topologically amenably on
the Stone–Čech boundary $\partial_\beta(G/H)$, then the Calkin-type quotient
$C^*_{\lambda_{G/H}}(G) / \mathcal{I}_{\mathcal{K}}(G, H)$ factors canonically through the reduced
group $C^*$-algebra $C^*_r(G)$ via a surjective unital $*$-homomorphism. When $C^*_r(G)$ is simple
and $G/H$ is infinite, this factoring map is a $*$-isomorphism, yielding simplicity of the quotient
and closed-ideal rigidity in $C^*_{\lambda_{G/H}}(G)$.

## Main definitions

* `PaperLib.CStarAlgebra.diagLeftQuasiRegularCLM`, `PaperLib.CStarAlgebra.leftRegularProdIdCLM`:
  the diagonal unitary representation $\lambda_G \otimes \lambda_{G/H}$ and amplified left regular
  representation $\lambda_G \otimes 1$ on $\ell^2(G \times (G/H), \mathbb{C})$.
* `PaperLib.CStarAlgebra.fellAbsorptionEquiv`: Fell's absorption unitary equivalence
  $(U f)(g, z) = f(g, g^{-1} \cdot z)$ on $\ell^2(G \times (G/H), \mathbb{C})$.
* `PaperLib.CStarAlgebra.diagLeftQuasiRegularAlgHom`: extension of
  $\lambda_G \otimes \lambda_{G/H}$ to the complex group algebra $\mathbb{C}[G]$.
* `PaperLib.CStarAlgebra.reducedToQuasiRegularQuotientStarAlgHom`: the canonical surjective unital
  $*$-homomorphism $C^*_r(G) \twoheadrightarrow C^*_{\lambda_{G/H}}(G) /
  \mathcal{I}_{\mathcal{K}}(G, H)$ under topological amenability of
  $G \curvearrowright \partial_\beta(G/H)$.
* `PaperLib.CStarAlgebra.reducedEquivQuasiRegularQuotient`,
  `PaperLib.CStarAlgebra.reducedEquivQuasiRegularQuotientOfInfinite`: the resulting $*$-isomorphism
  when $C^*_r(G)$ is simple and $\mathcal{I}_{\mathcal{K}}(G, H) \neq \top$ (in particular when
  $G/H$ is infinite).

## Main results

* `PaperLib.CStarAlgebra.norm_mk_quasiRegularCompactIdeal_eq_essentialNorm`,
  `PaperLib.CStarAlgebra.norm_mk_quasiRegularCompactIdeal`: isometric identification of the quotient
  norm modulo `quasiRegularCompactIdeal G H` with the essential norm in the ambient Calkin algebra.
* `PaperLib.CStarAlgebra.diagLeftQuasiRegularCLM_intertwine`,
  `PaperLib.CStarAlgebra.norm_diagLeftQuasiRegularAlgHom_le_reduced`: Fell's absorption
  intertwining identity and operator-norm domination by $C^*_r(G)$ on $\mathbb{C}[G]$.
* `PaperLib.CStarAlgebra.quasiRegularQuotient_norm_le_reduced`: Ozawa's Calkin-norm domination
  inequality $\lVert \lambda_{G/H}(x) + \mathcal{I}_{\mathcal{K}}(G, H) \rVert \le
  \lVert \lambda_G(x) \rVert_{C^*_r(G)}$ for all $x \in \mathbb{C}[G]$.
* `PaperLib.CStarAlgebra.reducedToQuasiRegularQuotientStarAlgHom_surjective`,
  `PaperLib.CStarAlgebra.reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced`,
  `PaperLib.CStarAlgebra.reducedToQuasiRegularQuotientStarAlgHom_unique`: canonical
  factoring, uniqueness, and surjectivity of the quotient map through $C^*_r(G)$.
* `PaperLib.CStarAlgebra.quasiRegularCompactIdeal_ne_top_iff_infinite`,
  `PaperLib.CStarAlgebra.isSimpleCStarAlgebra_quasiRegularQuotient`,
  `PaperLib.CStarAlgebra.eq_quasiRegularCompactIdeal_of_le_of_ne_top`,
  `PaperLib.CStarAlgebra.eq_quasiRegularCompactIdeal_of_ne_bot_of_ne_top`: properness criterion,
  simplicity of the Calkin quotient, and closed-ideal rigidity under quasi-regular spectral gap.

## References

* N. Ozawa, *Amenable actions and applications*, International Congress of Mathematicians, Vol. II,
  Eur. Math. Soc., Zürich, 2006, pp. 1563–1580.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics, Vol. 88, American Mathematical Society, Providence, RI, 2008,
  Chapters 4–5 (ISBN 978-0-8218-4381-9).
* C. Anantharaman-Delaroche, *Amenability and exactness for dynamical systems and their
  $C^*$-algebras*, Trans. Amer. Math. Soc. **354** (2002), no. 10, 4153–4178.
-/

public section

noncomputable section

open _root_.CStarAlgebra Filter Set
open scoped CStarAlgebra ENNReal InnerProduct InnerProductSpace lp Pointwise Topology

namespace PaperLib.CStarAlgebra

universe u

private lemma lp2_summable_sq {α : Type*} (f : lp (fun _ : α ↦ ℂ) 2) :
    Summable (fun x : α ↦ ‖f x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private lemma lp2_norm_sq_eq_tsum {α : Type*} (f : lp (fun _ : α ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' x : α, ‖f x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) f

/-! ### 1. Calkin Quotient Norm Equality -/

section CalkinNorm

/-- The quotient norm in `QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H` equals the
essential norm of the underlying bounded operator on `lp (fun _ : G ⧸ H ↦ ℂ) 2`. -/
theorem norm_mk_quasiRegularCompactIdeal_eq_essentialNorm {G : Type u} [Group G] {H : Subgroup G}
    (T : QuasiRegularCStar G H) :
    ‖TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) T‖ =
      (T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2).essentialNorm := by
  let φ₀ := (ContinuousLinearMap.calkinStarAlgHom (lp (fun _ : G ⧸ H ↦ ℂ) 2)).comp
    (quasiRegularSubalgebra G H).subtype
  have hφ_apply : ∀ S : QuasiRegularCStar G H,
      φ₀ S = ContinuousLinearMap.calkinMk ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2)
        (S : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) := fun S ↦ by
    rw [StarAlgHom.comp_apply, StarSubalgebra.coe_subtype,
      ContinuousLinearMap.calkinStarAlgHom_apply]
  have hvanish : ∀ S ∈ quasiRegularCompactIdeal G H, φ₀ S = 0 := fun S hS ↦ by
    rw [hφ_apply, ContinuousLinearMap.calkinMk_eq_zero_iff,
      ← ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]
    exact mem_quasiRegularCompactIdeal_iff.mp hS
  let ψ := TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (quasiRegularCompactIdeal G H) φ₀ hvanish
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    refine TwoSidedIdeal.Quotient.forall.mpr fun S hS ↦ ?_
    have hφS : φ₀ S = 0 :=
      (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk _ φ₀ hvanish S).symm.trans hS
    rw [hφ_apply, ContinuousLinearMap.calkinMk_eq_zero_iff,
      ← ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
      ← mem_quasiRegularCompactIdeal_iff] at hφS
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hφS
  calc ‖TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) T‖
      = ‖ψ.toNonUnitalStarAlgHom
          (TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) T)‖ :=
        (NonUnitalStarAlgHom.norm_map ψ.toNonUnitalStarAlgHom hψ_inj _).symm
    _ = ‖φ₀ T‖ := congrArg norm (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk _ φ₀ hvanish T)
    _ = (T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2).essentialNorm := by
        rw [hφ_apply, ContinuousLinearMap.norm_calkinMk]

/-- The quotient norm in `QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H` equals the
quotient norm of the ambient operator in the Calkin algebra of `lp (fun _ : G ⧸ H ↦ ℂ) 2`. -/
theorem norm_mk_quasiRegularCompactIdeal {G : Type u} [Group G] {H : Subgroup G}
    (T : QuasiRegularCStar G H) :
    ‖TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) T‖ =
      ‖TwoSidedIdeal.Quotient.mk
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2))
        (T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)‖ := by
  rw [norm_mk_quasiRegularCompactIdeal_eq_essentialNorm,
    ← ContinuousLinearMap.norm_calkinMk, ContinuousLinearMap.calkinMk_eq_quotientMk]

end CalkinNorm

/-! ### 2. Fell's Absorption on $\ell^2(G \times (G/H))$ -/

section FellsAbsorption

private def fellPermEquiv (G : Type u) [Group G] (H : Subgroup G) :
    (G × (G ⧸ H)) ≃ (G × (G ⧸ H)) where
  toFun p := (p.1, p.1⁻¹ • p.2)
  invFun p := (p.1, p.1 • p.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Diagonal unitary representation $(\lambda_G \otimes \lambda_{G/H})(s)$ on
$\ell^2(G \times (G/H), \mathbb{C})$ sending $f(g, z)$ to $f(s^{-1} g, s^{-1} \cdot z)$. -/
def diagLeftQuasiRegularCLM (G : Type u) [Group G] (H : Subgroup G) (s : G) :
    lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 :=
  PaperLib.lpPermCLM
    { toFun := fun p ↦ (s⁻¹ * p.1, s⁻¹ • p.2)
      invFun := fun p ↦ (s * p.1, s • p.2)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }

@[simp, grind =] theorem diagLeftQuasiRegularCLM_apply {G : Type u} [Group G] (H : Subgroup G)
    (s : G) (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) (p : G × (G ⧸ H)) :
    diagLeftQuasiRegularCLM G H s f p = f (s⁻¹ * p.1, s⁻¹ • p.2) := by rfl

@[simp, grind =] theorem diagLeftQuasiRegularCLM_one (G : Type u) [Group G] (H : Subgroup G) :
    diagLeftQuasiRegularCLM G H 1 = 1 := by ext f p; simp

@[simp] theorem diagLeftQuasiRegularCLM_mul {G : Type u} [Group G] (H : Subgroup G) (s t : G) :
    diagLeftQuasiRegularCLM G H (s * t) =
      diagLeftQuasiRegularCLM G H s * diagLeftQuasiRegularCLM G H t := by
  ext f p
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    diagLeftQuasiRegularCLM_apply, mul_inv_rev, mul_assoc, mul_smul]

/-- Amplified left regular unitary $(\lambda_G(s) \otimes 1)$ on
$\ell^2(G \times (G/H), \mathbb{C})$ sending $f(g, z)$ to $f(s^{-1} g, z)$. -/
def leftRegularProdIdCLM (G : Type u) [Group G] (H : Subgroup G) (s : G) :
    lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 :=
  PaperLib.lpPermCLM
    { toFun := fun p ↦ (s⁻¹ * p.1, p.2)
      invFun := fun p ↦ (s * p.1, p.2)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }

@[simp, grind =] theorem leftRegularProdIdCLM_apply {G : Type u} [Group G] (H : Subgroup G)
    (s : G) (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) (p : G × (G ⧸ H)) :
    leftRegularProdIdCLM G H s f p = f (s⁻¹ * p.1, p.2) := by rfl

@[simp, grind =] theorem leftRegularProdIdCLM_one (G : Type u) [Group G] (H : Subgroup G) :
    leftRegularProdIdCLM G H 1 = 1 := by ext f p; simp

@[simp] theorem leftRegularProdIdCLM_mul {G : Type u} [Group G] (H : Subgroup G) (s t : G) :
    leftRegularProdIdCLM G H (s * t) =
      leftRegularProdIdCLM G H s * leftRegularProdIdCLM G H t := by
  ext f p
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    leftRegularProdIdCLM_apply, mul_inv_rev, mul_assoc]

/-- Fell's absorption unitary equivalence $U$ on $\ell^2(G \times (G/H), \mathbb{C})$, given by
$(U f)(g, z) = f(g, g^{-1} \cdot z)$. -/
def fellAbsorptionEquiv (G : Type u) [Group G] (H : Subgroup G) :
    lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 where
  toFun f := ⟨fun p ↦ f (fellPermEquiv G H p), (memℓp_gen_iff (by norm_num)).mpr
    ((fellPermEquiv G H).summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun p ↦ f ((fellPermEquiv G H).symm p), (memℓp_gen_iff (by norm_num)).mpr
    ((fellPermEquiv G H).symm.summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))⟩
  left_inv f := by ext p; simp
  right_inv f := by ext p; simp
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
      ((fellPermEquiv G H).tsum_eq fun p ↦ ‖f p‖ ^ (2 : ENNReal).toReal)

@[simp, grind =] theorem fellAbsorptionEquiv_apply {G : Type u} [Group G] (H : Subgroup G)
    (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) (p : G × (G ⧸ H)) :
    fellAbsorptionEquiv G H f p = f (p.1, p.1⁻¹ • p.2) := by rfl

@[simp, grind =] theorem fellAbsorptionEquiv_symm_apply {G : Type u} [Group G] (H : Subgroup G)
    (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) (p : G × (G ⧸ H)) :
    (fellAbsorptionEquiv G H).symm f p = f (p.1, p.1 • p.2) := by rfl

/-- Fell's absorption intertwining identity: `diagLeftQuasiRegularCLM G H s` conjugates to
`leftRegularProdIdCLM G H s` via `fellAbsorptionEquiv G H`. -/
theorem diagLeftQuasiRegularCLM_intertwine {G : Type u} [Group G] (H : Subgroup G) (s : G)
    (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) :
    diagLeftQuasiRegularCLM G H s (fellAbsorptionEquiv G H f) =
      fellAbsorptionEquiv G H (leftRegularProdIdCLM G H s f) := by
  ext p
  rw [diagLeftQuasiRegularCLM_apply, fellAbsorptionEquiv_apply, fellAbsorptionEquiv_apply,
    leftRegularProdIdCLM_apply]
  exact congrArg f (Prod.ext rfl (by rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]))

/-- Complex group-algebra representation $\mathbb{C}[G] \to \mathcal{B}(\ell^2(G \times G/H))$
associated to the diagonal representation $\lambda_G \otimes \lambda_{G/H}$. -/
def diagLeftQuasiRegularAlgHom (G : Type u) [Group G] (H : Subgroup G) :
    MonoidAlgebra ℂ G →ₐ[ℂ]
      (lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) :=
  MonoidAlgebra.lift ℂ _ G
    { toFun := diagLeftQuasiRegularCLM G H
      map_one' := diagLeftQuasiRegularCLM_one G H
      map_mul' := diagLeftQuasiRegularCLM_mul H }

@[simp, grind =] theorem diagLeftQuasiRegularAlgHom_single {G : Type u} [Group G]
    (H : Subgroup G) (g : G) (c : ℂ) :
    diagLeftQuasiRegularAlgHom G H (MonoidAlgebra.single g c) =
      c • diagLeftQuasiRegularCLM G H g := by simp [diagLeftQuasiRegularAlgHom]

private def leftRegularProdIdAlgHom (G : Type u) [Group G] (H : Subgroup G) :
    MonoidAlgebra ℂ G →ₐ[ℂ]
      (lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) :=
  MonoidAlgebra.lift ℂ _ G
    { toFun := leftRegularProdIdCLM G H
      map_one' := leftRegularProdIdCLM_one G H
      map_mul' := leftRegularProdIdCLM_mul H }

private lemma diagLeftQuasiRegularAlgHom_intertwine {G : Type u} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra ℂ G) :
    diagLeftQuasiRegularAlgHom G H x =
      (fellAbsorptionEquiv G H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        leftRegularProdIdAlgHom G H x ∘L
        (fellAbsorptionEquiv G H).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  let U := (fellAbsorptionEquiv G H).toContinuousLinearEquiv.toContinuousLinearMap
  let Uinv := (fellAbsorptionEquiv G H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change diagLeftQuasiRegularAlgHom G H x = U ∘L leftRegularProdIdAlgHom G H x ∘L Uinv
  refine MonoidAlgebra.induction_linear x ?_ (fun a b ha hb ↦ ?_) fun g c ↦ ?_
  · rw [map_zero, map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  · rw [map_add, map_add, ha, hb, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  · simp only [diagLeftQuasiRegularAlgHom_single, leftRegularProdIdAlgHom,
      MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    congr 1
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have h := diagLeftQuasiRegularCLM_intertwine H g ((fellAbsorptionEquiv G H).symm f)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h

private lemma norm_sq_lp_prod {G : Type u} [Group G] {H : Subgroup G}
    (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) :
    Summable (fun p : (G ⧸ H) × G ↦ ‖f (p.2, p.1)‖ ^ 2) :=
  (Equiv.prodComm (G ⧸ H) G).summable_iff.mpr (lp2_summable_sq f)

private def lpFiberSlice {G : Type u} [Group G] {H : Subgroup G}
    (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) (z : G ⧸ H) : lp (fun _ : G ↦ ℂ) 2 :=
  ⟨fun g ↦ f (g, z), (memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (norm_sq_lp_prod f).prod_factor z)⟩

private lemma norm_sq_eq_tsum_lpFiberSlice {G : Type u} [Group G] {H : Subgroup G}
    (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) :
    Summable (fun z : G ⧸ H ↦ ‖lpFiberSlice f z‖ ^ 2) ∧
      ‖f‖ ^ 2 = ∑' z : G ⧸ H, ‖lpFiberSlice f z‖ ^ 2 := by
  have hprod := norm_sq_lp_prod f
  have hslice : ∀ z : G ⧸ H, ‖lpFiberSlice f z‖ ^ 2 = ∑' g : G, ‖f (g, z)‖ ^ 2 := fun z ↦
    lp2_norm_sq_eq_tsum (lpFiberSlice f z)
  refine ⟨hprod.prod.congr fun z ↦ (hslice z).symm, ?_⟩
  calc
    ‖f‖ ^ 2 = ∑' p : G × (G ⧸ H), ‖f p‖ ^ 2 := lp2_norm_sq_eq_tsum f
    _ = ∑' p : (G ⧸ H) × G, ‖f (p.2, p.1)‖ ^ 2 :=
        ((Equiv.prodComm (G ⧸ H) G).tsum_eq fun p ↦ ‖f p‖ ^ 2).symm
    _ = ∑' z : G ⧸ H, ∑' g : G, ‖f (g, z)‖ ^ 2 := hprod.tsum_prod
    _ = ∑' z : G ⧸ H, ‖lpFiberSlice f z‖ ^ 2 := tsum_congr fun z ↦ (hslice z).symm

private lemma lpFiberSlice_leftRegularProdIdAlgHom {G : Type u} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra ℂ G) (f : lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) (z : G ⧸ H) :
    lpFiberSlice (leftRegularProdIdAlgHom G H x f) z =
      PaperLib.groupAlgebraToLeftRegular G x (lpFiberSlice f z) := by
  refine MonoidAlgebra.induction_linear x ?_ (fun a b ha hb ↦ ?_) fun g c ↦ ?_
  · ext k; simp [lpFiberSlice]
  · ext k
    simpa only [map_add, add_apply, lp.coeFn_add, Pi.add_apply, lpFiberSlice] using congrArg₂
      (· + ·) (congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u k) ha)
        (congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u k) hb)
  · ext k
    simp only [leftRegularProdIdAlgHom, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      PaperLib.groupAlgebraToLeftRegular_single, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      leftRegularProdIdCLM_apply, PaperLib.leftRegularCLM_apply, smul_eq_mul, lpFiberSlice]

/-- **Fell's absorption norm bound**: for every $x \in \mathbb{C}[G]$, the operator norm of the
diagonal representation $(\lambda_G \otimes \lambda_{G/H})(x)$ on
$\ell^2(G \times (G/H), \mathbb{C})$ is bounded above by $\lVert \lambda_G(x) \rVert_{C^*_r(G)}$.
-/
theorem norm_diagLeftQuasiRegularAlgHom_le_reduced {G : Type u} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra ℂ G) :
    ‖diagLeftQuasiRegularAlgHom G H x‖ ≤ ‖PaperLib.groupAlgebraToReducedGroupCStar G x‖ := by
  let C : ℝ := ‖PaperLib.groupAlgebraToReducedGroupCStar G x‖
  have hC : 0 ≤ C := norm_nonneg _
  have hC_eq : ‖PaperLib.groupAlgebraToLeftRegular G x‖ = C := by
    dsimp only [C]; rw [← PaperLib.coe_groupAlgebraToReducedGroupCStar]; rfl
  have hprod_le : ‖leftRegularProdIdAlgHom G H x‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
    obtain ⟨hsum_f, hnorm_f⟩ := norm_sq_eq_tsum_lpFiberSlice f
    obtain ⟨hsum_Tf, hnorm_Tf⟩ := norm_sq_eq_tsum_lpFiberSlice (leftRegularProdIdAlgHom G H x f)
    have hpt : ∀ z : G ⧸ H,
        ‖lpFiberSlice (leftRegularProdIdAlgHom G H x f) z‖ ^ 2 ≤
          C ^ 2 * ‖lpFiberSlice f z‖ ^ 2 := fun z ↦ by
      rw [lpFiberSlice_leftRegularProdIdAlgHom]
      have h1 : ‖PaperLib.groupAlgebraToLeftRegular G x (lpFiberSlice f z)‖ ≤
          C * ‖lpFiberSlice f z‖ := by rw [← hC_eq]; exact ContinuousLinearMap.le_opNorm _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    have hsq : ‖leftRegularProdIdAlgHom G H x f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
      calc
        ‖leftRegularProdIdAlgHom G H x f‖ ^ 2
            = ∑' z : G ⧸ H, ‖lpFiberSlice (leftRegularProdIdAlgHom G H x f) z‖ ^ 2 := hnorm_Tf
        _ ≤ ∑' z : G ⧸ H, C ^ 2 * ‖lpFiberSlice f z‖ ^ 2 :=
            hsum_Tf.tsum_le_tsum hpt (hsum_f.mul_left _)
        _ = (C * ‖f‖) ^ 2 := by rw [tsum_mul_left, ← hnorm_f]; ring
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg f))
  rw [diagLeftQuasiRegularAlgHom_intertwine]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  change ‖fellAbsorptionEquiv G H
      (leftRegularProdIdAlgHom G H x ((fellAbsorptionEquiv G H).symm f))‖ ≤ C * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

end FellsAbsorption

/-! ### 3. Ozawa's Calkin-Norm Domination -/

section NormDomination

private lemma coe_fullToQuasiRegular_groupAlgebra {G : Type u} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra ℂ G) :
    (fullToQuasiRegularStarAlgHom G H (monoidAlgebraToGroupCStar G x) :
        lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) =
      ∑ g ∈ x.coeff.support, x.coeff g • quasiRegularCLM G H g := by
  rw [coe_fullToQuasiRegularStarAlgHom H (monoidAlgebraToGroupCStar G x)]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [monoidAlgebraToGroupCStar_single, map_smul, quasiRegularFullHom_ofGroup]

private lemma diagLeftQuasiRegularAlgHom_eq_sum {G : Type u} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra ℂ G) :
    diagLeftQuasiRegularAlgHom G H x =
      ∑ g ∈ x.coeff.support, x.coeff g • diagLeftQuasiRegularCLM G H g := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ diagLeftQuasiRegularAlgHom_single H g (x.coeff g)

private lemma sq_sqrt_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rw [show (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith [Real.mul_self_sqrt ha,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [Real.mul_self_sqrt hb,
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)]

private lemma summable_lp_one_real {G : Type u} (v : lp (fun _ : G ↦ ℝ) 1) :
    Summable (v : G → ℝ) :=
  Summable.of_norm (by simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal))

private lemma abs_one_sub_tsum_sqrt_mul_le {G : Type u} {u v : lp (fun _ : G ↦ ℝ) 1}
    (hu : MulAction.IsProbVector u) (hv : MulAction.IsProbVector v) :
    |1 - ∑' h : G, Real.sqrt (u h) * Real.sqrt (v h)| ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
  have hu_sum := summable_lp_one_real u
  have hv_sum := summable_lp_one_real v
  have huv_abs_sum : Summable (fun h : G ↦ |u h - v h|) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      using (lp.memℓp (u - v)).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hprod_sum : Summable (fun h : G ↦ Real.sqrt (u h) * Real.sqrt (v h)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun h ↦ by nlinarith [sq_nonneg (Real.sqrt (u h) - Real.sqrt (v h)),
        Real.sq_sqrt (hu.nonneg h), Real.sq_sqrt (hv.nonneg h)]) ((hu_sum.add hv_sum).div_const 2)
  have hsq_sum : Summable (fun h : G ↦ (Real.sqrt (u h) - Real.sqrt (v h)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun h ↦ sq_sqrt_sub_sqrt_le_abs (hu.nonneg h) (hv.nonneg h)) huv_abs_sum
  have hid : 1 - ∑' h : G, Real.sqrt (u h) * Real.sqrt (v h) =
      (1 / 2 : ℝ) * ∑' h : G, (Real.sqrt (u h) - Real.sqrt (v h)) ^ 2 := by
    have hpt : (fun h : G ↦ (Real.sqrt (u h) - Real.sqrt (v h)) ^ 2) =
        fun h : G ↦ u h + v h - 2 * (Real.sqrt (u h) * Real.sqrt (v h)) :=
      funext fun h ↦ by nlinarith [Real.sq_sqrt (hu.nonneg h), Real.sq_sqrt (hv.nonneg h)]
    rw [hpt, (hu_sum.add hv_sum).tsum_sub (hprod_sum.mul_left 2), hu_sum.tsum_add hv_sum,
      tsum_mul_left, hu.tsum_eq_one, hv.tsum_eq_one]; ring
  rw [abs_of_nonneg (by rw [hid]; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ sq_nonneg _)),
    hid]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [show ‖u - v‖ = ∑' h : G, |u h - v h| by rw [lp.norm_eq_tsum_rpow (by simp)]; simp]
  exact hsq_sum.tsum_le_tsum (fun h ↦ sq_sqrt_sub_sqrt_le_abs (hu.nonneg h) (hv.nonneg h))
    huv_abs_sum

private lemma mkContractionV_mem {G : Type u} [Group G] {H : Subgroup G}
    (ξ : (G ⧸ H) → G → ℝ) (hξ_nonneg : ∀ z g, 0 ≤ ξ z g)
    (hξ_sum : ∀ z, Summable (fun g ↦ ξ z g ^ 2) ∧ ∑' g, ξ z g ^ 2 ≤ 1)
    (f : lp (fun _ : G ⧸ H ↦ ℂ) 2) :
    Memℓp (fun p : G × (G ⧸ H) ↦ (ξ p.2 p.1 : ℂ) * f p.2) 2 ∧
      ∑' p : G × (G ⧸ H), ‖(ξ p.2 p.1 : ℂ) * f p.2‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let F : G × (G ⧸ H) → ℝ := fun p ↦ ‖(ξ p.2 p.1 : ℂ) * f p.2‖ ^ 2
  have hF_eq : ∀ p : G × (G ⧸ H), F p = ξ p.2 p.1 ^ 2 * ‖f p.2‖ ^ 2 := fun p ↦ by
    dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hξ_nonneg p.2 p.1)]; ring
  let F' : (G ⧸ H) × G → ℝ := fun q ↦ F (q.2, q.1)
  have hf_sum := lp2_summable_sq f
  have hF'_row : ∀ z : G ⧸ H, Summable (fun g ↦ F' (z, g)) := fun z ↦ by
    simpa only [F', hF_eq] using (hξ_sum z).1.mul_right (‖f z‖ ^ 2)
  have hF'_tsum : ∀ z : G ⧸ H, ∑' g : G, F' (z, g) ≤ ‖f z‖ ^ 2 := fun z ↦ by
    simp only [F', hF_eq, tsum_mul_right]; exact mul_le_of_le_one_left (sq_nonneg _) (hξ_sum z).2
  have hF'_outer := Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    hF'_tsum hf_sum
  have hF'_sum : Summable F' :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨hF'_row, hF'_outer⟩
  refine ⟨(memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((Equiv.prodComm (G ⧸ H) G).summable_iff (f := F)).mp hF'_sum), ?_⟩
  calc
    ∑' p : G × (G ⧸ H), ‖(ξ p.2 p.1 : ℂ) * f p.2‖ ^ 2
        = ∑' q : (G ⧸ H) × G, F' q := ((Equiv.prodComm (G ⧸ H) G).tsum_eq F).symm
    _ = ∑' z : G ⧸ H, ∑' g : G, F' (z, g) := hF'_sum.tsum_prod
    _ ≤ ∑' z : G ⧸ H, ‖f z‖ ^ 2 := hF'_outer.tsum_le_tsum hF'_tsum hf_sum
    _ = ‖f‖ ^ 2 := (lp2_norm_sq_eq_tsum f).symm

private def mkContractionV {G : Type u} [Group G] (H : Subgroup G)
    (ξ : (G ⧸ H) → G → ℝ) (hξ_nonneg : ∀ z g, 0 ≤ ξ z g)
    (hξ_sum : ∀ z, Summable (fun g ↦ ξ z g ^ 2) ∧ ∑' g, ξ z g ^ 2 ≤ 1) :
    lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨fun p ↦ (ξ p.2 p.1 : ℂ) * f p.2,
          (mkContractionV_mem ξ hξ_nonneg hξ_sum f).1⟩
       map_add' := fun _ _ ↦ by ext p; dsimp; exact mul_add _ _ _
       map_smul' := fun _ _ ↦ by ext p; dsimp; exact mul_left_comm _ _ _ } :
      lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G × (G ⧸ H) ↦ ℂ) 2) 1 fun f ↦ by
    rw [one_mul]
    exact le_of_sq_le_sq
      ((lp2_norm_sq_eq_tsum _).trans_le (mkContractionV_mem ξ hξ_nonneg hξ_sum f).2)
      (norm_nonneg f)

private lemma mkContractionV_apply {G : Type u} [Group G] (H : Subgroup G)
    (ξ : (G ⧸ H) → G → ℝ) (hξ_nonneg : ∀ z g, 0 ≤ ξ z g)
    (hξ_sum : ∀ z, Summable (fun g ↦ ξ z g ^ 2) ∧ ∑' g, ξ z g ^ 2 ≤ 1)
    (f : lp (fun _ : G ⧸ H ↦ ℂ) 2) (p : G × (G ⧸ H)) :
    mkContractionV H ξ hξ_nonneg hξ_sum f p = (ξ p.2 p.1 : ℂ) * f p.2 := rfl

private lemma adjoint_diag_mkContractionV_apply {G : Type u} [Group G] (H : Subgroup G)
    (ξ : (G ⧸ H) → G → ℝ) (hξ_nonneg : ∀ z g, 0 ≤ ξ z g)
    (hξ_sum : ∀ z, Summable (fun g ↦ ξ z g ^ 2) ∧ ∑' g, ξ z g ^ 2 ≤ 1)
    (g : G) (f : lp (fun _ : G ⧸ H ↦ ℂ) 2) (z : G ⧸ H) :
    (ContinuousLinearMap.adjoint (mkContractionV H ξ hξ_nonneg hξ_sum) ∘L
        diagLeftQuasiRegularCLM G H g ∘L
        mkContractionV H ξ hξ_nonneg hξ_sum) f z =
      ((∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h) : ℝ) : ℂ) * f (g⁻¹ • z) := by
  let V := mkContractionV H ξ hξ_nonneg hξ_sum
  change (ContinuousLinearMap.adjoint V (diagLeftQuasiRegularCLM G H g (V f))) z = _
  rw [← PaperLib.inner_ell2Basis_left, ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  let ι : G → G × (G ⧸ H) := fun h ↦ (h, z)
  have hι : Function.Injective ι := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hsupp : Function.support (fun p : G × (G ⧸ H) ↦
      ⟪V (PaperLib.ell2Basis (G ⧸ H) z) p, diagLeftQuasiRegularCLM G H g (V f) p⟫_ℂ) ⊆
      Set.range ι := fun p hp ↦ by
    by_contra hp_not; apply hp; dsimp only
    have hp2 : p.2 ≠ z := fun h2 ↦ hp_not ⟨p.1, Prod.ext rfl h2.symm⟩
    rw [mkContractionV_apply, PaperLib.ell2Basis_apply_of_ne hp2, mul_zero, inner_zero_left]
  rw [← hι.tsum_eq hsupp]
  have hterm : (fun h : G ↦ ⟪V (PaperLib.ell2Basis (G ⧸ H) z) (ι h),
        diagLeftQuasiRegularCLM G H g (V f) (ι h)⟫_ℂ) =
      fun h : G ↦ ((ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h) : ℝ) : ℂ) * f (g⁻¹ • z) := by
    ext h
    have hVz : V (PaperLib.ell2Basis (G ⧸ H) z) (ι h) = (ξ z h : ℂ) := by
      rw [mkContractionV_apply, PaperLib.ell2Basis_apply_self, mul_one]
    have hu : diagLeftQuasiRegularCLM G H g (V f) (ι h) =
        (ξ (g⁻¹ • z) (g⁻¹ * h) : ℂ) * f (g⁻¹ • z) := rfl
    rw [hVz, hu, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [hterm, tsum_mul_right, ← Complex.ofReal_tsum]

private lemma diagonalTruncation_mem_compactTwoSidedIdeal {G : Type u} [Group G] (H : Subgroup G)
    [DecidableEq (G ⧸ H)] (Efin : Finset (G ⧸ H)) :
    lp.diagonalTruncation (p := 2) (1 : ℓ^∞(G ⧸ H, ℂ)) Efin ∈
      ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) := by
  rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp
    (Module.rank_lt_aleph0_iff.mp ((lp.rank_diagonalTruncation_le (p := 2)
      (1 : ℓ^∞(G ⧸ H, ℂ)) Efin).trans_lt Cardinal.natCast_lt_aleph0)))

private lemma partitionContraction_coeff_approx {G : Type u} [Group G] {H : Subgroup G}
    {r : ℕ} {A : Fin r → Set (G ⧸ H)}
    {μ : C(Ultrafilter.Boundary (G ⧸ H), lp (fun _ : G ↦ ℝ) 1)}
    {ω : Fin r → Ultrafilter.Boundary (G ⧸ H)}
    {v : Fin r → lp (fun _ : G ↦ ℝ) 1} {ξ : (G ⧸ H) → G → ℝ} {δ : ℝ} {g : G} {z : G ⧸ H}
    (hω : ∀ i : Fin r, ω i ∈ Ultrafilter.basicClopen (A i))
    (hv_eq : ∀ i : Fin r, v i = μ (ω i))
    (hv_prob : ∀ i : Fin r, MulAction.IsProbVector (v i))
    (hμ_osc : ∀ i : Fin r, ∀ ω₁ ∈ Ultrafilter.basicClopen (A i),
      ∀ ω₂ ∈ Ultrafilter.basicClopen (A i), dist (μ ω₁) (μ ω₂) < δ)
    (hμ_inv : ∀ ω₀ : Ultrafilter.Boundary (G ⧸ H),
      ‖MulAction.leftTranslateL1 g (μ ω₀) - μ (g • ω₀)‖ < δ)
    (hξ_mem : ∀ {w : G ⧸ H} {i : Fin r}, w ∈ A i → ∀ h, ξ w h = Real.sqrt (v i h))
    {i j : Fin r} (hzi : z ∈ A i) (hgzj : g⁻¹ • z ∈ A j)
    (hinf : ((g • A j) ∩ A i).Infinite) :
    |1 - ∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h)| < (3 / 2 : ℝ) * δ := by
  obtain ⟨ω₀, hω₀⟩ := Ultrafilter.nonempty_basicClopen_iff.mpr hinf
  rw [Ultrafilter.basicClopen_inter, Set.mem_inter_iff] at hω₀
  have hinvω₀_Aj : g⁻¹ • ω₀ ∈ Ultrafilter.basicClopen (A j) := by
    rw [Ultrafilter.mem_basicClopen_iff, Ultrafilter.coe_smul_boundary,
      Ultrafilter.mem_smulUltrafilter_iff]
    rw [show (fun y : G ⧸ H ↦ g⁻¹ • y) ⁻¹' A j = g • A j by
      ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]]
    exact Ultrafilter.mem_basicClopen_iff.mp hω₀.1
  have hv_diff : ‖v i - MulAction.leftTranslateL1 g (v j)‖ < 3 * δ := by
    have htri := dist_triangle4 (v i) (μ ω₀) (MulAction.leftTranslateL1 g (μ (g⁻¹ • ω₀)))
      (MulAction.leftTranslateL1 g (v j))
    simp only [dist_eq_norm] at htri
    rw [norm_sub_rev (μ ω₀), ← MulAction.leftTranslateL1_sub,
      MulAction.norm_leftTranslateL1] at htri
    have h1 : ‖v i - μ ω₀‖ < δ := by
      simpa only [hv_eq, dist_eq_norm] using hμ_osc i _ (hω i) _ hω₀.2
    have h2 : ‖μ (g⁻¹ • ω₀) - v j‖ < δ := by
      simpa only [hv_eq, dist_eq_norm] using hμ_osc j _ hinvω₀_Aj _ (hω j)
    have h3 : ‖MulAction.leftTranslateL1 g (μ (g⁻¹ • ω₀)) - μ ω₀‖ < δ := by
      simpa only [smul_inv_smul] using hμ_inv (g⁻¹ • ω₀)
    linarith
  rw [show (∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h)) =
      ∑' h : G, Real.sqrt (v i h) * Real.sqrt (MulAction.leftTranslateL1 g (v j) h) from
    tsum_congr fun h ↦ by
      rw [hξ_mem hzi h, hξ_mem hgzj (g⁻¹ * h), MulAction.leftTranslateL1_apply]]
  linarith [abs_one_sub_tsum_sqrt_mul_le (hv_prob i)
    ((MulAction.isProbVector_leftTranslateL1 g (v j)).mpr (hv_prob j))]

private lemma opNorm_truncated_shift_diff_le {G : Type u} [Group G] (H : Subgroup G)
    [DecidableEq (G ⧸ H)]
    (ξ : (G ⧸ H) → G → ℝ) (hξ_nonneg : ∀ z g, 0 ≤ ξ z g)
    (hξ_sum : ∀ z, Summable (fun g ↦ ξ z g ^ 2) ∧ ∑' g, ξ z g ^ 2 ≤ 1)
    (Efin : Finset (G ⧸ H)) (g : G) {C : ℝ} (hC : 0 ≤ C)
    (hcoeff : ∀ z ∉ Efin, |1 - ∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h)| ≤ C) :
    let P_E := lp.diagonalTruncation (p := 2) (1 : ℓ^∞(G ⧸ H, ℂ)) Efin
    let V := mkContractionV H ξ hξ_nonneg hξ_sum
    ‖(1 - P_E) * (quasiRegularCLM G H g -
        ContinuousLinearMap.adjoint V ∘L diagLeftQuasiRegularCLM G H g ∘L V)‖ ≤ C := by
  intro P_E V
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  let T_g := (1 - P_E) * (quasiRegularCLM G H g -
    ContinuousLinearMap.adjoint V ∘L diagLeftQuasiRegularCLM G H g ∘L V)
  have hpt : ∀ z : G ⧸ H, ‖T_g f z‖ ^ 2 ≤ C ^ 2 * ‖f (g⁻¹ • z)‖ ^ 2 := fun z ↦ by
    have hsub_z : ((quasiRegularCLM G H g -
        ContinuousLinearMap.adjoint V ∘L diagLeftQuasiRegularCLM G H g ∘L V) f) z =
        (1 - ((∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h) : ℝ) : ℂ)) * f (g⁻¹ • z) := by
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, quasiRegularCLM_apply,
        adjoint_diag_mkContractionV_apply]
      ring
    have hPE_z : T_g f z = if z ∈ Efin then 0 else
        (1 - ((∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h) : ℝ) : ℂ)) * f (g⁻¹ • z) := by
      change ((1 - P_E) ((quasiRegularCLM G H g -
        ContinuousLinearMap.adjoint V ∘L diagLeftQuasiRegularCLM G H g ∘L V) f)) z = _
      rw [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.diagonalTruncation_apply,
        hsub_z]
      split_ifs <;> simp
    rw [hPE_z]
    by_cases hz : z ∈ Efin
    · simp only [hz, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · have hnorm_c : ‖1 - ((∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h) : ℝ) : ℂ)‖ ≤ C := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hcoeff z hz
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_c 2) (sq_nonneg _)
  have hsq : ‖T_g f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    have hperm : ∑' z : G ⧸ H, ‖f (g⁻¹ • z)‖ ^ 2 = ∑' z : G ⧸ H, ‖f z‖ ^ 2 :=
      (MulAction.toPerm g⁻¹).tsum_eq (fun z ↦ ‖f z‖ ^ 2)
    calc
      ‖T_g f‖ ^ 2 = ∑' z : G ⧸ H, ‖T_g f z‖ ^ 2 := lp2_norm_sq_eq_tsum (T_g f)
      _ ≤ ∑' z : G ⧸ H, C ^ 2 * ‖f (g⁻¹ • z)‖ ^ 2 :=
          (lp2_summable_sq (T_g f)).tsum_le_tsum hpt
            (((MulAction.toPerm g⁻¹).summable_iff.mpr (lp2_summable_sq f)).mul_left _)
      _ = (C * ‖f‖) ^ 2 := by
          rw [tsum_mul_left, hperm, ← lp2_norm_sq_eq_tsum f]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg f))

/-- **Ozawa's Calkin-norm domination**: if $G$ acts topologically amenably on
`Ultrafilter.Boundary (G ⧸ H)`, then for every $x \in \mathbb{C}[G]$ the quotient norm of
$\lambda_{G/H}(x)$ modulo `quasiRegularCompactIdeal G H` is bounded above by
$\lVert \lambda_G(x) \rVert_{C^*_r(G)}$. -/
theorem quasiRegularQuotient_norm_le_reduced {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (x : MonoidAlgebra ℂ G) :
    ‖TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H)
        (fullToQuasiRegularStarAlgHom G H (monoidAlgebraToGroupCStar G x))‖ ≤
      ‖PaperLib.groupAlgebraToReducedGroupCStar G x‖ := by
  classical
  rw [norm_mk_quasiRegularCompactIdeal, coe_fullToQuasiRegular_groupAlgebra]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  -- Step 1: Select an almost-invariant probability-valued map μ on ∂_β(G/H) and a clopen partition.
  let S : Finset G := x.coeff.support
  let L : ℝ := ∑ g ∈ S, ‖x.coeff g‖
  let L₁ : ℝ := max L 1
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := ε / (2 * L₁)
  have hδ_pos : 0 < δ := by positivity
  rw [MulAction.isTopologicallyAmenable_iff] at hAm
  obtain ⟨μseq, hprob, hlim⟩ := hAm
  choose N hN using fun g : S ↦ hlim g.1 δ hδ_pos
  let n₀ : ℕ := Finset.univ.sup (fun g : S ↦ N g)
  let μ : C(Ultrafilter.Boundary (G ⧸ H), lp (fun _ : G ↦ ℝ) 1) := μseq n₀
  have hμ_inv : ∀ g ∈ S, ∀ ω : Ultrafilter.Boundary (G ⧸ H),
      ‖MulAction.leftTranslateL1 g (μ ω) - μ (g • ω)‖ < δ := fun g hg ω ↦
    hN ⟨g, hg⟩ n₀ (Finset.le_sup (f := fun s : S ↦ N s) (Finset.mem_univ (⟨g, hg⟩ : S))) ω
  obtain ⟨r, A, hA_disj, hA_inf, hK₀_fin, hμ_osc⟩ :=
    Ultrafilter.exists_disjoint_clopen_partition_of_continuous μ hδ_pos
  choose ω hω using fun i : Fin r ↦ Ultrafilter.nonempty_basicClopen_iff.mpr (hA_inf i)
  let v : Fin r → lp (fun _ : G ↦ ℝ) 1 := fun i ↦ μ (ω i)
  have hv_prob : ∀ i : Fin r, MulAction.IsProbVector (v i) := fun i ↦ hprob n₀ (ω i)
  -- Step 2: Build the contraction V : ℓ²(G/H) → ℓ²(G × G/H) from piecewise-constant √v_i weights.
  let ξ : (G ⧸ H) → G → ℝ := fun z g ↦
    if h : ∃ i : Fin r, z ∈ A i then Real.sqrt (v h.choose g) else 0
  have hξ_mem : ∀ {z : G ⧸ H} {i : Fin r}, z ∈ A i → ∀ g, ξ z g = Real.sqrt (v i g) := by
    intro z i hzi g
    have hex : ∃ j : Fin r, z ∈ A j := ⟨i, hzi⟩
    have hch : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec hzi
    simp [ξ, hex, hch]
  have hξ_nonneg : ∀ z g, 0 ≤ ξ z g := fun z g ↦ by
    by_cases hex : ∃ i : Fin r, z ∈ A i <;> simp [ξ, hex, Real.sqrt_nonneg]
  have hξ_sum : ∀ z : G ⧸ H, Summable (fun g ↦ ξ z g ^ 2) ∧ ∑' g, ξ z g ^ 2 ≤ 1 := fun z ↦ by
    by_cases hex : ∃ i : Fin r, z ∈ A i
    · obtain ⟨i, hzi⟩ := hex
      have hsq : (fun g ↦ ξ z g ^ 2) = (v i : G → ℝ) :=
        funext fun g ↦ by rw [hξ_mem hzi g, Real.sq_sqrt ((hv_prob i).nonneg g)]
      rw [hsq, (hv_prob i).tsum_eq_one]
      exact ⟨summable_lp_one_real (v i), le_rfl⟩
    · have hz0 : (fun g ↦ ξ z g ^ 2) = fun _ ↦ 0 := funext fun g ↦ by simp [ξ, hex]
      rw [hz0, tsum_zero]
      exact ⟨summable_zero, zero_le_one⟩
  let V := mkContractionV H ξ hξ_nonneg hξ_sum
  let Vad := ContinuousLinearMap.adjoint V
  have hV_norm : ‖V‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hVad_norm : ‖Vad‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map V).trans_le hV_norm
  -- Step 3: Isolate the finite exceptional set E and bound the truncated remainder (1 - P_E) D_op.
  let K₀ : Set (G ⧸ H) := Set.univ \ ⋃ i : Fin r, A i
  let E : Set (G ⧸ H) := K₀ ∪ (⋃ g ∈ S, (fun z : G ⧸ H ↦ g • z) '' K₀) ∪
    ⋃ g ∈ S, ⋃ i : Fin r, ⋃ j : Fin r, if ((g • A j) ∩ A i).Finite then (g • A j) ∩ A i else ∅
  have hE_fin : E.Finite := (hK₀_fin.union (S.finite_toSet.biUnion fun _ _ ↦
    hK₀_fin.image _)).union (S.finite_toSet.biUnion fun g _ ↦ Set.finite_iUnion fun i ↦
      Set.finite_iUnion fun j ↦ by split_ifs with hfin <;> [exact hfin; exact Set.finite_empty])
  let Efin : Finset (G ⧸ H) := hE_fin.toFinset
  let P_E := lp.diagonalTruncation (p := 2) (1 : ℓ^∞(G ⧸ H, ℂ)) Efin
  have hPE_cpt := diagonalTruncation_mem_compactTwoSidedIdeal H Efin
  have hcoeff_lt : ∀ g ∈ S, ∀ z ∉ E,
      |1 - ∑' h : G, ξ z h * ξ (g⁻¹ • z) (g⁻¹ * h)| < (3 / 2 : ℝ) * δ := by
    intro g hg z hzE
    obtain ⟨i, hzi⟩ : ∃ i : Fin r, z ∈ A i := by
      by_contra hnot
      exact hzE (Or.inl (Or.inl ⟨Set.mem_univ z, fun hm ↦ hnot (Set.mem_iUnion.mp hm)⟩))
    obtain ⟨j, hgzj⟩ : ∃ j : Fin r, g⁻¹ • z ∈ A j := by
      by_contra hnot
      exact hzE (Or.inl (Or.inr (Set.mem_biUnion hg
        ⟨g⁻¹ • z, ⟨Set.mem_univ _, fun hm ↦ hnot (Set.mem_iUnion.mp hm)⟩, smul_inv_smul g z⟩)))
    have hinf : ((g • A j) ∩ A i).Infinite := fun hfin ↦ hzE (Or.inr (Set.mem_biUnion hg
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by
        simp only [hfin, ↓reduceIte]
        exact ⟨Set.mem_smul_set_iff_inv_smul_mem.mpr hgzj, hzi⟩⟩⟩)))
    exact partitionContraction_coeff_approx hω (fun _ ↦ rfl) hv_prob hμ_osc (hμ_inv g hg)
      hξ_mem hzi hgzj hinf
  let D_op : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 :=
    (∑ g ∈ S, x.coeff g • quasiRegularCLM G H g) - Vad ∘L diagLeftQuasiRegularAlgHom G H x ∘L V
  have hD_decomp : (1 - P_E) * D_op = ∑ g ∈ S, x.coeff g •
      ((1 - P_E) * (quasiRegularCLM G H g - Vad ∘L diagLeftQuasiRegularCLM G H g ∘L V)) := by
    have hdiag : Vad ∘L diagLeftQuasiRegularAlgHom G H x ∘L V =
        ∑ g ∈ S, x.coeff g • (Vad ∘L diagLeftQuasiRegularCLM G H g ∘L V) := by
      rw [diagLeftQuasiRegularAlgHom_eq_sum]
      exact ContinuousLinearMap.ext fun f ↦ by
        simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, sum_apply, smul_apply]
        rfl
    rw [show D_op = ∑ g ∈ S, x.coeff g •
        (quasiRegularCLM G H g - Vad ∘L diagLeftQuasiRegularCLM G H g ∘L V) by
      simp only [D_op, hdiag, ← Finset.sum_sub_distrib, smul_sub], Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ mul_smul_comm _ _ _
  have hTg_norm : ∀ g ∈ S,
      ‖(1 - P_E) * (quasiRegularCLM G H g - Vad ∘L diagLeftQuasiRegularCLM G H g ∘L V)‖ ≤
        (3 / 2 : ℝ) * δ := fun g hg ↦
    opNorm_truncated_shift_diff_le H ξ hξ_nonneg hξ_sum Efin g (by positivity) fun z hz ↦
      (hcoeff_lt g hg z fun hmem ↦ hz (hE_fin.mem_toFinset.mpr hmem)).le
  have hrem_lt : ‖(1 - P_E) * D_op‖ < ε := by
    calc ‖(1 - P_E) * D_op‖ ≤ ∑ g ∈ S, ‖x.coeff g •
          ((1 - P_E) * (quasiRegularCLM G H g - Vad ∘L diagLeftQuasiRegularCLM G H g ∘L V))‖ := by
            rw [hD_decomp]; exact norm_sum_le _ _
      _ ≤ ∑ g ∈ S, ‖x.coeff g‖ * ((3 / 2 : ℝ) * δ) := Finset.sum_le_sum fun g hg ↦
            (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hTg_norm g hg) (norm_nonneg _))
      _ = L * ((3 / 2 : ℝ) * δ) := by rw [← Finset.sum_mul]
      _ ≤ L₁ * ((3 / 2 : ℝ) * δ) := mul_le_mul_of_nonneg_right (le_max_left L 1) (by positivity)
      _ = (3 / 4 : ℝ) * ε := by dsimp only [δ]; field_simp [hL₁_pos.ne']; ring
      _ < ε := by linarith
  -- Step 4: Pass to the Calkin quotient modulo compact P_E * D_op and apply Fell's absorption.
  let K := ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2)
  have hmk_eq : TwoSidedIdeal.Quotient.mk K (∑ g ∈ S, x.coeff g • quasiRegularCLM G H g) =
      TwoSidedIdeal.Quotient.mk K
        (Vad ∘L diagLeftQuasiRegularAlgHom G H x ∘L V + (1 - P_E) * D_op) := by
    rw [TwoSidedIdeal.Quotient.eq]
    have h1D : (1 - P_E) * D_op + P_E * D_op = D_op := by rw [← add_mul, sub_add_cancel, one_mul]
    rw [show (∑ g ∈ S, x.coeff g • quasiRegularCLM G H g) -
        (Vad ∘L diagLeftQuasiRegularAlgHom G H x ∘L V + (1 - P_E) * D_op) = P_E * D_op by
      rw [← sub_sub]; exact (eq_sub_of_add_eq' h1D).symm]
    exact K.mul_mem_right P_E D_op hPE_cpt
  calc ‖TwoSidedIdeal.Quotient.mk K (∑ g ∈ S, x.coeff g • quasiRegularCLM G H g)‖
      = ‖TwoSidedIdeal.Quotient.mk K
          (Vad ∘L diagLeftQuasiRegularAlgHom G H x ∘L V + (1 - P_E) * D_op)‖ := by rw [hmk_eq]
    _ ≤ ‖Vad ∘L diagLeftQuasiRegularAlgHom G H x ∘L V + (1 - P_E) * D_op‖ :=
          TwoSidedIdeal.Quotient.norm_mk_le K _
    _ ≤ ‖Vad‖ * (‖diagLeftQuasiRegularAlgHom G H x‖ * ‖V‖) + ‖(1 - P_E) * D_op‖ :=
          (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _))) le_rfl)
    _ ≤ 1 * (‖PaperLib.groupAlgebraToReducedGroupCStar G x‖ * 1) + ‖(1 - P_E) * D_op‖ := by
          gcongr; exact norm_diagLeftQuasiRegularAlgHom_le_reduced H x
    _ < ‖PaperLib.groupAlgebraToReducedGroupCStar G x‖ + ε := by linarith

end NormDomination

/-! ### 4. Canonical Factoring $*$-Homomorphism Through $C^*_r(G)$ -/

section FactoringHom

private def fullToQuasiRegularQuotient (G : Type u) [Group G] (H : Subgroup G) :
    GroupCStarAlgebra G →⋆ₐ[ℂ] (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H) :=
  (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (quasiRegularCompactIdeal G H)).comp
    (fullToQuasiRegularStarAlgHom G H)

private lemma ker_fullToReduced_le_ker_quasiRegularQuotient {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H))) :
    ∀ a ∈ TwoSidedIdeal.ker (fullToReducedStarAlgHom G),
      fullToQuasiRegularQuotient G H a = 0 := by
  let ψ := fullToQuasiRegularQuotient G H
  have hψ_cont : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun a ↦ by
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le ψ a
  have hred_cont : Continuous (fullToReducedStarAlgHom G) :=
    AddMonoidHomClass.continuous_of_bound (fullToReducedStarAlgHom G) 1 fun a ↦ by
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le (fullToReducedStarAlgHom G) a
  have hbound : ∀ a : GroupCStarAlgebra G, ‖ψ a‖ ≤ ‖fullToReducedStarAlgHom G a‖ := fun a ↦
    (denseRange_monoidAlgebraToGroupCStar G).induction_on a
      (isClosed_le hψ_cont.norm hred_cont.norm) fun z ↦ by
        dsimp only [ψ]
        rw [fullToReducedStarAlgHom_groupAlgebra, fullToQuasiRegularQuotient, StarAlgHom.comp_apply,
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
        exact quasiRegularQuotient_norm_le_reduced hAm z
  exact fun a ha ↦ norm_le_zero_iff.mp (by simpa [(TwoSidedIdeal.mem_ker _).mp ha] using hbound a)

private def liftFullToQuasiRegularQuotient {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H))) :
    (GroupCStarAlgebra G ⧸ TwoSidedIdeal.ker (fullToReducedStarAlgHom G)) →⋆ₐ[ℂ]
      (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H) :=
  TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (TwoSidedIdeal.ker (fullToReducedStarAlgHom G))
    (fullToQuasiRegularQuotient G H) (ker_fullToReduced_le_ker_quasiRegularQuotient hAm)

private lemma liftFullToQuasiRegularQuotient_mk {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (a : GroupCStarAlgebra G) :
    liftFullToQuasiRegularQuotient hAm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (fullToReducedStarAlgHom G)) a) =
      TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H)
        (fullToQuasiRegularStarAlgHom G H a) :=
  (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk _ _ _ a).trans
    ((rfl : fullToQuasiRegularQuotient G H a = _).trans
      (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply _ _))

/-- **Ozawa's Calkin factoring homomorphism**: canonical surjective unital $*$-homomorphism
`PaperLib.ReducedGroupCStar G →⋆ₐ[ℂ] (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H)`
when $G$ acts topologically amenably on `Ultrafilter.Boundary (G ⧸ H)`. -/
def reducedToQuasiRegularQuotientStarAlgHom {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H))) :
    PaperLib.ReducedGroupCStar G →⋆ₐ[ℂ]
      (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H) :=
  (liftFullToQuasiRegularQuotient hAm).comp
    (StarAlgHom.quotientKerEquivOfSurjective
      (fullToReducedStarAlgHom_surjective G)).symm.toStarAlgHom

/-- Precomposing `reducedToQuasiRegularQuotientStarAlgHom hAm` with `fullToReducedStarAlgHom G`
recovers the quotient projection of `fullToQuasiRegularStarAlgHom G H`. -/
theorem reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H))) :
    (reducedToQuasiRegularQuotientStarAlgHom hAm).comp (fullToReducedStarAlgHom G) =
      (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (quasiRegularCompactIdeal G H)).comp
        (fullToQuasiRegularStarAlgHom G H) := by
  refine StarAlgHom.ext fun a ↦ ?_
  have hsymm : (StarAlgHom.quotientKerEquivOfSurjective
        (fullToReducedStarAlgHom_surjective G)).symm (fullToReducedStarAlgHom G a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (fullToReducedStarAlgHom G)) a := by
    rw [StarAlgEquiv.symm_apply_eq,
      StarAlgHom.quotientKerEquivOfSurjective_mk (fullToReducedStarAlgHom_surjective G) a]
  rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
  change liftFullToQuasiRegularQuotient hAm ((StarAlgHom.quotientKerEquivOfSurjective
    (fullToReducedStarAlgHom_surjective G)).symm (fullToReducedStarAlgHom G a)) = _
  rw [hsymm, liftFullToQuasiRegularQuotient_mk]

/-- Evaluation of `reducedToQuasiRegularQuotientStarAlgHom hAm` on `PaperLib.leftRegular G g`. -/
@[simp, grind =] theorem reducedToQuasiRegularQuotientStarAlgHom_leftRegular {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (g : G) :
    reducedToQuasiRegularQuotientStarAlgHom hAm (PaperLib.leftRegular G g) =
      TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) (quasiRegular G H g) := by
  simpa using DFunLike.congr_fun
    (reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced hAm)
    (GroupCStarAlgebra.ofGroup G g : GroupCStarAlgebra G)

/-- Evaluation of `reducedToQuasiRegularQuotientStarAlgHom hAm` on $\mathbb{C}[G]$. -/
@[simp, grind =] theorem reducedToQuasiRegularQuotientStarAlgHom_groupAlgebra {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (x : MonoidAlgebra ℂ G) :
    reducedToQuasiRegularQuotientStarAlgHom hAm (PaperLib.groupAlgebraToReducedGroupCStar G x) =
      TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H)
        (fullToQuasiRegularStarAlgHom G H (monoidAlgebraToGroupCStar G x)) := by
  simpa using DFunLike.congr_fun (reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced hAm)
    (monoidAlgebraToGroupCStar G x)

/-- Surjectivity of `reducedToQuasiRegularQuotientStarAlgHom hAm`. -/
theorem reducedToQuasiRegularQuotientStarAlgHom_surjective {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H))) :
    Function.Surjective (reducedToQuasiRegularQuotientStarAlgHom hAm) := fun q ↦ by
  obtain ⟨T, rfl⟩ := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective _ q
  obtain ⟨a, rfl⟩ := fullToQuasiRegularStarAlgHom_surjective G H T
  exact ⟨fullToReducedStarAlgHom G a, by
    simpa using DFunLike.congr_fun
      (reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced hAm) a⟩

/-- Uniqueness of Ozawa's factoring $*$-homomorphism `reducedToQuasiRegularQuotientStarAlgHom hAm`.
-/
theorem reducedToQuasiRegularQuotientStarAlgHom_unique {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (Φ : PaperLib.ReducedGroupCStar G →⋆ₐ[ℂ]
      (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H))
    (hΦ : Φ.comp (fullToReducedStarAlgHom G) =
      (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (quasiRegularCompactIdeal G H)).comp
        (fullToQuasiRegularStarAlgHom G H)) :
    Φ = reducedToQuasiRegularQuotientStarAlgHom hAm := by
  refine StarAlgHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := fullToReducedStarAlgHom_surjective G x
  exact (DFunLike.congr_fun hΦ a).trans
    (DFunLike.congr_fun (reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced hAm).symm a)

end FactoringHom

/-! ### 5. Simplicity Isomorphism and Closed-Ideal Rigidity -/

section SimplicityIsomorphism

private lemma twoSidedIdeal_eq_top_of_one_mem {A : Type*} [Ring A]
    {I : TwoSidedIdeal A} (h1 : (1 : A) ∈ I) : I = ⊤ :=
  eq_top_iff.mpr fun T _ ↦ by simpa only [mul_one] using I.mul_mem_left T 1 h1

private lemma finiteDimensional_lp_quotient_of_finite {G : Type u} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] : FiniteDimensional ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
  Module.Finite.of_injective
    ({ toFun := fun ξ ↦ ξ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] ((G ⧸ H) → ℂ))
    (fun _ _ h ↦ lp.ext (funext (congrFun h)))

/-- When $G/H$ is finite, `quasiRegularCompactIdeal G H = ⊤`. -/
theorem quasiRegularCompactIdeal_eq_top_of_finite {G : Type u} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] : quasiRegularCompactIdeal G H = ⊤ := by
  have : FiniteDimensional ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    finiteDimensional_lp_quotient_of_finite H
  exact twoSidedIdeal_eq_top_of_one_mem (mem_quasiRegularCompactIdeal_iff.mpr
    (ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mpr inferInstance))

/-- When $G/H$ is infinite, `quasiRegularCompactIdeal G H` is a proper ideal. -/
theorem quasiRegularCompactIdeal_ne_top_of_infinite {G : Type u} [Group G] (H : Subgroup G)
    [Infinite (G ⧸ H)] : quasiRegularCompactIdeal G H ≠ ⊤ := fun htop ↦ by
  have : FiniteDimensional ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mp (mem_quasiRegularCompactIdeal_iff.mp
      (htop ▸ TwoSidedIdeal.mem_top (QuasiRegularCStar G H) (x := 1)))
  have horth : Orthonormal ℂ (PaperLib.ell2Basis (G ⧸ H)) :=
    ⟨PaperLib.norm_ell2Basis, fun {x y} hxy ↦ PaperLib.inner_ell2Basis_of_ne hxy.symm⟩
  exact not_finite_iff_infinite.mpr inferInstance horth.linearIndependent.finite

/-- `quasiRegularCompactIdeal G H` is proper if and only if $G/H$ is infinite. -/
theorem quasiRegularCompactIdeal_ne_top_iff_infinite {G : Type u} [Group G] (H : Subgroup G) :
    quasiRegularCompactIdeal G H ≠ ⊤ ↔ Infinite (G ⧸ H) :=
  ⟨fun hne ↦ not_finite_iff_infinite.mp fun hfin ↦ hne (@quasiRegularCompactIdeal_eq_top_of_finite
    G _ H hfin), fun hinf ↦ @quasiRegularCompactIdeal_ne_top_of_infinite G _ H hinf⟩

private lemma reducedToQuasiRegularQuotientStarAlgHom_injective_of_isSimple
    {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    (hProper : quasiRegularCompactIdeal G H ≠ ⊤) :
    Function.Injective (reducedToQuasiRegularQuotientStarAlgHom hAm) := by
  let φ := reducedToQuasiRegularQuotientStarAlgHom hAm
  rcases hSimple.2 (TwoSidedIdeal.ker φ) (NonUnitalStarAlgHom.isClosed_ker φ) with hbot | htop
  · intro a b hab
    exact sub_eq_zero.mp (by simpa only [hbot, TwoSidedIdeal.mem_bot] using
      (TwoSidedIdeal.mem_ker φ).mpr (by rw [map_sub, hab, sub_self]))
  · exfalso
    have h1 : φ 1 = 0 := (TwoSidedIdeal.mem_ker φ).mp (htop ▸ TwoSidedIdeal.mem_top _ (x := 1))
    rw [map_one, ← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at h1
    exact hProper (twoSidedIdeal_eq_top_of_one_mem h1)

/-- **Simplicity isomorphism**: if $G \curvearrowright \partial_\beta(G/H)$ is topologically
amenable, $C^*_r(G)$ is simple, and `quasiRegularCompactIdeal G H ≠ ⊤`, then
$C^*_r(G) \simeq_* C^*_{\lambda_{G/H}}(G) / \mathrm{quasiRegularCompactIdeal}(G, H)$. -/
def reducedEquivQuasiRegularQuotient {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    (hProper : quasiRegularCompactIdeal G H ≠ ⊤) :
    PaperLib.ReducedGroupCStar G ≃⋆ₐ[ℂ]
      (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H) :=
  StarAlgEquiv.ofBijective (reducedToQuasiRegularQuotientStarAlgHom hAm)
    ⟨reducedToQuasiRegularQuotientStarAlgHom_injective_of_isSimple hAm hSimple hProper,
      reducedToQuasiRegularQuotientStarAlgHom_surjective hAm⟩

@[simp, grind =] theorem reducedEquivQuasiRegularQuotient_apply {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    (hProper : quasiRegularCompactIdeal G H ≠ ⊤) (x : PaperLib.ReducedGroupCStar G) :
    reducedEquivQuasiRegularQuotient hAm hSimple hProper x =
      reducedToQuasiRegularQuotientStarAlgHom hAm x := by rfl

/-- Evaluation of `reducedEquivQuasiRegularQuotient` on `PaperLib.leftRegular G g`. -/
theorem reducedEquivQuasiRegularQuotient_leftRegular {G : Type u} [Group G]
    {H : Subgroup G} (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    (hProper : quasiRegularCompactIdeal G H ≠ ⊤) (g : G) :
    reducedEquivQuasiRegularQuotient hAm hSimple hProper (PaperLib.leftRegular G g) =
      TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) (quasiRegular G H g) :=
  reducedToQuasiRegularQuotientStarAlgHom_leftRegular hAm g

/-- Variant of `reducedEquivQuasiRegularQuotient` assuming `Infinite (G ⧸ H)` directly. -/
def reducedEquivQuasiRegularQuotientOfInfinite {G : Type u} [Group G] {H : Subgroup G}
    [Infinite (G ⧸ H)]
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G)) :
    PaperLib.ReducedGroupCStar G ≃⋆ₐ[ℂ]
      (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H) :=
  reducedEquivQuasiRegularQuotient hAm hSimple (quasiRegularCompactIdeal_ne_top_of_infinite H)

/-- Simplicity of `QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H`. -/
theorem isSimpleCStarAlgebra_quasiRegularQuotient {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    (hProper : quasiRegularCompactIdeal G H ≠ ⊤) :
    IsSimpleCStarAlgebra (QuasiRegularCStar G H ⧸ quasiRegularCompactIdeal G H) :=
  (reducedEquivQuasiRegularQuotient hAm hSimple hProper).isSimpleCStarAlgebra_iff.mp hSimple

/-- **Maximality / closed-ideal rigidity**: any proper closed two-sided ideal $J$ containing
`quasiRegularCompactIdeal G H` equals `quasiRegularCompactIdeal G H`. -/
theorem eq_quasiRegularCompactIdeal_of_le_of_ne_top {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    {J : TwoSidedIdeal (QuasiRegularCStar G H)} [IsClosed (J : Set (QuasiRegularCStar G H))]
    (hIJ : quasiRegularCompactIdeal G H ≤ J) (hJ_ne : J ≠ ⊤) :
    J = quasiRegularCompactIdeal G H := by
  have hSimpQ := isSimpleCStarAlgebra_quasiRegularQuotient hAm hSimple
    fun htop ↦ hJ_ne (eq_top_iff.mpr (htop ▸ hIJ))
  let π := TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (quasiRegularCompactIdeal G H)
    (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom J) fun a ha ↦
      (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply J a).trans
        (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hIJ ha))
  rcases hSimpQ.2 (TwoSidedIdeal.ker π) (NonUnitalStarAlgHom.isClosed_ker π) with hbot | htop
  · refine le_antisymm (fun a ha ↦ ?_) hIJ
    have hmem : TwoSidedIdeal.Quotient.mk (quasiRegularCompactIdeal G H) a ∈
        TwoSidedIdeal.ker π := (TwoSidedIdeal.mem_ker π).mpr
      ((TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk _ _ _ a).trans
        ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply J a).trans
          (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ha)))
    rwa [hbot, TwoSidedIdeal.mem_bot, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hmem
  · exfalso
    have h1 : π 1 = 0 := (TwoSidedIdeal.mem_ker π).mp (by rw [htop]; exact TwoSidedIdeal.mem_top _)
    rw [map_one, ← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at h1
    exact hJ_ne (twoSidedIdeal_eq_top_of_one_mem h1)

/-- Under boundary amenability, simplicity of $C^*_r(G)$, and quasi-regular spectral gap of $H$,
`quasiRegularCompactIdeal G H` is the unique proper nonzero closed two-sided ideal. -/
theorem eq_quasiRegularCompactIdeal_of_ne_bot_of_ne_top {G : Type u} [Group G] {H : Subgroup G}
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H)))
    (hSimple : IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G))
    (hGap : Subgroup.HasQuasiRegularSpectralGap G H)
    {J : TwoSidedIdeal (QuasiRegularCStar G H)} [IsClosed (J : Set (QuasiRegularCStar G H))]
    (hJ_bot : J ≠ ⊥) (hJ_top : J ≠ ⊤) : J = quasiRegularCompactIdeal G H :=
  eq_quasiRegularCompactIdeal_of_le_of_ne_top hAm hSimple
    (quasiRegularCompactIdeal_le_of_ne_bot hGap hJ_bot) hJ_top

end SimplicityIsomorphism

/-! ### 6. Base Cases and Non-Vacuity Witnesses -/

section BaseCasesAndWitnesses

/-- For $H = \top$, `quasiRegularCompactIdeal G ⊤ = ⊤`. -/
theorem quasiRegularCompactIdeal_top (G : Type u) [Group G] :
    quasiRegularCompactIdeal G ⊤ = ⊤ := quasiRegularCompactIdeal_eq_top_of_finite ⊤

/-- For $H = \top$, `QuasiRegularCStar G ⊤ ⧸ quasiRegularCompactIdeal G ⊤` is subsingleton. -/
theorem subsingleton_quasiRegularQuotient_top (G : Type u) [Group G] :
    Subsingleton (QuasiRegularCStar G ⊤ ⧸ quasiRegularCompactIdeal G ⊤) := ⟨fun x y ↦ by
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ y
  exact TwoSidedIdeal.Quotient.eq.mpr (quasiRegularCompactIdeal_top G ▸ TwoSidedIdeal.mem_top _)⟩

/-- For $H = \top$, `Ultrafilter.Boundary (G ⧸ ⊤)` is empty, hence $G$-amenable vacuously. -/
theorem isTopologicallyAmenable_boundary_quotient_top (G : Type u) [Group G] :
    MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ (⊤ : Subgroup G))) := by
  have hempty : IsEmpty (Ultrafilter.Boundary (G ⧸ (⊤ : Subgroup G))) :=
    (Ultrafilter.isEmpty_boundary_iff (G ⧸ (⊤ : Subgroup G))).mpr inferInstance
  rw [MulAction.isTopologicallyAmenable_iff]
  exact ⟨fun _ ↦ ⟨hempty.elim, continuous_of_discreteTopology⟩,
    fun _ x ↦ hempty.elim x, fun _ _ _ ↦ ⟨0, fun _ _ x ↦ hempty.elim x⟩⟩

/-- For $H = \bot$, `reducedToQuasiRegularQuotientStarAlgHom hAm` coincides with the quotient
projection composed with `(quasiRegularBotEquivReduced G).symm`. -/
theorem reducedToQuasiRegularQuotientStarAlgHom_bot_eq {G : Type u} [Group G]
    (hAm : MulAction.IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ (⊥ : Subgroup G)))) :
    reducedToQuasiRegularQuotientStarAlgHom hAm =
      (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (quasiRegularCompactIdeal G ⊥)).comp
        (quasiRegularBotEquivReduced G).symm.toStarAlgHom := by
  refine StarAlgHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := fullToReducedStarAlgHom_surjective G x
  simpa only [StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
    StarAlgEquiv.toStarAlgHom_apply, ← quasiRegularBotEquivReduced_comp_fullToQuasiRegular a,
    StarAlgEquiv.symm_apply_apply] using DFunLike.congr_fun
      (reducedToQuasiRegularQuotientStarAlgHom_comp_fullToReduced hAm) a

/-- Non-vacuity witness under standard Lean axioms for $G = \mathrm{Multiplicative}\,\mathbb{Z}$
and $H = \bot$: boundary amenability holds, the Calkin quotient is nontrivial, and
`reducedToQuasiRegularQuotientStarAlgHom` is surjective. -/
theorem exists_nontrivial_ozawa_factoring_multiplicative_int :
    ∃ hAm : MulAction.IsTopologicallyAmenable (Multiplicative ℤ)
        (Ultrafilter.Boundary (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)))),
      Nontrivial (QuasiRegularCStar (Multiplicative ℤ) ⊥ ⧸
        quasiRegularCompactIdeal (Multiplicative ℤ) ⊥) ∧
      Function.Surjective (reducedToQuasiRegularQuotientStarAlgHom hAm) := by
  let G := Multiplicative ℤ
  let instTop : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have : Countable G := Countable.of_equiv ℤ Multiplicative.ofAdd
  have hAm : MulAction.IsTopologicallyAmenable G
      (Ultrafilter.Boundary (G ⧸ (⊥ : Subgroup G))) := MulAction.isTopologicallyAmenable_of_amenable
  have : Infinite (G ⧸ (⊥ : Subgroup G)) := (Equiv.infinite_iff
    (QuotientGroup.quotientBot (G := G)).toEquiv).mpr ((Equiv.infinite_iff Multiplicative.toAdd).mpr
      inferInstance)
  refine ⟨hAm, ⟨0, 1, fun h01 ↦ quasiRegularCompactIdeal_ne_top_of_infinite (G := G) ⊥ ?_⟩,
    reducedToQuasiRegularQuotientStarAlgHom_surjective hAm⟩
  have h1 : (1 : QuasiRegularCStar G ⊥) ∈ quasiRegularCompactIdeal G ⊥ := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.Quotient.mk_one]
    exact h01.symm
  exact twoSidedIdeal_eq_top_of_one_mem h1

end BaseCasesAndWitnesses

end PaperLib.CStarAlgebra

end
